-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.KrausSum
public import HoneycombXXZ.KrausDomain
public import HoneycombXXZ.LimitFacts
public import HoneycombXXZ.InfraredState
public import HoneycombXXZ.GaussianDomination

/-!
# Theorem 3.1(1) and (2): the Kraus variational inequality for periodic-limit ground states
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Filter Topology

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

private lemma state_add (ω : State) (A B : LocalAlgebra) : ω (A + B) = ω A + ω B := by
  simp

private lemma state_smul (ω : State) (c : ℂ) (A : LocalAlgebra) : ω (c • A) = c * ω A := by
  simp

private lemma state_sub (ω : State) (A B : LocalAlgebra) : ω (A - B) = ω A - ω B := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ B, state_add, state_smul]
  ring

private lemma inclusion_add {X Y : Finset Site} (h : X ≤ Y) (A B : Op X) :
    inclusion h (A + B) = inclusion h A + inclusion h B := by
  apply ofLocal_injective Y
  rw [ofLocal_inclusion, map_add, map_add, ofLocal_inclusion, ofLocal_inclusion]

private lemma inclusion_smul {X Y : Finset Site} (h : X ≤ Y) (c : ℂ) (A : Op X) :
    inclusion h (c • A) = c • inclusion h A := by
  apply ofLocal_injective Y
  rw [ofLocal_inclusion, map_smul, map_smul, ofLocal_inclusion]

private lemma inclusion_sub {X Y : Finset Site} (h : X ≤ Y) (A B : Op X) :
    inclusion h (A - B) = inclusion h A - inclusion h B := by
  apply ofLocal_injective Y
  rw [ofLocal_inclusion, map_sub, map_sub, ofLocal_inclusion, ofLocal_inclusion]

private lemma inclusion_one {X Y : Finset Site} (h : X ≤ Y) :
    inclusion h (1 : Op X) = 1 := by
  apply ofLocal_injective Y
  rw [ofLocal_inclusion, map_one, map_one]

private lemma inclusion_mul {X Y : Finset Site} (h : X ≤ Y) (A B : Op X) :
    inclusion h (A * B) = inclusion h A * inclusion h B := by
  apply ofLocal_injective Y
  rw [ofLocal_inclusion, map_mul, map_mul, ofLocal_inclusion, ofLocal_inclusion]

private lemma inclusion_conjTranspose {X Y : Finset Site} (h : X ≤ Y) (A : Op X) :
    inclusion h Aᴴ = (inclusion h A)ᴴ := by
  apply ofLocal_injective Y
  change ofLocal Y (inclusion h (star A)) = ofLocal Y (star (inclusion h A))
  rw [ofLocal_inclusion, map_star, map_star, ofLocal_inclusion]

private def inclusionLinear {X Y : Finset Site} (h : X ≤ Y) : Op X →ₗ[ℂ] Op Y where
  toFun := inclusion h
  map_add' := inclusion_add h
  map_smul' := inclusion_smul h

private def stateLocal (ω : State) (Y : Finset Site) : Op Y →ₗ[ℂ] ℂ where
  toFun A := ω (ofLocal Y A)
  map_add' A B := by simp [map_add]
  map_smul' c A := by simp [map_smul]

private lemma ofLocal_patchStaggered (a : Comp) {Y : Finset Site} (u : Y) :
    ofLocal Y (patchStaggered a u) = staggeredAt a u := by
  rw [patchStaggered, staggeredAt, map_smul, ofLocal_spin]

private lemma laplacian_false (h : Site → ℝ) (c : Cell) :
    laplacian h (c, false) = ∑ α : Fin 3, (h (c, false) - h (c + step α, true)) := by
  simp [laplacian, Finset.sum_sub_distrib, nsmul_eq_mul]

private lemma laplacian_true (h : Site → ℝ) (c : Cell) :
    laplacian h (c, true) = ∑ α : Fin 3, (h (c, true) - h (c - step α, false)) := by
  simp [laplacian, Finset.sum_sub_distrib, nsmul_eq_mul]

private lemma ofLocal_patchField (a : Comp) {h : Site → ℝ} {X Y : Finset Site} (hXY : X ≤ Y)
    (hY : ∀ b ∈ bondsMeeting X, (b.1, false) ∈ Y ∧ (b.1 + step b.2, true) ∈ Y)
    (hhX : ∀ u, u ∉ X → h u = 0) :
    ofLocal Y (patchField a h X Y) = fieldObservable a h := by
  have hpatch : ofLocal Y (patchField a h X Y) =
      ∑ b ∈ bondsMeeting X,
        ((h (b.1, false) - h (b.1 + step b.2, true) : ℝ) : ℂ) •
          (staggeredAt a (b.1, false) - staggeredAt a (b.1 + step b.2, true)) := by
    unfold patchField
    rw [map_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [dif_pos (hY b hb), map_smul, map_sub, ofLocal_patchStaggered, ofLocal_patchStaggered]
  have hsplit : ofLocal Y (patchField a h X Y) =
      (∑ b ∈ bondsMeeting X,
        ((h (b.1, false) - h (b.1 + step b.2, true) : ℝ) : ℂ) • staggeredAt a (b.1, false)) +
      (∑ b ∈ bondsMeeting X,
        ((h (b.1 + step b.2, true) - h (b.1, false) : ℝ) : ℂ) •
          staggeredAt a (b.1 + step b.2, true)) := by
    rw [hpatch, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hneg : -((h (b.1, false) - h (b.1 + step b.2, true) : ℝ) : ℂ) =
        ((h (b.1 + step b.2, true) - h (b.1, false) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [smul_sub, sub_eq_add_neg, ← neg_smul, hneg]
  let Yf : Finset Site := Y.filter fun u => ¬ (u.2 = true)
  let Cf : Finset Cell := Yf.image Prod.fst
  have hsum_false :
      ∑ b ∈ bondsMeeting X,
          ((h (b.1, false) - h (b.1 + step b.2, true) : ℝ) : ℂ) • staggeredAt a (b.1, false) =
        ∑ u ∈ Yf, (laplacian h u : ℂ) • staggeredAt a u := by
    have hsub : bondsMeeting X ⊆ Cf ×ˢ (Finset.univ : Finset (Fin 3)) := by
      intro b hb
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
      refine Finset.mem_image.mpr ⟨(b.1, false), ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨(hY b hb).1, by simp⟩
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_product]
      have hCf : ∀ c ∈ Cf,
          (∑ α : Fin 3, ((h (c, false) - h (c + step α, true) : ℝ) : ℂ) •
            staggeredAt a (c, false)) =
            (laplacian h (c, false) : ℂ) • staggeredAt a (c, false) := by
        intro c _
        rw [laplacian_false, ← Finset.sum_smul]
        congr 1
        push_cast
        rfl
      rw [Finset.sum_congr rfl hCf]
      dsimp only [Cf]
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun u hu => ?_
        have hu2 : u.2 = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hu).2
        have hueq : (u.1, false) = u := Prod.ext rfl hu2.symm
        rw [hueq]
      · intro u hu v hv huv
        have hu2 : u.2 = false :=
          Bool.eq_false_iff.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
        have hv2 : v.2 = false :=
          Bool.eq_false_iff.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
        exact Prod.ext huv (hu2.trans hv2.symm)
    · intro b _ hbnot
      have h1 : (b.1, false) ∉ X := fun hm => hbnot (mem_bondsMeeting.mpr (Or.inl hm))
      have h2 : (b.1 + step b.2, true) ∉ X := fun hm => hbnot (mem_bondsMeeting.mpr (Or.inr hm))
      rw [hhX _ h1, hhX _ h2, sub_self, Complex.ofReal_zero, zero_smul]
  let Yt : Finset Site := Y.filter fun u => u.2 = true
  let Ct : Finset Cell := Yt.image Prod.fst
  let Bt : Finset (Cell × Fin 3) :=
    (Ct ×ˢ (Finset.univ : Finset (Fin 3))).image fun p => (p.1 - step p.2, p.2)
  have hsum_true :
      ∑ b ∈ bondsMeeting X,
          ((h (b.1 + step b.2, true) - h (b.1, false) : ℝ) : ℂ) •
            staggeredAt a (b.1 + step b.2, true) =
        ∑ u ∈ Yt, (laplacian h u : ℂ) • staggeredAt a u := by
    have hsub : bondsMeeting X ⊆ Bt := by
      intro b hb
      refine Finset.mem_image.mpr ⟨(b.1 + step b.2, b.2), ?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
        refine Finset.mem_image.mpr ⟨(b.1 + step b.2, true), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨(hY b hb).2, rfl⟩
      · exact Prod.ext (add_sub_cancel_right b.1 (step b.2)) rfl
    rw [Finset.sum_subset hsub]
    · dsimp only [Bt]
      rw [Finset.sum_image]
      · rw [Finset.sum_product]
        have hCt : ∀ c ∈ Ct,
            (∑ α : Fin 3,
              ((h (c - step α + step α, true) - h (c - step α, false) : ℝ) : ℂ) •
                staggeredAt a (c - step α + step α, true)) =
              (laplacian h (c, true) : ℂ) • staggeredAt a (c, true) := by
          intro c _
          simp only [sub_add_cancel]
          rw [laplacian_true, ← Finset.sum_smul]
          congr 1
          push_cast
          rfl
        rw [Finset.sum_congr rfl hCt]
        dsimp only [Ct]
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun u hu => ?_
          have hu2 : u.2 = true := (Finset.mem_filter.mp hu).2
          have hueq : (u.1, true) = u := Prod.ext rfl hu2.symm
          rw [hueq]
        · intro u hu v hv huv
          have hu2 : u.2 = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
          have hv2 : v.2 = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
          exact Prod.ext huv (hu2.trans hv2.symm)
      · intro p₁ _ p₂ _ hp
        dsimp only at hp
        rcases Prod.mk.inj hp with ⟨h1, h2⟩
        rw [h2] at h1
        have h1' := congrArg (· + step p₂.2) h1
        simp only [sub_add_cancel] at h1'
        exact Prod.ext h1' h2
    · intro b _ hbnot
      have h1 : (b.1, false) ∉ X := fun hm => hbnot (mem_bondsMeeting.mpr (Or.inl hm))
      have h2 : (b.1 + step b.2, true) ∉ X := fun hm => hbnot (mem_bondsMeeting.mpr (Or.inr hm))
      rw [hhX _ h1, hhX _ h2, sub_self, Complex.ofReal_zero, zero_smul]
  have hYsum : ofLocal Y (patchField a h X Y) =
      ∑ u ∈ Y, (laplacian h u : ℂ) • staggeredAt a u := by
    rw [hsplit, hsum_false, hsum_true, add_comm]
    exact Finset.sum_filter_add_sum_filter_not Y (fun u : Site => u.2 = true)
      (fun u => (laplacian h u : ℂ) • staggeredAt a u)
  have hsupp : Function.support (fun u : Site => (laplacian h u : ℂ) • staggeredAt a u) ⊆
      (Y : Set Site) := by
    intro u hu
    by_contra huY
    apply hu
    have hlap0 : laplacian h u = 0 := by
      rcases u with ⟨c, _ | _⟩
      · rw [laplacian_false]
        refine Finset.sum_eq_zero fun α _ => ?_
        have h1 : (c, false) ∉ X := fun hm => huY (hXY hm)
        have h2 : (c + step α, true) ∉ X := fun hm =>
          huY (hY (c, α) (mem_bondsMeeting.mpr (Or.inr hm))).1
        rw [hhX _ h1, hhX _ h2, sub_self]
      · rw [laplacian_true]
        refine Finset.sum_eq_zero fun α _ => ?_
        have h1 : (c, true) ∉ X := fun hm => huY (hXY hm)
        have h2 : (c - step α, false) ∉ X := fun hm => by
          have hmemY := (hY (c - step α, α) (mem_bondsMeeting.mpr (Or.inl hm))).2
          rw [sub_add_cancel] at hmemY
          exact huY hmemY
        rw [hhX _ h1, hhX _ h2, sub_self]
    dsimp only
    rw [hlap0, Complex.ofReal_zero, zero_smul]
  rw [hYsum, fieldObservable, finsum_eq_sum_of_support_subset _ hsupp]

private lemma patchHamiltonian_commutatorOn (Δ : ℝ) {X Y : Finset Site} (hXY : X ≤ Y)
    (hY : ∀ d ∈ bondsMeeting X, (d.1, false) ∈ Y ∧ (d.1 + step d.2, true) ∈ Y) (A : Op X) :
    patchHamiltonian Δ X Y * inclusion hXY A - inclusion hXY A * patchHamiltonian Δ X Y =
      commutatorOn Δ hXY hY A := by
  have hH : patchHamiltonian Δ X Y =
      ∑ d : bondsMeeting X,
        bondTerm Δ (⟨(d.1.1, false), (hY d.1 d.2).1⟩ : Y)
          ⟨(d.1.1 + step d.1.2, true), (hY d.1 d.2).2⟩ := by
    unfold patchHamiltonian
    rw [← Finset.sum_coe_sort (bondsMeeting X)]
    refine Finset.sum_congr rfl fun d _ => ?_
    exact dif_pos (hY d.1 d.2)
  rw [hH, commutatorOn, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]

private lemma kraus_limit_rewrite {n : Type*} [Fintype n] [DecidableEq n] (b H : Matrix n n ℂ) :
    bᴴ * H * b - (1 / 2 : ℂ) • (bᴴ * b * H + H * (bᴴ * b)) =
      bᴴ * (H * b - b * H) - (1 / 2 : ℂ) • (H * (bᴴ * b) - (bᴴ * b) * H) := by
  simp only [mul_sub, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The Kraus variational inequality, first form. -/
theorem IsPeriodicLimit.kraus_inequality {Δ : ℝ} (hΔ : 0 ≤ Δ) {a : Comp} (hg : 0 < a.coupling Δ)
    {ω : State} (hω : IsPeriodicLimit Δ ω) {h : Site → ℝ} (hh : h.support.Finite)
    (B : LocalAlgebra) :
    0 ≤ (ω (star B * commutatorH Δ B)).re - 2 * a.coupling Δ * (ω (fieldObservable a h * B)).re
      + a.coupling Δ / 2 * fieldEnergy h := by
  have hstat : ∀ A : LocalAlgebra, ω (commutatorH Δ A) = 0 := hω.commutatorH_eq_zero
  obtain ⟨X₀, b₀, rfl⟩ := exists_ofLocal B
  let X : Finset Site := X₀ ∪ hh.toFinset
  have hX₀X : X₀ ≤ X := Finset.subset_union_left
  have hhX : ∀ u, u ∉ X → h u = 0 := by
    intro u hu
    by_contra hne
    exact hu (Finset.mem_union_right _ (hh.mem_toFinset.mpr (Function.mem_support.mpr hne)))
  let b : Op X := inclusion hX₀X b₀
  have hb_eq : ofLocal X b = ofLocal X₀ b₀ := ofLocal_inclusion hX₀X b₀
  obtain ⟨Y, hXY, hY⟩ := exists_neighbourhood X
  obtain ⟨N, hNherm, hNroot, hN0, hN2⟩ := exists_krausRoot b
  obtain ⟨D, P, hFol, hP, hlim⟩ := hω
  let g : ℝ := a.coupling Δ
  let κ : ℝ := fieldEnergy h
  let bY : Op Y := inclusion hXY b
  let H : Op Y := patchHamiltonian Δ X Y
  let F : Op Y := patchField a h X Y
  let Q : ℝ → Op Y := fun t => krausChange bY (inclusion hXY (N t)) H F g κ t
  have hleave :
      Tendsto (fun n => ((leavingBonds (D n).cells).card : ℝ) / ((D n).cells.card : ℝ))
        atTop (𝓝 0) := by
    refine squeeze_zero
      (g := fun n => 3 * (((boundaryCells (D n).cells).card : ℝ) / ((D n).cells.card : ℝ)))
      (fun n => by positivity) (fun n => ?_) ?_
    · have hle : ((leavingBonds (D n).cells).card : ℝ) ≤
          3 * ((boundaryCells (D n).cells).card : ℝ) := by
        exact_mod_cast card_leavingBonds_le (D n).cells
      calc ((leavingBonds (D n).cells).card : ℝ) / ((D n).cells.card : ℝ)
          ≤ (3 * ((boundaryCells (D n).cells).card : ℝ)) / ((D n).cells.card : ℝ) :=
            div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)
        _ = 3 * (((boundaryCells (D n).cells).card : ℝ) / ((D n).cells.card : ℝ)) := by ring
    · have h3 := hFol.2.const_mul 3
      rw [mul_zero] at h3
      exact h3
  have hQ_nonneg : ∀ t : ℝ, 0 < t → 0 ≤ (ω (ofLocal Y (Q t))).re := by
    intro t ht
    obtain ⟨C, hC⟩ := kraus_domain hΔ hg hXY hY hhX ht (hNherm t) (hNroot t)
    have hleft :
        Tendsto (fun n => -(C * ((leavingBonds (D n).cells).card : ℝ) / ((D n).cells.card : ℝ)))
          atTop (𝓝 0) := by
      have hmul :
          Tendsto (fun n => (-C) * (((leavingBonds (D n).cells).card : ℝ) / ((D n).cells.card : ℝ)))
            atTop (𝓝 0) := by
        simpa using hleave.const_mul (-C)
      refine hmul.congr fun n => ?_
      ring
    have hright :
        Tendsto (fun n => ((P n * embed (fun y : Y => (D n).proj y) (Q t)).trace / (P n).trace).re)
          atTop (𝓝 (ω (ofLocal Y (Q t))).re) :=
      (Complex.continuous_re.tendsto _).comp (hlim Y (Q t))
    have hinj := eventually_injOn_proj hFol Y
    have hle_ev : ∀ᶠ n in atTop,
        -(C * ((leavingBonds (D n).cells).card : ℝ) / ((D n).cells.card : ℝ)) ≤
          ((P n * embed (fun y : Y => (D n).proj y) (Q t)).trace / (P n).trace).re :=
      hinj.mono fun n hn => hC (D n) hn (P n) (hP n)
    exact le_of_tendsto_of_tendsto hleft hright hle_ev
  have hQ_scaled_nonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 ≤ (ω (ofLocal Y (((Complex.ofReal t) ^ 2)⁻¹ • Q t))).re := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h1 : ω (ofLocal Y (((Complex.ofReal t) ^ 2)⁻¹ • Q t)) =
        Complex.ofReal ((t ^ 2)⁻¹) * ω (ofLocal Y (Q t)) := by
      rw [map_smul, state_smul, Complex.ofReal_inv, Complex.ofReal_pow]
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg t)) (hQ_nonneg t ht)
  have hNY_herm : ∀ t, (inclusion hXY (N t)).IsHermitian := fun t => by
    change (inclusion hXY (N t))ᴴ = inclusion hXY (N t)
    rw [← inclusion_conjTranspose]
    exact congrArg (inclusion hXY) (hNherm t)
  have hinc_cont : Continuous (inclusionLinear hXY) :=
    LinearMap.continuous_of_finiteDimensional _
  have hNY0 : Tendsto (fun t => inclusion hXY (N t)) (𝓝[>] 0) (𝓝 1) := by
    have h1 := (hinc_cont.tendsto 1).comp hN0
    have hlim_eq : inclusionLinear hXY 1 = (1 : Op Y) := by
      change inclusion hXY 1 = 1
      exact inclusion_one hXY
    rw [hlim_eq] at h1
    exact h1.congr fun _ => rfl
  have hNY2 : Tendsto (fun t : ℝ => ((t : ℂ) ^ 2)⁻¹ • (inclusion hXY (N t) - 1)) (𝓝[>] 0)
      (𝓝 ((-(1 / 2) : ℂ) • (bYᴴ * bY))) := by
    have h1 := (hinc_cont.tendsto _).comp hN2
    have hlim_eq : inclusionLinear hXY ((-(1 / 2) : ℂ) • (bᴴ * b)) =
        (-(1 / 2) : ℂ) • (bYᴴ * bY) := by
      change inclusion hXY ((-(1 / 2) : ℂ) • (bᴴ * b)) = _
      rw [inclusion_smul, inclusion_mul, inclusion_conjTranspose]
    rw [hlim_eq] at h1
    refine h1.congr fun t => ?_
    change inclusion hXY (((t : ℂ) ^ 2)⁻¹ • (N t - 1)) = _
    rw [inclusion_smul, inclusion_sub, inclusion_one]
  have hQ_lim : Tendsto (fun t : ℝ => ((t : ℂ) ^ 2)⁻¹ • Q t) (𝓝[>] 0)
      (𝓝 (bYᴴ * H * bY - (1 / 2 : ℂ) • (bYᴴ * bY * H + H * (bYᴴ * bY))
        - (g : ℂ) • (F * bY + bYᴴ * F) + ((g / 2 * κ : ℝ) : ℂ) • 1)) :=
    tendsto_krausChange bY H F g κ hNY_herm hNY0 hNY2
  have hre_lim : Tendsto (fun t : ℝ => (ω (ofLocal Y (((t : ℂ) ^ 2)⁻¹ • Q t))).re) (𝓝[>] 0)
      (𝓝 (ω (ofLocal Y (bYᴴ * H * bY - (1 / 2 : ℂ) • (bYᴴ * bY * H + H * (bYᴴ * bY))
        - (g : ℂ) • (F * bY + bYᴴ * F) + ((g / 2 * κ : ℝ) : ℂ) • 1))).re) := by
    have hcont : Continuous (fun A : Op Y => (ω (ofLocal Y A)).re) :=
      Complex.continuous_re.comp (LinearMap.continuous_of_finiteDimensional (stateLocal ω Y))
    exact (hcont.tendsto _).comp hQ_lim
  have hlim_nonneg :
      0 ≤ (ω (ofLocal Y (bYᴴ * H * bY - (1 / 2 : ℂ) • (bYᴴ * bY * H + H * (bYᴴ * bY))
        - (g : ℂ) • (F * bY + bYᴴ * F) + ((g / 2 * κ : ℝ) : ℂ) • 1))).re :=
    ge_of_tendsto hre_lim hQ_scaled_nonneg
  have hω_one : ω (ofLocal Y 1) = 1 := by
    have h1 : ∀ n, (P n * embed (fun y : Y => (D n).proj y) (1 : Op Y)).trace / (P n).trace = 1 := by
      intro n
      have htr_pos := (hP n).trace_pos ((D n).hamiltonian_isHermitian Δ)
      have htr_ne : (P n).trace ≠ 0 := fun h0 => by
        have hre := htr_pos.1
        rw [h0, Complex.zero_re] at hre
        exact lt_irrefl 0 hre
      rw [embed_one, Matrix.mul_one, div_self htr_ne]
    have htend : Tendsto
        (fun n => (P n * embed (fun y : Y => (D n).proj y) (1 : Op Y)).trace / (P n).trace)
        atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun n => (h1 n).symm
    exact tendsto_nhds_unique (hlim Y 1) htend
  have hL_ofLocal :
      ofLocal Y (bYᴴ * H * bY - (1 / 2 : ℂ) • (bYᴴ * bY * H + H * (bYᴴ * bY))
          - (g : ℂ) • (F * bY + bYᴴ * F) + ((g / 2 * κ : ℝ) : ℂ) • 1) =
        star (ofLocal X b) * commutatorH Δ (ofLocal X b)
          - (1 / 2 : ℂ) • commutatorH Δ (ofLocal X (bᴴ * b))
          - (g : ℂ) • (fieldObservable a h * ofLocal X b + star (ofLocal X b) * fieldObservable a h)
          + ((g / 2 * κ : ℝ) : ℂ) • ofLocal Y 1 := by
    rw [kraus_limit_rewrite bY H]
    have hbY_sq : bYᴴ * bY = inclusion hXY (bᴴ * b) := by
      change (inclusion hXY b)ᴴ * inclusion hXY b = _
      rw [← inclusion_conjTranspose, ← inclusion_mul]
    rw [map_add, map_sub, map_sub, map_smul, map_smul, map_smul,
      map_mul, map_add, map_mul, map_mul]
    have h1 : ofLocal Y (H * bY - bY * H) = commutatorH Δ (ofLocal X b) := by
      rw [patchHamiltonian_commutatorOn Δ hXY hY b, ofLocal_commutatorOn]
    have h2 : ofLocal Y (H * (bYᴴ * bY) - (bYᴴ * bY) * H) = commutatorH Δ (ofLocal X (bᴴ * b)) := by
      rw [hbY_sq, patchHamiltonian_commutatorOn Δ hXY hY (bᴴ * b), ofLocal_commutatorOn]
    have h3 : ofLocal Y F = fieldObservable a h := ofLocal_patchField a hXY hY hhX
    have h4 : ofLocal Y bY = ofLocal X b := ofLocal_inclusion hXY b
    have h5 : ofLocal Y bYᴴ = star (ofLocal X b) := by
      change ofLocal Y (star bY) = _
      rw [map_star, h4]
    rw [h1, h2, h3, h4, h5]
  have hre_symm : (ω (star (ofLocal X b) * fieldObservable a h)).re =
      (ω (fieldObservable a h * ofLocal X b)).re := by
    have h1 : ω (star (ofLocal X b) * fieldObservable a h) =
        inner ℂ (gnsVector ω (ofLocal X b)) (gnsVector ω (fieldObservable a h)) :=
      (inner_gnsVector ω (ofLocal X b) (fieldObservable a h)).symm
    have h2 : ω (fieldObservable a h * ofLocal X b) =
        inner ℂ (gnsVector ω (fieldObservable a h)) (gnsVector ω (ofLocal X b)) := by
      rw [inner_gnsVector, IsInfraredState.star_fieldObservable a hh]
    rw [h1, h2]
    calc (inner ℂ (gnsVector ω (ofLocal X b)) (gnsVector ω (fieldObservable a h))).re
        = ((starRingEnd ℂ) (inner ℂ (gnsVector ω (fieldObservable a h))
            (gnsVector ω (ofLocal X b)))).re := by rw [inner_conj_symm]
      _ = (inner ℂ (gnsVector ω (fieldObservable a h)) (gnsVector ω (ofLocal X b))).re :=
          Complex.conj_re _
  have hL_val :
      ω (ofLocal Y (bYᴴ * H * bY - (1 / 2 : ℂ) • (bYᴴ * bY * H + H * (bYᴴ * bY))
          - (g : ℂ) • (F * bY + bYᴴ * F) + ((g / 2 * κ : ℝ) : ℂ) • 1)) =
        ω (star (ofLocal X b) * commutatorH Δ (ofLocal X b))
          - (g : ℂ) * (ω (fieldObservable a h * ofLocal X b)
            + ω (star (ofLocal X b) * fieldObservable a h))
          + ((g / 2 * κ : ℝ) : ℂ) := by
    rw [hL_ofLocal, state_add, state_sub, state_sub, state_smul, state_smul, state_smul,
      state_add, hstat, hω_one]
    ring
  have hL_re :
      (ω (ofLocal Y (bYᴴ * H * bY - (1 / 2 : ℂ) • (bYᴴ * bY * H + H * (bYᴴ * bY))
          - (g : ℂ) • (F * bY + bYᴴ * F) + ((g / 2 * κ : ℝ) : ℂ) • 1))).re =
        (ω (star (ofLocal X b) * commutatorH Δ (ofLocal X b))).re
          - 2 * g * (ω (fieldObservable a h * ofLocal X b)).re
          + g / 2 * κ := by
    rw [hL_val]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [hre_symm]
    ring
  rw [hL_re, hb_eq] at hlim_nonneg
  exact hlim_nonneg

theorem IsPeriodicLimit.isInfraredState {Δ : ℝ} (hΔ : 0 ≤ Δ) {a : Comp} (hg : 0 < a.coupling Δ)
    {ω : State} (hω : IsPeriodicLimit Δ ω) : IsInfraredState Δ a ω := by
  exact
    { stationary := hω.commutatorH_eq_zero
      nonneg := hω.star_mul_commutatorH_nonneg
      translate := hω.translate
      conjugate := hω.conjugate
      kraus := fun _ hh B => hω.kraus_inequality hΔ hg hh B }

theorem statement31Part1 : Statement31Part1 := by
  intro Δ a hΔ hg ω hω h hh B
  refine ⟨?_, hω.kraus_inequality hΔ hg hh B, (hω.isInfraredState hΔ hg).norm_sq_le hg hh B⟩
  simpa using (RCLike.nonneg_iff.mp (hω.star_mul_commutatorH_nonneg B)).2

theorem statement31Part2 : Statement31Part2 := by
  intro Δ a hΔ hg ω hω
  have hI := hω.isInfraredState hΔ hg
  refine ⟨hI.isSelfAdjoint, hI.graph_eq, fun h hh => ?_⟩
  obtain ⟨μ, hμ, huniq, hIio, -, -⟩ := hI.exists_spectralMeasure (fieldObservable a h)
  obtain ⟨h0, hinv⟩ := hI.inverse_moment hg hh hμ
  exact ⟨μ, hμ, huniq, hIio, h0, hinv⟩

end HoneycombXXZ
