-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.JointMeasureAuxOp
public import HoneycombXXZ.JointMeasureAuxFourier

/-!
# Complex fields of finite support, their Laplacian, energy and spectral measure

For a complex field `w` of finite support the vector `∑_u w_u τ_u Ω` has the spectral measure
`∫ ŵ(k)† D(k, E) ŵ(k) dν(k, E)`. For the Laplacian of a real field this is the measure of the
inverse-moment bound; the real and the imaginary part of a complex field do not interfere, because
the state is real.
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder ENNReal
open Filter Topology MeasureTheory

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

section Fields

/-- The observable `∑_u w_u τ_u` of a complex field of finite support. -/
def siteObservable (a : Comp) : (Site →₀ ℂ) →ₗ[ℂ] LocalAlgebra :=
  Finsupp.linearCombination ℂ (staggeredAt a)

/-- The Fourier transform of a complex field of finite support. -/
def siteTransform (k : ℝ × ℝ) : (Site →₀ ℂ) →ₗ[ℂ] (Bool → ℂ) :=
  Finsupp.linearCombination ℂ fun u => Pi.single u.2 (phase k u.1)

theorem siteTransform_single (k : ℝ × ℝ) (u : Site) (z : ℂ) (α : Bool) :
    siteTransform k (Finsupp.single u z) α = if u.2 = α then z * phase k u.1 else 0 := by
  rw [siteTransform, Finsupp.linearCombination_single, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_zero]
  simp only [eq_comm]

theorem siteTransform_apply (k : ℝ × ℝ) (h : Site →₀ ℂ) (α : Bool) :
    siteTransform k h α = h.sum fun u z => if u.2 = α then z * phase k u.1 else 0 := by
  rw [siteTransform, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_zero]
  simp only [eq_comm]

/-- The neighbour of a site in the bond direction `α`. -/
def neighbour (u : Site) (α : Fin 3) : Site :=
  if u.2 then (u.1 - step α, false) else (u.1 + step α, true)

theorem neighbour_neighbour (u : Site) (α : Fin 3) : neighbour (neighbour u α) α = u := by
  rcases u with ⟨c, s⟩
  cases s <;> simp [neighbour]

/-- The graph Laplacian on complex fields of finite support. -/
def siteLaplacian : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun u =>
    (3 : ℂ) • Finsupp.single u 1 - ∑ α : Fin 3, Finsupp.single (neighbour u α) 1

theorem siteLaplacian_apply (h : Site →₀ ℂ) (v : Site) :
    siteLaplacian h v = 3 * h v - ∑ α : Fin 3, h (neighbour v α) := by
  have key : (Finsupp.lapply v).comp siteLaplacian =
      (3 : ℂ) • Finsupp.lapply (R := ℂ) (M := ℂ) v -
        ∑ α : Fin 3, Finsupp.lapply (R := ℂ) (M := ℂ) (neighbour v α) := by
    refine Finsupp.lhom_ext fun u z => ?_
    have hn : ∀ α : Fin 3, (Finsupp.single (neighbour u α) (1 : ℂ)) v =
        (Finsupp.single u (1 : ℂ)) (neighbour v α) := by
      intro α
      have h1 : neighbour u α = v ↔ u = neighbour v α :=
        ⟨fun h => by rw [← h, neighbour_neighbour], fun h => by rw [h, neighbour_neighbour]⟩
      simp only [Finsupp.single_apply, h1]
    have hz : ∀ v' : Site, (Finsupp.single u z) v' = z * (Finsupp.single u (1 : ℂ)) v' := by
      intro v'
      simp [Finsupp.single_apply]
    simp only [LinearMap.comp_apply, siteLaplacian, Finsupp.linearCombination_single, map_smul,
      map_sub, map_sum, Finsupp.lapply_apply, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, hn, smul_eq_mul, hz]
    rw [mul_sub, Finset.mul_sum]
    ring
  have h1 := DFunLike.congr_fun key h
  simpa [LinearMap.sub_apply, LinearMap.sum_apply] using h1

/-- The entries of the Bloch Laplacian. -/
theorem blochK_mulVec (k : ℝ × ℝ) (v : Bool → ℂ) :
    (blochK k *ᵥ v) false = 3 * v false - blochF k * v true ∧
      (blochK k *ᵥ v) true = 3 * v true - star (blochF k) * v false := by
  have h3 : ((3 : Matrix Bool Bool ℂ) *ᵥ v) = (3 : ℂ) • v := by
    rw [show (3 : Matrix Bool Bool ℂ) = (3 : ℂ) • 1 by
      ext i j; cases i <;> cases j <;> simp [Matrix.ofNat_apply], Matrix.smul_mulVec,
      Matrix.one_mulVec]
  constructor <;>
  · rw [blochK, Matrix.sub_mulVec, h3]
    simp [Matrix.mulVec, dotProduct, blochA]

theorem phase_neg_step (k : ℝ × ℝ) : ∑ α : Fin 3, phase k (-step α) = blochF k := by
  rw [Fin.sum_univ_three, blochF]
  simp [step, phase, Prod.neg_mk]

/-- The Fourier transform turns the graph Laplacian into the Bloch Laplacian. -/
theorem siteTransform_siteLaplacian (k : ℝ × ℝ) (h : Site →₀ ℂ) :
    siteTransform k (siteLaplacian h) = blochK k *ᵥ siteTransform k h := by
  have key : (siteTransform k).comp siteLaplacian =
      (blochK k).mulVecLin.comp (siteTransform k) := by
    refine Finsupp.lhom_ext fun u z => ?_
    have hF : (starRingEnd ℂ) (blochF k) = ∑ α : Fin 3, phase k (step α) := by
      rw [← phase_neg_step, map_sum]
      exact Finset.sum_congr rfl fun α _ => by rw [conj_phase, neg_neg]
    have h1 : siteTransform k (siteLaplacian (Finsupp.single u z)) =
        z • ((3 : ℂ) • siteTransform k (Finsupp.single u 1) -
          ∑ α : Fin 3, siteTransform k (Finsupp.single (neighbour u α) 1)) := by
      rw [siteLaplacian, Finsupp.linearCombination_single, map_smul, map_sub, map_smul, map_sum]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, Matrix.mulVecLin_apply]
    obtain ⟨h2, h3⟩ := blochK_mulVec k (siteTransform k (Finsupp.single u z))
    funext α
    rcases u with ⟨c, s⟩
    cases α
    · rw [h2]
      cases s
      · simp [siteTransform_single, neighbour]
        ring
      · have h4 : ∀ α : Fin 3, siteTransform k (Finsupp.single (neighbour (c, true) α) 1) false =
            phase k (-step α) * phase k c := fun α => by
          rw [siteTransform_single]
          simp [neighbour, sub_eq_add_neg, phase_add, mul_comm]
        change z * (3 * siteTransform k (Finsupp.single (c, true) 1) false -
          (∑ α : Fin 3, siteTransform k (Finsupp.single (neighbour (c, true) α) 1)) false) = _
        rw [Finset.sum_apply]
        simp_rw [h4]
        rw [← Finset.sum_mul, phase_neg_step, siteTransform_single, siteTransform_single,
          siteTransform_single]
        simp
        ring
    · rw [h3, Complex.star_def, hF]
      cases s
      · have h4 : ∀ α : Fin 3, siteTransform k (Finsupp.single (neighbour (c, false) α) 1) true =
            phase k (step α) * phase k c := fun α => by
          rw [siteTransform_single]
          simp [neighbour, phase_add, mul_comm]
        change z * (3 * siteTransform k (Finsupp.single (c, false) 1) true -
          (∑ α : Fin 3, siteTransform k (Finsupp.single (neighbour (c, false) α) 1)) true) = _
        rw [Finset.sum_apply]
        simp_rw [h4]
        rw [← Finset.sum_mul, siteTransform_single, siteTransform_single,
          siteTransform_single]
        simp
        ring
      · simp [siteTransform_single, neighbour]
        ring
  exact DFunLike.congr_fun key h

/-- The field observable of a real field. -/
theorem fieldObservable_eq (a : Comp) {h : Site → ℝ} {w : Site →₀ ℂ} (hw : ∀ u, w u = (h u : ℂ)) :
    fieldObservable a h = siteObservable a (siteLaplacian w) := by
  have h1 : ∀ u, ((laplacian h u : ℝ) : ℂ) = siteLaplacian w u := by
    intro u
    rw [siteLaplacian_apply, laplacian, hw]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hw, neighbour]
    split_ifs <;> rfl
  rw [fieldObservable, siteObservable, Finsupp.linearCombination_apply, Finsupp.sum]
  simp_rw [h1]
  refine finsum_eq_sum_of_support_subset _ fun u hu => ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  exact hu (by simp [h0])

/-- The difference of a field over the bonds in the direction `α`. -/
def bondDifference (α : Fin 3) : (Site →₀ ℂ) →ₗ[ℂ] (Cell →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun u =>
    if u.2 then -Finsupp.single (u.1 - step α) 1 else Finsupp.single u.1 1

theorem bondDifference_apply (α : Fin 3) (h : Site →₀ ℂ) (c : Cell) :
    bondDifference α h c = h (c, false) - h (c + step α, true) := by
  have key : (Finsupp.lapply c).comp (bondDifference α) =
      Finsupp.lapply (R := ℂ) (M := ℂ) ((c, false) : Site) -
        Finsupp.lapply (R := ℂ) (M := ℂ) ((c + step α, true) : Site) := by
    refine Finsupp.lhom_ext fun u z => ?_
    rcases u with ⟨d, s⟩
    cases s
    · simp [bondDifference, Finsupp.single_apply]
    · simp [bondDifference, Finsupp.single_apply, sub_eq_iff_eq_add]
  simpa using DFunLike.congr_fun key h

theorem cellTransform_bondDifference (k : ℝ × ℝ) (α : Fin 3) (h : Site →₀ ℂ) :
    cellTransform k (bondDifference α h) =
      siteTransform k h false - phase k (-step α) * siteTransform k h true := by
  have key : (cellTransform k).comp (bondDifference α) =
      (LinearMap.proj false).comp (siteTransform k) -
        phase k (-step α) • (LinearMap.proj true).comp (siteTransform k) := by
    refine Finsupp.lhom_ext fun u z => ?_
    rcases u with ⟨d, s⟩
    cases s
    · simp [bondDifference, cellTransform, siteTransform_single]
    · simp [bondDifference, cellTransform, siteTransform_single, sub_eq_add_neg, phase_add]
      ring
  exact DFunLike.congr_fun key h

/-- The energy density of a field in momentum space. -/
theorem star_dotProduct_blochK (k : ℝ × ℝ) (h : Site →₀ ℂ) :
    star (siteTransform k h) ⬝ᵥ blochK k *ᵥ siteTransform k h =
      ((∑ α, ‖cellTransform k (bondDifference α h)‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := blochK_mulVec k (siteTransform k h)
  have h3 : ∀ α, ((‖cellTransform k (bondDifference α h)‖ ^ 2 : ℝ) : ℂ) =
      star (siteTransform k h false) * siteTransform k h false
        + star (siteTransform k h true) * siteTransform k h true
        - star (siteTransform k h false) * siteTransform k h true * phase k (-step α)
        - star (siteTransform k h true) * siteTransform k h false *
            (starRingEnd ℂ) (phase k (-step α)) := by
    intro α
    have h4 : (starRingEnd ℂ) (phase k (-step α)) * phase k (-step α) = 1 := by
      rw [Complex.conj_mul', phase_norm]
      norm_num
    push_cast
    rw [← Complex.conj_mul', cellTransform_bondDifference, map_sub, map_mul, Complex.star_def]
    linear_combination (starRingEnd ℂ) (siteTransform k h true) * siteTransform k h true * h4
  rw [Complex.ofReal_sum]
  simp_rw [h3]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← map_sum, phase_neg_step, Finset.sum_const]
  simp only [dotProduct, Fintype.sum_bool, h1, h2, Pi.star_apply, Complex.star_def,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **Parseval for the energy**: the energies of the real and the imaginary part of a field. -/
theorem integral_energy (h : Site →₀ ℂ) :
    Integrable (fun k => (star (siteTransform k h) ⬝ᵥ blochK k *ᵥ siteTransform k h).re) bzMeasure ∧
      ∫ k, (star (siteTransform k h) ⬝ᵥ blochK k *ᵥ siteTransform k h).re ∂bzMeasure =
        fieldEnergy (fun u => (h u).re) + fieldEnergy (fun u => (h u).im) := by
  simp_rw [star_dotProduct_blochK, Complex.ofReal_re]
  have hi := fun α => integral_norm_cellTransform_sq (bondDifference α h)
  refine ⟨integrable_finsetSum _ fun α _ => (hi α).1, ?_⟩
  rw [integral_finsetSum _ fun α _ => (hi α).1]
  -- a finite set of cells with all the bonds
  let T : Finset Cell := Finset.univ.biUnion fun α : Fin 3 => (bondDifference α h).support
  have hT : ∀ (b : Cell × Fin 3), b ∉ (T ×ˢ Finset.univ : Finset (Cell × Fin 3)) →
      h (b.1, false) - h (b.1 + step b.2, true) = 0 := by
    intro b hb
    rw [← bondDifference_apply]
    by_contra h0
    exact hb (Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr
      ⟨b.2, Finset.mem_univ _, Finsupp.mem_support_iff.mpr h0⟩, Finset.mem_univ _⟩)
  have hE : ∀ f : ℂ →+ ℝ, fieldEnergy (fun u => f (h u)) = ∑ b ∈ T ×ˢ Finset.univ,
      (f (h (b.1, false)) - f (h (b.1 + step b.2, true))) ^ 2 := by
    intro f
    refine finsum_eq_sum_of_support_subset _ fun b hb => ?_
    by_contra h0
    refine hb ?_
    change (f (h (b.1, false)) - f (h (b.1 + step b.2, true))) ^ 2 = 0
    rw [← map_sub, hT b h0, map_zero, zero_pow two_ne_zero]
  rw [show (fun u => (h u).re) = fun u => Complex.reAddGroupHom (h u) from rfl,
    show (fun u => (h u).im) = fun u => Complex.imAddGroupHom (h u) from rfl, hE, hE,
    ← Finset.sum_add_distrib, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [(hi α).2, finsum_eq_sum_of_support_subset (s := T)]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [bondDifference_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change _ = ((h (c, false)).re - (h (c + step α, true)).re) ^ 2
      + ((h (c, false)).im - (h (c + step α, true)).im) ^ 2
    rw [Complex.sub_re, Complex.sub_im]
    ring
  · intro c hc
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ _, ?_⟩)
    rw [Finsupp.mem_support_iff]
    intro h0
    exact hc (by simp [h0])

end Fields

section Reality

/-- A field with real values. -/
def IsRealField (w : Site →₀ ℂ) : Prop := ∀ u, (starRingEnd ℂ) (w u) = w u

theorem IsRealField.siteLaplacian {w : Site →₀ ℂ} (hw : IsRealField w) :
    IsRealField (siteLaplacian w) := by
  intro u
  rw [siteLaplacian_apply, map_sub, map_mul, map_sum, hw]
  simp_rw [hw _]
  rw [Complex.conj_ofNat]

theorem conjugate_staggeredAt (a : Comp) (u : Site) :
    LocalAlgebra.conjugate (staggeredAt a u) = staggeredAt a u := by
  rw [staggeredAt, conjugate_smul, conjugate_spinAt, Complex.conj_ofReal, ite_eq_right, one_smul]
  cases a <;> simp [Comp.axis]

theorem IsRealField.conjugate {w : Site →₀ ℂ} (hw : IsRealField w) (a : Comp) :
    LocalAlgebra.conjugate (siteObservable a w) = siteObservable a w := by
  rw [siteObservable, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [conjugate_smul, hw, conjugate_staggeredAt]

variable {Δ : ℝ} {a : Comp} {ω : State}

/-- For real observables the matrix elements of the resolvent are symmetric. -/
theorem IsInfraredState.inner_resolvent_symm (hω : IsInfraredState Δ a ω)
    {S : ℂ → GNS ω →L[ℂ] GNS ω}
    (hS : ∀ z : ℂ, z.im ≠ 0 → ∀ x, ∃ φ : (gnsHamiltonian ω Δ).domain,
      (φ : GNS ω) = S z x ∧ gnsHamiltonian ω Δ φ - z • (φ : GNS ω) = x) {z : ℂ} (hz : z.im ≠ 0)
    {A B : LocalAlgebra} (hA : LocalAlgebra.conjugate A = A) (hB : LocalAlgebra.conjugate B = B) :
    ⟪gnsVector ω A, S z (gnsVector ω B)⟫_ℂ = ⟪gnsVector ω B, S z (gnsVector ω A)⟫_ℂ := by
  obtain ⟨V, hV, hVT⟩ := hω.exists_conjugation
  have hz' : ((starRingEnd ℂ) z).im ≠ 0 := by simpa using hz
  -- the conjugation is antiunitary
  have hinner : ∀ x y : GNS ω, ⟪V x, V y⟫_ℂ = (starRingEnd ℂ) ⟪x, y⟫_ℂ := by
    intro x y
    refine (denseRange_gnsVector ω).induction_on₂ (p := fun x y =>
      ⟪V x, V y⟫_ℂ = (starRingEnd ℂ) ⟪x, y⟫_ℂ) ?_ (fun C D => ?_) x y
    · exact isClosed_eq
        ((V.continuous.comp continuous_fst).inner (V.continuous.comp continuous_snd))
        (Complex.continuous_conj.comp (continuous_fst.inner continuous_snd))
    · rw [hV, hV, inner_gnsVector, inner_gnsVector, ← conjugate_star, ← map_mul, hω.conjugate]
  obtain ⟨φ, h1, h2⟩ := hS z hz (gnsVector ω B)
  obtain ⟨φ', h3, h4⟩ := hVT φ
  obtain ⟨χ, h5, h6⟩ := hS z hz (gnsVector ω A)
  -- the conjugate of the solution for `z` is the solution for the conjugate of `z`
  have h7 : gnsHamiltonian ω Δ φ' - (starRingEnd ℂ) z • (φ' : GNS ω) = gnsVector ω B := by
    rw [h4, h3, ← map_smulₛₗ, ← map_sub, h2, hV, hB]
  rw [← h1, ← h5]
  calc ⟪gnsVector ω A, (φ : GNS ω)⟫_ℂ
      = (starRingEnd ℂ) ⟪gnsVector ω A, (φ' : GNS ω)⟫_ℂ := by
        rw [h3]
        conv_rhs => rw [← hA, ← hV, hinner, Complex.conj_conj]
    _ = ⟪(φ' : GNS ω), gnsVector ω A⟫_ℂ := inner_conj_symm _ _
    _ = ⟪gnsVector ω B, (χ : GNS ω)⟫_ℂ := by
        rw [← h6, ← h7, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
          Complex.conj_conj, hω.symmetric]

end Reality

section FieldMeasure

variable {Δ : ℝ} {a : Comp} {ω : State} {ν : Measure ((ℝ × ℝ) × ℝ)}
  {D : (ℝ × ℝ) × ℝ → Matrix Bool Bool ℂ}

/-- The density `ŵ(k)† D(k, E) ŵ'(k)`. -/
def fieldForm (D : (ℝ × ℝ) × ℝ → Matrix Bool Bool ℂ) (w w' : Site →₀ ℂ) (p : (ℝ × ℝ) × ℝ) : ℂ :=
  star (siteTransform p.1 w) ⬝ᵥ D p *ᵥ siteTransform p.1 w'

theorem exists_bound_siteTransform (w : Site →₀ ℂ) (α : Bool) :
    (Continuous fun k => siteTransform k w α) ∧ ∃ C : ℝ, ∀ k, ‖siteTransform k w α‖ ≤ C := by
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨by simpa using continuous_const, 0, fun k => by simp⟩
  | add f g hf hg =>
    obtain ⟨h1, C, hC⟩ := hf
    obtain ⟨h2, C', hC'⟩ := hg
    refine ⟨(h1.add h2).congr fun k => by rw [map_add]; rfl, C + C', fun k => ?_⟩
    rw [map_add, Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (hC k) (hC' k))
  | single u z =>
    simp only [siteTransform_single]
    by_cases h : u.2 = α
    · simp only [ite_eq_left h]
      refine ⟨continuous_const.mul (continuous_phase _), ‖z‖, fun k => ?_⟩
      rw [norm_mul, phase_norm, mul_one]
    · simp only [ite_eq_right h]
      exact ⟨continuous_const, 0, fun k => by simp⟩

theorem fieldForm_eq (w w' : Site →₀ ℂ) (p : (ℝ × ℝ) × ℝ) : fieldForm D w w' p =
    ∑ α, ∑ β, star (siteTransform p.1 w α) * (siteTransform p.1 w' β * D p α β) := by
  simp only [fieldForm, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

theorem integrable_fieldForm (hD : IsJointSpectralMeasure ω Δ a ν D) (w w' : Site →₀ ℂ) :
    Integrable (fieldForm D w w') ν := by
  have h : fieldForm D w w' = fun p => ∑ α, ∑ β, star (siteTransform p.1 w α) *
      (siteTransform p.1 w' β * D p α β) := funext fun p => fieldForm_eq w w' p
  rw [h]
  refine integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => ?_
  obtain ⟨h1, C, hC⟩ := exists_bound_siteTransform w α
  obtain ⟨h2, C', hC'⟩ := exists_bound_siteTransform w' β
  refine Integrable.bdd_mul (c := C) (Integrable.bdd_mul (c := C') (hD.integrable α β) ?_ ?_) ?_ ?_
  · exact (h2.comp continuous_fst).aestronglyMeasurable
  · exact .of_forall fun p => hC' p.1
  · exact (continuous_star.comp (h1.comp continuous_fst)).aestronglyMeasurable
  · exact .of_forall fun p => by rw [norm_star]; exact hC p.1

theorem integrable_resolvent_mul (hD : IsJointSpectralMeasure ω Δ a ν D) {z : ℂ} (hz : z.im ≠ 0)
    (w w' : Site →₀ ℂ) : Integrable (fun p => ((p.2 : ℂ) - z)⁻¹ * fieldForm D w w' p) ν := by
  refine Integrable.bdd_mul (c := |z.im|⁻¹) (integrable_fieldForm hD w w') ?_
    (.of_forall fun p => norm_resolvent_le _ hz)
  exact (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ => ((p.2 : ℂ) - z)⁻¹).aestronglyMeasurable

theorem translate_staggeredAt' (a : Comp) (R : Cell) (u : Site) :
    LocalAlgebra.translate R (staggeredAt a u) = staggeredAt a (u.1 + R, u.2) := by
  rw [staggeredAt, map_smul, translate_spinAt, staggeredAt]

/-- Matrix elements of the resolvent between staggered spins. -/
theorem IsInfraredState.inner_staggered (hω : IsInfraredState Δ a ω)
    (hD : IsJointSpectralMeasure ω Δ a ν D) {U : Cell → GNS ω →L[ℂ] GNS ω}
    {S : ℂ → GNS ω →L[ℂ] GNS ω} (hUS : IsResolventFamily U S)
    (hU : ∀ R A, U R (gnsVector ω A) = gnsVector ω (LocalAlgebra.translate R A))
    (hS : ∀ z : ℂ, z.im ≠ 0 → ∀ x, ∃ φ : (gnsHamiltonian ω Δ).domain,
      (φ : GNS ω) = S z x ∧ gnsHamiltonian ω Δ φ - z • (φ : GNS ω) = x) {z : ℂ} (hz : z.im ≠ 0)
    (u v : Site) :
    ⟪gnsVector ω (staggeredAt a u), S z (gnsVector ω (staggeredAt a v))⟫_ℂ =
      ∫ p, phase p.1 (v.1 - u.1) * ((p.2 : ℂ) - z)⁻¹ * D p u.2 v.2 ∂ν := by
  have h1 : gnsVector ω (staggeredAt a u) = U u.1 (gnsVector ω (staggeredAt a ((0, 0), u.2))) := by
    rw [hU, translate_staggeredAt]
  have h2 : gnsVector ω (staggeredAt a v) =
      U u.1 (gnsVector ω (staggeredAt a (v.1 - u.1, v.2))) := by
    rw [hU, translate_staggeredAt', sub_add_cancel]
  have h3 : ∀ x y, ⟪U u.1 x, U u.1 y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro x y
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hUS.star_translation, ← mul_apply_eq_comp, ← hUS.map_add, neg_add_cancel,
      hUS.map_zero, one_apply_eq_self]
  have h4 : ∀ x, S z (U u.1 x) = U u.1 (S z x) := fun x =>
    (congrArg (fun B => B x) (hUS.commute u.1 z hz)).symm
  rw [h1, h2, h4, h3]
  obtain ⟨φ, h5, h6⟩ := hD.resolvent z hz (v.1 - u.1) u.2 v.2
  obtain ⟨φ', h7, h8⟩ := hS z hz (gnsVector ω (staggeredAt a (v.1 - u.1, v.2)))
  rw [← h7, ← hω.eq_of_resolvent hz (h5.trans h8.symm)]
  exact h6

/-- Matrix elements of the resolvent between the vectors of two fields. -/
theorem IsInfraredState.inner_siteObservable (hω : IsInfraredState Δ a ω)
    (hD : IsJointSpectralMeasure ω Δ a ν D) {U : Cell → GNS ω →L[ℂ] GNS ω}
    {S : ℂ → GNS ω →L[ℂ] GNS ω} (hUS : IsResolventFamily U S)
    (hU : ∀ R A, U R (gnsVector ω A) = gnsVector ω (LocalAlgebra.translate R A))
    (hS : ∀ z : ℂ, z.im ≠ 0 → ∀ x, ∃ φ : (gnsHamiltonian ω Δ).domain,
      (φ : GNS ω) = S z x ∧ gnsHamiltonian ω Δ φ - z • (φ : GNS ω) = x) {z : ℂ} (hz : z.im ≠ 0)
    (w w' : Site →₀ ℂ) :
    ⟪gnsVector ω (siteObservable a w), S z (gnsVector ω (siteObservable a w'))⟫_ℂ =
      ∫ p, ((p.2 : ℂ) - z)⁻¹ * fieldForm D w w' p ∂ν := by
  induction w using Finsupp.induction_linear with
  | zero => simp [fieldForm]
  | add f g hf hg =>
    rw [map_add, map_add, inner_add_left, hf, hg,
      ← integral_add (integrable_resolvent_mul hD hz f w') (integrable_resolvent_mul hD hz g w')]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [fieldForm, map_add, star_add, add_dotProduct, mul_add]
  | single u c =>
    induction w' using Finsupp.induction_linear with
    | zero => simp [fieldForm]
    | add f g hf hg =>
      rw [map_add, map_add, map_add, inner_add_right, hf, hg, ← integral_add
        (integrable_resolvent_mul hD hz _ f) (integrable_resolvent_mul hD hz _ g)]
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [fieldForm, map_add, Matrix.mulVec_add, dotProduct_add, mul_add]
    | single v c' =>
      rw [siteObservable, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        map_smul, map_smul, map_smul, inner_smul_left, inner_smul_right,
        hω.inner_staggered hD hUS hU hS hz, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun p => ?_)
      have h1 : fieldForm D (Finsupp.single u c) (Finsupp.single v c') p =
          star (c * phase p.1 u.1) * (c' * phase p.1 v.1 * D p u.2 v.2) := by
        rw [fieldForm_eq, Finset.sum_eq_single_of_mem u.2 (Finset.mem_univ _),
          Finset.sum_eq_single_of_mem v.2 (Finset.mem_univ _)]
        · simp only [siteTransform_single, ite_eq_left]
        · intro β _ hβ
          simp [siteTransform_single, ite_eq_right hβ.symm]
        · intro α _ hα
          simp [siteTransform_single, ite_eq_right hα.symm]
      simp only [h1, sub_eq_add_neg, phase_add, Complex.star_def, map_mul, conj_phase]
      ring

/-- The spectral measure of the vector of a field. -/
def fieldMeasure (ν : Measure ((ℝ × ℝ) × ℝ)) (D : (ℝ × ℝ) × ℝ → Matrix Bool Bool ℂ)
    (w : Site →₀ ℂ) : Measure ℝ :=
  (ν.withDensity fun p => ENNReal.ofReal (fieldForm D w w p).re).map Prod.snd

theorem fieldForm_nonneg (hD : IsJointSpectralMeasure ω Δ a ν D) (w : Site →₀ ℂ)
    (p : (ℝ × ℝ) × ℝ) : 0 ≤ fieldForm D w w p :=
  (hD.posSemidef p).dotProduct_mulVec_nonneg _

theorem isFiniteMeasure_fieldMeasure (hD : IsJointSpectralMeasure ω Δ a ν D) (w : Site →₀ ℂ) :
    IsFiniteMeasure (fieldMeasure ν D w) := by
  have h1 : IsFiniteMeasure (ν.withDensity fun p => ENNReal.ofReal (fieldForm D w w p).re) :=
    isFiniteMeasure_withDensity_ofReal (integrable_fieldForm hD w w).re.2
  unfold fieldMeasure
  infer_instance

theorem integral_fieldMeasure (hD : IsJointSpectralMeasure ω Δ a ν D) (w : Site →₀ ℂ) (z : ℂ) :
    ∫ E, ((E : ℂ) - z)⁻¹ ∂(fieldMeasure ν D w) = ∫ p, ((p.2 : ℂ) - z)⁻¹ * fieldForm D w w p ∂ν := by
  have hm : AEMeasurable (fun p => ENNReal.ofReal (fieldForm D w w p).re) ν :=
    (integrable_fieldForm hD w w).re.1.aemeasurable.ennreal_ofReal
  rw [fieldMeasure, integral_map measurable_snd.aemeasurable (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul₀ hm (.of_forall fun p => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  obtain ⟨h1, h2⟩ := Complex.nonneg_iff.mp (fieldForm_nonneg hD w p)
  have h3 : fieldForm D w w p = ((fieldForm D w w p).re : ℂ) := Complex.ext rfl (by simp [← h2])
  change (ENNReal.ofReal (fieldForm D w w p).re).toReal • ((p.2 : ℂ) - z)⁻¹ = _
  rw [ENNReal.toReal_ofReal h1, Complex.real_smul, ← h3, mul_comm]

/-- The spectral measure of the vector of a field. -/
theorem IsInfraredState.isSpectralMeasure_field (hω : IsInfraredState Δ a ω)
    (hD : IsJointSpectralMeasure ω Δ a ν D) (w : Site →₀ ℂ) :
    IsSpectralMeasure (gnsHamiltonian ω Δ) (gnsVector ω (siteObservable a w))
      (fieldMeasure ν D w) := by
  obtain ⟨U, S, hUS, hU, hS⟩ := hω.exists_resolventFamily
  refine ⟨isFiniteMeasure_fieldMeasure hD w, fun z hz => ?_⟩
  obtain ⟨φ, h1, h2⟩ := hS z hz (gnsVector ω (siteObservable a w))
  exact ⟨φ, h2, by rw [h1, hω.inner_siteObservable hD hUS hU hS hz, integral_fieldMeasure hD]⟩

theorem integrable_resolvent (μ : Measure ℝ) [IsFiniteMeasure μ] {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun E : ℝ => ((E : ℂ) - z)⁻¹) μ :=
  Integrable.of_bound (by fun_prop : Measurable fun E : ℝ => ((E : ℂ) - z)⁻¹).aestronglyMeasurable
    |z.im|⁻¹ (.of_forall fun E => norm_resolvent_le E hz)

/-- **The real and the imaginary part of a field do not interfere.** -/
theorem IsInfraredState.fieldMeasure_add (hω : IsInfraredState Δ a ω)
    (hD : IsJointSpectralMeasure ω Δ a ν D) {w w' : Site →₀ ℂ} (hw : IsRealField w)
    (hw' : IsRealField w') :
    fieldMeasure ν D (w + Complex.I • w') = fieldMeasure ν D w + fieldMeasure ν D w' := by
  obtain ⟨μ, -, huniq, -⟩ := hω.exists_spectralMeasure (siteObservable a (w + Complex.I • w'))
  rw [huniq _ (hω.isSpectralMeasure_field hD _)]
  refine (huniq _ ?_).symm
  have hfin := isFiniteMeasure_fieldMeasure hD w
  have hfin' := isFiniteMeasure_fieldMeasure hD w'
  obtain ⟨U, S, hUS, hU, hS⟩ := hω.exists_resolventFamily
  refine ⟨inferInstance, fun z hz => ?_⟩
  obtain ⟨φ, h1, h2⟩ := hS z hz (gnsVector ω (siteObservable a (w + Complex.I • w')))
  refine ⟨φ, h2, ?_⟩
  rw [integral_add_measure (integrable_resolvent _ hz) (integrable_resolvent _ hz),
    integral_fieldMeasure hD, integral_fieldMeasure hD,
    ← hω.inner_siteObservable hD hUS hU hS hz, ← hω.inner_siteObservable hD hUS hU hS hz, h1]
  have h3 := hω.inner_resolvent_symm hS hz (hw.conjugate a) (hw'.conjugate a)
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_I, h3]
  linear_combination -⟪gnsVector ω (siteObservable a w'),
    S z (gnsVector ω (siteObservable a w'))⟫_ℂ * Complex.I_sq

/-- The inverse moment of the measure of a real field. -/
theorem IsInfraredState.lintegral_fieldMeasure_le (hω : IsInfraredState Δ a ω)
    (hg : 0 < a.coupling Δ) (hD : IsJointSpectralMeasure ω Δ a ν D) {h : Site → ℝ} {w : Site →₀ ℂ}
    (hw : ∀ u, w u = (h u : ℂ)) :
    ∫⁻ E, (ENNReal.ofReal E)⁻¹ ∂(fieldMeasure ν D (siteLaplacian w)) ≤
      ENNReal.ofReal (fieldEnergy h / (2 * a.coupling Δ)) := by
  have hh : h.support.Finite := w.support.finite_toSet.subset fun u hu => by
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hw]
    exact Complex.ofReal_ne_zero.mpr hu
  refine (hω.inverse_moment hg hh ?_).2
  rw [fieldObservable_eq a hw]
  exact hω.isSpectralMeasure_field hD _

theorem fieldEnergy_nonneg' (h : Site → ℝ) : 0 ≤ fieldEnergy h :=
  IsInfraredState.fieldEnergy_nonneg h

/-- **The inverse-moment bound for complex fields.** -/
theorem IsInfraredState.lintegral_inverse_field_le (hω : IsInfraredState Δ a ω)
    (hg : 0 < a.coupling Δ) (hD : IsJointSpectralMeasure ω Δ a ν D) (h : Site →₀ ℂ) :
    2 * ∫⁻ p, ENNReal.ofReal (star (blochK p.1 *ᵥ siteTransform p.1 h) ⬝ᵥ
          D p *ᵥ (blochK p.1 *ᵥ siteTransform p.1 h)).re / ENNReal.ofReal p.2 ∂ν
      ≤ ENNReal.ofReal (∫ k, (star (siteTransform k h) ⬝ᵥ
          blochK k *ᵥ siteTransform k h).re / a.coupling Δ ∂bzMeasure) := by
  -- the real and the imaginary part of the field
  let h₁ : Site →₀ ℂ := h.mapRange (fun z => (z.re : ℂ)) (by simp)
  let h₂ : Site →₀ ℂ := h.mapRange (fun z => (z.im : ℂ)) (by simp)
  have e₁ : ∀ u, h₁ u = ((h u).re : ℂ) := fun u => Finsupp.mapRange_apply ..
  have e₂ : ∀ u, h₂ u = ((h u).im : ℂ) := fun u => Finsupp.mapRange_apply ..
  have hsplit : h = h₁ + Complex.I • h₂ := by
    ext u
    rw [Finsupp.add_apply, Finsupp.smul_apply, e₁, e₂, smul_eq_mul, mul_comm]
    exact (Complex.re_add_im _).symm
  have r₁ : IsRealField h₁ := fun u => by rw [e₁, Complex.conj_ofReal]
  have r₂ : IsRealField h₂ := fun u => by rw [e₂, Complex.conj_ofReal]
  -- the left side is an integral over the spectral measure
  have hleft : ∫⁻ p, ENNReal.ofReal (star (blochK p.1 *ᵥ siteTransform p.1 h) ⬝ᵥ
          D p *ᵥ (blochK p.1 *ᵥ siteTransform p.1 h)).re / ENNReal.ofReal p.2 ∂ν =
      ∫⁻ E, (ENNReal.ofReal E)⁻¹ ∂(fieldMeasure ν D (siteLaplacian h)) := by
    have hm : AEMeasurable (fun p => ENNReal.ofReal
        (fieldForm D (siteLaplacian h) (siteLaplacian h) p).re) ν :=
      (integrable_fieldForm hD _ _).re.1.aemeasurable.ennreal_ofReal
    rw [fieldMeasure, lintegral_map (by fun_prop) measurable_snd,
      lintegral_withDensity_eq_lintegral_mul₀ hm (by fun_prop)]
    refine lintegral_congr fun p => ?_
    simp only [Pi.mul_apply, fieldForm, siteTransform_siteLaplacian, div_eq_mul_inv]
  rw [hleft]
  have hsum : fieldMeasure ν D (siteLaplacian h) =
      fieldMeasure ν D (siteLaplacian h₁) + fieldMeasure ν D (siteLaplacian h₂) := by
    conv_lhs => rw [hsplit]
    rw [map_add, map_smul, hω.fieldMeasure_add hD r₁.siteLaplacian r₂.siteLaplacian]
  rw [hsum, lintegral_add_measure, integral_div, (integral_energy h).2]
  have b₁ := hω.lintegral_fieldMeasure_le hg hD e₁
  have b₂ := hω.lintegral_fieldMeasure_le hg hD e₂
  refine (mul_le_mul_right (add_le_add b₁ b₂) 2).trans_eq ?_
  have n₁ := fieldEnergy_nonneg' fun u => (h u).re
  have n₂ := fieldEnergy_nonneg' fun u => (h u).im
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two]
  congr 1
  field_simp

end FieldMeasure

section Polarization

variable {Δ : ℝ} {a : Comp} {ω : State} {ν : Measure ((ℝ × ℝ) × ℝ)}
  {D : (ℝ × ℝ) × ℝ → Matrix Bool Bool ℂ}

/-- Every trigonometric polynomial times a fixed polarization is the transform of a field. -/
theorem exists_siteTransform_eq (c : Bool → ℂ) (d : Cell →₀ ℂ) :
    ∃ h : Site →₀ ℂ, ∀ k, siteTransform k h = cellTransform k d • c := by
  induction d using Finsupp.induction_linear with
  | zero => exact ⟨0, fun k => by simp⟩
  | add f g hf hg =>
    obtain ⟨h, hh⟩ := hf
    obtain ⟨h', hh'⟩ := hg
    exact ⟨h + h', fun k => by rw [map_add, map_add, hh, hh', add_smul]⟩
  | single R z =>
    refine ⟨Finsupp.single (R, false) (z * c false) + Finsupp.single (R, true) (z * c true),
      fun k => ?_⟩
    funext α
    rw [map_add, Pi.add_apply, siteTransform_single, siteTransform_single, cellTransform,
      Finsupp.linearCombination_single]
    cases α <;> simp <;> ring

/-- The quadratic form of a matrix at a multiple of a vector. -/
theorem quadratic_smul (M : Matrix Bool Bool ℂ) (q : ℂ) (v : Bool → ℂ) :
    (star (q • v) ⬝ᵥ M *ᵥ (q • v)).re = ‖q‖ ^ 2 * (star v ⬝ᵥ M *ᵥ v).re := by
  rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem ae_mem_brillouin : ∀ᵐ k ∂bzMeasure, k ∈ brillouin :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_brillouin) _

/-- **The two-band infrared bound** from the inverse-moment bound for all complex fields. -/
theorem IsInfraredState.infrared_bound_aux (hω : IsInfraredState Δ a ω)
    (hg : 0 < a.coupling Δ) (hD : IsJointSpectralMeasure ω Δ a ν D)
    (c : Bool → ℂ) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    2 * ∫⁻ p in S ×ˢ Set.univ, ENNReal.ofReal (star (blochK p.1 *ᵥ c) ⬝ᵥ
          D p *ᵥ (blochK p.1 *ᵥ c)).re / ENNReal.ofReal p.2 ∂ν
      ≤ ENNReal.ofReal (∫ k in S, (star c ⬝ᵥ blochK k *ᵥ c).re / a.coupling Δ ∂bzMeasure) := by
  let F : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (star (blochK p.1 *ᵥ c) ⬝ᵥ
    D p *ᵥ (blochK p.1 *ᵥ c)).re / ENNReal.ofReal p.2
  let r : ℝ × ℝ → ℝ := fun k => (star c ⬝ᵥ blochK k *ᵥ c).re / a.coupling Δ
  -- the constant field with the polarization `c`
  obtain ⟨h₀, hh₀⟩ := exists_siteTransform_eq c (Finsupp.single 0 1)
  have hc : ∀ k, siteTransform k h₀ = c := fun k => by
    rw [hh₀, cellTransform, Finsupp.linearCombination_single, phase_zero, one_smul, one_smul]
  have hF : AEMeasurable F ν := by
    have h1 : AEMeasurable (fun p => ENNReal.ofReal
        (fieldForm D (siteLaplacian h₀) (siteLaplacian h₀) p).re) ν :=
      (integrable_fieldForm hD _ _).re.1.aemeasurable.ennreal_ofReal
    have h2 : F = fun p => ENNReal.ofReal
        (fieldForm D (siteLaplacian h₀) (siteLaplacian h₀) p).re / ENNReal.ofReal p.2 := by
      funext p
      simp only [F, fieldForm, siteTransform_siteLaplacian, hc]
    rw [h2]
    exact h1.div (by fun_prop)
  have hr : Integrable r bzMeasure := by
    have h1 := (integral_energy h₀).1.div_const (a.coupling Δ)
    simpa only [hc] using h1
  have hr0 : ∀ k, 0 ≤ r k := fun k => by
    have h1 := star_dotProduct_blochK k h₀
    rw [hc] at h1
    refine div_nonneg ?_ hg.le
    rw [h1, Complex.ofReal_re]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the inequality for the square of a trigonometric polynomial
  have key : ∀ d : Cell →₀ ℂ, 2 * ∫⁻ p, ENNReal.ofReal (‖cellTransform p.1 d‖ ^ 2) * F p ∂ν ≤
      ∫⁻ k, ENNReal.ofReal (‖cellTransform k d‖ ^ 2) * ENNReal.ofReal (r k) ∂bzMeasure := by
    intro d
    obtain ⟨h, hh⟩ := exists_siteTransform_eq c d
    have h1 := hω.lintegral_inverse_field_le hg hD h
    have h2 := (integral_energy h).1.div_const (a.coupling Δ)
    simp only [hh, Matrix.mulVec_smul (blochK _), quadratic_smul] at h1
    have h3 : ∀ k, (star (cellTransform k d • c) ⬝ᵥ cellTransform k d • (blochK k *ᵥ c)).re =
        ‖cellTransform k d‖ ^ 2 * (star c ⬝ᵥ blochK k *ᵥ c).re := fun k => by
      rw [← Matrix.mulVec_smul, quadratic_smul]
    simp only [hh, Matrix.mulVec_smul (blochK _)] at h2
    simp only [h3, mul_div_assoc] at h1 h2
    rw [ofReal_integral_eq_lintegral_ofReal h2
      (.of_forall fun k => mul_nonneg (sq_nonneg _) (hr0 k))] at h1
    simpa only [ENNReal.ofReal_mul (sq_nonneg _), mul_div_assoc] using h1
  -- the two measures on the torus
  let P : Measure MomentumTorus :=
    ((2 : ℝ≥0∞) • ν.withDensity F).map fun p => toTorus p.1
  let Q : Measure MomentumTorus := (bzMeasure.withDensity fun k => ENNReal.ofReal (r k)).map toTorus
  have hmap : Measurable fun p : (ℝ × ℝ) × ℝ => toTorus p.1 :=
    measurable_toTorus.comp measurable_fst
  have hrm : AEMeasurable (fun k => ENNReal.ofReal (r k)) bzMeasure :=
    hr.1.aemeasurable.ennreal_ofReal
  have hP : ∀ f : MomentumTorus → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂P = 2 * ∫⁻ p, f (toTorus p.1) * F p ∂ν := by
    intro f hf
    rw [lintegral_map hf hmap, lintegral_smul_measure,
      lintegral_withDensity_eq_lintegral_mul₀ hF (show AEMeasurable
        (fun p : (ℝ × ℝ) × ℝ => f (toTorus p.1)) ν from (hf.comp hmap).aemeasurable), smul_eq_mul]
    simp only [Pi.mul_apply, mul_comm]
  have hQ : ∀ f : MomentumTorus → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂Q = ∫⁻ k, f (toTorus k) * ENNReal.ofReal (r k) ∂bzMeasure := by
    intro f hf
    rw [lintegral_map hf measurable_toTorus,
      lintegral_withDensity_eq_lintegral_mul₀ hrm (show AEMeasurable
        (fun k => f (toTorus k)) bzMeasure from (hf.comp measurable_toTorus).aemeasurable)]
    simp only [Pi.mul_apply, mul_comm]
  have hQfin : IsFiniteMeasure Q := by
    have h1 : IsFiniteMeasure (bzMeasure.withDensity fun k => ENNReal.ofReal (r k)) :=
      isFiniteMeasure_withDensity_ofReal hr.2
    infer_instance
  have hle : ∀ q ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2))),
      ∫⁻ x, ENNReal.ofReal (‖q x‖ ^ 2) ∂P ≤ ∫⁻ x, ENNReal.ofReal (‖q x‖ ^ 2) ∂Q := by
    intro q hq
    obtain ⟨d, hd⟩ := exists_cellTransform_eq hq
    have hm : Measurable fun x => ENNReal.ofReal (‖q x‖ ^ 2) :=
      (q.continuous.norm.pow 2).measurable.ennreal_ofReal
    rw [hP _ hm, hQ _ hm]
    simp only [hd]
    exact key d
  have hPfin : IsFiniteMeasure P := by
    refine ⟨?_⟩
    have h1 := hle _ (Submodule.subset_span ⟨0, rfl⟩)
    have h2 : ∀ x, ENNReal.ofReal (‖UnitAddTorus.mFourier (0 : Fin 2 → ℤ) x‖ ^ 2) = 1 := fun x => by
      rw [UnitAddTorus.mFourier_zero]
      simp
    simp only [h2, lintegral_one] at h1
    exact h1.trans_lt (measure_lt_top Q _)
  -- the inequality for the set `S`
  have hT : MeasurableSet (ofTorus ⁻¹' S) := measurable_ofTorus hS
  have hfinal := measure_le_of_trigonometric hle hT
  have hleft : 2 * ∫⁻ p in S ×ˢ Set.univ, F p ∂ν ≤ P (ofTorus ⁻¹' S) := by
    rw [Measure.map_apply hmap hT, Measure.smul_apply, smul_eq_mul,
      withDensity_apply _ (hmap hT)]
    refine mul_le_mul_right ?_ 2
    have h1 : ν (brillouin ×ˢ Set.Ici (0 : ℝ))ᶜ = 0 := hD.support
    refine lintegral_mono_set' ?_
    filter_upwards [compl_mem_ae_iff.mpr h1] with p hp hpS
    rw [compl_compl] at hp
    change ofTorus (toTorus p.1) ∈ S
    rw [ofTorus_toTorus hp.1]
    exact hpS.1
  have hright : Q (ofTorus ⁻¹' S) = ENNReal.ofReal (∫ k in S, r k ∂bzMeasure) := by
    rw [Measure.map_apply measurable_toTorus hT, withDensity_apply _ (measurable_toTorus hT),
      ofReal_integral_eq_lintegral_ofReal hr.integrableOn (.of_forall hr0)]
    refine setLIntegral_congr ?_
    filter_upwards [ae_mem_brillouin] with k hk
    refine propext ?_
    change ofTorus (toTorus k) ∈ S ↔ k ∈ S
    rw [ofTorus_toTorus hk]
  exact (hleft.trans hfinal).trans_eq hright

end Polarization

end HoneycombXXZ
