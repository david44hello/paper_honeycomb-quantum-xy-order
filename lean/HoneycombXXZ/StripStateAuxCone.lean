-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.StripStateAuxLayer
public import HoneycombXXZ.StripStateAuxCount

/-!
# The cone of a bond in the patched strip state

The lattice is cut into patches of `2 L` columns in the strips of `W` rows. The value of a bond of
the patched state with its seam gate is the expectation of an operator on the cone of the bond (the
two ends, and the gate if the bond meets one). In the interior of a patch it is close to the
reference value of `StripDefs`. The coordinates of the brick wall enter as a bijection `br`.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra StripData

variable {W : ℕ}

/-- The patches in brick coordinates: patch `(s, m)` is the strip `s` with the columns
`2 L m, .., 2 L (m + 1) - 1`, ordered column by column. -/
def brickPatch (hW : 0 < W) (L : ℕ) (hL : 0 < L) : (ℤ × ℤ) × Fin (2 * W * L) ≃ BrickSite where
  toFun p := ((p.2 : ℤ) / W + 2 * L * p.1.2, (p.2 : ℤ) % W + W * p.1.1)
  invFun u := ((u.2 / W, u.1 / (2 * L)), ⟨(u.2 % W + W * (u.1 % (2 * L))).toNat, by
    have hW' : (0 : ℤ) < W := by omega
    have hL' : (0 : ℤ) < 2 * L := by omega
    have h1 := Int.emod_nonneg u.1 hL'.ne'
    have h2 := Int.emod_lt_of_pos u.1 hL'
    have h3 := Int.emod_nonneg u.2 hW'.ne'
    have h4 := Int.emod_lt_of_pos u.2 hW'
    have h5 : (W : ℤ) * (u.1 % (2 * L) + 1) ≤ W * (2 * L) :=
      Int.mul_le_mul_of_nonneg_left (by omega) hW'.le
    have h6 := mul_nonneg hW'.le h1
    have h7 : ((2 * W * L : ℕ) : ℤ) = W * (2 * L) := by push_cast; ring
    zify
    rw [Int.toNat_of_nonneg (by omega)]
    push_cast at h7
    rw [h7]
    linarith⟩)
  left_inv := by
    rintro ⟨⟨s, m⟩, k⟩
    have hW' : (0 : ℤ) < W := by omega
    have hL' : (0 : ℤ) < 2 * L := by omega
    have hk0 : (0 : ℤ) ≤ k := by omega
    have hk : (k : ℤ) < W * (2 * L) := by
      have := k.2
      zify at this
      linarith
    have h1 := Int.emod_nonneg (k : ℤ) hW'.ne'
    have h2 := Int.emod_lt_of_pos (k : ℤ) hW'
    have h3 : 0 ≤ (k : ℤ) / W := Int.ediv_nonneg hk0 hW'.le
    have h4 : (k : ℤ) / W < 2 * L := Int.ediv_lt_of_lt_mul hW' (by linarith)
    have e1 : ((k : ℤ) % W + W * s) / W = s := by
      rw [Int.add_mul_ediv_left _ _ hW'.ne', Int.ediv_eq_zero_of_lt h1 h2, zero_add]
    have e2 : ((k : ℤ) / W + 2 * L * m) / (2 * L) = m := by
      rw [Int.add_mul_ediv_left _ _ hL'.ne', Int.ediv_eq_zero_of_lt h3 h4, zero_add]
    have e3 : ((k : ℤ) % W + W * s) % W = k % W := by
      rw [Int.add_mul_emod_self_left, Int.emod_emod]
    have e4 : ((k : ℤ) / W + 2 * L * m) % (2 * L) = k / W := by
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h3 h4]
    refine Prod.ext (Prod.ext e1 e2) (Fin.ext ?_)
    simp only []
    rw [e3, e4]
    have := Int.emod_add_ediv_mul (k : ℤ) W
    have h5 : (k : ℤ) % W + W * (k / W) = k := by linarith
    rw [h5]
    exact Int.toNat_natCast _
  right_inv := by
    rintro ⟨x, Y⟩
    have hW' : (0 : ℤ) < W := by omega
    have hL' : (0 : ℤ) < 2 * L := by omega
    have h1 := Int.emod_nonneg x hL'.ne'
    have h3 := Int.emod_nonneg Y hW'.ne'
    have h4 := Int.emod_lt_of_pos Y hW'
    have h6 := mul_nonneg hW'.le h1
    have e0 : (((Y % W + W * (x % (2 * L))).toNat : ℕ) : ℤ) = Y % W + W * (x % (2 * L)) :=
      Int.toNat_of_nonneg (by omega)
    refine Prod.ext ?_ ?_
    · simp only []
      rw [e0, Int.add_mul_ediv_left _ _ hW'.ne', Int.ediv_eq_zero_of_lt h3 h4, zero_add]
      have := Int.emod_add_ediv_mul x (2 * L)
      linarith
    · simp only []
      rw [e0, Int.add_mul_emod_self_left, Int.emod_emod]
      have := Int.emod_add_ediv_mul Y W
      linarith

variable (br : Site ≃ BrickSite)

/-- The patches of the lattice. -/
def patchEquiv (hW : 0 < W) (L : ℕ) (hL : 0 < L) : (ℤ × ℤ) × Fin (2 * W * L) ≃ Site :=
  (brickPatch hW L hL).trans br.symm

theorem patchEquiv_apply (hW : 0 < W) (L : ℕ) (hL : 0 < L) (s m : ℤ) (k : Fin (2 * W * L)) :
    patchEquiv br hW L hL ((s, m), k) =
      br.symm ((k : ℤ) / W + 2 * L * m, (k : ℤ) % W + W * s) := rfl

/-- A finite set of brick sites, translated by `d`, on the lattice. -/
def coneEmb (X : Finset BrickSite) (d : ℤ × ℤ) : X ↪ Site where
  toFun u := br.symm (u.1 + d)
  inj' _ _ h := Subtype.ext (add_right_cancel (br.symm.injective h))

theorem coneEmb_apply (X : Finset BrickSite) (d : ℤ × ℤ) (u : X) :
    coneEmb br X d u = br.symm (u.1 + d) := rfl

/-! ### The reference functional -/

theorem positions_finite (X : Finset BrickSite) (upper : Bool) :
    (positions W X upper).Finite := by
  refine (X.finite_toSet.image (stripPosition W)).subset ?_
  rintro p ⟨u, hu, -, rfl⟩
  exact ⟨u, hu, rfl⟩

/-- The positions of a bounded set of sites. -/
theorem sInf_sSup_bounds {P : Set ℤ} {M : ℤ} (hM : 0 < M) (hP : ∀ p ∈ P, 0 ≤ p ∧ p < M) :
    0 ≤ sInf P ∧ sInf P ≤ sSup P ∧ sSup P < M := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · rw [Int.csInf_empty, Int.csSup_empty]
    exact ⟨le_rfl, le_rfl, hM⟩
  · have hb : BddBelow P := ⟨0, fun p hp => (hP p hp).1⟩
    have ha : BddAbove P := ⟨M, fun p hp => (hP p hp).2.le⟩
    exact ⟨(hP _ (Int.csInf_mem hne hb)).1, csInf_le hb (Int.csSup_mem hne ha),
      (hP _ (Int.csSup_mem hne ha)).2⟩

/-- The reference expectation is the expectation on two strips of an embedded operator. -/
theorem exists_referenceMap (S : StripData W) (hW : 0 < W) (X : Finset BrickSite)
    (hX : ∀ u ∈ X, -(W : ℤ) ≤ u.2 ∧ u.2 < W) :
    ∃ g : X ↪ Fin (spanLength W X false) ⊕ Fin (spanLength W X true),
      (∀ u k, g u = Sum.inl k →
        u.1.2 < 0 ∧ stripPosition W u.1 = sInf (positions W X false) + (k : ℕ)) ∧
      (∀ u k, g u = Sum.inr k →
        0 ≤ u.1.2 ∧ stripPosition W u.1 = sInf (positions W X true) + (k : ℕ)) ∧
      ∀ A : Op X, S.referenceExpect hW X A =
        S.pairExpect (spanLength W X false) (cellSite hW (sInf (positions W X false)))
          (S.referenceState _) (spanLength W X true)
          (cellSite hW (sInf (positions W X true))) (S.referenceState _) (embed g A) := by
  let pl : X → Fin (spanLength W X false) ⊕ Fin (spanLength W X true) → Prop := fun u q =>
    match q with
    | .inl k => u.1.2 < 0 ∧ stripPosition W u.1 = sInf (positions W X false) + (k : ℕ)
    | .inr k => 0 ≤ u.1.2 ∧ stripPosition W u.1 = sInf (positions W X true) + (k : ℕ)
  have hbd : ∀ (b : Bool) (p : ℤ), p ∈ positions W X b →
      sInf (positions W X b) ≤ p ∧ p ≤ sSup (positions W X b) := fun b p hp =>
    ⟨csInf_le (positions_finite X b).bddBelow hp, le_csSup (positions_finite X b).bddAbove hp⟩
  have h : ∀ u : X, ∃ q, pl u q := by
    intro u
    by_cases hu : u.1.2 < 0
    · have hp : stripPosition W u.1 ∈ positions W X false :=
        ⟨u.1, u.2, by simpa using hu, rfl⟩
      obtain ⟨h1, h2⟩ := hbd _ _ hp
      refine ⟨Sum.inl ⟨(stripPosition W u.1 - sInf (positions W X false)).toNat, ?_⟩, hu, ?_⟩
      · unfold spanLength
        omega
      · simp only []
        omega
    · have hp : stripPosition W u.1 ∈ positions W X true :=
        ⟨u.1, u.2, by simpa using hu, rfl⟩
      obtain ⟨h1, h2⟩ := hbd _ _ hp
      refine ⟨Sum.inr ⟨(stripPosition W u.1 - sInf (positions W X true)).toNat, ?_⟩,
        not_lt.mp hu, ?_⟩
      · unfold spanLength
        omega
      · simp only []
        omega
  have hW' : (0 : ℤ) < W := by omega
  -- two sites of one strip with the same position are equal
  have hpos : ∀ u v : X, (u.1.2 < 0 ↔ v.1.2 < 0) → stripPosition W u.1 = stripPosition W v.1 →
      u = v := by
    intro u v hs he
    unfold stripPosition at he
    have hu := hX u.1 u.2
    have hv := hX v.1 v.2
    have hum : u.1.2 % W = if u.1.2 < 0 then u.1.2 + W else u.1.2 := by
      split_ifs with h'
      · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      · exact Int.emod_eq_of_lt (by omega) (by omega)
    have hvm : v.1.2 % W = if v.1.2 < 0 then v.1.2 + W else v.1.2 := by
      split_ifs with h'
      · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      · exact Int.emod_eq_of_lt (by omega) (by omega)
    have h1 := congrArg (· / (W : ℤ)) he
    have h2 := congrArg (· % (W : ℤ)) he
    beta_reduce at h1 h2
    rw [Int.mul_add_ediv_left _ _ hW'.ne', Int.mul_add_ediv_left _ _ hW'.ne',
      Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ hW'.ne') (Int.emod_lt_of_pos _ hW'),
      Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ hW'.ne') (Int.emod_lt_of_pos _ hW'),
      add_zero, add_zero] at h1
    rw [Int.mul_add_emod_self_left, Int.mul_add_emod_self_left, Int.emod_emod, Int.emod_emod,
      hum, hvm] at h2
    refine Subtype.ext (Prod.ext h1 ?_)
    split_ifs at h2 <;> omega
  let g : X ↪ Fin (spanLength W X false) ⊕ Fin (spanLength W X true) :=
    ⟨fun u => (h u).choose, fun u v huv => by
      have hu := (h u).choose_spec
      have hv := (h v).choose_spec
      simp only [] at huv
      rw [← huv] at hv
      rcases hq : (h u).choose with k | k
      · rw [hq] at hu hv
        exact hpos u v ⟨fun _ => hv.1, fun _ => hu.1⟩ (hu.2.trans hv.2.symm)
      · rw [hq] at hu hv
        exact hpos u v ⟨fun h => absurd hu.1 (not_le.mpr h), fun h => absurd hv.1 (not_le.mpr h)⟩
          (hu.2.trans hv.2.symm)⟩
  refine ⟨g, fun u k hk => ?_, fun u k hk => ?_, fun A => ?_⟩
  · have hu : pl u (g u) := (h u).choose_spec
    rw [hk] at hu
    exact hu
  · have hu : pl u (g u) := (h u).choose_spec
    rw [hk] at hu
    exact hu
  · refine congrArg (S.expect _ _ _) (funext fun u => funext fun v =>
      congrArg (S.expect _ _ _) (funext fun u' => funext fun v' => ?_))
    exact dite_eq_left h

/-- The reference values of a bond are the values of a bond in a state. -/
theorem referenceExpect_bondValues (S : StripData W) (hW : 0 < W) (X : Finset BrickSite)
    (hX : ∀ u ∈ X, -(W : ℤ) ≤ u.2 ∧ u.2 < W) {T : Axis → Op X} (hT : IsBondTriple T) :
    BondValues fun a => (S.referenceExpect hW X (T a)).re := by
  obtain ⟨g, -, -, hg⟩ := exists_referenceMap S hW X hX
  set R := pairDensity (S.density (spanLength W X false) (cellSite hW (sInf (positions W X false)))
    (S.referenceState _)) (S.density (spanLength W X true)
      (cellSite hW (sInf (positions W X true))) (S.referenceState _)) with hRdef
  have hR : R.PosSemidef := pairDensity_posSemidef
    (S.density_posSemidef _ _ (S.referenceState_posSemidef _))
    (S.density_posSemidef _ _ (S.referenceState_posSemidef _))
  have hR1 : R.trace = 1 := by
    rw [hRdef, pairDensity_trace, density_trace, density_trace, referenceState_trace,
      referenceState_trace, one_mul]
  let φ : Op X →ₗ[ℂ] ℂ :=
    { toFun := fun A => (R * embed g A).trace
      map_add' := fun A B => by rw [embed_add, mul_add, Matrix.trace_add]
      map_smul' := fun c A => by
        rw [embed_smul, Matrix.mul_smul, Matrix.trace_smul]
        rfl }
  have h := hT.bondValues φ (fun C => by
      show 0 ≤ (R * embed g (Cᴴ * C)).trace
      rw [embed_mul g.injective, embed_conjTranspose]
      exact trace_mul_star_mul_self_nonneg hR _) (by
      show (R * embed g 1).trace = 1
      rw [embed_one, Matrix.mul_one, hR1])
  have e : ∀ A, S.referenceExpect hW X A = φ A := fun A => by
    rw [hg, pairExpect_eq_trace]
    rfl
  simpa only [e] using h

/-! ### Bonds in the interior of a patch -/

/-- The value on a cone inside one patch column range, compared with the reference states before the
first positions `lo` and `up` in the two strips. -/
theorem abs_interior_sub_le_aux (S : StripData W) (hW : 0 < W) {L : ℕ} (hL : 0 < L) {ω : State}
    (hω : IsBlockState (patchEquiv br hW L hL)
      (S.density (2 * W * L) (cellSite hW 0) (S.referenceState _)) ω)
    (X : Finset BrickSite) (hX : ∀ u ∈ X, -(W : ℤ) ≤ u.2 ∧ u.2 < W) {lo up : ℤ} {n₁ n₂ : ℕ}
    (g : X ↪ Fin n₁ ⊕ Fin n₂)
    (hg1 : ∀ u k, g u = Sum.inl k → u.1.2 < 0 ∧ stripPosition W u.1 = lo + (k : ℕ))
    (hg2 : ∀ u k, g u = Sum.inr k → 0 ≤ u.1.2 ∧ stripPosition W u.1 = up + (k : ℕ))
    (lo0 : 0 ≤ lo) (lo1 : lo + n₁ ≤ 5 * W) (up0 : 0 ≤ up) (up1 : up + n₂ ≤ 5 * W)
    {m : ℕ} (hm : 4 * m + 5 ≤ 2 * L)
    {A : Op X} (hA : Aᴴ = A) (hA2 : A * A = (1 / 16 : ℂ) • 1) :
    |(ω (place (coneEmb br X (4 * m, 0)) A)).re -
      (S.pairExpect n₁ (cellSite hW lo) (S.referenceState _) n₂ (cellSite hW up)
        (S.referenceState _) (embed g A)).re| ≤ 2 * (L * S.transferDefect) / 4 := by
  have hW' : (0 : ℤ) < W := by omega
  have hmW : (W : ℤ) * (4 * m + 5) ≤ W * (2 * L) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hm) hW'.le
  have hmW0 : (0 : ℤ) ≤ W * m := by positivity
  have hN : ((2 * W * L : ℕ) : ℤ) = W * (2 * L) := by push_cast; ring
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, (k₁ : ℤ) = lo + 4 * (W * m) := ⟨(lo + 4 * (W * m)).toNat, by omega⟩
  obtain ⟨k₂, hk₂⟩ : ∃ k₂ : ℕ, (k₂ : ℤ) = up + 4 * (W * m) := ⟨(up + 4 * (W * m)).toNat, by omega⟩
  have h₁ : k₁ + n₁ ≤ 2 * W * L := by
    have : (k₁ : ℤ) + n₁ ≤ ((2 * W * L : ℕ) : ℤ) := by rw [hN]; linarith
    exact_mod_cast this
  have h₂ : k₂ + n₂ ≤ 2 * W * L := by
    have : (k₂ : ℤ) + n₂ ≤ ((2 * W * L : ℕ) : ℤ) := by rw [hN]; linarith
    exact_mod_cast this
  let f₁ : Fin n₁ → Fin (2 * W * L) := fun k => ⟨k₁ + k, by have := k.2; omega⟩
  let f₂ : Fin n₂ → Fin (2 * W * L) := fun k => ⟨k₂ + k, by have := k.2; omega⟩
  have hf₁ : Function.Injective f₁ := fun k k' h => by
    have := congrArg Fin.val h
    simp only [f₁] at this
    exact Fin.ext (by omega)
  have hf₂ : Function.Injective f₂ := fun k k' h => by
    have := congrArg Fin.val h
    simp only [f₂] at this
    exact Fin.ext (by omega)
  have hf : Function.Injective (Sum.map f₁ f₂) := Sum.map_injective.mpr ⟨hf₁, hf₂⟩
  let g' : X ↪ Fin (2 * W * L) ⊕ Fin (2 * W * L) := g.trans ⟨Sum.map f₁ f₂, hf⟩
  -- coordinates of a position inside the patch
  have hcoord : ∀ (u : X) (K : ℤ), K = W * (u.1.1 + 4 * m) + u.1.2 % W →
      K / W = u.1.1 + 4 * m ∧ K % W = u.1.2 % W := by
    rintro u K rfl
    rw [Int.mul_add_ediv_left _ _ hW'.ne', Int.mul_add_emod_self_left, Int.emod_emod,
      Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ hW'.ne') (Int.emod_lt_of_pos _ hW'), add_zero]
    exact ⟨rfl, rfl⟩
  have hplace : ∀ u : X, coneEmb br X (4 * m, 0) u =
      Sum.elim (fun k => patchEquiv br hW L hL ((-1, 0), k))
        (fun k => patchEquiv br hW L hL ((0, 0), k)) (g' u) := by
    intro u
    obtain ⟨hY, hY'⟩ := hX u.1 u.2
    have hgu : g' u = Sum.map f₁ f₂ (g u) := rfl
    rw [hgu, coneEmb_apply]
    rcases hq : g u with k | k
    · obtain ⟨hs, hp⟩ := hg1 u k hq
      obtain ⟨e1, e2⟩ := hcoord u ((k₁ : ℤ) + (k : ℕ)) (by
        unfold stripPosition at hp
        rw [hk₁]
        linarith)
      rw [Sum.map_inl, Sum.elim_inl, patchEquiv_apply]
      refine congrArg br.symm (Prod.ext ?_ ?_)
      · simp only [f₁, Prod.fst_add]
        push_cast
        rw [e1]
        ring
      · simp only [f₁, Prod.snd_add]
        push_cast
        rw [e2, ← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
        ring
    · obtain ⟨hs, hp⟩ := hg2 u k hq
      obtain ⟨e1, e2⟩ := hcoord u ((k₂ : ℤ) + (k : ℕ)) (by
        unfold stripPosition at hp
        rw [hk₂]
        linarith)
      rw [Sum.map_inr, Sum.elim_inr, patchEquiv_apply]
      refine congrArg br.symm (Prod.ext ?_ ?_)
      · simp only [f₂, Prod.fst_add]
        push_cast
        rw [e1]
        ring
      · simp only [f₂, Prod.snd_add]
        push_cast
        rw [e2, Int.emod_eq_of_lt (by omega) (by omega)]
        ring
  have hω2 := hω.two_blocks (i₁ := (-1, 0)) (i₂ := (0, 0)) (by decide)
    (coneEmb br X (4 * m, 0)) g' hplace A
  have hem : embed g' A = embed (Sum.map f₁ f₂) (embed g A) := (embed_embed hf g A).symm
  have c₁ : cellSite hW lo = nextSite^[k₁] (cellSite hW 0) := by
    rw [nextSite_iterate_cellSite, hk₁]
    refine cellSite_congr hW ?_
    rw [show (0 : ℤ) + (lo + 4 * (W * m)) = lo + 2 * W * (2 * m) by ring,
      Int.add_mul_emod_self_left]
  have c₂ : cellSite hW up = nextSite^[k₂] (cellSite hW 0) := by
    rw [nextSite_iterate_cellSite, hk₂]
    refine cellSite_congr hW ?_
    rw [show (0 : ℤ) + (up + 4 * (W * m)) = up + 2 * W * (2 * m) by ring,
      Int.add_mul_emod_self_left]
  rw [hω2, ← pairExpect_eq_trace, hem,
    S.pairExpect_embed k₁ k₂ h₁ h₂ _ _ _ _ f₁ f₂ (fun _ => rfl) (fun _ => rfl), c₁, c₂]
  refine S.abs_pairExpect_sub_le hW (L := L) (k₁ := k₁) (k₂ := k₂) (by omega) (by omega) _ _ ?_ ?_
  · rw [← embed_conjTranspose, hA]
  · rw [← embed_mul g.injective, hA2, embed_smul, embed_one]

/-- **Interior bonds.** If the columns of the cone lie in one patch, then the true value differs from
the reference value by at most `2 L δ / 4`. -/
theorem abs_interior_sub_le (S : StripData W) (hW : 0 < W) {L : ℕ} (hL : 0 < L) {ω : State}
    (hω : IsBlockState (patchEquiv br hW L hL)
      (S.density (2 * W * L) (cellSite hW 0) (S.referenceState _)) ω)
    (X : Finset BrickSite)
    (hX : ∀ u ∈ X, 0 ≤ u.1 ∧ u.1 ≤ 4 ∧ -(W : ℤ) ≤ u.2 ∧ u.2 < W) {m : ℕ} (hm : 4 * m + 5 ≤ 2 * L)
    {A : Op X} (hA : Aᴴ = A) (hA2 : A * A = (1 / 16 : ℂ) • 1) :
    |(ω (place (coneEmb br X (4 * m, 0)) A)).re - (S.referenceExpect hW X A).re| ≤
      2 * (L * S.transferDefect) / 4 := by
  obtain ⟨g, hg1, hg2, hg⟩ := exists_referenceMap S hW X fun u hu => (hX u hu).2.2
  have hW' : (0 : ℤ) < W := by omega
  have hrange : ∀ b, ∀ p ∈ positions W X b, 0 ≤ p ∧ p < 5 * W := by
    rintro b p ⟨u, hu, -, rfl⟩
    obtain ⟨h1, h2, -, -⟩ := hX u hu
    have h3 := Int.emod_nonneg u.2 hW'.ne'
    have h4 := Int.emod_lt_of_pos u.2 hW'
    have h5 := mul_nonneg hW'.le h1
    have h6 := mul_le_mul_of_nonneg_left h2 hW'.le
    unfold stripPosition
    constructor <;> linarith
  obtain ⟨lo0, lo1, lo2⟩ := sInf_sSup_bounds (M := 5 * W) (by omega) (hrange false)
  obtain ⟨up0, up1, up2⟩ := sInf_sSup_bounds (M := 5 * W) (by omega) (hrange true)
  have hn : ∀ b, sInf (positions W X b) ≤ sSup (positions W X b) →
      (spanLength W X b : ℤ) = sSup (positions W X b) - sInf (positions W X b) + 1 := by
    intro b hb
    unfold spanLength
    omega
  rw [hg]
  exact abs_interior_sub_le_aux br S hW hL hω X (fun u hu => (hX u hu).2.2) g hg1 hg2 lo0
    (by rw [hn false lo1]; omega) up0 (by rw [hn true up1]; omega) hm hA hA2

/-- The bond values do not change under a translation by one patch or by one strip. -/
theorem patch_shift (hW : 0 < W) {L : ℕ} (hL : 0 < L) {ω : State} {R : Op (Fin (2 * W * L))}
    (hω : IsBlockState (patchEquiv br hW L hL) R ω) (X : Finset BrickSite) (A : Op X)
    (d : ℤ × ℤ) (s m : ℤ) :
    ω (place (coneEmb br X (d.1 + 2 * L * m, d.2 + W * s)) A) = ω (place (coneEmb br X d) A) := by
  let τ : ℤ × ℤ ↪ ℤ × ℤ := addRightEmbedding (s, m)
  let σ : Site ↪ Site := ⟨fun u => br.symm (br u + (2 * L * m, W * s)), fun u v h =>
    br.injective (add_right_cancel (br.symm.injective h))⟩
  have hσ : ∀ i k, σ (patchEquiv br hW L hL (i, k)) = patchEquiv br hW L hL (τ i, k) := by
    rintro ⟨s', m'⟩ k
    show br.symm (br (br.symm _) + _) = br.symm _
    rw [br.apply_symm_apply]
    refine congrArg br.symm (Prod.ext ?_ ?_)
    · show (k : ℤ) / W + 2 * L * m' + 2 * L * m = (k : ℤ) / W + 2 * L * (m' + m)
      ring
    · show (k : ℤ) % W + W * s' + W * s = (k : ℤ) % W + W * (s' + s)
      ring
  have h := hω.shift (coneEmb br X d) τ σ hσ A
  have e : coneEmb br X (d.1 + 2 * L * m, d.2 + W * s) = (coneEmb br X d).trans σ := by
    ext1 u
    show br.symm _ = br.symm (br (br.symm _) + _)
    rw [br.apply_symm_apply]
    refine congrArg br.symm (Prod.ext ?_ ?_)
    · show u.1.1 + (d.1 + 2 * L * m) = u.1.1 + d.1 + 2 * L * m
      ring
    · show u.1.2 + (d.2 + W * s) = u.1.2 + d.2 + W * s
      ring
  rw [e, h]

/-! ### The seam gates and the cones of the bonds -/

/-- The gate `(s, m)`: the gate of `gateSite`, translated by `4 m` columns and `s` strips. -/
def gateEmb (W : ℕ) (t : ℤ × ℤ) : Fin 8 ↪ Site where
  toFun j := br.symm (gateSite j + (4 * t.2, W * t.1))
  inj' j j' h := by
    have h1 := add_right_cancel (br.symm.injective h)
    have h2 : Function.Injective gateSite := by decide
    exact h2 h1

theorem gateSite_range : ∀ j, 1 ≤ (gateSite j).1 ∧ (gateSite j).1 ≤ 3 ∧ -2 ≤ (gateSite j).2 ∧
    (gateSite j).2 ≤ 1 := by decide

/-- A multiple of `W ≥ 4` of absolute value at most three is zero. -/
theorem eq_zero_of_small {W z : ℤ} (hW : 4 ≤ W) (h1 : W * z ≤ 3) (h2 : -3 ≤ W * z) : z = 0 := by
  by_contra hz
  rcases lt_or_gt_of_ne hz with h | h
  · nlinarith
  · nlinarith

theorem gateEmb_disjoint (hW4 : 4 ≤ W) (t t' : ℤ × ℤ) (j j' : Fin 8)
    (h : gateEmb br W t j = gateEmb br W t' j') : t = t' := by
  have h0 := br.symm.injective h
  have h1 : (gateSite j).1 + 4 * t.2 = (gateSite j').1 + 4 * t'.2 := congrArg Prod.fst h0
  have h2 : (gateSite j).2 + W * t.1 = (gateSite j').2 + W * t'.1 := congrArg Prod.snd h0
  obtain ⟨a1, a2, a3, a4⟩ := gateSite_range j
  obtain ⟨b1, b2, b3, b4⟩ := gateSite_range j'
  have hz : t.1 - t'.1 = 0 := eq_zero_of_small (W := W) (by omega)
    (by rw [mul_sub]; omega) (by rw [mul_sub]; omega)
  exact Prod.ext (by omega) (by omega)

/-- The product of the two spins of a bond, with the sign of the frame. -/
def bondProduct (a : Axis) (b : BrickBond) : LocalAlgebra :=
  frameSign a • (spinAt a (br.symm (b.1, b.2.1)) * spinAt a (br.symm (brickEnd b)))

/-- The bond `b` translated by `4 m` columns and `s` strips. -/
def shiftBond (W : ℕ) (b : BrickBond) (s m : ℤ) : BrickBond :=
  (b.1 + 4 * m, b.2.1 + W * s, b.2.2)

theorem brickEnd_shiftBond (b : BrickBond) (s m : ℤ) :
    brickEnd (shiftBond W b s m) = brickEnd b + (4 * m, W * s) := by
  obtain ⟨x, Y, k⟩ := b
  cases k
  · refine Prod.ext ?_ ?_
    · show x + 4 * m + 1 = x + 1 + 4 * m
      ring
    · rfl
  · refine Prod.ext ?_ ?_
    · rfl
    · show Y + W * s + 1 = Y + 1 + W * s
      ring

theorem first_ne_brickEnd (b : BrickBond) : (b.1, b.2.1) ≠ brickEnd b := by
  obtain ⟨x, Y, k⟩ := b
  cases k
  · intro h
    have : x = x + 1 := congrArg Prod.fst h
    omega
  · intro h
    have : Y = Y + 1 := congrArg Prod.snd h
    omega

/-- A bond value of the layer `T` in terms of a cone with the reference values `r`. -/
def HasCone (S : StripData W) (hW : 0 < W) (T : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra) (b : BrickBond)
    (r : Axis → ℂ) : Prop :=
  ∃ (X : Finset BrickSite) (P : Axis → Op X), IsBondTriple P ∧
    (∀ u ∈ X, 0 ≤ u.1 ∧ u.1 ≤ 4 ∧ -(W : ℤ) ≤ u.2 ∧ u.2 < W) ∧
    (∀ a, r a = S.referenceExpect hW X (P a)) ∧
    ∀ a s m, T (bondProduct br a (shiftBond W b s m)) =
      place (coneEmb br X (4 * m, W * s)) (P a)

/-- The signed product of the spins at the two ends of a bond, on a set that contains them. -/
def endProduct (b : BrickBond) (X : Finset BrickSite) (h₁ : (b.1, b.2.1) ∈ X) (h₂ : brickEnd b ∈ X)
    (a : Axis) : Op X :=
  frameSign a • (spin a ⟨(b.1, b.2.1), h₁⟩ * spin a ⟨brickEnd b, h₂⟩)

theorem isBondTriple_endProduct (b : BrickBond) (X : Finset BrickSite) (h₁ : (b.1, b.2.1) ∈ X)
    (h₂ : brickEnd b ∈ X) : IsBondTriple (endProduct b X h₁ h₂) := by
  have h : (⟨(b.1, b.2.1), h₁⟩ : X) ≠ ⟨brickEnd b, h₂⟩ := fun h =>
    first_ne_brickEnd b (congrArg Subtype.val h)
  exact isBondTriple_spin h

/-- The two ends of a translated bond on the lattice. -/
theorem place_bond (b : BrickBond) (X : Finset BrickSite) (h₁ : (b.1, b.2.1) ∈ X)
    (h₂ : brickEnd b ∈ X) (a : Axis) (s m : ℤ) :
    bondProduct br a (shiftBond W b s m) =
      place (coneEmb br X (4 * m, W * s)) (endProduct b X h₁ h₂ a) := by
  rw [endProduct, map_smul, map_mul, place_spin, place_spin, bondProduct, brickEnd_shiftBond]
  rfl

theorem cone_check : ∀ b ∈ incidentBonds, ∀ u ∈ gateCone b, 0 ≤ u.1 ∧ u.1 ≤ 4 ∧ -2 ≤ u.2 ∧
    u.2 ≤ 1 ∧ ∀ j, (gateSite j).1 % 4 = u.1 % 4 → (gateSite j).2 = u.2 → (gateSite j).1 = u.1 := by
  decide

/-- The reference value of a bare bond as an expectation of the signed product. -/
theorem bareValue_eq (S : StripData W) (hW : 0 < W) (a : Axis) (b : BrickBond)
    (h₁ : (b.1, b.2.1) ∈ ({(b.1, b.2.1), brickEnd b} : Finset BrickSite))
    (h₂ : brickEnd b ∈ ({(b.1, b.2.1), brickEnd b} : Finset BrickSite)) :
    S.bareValue hW a b = S.referenceExpect hW {(b.1, b.2.1), brickEnd b}
      (endProduct b _ h₁ h₂ a) := by
  unfold bareValue endProduct
  rfl

/-- The gate on the cone of an incident bond. -/
def coneGate (b : BrickBond) : Fin 8 ↪ gateCone b where
  toFun j := ⟨gateSite j, by simp [gateCone]⟩
  inj' j j' h := by
    have h2 : Function.Injective gateSite := by decide
    exact h2 (congrArg Subtype.val h)

/-- The gate as an operator on the cone. -/
def coneGateOp (S : StripData W) (b : BrickBond) : Op (gateCone b) :=
  embed (coneGate b) (S.gate.map Complex.ofReal)

theorem coneGateOp_unitary (S : StripData W) (b : BrickBond) :
    (coneGateOp S b)ᴴ * coneGateOp S b = 1 := by
  have hQ : (S.gate.map Complex.ofReal)ᴴ * S.gate.map Complex.ofReal = (1 : Op (Fin 8)) := by
    have h := congrArg (fun M : Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℝ => M.map Complex.ofReal)
      S.gate_orthogonal
    have e1 : (S.gateᵀ * S.gate).map Complex.ofReal =
        (S.gate.map Complex.ofReal)ᴴ * S.gate.map Complex.ofReal := by
      ext s t
      simp [Matrix.mul_apply, Matrix.map_apply, Matrix.conjTranspose_apply]
    have e2 : (1 : Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℝ).map Complex.ofReal = 1 :=
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
    rw [← e1, ← e2]
    exact h
  rw [coneGateOp, ← embed_conjTranspose, ← embed_mul (coneGate b).injective, hQ, embed_one]

/-- The signed product conjugated with the gate. -/
def conjProduct (S : StripData W) (b : BrickBond) (h₁ : (b.1, b.2.1) ∈ gateCone b)
    (h₂ : brickEnd b ∈ gateCone b) (a : Axis) : Op (gateCone b) :=
  (coneGateOp S b)ᴴ * endProduct b _ h₁ h₂ a * coneGateOp S b

theorem isBondTriple_conjProduct (S : StripData W) (b : BrickBond)
    (h₁ : (b.1, b.2.1) ∈ gateCone b) (h₂ : brickEnd b ∈ gateCone b) :
    IsBondTriple (conjProduct S b h₁ h₂) :=
  (isBondTriple_endProduct b _ h₁ h₂).conj (coneGateOp_unitary S b)

/-- The reference value of an incident bond as an expectation of the conjugated product. -/
theorem gateValue_eq (S : StripData W) (hW : 0 < W) (a : Axis) (b : BrickBond)
    (h₁ : (b.1, b.2.1) ∈ gateCone b) (h₂ : brickEnd b ∈ gateCone b) :
    S.gateValue hW a b = S.referenceExpect hW (gateCone b) (conjProduct S b h₁ h₂ a) := by
  rw [conjProduct, endProduct, Matrix.mul_smul, Matrix.smul_mul]
  unfold gateValue coneGateOp
  rfl

end HoneycombXXZ
