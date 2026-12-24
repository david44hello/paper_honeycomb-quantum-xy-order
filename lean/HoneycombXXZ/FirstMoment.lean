-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.SymmetricState

/-!
# Nearest-neighbour correlations and first moments of a symmetric state
-/

@[expose] public section

open scoped Matrix ComplexOrder

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

private lemma fm_pair_re_bound (ω : State) (b : Axis) (u v : Site) :
    |(ω (spinAt b u * spinAt b v)).re| ≤ 1 / 4 := by
  classical
  let X : Finset Site := {u, v}
  let uX : X := ⟨u, by simp [X]⟩
  let vX : X := ⟨v, by simp [X]⟩
  have hrep :
      ofLocal X (spin b uX * spin b vX) = spinAt b u * spinAt b v := by
    simp only [map_mul, ofLocal_spin, uX, vX]
  have hbound :
      IsBoundedBy X.card (1 / 4) (spinAt b u * spinAt b v) := by
    rw [← hrep]
    exact isBoundedBy_ofLocal X (spin b uX * spin b vX)
      (le_refl X.card) (norm_spin_mul_spin_le b uX vX)
  have hn : ‖ω (spinAt b u * spinAt b v)‖ ≤ (1 / 4 : ℝ) :=
    ω.norm_le_of_isBoundedBy hbound
  exact (Complex.abs_re_le_norm _).trans hn

private lemma fm_pair_eq_re {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsSymmetricState Δ a ω) (b : Axis) (u v : Site) :
    ω (spinAt b u * spinAt b v) =
      ((ω (spinAt b u * spinAt b v)).re : ℂ) := by
  have hj :
      conjugate (spinAt b u * spinAt b v) = spinAt b u * spinAt b v := by
    rw [map_mul, conjugate_spinAt, conjugate_spinAt]
    cases b <;> simp
  have hc := hω.conjugate (spinAt b u * spinAt b v)
  rw [hj] at hc
  have him := congrArg Complex.im hc
  change (ω (spinAt b u * spinAt b v)).im =
    -(ω (spinAt b u * spinAt b v)).im at him
  have him0 : (ω (spinAt b u * spinAt b v)).im = 0 := by
    linarith
  apply Complex.ext
  · rfl
  · exact him0

private lemma fm_pair_quarter {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsSymmetricState Δ a ω) (u v : Site) :
    ω (spinAt .Y u * spinAt .Y v) = ω (spinAt .X u * spinAt .X v) := by
  have hu : quarterTurn (spinAt .X u) = spinAt .Y u :=
    (exists_quarterTurn.choose_spec u).1
  have hv : quarterTurn (spinAt .X v) = spinAt .Y v :=
    (exists_quarterTurn.choose_spec v).1
  have hq := hω.quarter (spinAt .X u * spinAt .X v)
  rw [map_mul, hu, hv] at hq
  exact hq

private lemma fm_bond_eq_origin {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsSymmetricState Δ a ω) (b : Axis) (c : Cell) (α : Fin 3) :
    ω (spinAt b (c, false) * spinAt b (c + step α, true)) =
      ω (spinAt b (0, false) * spinAt b (step 0, true)) := by
  have ht := hω.translate c
    (spinAt b (0, false) * spinAt b (step α, true))
  rw [map_mul, translate_spinAt, translate_spinAt] at ht
  have ht' :
      ω (spinAt b (c, false) * spinAt b (c + step α, true)) =
        ω (spinAt b (0, false) * spinAt b (step α, true)) := by
    simpa only [zero_add, add_zero, add_comm] using ht
  have hinj : Function.Injective rotateSite :=
    isLatticeSymmetry_rotateSite.bijective.injective
  have hzero : (0 : Cell) = (0, 0) := rfl
  have h10 :
      ω (spinAt b (0, false) * spinAt b (step 1, true)) =
        ω (spinAt b (0, false) * spinAt b (step 0, true)) := by
    have hr := hω.rotate
      (spinAt b (0, false) * spinAt b (step 0, true))
    simp only [map_mul, HoneycombXXZ.relabel_spinAt hinj] at hr
    simpa [rotateSite, step, hzero] using hr
  have h21 :
      ω (spinAt b (0, false) * spinAt b (step 2, true)) =
        ω (spinAt b (0, false) * spinAt b (step 1, true)) := by
    have hr := hω.rotate
      (spinAt b (0, false) * spinAt b (step 1, true))
    simp only [map_mul, HoneycombXXZ.relabel_spinAt hinj] at hr
    simpa [rotateSite, step, hzero] using hr
  apply ht'.trans
  fin_cases α
  · rfl
  · exact h10
  · exact h21.trans h10

/-- In a symmetric state all bonds have the same correlations `c_X = ⟨XX⟩ = ⟨YY⟩` and
`c_Z = ⟨ZZ⟩`. -/
theorem IsSymmetricState.exists_correlations {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsSymmetricState Δ a ω) :
    ∃ cX cZ : ℝ, |cX| ≤ 1 / 4 ∧ |cZ| ≤ 1 / 4 ∧
      (∀ (c : Cell) (α : Fin 3),
        ω (spinAt .X (c, false) * spinAt .X (c + step α, true)) = cX ∧
        ω (spinAt .Y (c, false) * spinAt .Y (c + step α, true)) = cX ∧
        ω (spinAt .Z (c, false) * spinAt .Z (c + step α, true)) = cZ) ∧
      ∀ ε₀ : ℝ, IsGroundEnergyDensity Δ ε₀ → 2 * cX + Δ * cZ = 2 / 3 * ε₀ := by
  let cX : ℝ :=
    (ω (spinAt .X (0, false) * spinAt .X (step 0, true))).re
  let cZ : ℝ :=
    (ω (spinAt .Z (0, false) * spinAt .Z (step 0, true))).re
  have hX0 :
      ω (spinAt .X (0, false) * spinAt .X (step 0, true)) = (cX : ℂ) :=
    fm_pair_eq_re hω .X (0, false) (step 0, true)
  have hZ0 :
      ω (spinAt .Z (0, false) * spinAt .Z (step 0, true)) = (cZ : ℂ) :=
    fm_pair_eq_re hω .Z (0, false) (step 0, true)
  have hX : ∀ (c : Cell) (α : Fin 3),
      ω (spinAt .X (c, false) * spinAt .X (c + step α, true)) = (cX : ℂ) := by
    intro c α
    exact (fm_bond_eq_origin hω .X c α).trans hX0
  have hY : ∀ (c : Cell) (α : Fin 3),
      ω (spinAt .Y (c, false) * spinAt .Y (c + step α, true)) = (cX : ℂ) := by
    intro c α
    exact (fm_pair_quarter hω (c, false) (c + step α, true)).trans (hX c α)
  have hZ : ∀ (c : Cell) (α : Fin 3),
      ω (spinAt .Z (c, false) * spinAt .Z (c + step α, true)) = (cZ : ℂ) := by
    intro c α
    exact (fm_bond_eq_origin hω .Z c α).trans hZ0
  refine ⟨cX, cZ, ?_, ?_, ?_, ?_⟩
  · exact fm_pair_re_bound ω .X (0, false) (step 0, true)
  · exact fm_pair_re_bound ω .Z (0, false) (step 0, true)
  · intro c α
    exact ⟨hX c α, hY c α, hZ c α⟩
  · intro ε₀ hε
    have he := hω.energy ε₀ hε (0, (0 : Fin 3))
    have he' :
        (cX : ℂ) + cX + (Δ : ℂ) * cZ = ((2 / 3 * ε₀ : ℝ) : ℂ) := by
      simpa only [bondAt, map_add, map_smul, smul_eq_mul, hX, hY, hZ] using he
    have hre := congrArg Complex.re he'
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] at hre
    linarith

private lemma fm_commutatorH_spinAt (Δ : ℝ) (b : Axis) (u : Site) :
    commutatorH Δ (spinAt b u) =
      ∑ t ∈ bondsMeeting ({u} : Finset Site),
        (bondAt Δ t * spinAt b u - spinAt b u * bondAt Δ t) := by
  classical
  let uX : ({u} : Finset Site) := ⟨u, by simp⟩
  have h :=
    commutatorH_ofLocal Δ ({u} : Finset Site) (spin b uX)
      (S := bondsMeeting ({u} : Finset Site)) (by
        intro t ht
        exact ht)
  simpa only [ofLocal_spin, uX] using h

private lemma fm_spinAt_commute_bondAt (Δ : ℝ) (b : Axis)
    (u : Site) (t : Cell × Fin 3)
    (hu : u ≠ (t.1, false)) (hv : u ≠ (t.1 + step t.2, true)) :
    spinAt b u * bondAt Δ t = bondAt Δ t * spinAt b u := by
  have hprod (d : Axis) :
      spinAt b u *
          (spinAt d (t.1, false) * spinAt d (t.1 + step t.2, true)) =
        (spinAt d (t.1, false) * spinAt d (t.1 + step t.2, true)) *
          spinAt b u := by
    rw [← mul_assoc, spinAt_commute b d hu, mul_assoc,
      spinAt_commute b d hv, ← mul_assoc]
  simp only [bondAt, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hprod]

private lemma fm_mul_commute_mul (A B C : LocalAlgebra)
    (hAB : A * B = B * A) (hAC : A * C = C * A) :
    A * (B * C) = (B * C) * A := by
  rw [← mul_assoc, hAB, mul_assoc, hAC, ← mul_assoc]

/-- A bond contributes nothing if the outer spin is away from both its ends and from
the inner spin. -/
private lemma fm_spinAt_double_bond_zero (Δ : ℝ) (b d : Axis)
    (u v : Site) (t : Cell × Fin 3) (huv : u ≠ v)
    (hu : u ≠ (t.1, false)) (hv : u ≠ (t.1 + step t.2, true)) :
    spinAt b u * (bondAt Δ t * spinAt d v - spinAt d v * bondAt Δ t) -
        (bondAt Δ t * spinAt d v - spinAt d v * bondAt Δ t) * spinAt b u = 0 := by
  have hbond :
      spinAt b u * bondAt Δ t = bondAt Δ t * spinAt b u :=
    fm_spinAt_commute_bondAt Δ b u t hu hv
  have hspin :
      spinAt b u * spinAt d v = spinAt d v * spinAt b u :=
    spinAt_commute b d huv
  have hleft := fm_mul_commute_mul
    (spinAt b u) (bondAt Δ t) (spinAt d v) hbond hspin
  have hright := fm_mul_commute_mul
    (spinAt b u) (spinAt d v) (bondAt Δ t) hspin hbond
  simp only [mul_sub, sub_mul, hleft, hright, sub_self]

/-- Expand the double commutator into the finite sum of bonds meeting the inner site. -/
private lemma fm_double_commutator_sum (Δ : ℝ) (b d : Axis) (u v : Site) :
    spinAt b u * commutatorH Δ (spinAt d v) -
        commutatorH Δ (spinAt d v) * spinAt b u =
      ∑ t ∈ bondsMeeting ({v} : Finset Site),
        (spinAt b u * (bondAt Δ t * spinAt d v - spinAt d v * bondAt Δ t) -
          (bondAt Δ t * spinAt d v - spinAt d v * bondAt Δ t) * spinAt b u) := by
  classical
  rw [fm_commutatorH_spinAt, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]

/-- At distinct sites, only bonds meeting both sites can contribute. -/
private lemma fm_double_commutator_common_bonds (Δ : ℝ) (b d : Axis)
    (u v : Site) (huv : u ≠ v) :
    spinAt b u * commutatorH Δ (spinAt d v) -
        commutatorH Δ (spinAt d v) * spinAt b u =
      ∑ t ∈ (bondsMeeting ({u} : Finset Site) ∩ bondsMeeting ({v} : Finset Site)),
        (spinAt b u * (bondAt Δ t * spinAt d v - spinAt d v * bondAt Δ t) -
          (bondAt Δ t * spinAt d v - spinAt d v * bondAt Δ t) * spinAt b u) := by
  classical
  rw [fm_double_commutator_sum Δ b d u v]
  symm
  apply Finset.sum_subset Finset.inter_subset_right
  intro t ht hnot
  have htu : t ∉ bondsMeeting ({u} : Finset Site) := by
    intro h
    exact hnot (Finset.mem_inter.mpr ⟨h, ht⟩)
  have hu : u ≠ (t.1, false) := by
    intro he
    apply htu
    exact mem_bondsMeeting.mpr
      (Or.inl (Finset.mem_singleton.mpr he.symm))
  have hv : u ≠ (t.1 + step t.2, true) := by
    intro he
    apply htu
    exact mem_bondsMeeting.mpr
      (Or.inr (Finset.mem_singleton.mpr he.symm))
  exact fm_spinAt_double_bond_zero Δ b d u v t huv hu hv

/-- Distinct sites on the same sublattice have zero double commutator. -/
private lemma fm_double_commutator_same_sublattice (Δ : ℝ) (b d : Axis)
    (u v : Site) (huv : u ≠ v) (hsame : u.2 = v.2) :
    spinAt b u * commutatorH Δ (spinAt d v) -
        commutatorH Δ (spinAt d v) * spinAt b u = 0 := by
  classical
  rw [fm_double_commutator_common_bonds Δ b d u v huv]
  apply Finset.sum_eq_zero
  intro t ht
  exfalso
  obtain ⟨htu, htv⟩ := Finset.mem_inter.mp ht
  rcases mem_bondsMeeting.mp htu with hu | hu
  · rcases mem_bondsMeeting.mp htv with hv | hv
    · exact huv ((Finset.mem_singleton.mp hu).symm.trans
        (Finset.mem_singleton.mp hv))
    · have hu' : (t.1, false) = u := Finset.mem_singleton.mp hu
      have hv' : (t.1 + step t.2, true) = v := Finset.mem_singleton.mp hv
      have hs : (false : Bool) = true :=
        (congrArg Prod.snd hu').trans
          (hsame.trans (congrArg Prod.snd hv').symm)
      cases hs
  · rcases mem_bondsMeeting.mp htv with hv | hv
    · have hu' : (t.1 + step t.2, true) = u := Finset.mem_singleton.mp hu
      have hv' : (t.1, false) = v := Finset.mem_singleton.mp hv
      have hs : (true : Bool) = false :=
        (congrArg Prod.snd hu').trans
          (hsame.trans (congrArg Prod.snd hv').symm)
      cases hs
    · exact huv ((Finset.mem_singleton.mp hu).symm.trans
        (Finset.mem_singleton.mp hv))

/-- Evaluation of an affine function of the Bloch adjacency matrix on a normalized band. -/
private lemma fm_bandValue_affine (d e : ℝ) (s : Bool) (k : ℝ × ℝ) :
    bandValue s k
        ((d : ℂ) • (1 : Matrix Bool Bool ℂ) + (e : ℂ) • blochA k) =
      d + 3 * e * bandY s k := by
  have hrootR : (Real.sqrt 2) ^ 2 = (2 : ℝ) :=
    Real.sq_sqrt (by norm_num)
  have hroot : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast hrootR
  have hroot0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast
      (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
  have hnorm :
      ((‖blochF k‖ : ℝ) : ℂ) ^ 2 =
        blochF k * (starRingEnd ℂ) (blochF k) := by
    simpa using (RCLike.mul_conj (blochF k)).symm
  have hnorm3 :
      ((‖blochF k‖ : ℝ) : ℂ) ^ 3 =
        blochF k * (starRingEnd ℂ) (blochF k) * (‖blochF k‖ : ℂ) := by
    rw [pow_succ, hnorm]
  have hc :
      star (bandVector s k) ⬝ᵥ
          (((d : ℂ) • (1 : Matrix Bool Bool ℂ) + (e : ℂ) • blochA k) *ᵥ
            bandVector s k) =
        ((d + e * bandSign s * ‖blochF k‖ : ℝ) : ℂ) := by
    cases s <;> by_cases hf : blochF k = 0
    · simp [bandVector, bandSign, hf, blochA, Matrix.mulVec, dotProduct,
        Fintype.sum_bool, Matrix.one_apply]
      <;> field_simp [hroot0]
      <;> ring_nf
      <;> simp only [hroot]
      <;> ring
    · have hn0 : ((‖blochF k‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (norm_ne_zero_iff.mpr hf)
      simp [bandVector, bandSign, hf, blochA, Matrix.mulVec, dotProduct,
        Fintype.sum_bool, Matrix.one_apply]
      <;> field_simp [hroot0, hn0]
      <;> ring_nf
      <;> simp only [hroot, hnorm, hnorm3]
      <;> ring
    · simp [bandVector, bandSign, hf, blochA, Matrix.mulVec, dotProduct,
        Fintype.sum_bool, Matrix.one_apply]
      <;> field_simp [hroot0]
      <;> ring_nf
      <;> simp only [hroot]
      <;> ring
    · have hn0 : ((‖blochF k‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (norm_ne_zero_iff.mpr hf)
      simp [bandVector, bandSign, hf, blochA, Matrix.mulVec, dotProduct,
        Fintype.sum_bool, Matrix.one_apply]
      <;> field_simp [hroot0, hn0]
      <;> ring_nf
      <;> simp only [hroot, hnorm, hnorm3]
      <;> ring
  calc
    bandValue s k
        ((d : ℂ) • (1 : Matrix Bool Bool ℂ) + (e : ℂ) • blochA k) =
        d + e * bandSign s * ‖blochF k‖ := by
      simpa only [bandValue, Complex.ofReal_re] using congrArg Complex.re hc
    _ = d + 3 * e * bandY s k := by
      rw [bandY]
      ring

private def fm_firstDiagonal (Δ cX cZ : ℝ) : Comp → ℝ
  | .X => cX + Δ * cZ
  | .Z => 2 * cX

private def fm_firstOffDiagonal (Δ cX cZ : ℝ) : Comp → ℝ
  | .X => cZ + Δ * cX
  | .Z => 2 * cX

private def fm_comm {R : Type*} [Ring R] (A B : R) : R :=
  A * B - B * A

private lemma fm_comm_swap (A B : LocalAlgebra) :
    fm_comm A B = -fm_comm B A := by
  simp only [fm_comm]
  abel

private lemma fm_comm_add_left (A B C : LocalAlgebra) :
    fm_comm (A + B) C = fm_comm A C + fm_comm B C := by
  simp only [fm_comm, add_mul, mul_add]
  abel

private lemma fm_comm_add_right (A B C : LocalAlgebra) :
    fm_comm A (B + C) = fm_comm A B + fm_comm A C := by
  simp only [fm_comm, add_mul, mul_add]
  abel

private lemma fm_comm_smul_left (z : ℂ) (A B : LocalAlgebra) :
    fm_comm (z • A) B = z • fm_comm A B := by
  simp only [fm_comm, smul_mul_assoc, mul_smul_comm, smul_sub]

private lemma fm_comm_smul_right (z : ℂ) (A B : LocalAlgebra) :
    fm_comm A (z • B) = z • fm_comm A B := by
  simp only [fm_comm, smul_mul_assoc, mul_smul_comm, smul_sub]

private lemma fm_comm_mul_left (A B C : LocalAlgebra) :
    fm_comm (A * B) C = A * fm_comm B C + fm_comm A C * B := by
  simp only [fm_comm]
  noncomm_ring

private lemma fm_comm_mul_right (A B C : LocalAlgebra) :
    fm_comm A (B * C) = fm_comm A B * C + B * fm_comm A C := by
  simp only [fm_comm]
  noncomm_ring

private def fm_unitConfigEquiv : (Unit → Bool) ≃ Bool where
  toFun s := s ()
  invFun b := fun _ => b
  left_inv s := by
    funext x
    cases x
    rfl
  right_inv b := rfl

private lemma fm_unit_sum (f : (Unit → Bool) → ℂ) :
    (∑ s : Unit → Bool, f s) =
      f (fun _ => false) + f (fun _ => true) := by
  classical
  calc
    (∑ s : Unit → Bool, f s) =
        f (fun _ => true) + f (fun _ => false) := by
      simpa only [Fintype.sum_bool] using
        (Fintype.sum_equiv fm_unitConfigEquiv.symm
          (fun b : Bool => f (fun _ => b)) f (fun _ => rfl)).symm
    _ = f (fun _ => false) + f (fun _ => true) := add_comm _ _

private def fm_spin1 (b : Axis) : Op Unit :=
  fun s t => spinMatrix b (s ()) (t ())

private def fm_nextAxis : Axis → Axis
  | .X => .Y
  | .Y => .Z
  | .Z => .X

/-- The cyclic Pauli commutators, calculated in the one-site matrix algebra. -/
private lemma fm_spin1_cyclic (b : Axis) :
    fm_comm (fm_spin1 b) (fm_spin1 (fm_nextAxis b)) =
      Complex.I • fm_spin1 (fm_nextAxis (fm_nextAxis b)) := by
  classical
  ext s t
  change
    (∑ r : Unit → Bool, fm_spin1 b s r * fm_spin1 (fm_nextAxis b) r t) -
        (∑ r : Unit → Bool, fm_spin1 (fm_nextAxis b) s r * fm_spin1 b r t) =
      Complex.I * fm_spin1 (fm_nextAxis (fm_nextAxis b)) s t
  rw [fm_unit_sum, fm_unit_sum]
  cases b <;> cases hs : s () <;> cases ht : t () <;>
    norm_num [fm_spin1, fm_nextAxis, spinMatrix, hs, ht] <;>
    ring_nf <;> norm_num [Complex.I_sq]

/-- Transport the one-site matrix identities to the local algebra. -/
private def fm_siteMap (u : Site) : Op Unit →⋆ₐ[ℂ] LocalAlgebra :=
  (ofLocal ({u} : Finset Site)).comp
    (embedHom
      ⟨fun _ : Unit =>
          (⟨u, Finset.mem_singleton_self u⟩ : ({u} : Finset Site)),
        fun _ _ _ => Subsingleton.elim _ _⟩)

private lemma fm_siteMap_spin (u : Site) (b : Axis) :
    fm_siteMap u (fm_spin1 b) = spinAt b u := by
  rfl

private lemma fm_spinAt_cyclic (b : Axis) (u : Site) :
    fm_comm (spinAt b u) (spinAt (fm_nextAxis b) u) =
      Complex.I • spinAt (fm_nextAxis (fm_nextAxis b)) u := by
  have hm := congrArg (fm_siteMap u) (fm_spin1_cyclic b)
  simpa only [fm_comm, map_sub, map_mul, map_smul, fm_siteMap_spin] using hm

private def fm_spinBracket (b d : Axis) (u : Site) : LocalAlgebra :=
  match b, d with
  | .X, .Y => Complex.I • spinAt .Z u
  | .Y, .Z => Complex.I • spinAt .X u
  | .Z, .X => Complex.I • spinAt .Y u
  | .Y, .X => (-Complex.I) • spinAt .Z u
  | .Z, .Y => (-Complex.I) • spinAt .X u
  | .X, .Z => (-Complex.I) • spinAt .Y u
  | _, _ => 0

private lemma fm_spinAt_bracket (b d : Axis) (u : Site) :
    fm_comm (spinAt b u) (spinAt d u) = fm_spinBracket b d u := by
  cases b <;> cases d
  · simp [fm_comm, fm_spinBracket]
  · simpa only [fm_nextAxis, fm_spinBracket] using fm_spinAt_cyclic .X u
  · rw [fm_comm_swap]
    simpa only [fm_nextAxis, fm_spinBracket, neg_smul] using
      congrArg Neg.neg (fm_spinAt_cyclic .Z u)
  · rw [fm_comm_swap]
    simpa only [fm_nextAxis, fm_spinBracket, neg_smul] using
      congrArg Neg.neg (fm_spinAt_cyclic .X u)
  · simp [fm_comm, fm_spinBracket]
  · simpa only [fm_nextAxis, fm_spinBracket] using fm_spinAt_cyclic .Y u
  · simpa only [fm_nextAxis, fm_spinBracket] using fm_spinAt_cyclic .Z u
  · rw [fm_comm_swap]
    simpa only [fm_nextAxis, fm_spinBracket, neg_smul] using
      congrArg Neg.neg (fm_spinAt_cyclic .Y u)
  · simp [fm_comm, fm_spinBracket]

private def fm_diagonalObservable (Δ : ℝ) (a : Comp) (u v : Site) : LocalAlgebra :=
  match a with
  | .X => spinAt .Y u * spinAt .Y v +
      (Δ : ℂ) • (spinAt .Z u * spinAt .Z v)
  | .Z => spinAt .X u * spinAt .X v + spinAt .Y u * spinAt .Y v

private def fm_offDiagonalObservable (Δ : ℝ) (a : Comp) (u v : Site) : LocalAlgebra :=
  match a with
  | .X => spinAt .Z u * spinAt .Z v +
      (Δ : ℂ) • (spinAt .Y u * spinAt .Y v)
  | .Z => spinAt .X u * spinAt .X v + spinAt .Y u * spinAt .Y v

private def fm_productRemainingAxis : Axis → Axis → Axis
  | .X, .Y => .Z
  | .Y, .X => .Z
  | .X, .Z => .Y
  | .Z, .X => .Y
  | .Y, .Z => .X
  | .Z, .Y => .X
  | _, _ => .X

private lemma fm_comm_zero (A : LocalAlgebra) : fm_comm A 0 = 0 := by
  simp only [fm_comm, mul_zero, zero_mul, sub_zero]

/-- The double commutator at one site. -/
private lemma fm_double_single (a b : Axis) (u : Site) :
    fm_comm (spinAt a u) (fm_comm (spinAt b u) (spinAt a u)) =
      if a = b then 0 else -spinAt b u := by
  rw [fm_spinAt_bracket]
  cases a <;> cases b <;>
    simp only [fm_spinBracket, fm_comm_smul_right, fm_spinAt_bracket, fm_comm_zero, smul_smul,
      reduceCtorEq, if_true, if_false, neg_mul_neg, Complex.I_mul_I, neg_one_smul]

private lemma fm_ring_same {A B C : LocalAlgebra} (h : A * C = C * A) :
    fm_comm A (fm_comm (B * C) A) = fm_comm A (fm_comm B A) * C := by
  have h1 : fm_comm (B * C) A = fm_comm B A * C := by
    simp only [fm_comm, sub_mul, mul_assoc, h]
  have h2 : ∀ K : LocalAlgebra, fm_comm A (K * C) = fm_comm A K * C := by
    intro K
    simp only [fm_comm, sub_mul, mul_assoc, h]
  rw [h1, h2]

private lemma fm_ring_cross {A B C D : LocalAlgebra} (h1 : A * C = C * A) (h2 : A * D = D * A)
    (h3 : B * D = D * B) :
    fm_comm A (fm_comm (B * C) D) = fm_comm A B * fm_comm C D := by
  have h4 : fm_comm (B * C) D = B * fm_comm C D := by
    simp only [fm_comm, mul_sub]
    rw [mul_assoc, ← mul_assoc D B C, ← h3, mul_assoc]
  have h5 : fm_comm C D * A = A * fm_comm C D := by
    have hc : Commute A (fm_comm C D) :=
      ((show Commute A C from h1).mul_right (show Commute A D from h2)).sub_right
        ((show Commute A D from h2).mul_right (show Commute A C from h1))
    exact hc.eq.symm
  rw [h4]
  change A * (B * fm_comm C D) - B * fm_comm C D * A = (A * B - B * A) * fm_comm C D
  rw [mul_assoc B, h5, sub_mul, mul_assoc A, mul_assoc B]

/-- The product of the two single-site commutators at the ends of a bond. -/
private lemma fm_bracket_product (a b : Axis) (u v : Site) :
    fm_comm (spinAt a u) (spinAt b u) * fm_comm (spinAt b v) (spinAt a v) =
      if a = b then 0
      else spinAt (fm_productRemainingAxis a b) u * spinAt (fm_productRemainingAxis a b) v := by
  rw [fm_spinAt_bracket, fm_spinAt_bracket]
  cases a <;> cases b <;>
    simp only [fm_spinBracket, fm_productRemainingAxis, smul_mul_smul_comm, zero_mul,
      reduceCtorEq, if_true, if_false, neg_mul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- One product of a bond: `p, q` select the ends of the outer and the inner spin. -/
private lemma fm_double_spin_product_ends (a b : Axis) {u v : Site} (huv : u ≠ v) (p q : Bool) :
    fm_comm (spinAt a (if p then v else u))
        (fm_comm (spinAt b u * spinAt b v) (spinAt a (if q then v else u))) =
      if a = b then 0
      else if p = q then -(spinAt b u * spinAt b v)
      else spinAt (fm_productRemainingAxis a b) u * spinAt (fm_productRemainingAxis a b) v := by
  have c1 : ∀ d e : Axis, spinAt d u * spinAt e v = spinAt e v * spinAt d u := fun d e =>
    spinAt_commute d e huv
  cases p <;> cases q
  · simp only [Bool.false_eq_true, if_false, if_true]
    rw [fm_ring_same (c1 a b), fm_double_single]
    split_ifs
    · exact zero_mul _
    · exact neg_mul _ _
  · simp only [Bool.false_eq_true, if_false, if_true]
    rw [fm_ring_cross (c1 a b) (c1 a a) (c1 b a), fm_bracket_product]
  · simp only [Bool.false_eq_true, if_false, if_true, Bool.true_eq_false]
    rw [c1 b b, fm_ring_cross (c1 b a).symm (c1 a a).symm (c1 a b).symm, fm_bracket_product]
    split_ifs
    · rfl
    · exact (c1 _ _).symm
  · simp only [if_true]
    rw [c1 b b, fm_ring_same (c1 b a).symm, fm_double_single]
    split_ifs
    · exact zero_mul _
    · exact neg_mul _ _

/-- Both diagonal and cross-end double commutators of a single bond.
`false` selects its `A` end and `true` selects its `B` end. -/
private lemma fm_double_bond_ends (Δ : ℝ) (a : Comp) (c : Cell)
    (α : Fin 3) (p q : Bool) :
    fm_comm
        (spinAt a.axis (if p then (c + step α, true) else (c, false)))
        (fm_comm (bondAt Δ (c, α))
          (spinAt a.axis (if q then (c + step α, true) else (c, false)))) =
      if p = q then
        -fm_diagonalObservable Δ a (c, false) (c + step α, true)
      else
        fm_offDiagonalObservable Δ a (c, false) (c + step α, true) := by
  have huv : ((c, false) : Site) ≠ (c + step α, true) := by
    intro he
    exact Bool.false_ne_true (congrArg Prod.snd he)
  have hb : bondAt Δ (c, α) = spinAt .X (c, false) * spinAt .X (c + step α, true)
      + spinAt .Y (c, false) * spinAt .Y (c + step α, true)
      + (Δ : ℂ) • (spinAt .Z (c, false) * spinAt .Z (c + step α, true)) := rfl
  rw [hb]
  generalize ((c, false) : Site) = u at huv ⊢
  generalize ((c + step α, true) : Site) = v at huv ⊢
  rw [fm_comm_add_left, fm_comm_add_left, fm_comm_smul_left, fm_comm_add_right, fm_comm_add_right,
    fm_comm_smul_right, fm_double_spin_product_ends _ _ huv, fm_double_spin_product_ends _ _ huv,
    fm_double_spin_product_ends _ _ huv]
  by_cases hpq : p = q
  · cases a <;>
      simp only [hpq, Comp.axis, fm_diagonalObservable, reduceCtorEq, if_true, if_false, smul_neg,
        smul_zero, zero_add, add_zero, neg_add]
  · cases a <;>
      simp only [hpq, Comp.axis, fm_offDiagonalObservable, fm_productRemainingAxis, reduceCtorEq,
        if_true, if_false, smul_zero, zero_add, add_zero]
    exact add_comm _ _

private lemma fm_diagonalObservable_mean {Δ : ℝ} {ω : State} {cX cZ : ℝ}
    (h : ∀ (c : Cell) (α : Fin 3),
      ω (spinAt .X (c, false) * spinAt .X (c + step α, true)) = cX ∧
      ω (spinAt .Y (c, false) * spinAt .Y (c + step α, true)) = cX ∧
      ω (spinAt .Z (c, false) * spinAt .Z (c + step α, true)) = cZ)
    (a : Comp) (c : Cell) (α : Fin 3) :
    ω (fm_diagonalObservable Δ a (c, false) (c + step α, true)) =
      ((fm_firstDiagonal Δ cX cZ a : ℝ) : ℂ) := by
  cases a <;>
    simp only [fm_diagonalObservable, fm_firstDiagonal, map_add, map_smul,
      smul_eq_mul, (h c α).1, (h c α).2.1, (h c α).2.2] <;>
    push_cast <;> ring

private lemma fm_offDiagonalObservable_mean {Δ : ℝ} {ω : State} {cX cZ : ℝ}
    (h : ∀ (c : Cell) (α : Fin 3),
      ω (spinAt .X (c, false) * spinAt .X (c + step α, true)) = cX ∧
      ω (spinAt .Y (c, false) * spinAt .Y (c + step α, true)) = cX ∧
      ω (spinAt .Z (c, false) * spinAt .Z (c + step α, true)) = cZ)
    (a : Comp) (c : Cell) (α : Fin 3) :
    ω (fm_offDiagonalObservable Δ a (c, false) (c + step α, true)) =
      ((fm_firstOffDiagonal Δ cX cZ a : ℝ) : ℂ) := by
  cases a <;>
    simp only [fm_offDiagonalObservable, fm_firstOffDiagonal, map_add, map_smul,
      smul_eq_mul, (h c α).1, (h c α).2.1, (h c α).2.2] <;>
    push_cast <;> ring

private lemma fm_phase_neg (k : ℝ × ℝ) (R : Cell) :
    star (phase k (-R)) = phase k R := by
  unfold phase
  change (starRingEnd ℂ) (Complex.exp _) = Complex.exp _
  rw [← Complex.exp_conj]
  congr 1
  simp <;> ring

/-- Fourier transform of the diagonal and three-neighbour spatial kernel. -/
private lemma fm_fourier_first_kernel (d e : ℝ) (k : ℝ × ℝ) (α β : Bool) :
    (∑ᶠ R : Cell, star (phase k R) *
      (if α = β then
        if R = 0 then ((-3 / 2 * d : ℝ) : ℂ) else 0
      else
        ∑ γ : Fin 3,
          if R = (if β then step γ else -step γ) then
            ((-1 / 2 * e : ℝ) : ℂ)
          else 0)) =
      (((( -3 / 2 * d : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ)) +
        (((-1 / 2 * e : ℝ) : ℂ) • blochA k)) α β := by
  classical
  let S : Finset Cell := {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)}
  let F : Cell → ℂ := fun R =>
    star (phase k R) *
      (if α = β then
        if R = 0 then ((-3 / 2 * d : ℝ) : ℂ) else 0
      else
        ∑ γ : Fin 3,
          if R = (if β then step γ else -step γ) then
            ((-1 / 2 * e : ℝ) : ℂ)
          else 0)
  have hzCell : (0 : Cell) = (0, 0) := rfl
  change (∑ᶠ R : Cell, F R) = _
  have hs : Function.support F ⊆ (S : Set Cell) := by
    intro R hR
    by_contra hnot
    have h0 : R ≠ 0 := by
      intro h
      apply hnot
      simp [S, h, hzCell]
    have hsteps : ∀ γ : Fin 3, R ≠ (if β then step γ else -step γ) := by
      intro γ h
      apply hnot
      rw [h]
      cases β <;> fin_cases γ <;> norm_num [S, step]
    change F R ≠ 0 at hR
    apply hR
    by_cases hab : α = β
    · simp [F, hab, h0]
    · simp [F, hab, hsteps]
  have hzero : phase k (0, 0) = 1 := by
    simp [phase]
  have hneg₁ :
      (starRingEnd ℂ) (phase k (-1, 0)) = phase k (1, 0) := by
    simpa using fm_phase_neg k (1, 0)
  have hneg₂ :
      (starRingEnd ℂ) (phase k (0, -1)) = phase k (0, 1) := by
    simpa using fm_phase_neg k (0, 1)
  rw [finsum_eq_sum_of_support_subset _ hs]
  cases α <;> cases β <;>
    simp [F, S, Fin.sum_univ_succ, step, Matrix.one_apply,
      blochA, blochF, hzCell, hzero, Complex.star_def,
      hneg₁, hneg₂, smul_eq_mul] <;>
    ring

/-- The three bonds incident to the site of the inner spin. -/
private lemma fm_commutatorH_three (Δ : ℝ) (b : Axis) (R : Cell) (β : Bool) :
    commutatorH Δ (spinAt b (R, β)) =
      ∑ γ : Fin 3,
        fm_comm
          (bondAt Δ (if β then (R - step γ, γ) else (R, γ)))
          (spinAt b (R, β)) := by
  classical
  rw [fm_commutatorH_spinAt]
  have hmeet :
      bondsMeeting ({(R, β)} : Finset Site) =
        Finset.univ.image
          (fun γ : Fin 3 => if β then (R - step γ, γ) else (R, γ)) := by
    ext t
    simp [bondsMeeting]
  rw [hmeet]
  rw [Finset.sum_image]
  · rfl
  · intro i hi j hj hij
    cases β <;> exact congrArg Prod.snd hij

/-- The spatial first-moment kernel, before taking its finite Fourier transform. -/
private lemma fm_first_spatial_kernel (Δ : ℝ) (ω : State) (a : Comp)
    (d e : ℝ)
    (hlocal : ∀ (c : Cell) (α : Fin 3) (p q : Bool),
      ω (fm_comm
          (spinAt a.axis (if p then (c + step α, true) else (c, false)))
          (fm_comm (bondAt Δ (c, α))
            (spinAt a.axis (if q then (c + step α, true) else (c, false))))) =
        if p = q then -(d : ℂ) else (e : ℂ))
    (R : Cell) (α β : Bool) :
    ω (staggeredAt a ((0, 0), α) * commutatorH Δ (staggeredAt a (R, β)) -
        commutatorH Δ (staggeredAt a (R, β)) * staggeredAt a ((0, 0), α)) / 2 =
      if α = β then
        if R = 0 then ((-3 / 2 * d : ℝ) : ℂ) else 0
      else
        ∑ γ : Fin 3,
          if R = (if β then step γ else -step γ) then
            ((-1 / 2 * e : ℝ) : ℂ)
          else 0 := by
  classical
  have hterm (c : Cell) (γ : Fin 3) (q : Bool) (u : Site) :
      ω (fm_comm (spinAt a.axis u)
        (fm_comm (bondAt Δ (c, γ))
          (spinAt a.axis (if q then (c + step γ, true) else (c, false))))) =
        if u = (c, false) then
          (if false = q then -(d : ℂ) else (e : ℂ))
        else if u = (c + step γ, true) then
          (if true = q then -(d : ℂ) else (e : ℂ))
        else 0 := by
    by_cases hu : u = (c, false)
    · subst u
      simpa using hlocal c γ false q
    · by_cases hv : u = (c + step γ, true)
      · subst u
        simpa using hlocal c γ true q
      · have huv :
            u ≠ (if q then (c + step γ, true) else (c, false)) := by
          cases q
          · simpa using hu
          · simpa using hv
        have hz :
            fm_comm (spinAt a.axis u)
              (fm_comm (bondAt Δ (c, γ))
                (spinAt a.axis
                  (if q then (c + step γ, true) else (c, false)))) = 0 :=
          fm_spinAt_double_bond_zero Δ a.axis a.axis u
            (if q then (c + step γ, true) else (c, false))
            (c, γ) huv hu hv
        simp only [hz, map_zero, if_neg hu, if_neg hv]
  have hterm' (γ : Fin 3) :
      ω (fm_comm (spinAt a.axis (0, α))
        (fm_comm
          (bondAt Δ (if β then (R - step γ, γ) else (R, γ)))
          (spinAt a.axis (R, β)))) =
        if α = β then
          (if R = 0 then -(d : ℂ) else 0)
        else
          (if R = (if β then step γ else -step γ) then (e : ℂ) else 0) := by
    cases β
    · have hh := hterm R γ false (0, α)
      cases α
      · simpa [eq_comm] using hh
      · have hrel :
            ((0 : Cell) = R + step γ) ↔ R = -step γ := by
          constructor
          · intro he
            simpa using congrArg (fun x : Cell => x - step γ) he.symm
          · intro he
            simp [he]
        simpa [hrel] using hh
    · have hh := hterm (R - step γ) γ true (0, α)
      cases α
      · have hrel :
            ((0 : Cell) = R - step γ) ↔ R = step γ := by
          constructor
          · intro he
            simpa using congrArg (fun x : Cell => x + step γ) he.symm
          · intro he
            simp [he]
        simpa [hrel, sub_add_cancel] using hh
      · simpa [sub_add_cancel, eq_comm] using hh
  have hsum :
      ω (fm_comm (spinAt a.axis (0, α))
        (commutatorH Δ (spinAt a.axis (R, β)))) =
        ∑ γ : Fin 3,
          (if α = β then
            (if R = 0 then -(d : ℂ) else 0)
          else
            (if R = (if β then step γ else -step γ) then (e : ℂ) else 0)) := by
    rw [fm_commutatorH_three]
    simp only [fm_comm, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, map_sum]
    apply Finset.sum_congr rfl
    intro γ hγ
    exact hterm' γ
  have hscale :
      ω (staggeredAt a ((0, 0), α) * commutatorH Δ (staggeredAt a (R, β)) -
        commutatorH Δ (staggeredAt a (R, β)) * staggeredAt a ((0, 0), α)) =
        ((sublatticeSign α : ℂ) * (sublatticeSign β : ℂ)) *
          ω (fm_comm (spinAt a.axis (0, α))
            (commutatorH Δ (spinAt a.axis (R, β)))) := by
    change
      ω (fm_comm
        ((sublatticeSign α : ℂ) • spinAt a.axis (0, α))
        (commutatorH Δ
          ((sublatticeSign β : ℂ) • spinAt a.axis (R, β)))) = _
    rw [commutatorH_smul, fm_comm_smul_left, fm_comm_smul_right]
    simp only [map_smul, smul_eq_mul, mul_assoc]
  rw [hscale, hsum]
  by_cases hab : α = β
  · subst β
    by_cases hR : R = 0
    · cases α <;>
        simp [hR, sublatticeSign, Fin.sum_univ_succ] <;>
        push_cast <;> ring
    · simp [hR]
  · simp only [if_neg hab]
    have hsign :
        (sublatticeSign α : ℂ) * (sublatticeSign β : ℂ) = -1 := by
      cases α <;> cases β <;> simp_all [sublatticeSign]
    rw [hsign, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro γ hγ
    by_cases hR : R = (if β then step γ else -step γ)
    · simp only [if_pos hR]
      push_cast
      ring
    · simp only [if_neg hR, mul_zero, zero_div]

/-- The remaining finite-support and Fourier calculation, separated from the Pauli algebra.
The local hypothesis records the two possible means of a bond double commutator. -/
private lemma fm_momentMatrix_from_local (Δ : ℝ) (ω : State) (a : Comp)
    (d e : ℝ)
    (hlocal : ∀ (c : Cell) (α : Fin 3) (p q : Bool),
      ω (fm_comm
          (spinAt a.axis (if p then (c + step α, true) else (c, false)))
          (fm_comm (bondAt Δ (c, α))
            (spinAt a.axis (if q then (c + step α, true) else (c, false))))) =
        if p = q then -(d : ℂ) else (e : ℂ))
    (k : ℝ × ℝ) :
    momentMatrix ω Δ a 1 k =
      (((-3 / 2 * d : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ)) +
        (((-1 / 2 * e : ℝ) : ℂ) • blochA k) := by
  ext α β
  simp only [momentMatrix, Function.iterate_one]
  simp_rw [fm_first_spatial_kernel Δ ω a d e hlocal]
  exact fm_fourier_first_kernel d e k α β

/-- The remaining local calculation: the diagonal and nearest-neighbour double commutators,
followed by their finite Fourier sums. -/
private lemma fm_momentMatrix_one {Δ : ℝ} {ω : State} {cX cZ : ℝ}
    (h : ∀ (c : Cell) (α : Fin 3),
      ω (spinAt .X (c, false) * spinAt .X (c + step α, true)) = cX ∧
      ω (spinAt .Y (c, false) * spinAt .Y (c + step α, true)) = cX ∧
      ω (spinAt .Z (c, false) * spinAt .Z (c + step α, true)) = cZ)
    (a : Comp) (k : ℝ × ℝ) :
    momentMatrix ω Δ a 1 k =
      (((-3 / 2 * fm_firstDiagonal Δ cX cZ a : ℝ) : ℂ) •
          (1 : Matrix Bool Bool ℂ)) +
        (((-1 / 2 * fm_firstOffDiagonal Δ cX cZ a : ℝ) : ℂ) • blochA k) := by
  apply fm_momentMatrix_from_local Δ ω a
    (fm_firstDiagonal Δ cX cZ a) (fm_firstOffDiagonal Δ cX cZ a) _ k
  intro c α p q
  rw [fm_double_bond_ends]
  split_ifs
  · rw [map_neg, fm_diagonalObservable_mean h a c α]
  · exact fm_offDiagonalObservable_mean h a c α

/-- The first moment of the component `Z`: `m₁ = -3 c_X (1 + y_s)`. -/
theorem bandValue_momentMatrix_one_Z {Δ : ℝ} {ω : State} {cX cZ : ℝ}
    (h : ∀ (c : Cell) (α : Fin 3),
      ω (spinAt .X (c, false) * spinAt .X (c + step α, true)) = cX ∧
      ω (spinAt .Y (c, false) * spinAt .Y (c + step α, true)) = cX ∧
      ω (spinAt .Z (c, false) * spinAt .Z (c + step α, true)) = cZ) (s : Bool) (k : ℝ × ℝ) :
    bandValue s k (momentMatrix ω Δ .Z 1 k) = -3 * cX * (1 + bandY s k) := by
  rw [fm_momentMatrix_one h .Z k, fm_bandValue_affine]
  simp only [fm_firstDiagonal, fm_firstOffDiagonal]
  ring

/-- The first moment of the component `X`:
`m₁ = -(3/2) [(1 + Δ y_s) c_X + (Δ + y_s) c_Z]`. -/
theorem bandValue_momentMatrix_one_X {Δ : ℝ} {ω : State} {cX cZ : ℝ}
    (h : ∀ (c : Cell) (α : Fin 3),
      ω (spinAt .X (c, false) * spinAt .X (c + step α, true)) = cX ∧
      ω (spinAt .Y (c, false) * spinAt .Y (c + step α, true)) = cX ∧
      ω (spinAt .Z (c, false) * spinAt .Z (c + step α, true)) = cZ) (s : Bool) (k : ℝ × ℝ) :
    bandValue s k (momentMatrix ω Δ .X 1 k)
      = -(3 / 2) * ((1 + Δ * bandY s k) * cX + (Δ + bandY s k) * cZ) := by
  rw [fm_momentMatrix_one h .X k, fm_bandValue_affine]
  simp only [fm_firstDiagonal, fm_firstOffDiagonal]
  ring

end HoneycombXXZ
