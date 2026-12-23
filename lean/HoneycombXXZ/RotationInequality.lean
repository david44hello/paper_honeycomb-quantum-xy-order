-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.StatementsB
public import HoneycombXXZ.EnergyLimit

/-!
# The rotation inequality between the energies at `Δ` and at `2 / (1 + Δ)`
-/

@[expose] public section

open scoped Matrix ComplexOrder

noncomputable section

namespace HoneycombXXZ

private lemma sum_bool {M : Type*} [AddCommMonoid M] (f : Bool → M) :
    ∑ b : Bool, f b = f false + f true := by
  have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [huniv, Finset.sum_pair (by decide : false ≠ true)]

private def invSqrt2 : ℂ := (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)

private lemma star_invSqrt2 : star invSqrt2 = invSqrt2 := by
  unfold invSqrt2
  rw [← starRingEnd_apply, Complex.conj_ofReal]

private lemma conj_invSqrt2 : (starRingEnd ℂ) invSqrt2 = invSqrt2 := by
  unfold invSqrt2
  exact Complex.conj_ofReal _

private lemma invSqrt2_mul_self : invSqrt2 * invSqrt2 = (1 / 2 : ℂ) := by
  unfold invSqrt2
  rw [← Complex.ofReal_mul]
  have h : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv_rev, Real.mul_self_sqrt (by norm_num), one_div]
  rw [h]
  push_cast
  rfl

private lemma invSqrt2_sq : invSqrt2 ^ 2 = (1 / 2 : ℂ) := by
  rw [sq, invSqrt2_mul_self]

private lemma star_I : star Complex.I = -Complex.I := by
  rw [← starRingEnd_apply, Complex.conj_I]

private lemma I_pow_three : Complex.I ^ 3 = -Complex.I := by
  calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
    _ = -Complex.I := by rw [Complex.I_sq]; ring

private def hadamardMat : Matrix Bool Bool ℂ :=
  fun s t => invSqrt2 * if s && t then -1 else 1

private lemma hadamardMat_conjTranspose : hadamardMatᴴ = hadamardMat := by
  ext s t
  simp only [Matrix.conjTranspose_apply]
  cases s <;> cases t <;> simp [hadamardMat, star_invSqrt2, conj_invSqrt2]

private lemma hadamardMat_mul_self : hadamardMatᴴ * hadamardMat = 1 := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, sum_bool]
  cases s <;> cases t <;>
    simp [hadamardMat, star_invSqrt2, conj_invSqrt2] <;>
    (try ring_nf) <;> (try simp only [invSqrt2_sq, invSqrt2_mul_self]) <;> ring

private lemma hadamardMat_mul_self' : hadamardMat * hadamardMatᴴ = 1 := by
  rw [hadamardMat_conjTranspose]
  have h := hadamardMat_mul_self
  rwa [hadamardMat_conjTranspose] at h

private lemma hadamardMat_conj_X :
    hadamardMatᴴ * spinMatrix .X * hadamardMat = (1 : ℂ) • spinMatrix .Z := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    sum_bool]
  cases s <;> cases t <;>
    simp [hadamardMat, spinMatrix, star_invSqrt2, conj_invSqrt2] <;>
    (try ring_nf) <;> (try simp only [invSqrt2_sq, invSqrt2_mul_self]) <;> ring

private lemma hadamardMat_conj_Y :
    hadamardMatᴴ * spinMatrix .Y * hadamardMat = (-1 : ℂ) • spinMatrix .Y := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    sum_bool]
  cases s <;> cases t <;>
    simp [hadamardMat, spinMatrix, star_invSqrt2, conj_invSqrt2] <;>
    (try ring_nf) <;> (try simp only [invSqrt2_sq, invSqrt2_mul_self]) <;> ring

private lemma hadamardMat_conj_Z :
    hadamardMatᴴ * spinMatrix .Z * hadamardMat = (1 : ℂ) • spinMatrix .X := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    sum_bool]
  cases s <;> cases t <;>
    simp [hadamardMat, spinMatrix, star_invSqrt2, conj_invSqrt2] <;>
    (try ring_nf) <;> (try simp only [invSqrt2_sq, invSqrt2_mul_self]) <;> ring

private def yzRotMat : Matrix Bool Bool ℂ :=
  fun s t => invSqrt2 * if s = t then 1 else -Complex.I

private lemma yzRotMat_mul_self : yzRotMatᴴ * yzRotMat = 1 := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, sum_bool]
  cases s <;> cases t <;>
    simp [yzRotMat, star_invSqrt2, conj_invSqrt2, star_I, Complex.conj_I] <;>
    (try ring_nf) <;> (try simp only [invSqrt2_sq, invSqrt2_mul_self, Complex.I_sq, I_pow_three]) <;> ring

private lemma yzRotMat_mul_self' : yzRotMat * yzRotMatᴴ = 1 := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, sum_bool]
  cases s <;> cases t <;>
    simp [yzRotMat, star_invSqrt2, conj_invSqrt2, star_I, Complex.conj_I] <;>
    (try ring_nf) <;> (try simp only [invSqrt2_sq, invSqrt2_mul_self, Complex.I_sq, I_pow_three]) <;> ring

private lemma yzRotMat_conj_X :
    yzRotMatᴴ * spinMatrix .X * yzRotMat = (1 : ℂ) • spinMatrix .X := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    sum_bool]
  cases s <;> cases t <;>
    simp [yzRotMat, spinMatrix, star_invSqrt2, conj_invSqrt2, star_I, Complex.conj_I] <;>
    (try ring_nf) <;> (try simp only [invSqrt2_sq, invSqrt2_mul_self, Complex.I_sq, I_pow_three]) <;> ring

private lemma yzRotMat_conj_Y :
    yzRotMatᴴ * spinMatrix .Y * yzRotMat = (-1 : ℂ) • spinMatrix .Z := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    sum_bool]
  cases s <;> cases t <;>
    simp [yzRotMat, spinMatrix, star_invSqrt2, conj_invSqrt2, star_I, Complex.conj_I] <;>
    (try ring_nf) <;> (try simp only [invSqrt2_sq, invSqrt2_mul_self, Complex.I_sq, I_pow_three]) <;> ring

private lemma yzRotMat_conj_Z :
    yzRotMatᴴ * spinMatrix .Z * yzRotMat = (1 : ℂ) • spinMatrix .Y := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    sum_bool]
  cases s <;> cases t <;>
    simp [yzRotMat, spinMatrix, star_invSqrt2, conj_invSqrt2, star_I, Complex.conj_I] <;>
    (try ring_nf) <;> (try simp only [invSqrt2_sq, invSqrt2_mul_self, Complex.I_sq, I_pow_three]) <;> ring

private lemma spin_apply_of {V : Type*} {a : Axis} {u : V} {s t : V → Bool}
    (h : ∀ v, v ≠ u → s v = t v) :
    spin a u s t = spinMatrix a (s u) (t u) :=
  embed_apply_of (fun _ : Unit => u) ((fun s t => spinMatrix a (s ()) (t ())) : Op Unit)
    (fun v hv => h v (fun hvu => hv ⟨(), hvu.symm⟩))

private lemma spin_apply_of_not {V : Type*} {a : Axis} {u : V} {s t : V → Bool}
    (h : ¬ ∀ v, v ≠ u → s v = t v) :
    spin a u s t = 0 :=
  embed_apply_of_not (fun _ : Unit => u) ((fun s t => spinMatrix a (s ()) (t ())) : Op Unit)
    (fun h' => h fun v hv => h' v fun ⟨_, hu⟩ => hv hu.symm)

private def tensorOp {V : Type*} [Fintype V] (M : V → Matrix Bool Bool ℂ) : Op V :=
  fun s t => ∏ v : V, M v (s v) (t v)

private lemma tensorOp_one {V : Type*} [Fintype V] [DecidableEq V] :
    tensorOp (fun _ : V => (1 : Matrix Bool Bool ℂ)) = (1 : Op V) := by
  ext s t
  simp only [tensorOp, Matrix.one_apply]
  by_cases h : s = t
  · subst h
    simp
  · rw [if_neg h]
    have hex : ∃ v : V, s v ≠ t v := by
      by_contra hall
      push_neg at hall
      exact h (funext hall)
    obtain ⟨v, hv⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

private lemma tensorOp_conjTranspose {V : Type*} [Fintype V]
    (M : V → Matrix Bool Bool ℂ) :
    (tensorOp M)ᴴ = tensorOp (fun v => (M v)ᴴ) := by
  ext s t
  simp only [tensorOp, Matrix.conjTranspose_apply, ← starRingEnd_apply, map_prod]

private lemma tensorOp_mul {V : Type*} [Fintype V] [DecidableEq V]
    (M N : V → Matrix Bool Bool ℂ) :
    tensorOp M * tensorOp N = tensorOp (fun v => M v * N v) := by
  ext s t
  simp only [tensorOp, Matrix.mul_apply]
  rw [Finset.prod_univ_sum]
  have hpi : Fintype.piFinset (fun _ : V => (Finset.univ : Finset Bool)) = Finset.univ := by
    ext r
    simp
  rw [hpi]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.prod_mul_distrib]

private lemma spin_eq_tensorOp {V : Type*} [Fintype V] [DecidableEq V]
    (a : Axis) (u : V) :
    spin a u = tensorOp (fun v => if v = u then spinMatrix a else 1) := by
  ext s t
  by_cases h : ∀ v : V, v ≠ u → s v = t v
  · rw [spin_apply_of h]
    simp only [tensorOp]
    rw [Finset.prod_eq_single u]
    · simp
    · intro v _ hvu
      simp [hvu, Matrix.one_apply, h v hvu]
    · intro hu
      exact absurd (Finset.mem_univ u) hu
  · rw [spin_apply_of_not h]
    simp only [tensorOp]
    have hex : ∃ v : V, v ≠ u ∧ s v ≠ t v := by
      by_contra hall
      push_neg at hall
      exact h hall
    obtain ⟨v, hvu, hst⟩ := hex
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hvu, Matrix.one_apply, hst])

private lemma tensorOp_smul_single {V : Type*} [Fintype V] [DecidableEq V]
    (u : V) (c : ℂ) (A : Matrix Bool Bool ℂ) :
    tensorOp (fun v => if v = u then c • A else 1) =
      c • tensorOp (fun v => if v = u then A else 1) := by
  ext s t
  simp only [tensorOp, Matrix.smul_apply, smul_eq_mul]
  have h1 := Finset.mul_prod_erase Finset.univ
    (fun v => (if v = u then c • A else 1) (s v) (t v)) (Finset.mem_univ u)
  have h2 := Finset.mul_prod_erase Finset.univ
    (fun v => (if v = u then A else 1) (s v) (t v)) (Finset.mem_univ u)
  rw [← h1, ← h2]
  simp only [ite_true, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  congr 1
  congr 1
  refine Finset.prod_congr rfl fun v hv => ?_
  simp [(Finset.mem_erase.mp hv).1]

private lemma prodUnitary_isUnitary {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix Bool Bool ℂ} (hW : Wᴴ * W = 1) :
    (tensorOp (fun _ : V => W))ᴴ * tensorOp (fun _ : V => W) = 1 := by
  rw [tensorOp_conjTranspose, tensorOp_mul]
  simp only [hW]
  exact tensorOp_one

private lemma prodUnitary_conj_spin {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix Bool Bool ℂ} (hW : Wᴴ * W = 1)
    {a b : Axis} {ε : ℂ} (hrot : Wᴴ * spinMatrix a * W = ε • spinMatrix b) (u : V) :
    (tensorOp (fun _ : V => W))ᴴ * spin a u * tensorOp (fun _ : V => W) = ε • spin b u := by
  rw [spin_eq_tensorOp a u, spin_eq_tensorOp b u, tensorOp_conjTranspose, tensorOp_mul,
    tensorOp_mul]
  have hfun : (fun v : V => Wᴴ * (if v = u then spinMatrix a else 1) * W) =
      (fun v : V => if v = u then ε • spinMatrix b else 1) := by
    funext v
    by_cases hv : v = u
    · simp [hv, hrot]
    · simp [hv, hW]
  rw [hfun, tensorOp_smul_single]

private lemma prodUnitary_conj_spin_mul {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix Bool Bool ℂ} (hW : Wᴴ * W = 1) (hW' : W * Wᴴ = 1)
    {a b : Axis} {ε : ℂ}
    (hrot : Wᴴ * spinMatrix a * W = ε • spinMatrix b) (hε : ε * ε = 1) (u v : V) :
    (tensorOp (fun _ : V => W))ᴴ * (spin a u * spin a v) * tensorOp (fun _ : V => W) =
      spin b u * spin b v := by
  set U : Op V := tensorOp (fun _ : V => W)
  have hU : U * Uᴴ = 1 := by
    change tensorOp (fun _ : V => W) * (tensorOp (fun _ : V => W))ᴴ = 1
    rw [tensorOp_conjTranspose, tensorOp_mul]
    simp only [hW']
    exact tensorOp_one
  have hconj (w : V) : Uᴴ * spin a w * U = ε • spin b w := prodUnitary_conj_spin hW hrot w
  calc Uᴴ * (spin a u * spin a v) * U
      = Uᴴ * spin a u * (1 * spin a v) * U := by simp [Matrix.mul_assoc]
    _ = Uᴴ * spin a u * ((U * Uᴴ) * spin a v) * U := by rw [hU]
    _ = (Uᴴ * spin a u * U) * (Uᴴ * spin a v * U) := by simp [Matrix.mul_assoc]
    _ = (ε • spin b u) * (ε • spin b v) := by rw [hconj u, hconj v]
    _ = (ε * ε) • (spin b u * spin b v) := by rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    _ = spin b u * spin b v := by rw [hε, one_smul]

private def uXZ (V : Type*) [Fintype V] : Op V := tensorOp (fun _ : V => hadamardMat)

private def uYZ (V : Type*) [Fintype V] : Op V := tensorOp (fun _ : V => yzRotMat)

private lemma uXZ_unitary (V : Type*) [Fintype V] [DecidableEq V] :
    (uXZ V)ᴴ * uXZ V = 1 :=
  prodUnitary_isUnitary hadamardMat_mul_self

private lemma uYZ_unitary (V : Type*) [Fintype V] [DecidableEq V] :
    (uYZ V)ᴴ * uYZ V = 1 :=
  prodUnitary_isUnitary yzRotMat_mul_self

private lemma uXZ_conj_bondTerm {V : Type*} [Fintype V] [DecidableEq V] (Δ : ℝ) (u v : V) :
    (uXZ V)ᴴ * bondTerm Δ u v * uXZ V =
      spin .Z u * spin .Z v + spin .Y u * spin .Y v + (Δ : ℂ) • (spin .X u * spin .X v) := by
  simp only [uXZ, bondTerm, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [prodUnitary_conj_spin_mul hadamardMat_mul_self hadamardMat_mul_self'
        hadamardMat_conj_X (by norm_num),
      prodUnitary_conj_spin_mul hadamardMat_mul_self hadamardMat_mul_self'
        hadamardMat_conj_Y (by norm_num),
      prodUnitary_conj_spin_mul hadamardMat_mul_self hadamardMat_mul_self'
        hadamardMat_conj_Z (by norm_num)]

private lemma uYZ_conj_bondTerm {V : Type*} [Fintype V] [DecidableEq V] (Δ : ℝ) (u v : V) :
    (uYZ V)ᴴ * bondTerm Δ u v * uYZ V =
      spin .X u * spin .X v + spin .Z u * spin .Z v + (Δ : ℂ) • (spin .Y u * spin .Y v) := by
  simp only [uYZ, bondTerm, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [prodUnitary_conj_spin_mul yzRotMat_mul_self yzRotMat_mul_self'
        yzRotMat_conj_X (by norm_num),
      prodUnitary_conj_spin_mul yzRotMat_mul_self yzRotMat_mul_self'
        yzRotMat_conj_Y (by norm_num),
      prodUnitary_conj_spin_mul yzRotMat_mul_self yzRotMat_mul_self'
        yzRotMat_conj_Z (by norm_num)]

private lemma conj_bondTerm_add {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : ℝ} (hΔ : 1 + Δ ≠ 0) (u v : V) :
    (uXZ V)ᴴ * bondTerm Δ u v * uXZ V + (uYZ V)ᴴ * bondTerm Δ u v * uYZ V =
      ((1 + Δ : ℝ) : ℂ) • bondTerm (2 / (1 + Δ)) u v := by
  rw [uXZ_conj_bondTerm, uYZ_conj_bondTerm]
  have h2 : ((1 + Δ : ℝ) : ℂ) * ((2 / (1 + Δ) : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hΔ]
    norm_num
  ext s t
  simp only [bondTerm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  set x := (spin .X u * spin .X v) s t
  set y := (spin .Y u * spin .Y v) s t
  set z := (spin .Z u * spin .Z v) s t
  have h1 : ((1 + Δ : ℝ) : ℂ) = 1 + (Δ : ℂ) := by push_cast; rfl
  calc (z + y + (Δ : ℂ) * x) + (x + z + (Δ : ℂ) * y)
      = (1 + (Δ : ℂ)) * (x + y) + 2 * z := by ring
    _ = ((1 + Δ : ℝ) : ℂ) * (x + y) +
          ((1 + Δ : ℝ) : ℂ) * ((2 / (1 + Δ) : ℝ) : ℂ) * z := by rw [← h1, ← h2]
    _ = ((1 + Δ : ℝ) : ℂ) * (x + y + ((2 / (1 + Δ) : ℝ) : ℂ) * z) := by ring

private lemma fieldBondTerm_zero {G : Type*} [Fintype G] [DecidableEq G]
    (Δ : ℝ) (a : Comp) (u v : SiteOf G) :
    fieldBondTerm Δ a (fun _ => 0) u v = bondTerm Δ u v := by
  simp [fieldBondTerm]

private lemma conj_openHamiltonian_add {Δ : ℝ} (hΔ : 1 + Δ ≠ 0) (C : Finset Cell) :
    (uXZ (SiteOf C))ᴴ * openHamiltonian Δ .X C (fun _ => 0) * uXZ (SiteOf C) +
      (uYZ (SiteOf C))ᴴ * openHamiltonian Δ .X C (fun _ => 0) * uYZ (SiteOf C) =
    ((1 + Δ : ℝ) : ℂ) • openHamiltonian (2 / (1 + Δ)) .X C (fun _ => 0) := by
  simp only [openHamiltonian, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun α _ => ?_
  by_cases hc : (c : Cell) + step α ∈ C
  · simp only [dif_pos hc, fieldBondTerm_zero]
    exact conj_bondTerm_add hΔ (c, false) (⟨(c : Cell) + step α, hc⟩, true)
  · simp [dif_neg hc]

private lemma energy_real_smul {n : Type*} [Fintype n] (c : ℝ) (M : Matrix n n ℂ) (v : n → ℂ) :
    energy ((c : ℂ) • M) v = c * energy M v := by
  have hmul : star v ⬝ᵥ ((c : ℂ) • M) *ᵥ v = (c : ℂ) * (star v ⬝ᵥ M *ᵥ v) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [energy, hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma groundEnergy_real_smul_le {n : Type*} [Fintype n] [Nonempty n]
    (c : ℝ) (M : Matrix n n ℂ) :
    groundEnergy ((c : ℂ) • M) ≤ c * groundEnergy M := by
  obtain ⟨v, hv1, hvE⟩ := exists_groundVector M
  calc groundEnergy ((c : ℂ) • M)
      = groundEnergy ((c : ℂ) • M) * normSq v := by rw [hv1, mul_one]
    _ ≤ energy ((c : ℂ) • M) v := groundEnergy_mul_le ((c : ℂ) • M) v
    _ = c * energy M v := energy_real_smul c M v
    _ = c * groundEnergy M := by rw [hvE]

private lemma finite_rotation_inequality {Δ : ℝ} (h0 : 0 ≤ Δ) (C : Finset Cell) :
    groundEnergy (openHamiltonian Δ .X C (fun _ => 0)) / (2 * (C.card : ℝ)) ≤
      (1 + Δ) / 2 *
        (groundEnergy (openHamiltonian (2 / (1 + Δ)) .X C (fun _ => 0)) / (2 * (C.card : ℝ))) := by
  have hΔ : 1 + Δ ≠ 0 := by linarith
  have hraw :
      2 * groundEnergy (openHamiltonian Δ .X C (fun _ => 0)) ≤
        (1 + Δ) * groundEnergy (openHamiltonian (2 / (1 + Δ)) .X C (fun _ => 0)) := by
    calc 2 * groundEnergy (openHamiltonian Δ .X C (fun _ => 0))
        = groundEnergy ((uXZ (SiteOf C))ᴴ * openHamiltonian Δ .X C (fun _ => 0) * uXZ (SiteOf C)) +
            groundEnergy ((uYZ (SiteOf C))ᴴ * openHamiltonian Δ .X C (fun _ => 0) * uYZ (SiteOf C)) := by
          rw [groundEnergy_conj _ _ (uXZ_unitary (SiteOf C)),
              groundEnergy_conj _ _ (uYZ_unitary (SiteOf C)), two_mul]
      _ ≤ groundEnergy
            ((uXZ (SiteOf C))ᴴ * openHamiltonian Δ .X C (fun _ => 0) * uXZ (SiteOf C) +
              (uYZ (SiteOf C))ᴴ * openHamiltonian Δ .X C (fun _ => 0) * uYZ (SiteOf C)) :=
          groundEnergy_add_le _ _
      _ = groundEnergy (((1 + Δ : ℝ) : ℂ) • openHamiltonian (2 / (1 + Δ)) .X C (fun _ => 0)) := by
          rw [conj_openHamiltonian_add hΔ C]
      _ ≤ (1 + Δ) * groundEnergy (openHamiltonian (2 / (1 + Δ)) .X C (fun _ => 0)) :=
          groundEnergy_real_smul_le (1 + Δ) _
  have hden : (0 : ℝ) ≤ 2 * (C.card : ℝ) := by positivity
  have hdiv :
      (2 * groundEnergy (openHamiltonian Δ .X C (fun _ => 0))) / (2 * (C.card : ℝ)) ≤
        ((1 + Δ) * groundEnergy (openHamiltonian (2 / (1 + Δ)) .X C (fun _ => 0))) /
          (2 * (C.card : ℝ)) :=
    div_le_div_of_nonneg_right hraw hden
  have h1 : groundEnergy (openHamiltonian Δ .X C (fun _ => 0)) / (2 * (C.card : ℝ)) =
      (2 * groundEnergy (openHamiltonian Δ .X C (fun _ => 0))) / (2 * (C.card : ℝ)) / 2 := by
    ring
  have h2 :
      (1 + Δ) / 2 *
        (groundEnergy (openHamiltonian (2 / (1 + Δ)) .X C (fun _ => 0)) / (2 * (C.card : ℝ))) =
      ((1 + Δ) * groundEnergy (openHamiltonian (2 / (1 + Δ)) .X C (fun _ => 0))) /
        (2 * (C.card : ℝ)) / 2 := by
    ring
  rw [h1, h2]
  exact div_le_div_of_nonneg_right hdiv (by norm_num : (0 : ℝ) ≤ 2)

/-- The rotation inequality between the energies at `Δ` and at `2 / (1 + Δ)`. -/
theorem rotation_inequality {Δ ε₀ ε₁ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ < 1)
    (hε₀ : IsGroundEnergyDensity Δ ε₀) (hε₁ : IsGroundEnergyDensity (2 / (1 + Δ)) ε₁) :
    ε₀ ≤ (1 + Δ) / 2 * ε₁ := by
  have ht0 : Filter.Tendsto
      (fun n => groundEnergy (openHamiltonian Δ .X (box (n + 1)) (fun _ => 0)) /
        (2 * ((box (n + 1)).card : ℝ)))
      Filter.atTop (nhds ε₀) :=
    hε₀ (fun n => box (n + 1)) isFolner_box
  have ht1 : Filter.Tendsto
      (fun n => (1 + Δ) / 2 *
        (groundEnergy (openHamiltonian (2 / (1 + Δ)) .X (box (n + 1)) (fun _ => 0)) /
          (2 * ((box (n + 1)).card : ℝ))))
      Filter.atTop (nhds ((1 + Δ) / 2 * ε₁)) :=
    (hε₁ (fun n => box (n + 1)) isFolner_box).const_mul ((1 + Δ) / 2)
  exact le_of_tendsto_of_tendsto' ht0 ht1 fun n => finite_rotation_inequality h0 (box (n + 1))

end HoneycombXXZ
