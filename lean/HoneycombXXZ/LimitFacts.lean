-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.LocalFacts
public import HoneycombXXZ.EnergyGeometry
public import HoneycombXXZ.LimitFactsAux

/-!
# Properties of periodic-limit ground states

A periodic-limit ground state is stationary, has nonnegative excitation energies, and is invariant
under translations, under complex conjugation, and under the spin symmetries of the Hamiltonian.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Filter Topology

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

/-- A fixed nonzero vector is eventually not a period: otherwise every cell of the fundamental cell
would be near its boundary. -/
theorem eventually_notMem_periods {D : ℕ → PeriodicDomain} (hD : IsFolner fun n => (D n).cells)
    {d : Cell} (hd : d ≠ 0) : ∀ᶠ n in atTop, d ∉ (D n).periods := by
  have h1 : Tendsto (fun n => ((d.1.natAbs + d.2.natAbs : ℕ) : ℝ) *
      (((boundaryCells (D n).cells).card : ℝ) / (D n).cells.card)) atTop (𝓝 0) := by
    simpa using hD.2.const_mul ((d.1.natAbs + d.2.natAbs : ℕ) : ℝ)
  filter_upwards [h1.eventually (gt_mem_nhds one_pos)] with n hn hmem
  have hpos : (0 : ℝ) < (D n).cells.card := by exact_mod_cast (hD.1 n).card_pos
  -- a cell and its translate by a period are never both in the fundamental cell
  have hall : (D n).cells.filter (fun c => c + d ∉ (D n).cells) = (D n).cells := by
    rw [Finset.filter_eq_self]
    intro c hc hcd
    have h := ((D n).existsUnique (c + d)).unique ⟨hc, by simpa using hmem⟩
      ⟨hcd, by simp [zero_mem]⟩
    exact hd (by simpa using h)
  have h2 := card_filter_add_notMem_le (D n).cells d
  rw [hall] at h2
  have h3 : ((D n).cells.card : ℝ) ≤
      ((d.1.natAbs + d.2.natAbs : ℕ) : ℝ) * (boundaryCells (D n).cells).card := by
    exact_mod_cast h2
  rw [mul_div_assoc', div_lt_one hpos] at hn
  linarith

/-- On a Følner sequence of periodic domains every fixed finite set of sites is eventually mapped
injectively. -/
theorem eventually_injOn_proj {D : ℕ → PeriodicDomain} (hD : IsFolner fun n => (D n).cells)
    (X : Finset Site) :
    ∀ᶠ n in atTop, Function.Injective fun x : X => (D n).proj x := by
  have h : ∀ p : X × X, ∀ᶠ n in atTop, (D n).proj p.1 = (D n).proj p.2 → p.1 = p.2 := by
    rintro ⟨x, y⟩
    by_cases hxy : x = y
    · exact .of_forall fun n _ => hxy
    by_cases hs : (x : Site).2 = (y : Site).2
    · have hd : -(x : Site).1 + (y : Site).1 ≠ 0 := fun h0 =>
        hxy (Subtype.ext (Prod.ext (neg_add_eq_zero.mp h0) hs))
      filter_upwards [eventually_notMem_periods hD hd] with n hn h1
      exact absurd (QuotientAddGroup.eq.mp (congrArg Prod.fst h1)) hn
    · exact .of_forall fun n h1 => absurd (congrArg Prod.snd h1) hs
  filter_upwards [eventually_all.mpr h] with n hn x y hxy
  exact hn (x, y) hxy

/-- The trace of a ground projection is positive. -/
theorem IsGroundProjection.trace_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M P : Matrix n n ℂ} (hM : M.IsHermitian) (hP : IsGroundProjection M P) :
    0 < P.trace.re ∧ P.trace.im = 0 := by
  have hPP : Pᴴ * P = P := by rw [hP.isHermitian.eq, hP.idempotent]
  have h0 : 0 ≤ P.trace := by
    rw [← hPP]
    exact (Matrix.posSemidef_conjTranspose_mul_self P).trace_nonneg
  -- the projection is not zero, because the smallest eigenvalue has an eigenvector
  have hne : P.trace ≠ 0 := by
    intro h
    rw [← hPP, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at h
    obtain ⟨v, hv, hE⟩ := exists_groundVector M
    have h1 := (hP.range_eq v).mpr (mulVec_eq_of_energy_eq hM (by rw [hE, hv, mul_one]))
    rw [h, Matrix.zero_mulVec] at h1
    rw [← h1, normSq_eq_zero.mpr rfl] at hv
    exact zero_ne_one hv
  obtain ⟨h1, h2⟩ := Complex.nonneg_iff.mp h0
  refine ⟨lt_of_le_of_ne h1 fun h => hne (Complex.ext h.symm h2.symm), h2.symm⟩

theorem IsGroundProjection.mul_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M P : Matrix n n ℂ} (hP : IsGroundProjection M P) :
    M * P = (groundEnergy M : ℂ) • P := by
  rw [Matrix.ext_iff_mulVec]
  intro v
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
  exact (hP.range_eq _).mp (by rw [Matrix.mulVec_mulVec, hP.idempotent])

theorem IsGroundProjection.mul_eq' {n : Type*} [Fintype n] [DecidableEq n]
    {M P : Matrix n n ℂ} (hM : M.IsHermitian) (hP : IsGroundProjection M P) :
    P * M = (groundEnergy M : ℂ) • P := by
  have h := congrArg Matrix.conjTranspose hP.mul_eq
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hM.eq, hP.isHermitian.eq,
    Complex.star_def, Complex.conj_ofReal] at h

/-- A matrix whose columns are ground vectors is fixed by the ground projection. -/
theorem IsGroundProjection.mul_eq_of {n : Type*} [Fintype n] [DecidableEq n]
    {M P Q : Matrix n n ℂ} (hP : IsGroundProjection M P) (hQ : M * Q = (groundEnergy M : ℂ) • Q) :
    P * Q = Q := by
  rw [Matrix.ext_iff_mulVec]
  intro v
  rw [← Matrix.mulVec_mulVec]
  refine (hP.range_eq _).mpr ?_
  rw [Matrix.mulVec_mulVec, hQ, Matrix.smul_mulVec]

/-- The ground projection is unique. -/
theorem IsGroundProjection.unique {n : Type*} [Fintype n] [DecidableEq n]
    {M P Q : Matrix n n ℂ} (hP : IsGroundProjection M P) (hQ : IsGroundProjection M Q) : P = Q := by
  have h1 := hP.mul_eq_of hQ.mul_eq
  have h2 := congrArg Matrix.conjTranspose (hQ.mul_eq_of hP.mul_eq)
  rw [Matrix.conjTranspose_mul, hP.isHermitian.eq, hQ.isHermitian.eq] at h2
  exact h2.symm.trans h1

/-- A unitary that commutes with the matrix commutes with its ground projection. -/
theorem IsGroundProjection.commute {n : Type*} [Fintype n] [DecidableEq n]
    {M P U : Matrix n n ℂ} (hP : IsGroundProjection M P) (hU : Uᴴ * U = 1) (h : U * M = M * U) :
    U * P = P * U := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have h' : Uᴴ * M = M * Uᴴ := by
    calc Uᴴ * M = Uᴴ * M * (U * Uᴴ) := by rw [hU', mul_one]
      _ = Uᴴ * (M * U) * Uᴴ := by noncomm_ring
      _ = Uᴴ * U * (M * Uᴴ) := by rw [← h]; noncomm_ring
      _ = M * Uᴴ := by rw [hU, one_mul]
  -- `U` and its adjoint map ground vectors to ground vectors
  have key : ∀ W : Matrix n n ℂ, W * M = M * W → P * (W * P) = W * P := fun W hW =>
    hP.mul_eq_of (by rw [← mul_assoc, ← hW, mul_assoc, hP.mul_eq, mul_smul_comm])
  have h1 := key U h
  have h2 := congrArg Matrix.conjTranspose (key Uᴴ h')
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hP.isHermitian.eq, mul_assoc] at h2
  exact h1.symm.trans h2

/-- The mean value of a commutator with the matrix is zero. -/
theorem IsGroundProjection.trace_commutator {n : Type*} [Fintype n] [DecidableEq n]
    {M P : Matrix n n ℂ} (hM : M.IsHermitian) (hP : IsGroundProjection M P) (A : Matrix n n ℂ) :
    (P * (M * A - A * M)).trace = 0 := by
  have h1 : (P * (A * M)).trace = (M * P * A).trace := by
    rw [← mul_assoc, Matrix.trace_mul_comm, mul_assoc]
  rw [mul_sub, Matrix.trace_sub, h1, ← mul_assoc, hP.mul_eq' hM, hP.mul_eq, sub_self]

/-- `M` minus its smallest eigenvalue is positive semidefinite. -/
theorem posSemidef_sub_groundEnergy {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    (M - (groundEnergy M : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
  have hH : (M - (groundEnergy M : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hM.eq, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  refine .of_dotProduct_mulVec_nonneg hH fun v => ?_
  rw [Complex.nonneg_iff]
  constructor
  · have h := groundEnergy_mul_le M v
    unfold energy normSq at h
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul]
    linarith
  · exact (hH.im_star_dotProduct_mulVec_self v).symm

/-- Excitation energies are not negative. -/
theorem IsGroundProjection.trace_star_mul_commutator_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {M P : Matrix n n ℂ} (hM : M.IsHermitian) (hP : IsGroundProjection M P) (A : Matrix n n ℂ) :
    0 ≤ (P * (Aᴴ * (M * A - A * M))).trace := by
  have h := ((posSemidef_sub_groundEnergy hM).conjTranspose_mul_mul_same (A * P)).trace_nonneg
  refine h.trans_eq ?_
  have h1 : (P * (Aᴴ * (A * M))).trace = (groundEnergy M : ℂ) * (P * (Aᴴ * A)).trace := by
    rw [show P * (Aᴴ * (A * M)) = P * (Aᴴ * A) * M by noncomm_ring, Matrix.trace_mul_comm,
      ← mul_assoc, hP.mul_eq, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  have h2 : ((A * P)ᴴ * (M - (groundEnergy M : ℂ) • 1) * (A * P)).trace =
      (P * (Aᴴ * (M * A)) - (groundEnergy M : ℂ) • (P * (Aᴴ * A))).trace := by
    rw [Matrix.conjTranspose_mul, hP.isHermitian.eq, ← mul_assoc, Matrix.trace_mul_comm]
    congr 1
    rw [show P * (P * Aᴴ * (M - (groundEnergy M : ℂ) • 1) * A) =
      P * P * Aᴴ * (M - (groundEnergy M : ℂ) • 1) * A by noncomm_ring, hP.idempotent,
      mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
    simp only [mul_assoc]
  rw [h2, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, mul_sub, mul_sub, Matrix.trace_sub, h1]

theorem PeriodicDomain.hamiltonian_isHermitian (D : PeriodicDomain) (Δ : ℝ) :
    (D.hamiltonian Δ).IsHermitian := by
  unfold Matrix.IsHermitian PeriodicDomain.hamiltonian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun α _ => (bondTerm_isHermitian Δ (by simp)).eq

/-- The commutator of the bonds that meet `X` with an operator on `X`, as an operator on `Y`. -/
def commutatorOn (Δ : ℝ) {X Y : Finset Site} (hXY : X ≤ Y)
    (hY : ∀ b ∈ bondsMeeting X, (b.1, false) ∈ Y ∧ (b.1 + step b.2, true) ∈ Y) (A : Op X) : Op Y :=
  ∑ b : bondsMeeting X,
    (bondTerm Δ (⟨_, (hY b.1 b.2).1⟩ : Y) ⟨_, (hY b.1 b.2).2⟩ * inclusion hXY A
      - inclusion hXY A * bondTerm Δ (⟨_, (hY b.1 b.2).1⟩ : Y) ⟨_, (hY b.1 b.2).2⟩)

theorem ofLocal_commutatorOn (Δ : ℝ) {X Y : Finset Site} (hXY : X ≤ Y)
    (hY : ∀ b ∈ bondsMeeting X, (b.1, false) ∈ Y ∧ (b.1 + step b.2, true) ∈ Y) (A : Op X) :
    ofLocal Y (commutatorOn Δ hXY hY A) = commutatorH Δ (ofLocal X A) := by
  rw [commutatorH_ofLocal Δ X A subset_rfl, commutatorOn, map_sum,
    ← Finset.sum_coe_sort (bondsMeeting X)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_sub, map_mul, map_mul, ofLocal_inclusion]
  simp only [bondAt, bondTerm, map_add, map_mul, map_smul, ofLocal_spin]

/-- The torus version: the bonds of the torus that meet the image of `X` are the images of the
bonds that meet `X`, one to one, and all other bonds commute with the operator. -/
theorem embed_commutatorOn (D : PeriodicDomain) (Δ : ℝ) {X Y : Finset Site} (hXY : X ≤ Y)
    (hY : ∀ b ∈ bondsMeeting X, (b.1, false) ∈ Y ∧ (b.1 + step b.2, true) ∈ Y)
    (hinj : Function.Injective fun y : Y => D.proj y) (A : Op X) :
    D.hamiltonian Δ * embed (fun x : X => D.proj x) A
        - embed (fun x : X => D.proj x) A * D.hamiltonian Δ =
      embed (fun y : Y => D.proj y) (commutatorOn Δ hXY hY A) := by
  have hincl : embed (fun y : Y => D.proj y) (inclusion hXY A) =
      embed (fun x : X => D.proj x) A := embed_embed hinj (includeSites hXY) A
  have hinjX : Function.Injective fun x : X => D.proj x :=
    hinj.comp (includeSites hXY).injective
  set E := embed (fun x : X => D.proj x) A with hE
  -- the commutator as a sum over all bonds of the torus
  have hleft : D.hamiltonian Δ * E - E * D.hamiltonian Δ =
      ∑ p : D.Torus × Fin 3,
        (bondTerm Δ (p.1, false) (p.1 + QuotientAddGroup.mk (step p.2), true) * E
          - E * bondTerm Δ (p.1, false) (p.1 + QuotientAddGroup.mk (step p.2), true)) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Fintype.sum_prod_type]
    rfl
  rw [hleft]
  symm
  change embedHom ⟨fun y : Y => D.proj y, hinj⟩ (commutatorOn Δ hXY hY A) = _
  rw [commutatorOn, map_sum]
  refine Finset.sum_of_injOn
    (fun b : bondsMeeting X => ((QuotientAddGroup.mk b.1.1 : D.Torus), b.1.2)) ?_
    (fun _ _ => by simp) ?_ ?_
  · -- one to one
    rintro ⟨b, hb⟩ - ⟨b', hb'⟩ - h
    obtain ⟨h1, h2⟩ : (QuotientAddGroup.mk b.1 : D.Torus) = QuotientAddGroup.mk b'.1 ∧
        b.2 = b'.2 := Prod.mk.inj h
    have h3: (⟨(b.1, false), (hY b hb).1⟩ : Y) = ⟨(b'.1, false), (hY b' hb').1⟩ :=
      hinj (Prod.ext h1 rfl)
    have h4 : b.1 = b'.1 := congrArg (fun y : Y => (y : Site).1) h3
    exact Subtype.ext (Prod.ext h4 h2)
  · -- the other bonds commute
    rintro ⟨q, α⟩ - hq
    refine sub_eq_zero.mpr (bondTerm_commute_embed Δ hinjX ?_ ?_ A)
    · rintro ⟨⟨c, s⟩, hx⟩ h
      have h1 : (QuotientAddGroup.mk c : D.Torus) = q := congrArg Prod.fst h
      have h2 : s = false := congrArg Prod.snd h
      subst h2
      exact hq ⟨⟨(c, α), mem_bondsMeeting.mpr (Or.inl hx)⟩, by simp, Prod.ext h1 rfl⟩
    · rintro ⟨⟨c, s⟩, hx⟩ h
      have h1 : (QuotientAddGroup.mk c : D.Torus) = q + QuotientAddGroup.mk (step α) :=
        congrArg Prod.fst h
      have h2 : s = true := congrArg Prod.snd h
      subst h2
      refine hq ⟨⟨(c - step α, α), mem_bondsMeeting.mpr (Or.inr (by simpa using hx))⟩, by simp,
        Prod.ext ?_ rfl⟩
      change (QuotientAddGroup.mk (c - step α) : D.Torus) = q
      rw [QuotientAddGroup.mk_sub, h1, add_sub_cancel_right]
  · -- the bonds that meet `X`
    rintro ⟨b, hb⟩ -
    rw [map_sub, map_mul, map_mul, embedHom_apply, embedHom_apply]
    have h1 : embed (⟨fun y : Y => D.proj y, hinj⟩ : Y ↪ SiteOf D.Torus) (inclusion hXY A) = E :=
      hincl
    have h2 := embed_bondTerm_of_injective Δ hinj (⟨_, (hY b hb).1⟩ : Y) ⟨_, (hY b hb).2⟩
    rw [h1]
    exact congrArg (fun T => T * E - E * T) h2

/-- The commutator of the Hamiltonian of a large periodic domain with a local observable is the
commutator of the infinite Hamiltonian. -/
theorem commutator_hamiltonian_embed (D : PeriodicDomain) (Δ : ℝ) {X Y : Finset Site} (hXY : X ≤ Y)
    (hY : ∀ b ∈ bondsMeeting X, (b.1, false) ∈ Y ∧ (b.1 + step b.2, true) ∈ Y)
    (hinj : Function.Injective fun y : Y => D.proj y) (A : Op X) :
    ∃ B : Op Y, ofLocal Y B = commutatorH Δ (ofLocal X A) ∧
      D.hamiltonian Δ * embed (fun x : X => D.proj x) A
        - embed (fun x : X => D.proj x) A * D.hamiltonian Δ = embed (fun y : Y => D.proj y) B :=
  ⟨commutatorOn Δ hXY hY A, ofLocal_commutatorOn Δ hXY hY A, embed_commutatorOn D Δ hXY hY hinj A⟩

/-- A finite set that contains `X` and both ends of all bonds that meet `X`. -/
theorem exists_neighbourhood (X : Finset Site) : ∃ Y : Finset Site, X ≤ Y ∧
    ∀ b ∈ bondsMeeting X, (b.1, false) ∈ Y ∧ (b.1 + step b.2, true) ∈ Y := by
  refine ⟨X ∪ ((bondsMeeting X).image (fun b => ((b.1, false) : Site)) ∪
    (bondsMeeting X).image fun b => ((b.1 + step b.2, true) : Site)), Finset.subset_union_left,
    fun b hb => ⟨?_, ?_⟩⟩
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb))
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))

variable {Δ : ℝ} {ω : State}

/-- Stationarity. -/
theorem IsPeriodicLimit.commutatorH_eq_zero (hω : IsPeriodicLimit Δ ω) (A : LocalAlgebra) :
    ω (commutatorH Δ A) = 0 := by
  obtain ⟨D, P, hF, hP, hlim⟩ := hω
  obtain ⟨X, M, rfl⟩ := exists_ofLocal A
  obtain ⟨Y, hXY, hY⟩ := exists_neighbourhood X
  rw [← ofLocal_commutatorOn Δ hXY hY]
  refine tendsto_nhds_unique (hlim Y _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_injOn_proj hF Y] with n hn
  rw [← embed_commutatorOn (D n) Δ hXY hY hn,
    (hP n).trace_commutator ((D n).hamiltonian_isHermitian Δ), zero_div]

/-- Nonnegative excitation energies. -/
theorem IsPeriodicLimit.star_mul_commutatorH_nonneg (hω : IsPeriodicLimit Δ ω) (A : LocalAlgebra) :
    0 ≤ ω (star A * commutatorH Δ A) := by
  obtain ⟨D, P, hF, hP, hlim⟩ := hω
  obtain ⟨X, M, rfl⟩ := exists_ofLocal A
  obtain ⟨Y, hXY, hY⟩ := exists_neighbourhood X
  rw [← ofLocal_commutatorOn Δ hXY hY, ← ofLocal_inclusion hXY, ← map_star, ← map_mul]
  refine ge_of_tendsto (hlim Y _) ?_
  filter_upwards [eventually_injOn_proj hF Y] with n hn
  have hincl : embed (fun y : Y => (D n).proj y) (inclusion hXY M) =
      embed (fun x : X => (D n).proj x) M := embed_embed hn (includeSites hXY) M
  rw [embed_mul hn, Matrix.star_eq_conjTranspose, embed_conjTranspose, hincl,
    ← embed_commutatorOn (D n) Δ hXY hY hn]
  have hH := (D n).hamiltonian_isHermitian Δ
  obtain ⟨h1, h2⟩ := (hP n).trace_pos hH
  have h3 : (P n).trace = ((P n).trace.re : ℂ) := Complex.ext rfl h2
  rw [h3, div_eq_mul_inv, ← Complex.ofReal_inv]
  exact mul_nonneg ((hP n).trace_star_mul_commutator_nonneg hH _)
    (Complex.zero_le_real.mpr (inv_nonneg.mpr h1.le))

/-- Symmetry of the commutator with the Hamiltonian in the inner product of the state. -/
theorem IsPeriodicLimit.commutatorH_symm (hω : IsPeriodicLimit Δ ω) (A B : LocalAlgebra) :
    ω (star (commutatorH Δ A) * B) = ω (star A * commutatorH Δ B) := by
  have h := hω.commutatorH_eq_zero (star A * B)
  rw [commutatorH_mul, commutatorH_star, map_add, neg_mul, map_neg, neg_add_eq_zero] at h
  exact h

/-- Translation invariance. -/
theorem IsPeriodicLimit.translate (hω : IsPeriodicLimit Δ ω) (d : Cell) (A : LocalAlgebra) :
    ω (LocalAlgebra.translate d A) = ω A := by
  obtain ⟨D, P, hF, hP, hlim⟩ := hω
  obtain ⟨X, M, rfl⟩ := exists_ofLocal A
  rw [translate_ofLocal]
  refine tendsto_nhds_unique (hlim _ _) ((hlim X M).congr' ?_)
  filter_upwards [eventually_injOn_proj hF (X.map (shiftSites d))] with n hn
  congr 1
  -- the ground projection does not change under the translation
  have hσ : embed ((D n).shiftTorus d) (P n) = P n :=
    ((hP n).embed_equiv _ ((D n).embed_shiftTorus_hamiltonian Δ d)).unique (hP n)
  have h1 : embed (fun x : X.map (shiftSites d) => (D n).proj x)
      (embed (mapSites (shiftSites d) X) M) =
      embed ((D n).shiftTorus d) (embed (fun x : X => (D n).proj x) M) := by
    rw [embed_embed hn, embed_embed ((D n).shiftTorus d).injective]
    rfl
  rw [h1]
  calc _ = (embed ((D n).shiftTorus d) (P n * embed (fun x : X => (D n).proj x) M)).trace :=
        (trace_embed_equiv _ _).symm
    _ = _ := by rw [embed_mul ((D n).shiftTorus d).injective, hσ]

/-- Reality. -/
theorem IsPeriodicLimit.conjugate (hω : IsPeriodicLimit Δ ω) (A : LocalAlgebra) :
    ω (LocalAlgebra.conjugate A) = (starRingEnd ℂ) (ω A) := by
  obtain ⟨D, P, hF, hP, hlim⟩ := hω
  obtain ⟨X, M, rfl⟩ := exists_ofLocal A
  rw [conjugate_ofLocal]
  refine tendsto_nhds_unique (hlim _ _)
    (((Complex.continuous_conj.tendsto _).comp (hlim X M)).congr fun n => ?_)
  -- the ground projection is a real matrix
  have hconj : (P n).map (starRingEnd ℂ) = P n :=
    ((hP n).map_conj ((D n).hamiltonian_map_conj Δ)).unique (hP n)
  have htr : ∀ Q : Op (SiteOf (D n).Torus),
      (starRingEnd ℂ) Q.trace = (Q.map (starRingEnd ℂ)).trace := fun Q => by
    simp [Matrix.trace, map_sum]
  have hmul : ∀ Q R : Op (SiteOf (D n).Torus), (Q * R).map (starRingEnd ℂ) =
      Q.map (starRingEnd ℂ) * R.map (starRingEnd ℂ) := fun Q R =>
    map_mul (RingHom.mapMatrix (starRingEnd ℂ)) Q R
  rw [Function.comp_apply, map_div₀, htr, htr, hmul, hconj, embed_map_conj]

end HoneycombXXZ
