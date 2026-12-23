-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.StripRoundingAuxGateBound

/-!
# The exact value of a bond that meets the gate
-/

@[expose] public section

open scoped Matrix ComplexOrder Kronecker
open Matrix

noncomputable section

namespace HoneycombXXZ

namespace Rounding

variable (D : StripInput 10)

/-- The reference expectation for an arbitrary numbering of the sites. -/
theorem reference_core {K : Type} [Fintype K] [DecidableEq K] {X : Finset BrickSite}
    {G : K → BrickSite} (hX : ∀ x, x ∈ X ↔ ∃ j, G j = x) (g : K ≃ X)
    (hg : ∀ j, (g j : BrickSite) = G j) (A : Op X) {ps₀ ps₁ : List ℕ} {k₀ k₁ lo₀ lo₁ n₀ n₁ : ℕ}
    {f₀ : Fin k₀ → K} {f₁ : Fin k₁ → K} (h₀ : SideOK G false ps₀ f₀ 0) (h₁ : SideOK G true ps₁ f₁ 0)
    (hG₀ : GoodList ps₀ k₀ lo₀ n₀) (hG₁ : GoodList ps₁ k₁ lo₁ n₁) :
    (stripData D).referenceExpect (by norm_num) X A = ∑ s : K → Bool, ∑ t : K → Bool,
      A (t ∘ g.symm) (s ∘ g.symm) * ((exact D ps₀ k₀ lo₀ n₀ (s ∘ f₀) (t ∘ f₀)
        * exact D ps₁ k₁ lo₁ n₁ (s ∘ f₁) (t ∘ f₁) : ℝ) : ℂ) := by
  obtain ⟨hlo, hlen⟩ := side_window hX h₀ hG₀
  obtain ⟨hup, hlen'⟩ := side_window hX h₁ hG₁
  rw [add_zero] at hlo hup
  have hI := side_index h₀ hG₀
  have hJ := side_index h₁ hG₁
  simp only [add_zero] at hI hJ
  have hcov : ∀ {up : Bool} {ps : List ℕ} {k lo n : ℕ} {f : Fin k → K} (_ : SideOK G up ps f 0)
      (_ : GoodList ps k lo n) (j : K), decide (0 ≤ (G j).2) = up →
      ∃ q : Fin n, (idx ps k lo n q).map f = some j := by
    intro up ps k lo n f hs hgood j hj
    obtain ⟨i, rfl⟩ := hs.2 j hj
    obtain ⟨-, -, -, -, -, -, h7, h8, -⟩ := hgood
    refine ⟨⟨ps.getD i 0 - lo, by have := h8 i; omega⟩, ?_⟩
    rw [(h7 _ i).2 (by have := (h8 i).1; simp only; omega)]; rfl
  rw [referenceExpect_eq D (by norm_num) X A g hlo hup hlen hlen'
    (fun q => (idx ps₀ k₀ lo₀ n₀ q).map f₀) (fun q => (idx ps₁ k₁ lo₁ n₁ q).map f₁)
    (fun q j => by rw [hI, hg]; simp)
    (fun q j => by rw [hJ, hg]; simp)
    (fun j => by
      cases hj : decide (0 ≤ (G j).2) with
      | false => exact Or.inl (hcov h₀ hG₀ j hj)
      | true => exact Or.inr (hcov h₁ hG₁ j hj))]
  simp only [mode_map]
  rfl

/-! ### The operator of the bond in the numbering of the sites -/

theorem map_mul_ofReal {l m n : Type*} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [mul_apply]

/-- The operator of a bond that meets the gate, on the sites of the gate cone. -/
def coneOp (a : Axis) (b : BrickBond) : Op (StripData.gateCone b) :=
  let Q : Op (StripData.gateCone b) := embed (fun j : Fin 8 => (⟨gateSite j, by
    simp [StripData.gateCone]⟩ : StripData.gateCone b)) ((gateR D).map Complex.ofReal)
  frameSign a • (Qᴴ * (spin a ⟨(b.1, b.2.1), by simp [StripData.gateCone]⟩ *
      spin a ⟨brickEnd b, by simp [StripData.gateCone]⟩) * Q)

theorem gateValue_def (a : Axis) (b : BrickBond) :
    (stripData D).gateValue (by norm_num) a b
      = (stripData D).referenceExpect (by norm_num) (StripData.gateCone b) (coneOp D a b) := rfl

/-- The operator in another numbering of the spin configurations. -/
theorem coneOp_submatrix (a : Axis) (b : BrickBond) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ (StripData.gateCone b → Bool)) {Q' M' : Matrix ι ι ℝ}
    (hQ : (embed (fun j : Fin 8 => (⟨gateSite j, by
      simp [StripData.gateCone]⟩ : StripData.gateCone b)) ((gateR D).map Complex.ofReal)).submatrix e e
        = Q'.map Complex.ofReal)
    (hM : (frameSign a • ((spin a ⟨(b.1, b.2.1), by simp [StripData.gateCone]⟩ *
      spin a ⟨brickEnd b, by simp [StripData.gateCone]⟩) : Op (StripData.gateCone b))).submatrix e e
        = M'.map Complex.ofReal) :
    (coneOp D a b).submatrix e e = (Q'ᵀ * M' * Q').map Complex.ofReal := by
  have h1 : Q'ᵀ.map Complex.ofReal = (Q'.map Complex.ofReal)ᴴ := by
    ext i j; simp [conjTranspose_apply]
  rw [map_mul_ofReal, map_mul_ofReal, h1, ← hQ, ← hM, conjTranspose_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv, coneOp]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

theorem siteFactor_congr {a : Axis} {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q)
    (x y : Bool) : siteFactor a p x y = siteFactor a q x y := by
  unfold siteFactor; simp only [h]

variable {D} in
/-- The operator if both ends of the bond lie in the gate. -/
theorem coneOp_inner (a : Axis) {b : BrickBond} (hne : ((b.1, b.2.1) : BrickSite) ≠ brickEnd b)
    (g : Fin 8 ≃ StripData.gateCone b) (hg : ∀ j, (g j : BrickSite) = gateSite j)
    (s t : Fin 8 → Bool) : coneOp D a b (s ∘ g.symm) (t ∘ g.symm)
      = ((-1 / 4 * heis a b (gateR D) s t : ℝ) : ℂ) := by
  have hgs : ∀ j h, g.symm (⟨gateSite j, h⟩ : StripData.gateCone b) = j := fun j h => by
    rw [Equiv.symm_apply_eq]; exact Subtype.ext (hg j).symm
  have key := coneOp_submatrix D a b (g.arrowCongr (Equiv.refl Bool)) (Q' := gateR D)
    (M' := (-1 / 4 : ℝ) • pauliR a b) (by
      ext s t
      refine (embed_apply_of _ _ fun w hw => absurd ?_ hw).trans ?_
      · obtain ⟨j, rfl⟩ := g.surjective w
        exact ⟨j, Subtype.ext (hg j).symm⟩
      · refine congrArg₂ ((gateR D).map Complex.ofReal) ?_ ?_ <;> funext j <;>
          simp [Equiv.arrowCongr, hgs])
    (by
      ext s t
      refine (spin_pair a (fun h => hne (congrArg Subtype.val h)) _ _).trans ?_
      rw [Matrix.map_apply, Matrix.smul_apply, pauliR_apply, smul_eq_mul, ← g.prod_comp]
      congr 2
      refine Finset.prod_congr rfl fun j _ => ?_
      have h1 : (g.arrowCongr (Equiv.refl Bool) s) (g j) = s j := by simp [Equiv.arrowCongr]
      have h2 : (g.arrowCongr (Equiv.refl Bool) t) (g j) = t j := by simp [Equiv.arrowCongr]
      rw [h1, h2]
      exact siteFactor_congr (by rw [← hg]; simp only [Subtype.ext_iff]) _ _)
  have h := congrFun (congrFun key s) t
  refine Eq.trans h ?_
  rw [Matrix.map_apply]
  congr 1
  simp only [heis, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

/-- The spins of the eight gate sites and of one more site. -/
def nineSpins : (Fin 8 → Bool) × Bool ≃ (Fin 8 ⊕ Unit → Bool) where
  toFun x := Sum.elim x.1 fun _ => x.2
  invFun f := (f ∘ Sum.inl, f (Sum.inr ()))
  left_inv _ := rfl
  right_inv f := by funext j; rcases j with j | j <;> rfl

theorem nineSpins_inl (x : (Fin 8 → Bool) × Bool) (j : Fin 8) : nineSpins x (.inl j) = x.1 j := rfl

theorem nineSpins_inr (x : (Fin 8 → Bool) × Bool) (j : Unit) : nineSpins x (.inr j) = x.2 := rfl

/-- `realPauli a` as a real matrix. -/
def pauliM (a : Axis) : Matrix Bool Bool ℝ := fun x y => (realPauli a x y : ℝ)

variable {D} in
/-- The operator if one end `u` of the bond lies outside the gate. -/
theorem coneOp_outer (a : Axis) {b : BrickBond} (hne : ((b.1, b.2.1) : BrickSite) ≠ brickEnd b)
    (g : Fin 8 ⊕ Unit ≃ StripData.gateCone b) (hg : ∀ j, (g (.inl j) : BrickSite) = gateSite j)
    (hu : (g (.inr ()) : BrickSite) = (b.1, b.2.1) ∨ (g (.inr ()) : BrickSite) = brickEnd b)
    (s t : Fin 8 → Bool) (p q : Bool) :
    coneOp D a b (nineSpins (s, p) ∘ g.symm) (nineSpins (t, q) ∘ g.symm)
      = ((-1 / 4 * (heis a b (gateR D) s t * realPauli a p q) : ℝ) : ℂ) := by
  have hgs : ∀ j h, g.symm (⟨gateSite j, h⟩ : StripData.gateCone b) = .inl j := fun j h => by
    rw [Equiv.symm_apply_eq]; exact Subtype.ext (hg j).symm
  let e : (Fin 8 → Bool) × Bool ≃ (StripData.gateCone b → Bool) :=
    nineSpins.trans (g.arrowCongr (Equiv.refl Bool))
  have he : ∀ x k, e x (g k) = nineSpins x k := fun x k => by
    change nineSpins x (g.symm (g k)) = _
    rw [Equiv.symm_apply_apply]
  have he1 : ∀ x j, e x (g (.inl j)) = x.1 j := fun x j => he x _
  have he2 : ∀ x j, e x (g (.inr j)) = x.2 := fun x j => he x _
  have hout : ∀ j, (⟨gateSite j, by simp [StripData.gateCone]⟩ : StripData.gateCone b)
      = g (.inl j) := fun j => Subtype.ext (hg j).symm
  have key := coneOp_submatrix D a b e (Q' := gateR D ⊗ₖ (1 : Matrix Bool Bool ℝ))
    (M' := ((-1 / 4 : ℝ) • pauliR a b) ⊗ₖ pauliM a) (by
      ext ⟨s, p⟩ ⟨t, q⟩
      have hrange : (∀ w, w ∉ Set.range (fun j : Fin 8 => (⟨gateSite j, by
          simp [StripData.gateCone]⟩ : StripData.gateCone b)) → e (s, p) w = e (t, q) w)
          ↔ p = q := by
        constructor
        · intro h
          have h1 := h (g (.inr ())) (by
            rintro ⟨j, hj⟩
            have hj' : g (.inl j) = g (.inr ()) := (hout j).symm.trans hj
            exact absurd (g.injective hj') (by simp))
          rwa [he2, he2] at h1
        · intro hpq w hw
          obtain ⟨j, rfl⟩ := g.surjective w
          rcases j with j | j
          · exact absurd ⟨j, hout j⟩ hw
          · exact (he2 _ _).trans (hpq.trans (he2 (t, q) j).symm)
      change embed _ _ (e (s, p)) (e (t, q)) = ((gateR D s t * (1 : Matrix Bool Bool ℝ) p q : ℝ) : ℂ)
      by_cases hpq : p = q
      · refine (embed_apply_of _ _ (hrange.2 hpq)).trans ?_
        rw [hpq, one_apply_eq, mul_one, Matrix.map_apply]
        refine congrArg Complex.ofReal (congrArg₂ (gateR D) ?_ ?_) <;> funext j <;>
          simp only [Function.comp, hout, he1]
      · refine (embed_apply_of_not _ _ (mt hrange.1 hpq)).trans ?_
        rw [one_apply_ne hpq, mul_zero, Complex.ofReal_zero])
    (by
      ext ⟨s, p⟩ ⟨t, q⟩
      refine (spin_pair a (fun h => hne (congrArg Subtype.val h)) _ _).trans ?_
      change _ = ((-1 / 4 * pauliR a b s t * (realPauli a p q : ℝ) : ℝ) : ℂ)
      rw [pauliR_apply, ← g.prod_comp, Fintype.prod_sum_type, mul_assoc]
      congr 3
      · refine Finset.prod_congr rfl fun j _ => ?_
        rw [he1, he1]
        exact siteFactor_congr (by rw [← hg]; simp only [Subtype.ext_iff]) _ _
      · rw [Finset.univ_unique, Finset.prod_singleton, he2, he2, siteFactor, ite_eq_left]
        simpa only [Subtype.ext_iff] using hu)
  have h : coneOp D a b (e (s, p)) (e (t, q)) = (((gateR D ⊗ₖ (1 : Matrix Bool Bool ℝ))ᵀ
      * (((-1 / 4 : ℝ) • pauliR a b) ⊗ₖ pauliM a) * (gateR D ⊗ₖ (1 : Matrix Bool Bool ℝ)))
        (s, p) (t, q) : ℂ) := congrFun (congrFun key (s, p)) (t, q)
  have hes : ∀ x, e x = nineSpins x ∘ g.symm := fun x => rfl
  rw [hes, hes] at h
  rw [h]
  refine congrArg Complex.ofReal ?_
  have h1 : (gateR D ⊗ₖ (1 : Matrix Bool Bool ℝ))ᵀ = (gateR D)ᵀ ⊗ₖ (1 : Matrix Bool Bool ℝ) := by
    rw [← kroneckerMap_transpose, transpose_one]
  rw [h1, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  change ((gateR D)ᵀ * ((-1 / 4 : ℝ) • pauliR a b) * gateR D) s t * (realPauli a p q : ℝ) = _
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, heis]
  ring

/-! ### The value of a bond -/

theorem sideOK_gate (up : Bool) : SideOK gateSite up (sideSites 10 up) (sideIndex up) 0 :=
  ⟨fun i => by rw [add_zero]; exact gateSite_side.1 up i, gateSite_side.2 up⟩

theorem gateValue_inner (a : Axis) {b : BrickBond} (hb : b ∈ incidentBonds)
    (h₀ : outerEnd b false = []) (h₁ : outerEnd b true = []) :
    (stripData D).gateValue (by norm_num) a b = ((-1 / 4 * gateForm (exactSide D a b false)
      (exactSide D a b true) (heis a b (gateR D)) : ℝ) : ℂ) := by
  have hne := (incident_shape b hb).1
  -- both ends are gate sites
  have hgate : ∀ u, (u = (b.1, b.2.1) ∨ u = brickEnd b) → ∃ j, gateSite j = u := fun u hu => by
    by_contra hno
    push Not at hno
    cases hs : decide (0 ≤ u.2) with
    | false => exact absurd (mem_outerEnd.2 ⟨hu, hno, hs⟩) (by simp [h₀])
    | true => exact absurd (mem_outerEnd.2 ⟨hu, hno, hs⟩) (by simp [h₁])
  have hX : ∀ x, x ∈ StripData.gateCone b ↔ ∃ j, gateSite j = x := fun x => by
    simp only [StripData.gateCone, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.elim id (hgate x), Or.inl⟩
  obtain ⟨g, hg⟩ := exists_numbering hX gateSite_injective
  rw [gateValue_def, reference_core D hX g hg (coneOp D a b) (sideOK_gate false) (sideOK_gate true)
    (goodList_sides false) (goodList_sides true)]
  simp only [coneOp_inner a hne g hg]
  rw [gateForm, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h2 : ∀ up, outerEnd b up = [] → exactSide D a b up = exact D (sideSites 10 up) 4
      (firstOf (sideSites 10 up)) (widthOf (sideSites 10 up)) := fun up h => by
    unfold exactSide; rw [h]
  rw [h2 _ h₀, h2 _ h₁, ← Complex.ofReal_mul]
  congr 1
  ring

/-- The numbering of the five spins of a strip that contains the outer end. -/
def fiveIndex (up : Bool) : Fin 5 → Fin 8 ⊕ Unit :=
  Fin.snoc (α := fun _ => Fin 8 ⊕ Unit) (fun i : Fin 4 => .inl (sideIndex up i)) (.inr ())

theorem nineSpins_five (up : Bool) (s : Fin 8 → Bool) (p : Bool) :
    nineSpins (s, p) ∘ fiveIndex up = Fin.snoc (α := fun _ => Bool) (s ∘ sideIndex up) p := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Function.comp, fiveIndex, Fin.snoc_last, Fin.snoc_last, nineSpins_inr]
  · rw [Function.comp, fiveIndex, Fin.snoc_castSucc, Fin.snoc_castSucc, nineSpins_inl]; rfl

theorem sideOK_outer {up : Bool} {u : BrickSite} (hu : decide (0 ≤ u.2) = up)
    (hpos : 0 ≤ stripPosition 10 u) :
    SideOK (Sum.elim gateSite fun _ : Unit => u) up (outerList up u) (fiveIndex up) 0 := by
  constructor
  · refine Fin.lastCases ?_ fun i => ?_
    · have h1 : (outerList up u).getD (Fin.last 4 : Fin 5) 0 = (stripPosition 10 u).toNat := by
        cases up <;> rfl
      rw [h1, fiveIndex, Fin.snoc_last, Int.toNat_of_nonneg hpos, add_zero]
      exact ⟨hu, rfl⟩
    · have h1 : (outerList up u).getD (i.castSucc : Fin 5) 0 = (sideSites 10 up).getD i 0 := by
        cases up <;> fin_cases i <;> rfl
      rw [h1, fiveIndex, Fin.snoc_castSucc, add_zero]
      exact gateSite_side.1 up i
  · rintro (j | j) hj
    · obtain ⟨i, hi⟩ := gateSite_side.2 up j hj
      exact ⟨i.castSucc, by rw [fiveIndex, Fin.snoc_castSucc, hi]⟩
    · exact ⟨Fin.last 4, by rw [fiveIndex, Fin.snoc_last]⟩

theorem sideOK_other {up : Bool} {u : BrickSite} (hu : decide (0 ≤ u.2) ≠ up) :
    SideOK (Sum.elim gateSite fun _ : Unit => u) up (sideSites 10 up)
      (fun i => Sum.inl (sideIndex up i)) 0 := by
  constructor
  · intro i
    rw [add_zero]
    exact gateSite_side.1 up i
  · rintro (j | j) hj
    · obtain ⟨i, hi⟩ := gateSite_side.2 up j hj
      exact ⟨i, congrArg Sum.inl hi⟩
    · exact absurd hj hu

/-- The numbering of the nine sites if `u` is the only end outside the gate. -/
theorem outer_numbering {b : BrickBond} {up : Bool} {u : BrickSite} (hu : outerEnd b up = [u])
    (h' : outerEnd b (!up) = []) :
    (∀ x, x ∈ StripData.gateCone b ↔ ∃ j, (Sum.elim gateSite fun _ : Unit => u) j = x) ∧
      Function.Injective (Sum.elim gateSite fun _ : Unit => u) := by
  have hmem := mem_outerEnd.1 (show u ∈ outerEnd b up by rw [hu]; exact List.mem_singleton_self u)
  have hgate : ∀ v, (v = (b.1, b.2.1) ∨ v = brickEnd b) → (∃ j, gateSite j = v) ∨ v = u :=
    fun v hv => by
      by_contra hno
      push Not at hno
      by_cases hs : decide (0 ≤ v.2) = up
      · have h1 := mem_outerEnd.2 ⟨hv, hno.1, hs⟩
        rw [hu, List.mem_singleton] at h1
        exact hno.2 h1
      · have h1 : decide (0 ≤ v.2) = !up := by
          revert hs; cases decide (0 ≤ v.2) <;> cases up <;> simp
        have h2 := mem_outerEnd.2 ⟨hv, hno.1, h1⟩
        rw [h'] at h2
        exact absurd h2 List.not_mem_nil
  constructor
  · intro x
    simp only [StripData.gateCone, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Sum.exists, Sum.elim_inl, Sum.elim_inr,
      exists_const]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact (hgate x h).imp id Eq.symm
    · rintro (h | rfl)
      · exact Or.inl h
      · exact Or.inr hmem.1
  · rintro (i | i) (j | j) hij
    · exact congrArg _ (gateSite_injective hij)
    · exact absurd hij (hmem.2.1 i)
    · exact absurd hij.symm (hmem.2.1 j)
    · rfl

theorem gateValue_outer (a : Axis) {b : BrickBond} (hb : b ∈ incidentBonds) {up : Bool}
    (hlen : (outerEnd b up).length = 1) (h' : outerEnd b (!up) = []) :
    (stripData D).gateValue (by norm_num) a b = ((-1 / 4 * gateForm (exactSide D a b false)
      (exactSide D a b true) (heis a b (gateR D)) : ℝ) : ℂ) := by
  have hne := (incident_shape b hb).1
  obtain ⟨u, hu⟩ := List.length_eq_one_iff.1 hlen
  have humem : u ∈ outerEnd b up := by rw [hu]; exact List.mem_singleton_self u
  have hmem := mem_outerEnd.1 humem
  obtain ⟨hpos, hgood⟩ := goodList_outer b hb up u humem
  obtain ⟨hX, hinj⟩ := outer_numbering hu h'
  obtain ⟨g, hg⟩ := exists_numbering hX hinj
  have hop := coneOp_outer (D := D) a hne g (fun j => hg (.inl j)) (by rw [hg]; exact hmem.1)
  have hs1 : exactSide D a b up = traceOuter a (exact D (outerList up u) 5
      (firstOf (outerList up u)) (widthOf (outerList up u))) := by unfold exactSide; rw [hu]
  have hs2 : exactSide D a b (!up) = exact D (sideSites 10 !up) 4 (firstOf (sideSites 10 !up))
      (widthOf (sideSites 10 !up)) := by unfold exactSide; rw [h']
  have hsum : ∀ F : (Fin 8 ⊕ Unit → Bool) → ℂ, ∑ S, F S
      = ∑ s : Fin 8 → Bool, ∑ p : Bool, F (nineSpins (s, p)) := fun F => by
    rw [← nineSpins.sum_comp, Fintype.sum_prod_type]
  -- the sum over the outer spin belongs to the matrix of its side
  have hfinal : ∀ (s t : Fin 8 → Bool) (R : Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℝ) (y h : ℝ),
      -1 / 4 * (traceOuter a R (s ∘ sideIndex up) (t ∘ sideIndex up) * y * h)
        = ∑ p : Bool, ∑ q : Bool, -1 / 4 * (h * (realPauli a q p : ℝ))
          * (R (nineSpins (s, p) ∘ fiveIndex up) (nineSpins (t, q) ∘ fiveIndex up) * y) :=
    fun s t R y h => by
      simp only [nineSpins_five, traceOuter, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hterm : ∀ F : (Fin 8 → Bool) → (Fin 8 → Bool) → Bool → Bool → ℝ,
      (∑ S : Fin 8 ⊕ Unit → Bool, ∑ T : Fin 8 ⊕ Unit → Bool,
        ((F (nineSpins.symm S).1 (nineSpins.symm T).1 (nineSpins.symm S).2 (nineSpins.symm T).2 : ℝ) : ℂ))
        = ((∑ s, ∑ t, ∑ p, ∑ q, F s t p q : ℝ) : ℂ) := fun F => by
    rw [hsum]
    simp only [hsum, Equiv.symm_apply_apply]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    exact Finset.sum_comm
  cases up with
  | false =>
    rw [gateValue_def, reference_core D hX g hg (coneOp D a b) (sideOK_outer hmem.2.2 hpos)
      (sideOK_other (up := true) (by rw [hmem.2.2]; simp)) hgood (goodList_sides true)]
    have h1 := hterm fun s t p q => -1 / 4 * (heis a b (gateR D) t s * (realPauli a q p : ℝ))
      * (exact D (outerList false u) 5 (firstOf (outerList false u)) (widthOf (outerList false u))
          (nineSpins (s, p) ∘ fiveIndex false) (nineSpins (t, q) ∘ fiveIndex false)
        * exact D (sideSites 10 true) 4 (firstOf (sideSites 10 true)) (widthOf (sideSites 10 true))
          (s ∘ sideIndex true) (t ∘ sideIndex true))
    refine Eq.trans (Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_)
      (h1.trans ?_)
    · obtain ⟨⟨s, p⟩, rfl⟩ := nineSpins.surjective S
      obtain ⟨⟨t, q⟩, rfl⟩ := nineSpins.surjective T
      rw [hop, ← Complex.ofReal_mul]
      simp only [Equiv.symm_apply_apply]
      rfl
    · congr 1
      rw [gateForm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hs1, show exactSide D a b true = _ from hs2]
      exact (hfinal s t _ _ _).symm
  | true =>
    rw [gateValue_def, reference_core D hX g hg (coneOp D a b)
      (sideOK_other (up := false) (by rw [hmem.2.2]; simp)) (sideOK_outer hmem.2.2 hpos)
      (goodList_sides false) hgood]
    have h1 := hterm fun s t p q => -1 / 4 * (heis a b (gateR D) t s * (realPauli a q p : ℝ))
      * (exact D (outerList true u) 5 (firstOf (outerList true u)) (widthOf (outerList true u))
          (nineSpins (s, p) ∘ fiveIndex true) (nineSpins (t, q) ∘ fiveIndex true)
        * exact D (sideSites 10 false) 4 (firstOf (sideSites 10 false))
          (widthOf (sideSites 10 false)) (s ∘ sideIndex false) (t ∘ sideIndex false))
    refine Eq.trans (Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_)
      (h1.trans ?_)
    · obtain ⟨⟨s, p⟩, rfl⟩ := nineSpins.surjective S
      obtain ⟨⟨t, q⟩, rfl⟩ := nineSpins.surjective T
      rw [hop, ← Complex.ofReal_mul, mul_comm (exact D (sideSites 10 false) _ _ _ _ _)]
      simp only [Equiv.symm_apply_apply]
      rfl
    · congr 1
      rw [gateForm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hs1, show exactSide D a b false = _ from hs2,
        mul_comm (exact D (sideSites 10 !true) _ _ _ _ _)]
      exact (hfinal s t _ _ _).symm

/-- **The exact value of a bond that meets the gate.** -/
theorem gateValue_eq (a : Axis) {b : BrickBond} (hb : b ∈ incidentBonds) :
    (stripData D).gateValue (by norm_num) a b = ((-1 / 4 * gateForm (exactSide D a b false)
      (exactSide D a b true) (heis a b (gateR D)) : ℝ) : ℂ) := by
  rcases (incident_shape b hb).2 with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · exact gateValue_inner D a hb h₀ h₁
  · exact gateValue_outer D a hb (up := false) h₀ h₁
  · exact gateValue_outer D a hb (up := true) h₁ h₀

end Rounding

end HoneycombXXZ
