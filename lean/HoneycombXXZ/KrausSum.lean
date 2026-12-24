-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Sums over products of commuting two-outcome Kraus operators
-/

@[expose] public section

noncomputable section

namespace HoneycombXXZ

variable {R ι : Type*} [Ring R] [StarRing R] [Fintype ι] [DecidableEq ι]

/-- A family of two-outcome Kraus operators: `∑ σ, (M r σ)* M r σ = 1` for each copy `r`, and the
operators of different copies commute, also with the adjoints. -/
structure IsKrausFamily (M : ι → Bool → R) : Prop where
  complete : ∀ r, ∑ σ, star (M r σ) * M r σ = 1
  commute : ∀ r r', r ≠ r' → ∀ σ σ', Commute (M r σ) (M r' σ')
  commute_star : ∀ r r', r ≠ r' → ∀ σ σ', Commute (star (M r σ)) (M r' σ')

/-- The product `∏ r, M r (s r)` for a sign vector `s`. -/
def krausProduct {M : ι → Bool → R} (hM : IsKrausFamily M) (s : ι → Bool) : R :=
  Finset.univ.noncommProd (fun r => M r (s r)) fun r _ r' _ hrr' => hM.commute r r' hrr' _ _

private lemma commute_star_star {a b : R} (h : Commute a b) : Commute (star a) (star b) := by
  change star a * star b = star b * star a
  calc star a * star b = star (b * a) := (star_mul b a).symm
    _ = star (a * b) := congrArg star h.eq.symm
    _ = star b * star a := star_mul a b

private lemma commute_mul_three {a b c z : R}
    (ha : Commute a z) (hb : Commute b z) (hc : Commute c z) :
    Commute (a * b * c) z := by
  change a * b * c * z = z * (a * b * c)
  calc a * b * c * z = a * b * (c * z) := by rw [mul_assoc]
    _ = a * b * (z * c) := by rw [hc.eq]
    _ = a * (b * z) * c := by simp only [mul_assoc]
    _ = a * (z * b) * c := by rw [hb.eq]
    _ = (a * z) * b * c := by simp only [mul_assoc]
    _ = (z * a) * b * c := by rw [ha.eq]
    _ = z * (a * b * c) := by simp only [mul_assoc]

private lemma krausProd_comm {M : ι → Bool → R} (hM : IsKrausFamily M) (S : Finset ι)
    (s : ι → Bool) : (S : Set ι).Pairwise (Function.onFun Commute fun r => M r (s r)) :=
  fun r _ r' _ hrr' => hM.commute r r' hrr' _ _

private def krausProd {M : ι → Bool → R} (hM : IsKrausFamily M) (S : Finset ι) (s : ι → Bool) : R :=
  S.noncommProd (fun r => M r (s r)) (krausProd_comm hM S s)

private lemma krausProd_empty {M : ι → Bool → R} (hM : IsKrausFamily M) (s : ι → Bool) :
    krausProd hM ∅ s = 1 := by
  unfold krausProd
  rw [Finset.noncommProd_empty]

private lemma krausProd_insert {M : ι → Bool → R} (hM : IsKrausFamily M)
    {a : ι} {S : Finset ι} (ha : a ∉ S) (s : ι → Bool) :
    krausProd hM (insert a S) s = M a (s a) * krausProd hM S s := by
  unfold krausProd
  rewrite [Finset.noncommProd_insert_of_notMem]
  · rfl
  · exact ha

private lemma krausProd_congr {M : ι → Bool → R} (hM : IsKrausFamily M)
    {S : Finset ι} {s₁ s₂ : ι → Bool} :
    (∀ r ∈ S, s₁ r = s₂ r) → krausProd hM S s₁ = krausProd hM S s₂ := by
  refine Finset.induction_on S ?_ ?_
  · intro _
    rw [krausProd_empty, krausProd_empty]
  · intro a S ha ih h
    rw [krausProd_insert hM ha, krausProd_insert hM ha,
      h a (Finset.mem_insert_self a S),
      ih (fun r hr => h r (Finset.mem_insert_of_mem hr))]

private def extend (S : Finset ι) (s : ↥S → Bool) (r : ι) : Bool :=
  if hr : r ∈ S then s ⟨r, hr⟩ else false

private lemma extend_of_mem {S : Finset ι} (s : ↥S → Bool) {r : ι} (hr : r ∈ S) :
    extend S s r = s ⟨r, hr⟩ :=
  dif_pos hr

private def emptyBoolEquiv : (↥(∅ : Finset ι) → Bool) ≃ Unit where
  toFun _ := ()
  invFun _ x := by rcases x with ⟨a, ha⟩; simp at ha
  left_inv f := funext fun x => by rcases x with ⟨a, ha⟩; simp at ha
  right_inv u := by cases u; rfl

private def insertBoolEquiv {a : ι} {S : Finset ι} (ha : a ∉ S) :
    (↥(insert a S) → Bool) ≃ Bool × (↥S → Bool) where
  toFun f := (f ⟨a, Finset.mem_insert_self a S⟩, fun x => f ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
  invFun p x :=
    if h : x.1 = a then p.1
    else p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
  left_inv f := by
    funext x
    dsimp only
    by_cases h : x.1 = a
    · rw [dif_pos h]
      exact congrArg f (Subtype.ext h.symm)
    · rw [dif_neg h]
  right_inv p := by
    rcases p with ⟨b, g⟩
    apply Prod.ext
    · exact dif_pos rfl
    · funext x
      have hx : x.1 ≠ a := fun h => ha (h ▸ x.2)
      exact dif_neg hx

private def univBoolEquiv : (ι → Bool) ≃ (↥(Finset.univ : Finset ι) → Bool) where
  toFun s x := s x.1
  invFun f r := f ⟨r, Finset.mem_univ r⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def splitBoolEquiv (r₀ : ι) :
    (ι → Bool) ≃ Bool × (↥(Finset.univ.erase r₀) → Bool) where
  toFun s := (s r₀, fun x => s x.1)
  invFun p r :=
    if h : r = r₀ then p.1
    else p.2 ⟨r, Finset.mem_erase.mpr ⟨h, Finset.mem_univ r⟩⟩
  left_inv s := by
    funext r
    dsimp only
    by_cases h : r = r₀
    · rw [dif_pos h, h]
    · rw [dif_neg h]
  right_inv p := by
    rcases p with ⟨b, g⟩
    apply Prod.ext
    · exact dif_pos rfl
    · funext x
      have hx : x.1 ≠ r₀ := (Finset.mem_erase.mp x.2).1
      exact dif_neg hx

private lemma sum_krausProd {M : ι → Bool → R} (hM : IsKrausFamily M) (S : Finset ι) :
    ∀ (Y : R), (∀ r ∈ S, ∀ σ, Commute Y (M r σ) ∧ Commute Y (star (M r σ))) →
    ∑ s : ↥S → Bool,
      star (krausProd hM S (extend S s)) * Y * krausProd hM S (extend S s) = Y := by
  refine Finset.induction_on S ?_ ?_
  · intro Y _
    rw [Fintype.sum_equiv emptyBoolEquiv _ (fun _ => Y)]
    · simp
    · intro s
      rw [krausProd_empty, star_one, one_mul, mul_one]
  · intro a S ha ih Y hY
    rw [Fintype.sum_equiv (insertBoolEquiv ha) _
      (fun p => star (krausProd hM S (extend S p.2)) *
        (star (M a p.1) * Y * M a p.1) *
        krausProd hM S (extend S p.2))]
    · rw [Fintype.sum_prod_type]
      have hinner : ∀ σ : Bool,
          ∑ s : ↥S → Bool,
            star (krausProd hM S (extend S s)) * (star (M a σ) * Y * M a σ) *
              krausProd hM S (extend S s) =
          star (M a σ) * Y * M a σ := by
        intro σ
        refine ih (star (M a σ) * Y * M a σ) ?_
        intro r hr σ'
        have har : a ≠ r := fun h => ha (h ▸ hr)
        have hr_ins : r ∈ insert a S := Finset.mem_insert_of_mem hr
        refine ⟨commute_mul_three ?_ ?_ ?_, commute_mul_three ?_ ?_ ?_⟩
        · exact hM.commute_star a r har σ σ'
        · exact (hY r hr_ins σ').1
        · exact hM.commute a r har σ σ'
        · exact commute_star_star (hM.commute a r har σ σ')
        · exact (hY r hr_ins σ').2
        · exact (hM.commute_star r a har.symm σ' σ).symm
      calc ∑ σ : Bool, ∑ s : ↥S → Bool,
              star (krausProd hM S (extend S s)) * (star (M a σ) * Y * M a σ) *
                krausProd hM S (extend S s)
          = ∑ σ : Bool, star (M a σ) * Y * M a σ :=
            Finset.sum_congr rfl fun σ _ => hinner σ
        _ = ∑ σ : Bool, star (M a σ) * M a σ * Y := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [mul_assoc, (hY a (Finset.mem_insert_self a S) σ).1.eq, ← mul_assoc]
        _ = (∑ σ : Bool, star (M a σ) * M a σ) * Y := by rw [Finset.sum_mul]
        _ = 1 * Y := by rw [hM.complete a]
        _ = Y := one_mul Y
    · intro s
      have hs_a : extend (insert a S) s a = (insertBoolEquiv ha s).1 :=
        extend_of_mem s (Finset.mem_insert_self a S)
      have hprod : krausProd hM (insert a S) (extend (insert a S) s) =
          M a (insertBoolEquiv ha s).1 * krausProd hM S (extend S (insertBoolEquiv ha s).2) := by
        calc krausProd hM (insert a S) (extend (insert a S) s)
            = M a (extend (insert a S) s a) * krausProd hM S (extend (insert a S) s) :=
              krausProd_insert hM ha (extend (insert a S) s)
          _ = M a (insertBoolEquiv ha s).1 * krausProd hM S (extend S (insertBoolEquiv ha s).2) := by
              rw [hs_a]
              exact congrArg (M a (insertBoolEquiv ha s).1 * ·)
                (krausProd_congr hM fun r hr =>
                  (extend_of_mem s (Finset.mem_insert_of_mem hr)).trans
                    (extend_of_mem (insertBoolEquiv ha s).2 hr).symm)
      rw [hprod, star_mul]
      simp only [mul_assoc]

/-- An operator that depends only on the sign of one copy `r₀` and commutes with all other copies:
the other copies sum up to one. -/
theorem sum_krausProduct {M : ι → Bool → R} (hM : IsKrausFamily M) (r₀ : ι) (X : Bool → R)
    (hX : ∀ r, r ≠ r₀ → ∀ σ σ', Commute (X σ) (M r σ') ∧ Commute (X σ) (star (M r σ'))) :
    ∑ s : ι → Bool, star (krausProduct hM s) * X (s r₀) * krausProduct hM s
      = ∑ σ, star (M r₀ σ) * X σ * M r₀ σ := by
  let S : Finset ι := Finset.univ.erase r₀
  have hr₀ : r₀ ∉ S := by simp [S]
  have hS : insert r₀ S = Finset.univ := Finset.insert_erase (Finset.mem_univ r₀)
  rw [Fintype.sum_equiv (splitBoolEquiv r₀) _
    (fun p => star (krausProd hM S (extend S p.2)) *
      (star (M r₀ p.1) * X p.1 * M r₀ p.1) *
      krausProd hM S (extend S p.2))]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine sum_krausProd hM S (star (M r₀ σ) * X σ * M r₀ σ) ?_
    intro r hr σ'
    have hrr₀ : r ≠ r₀ := (Finset.mem_erase.mp hr).1
    refine ⟨commute_mul_three ?_ ?_ ?_, commute_mul_three ?_ ?_ ?_⟩
    · exact hM.commute_star r₀ r hrr₀.symm σ σ'
    · exact (hX r hrr₀ σ σ').1
    · exact hM.commute r₀ r hrr₀.symm σ σ'
    · exact commute_star_star (hM.commute r₀ r hrr₀.symm σ σ')
    · exact (hX r hrr₀ σ σ').2
    · exact (hM.commute_star r r₀ hrr₀ σ' σ).symm
  · intro s
    have hprod : krausProduct hM s =
        M r₀ (s r₀) * krausProd hM S (extend S (splitBoolEquiv r₀ s).2) := by
      calc krausProduct hM s = krausProd hM Finset.univ s := rfl
        _ = krausProd hM (insert r₀ S) s := by rw [hS]
        _ = M r₀ (s r₀) * krausProd hM S s := krausProd_insert hM hr₀ s
        _ = M r₀ (s r₀) * krausProd hM S (extend S (splitBoolEquiv r₀ s).2) :=
          congrArg (M r₀ (s r₀) * ·)
            (krausProd_congr hM fun r hr => (extend_of_mem (splitBoolEquiv r₀ s).2 hr).symm)
    change star (krausProduct hM s) * X (s r₀) * krausProduct hM s =
      star (krausProd hM S (extend S (splitBoolEquiv r₀ s).2)) *
        (star (M r₀ (s r₀)) * X (s r₀) * M r₀ (s r₀)) *
        krausProd hM S (extend S (splitBoolEquiv r₀ s).2)
    rw [hprod, star_mul]
    simp only [mul_assoc]

/-- An operator that commutes with all copies. -/
theorem sum_krausProduct_const {M : ι → Bool → R} (hM : IsKrausFamily M) (X : R)
    (hX : ∀ r σ, Commute X (M r σ) ∧ Commute X (star (M r σ))) :
    ∑ s : ι → Bool, star (krausProduct hM s) * X * krausProduct hM s = X := by
  rw [Fintype.sum_equiv univBoolEquiv _
    (fun s => star (krausProd hM Finset.univ (extend Finset.univ s)) * X *
      krausProd hM Finset.univ (extend Finset.univ s))]
  · exact sum_krausProd hM Finset.univ X (fun r _ σ => hX r σ)
  · intro s
    have hs : extend Finset.univ (univBoolEquiv s) = s := by
      funext r
      exact extend_of_mem (univBoolEquiv s) (Finset.mem_univ r)
    exact congrArg
      (fun t => star (krausProd hM Finset.univ t) * X * krausProd hM Finset.univ t) hs.symm

end HoneycombXXZ
