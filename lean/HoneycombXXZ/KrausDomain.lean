-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.KrausMatrix
public import HoneycombXXZ.KrausAverage
public import HoneycombXXZ.KrausDomainAux
public import HoneycombXXZ.LimitFacts
public import HoneycombXXZ.TorusEnergy
public import HoneycombXXZ.GaussianDomination

/-!
# The Kraus inequality on one periodic domain, with an explicit boundary error
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

/-- The staggered spin on a finite set of sites. -/
def patchStaggered (a : Comp) {Y : Finset Site} (u : Y) : Op Y :=
  (sublatticeSign (u : Site).2 : ℂ) • spin a.axis u

/-- The part of the Hamiltonian on the bonds that meet `X`, as an operator on `Y`. -/
def patchHamiltonian (Δ : ℝ) (X Y : Finset Site) : Op Y :=
  ∑ b ∈ bondsMeeting X, if hb : (b.1, false) ∈ Y ∧ (b.1 + step b.2, true) ∈ Y then
    bondTerm Δ (⟨(b.1, false), hb.1⟩ : Y) ⟨(b.1 + step b.2, true), hb.2⟩ else 0

/-- The field term `∑ (h_u - h_v) (τ_u - τ_v)` over the bonds that meet `X`. -/
def patchField (a : Comp) (h : Site → ℝ) (X Y : Finset Site) : Op Y :=
  ∑ b ∈ bondsMeeting X, if hb : (b.1, false) ∈ Y ∧ (b.1 + step b.2, true) ∈ Y then
    ((h (b.1, false) - h (b.1 + step b.2, true) : ℝ) : ℂ) •
      (patchStaggered a (⟨(b.1, false), hb.1⟩ : Y)
        - patchStaggered a ⟨(b.1 + step b.2, true), hb.2⟩) else 0

section General

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Operators on disjoint sets of sites commute. -/
theorem embed_commute_embed {f : W → V} {W' : Type*} [Fintype W'] [DecidableEq W'] {f' : W' → V}
    (hf : Function.Injective f) (hf' : Function.Injective f') (hdis : ∀ w w', f w ≠ f' w')
    (A : Op W) (B : Op W') : Commute (embed f A) (embed f' B) := by
  induction A using op_induction with
  | hspin a u =>
    rw [embed_spin hf]
    exact spin_commute_embed hf' a (fun w' => (hdis u w').symm) B
  | hone c =>
    rw [Algebra.algebraMap_eq_smul_one, embed_smul, embed_one]
    exact (Commute.one_left _).smul_left _
  | hadd A A' hA hA' => rw [embed_add]; exact hA.add_left hA'
  | hmul A A' hA hA' => rw [embed_mul hf]; exact hA.mul_left hA'

/-- Homomorphisms of star algebras map Kraus operators to Kraus operators. -/
theorem map_krausOperator (φ : Op W →⋆ₐ[ℂ] Op V) (b N : Op W) (t : ℝ) (σ : Bool) :
    φ (krausOperator b N t σ) = krausOperator (φ b) (φ N) t σ := by
  simp only [krausOperator, map_smul, map_mul, map_add, map_one]

end General

section FieldBond

variable {G : Type*} [Fintype G] [DecidableEq G]

theorem fieldBondTerm_congr (Δ : ℝ) (a : Comp) {h h' : SiteOf G → ℝ} {u v : SiteOf G}
    (hu : h u = h' u) (hv : h v = h' v) : fieldBondTerm Δ a h u v = fieldBondTerm Δ a h' u v := by
  unfold fieldBondTerm
  rw [hu, hv]

theorem fieldBondTerm_of_zero (Δ : ℝ) (a : Comp) {h : SiteOf G → ℝ} {u v : SiteOf G}
    (hu : h u = 0) (hv : h v = 0) : fieldBondTerm Δ a h u v = bondTerm Δ u v := by
  unfold fieldBondTerm
  rw [hu, hv]
  simp

theorem fieldBondTerm_isHermitian (Δ : ℝ) (a : Comp) (h : SiteOf G → ℝ) {u v : SiteOf G}
    (huv : u ≠ v) : (fieldBondTerm Δ a h u v).IsHermitian := by
  have hs : ∀ w : SiteOf G, (staggered a w)ᴴ = staggered a w := fun w => by
    rw [staggered, conjTranspose_smul, (spin_isHermitian _ _).eq, Complex.star_def,
      Complex.conj_ofReal]
  unfold Matrix.IsHermitian fieldBondTerm
  rw [conjTranspose_add, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul,
    conjTranspose_sub, hs, hs, (bondTerm_isHermitian Δ huv).eq, conjTranspose_one,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]

/-- A bond term with field commutes with an operator on sites away from both ends of the bond. -/
theorem fieldBondTerm_commute_embed (Δ : ℝ) (a : Comp) (h : SiteOf G → ℝ) {W : Type*} [Fintype W]
    [DecidableEq W] {f : W → SiteOf G} (hf : Function.Injective f) {u v : SiteOf G}
    (hu : ∀ w, f w ≠ u) (hv : ∀ w, f w ≠ v) (A : Op W) :
    Commute (fieldBondTerm Δ a h u v) (embed f A) := by
  have hs : ∀ w : SiteOf G, (∀ x, f x ≠ w) → Commute (staggered a w) (embed f A) := fun w hw =>
    Commute.smul_left (spin_commute_embed hf a.axis hw A) _
  have hb : Commute (bondTerm Δ u v) (embed f A) := bondTerm_commute_embed Δ hf hu hv A
  exact (hb.sub_left (((hs u hu).sub_left (hs v hv)).smul_left _)).add_left
    ((Commute.one_left _).smul_left _)

end FieldBond

section Copy

variable {D : PeriodicDomain} {X Y : Finset Site}

/-- The observables on `Y` moved to the copy `r` on the torus. -/
def copyHom (hinj : Function.Injective fun y : Y => D.proj y) (r : D.Torus) :
    Op Y →⋆ₐ[ℂ] Op (SiteOf D.Torus) :=
  embedHom ⟨fun y => D.shiftBy r (D.proj y), (D.shiftBy r).injective.comp hinj⟩

theorem copyHom_eq (hinj : Function.Injective fun y : Y => D.proj y) (r : D.Torus) (A : Op Y) :
    copyHom hinj r A = embed (D.shiftBy r) (embed (fun y : Y => D.proj y) A) :=
  (embed_embed (D.shiftBy r).injective _ A).symm

theorem copyHom_inclusion (hXY : X ≤ Y) (hinj : Function.Injective fun y : Y => D.proj y)
    (r : D.Torus) (A : Op X) :
    copyHom hinj r (inclusion hXY A) = embed (fun x : X => D.shiftBy r (D.proj x)) A :=
  embed_embed ((D.shiftBy r).injective.comp hinj) (includeSites hXY) A

theorem copy_injective (hXY : X ≤ Y) (hinj : Function.Injective fun y : Y => D.proj y)
    (r : D.Torus) : Function.Injective fun x : X => D.shiftBy r (D.proj x) :=
  (D.shiftBy r).injective.comp (hinj.comp (includeSites hXY).injective)

theorem copyHom_bondTerm (hinj : Function.Injective fun y : Y => D.proj y) (r : D.Torus) (Δ : ℝ)
    (u v : Y) : copyHom hinj r (bondTerm Δ u v) =
      bondTerm Δ (D.shiftBy r (D.proj u)) (D.shiftBy r (D.proj v)) :=
  embed_bondTerm_of_injective Δ ((D.shiftBy r).injective.comp hinj) u v

theorem copyHom_patchStaggered (hinj : Function.Injective fun y : Y => D.proj y) (r : D.Torus)
    (a : Comp) (u : Y) :
    copyHom hinj r (patchStaggered a u) = staggered a (D.shiftBy r (D.proj u)) := by
  rw [patchStaggered, map_smul, staggered]
  exact congrArg _ (embed_spin ((D.shiftBy r).injective.comp hinj) a.axis u)

/-- The bonds of the torus. -/
def torusBond (D : PeriodicDomain) (Δ : ℝ) (p : D.Torus × Fin 3) : Op (SiteOf D.Torus) :=
  bondTerm Δ (p.1, false) (p.1 + QuotientAddGroup.mk (step p.2), true)

/-- The bonds of the torus with a field. -/
def torusFieldBond (D : PeriodicDomain) (Δ : ℝ) (a : Comp) (f : SiteOf D.Torus → ℝ)
    (p : D.Torus × Fin 3) : Op (SiteOf D.Torus) :=
  fieldBondTerm Δ a f (p.1, false) (p.1 + QuotientAddGroup.mk (step p.2), true)

theorem sum_torusBond (D : PeriodicDomain) (Δ : ℝ) : ∑ p, torusBond D Δ p = D.hamiltonian Δ :=
  Fintype.sum_prod_type _

theorem sum_torusFieldBond (D : PeriodicDomain) (Δ : ℝ) (a : Comp) (f : SiteOf D.Torus → ℝ) :
    ∑ p, torusFieldBond D Δ a f p =
      torusHamiltonian (QuotientAddGroup.mk' D.periods) Δ a f :=
  Fintype.sum_prod_type _

variable {Γ : Finset D.Torus}

open Classical in
/-- The copy of `X` that the bond `p` meets, if there is one. -/
def copyOf (X : Finset Site) (Γ : Finset D.Torus) (p : D.Torus × Fin 3) : Option Γ :=
  if hp : ∃ r : Γ, D.Meets X r p then some hp.choose else none

theorem copyOf_eq_some_iff
    (hΓ : ∀ r ∈ Γ, ∀ r' ∈ Γ, ∀ p, D.Meets X r p → D.Meets X r' p → r = r')
    {p : D.Torus × Fin 3} {r : Γ} : copyOf X Γ p = some r ↔ D.Meets X r p := by
  unfold copyOf
  by_cases hp : ∃ r : Γ, D.Meets X r p
  · rw [dite_eq_left hp, Option.some_inj]
    constructor
    · rintro rfl; exact hp.choose_spec
    · intro hr
      exact Subtype.ext (hΓ _ hp.choose.2 _ r.2 p hp.choose_spec hr)
  · rw [dite_eq_right hp]
    exact ⟨fun h => absurd h (by simp), fun h => absurd ⟨r, h⟩ hp⟩

theorem not_meets_of_copyOf_eq_none {p : D.Torus × Fin 3} (h : copyOf X Γ p = none) (r : Γ) :
    ¬ D.Meets X r p := by
  intro hr
  unfold copyOf at h
  rw [dite_eq_left ⟨r, hr⟩] at h
  exact absurd h (by simp)

/-- The bonds that meet one copy are the images of the bonds that meet `X`, one to one. -/
theorem sum_copyOf
    (hY : ∀ b ∈ bondsMeeting X, (b.1, false) ∈ Y ∧ (b.1 + step b.2, true) ∈ Y)
    (hinj : Function.Injective fun y : Y => D.proj y)
    (hΓ : ∀ r ∈ Γ, ∀ r' ∈ Γ, ∀ p, D.Meets X r p → D.Meets X r' p → r = r') (r : Γ)
    {A : Type*} [AddCommMonoid A] (F : D.Torus × Fin 3 → A) :
    ∑ p with copyOf X Γ p = some r, F p = ∑ b ∈ bondsMeeting X, F (D.bondImage r b) := by
  symm
  refine Finset.sum_bij (fun b _ => D.bondImage r b) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (copyOf_eq_some_iff hΓ).mpr ⟨b, hb, rfl⟩⟩
  · intro b hb b' hb' h
    have h1 : (QuotientAddGroup.mk b.1 : D.Torus) = QuotientAddGroup.mk b'.1 :=
      add_right_cancel (congrArg Prod.fst h)
    have h2 : b.2 = b'.2 := congrArg (fun p : D.Torus × Fin 3 => p.2) h
    have h3 : (⟨(b.1, false), (hY b hb).1⟩ : Y) = ⟨(b'.1, false), (hY b' hb').1⟩ :=
      hinj (Prod.ext h1 rfl)
    exact Prod.ext (congrArg (fun y : Y => (y : Site).1) h3) h2
  · intro p hp
    obtain ⟨b, hb, hbp⟩ := (copyOf_eq_some_iff hΓ).mp (Finset.mem_filter.mp hp).2
    exact ⟨b, hb, hbp⟩

/-- The field energy is a sum over the bonds that meet the support. -/
theorem fieldEnergy_eq_sum {h : Site → ℝ} (hh : ∀ u, u ∉ X → h u = 0) :
    fieldEnergy h = ∑ b ∈ bondsMeeting X, (h (b.1, false) - h (b.1 + step b.2, true)) ^ 2 := by
  unfold fieldEnergy
  refine finsum_eq_sum_of_support_subset _ fun b hb => ?_
  by_contra hbX
  have h1 := not_or.mp (fun h' => hbX (Finset.mem_coe.mpr (mem_bondsMeeting.mpr h')))
  exact hb (by simp [hh _ h1.1, hh _ h1.2])

variable {h : Site → ℝ} {t : ℝ}

/-- The part of the Hamiltonian on one copy. -/
theorem sum_torusBond_copy (Δ : ℝ)
    (hY : ∀ b ∈ bondsMeeting X, (b.1, false) ∈ Y ∧ (b.1 + step b.2, true) ∈ Y)
    (hinj : Function.Injective fun y : Y => D.proj y) (r : D.Torus) :
    ∑ b ∈ bondsMeeting X, torusBond D Δ (D.bondImage r b) =
      copyHom hinj r (patchHamiltonian Δ X Y) := by
  rw [patchHamiltonian, map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [dite_eq_left (hY b hb), copyHom_bondTerm, torusBond, D.bondImage_left, D.bondImage_right]

/-- The part of the Hamiltonian with field on one copy. -/
theorem sum_torusFieldBond_copy (Δ : ℝ) (a : Comp) (hXY : X ≤ Y)
    (hY : ∀ b ∈ bondsMeeting X, (b.1, false) ∈ Y ∧ (b.1 + step b.2, true) ∈ Y)
    (hinj : Function.Injective fun y : Y => D.proj y) (hh : ∀ u, u ∉ X → h u = 0)
    (hΓ : ∀ r ∈ Γ, ∀ r' ∈ Γ, ∀ p, D.Meets X r p → D.Meets X r' p → r = r') (r : Γ) (σ : Bool) :
    ∑ b ∈ bondsMeeting X,
        torusFieldBond D Δ a (D.signedField h X t Γ fun _ => σ) (D.bondImage r b) =
      copyHom hinj r (patchHamiltonian Δ X Y
        - ((a.coupling Δ * (if σ then t else -t) : ℝ) : ℂ) • patchField a h X Y
        + ((a.coupling Δ / 2 * t ^ 2 * fieldEnergy h : ℝ) : ℂ) • 1) := by
  rw [map_add, map_sub, map_smul, map_smul, map_one, ← sum_torusBond_copy Δ hY hinj, patchField,
    map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, fieldEnergy_eq_sum hh, Finset.mul_sum,
    Complex.ofReal_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨h1, h2⟩ := PeriodicDomain.signedField_bondImage (t := t) hXY hY hinj hh hΓ r
    (fun _ => σ) hb
  rw [dite_eq_left (hY b hb), map_smul, map_sub, copyHom_patchStaggered, copyHom_patchStaggered,
    torusFieldBond, torusBond, D.bondImage_left, D.bondImage_right, fieldBondTerm, h1, h2,
    smul_smul, ← Complex.ofReal_mul]
  have h3 : (if σ then t else -t) ^ 2 = t ^ 2 := by split_ifs <;> ring
  have h4 : a.coupling Δ * ((if σ then t else -t) * h (b.1, false)
        - (if σ then t else -t) * h (b.1 + step b.2, true)) =
      a.coupling Δ * (if σ then t else -t) * (h (b.1, false) - h (b.1 + step b.2, true)) := by ring
  have h5 : a.coupling Δ / 2 * ((if σ then t else -t) * h (b.1, false)
        - (if σ then t else -t) * h (b.1 + step b.2, true)) ^ 2 =
      a.coupling Δ / 2 * t ^ 2 * (h (b.1, false) - h (b.1 + step b.2, true)) ^ 2 := by
    rw [← mul_sub, mul_pow, h3]; ring
  rw [h4, h5]

end Copy

section Family

variable {D : PeriodicDomain} {X Y : Finset Site} {Γ : Finset D.Torus} {h : Site → ℝ} {t : ℝ}

/-- The Kraus operators of the copy `r`. -/
def copyKraus (hXY : X ≤ Y) (hinj : Function.Injective fun y : Y => D.proj y) (b N : Op X) (t : ℝ)
    (r : Γ) (σ : Bool) : Op (SiteOf D.Torus) :=
  copyHom hinj r (inclusion hXY (krausOperator b N t σ))

theorem isKrausFamily_copyKraus (hXY : X ≤ Y) (hinj : Function.Injective fun y : Y => D.proj y)
    (hΓ : ∀ r ∈ Γ, ∀ r' ∈ Γ, ∀ p, D.Meets X r p → D.Meets X r' p → r = r')
    {b N : Op X} (hN : N.IsHermitian) (hroot : N * (1 + ((t : ℂ) ^ 2) • (bᴴ * b)) * N = 1) :
    IsKrausFamily (copyKraus (Γ := Γ) hXY hinj b N t) := by
  have hdis : ∀ r r' : Γ, r ≠ r' → ∀ x x' : X,
      D.shiftBy r (D.proj x) ≠ D.shiftBy r' (D.proj x') := fun r r' hne x x' =>
    D.copies_disjoint (hΓ r r.2 r' r'.2) (fun h' => hne (Subtype.ext h')) x.2 x'.2
  refine ⟨fun r => ?_, fun r r' hne σ σ' => ?_, fun r r' hne σ σ' => ?_⟩
  · simp only [copyKraus, ← map_star, ← map_mul, ← map_sum]
    have h1 : ∑ σ, star (krausOperator b N t σ) * krausOperator b N t σ = 1 :=
      sum_krausOperator hN hroot
    rw [h1, map_one, map_one]
  · rw [copyKraus, copyKraus, copyHom_inclusion, copyHom_inclusion]
    exact embed_commute_embed (copy_injective hXY hinj _) (copy_injective hXY hinj _)
      (hdis r r' hne) _ _
  · rw [copyKraus, copyKraus, ← map_star, ← map_star, copyHom_inclusion, copyHom_inclusion]
    exact embed_commute_embed (copy_injective hXY hinj _) (copy_injective hXY hinj _)
      (hdis r r' hne) _ _

/-- A bond term commutes with the Kraus operators of a copy that the bond does not meet. -/
theorem torusFieldBond_commute_copyKraus (Δ : ℝ) (a : Comp) (f : SiteOf D.Torus → ℝ) (hXY : X ≤ Y)
    (hinj : Function.Injective fun y : Y => D.proj y) (b N : Op X) {p : D.Torus × Fin 3} {r : Γ}
    (hp : ¬ D.Meets X r p) (σ : Bool) :
    Commute (torusFieldBond D Δ a f p) (copyKraus hXY hinj b N t r σ) ∧
      Commute (torusFieldBond D Δ a f p) (star (copyKraus hXY hinj b N t r σ)) := by
  rw [copyKraus, ← map_star, ← map_star, copyHom_inclusion, copyHom_inclusion]
  have hu : ∀ x : X, D.shiftBy r (D.proj x) ≠ (p.1, false) := fun x hx =>
    hp (D.meets_of_left x.2 hx)
  have hv : ∀ x : X, D.shiftBy r (D.proj x) ≠ (p.1 + QuotientAddGroup.mk (step p.2), true) :=
    fun x hx => hp (D.meets_of_right x.2 hx)
  exact ⟨fieldBondTerm_commute_embed Δ a f (copy_injective hXY hinj _) hu hv _,
    fieldBondTerm_commute_embed Δ a f (copy_injective hXY hinj _) hu hv _⟩

theorem torusFieldBond_zero (Δ : ℝ) (a : Comp) (p : D.Torus × Fin 3) :
    torusFieldBond D Δ a (fun _ => 0) p = torusBond D Δ p :=
  fieldBondTerm_of_zero Δ a rfl rfl

/-- The Hamiltonian with the signs `s` is the Hamiltonian with the signed field. -/
theorem signedHamiltonian_eq (Δ : ℝ) (a : Comp)
    (hΓ : ∀ r ∈ Γ, ∀ r' ∈ Γ, ∀ p, D.Meets X r p → D.Meets X r' p → r = r') (s : Γ → Bool) :
    signedHamiltonian (copyOf X Γ) (torusBond D Δ)
        (fun p σ => torusFieldBond D Δ a (D.signedField h X t Γ fun _ => σ) p) s =
      torusHamiltonian (QuotientAddGroup.mk' D.periods) Δ a (D.signedField h X t Γ s) := by
  rw [← sum_torusFieldBond, signedHamiltonian]
  refine Finset.sum_congr rfl fun p _ => ?_
  cases hp : copyOf X Γ p with
  | none =>
    have h1 := not_meets_of_copyOf_eq_none hp
    exact (fieldBondTerm_of_zero Δ a
      (PeriodicDomain.signedField_of_not_meets h1 s (Or.inl rfl))
      (PeriodicDomain.signedField_of_not_meets h1 s (Or.inr rfl))).symm
  | some r =>
    have h1 := (copyOf_eq_some_iff hΓ).mp hp
    refine fieldBondTerm_congr Δ a ?_ ?_
    · rw [PeriodicDomain.signedField_of_meets hΓ h1 _ (Or.inl rfl),
        PeriodicDomain.signedField_of_meets hΓ h1 _ (Or.inl rfl)]
    · rw [PeriodicDomain.signedField_of_meets hΓ h1 _ (Or.inr rfl),
        PeriodicDomain.signedField_of_meets hΓ h1 _ (Or.inr rfl)]

/-- The energy change on one copy is the translate of one operator. -/
theorem sum_change_copy (Δ : ℝ) (a : Comp) (hXY : X ≤ Y)
    (hY : ∀ b ∈ bondsMeeting X, (b.1, false) ∈ Y ∧ (b.1 + step b.2, true) ∈ Y)
    (hinj : Function.Injective fun y : Y => D.proj y) (hh : ∀ u, u ∉ X → h u = 0)
    (hΓ : ∀ r ∈ Γ, ∀ r' ∈ Γ, ∀ p, D.Meets X r p → D.Meets X r' p → r = r') (b N : Op X) (r : Γ) :
    ∑ p with copyOf X Γ p = some r,
        (∑ σ, star (copyKraus hXY hinj b N t r σ) *
          torusFieldBond D Δ a (D.signedField h X t Γ fun _ => σ) p *
            copyKraus hXY hinj b N t r σ - torusBond D Δ p) =
      copyHom hinj r (krausChange (inclusion hXY b) (inclusion hXY N) (patchHamiltonian Δ X Y)
        (patchField a h X Y) (a.coupling Δ) (fieldEnergy h) t) := by
  rw [Finset.sum_sub_distrib, sum_copyOf hY hinj hΓ r (torusBond D Δ), sum_torusBond_copy Δ hY hinj,
    krausChange, map_sub, map_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum,
    sum_copyOf hY hinj hΓ r (torusFieldBond D Δ a (D.signedField h X t Γ fun _ => σ)),
    sum_torusFieldBond_copy Δ a hXY hY hinj hh hΓ r σ, map_mul, map_mul, copyKraus,
    map_krausOperator, ← Matrix.star_eq_conjTranspose, map_star]

end Family

/-- **The Kraus inequality on a periodic domain.** Let `Y` contain `X` and all neighbours of `X`, and
let the field `h` live on `X`. For fixed Kraus data on `X` the energy change of the ground state on
one copy is bounded below by a constant times the fraction of bonds that leave the fundamental
cell, with a constant that does not depend on the domain. -/
theorem kraus_domain {Δ : ℝ} (hΔ : 0 ≤ Δ) {a : Comp} (hg : 0 < a.coupling Δ) {X Y : Finset Site}
    (hXY : X ≤ Y)
    (hY : ∀ b ∈ bondsMeeting X, (b.1, false) ∈ Y ∧ (b.1 + step b.2, true) ∈ Y)
    {h : Site → ℝ} (hh : ∀ u, u ∉ X → h u = 0) {t : ℝ} (ht : 0 < t) {b N : Op X}
    (hN : N.IsHermitian) (hroot : N * (1 + ((t : ℂ) ^ 2) • (bᴴ * b)) * N = 1) :
    ∃ C : ℝ, ∀ D : PeriodicDomain, Function.Injective (fun y : Y => D.proj y) →
      ∀ P : Op (SiteOf D.Torus), IsGroundProjection (D.hamiltonian Δ) P →
        -(C * (leavingBonds D.cells).card / D.cells.card) ≤
          ((P * embed (fun y : Y => D.proj y)
            (krausChange (inclusion hXY b) (inclusion hXY N) (patchHamiltonian Δ X Y)
              (patchField a h X Y) (a.coupling Δ) (fieldEnergy h) t)).trace / P.trace).re := by
  set K : ℝ := bondBound Δ a (fieldBound h X t) with hKdef
  have hK : 0 ≤ K := by
    have := fieldBound_nonneg h X t
    rw [hKdef]; unfold bondBound; positivity
  refine ⟨4 * K * (excludedCells X).card, fun D hinj P hP => ?_⟩
  set kc := krausChange (inclusion hXY b) (inclusion hXY N) (patchHamiltonian Δ X Y)
    (patchField a h X Y) (a.coupling Δ) (fieldEnergy h) t with hkc
  obtain ⟨Γ, hΓ, hcard⟩ := D.exists_copies X
  have hH := D.hamiltonian_isHermitian Δ
  obtain ⟨hpos, him⟩ := hP.trace_pos hH
  have htr : P.trace = ((P.trace.re : ℝ) : ℂ) := Complex.ext rfl him
  have hne : P.trace ≠ 0 := fun h0 => by rw [h0] at hpos; simp at hpos
  -- the normalized ground projection is a density matrix
  have hPpsd : P.PosSemidef := by
    have h1 := Matrix.posSemidef_conjTranspose_mul_self P
    rwa [hP.isHermitian.eq, hP.idempotent] at h1
  have hρ : ((P.trace)⁻¹ • P).PosSemidef := by
    refine hPpsd.smul ?_
    rw [htr, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr hpos.le)
  have hρtr : ((P.trace)⁻¹ • P).trace = 1 := by
    rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hne]
  have hmean : ∀ A, (((P.trace)⁻¹ • P) * A).trace = (P * A).trace / P.trace := fun A => by
    rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, div_eq_inv_mul]
  have hends : ∀ p : D.Torus × Fin 3, ((p.1, false) : SiteOf D.Torus) ≠
      (p.1 + QuotientAddGroup.mk (step p.2), true) := fun p h' =>
    Bool.false_ne_true (congrArg Prod.snd h')
  -- the average over all signs
  have key := le_sum_energyChange hρ hρtr (isKrausFamily_copyKraus (Γ := Γ) hXY hinj hΓ hN hroot)
    (copyOf X Γ) (torusBond D Δ)
    (fun p σ => torusFieldBond D Δ a (D.signedField h X t Γ fun _ => σ) p)
    (fun p hp r σ => by
      rw [← torusFieldBond_zero Δ a p]
      exact torusFieldBond_commute_copyKraus Δ a _ hXY hinj b N
        (not_meets_of_copyOf_eq_none hp r) σ)
    (fun p r hp r' hr' σ σ' => torusFieldBond_commute_copyKraus Δ a _ hXY hinj b N
      (fun hm => hr' (Subtype.ext
        (hΓ r' r'.2 r r.2 p hm ((copyOf_eq_some_iff hΓ).mp hp)))) σ')
    (fun p => bondTerm_isHermitian Δ (hends p))
    (fun p σ => fieldBondTerm_isHermitian Δ a _ (hends p))
    (E := groundEnergy (D.hamiltonian Δ) - 4 * K * (leavingBonds D.cells).card)
    (fun s => by
      rw [signedHamiltonian_eq Δ a hΓ s]
      exact D.energy_field_ge hΔ hg _ (fieldBound_nonneg h X t)
        (PeriodicDomain.bondBounded_signedField hXY hY hinj hh hΓ s))
  -- the energy of the ground projection
  have hE0 : ((((P.trace)⁻¹ • P) * ∑ p, torusBond D Δ p).trace).re =
      groundEnergy (D.hamiltonian Δ) := by
    rw [hmean, sum_torusBond, hP.mul_eq' hH, Matrix.trace_smul, smul_eq_mul,
      mul_div_assoc, div_self hne, mul_one, Complex.ofReal_re]
  -- all copies have the same energy change
  have hcopy : ∀ r : Γ, ((((P.trace)⁻¹ • P) * ∑ p with copyOf X Γ p = some r,
      (∑ σ, star (copyKraus hXY hinj b N t r σ) *
        torusFieldBond D Δ a (D.signedField h X t Γ fun _ => σ) p *
          copyKraus hXY hinj b N t r σ - torusBond D Δ p)).trace).re =
      ((P * embed (fun y : Y => D.proj y) kc).trace / P.trace).re := fun r => by
    rw [sum_change_copy Δ a hXY hY hinj hh hΓ b N r, hmean, copyHom_eq,
      D.trace_mul_embed_shiftBy hP]
  rw [hE0, Finset.sum_congr rfl fun r _ => hcopy r, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul] at key
  set q : ℝ := ((P * embed (fun y : Y => D.proj y) kc).trace / P.trace).re with hq
  have hcells : (0 : ℝ) < D.cells.card := by
    rw [← D.card_torus]; exact_mod_cast Fintype.card_pos
  have hcard' : (D.cells.card : ℝ) ≤ (excludedCells X).card * Γ.card := by exact_mod_cast hcard
  have hL : (0 : ℝ) ≤ (leavingBonds D.cells).card := Nat.cast_nonneg _
  have hZ : (0 : ℝ) ≤ (excludedCells X).card := Nat.cast_nonneg _
  rw [neg_le]
  by_cases hq0 : 0 ≤ q
  · have : 0 ≤ 4 * K * (excludedCells X).card * (leavingBonds D.cells).card / D.cells.card :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_four hK) hZ) hL) hcells.le
    linarith
  · push Not at hq0
    rw [le_div_iff₀ hcells]
    have h1 : -q * D.cells.card ≤ -q * ((excludedCells X).card * Γ.card) :=
      mul_le_mul_of_nonneg_left hcard' (by linarith)
    have h2 : (excludedCells X).card * (-(Γ.card * q)) ≤
        (excludedCells X).card * (4 * K * (leavingBonds D.cells).card) :=
      mul_le_mul_of_nonneg_left (by linarith) hZ
    linarith

end HoneycombXXZ
