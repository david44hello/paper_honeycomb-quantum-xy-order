-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.KrausMatrix
public import HoneycombXXZ.LimitFacts
public import HoneycombXXZ.TorusEnergy
public import HoneycombXXZ.GaussianDomination

/-!
# Separated copies of a finite set on a periodic domain, signed fields, and their energy

A copy of the finite set `X` is its image on the torus, moved by an element `r` of the torus. For
separated copies every bond of the torus meets at most one copy. A field with one sign on each copy
has bounded differences along the bonds, so its energy is at least the energy without field minus a
boundary term.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

namespace PeriodicDomain

variable (D : PeriodicDomain)

section Energy

/-- The number of cells of the torus. -/
theorem card_torus : Fintype.card D.Torus = D.cells.card := by
  rw [← Fintype.card_coe D.cells]
  symm
  refine Fintype.card_of_bijective
    (f := fun c : D.cells => (QuotientAddGroup.mk (c : Cell) : D.Torus)) ⟨?_, ?_⟩
  · intro c₁ c₂ h
    have h' := QuotientAddGroup.eq.mp h
    refine Subtype.ext ((D.existsUnique (c₂ : Cell)).unique ⟨c₁.2, ?_⟩ ⟨c₂.2, ?_⟩)
    · simpa [sub_eq_neg_add] using h'
    · rw [sub_self]; exact D.periods.zero_mem
  · intro q
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      obtain ⟨c, ⟨hc, hx⟩, -⟩ := D.existsUnique x
      refine ⟨⟨c, hc⟩, QuotientAddGroup.eq.mpr ?_⟩
      simpa [sub_eq_neg_add] using hx

theorem torusHamiltonian_zero (Δ : ℝ) (a : Comp) :
    torusHamiltonian (QuotientAddGroup.mk' D.periods) Δ a (fun _ => 0) = D.hamiltonian Δ := by
  unfold torusHamiltonian hamiltonian
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun α _ => ?_
  simp [fieldBondTerm]

/-- A field on the torus, seen on the infinite lattice, has the periods of the domain. -/
theorem isPeriodic_comp_proj (h : SiteOf D.Torus → ℝ) : D.IsPeriodic fun u => h (D.proj u) := by
  intro d hd c s
  refine congrArg h (Prod.ext (QuotientAddGroup.eq.mpr ?_) rfl)
  simpa using hd

theorem isPeriodicField_comp_proj (h : SiteOf D.Torus → ℝ) :
    IsPeriodicField fun u => h (D.proj u) := by
  refine ⟨Fintype.card D.Torus, Fintype.card_pos, fun c d s => ?_⟩
  refine D.isPeriodic_comp_proj h _ ?_ c s
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_zsmul, natCast_zsmul, card_nsmul_eq_zero]

/-- The energy of the torus with a field is at least the energy without field, up to a boundary
term. -/
theorem energy_field_ge {Δ : ℝ} (hΔ : 0 ≤ Δ) {a : Comp} (hg : 0 < a.coupling Δ)
    (h : SiteOf D.Torus → ℝ) {M : ℝ} (hM0 : 0 ≤ M) (hM : BondBounded (fun u => h (D.proj u)) M) :
    groundEnergy (D.hamiltonian Δ) - 4 * bondBound Δ a M * (leavingBonds D.cells).card ≤
      groundEnergy (torusHamiltonian (QuotientAddGroup.mk' D.periods) Δ a h) := by
  obtain ⟨e₀, eh, h0, h1, hle⟩ := gaussianDomination Δ a hΔ hg _ (D.isPeriodicField_comp_proj h)
  have hz : BondBounded (fun _ => (0 : ℝ)) M := fun c α => by simpa using hM0
  have e1 := abs_le.mp (abs_torusEnergy_sub_openEnergy_le (Δ := Δ) (a := a) D h hM)
  have e2 := abs_le.mp (abs_energyDensity_sub_openEnergy_le hM h1 D (D.isPeriodic_comp_proj h))
  have e3 := abs_le.mp (abs_torusEnergy_sub_openEnergy_le (Δ := Δ) (a := a) D (fun _ => 0) hz)
  have e4 := abs_le.mp (abs_energyDensity_sub_openEnergy_le hz h0 D (fun _ _ _ _ => rfl))
  rw [D.torusHamiltonian_zero] at e3
  have e5 : 2 * (D.cells.card : ℝ) * e₀ ≤ 2 * D.cells.card * eh := by gcongr
  linarith [e1.1, e2.2, e3.2, e4.1]

end Energy

section Copies

/-- The translation of the sites by an element of the torus. -/
def shiftBy (r : D.Torus) : SiteOf D.Torus ≃ SiteOf D.Torus :=
  (Equiv.addRight r).prodCongr (Equiv.refl Bool)

theorem embed_shiftBy_hamiltonian (Δ : ℝ) (r : D.Torus) :
    embed (D.shiftBy r) (D.hamiltonian Δ) = D.hamiltonian Δ := by
  induction r using QuotientAddGroup.induction_on with
  | H d => exact D.embed_shiftTorus_hamiltonian Δ d

/-- The expectation in the ground projection does not change under translations. -/
theorem trace_mul_embed_shiftBy {Δ : ℝ} {P : Op (SiteOf D.Torus)}
    (hP : IsGroundProjection (D.hamiltonian Δ) P) (r : D.Torus) (A : Op (SiteOf D.Torus)) :
    (P * embed (D.shiftBy r) A).trace = (P * A).trace := by
  have hσ : embed (D.shiftBy r) P = P :=
    (hP.embed_equiv _ (D.embed_shiftBy_hamiltonian Δ r)).unique hP
  calc (P * embed (D.shiftBy r) A).trace = (embed (D.shiftBy r) (P * A)).trace := by
        rw [embed_mul (D.shiftBy r).injective, hσ]
    _ = (P * A).trace := trace_embed_equiv _ _

/-- The bond `b` seen on the torus and moved by `r`. -/
def bondImage (r : D.Torus) (b : Cell × Fin 3) : D.Torus × Fin 3 :=
  (QuotientAddGroup.mk b.1 + r, b.2)

/-- The bond `p` of the torus meets the copy of `X` moved by `r`. -/
def Meets (X : Finset Site) (r : D.Torus) (p : D.Torus × Fin 3) : Prop :=
  ∃ b ∈ bondsMeeting X, D.bondImage r b = p

/-- The differences of cells for which two copies can meet the same bond. -/
def _root_.HoneycombXXZ.excludedCells (X : Finset Site) : Finset Cell :=
  insert 0 ((bondsMeeting X ×ˢ bondsMeeting X).image fun p => p.1.1 - p.2.1)

theorem _root_.HoneycombXXZ.neg_mem_excludedCells {X : Finset Site} {c : Cell}
    (hc : c ∈ excludedCells X) : -c ∈ excludedCells X := by
  unfold excludedCells at hc ⊢
  rcases Finset.mem_insert.mp hc with rfl | hc
  · simp
  · obtain ⟨⟨b, b'⟩, hb, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hb
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(b', b), ?_, by simp⟩)
    exact Finset.mem_product.mpr ⟨h2, h1⟩

/-- There are many copies such that every bond of the torus meets at most one of them. -/
theorem exists_copies (X : Finset Site) :
    ∃ Γ : Finset D.Torus, (∀ r ∈ Γ, ∀ r' ∈ Γ, ∀ p, D.Meets X r p → D.Meets X r' p → r = r') ∧
      D.cells.card ≤ (excludedCells X).card * Γ.card := by
  obtain ⟨Γ, hΓ, hcard⟩ := exists_separated
    ((excludedCells X).image fun c => (QuotientAddGroup.mk c : D.Torus))
    (Finset.mem_image.mpr ⟨0, Finset.mem_insert_self _ _, rfl⟩) (by
      intro z hz
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨-c, neg_mem_excludedCells hc, rfl⟩)
  refine ⟨Γ, fun r hr r' hr' p => ?_, ?_⟩
  · rintro ⟨b, hb, h1⟩ ⟨b', hb', h2⟩
    by_contra hne
    refine hΓ r hr r' hr' hne (Finset.mem_image.mpr ⟨b'.1 - b.1, ?_, ?_⟩)
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨(b', b), Finset.mem_product.mpr ⟨hb', hb⟩, rfl⟩)
    · have h3 : (QuotientAddGroup.mk b.1 : D.Torus) + r = QuotientAddGroup.mk b'.1 + r' :=
        congrArg Prod.fst (h1.trans h2.symm)
      rw [QuotientAddGroup.mk_sub, sub_eq_sub_iff_add_eq_add, ← h3, add_comm]
  · rw [← D.card_torus]
    exact hcard.trans (Nat.mul_le_mul_right _ Finset.card_image_le)

/-- A bond with its `A`-site in a copy meets this copy. -/
theorem meets_of_left {X : Finset Site} {r : D.Torus} {p : D.Torus × Fin 3} {x : Site} (hx : x ∈ X)
    (h : D.shiftBy r (D.proj x) = (p.1, false)) : D.Meets X r p := by
  obtain ⟨c, s⟩ := x
  obtain rfl : s = false := congrArg Prod.snd h
  have h1 : (QuotientAddGroup.mk c : D.Torus) + r = p.1 := congrArg Prod.fst h
  exact ⟨(c, p.2), mem_bondsMeeting.mpr (Or.inl hx), Prod.ext h1 rfl⟩

/-- A bond with its `B`-site in a copy meets this copy. -/
theorem meets_of_right {X : Finset Site} {r : D.Torus} {p : D.Torus × Fin 3} {x : Site}
    (hx : x ∈ X)
    (h : D.shiftBy r (D.proj x) = (p.1 + QuotientAddGroup.mk (step p.2), true)) :
    D.Meets X r p := by
  obtain ⟨c, s⟩ := x
  obtain rfl : s = true := congrArg Prod.snd h
  have h1 : (QuotientAddGroup.mk c : D.Torus) + r = p.1 + QuotientAddGroup.mk (step p.2) :=
    congrArg Prod.fst h
  refine ⟨(c - step p.2, p.2), mem_bondsMeeting.mpr (Or.inr (by simpa using hx)), Prod.ext ?_ rfl⟩
  change (QuotientAddGroup.mk (c - step p.2) : D.Torus) + r = p.1
  rw [QuotientAddGroup.mk_sub, sub_add_eq_add_sub, h1, add_sub_cancel_right]

/-- Two copies that no bond meets together are disjoint. -/
theorem copies_disjoint {X : Finset Site} {r r' : D.Torus}
    (h : ∀ p, D.Meets X r p → D.Meets X r' p → r = r') (hne : r ≠ r') {x x' : Site} (hx : x ∈ X)
    (hx' : x' ∈ X) : D.shiftBy r (D.proj x) ≠ D.shiftBy r' (D.proj x') := by
  intro heq
  apply hne
  rcases hv : D.shiftBy r (D.proj x) with ⟨q, s⟩
  rw [hv] at heq
  cases s
  · exact h (q, 0) (D.meets_of_left hx hv) (D.meets_of_left hx' heq.symm)
  · have h0 : ((q, true) : SiteOf D.Torus) =
        (q + QuotientAddGroup.mk (step 0), true) := by
      have : (QuotientAddGroup.mk (step 0) : D.Torus) = 0 := rfl
      rw [this, add_zero]
    exact h (q, 0) (D.meets_of_right hx (hv.trans h0))
      (D.meets_of_right hx' (heq.symm.trans h0))

end Copies

section Field

/-- A field on `X` as a field on the torus. -/
def pushField (h : Site → ℝ) (X : Finset Site) (v : SiteOf D.Torus) : ℝ :=
  ∑ x ∈ X, if D.proj x = v then h x else 0

theorem pushField_proj {X Y : Finset Site} (hXY : X ≤ Y)
    (hinj : Function.Injective fun y : Y => D.proj y) {h : Site → ℝ} (hh : ∀ u, u ∉ X → h u = 0)
    {u : Site} (hu : u ∈ Y) : D.pushField h X (D.proj u) = h u := by
  have key : ∀ x ∈ X, D.proj x = D.proj u → x = u := fun x hx hxu =>
    congrArg Subtype.val (@hinj ⟨x, hXY hx⟩ ⟨u, hu⟩ hxu)
  unfold pushField
  by_cases huX : u ∈ X
  · rw [Finset.sum_eq_single_of_mem u huX fun x hx hne => ite_eq_right fun h' => hne (key x hx h'),
      ite_eq_left rfl]
  · rw [hh u huX]
    exact Finset.sum_eq_zero fun x hx => ite_eq_right fun h' => huX (key x hx h' ▸ hx)

theorem exists_of_pushField_ne_zero {h : Site → ℝ} {X : Finset Site} {v : SiteOf D.Torus}
    (hv : D.pushField h X v ≠ 0) : ∃ x ∈ X, D.proj x = v := by
  by_contra hcon
  push Not at hcon
  exact hv (Finset.sum_eq_zero fun x hx => ite_eq_right (hcon x hx))

/-- The field `t h` on each copy, with the sign of this copy. -/
def signedField (h : Site → ℝ) (X : Finset Site) (t : ℝ) (Γ : Finset D.Torus) (s : Γ → Bool)
    (v : SiteOf D.Torus) : ℝ :=
  ∑ r : Γ, (if s r then t else -t) * D.pushField h X ((D.shiftBy r).symm v)

variable {D} {h : Site → ℝ} {X Y : Finset Site} {t : ℝ} {Γ : Finset D.Torus}

/-- The field at an end of a bond that meets one copy: only this copy contributes. -/
theorem signedField_of_meets
    (hΓ : ∀ r ∈ Γ, ∀ r' ∈ Γ, ∀ p, D.Meets X r p → D.Meets X r' p → r = r')
    {p : D.Torus × Fin 3} {r : Γ} (hr : D.Meets X r p) (s : Γ → Bool) {v : SiteOf D.Torus}
    (hv : v = (p.1, false) ∨ v = (p.1 + QuotientAddGroup.mk (step p.2), true)) :
    D.signedField h X t Γ s v =
      (if s r then t else -t) * D.pushField h X ((D.shiftBy r).symm v) := by
  unfold signedField
  refine Finset.sum_eq_single_of_mem r (Finset.mem_univ _) fun r' _ hne => ?_
  by_contra hcon
  obtain ⟨x, hx, hxv⟩ := D.exists_of_pushField_ne_zero (right_ne_zero_of_mul hcon)
  have hxv' : D.shiftBy r' (D.proj x) = v := by rw [hxv, Equiv.apply_symm_apply]
  refine hne (Subtype.ext (hΓ r' r'.2 r r.2 p ?_ hr))
  rcases hv with rfl | rfl
  · exact D.meets_of_left hx hxv'
  · exact D.meets_of_right hx hxv'

/-- The field at an end of a bond that meets no copy. -/
theorem signedField_of_not_meets {p : D.Torus × Fin 3} (hp : ∀ r : Γ, ¬ D.Meets X r p)
    (s : Γ → Bool) {v : SiteOf D.Torus}
    (hv : v = (p.1, false) ∨ v = (p.1 + QuotientAddGroup.mk (step p.2), true)) :
    D.signedField h X t Γ s v = 0 := by
  unfold signedField
  refine Finset.sum_eq_zero fun r' _ => ?_
  by_contra hcon
  obtain ⟨x, hx, hxv⟩ := D.exists_of_pushField_ne_zero (right_ne_zero_of_mul hcon)
  have hxv' : D.shiftBy r' (D.proj x) = v := by rw [hxv, Equiv.apply_symm_apply]
  refine hp r' ?_
  rcases hv with rfl | rfl
  · exact D.meets_of_left hx hxv'
  · exact D.meets_of_right hx hxv'

/-- The ends of the image of a bond. -/
theorem bondImage_left (r : D.Torus) (b : Cell × Fin 3) :
    (((D.bondImage r b).1, false) : SiteOf D.Torus) = D.shiftBy r (D.proj (b.1, false)) := rfl

theorem bondImage_right (r : D.Torus) (b : Cell × Fin 3) :
    (((D.bondImage r b).1 + QuotientAddGroup.mk (step (D.bondImage r b).2), true) :
      SiteOf D.Torus) = D.shiftBy r (D.proj (b.1 + step b.2, true)) :=
  Prod.ext (add_right_comm _ _ _) rfl

/-- The signed field on the image of a bond that meets `X`. -/
theorem signedField_bondImage
    (hXY : X ≤ Y) (hY : ∀ b ∈ bondsMeeting X, (b.1, false) ∈ Y ∧ (b.1 + step b.2, true) ∈ Y)
    (hinj : Function.Injective fun y : Y => D.proj y) (hh : ∀ u, u ∉ X → h u = 0)
    (hΓ : ∀ r ∈ Γ, ∀ r' ∈ Γ, ∀ p, D.Meets X r p → D.Meets X r' p → r = r') (r : Γ)
    (s : Γ → Bool) {b : Cell × Fin 3} (hb : b ∈ bondsMeeting X) :
    D.signedField h X t Γ s (D.shiftBy r (D.proj (b.1, false))) =
        (if s r then t else -t) * h (b.1, false) ∧
      D.signedField h X t Γ s (D.shiftBy r (D.proj (b.1 + step b.2, true))) =
        (if s r then t else -t) * h (b.1 + step b.2, true) := by
  have hm : D.Meets X r (D.bondImage r b) := ⟨b, hb, rfl⟩
  constructor
  · rw [signedField_of_meets hΓ hm s (Or.inl (bondImage_left _ b).symm), Equiv.symm_apply_apply,
      D.pushField_proj hXY hinj hh (hY b hb).1]
  · rw [signedField_of_meets hΓ hm s (Or.inr (bondImage_right _ b).symm), Equiv.symm_apply_apply,
      D.pushField_proj hXY hinj hh (hY b hb).2]

/-- A bound for the bond differences of all signed fields. -/
def _root_.HoneycombXXZ.fieldBound (h : Site → ℝ) (X : Finset Site) (t : ℝ) : ℝ :=
  |t| * ∑ b ∈ bondsMeeting X, |h (b.1, false) - h (b.1 + step b.2, true)|

theorem _root_.HoneycombXXZ.fieldBound_nonneg (h : Site → ℝ) (X : Finset Site) (t : ℝ) :
    0 ≤ fieldBound h X t :=
  mul_nonneg (abs_nonneg t) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem bondBounded_signedField
    (hXY : X ≤ Y) (hY : ∀ b ∈ bondsMeeting X, (b.1, false) ∈ Y ∧ (b.1 + step b.2, true) ∈ Y)
    (hinj : Function.Injective fun y : Y => D.proj y) (hh : ∀ u, u ∉ X → h u = 0)
    (hΓ : ∀ r ∈ Γ, ∀ r' ∈ Γ, ∀ p, D.Meets X r p → D.Meets X r' p → r = r') (s : Γ → Bool) :
    BondBounded (fun u => D.signedField h X t Γ s (D.proj u)) (fieldBound h X t) := by
  intro c α
  by_cases hp : ∃ r : Γ, D.Meets X r (QuotientAddGroup.mk c, α)
  · obtain ⟨r, b, hb, hbp⟩ := hp
    have h1 : D.proj (c, false) = D.shiftBy r (D.proj (b.1, false)) := by
      rw [← bondImage_left, hbp]; rfl
    have h2 : D.proj (c + step α, true) = D.shiftBy r (D.proj (b.1 + step b.2, true)) := by
      rw [← bondImage_right, hbp]; rfl
    obtain ⟨h3, h4⟩ := signedField_bondImage (t := t) hXY hY hinj hh hΓ r s hb
    simp only
    rw [h1, h2, h3, h4, ← mul_sub, abs_mul]
    have h5 : |if s r then t else -t| = |t| := by split_ifs <;> simp
    rw [h5]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun b : Cell × Fin 3 => |h (b.1, false) - h (b.1 + step b.2, true)|)
      (fun _ _ => abs_nonneg _) hb) (abs_nonneg t)
  · push Not at hp
    have h1 := signedField_of_not_meets (h := h) (t := t) hp s (v := D.proj (c, false)) (Or.inl rfl)
    have h2 := signedField_of_not_meets (h := h) (t := t) hp s (v := D.proj (c + step α, true))
      (Or.inr rfl)
    simp only
    rw [h1, h2, sub_zero, abs_zero]
    exact fieldBound_nonneg h X t

end Field

end PeriodicDomain

end HoneycombXXZ
