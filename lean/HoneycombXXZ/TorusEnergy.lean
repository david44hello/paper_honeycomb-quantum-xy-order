-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.EnergyLimit

/-!
# The energy of a periodic domain and of its fundamental cell
-/

@[expose] public section

open scoped Matrix
open Filter Topology

noncomputable section

namespace HoneycombXXZ

private theorem embed_sub {W V : Type*} (f : W → V) (A B : Op W) :
    embed f (A - B) = embed f A - embed f B := by
  calc
    embed f (A - B) = embed f (A + (-1 : ℂ) • B) := by rw [neg_one_smul, sub_eq_add_neg]
    _ = embed f A + (-1 : ℂ) • embed f B := by rw [embed_add, embed_smul]
    _ = embed f A - embed f B := by rw [neg_one_smul, sub_eq_add_neg]

private theorem embed_sum {ι W V : Type*} (f : W → V) (s : Finset ι) (A : ι → Op W) :
    embed f (∑ i ∈ s, A i) = ∑ i ∈ s, embed f (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [embed_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, embed_add, ih]

private theorem embed_bondTerm {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {f : W → V} (hf : Function.Injective f) (Δ : ℝ) (u v : W) :
    embed f (bondTerm Δ u v) = bondTerm Δ (f u) (f v) := by
  simp only [bondTerm, embed_add, embed_smul, embed_mul hf, embed_spin hf]

private theorem embed_staggered {G H : Type*} {f : SiteOf G → SiteOf H}
    (hf : Function.Injective f) (hf2 : ∀ u, (f u).2 = u.2) (a : Comp) (u : SiteOf G) :
    embed f (staggered a u) = staggered a (f u) := by
  simp only [staggered, embed_smul, embed_spin hf, hf2]

private theorem embed_fieldBondTerm {G H : Type*} [Fintype G] [DecidableEq G] [Fintype H]
    [DecidableEq H] {f : SiteOf G → SiteOf H} (hf : Function.Injective f)
    (hf2 : ∀ u, (f u).2 = u.2) (Δ : ℝ) (a : Comp) (h : SiteOf H → ℝ) (u v : SiteOf G) :
    embed f (fieldBondTerm Δ a (fun w => h (f w)) u v) = fieldBondTerm Δ a h (f u) (f v) := by
  simp only [fieldBondTerm, embed_add, embed_sub, embed_smul, embed_one,
    embed_bondTerm hf, embed_staggered hf hf2]

private theorem energy_zero {n : Type*} [Fintype n] (v : n → ℂ) :
    energy (0 : Matrix n n ℂ) v = 0 := by
  simp [energy]

open Matrix in
private theorem energy_add {n : Type*} [Fintype n] (A B : Matrix n n ℂ) (v : n → ℂ) :
    energy (A + B) v = energy A v + energy B v := by
  simp [energy, add_mulVec, dotProduct_add]

private theorem energy_sum {ι n : Type*} [Fintype n] (s : Finset ι) (A : ι → Matrix n n ℂ)
    (v : n → ℂ) :
    energy (∑ i ∈ s, A i) v = ∑ i ∈ s, energy (A i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [energy_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, energy_add, ih]

private def cellEquivTorus (D : PeriodicDomain) : D.cells ≃ D.Torus :=
  Equiv.ofBijective (fun c : D.cells => (QuotientAddGroup.mk (c : Cell) : D.Torus))
    ⟨by
      intro c₁ c₂ h
      rw [QuotientAddGroup.eq] at h
      obtain ⟨c, -, hc⟩ := D.existsUnique (c₂ : Cell)
      have h1 : (c₁ : Cell) = c :=
        hc c₁.1 ⟨c₁.2, by simpa [sub_eq_neg_add] using h⟩
      have h2 : (c₂ : Cell) = c :=
        hc c₂.1 ⟨c₂.2, by rw [sub_self]; exact D.periods.zero_mem⟩
      exact Subtype.ext (h1.trans h2.symm),
    by
      intro q
      induction q using QuotientAddGroup.induction_on with
      | H x =>
        obtain ⟨c, ⟨hc, hx⟩, -⟩ := D.existsUnique x
        refine ⟨⟨c, hc⟩, ?_⟩
        rw [QuotientAddGroup.eq]
        simpa [sub_eq_neg_add] using hx⟩

private theorem cellEquivTorus_apply (D : PeriodicDomain) (c : D.cells) :
    cellEquivTorus D c = QuotientAddGroup.mk (c : Cell) := rfl

/-- The energy of the periodic domain and the energy of its fundamental cell with open boundary. -/
theorem abs_torusEnergy_sub_openEnergy_le {Δ : ℝ} {a : Comp} (D : PeriodicDomain)
    (h : SiteOf D.Torus → ℝ) {M : ℝ} (hM : BondBounded (fun u => h (D.proj u)) M) :
    |groundEnergy (torusHamiltonian (QuotientAddGroup.mk' D.periods) Δ a h)
        - openEnergy Δ a (fun u => h (D.proj u)) D.cells|
      ≤ bondBound Δ a M * (leavingBonds D.cells).card := by
  let ψ : SiteOf D.cells → SiteOf D.Torus := fun u => D.proj (u.1, u.2)
  have hψ : Function.Injective ψ := by
    intro u v huv
    have h1 : cellEquivTorus D u.1 = cellEquivTorus D v.1 := congrArg Prod.fst huv
    have h2 : u.2 = v.2 := congrArg (fun x : SiteOf D.Torus => x.2) huv
    exact Prod.ext ((cellEquivTorus D).injective h1) h2
  have hadd : ∀ (c : Cell) (α : Fin 3),
      (QuotientAddGroup.mk c : D.Torus) + QuotientAddGroup.mk' D.periods (step α) =
        QuotientAddGroup.mk (c + step α) := by
    intro c α
    simpa [QuotientAddGroup.mk'_apply] using
      (map_add (QuotientAddGroup.mk' D.periods) c (step α)).symm
  let term : Cell × Fin 3 → Op (SiteOf D.Torus) :=
    fun b => fieldBondTerm Δ a h (D.proj (b.1, false)) (D.proj (b.1 + step b.2, true))
  have hT : torusHamiltonian (QuotientAddGroup.mk' D.periods) Δ a h =
      ∑ b ∈ D.cells ×ˢ (Finset.univ : Finset (Fin 3)), term b := by
    rw [torusHamiltonian, Finset.sum_product, ← Finset.sum_coe_sort D.cells]
    symm
    refine Fintype.sum_equiv (cellEquivTorus D) _ _ fun c => ?_
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [term, cellEquivTorus_apply, PeriodicDomain.proj, hadd]
  have hH : embed ψ (openHamiltonian Δ a D.cells (fun u => h (D.proj u))) =
      ∑ b ∈ (D.cells ×ˢ (Finset.univ : Finset (Fin 3))).filter
        (fun b => b.1 + step b.2 ∈ D.cells), term b := by
    rw [openHamiltonian, embed_sum, Finset.sum_filter, Finset.sum_product,
      ← Finset.sum_coe_sort D.cells]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [embed_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases hc : (c : Cell) + step α ∈ D.cells
    · rw [dif_pos hc, if_pos hc]
      exact embed_fieldBondTerm hψ (fun _ => rfl) Δ a h (c, false) (⟨(c : Cell) + step α, hc⟩, true)
    · rw [dif_neg hc, if_neg hc, embed_zero]
  have hsplit : embed ψ (openHamiltonian Δ a D.cells (fun u => h (D.proj u))) +
      ∑ b ∈ leavingBonds D.cells, term b =
      torusHamiltonian (QuotientAddGroup.mk' D.periods) Δ a h := by
    rw [hH, hT, leavingBonds]
    exact Finset.sum_filter_add_sum_filter_not (D.cells ×ˢ Finset.univ)
      (fun b => b.1 + step b.2 ∈ D.cells) term
  rw [openEnergy, ← groundEnergy_embed hψ, ← hsplit]
  refine abs_groundEnergy_sub_le _ _ (bondBound Δ a M * (leavingBonds D.cells).card) fun v => ?_
  calc
    |energy (∑ b ∈ leavingBonds D.cells, term b) v|
        = |∑ b ∈ leavingBonds D.cells, energy (term b) v| := by rw [energy_sum]
    _ ≤ ∑ b ∈ leavingBonds D.cells, |energy (term b) v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ leavingBonds D.cells, bondBound Δ a M * normSq v :=
          Finset.sum_le_sum fun b _ =>
            abs_energy_fieldBondTerm_le Δ a h
              (u := D.proj (b.1, false)) (v := D.proj (b.1 + step b.2, true))
              Bool.false_ne_true (hM b.1 b.2) v
    _ = bondBound Δ a M * (leavingBonds D.cells).card * normSq v := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring

end HoneycombXXZ
