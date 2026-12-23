-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.StripStateAuxCone

/-!
# The layer of the seam gates

Every bond of the brick wall is a translate of a bare bond or of an incident bond, and the layer of
the seam gates gives it the cone and the reference value of `StripDefs`.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra StripData

variable {W : ℕ} (br : Site ≃ BrickSite)

/-- The bonds that meet no gate do not change under the seam layer. -/
theorem hasCone_bare (S : StripData W) (hW : 0 < W) (hWe : Even W)
    {T : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra}
    (hT0 : ∀ {V : Type} [Fintype V] [DecidableEq V] (f : V ↪ Site) (A : Op V),
      (∀ i a v, gateEmb br W i a ≠ f v) → T (place f A) = place f A)
    {b : BrickBond} (hb : b ∈ bareBonds W) :
    HasCone br S hW T b fun a => S.bareValue hW a b := by
  obtain ⟨w, hw⟩ := id hWe
  obtain ⟨hb0, hb1, hb2⟩ := Finset.mem_filter.mp hb
  simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_univ, and_true] at hb0
  obtain ⟨⟨hx0, hx1⟩, hY0, hY1⟩ := hb0
  have h₁ : (b.1, b.2.1) ∈ ({(b.1, b.2.1), brickEnd b} : Finset BrickSite) := by simp
  have h₂ : brickEnd b ∈ ({(b.1, b.2.1), brickEnd b} : Finset BrickSite) := by simp
  refine ⟨{(b.1, b.2.1), brickEnd b}, endProduct b _ h₁ h₂, isBondTriple_endProduct b _ h₁ h₂, ?_,
    fun a => bareValue_eq S hW a b h₁ h₂, ?_⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ⟨hx0, by simp only []; omega, by simp only []; omega, hY1⟩
    · rw [Finset.mem_singleton.mp hu]
      obtain ⟨x, Y, k⟩ := b
      cases k
      · show 0 ≤ x + 1 ∧ x + 1 ≤ 4 ∧ -(W : ℤ) ≤ Y ∧ Y < W
        simp only [] at hx0 hx1 hY0 hY1
        omega
      · show 0 ≤ x ∧ x ≤ 4 ∧ -(W : ℤ) ≤ Y + 1 ∧ Y + 1 < W
        have := (hb1 rfl).2
        simp only [] at hx0 hx1 hY0 hY1 this
        omega
  · intro a s m
    rw [place_bond br b _ h₁ h₂ a s m]
    refine hT0 _ _ ?_
    rintro ⟨s', m'⟩ j v hv
    have hv0 := br.symm.injective hv
    have hv1 : (gateSite j).1 + 4 * m' = v.1.1 + 4 * m := congrArg Prod.fst hv0
    have hv2 : (gateSite j).2 + W * s' = v.1.2 + W * s := congrArg Prod.snd hv0
    obtain ⟨g1, g2, g3, g4⟩ := gateSite_range j
    -- the translated bond is an incident bond
    let c : BrickBond := (b.1 - 4 * (m' - m), b.2.1 - W * (s' - s), b.2.2)
    have hWs : (W : ℤ) * (s' - s) = 2 * (w * (s' - s)) := by
      rw [hw]; push_cast; ring
    have hWs' : (W : ℤ) * (s' - s) = W * s' - W * s := mul_sub _ _ _
    have hcmem : c ∈ incidentBonds := by
      have hv3 := Finset.mem_insert.mp v.2
      rw [Finset.mem_singleton] at hv3
      have hends : ((gateSite j) = (c.1, c.2.1) ∨ gateSite j = brickEnd c) ∧
          (-1 ≤ c.1 ∧ c.1 ≤ 5) ∧ -3 ≤ c.2.1 ∧ c.2.1 ≤ 3 := by
        rcases hv3 with h | h
        · have p1 : v.1.1 = b.1 := congrArg Prod.fst h
          have p2 : v.1.2 = b.2.1 := congrArg Prod.snd h
          refine ⟨Or.inl (Prod.ext ?_ ?_), ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [c] <;> omega
        · obtain ⟨x, Y, k⟩ := b
          cases k
          · have p1 : v.1.1 = x + 1 := congrArg Prod.fst h
            have p2 : v.1.2 = Y := congrArg Prod.snd h
            refine ⟨Or.inr (Prod.ext ?_ ?_), ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [c, brickEnd] <;> omega
          · have p1 : v.1.1 = x := congrArg Prod.fst h
            have p2 : v.1.2 = Y + 1 := congrArg Prod.snd h
            refine ⟨Or.inr (Prod.ext ?_ ?_), ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [c, brickEnd] <;> omega
      refine Finset.mem_filter.mpr ⟨?_, fun hk => ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
        exact hends.2
      · have := (hb1 hk).1
        simp only [c]
        omega
      · exact hends.1.imp (fun h => ⟨j, h⟩) fun h => ⟨j, h⟩
    refine hb2 c hcmem ⟨?_, ?_, rfl⟩
    · simp only [c]; omega
    · simp only [c]
      exact Int.sub_mul_emod_self_left _ _ _

/-- The bonds that meet one gate are conjugated with this gate. -/
theorem hasCone_gate (S : StripData W) (hW : 0 < W) (hW4 : 4 ≤ W)
    {T : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra}
    (hT1 : ∀ {V : Type} [Fintype V] [DecidableEq V] (f : V ↪ Site) (A : Op V) (i : ℤ × ℤ)
      (g : Fin 8 ↪ V), (∀ a, f (g a) = gateEmb br W i a) →
        (∀ i' a v, gateEmb br W i' a = f v → i' = i) →
          T (place f A) = place f ((embed g (S.gate.map Complex.ofReal))ᴴ * A *
            embed g (S.gate.map Complex.ofReal)))
    {b : BrickBond} (hb : b ∈ incidentBonds) :
    HasCone br S hW T b fun a => S.gateValue hW a b := by
  have h₁ : (b.1, b.2.1) ∈ gateCone b := by simp [gateCone]
  have h₂ : brickEnd b ∈ gateCone b := by simp [gateCone]
  refine ⟨gateCone b, conjProduct S b h₁ h₂, isBondTriple_conjProduct S b h₁ h₂, ?_,
    fun a => gateValue_eq S hW a b h₁ h₂, ?_⟩
  · intro u hu
    obtain ⟨c1, c2, c3, c4, -⟩ := cone_check b hb u hu
    exact ⟨c1, c2, by omega, by omega⟩
  · intro a s m
    rw [place_bond br b _ h₁ h₂ a s m]
    refine hT1 _ _ (s, m) (coneGate b) (fun j => rfl) ?_
    rintro ⟨s', m'⟩ j v hv
    have hv0 := br.symm.injective hv
    have hv1 : (gateSite j).1 + 4 * m' = v.1.1 + 4 * m := congrArg Prod.fst hv0
    have hv2 : (gateSite j).2 + W * s' = v.1.2 + W * s := congrArg Prod.snd hv0
    obtain ⟨g1, g2, g3, g4⟩ := gateSite_range j
    obtain ⟨c1, c2, c3, c4, c5⟩ := cone_check b hb v.1 v.2
    have hz : s' - s = 0 := eq_zero_of_small (W := W) (by omega)
      (by rw [mul_sub]; omega) (by rw [mul_sub]; omega)
    have hs : s' = s := by omega
    subst hs
    have := c5 j (by omega) (by omega)
    exact Prod.ext rfl (by simp only []; omega)

/-- **The seam layer.** The layer of the seam gates gives every bond its cone and its reference
value. -/
theorem exists_seamLayer (S : StripData W) (hW : 0 < W) (hWe : Even W) (hW4 : 4 ≤ W) :
    ∃ T : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra,
      (∀ b ∈ bareBonds W, HasCone br S hW T b fun a => S.bareValue hW a b) ∧
      ∀ b ∈ incidentBonds, HasCone br S hW T b fun a => S.gateValue hW a b := by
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
  obtain ⟨T, hT0, hT1⟩ := exists_gateLayer (gateEmb br W) (gateEmb_disjoint br hW4) hQ
  exact ⟨T, fun b hb => hasCone_bare br S hW hWe hT0 hb,
    fun b hb => hasCone_gate br S hW hW4 hT1 hb⟩

end HoneycombXXZ
