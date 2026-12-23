-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.InfraredState
public import HoneycombXXZ.RotatedEnergy

/-!
# Point symmetries of the honeycomb lattice and their action on local observables

The rotation by 120 degrees about `A(0,0)`, the reflection that exchanges the bond directions `1` and
`2`, and the inversion at the centre of the bond `A(0,0) B(0,0)` generate, together with the
translations, all symmetries of the lattice.
-/

@[expose] public section

open scoped Matrix ComplexOrder

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

/-- The reflection that exchanges the two lattice directions. -/
def reflectSite (u : Site) : Site := ((u.1.2, u.1.1), u.2)

/-- The inversion at the centre of the bond between `A(0,0)` and `B(0,0)`. It exchanges the
sublattices. -/
def invertSite (u : Site) : Site := (-u.1, !u.2)

/-- A symmetry of the lattice: a bijection of the sites that maps bonds to bonds and either keeps or
exchanges the two sublattices. -/
structure IsLatticeSymmetry (g : Site → Site) : Prop where
  bijective : Function.Bijective g
  bond : ∀ (c : Cell) (α : Fin 3), ∃ (d : Cell) (β : Fin 3),
    (g (c, false) = (d, false) ∧ g (c + step α, true) = (d + step β, true)) ∨
      (g (c, false) = (d + step β, true) ∧ g (c + step α, true) = (d, false))
  sublattice : ∃ s : Bool, ∀ u, (g u).2 = xor s u.2

private lemma step_0 : step 0 = (0, 0) := rfl
private lemma step_1 : step 1 = (-1, 0) := rfl
private lemma step_2 : step 2 = (0, -1) := rfl

private lemma step_cases (α : Fin 3) :
    (α = 0 ∧ step α = (0, 0)) ∨ (α = 1 ∧ step α = (-1, 0)) ∨ (α = 2 ∧ step α = (0, -1)) := by
  rcases α with ⟨val, hlt⟩
  match val, hlt with
  | 0, _ => exact Or.inl ⟨rfl, rfl⟩
  | 1, _ => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | 2, _ => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  | _ + 3, h => omega

private lemma step_injective : Function.Injective step := by
  intro α β h
  rcases step_cases α with ⟨rfl, hα⟩ | ⟨rfl, hα⟩ | ⟨rfl, hα⟩ <;>
  rcases step_cases β with ⟨rfl, hβ⟩ | ⟨rfl, hβ⟩ | ⟨rfl, hβ⟩ <;>
  first
  | rfl
  | (rw [hα, hβ] at h
     have h1 := congrArg Prod.fst h
     have h2 := congrArg Prod.snd h
     omega)

theorem isLatticeSymmetry_rotateSite : IsLatticeSymmetry rotateSite := by
  refine ⟨?_, ?_, ?_⟩
  · let inv : Site → Site := fun u =>
      if u.2 then ((u.1.2, -u.1.1 - u.1.2 - 1), true) else ((u.1.2, -u.1.1 - u.1.2), false)
    have hleft : Function.LeftInverse inv rotateSite := by
      rintro ⟨⟨i, j⟩, _ | _⟩ <;> refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
        simp [inv, rotateSite] <;> ring
    have hright : Function.RightInverse inv rotateSite := by
      rintro ⟨⟨i, j⟩, _ | _⟩ <;> refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
        simp [inv, rotateSite] <;> ring
    exact ⟨hleft.injective, hright.surjective⟩
  · rintro ⟨i, j⟩ α
    rcases step_cases α with ⟨rfl, hα⟩ | ⟨rfl, hα⟩ | ⟨rfl, hα⟩
    · refine ⟨(-i - j, i), 1, Or.inl ⟨by simp [rotateSite], ?_⟩⟩
      refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [rotateSite, hα, step_1] <;> ring
    · refine ⟨(-i - j, i), 2, Or.inl ⟨by simp [rotateSite], ?_⟩⟩
      refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [rotateSite, hα, step_2] <;> ring
    · refine ⟨(-i - j, i), 0, Or.inl ⟨by simp [rotateSite], ?_⟩⟩
      refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [rotateSite, hα, step_0] <;> ring
  · refine ⟨false, fun u => ?_⟩
    rcases u with ⟨_, _ | _⟩ <;> rfl

theorem isLatticeSymmetry_reflectSite : IsLatticeSymmetry reflectSite := by
  refine ⟨?_, ?_, ?_⟩
  · have hinv : Function.LeftInverse reflectSite reflectSite := fun ⟨⟨_, _⟩, _⟩ => rfl
    exact ⟨hinv.injective, Function.RightInverse.surjective hinv⟩
  · rintro ⟨i, j⟩ α
    rcases step_cases α with ⟨rfl, hα⟩ | ⟨rfl, hα⟩ | ⟨rfl, hα⟩
    · refine ⟨(j, i), 0, Or.inl ⟨rfl, ?_⟩⟩
      refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [reflectSite, hα, step_0] <;> ring
    · refine ⟨(j, i), 2, Or.inl ⟨rfl, ?_⟩⟩
      refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [reflectSite, hα, step_2] <;> ring
    · refine ⟨(j, i), 1, Or.inl ⟨rfl, ?_⟩⟩
      refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [reflectSite, hα, step_1] <;> ring
  · refine ⟨false, fun u => ?_⟩
    rcases u with ⟨_, _ | _⟩ <;> rfl

theorem isLatticeSymmetry_invertSite : IsLatticeSymmetry invertSite := by
  refine ⟨?_, ?_, ?_⟩
  · have hinv : Function.LeftInverse invertSite invertSite := by
      rintro ⟨⟨i, j⟩, _ | _⟩ <;> refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [invertSite]
    exact ⟨hinv.injective, Function.RightInverse.surjective hinv⟩
  · rintro ⟨i, j⟩ α
    refine ⟨-(i, j) - step α, α, Or.inr ⟨?_, ?_⟩⟩
    · refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [invertSite] <;> ring
    · refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [invertSite] <;> ring
  · refine ⟨true, fun u => ?_⟩
    rcases u with ⟨_, _ | _⟩ <;> rfl

theorem IsLatticeSymmetry.comp {g g' : Site → Site} (hg : IsLatticeSymmetry g)
    (hg' : IsLatticeSymmetry g') : IsLatticeSymmetry (g ∘ g') := by
  refine ⟨hg.bijective.comp hg'.bijective, ?_, ?_⟩
  · intro c α
    obtain ⟨d₁, β₁, h₁⟩ := hg'.bond c α
    obtain ⟨d₂, β₂, h₂⟩ := hg.bond d₁ β₁
    rcases h₁ with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
    · rcases h₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact ⟨d₂, β₂, Or.inl ⟨by simp [h1a, h2a], by simp [h1b, h2b]⟩⟩
      · exact ⟨d₂, β₂, Or.inr ⟨by simp [h1a, h2a], by simp [h1b, h2b]⟩⟩
    · rcases h₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact ⟨d₂, β₂, Or.inr ⟨by simp [h1a, h2b], by simp [h1b, h2a]⟩⟩
      · exact ⟨d₂, β₂, Or.inl ⟨by simp [h1a, h2b], by simp [h1b, h2a]⟩⟩
  · obtain ⟨s, hs⟩ := hg.sublattice
    obtain ⟨s', hs'⟩ := hg'.sublattice
    refine ⟨xor s s', fun u => ?_⟩
    simp only [Function.comp_apply, hs, hs']
    cases s <;> cases s' <;> cases u.2 <;> rfl

theorem isLatticeSymmetry_id : IsLatticeSymmetry id := by
  refine ⟨Function.bijective_id, fun c α => ⟨c, α, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
  refine ⟨false, fun u => ?_⟩
  rcases u with ⟨_, _ | _⟩ <;> rfl

/-- An injective map of the sites acts on the local observables. -/
theorem exists_relabel {g : Site → Site} (hg : Function.Injective g) :
    ∃ T : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra, ∀ a u, T (spinAt a u) = spinAt a (g u) := by
  exact ⟨LocalAlgebra.relabel ⟨g, hg⟩, fun a u => LocalAlgebra.relabel_spinAt ⟨g, hg⟩ a u⟩

open Classical in
/-- The action of a lattice symmetry on the local observables. -/
def relabel (g : Site → Site) : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra :=
  if hg : Function.Injective g then (exists_relabel hg).choose else StarAlgHom.id ℂ LocalAlgebra

theorem relabel_spinAt {g : Site → Site} (hg : Function.Injective g) (a : Axis) (u : Site) :
    relabel g (spinAt a u) = spinAt a (g u) := by
  rw [relabel, dif_pos hg]
  exact (exists_relabel hg).choose_spec a u

/-- Two homomorphisms of the local observables that agree on the spin operators are equal. -/
theorem starAlgHom_ext {T T' : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra}
    (h : ∀ a u, T (spinAt a u) = T' (spinAt a u)) : T = T' := by
  exact DFunLike.ext T T' (LocalAlgebra.hom_eq_of_spinAt T T' h)

private lemma relabel_eq_localAlgebra_relabel {g : Site → Site} (hg : Function.Injective g) :
    relabel g = LocalAlgebra.relabel ⟨g, hg⟩ :=
  starAlgHom_ext fun a u => by
    rw [relabel_spinAt hg, LocalAlgebra.relabel_spinAt]
    rfl

private def neighbor (u : Site) (α : Fin 3) : Site :=
  if u.2 then (u.1 - step α, false) else (u.1 + step α, true)

private lemma neighbor_involutive (α : Fin 3) (u : Site) : neighbor (neighbor u α) α = u := by
  rcases u with ⟨c, _ | _⟩ <;> simp [neighbor]

private lemma neighbor_injective (u : Site) : Function.Injective (neighbor u) := by
  intro α β h
  rcases u with ⟨⟨i, j⟩, _ | _⟩
  · have h1 : (i, j) + step α = (i, j) + step β := by simpa [neighbor] using congrArg Prod.fst h
    exact step_injective (add_left_cancel h1)
  · have h1 : (i, j) - step α = (i, j) - step β := by simpa [neighbor] using congrArg Prod.fst h
    have hf := congrArg Prod.fst h1
    have hs := congrArg Prod.snd h1
    simp only [Prod.fst_sub, Prod.snd_sub] at hf hs
    exact step_injective (Prod.ext (by omega) (by omega))

private def bondImg {g : Site → Site} (hg : IsLatticeSymmetry g) (b : Cell × Fin 3) :
    Cell × Fin 3 :=
  ((hg.bond b.1 b.2).choose, (hg.bond b.1 b.2).choose_spec.choose)

private lemma bondImg_spec {g : Site → Site} (hg : IsLatticeSymmetry g) (b : Cell × Fin 3) :
    (g (b.1, false) = ((bondImg hg b).1, false) ∧
      g (b.1 + step b.2, true) = ((bondImg hg b).1 + step (bondImg hg b).2, true)) ∨
    (g (b.1, false) = ((bondImg hg b).1 + step (bondImg hg b).2, true) ∧
      g (b.1 + step b.2, true) = ((bondImg hg b).1, false)) :=
  (hg.bond b.1 b.2).choose_spec.choose_spec

private lemma exists_neighbor_dir {g : Site → Site} (hg : IsLatticeSymmetry g)
    (u : Site) (α : Fin 3) : ∃ β : Fin 3, g (neighbor u α) = neighbor (g u) β := by
  rcases u with ⟨c, _ | _⟩
  · refine ⟨(bondImg hg (c, α)).2, ?_⟩
    rcases bondImg_spec hg (c, α) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [neighbor, h1, h2]
  · refine ⟨(bondImg hg (c - step α, α)).2, ?_⟩
    have hspec := bondImg_spec hg (c - step α, α)
    simp only [sub_add_cancel] at hspec
    rcases hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [neighbor, h1, h2]

private def dirMap {g : Site → Site} (hg : IsLatticeSymmetry g) (u : Site) (α : Fin 3) : Fin 3 :=
  (exists_neighbor_dir hg u α).choose

private lemma dirMap_spec {g : Site → Site} (hg : IsLatticeSymmetry g) (u : Site) (α : Fin 3) :
    g (neighbor u α) = neighbor (g u) (dirMap hg u α) :=
  (exists_neighbor_dir hg u α).choose_spec

private lemma dirMap_bijective {g : Site → Site} (hg : IsLatticeSymmetry g) (u : Site) :
    Function.Bijective (dirMap hg u) := by
  refine Finite.injective_iff_bijective.mp ?_
  intro α β h
  have h1 : g (neighbor u α) = g (neighbor u β) := by
    rw [dirMap_spec hg u α, dirMap_spec hg u β, h]
  exact neighbor_injective u (hg.bijective.1 h1)

private def dirEquiv {g : Site → Site} (hg : IsLatticeSymmetry g) (u : Site) : Fin 3 ≃ Fin 3 :=
  Equiv.ofBijective (dirMap hg u) (dirMap_bijective hg u)

private lemma bondImg_bijective {g : Site → Site} (hg : IsLatticeSymmetry g) :
    Function.Bijective (bondImg hg) := by
  constructor
  · intro b₁ b₂ h
    obtain ⟨s, hs⟩ := hg.sublattice
    have h1 := bondImg_spec hg b₁
    have h2 := bondImg_spec hg b₂
    rw [h] at h1
    cases s
    · have hf : ∀ c : Cell, (g (c, false)).2 = false := fun c => by simpa using hs (c, false)
      rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, _⟩
      · rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, _⟩
        · have hc : b₁.1 = b₂.1 :=
            congrArg (Prod.fst : Site → Cell) (hg.bijective.1 (ha1.trans ha2.symm))
          have hd : b₁.1 + step b₁.2 = b₂.1 + step b₂.2 :=
            congrArg (Prod.fst : Site → Cell) (hg.bijective.1 (hb1.trans hb2.symm))
          rw [hc] at hd
          exact Prod.ext hc (step_injective (add_left_cancel hd))
        · exact Bool.noConfusion ((hf b₂.1).symm.trans (congrArg Prod.snd ha2))
      · exact Bool.noConfusion ((hf b₁.1).symm.trans (congrArg Prod.snd ha1))
    · have hf : ∀ c : Cell, (g (c, false)).2 = true := fun c => by simpa using hs (c, false)
      rcases h1 with ⟨ha1, _⟩ | ⟨ha1, hb1⟩
      · exact Bool.noConfusion ((hf b₁.1).symm.trans (congrArg Prod.snd ha1))
      · rcases h2 with ⟨ha2, _⟩ | ⟨ha2, hb2⟩
        · exact Bool.noConfusion ((hf b₂.1).symm.trans (congrArg Prod.snd ha2))
        · have hc : b₁.1 = b₂.1 :=
            congrArg (Prod.fst : Site → Cell) (hg.bijective.1 (ha1.trans ha2.symm))
          have hd : b₁.1 + step b₁.2 = b₂.1 + step b₂.2 :=
            congrArg (Prod.fst : Site → Cell) (hg.bijective.1 (hb1.trans hb2.symm))
          rw [hc] at hd
          exact Prod.ext hc (step_injective (add_left_cancel hd))
  · rintro ⟨d, β⟩
    obtain ⟨u, hu⟩ := hg.bijective.2 (d, false)
    obtain ⟨α, hα⟩ := (dirMap_bijective hg u).2 β
    have hnb : g (neighbor u α) = (d + step β, true) := by
      rw [dirMap_spec hg u α, hu, hα]
      simp [neighbor]
    rcases u with ⟨c, _ | _⟩
    · refine ⟨(c, α), ?_⟩
      rcases bondImg_spec hg (c, α) with ⟨h1, h2⟩ | ⟨h1, _⟩
      · rw [hu] at h1
        have hnb' : g (c + step α, true) = (d + step β, true) := by simpa [neighbor] using hnb
        rw [hnb'] at h2
        have hd : (bondImg hg (c, α)).1 = d := (congrArg Prod.fst h1).symm
        have hstep : d + step (bondImg hg (c, α)).2 = d + step β := by
          have h2' := (congrArg Prod.fst h2).symm
          rwa [hd] at h2'
        exact Prod.ext hd (step_injective (add_left_cancel hstep))
      · rw [hu] at h1
        exact Bool.noConfusion (congrArg Prod.snd h1)
    · refine ⟨(c - step α, α), ?_⟩
      have hspec := bondImg_spec hg (c - step α, α)
      simp only [sub_add_cancel] at hspec
      rcases hspec with ⟨_, h2⟩ | ⟨h1, h2⟩
      · rw [hu] at h2
        exact Bool.noConfusion (congrArg Prod.snd h2)
      · rw [hu] at h2
        have hnb' : g (c - step α, false) = (d + step β, true) := by simpa [neighbor] using hnb
        rw [hnb'] at h1
        have hd : (bondImg hg (c - step α, α)).1 = d := (congrArg Prod.fst h2).symm
        have hstep : d + step (bondImg hg (c - step α, α)).2 = d + step β := by
          have h1' := (congrArg Prod.fst h1).symm
          rwa [hd] at h1'
        exact Prod.ext hd (step_injective (add_left_cancel hstep))

private def bondEquiv {g : Site → Site} (hg : IsLatticeSymmetry g) :
    (Cell × Fin 3) ≃ (Cell × Fin 3) :=
  Equiv.ofBijective (bondImg hg) (bondImg_bijective hg)

private lemma relabel_bondAt {g : Site → Site} (hg : IsLatticeSymmetry g) (Δ : ℝ)
    (b : Cell × Fin 3) :
    relabel g (bondAt Δ b) = bondAt Δ (bondImg hg b) := by
  unfold bondAt
  simp only [map_add, map_mul, map_smul, relabel_spinAt hg.bijective.1]
  rcases bondImg_spec hg b with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    have hne : ((bondImg hg b).1 + step (bondImg hg b).2, true) ≠ ((bondImg hg b).1, false) := by
      intro h
      exact Bool.noConfusion (congrArg Prod.snd h)
    rw [spinAt_commute .X .X hne, spinAt_commute .Y .Y hne, spinAt_commute .Z .Z hne]

theorem relabel_commutatorH {g : Site → Site} (hg : IsLatticeSymmetry g) (Δ : ℝ) (A : LocalAlgebra) :
    relabel g (commutatorH Δ A) = commutatorH Δ (relabel g A) := by
  obtain ⟨X, M, rfl⟩ := exists_ofLocal A
  let φ : Site ↪ Site := ⟨g, hg.bijective.1⟩
  let e : (Cell × Fin 3) ≃ (Cell × Fin 3) := bondEquiv hg
  have hrel : relabel g (ofLocal X M) = ofLocal (X.map φ) (embed (mapSites φ X) M) := by
    rw [relabel_eq_localAlgebra_relabel hg.bijective.1, LocalAlgebra.relabel_ofLocal]
  have hsub : bondsMeeting (X.map φ) ⊆ (bondsMeeting X).map e.toEmbedding := by
    intro b' hb'
    rw [Finset.mem_map]
    refine ⟨e.symm b', ?_, e.apply_symm_apply b'⟩
    rw [mem_bondsMeeting] at hb' ⊢
    have hspec := bondImg_spec hg (e.symm b')
    have heq : bondImg hg (e.symm b') = b' := e.apply_symm_apply b'
    rw [heq] at hspec
    rcases hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hb' with h | h
      · rw [← h1, Finset.mem_map] at h
        obtain ⟨u, hu, hgu⟩ := h
        have hu' : u = ((e.symm b').1, false) := hg.bijective.1 hgu
        exact Or.inl (hu' ▸ hu)
      · rw [← h2, Finset.mem_map] at h
        obtain ⟨u, hu, hgu⟩ := h
        have hu' : u = ((e.symm b').1 + step (e.symm b').2, true) := hg.bijective.1 hgu
        exact Or.inr (hu' ▸ hu)
    · rcases hb' with h | h
      · rw [← h2, Finset.mem_map] at h
        obtain ⟨u, hu, hgu⟩ := h
        have hu' : u = ((e.symm b').1 + step (e.symm b').2, true) := hg.bijective.1 hgu
        exact Or.inr (hu' ▸ hu)
      · rw [← h1, Finset.mem_map] at h
        obtain ⟨u, hu, hgu⟩ := h
        have hu' : u = ((e.symm b').1, false) := hg.bijective.1 hgu
        exact Or.inl (hu' ▸ hu)
  rw [commutatorH_ofLocal Δ X M Finset.Subset.rfl, hrel, commutatorH_ofLocal Δ _ _ hsub, ← hrel,
    Finset.sum_map, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [map_sub, map_mul, relabel_bondAt hg Δ b]
  rfl

theorem relabel_conjugate {g : Site → Site} (hg : Function.Injective g) (A : LocalAlgebra) :
    relabel g (LocalAlgebra.conjugate A) = LocalAlgebra.conjugate (relabel g A) := by
  refine spinAt_induction
    (p := fun A => relabel g (LocalAlgebra.conjugate A) = LocalAlgebra.conjugate (relabel g A))
    ?_ ?_ ?_ ?_ A
  · intro a u
    rw [LocalAlgebra.conjugate_spinAt, map_smul, relabel_spinAt hg, LocalAlgebra.conjugate_spinAt]
  · intro c
    simp only [Algebra.algebraMap_eq_smul_one, LocalAlgebra.conjugate_smul, map_smul, map_one]
  · intro B C hB hC
    simp only [map_add, hB, hC]
  · intro B C hB hC
    simp only [map_mul, hB, hC]

private lemma laplacian_eq (h : Site → ℝ) (u : Site) :
    laplacian h u = 3 * h u - ∑ α : Fin 3, h (neighbor u α) := by
  unfold laplacian neighbor
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  cases u.2 <;> rfl

private lemma finite_support_laplacian {h : Site → ℝ} (hh : h.support.Finite) :
    (Function.support (laplacian h)).Finite := by
  refine (hh.union (Set.finite_iUnion fun α : Fin 3 => hh.image (fun v => neighbor v α))).subset ?_
  intro u hu
  rw [Function.mem_support, laplacian_eq] at hu
  by_cases h0 : h u ≠ 0
  · exact Or.inl h0
  · push_neg at h0
    by_contra hnone
    apply hu
    have hall : ∀ α : Fin 3, h (neighbor u α) = 0 := by
      intro α
      by_contra hα
      exact hnone (Or.inr (Set.mem_iUnion.mpr ⟨α, neighbor u α, hα, neighbor_involutive α u⟩))
    simp [h0, hall]

private lemma sublatticeSign_xor (s b : Bool) :
    sublatticeSign (xor s b) = sublatticeSign s * sublatticeSign b := by
  cases s <;> cases b <;> norm_num [sublatticeSign]

/-- The observable `(τ, K h)` goes to the observable of the transported field, up to the sign by
which the symmetry changes the staggering; the energy `(h, K h)` of the field stays the same. -/
theorem relabel_fieldObservable {g : Site → Site} (hg : IsLatticeSymmetry g) (a : Comp)
    {h : Site → ℝ} (hh : h.support.Finite) :
    ∃ h' : Site → ℝ, h'.support.Finite ∧ relabel g (fieldObservable a h) = fieldObservable a h' ∧
      fieldEnergy h' = fieldEnergy h := by
  let e : Site ≃ Site := Equiv.ofBijective g hg.bijective
  obtain ⟨s, hs⟩ := hg.sublattice
  let ε : ℝ := sublatticeSign s
  let h' : Site → ℝ := fun v => ε * h (e.symm v)
  have hε_sq : ε * ε = 1 := by
    cases s <;> norm_num [ε, sublatticeSign]
  have hgu : ∀ u, h' (g u) = ε * h u := fun u => by
    change ε * h (e.symm (e u)) = ε * h u
    rw [e.symm_apply_apply]
  have hlap : ∀ u, laplacian h' (g u) = ε * laplacian h u := by
    intro u
    rw [laplacian_eq, laplacian_eq]
    have hsum : (∑ α : Fin 3, h' (neighbor (g u) α)) = ∑ α : Fin 3, ε * h (neighbor u α) := by
      rw [← Equiv.sum_comp (dirEquiv hg u)]
      refine Finset.sum_congr rfl fun α _ => ?_
      change h' (neighbor (g u) (dirMap hg u α)) = ε * h (neighbor u α)
      rw [← dirMap_spec hg u α, hgu]
    rw [hgu, hsum, ← Finset.mul_sum]
    ring
  have hstag : ∀ u, relabel g (staggeredAt a u) = (ε : ℂ) • staggeredAt a (g u) := by
    intro u
    unfold staggeredAt
    rw [map_smul, relabel_spinAt hg.bijective.1, hs u, sublatticeSign_xor, smul_smul]
    congr 1
    have hεC : (ε : ℂ) * (ε : ℂ) = 1 := by exact_mod_cast hε_sq
    push_cast
    change (sublatticeSign u.2 : ℂ) = (ε : ℂ) * ((ε : ℂ) * (sublatticeSign u.2 : ℂ))
    rw [← mul_assoc, hεC, one_mul]
  refine ⟨h', ?_, ?_, ?_⟩
  · refine (hh.image e).subset ?_
    intro v hv
    refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
    simp only [Function.mem_support] at hv ⊢
    intro h0
    exact hv (by simp [h', h0])
  · let S : Finset Site := (finite_support_laplacian hh).toFinset
    have hobs : fieldObservable a h = ∑ u ∈ S, (laplacian h u : ℂ) • staggeredAt a u := by
      unfold fieldObservable
      rw [finsum_eq_sum_of_support_subset]
      intro u hu
      simp only [Function.mem_support] at hu
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support, S]
      intro h0
      exact hu (by simp [h0])
    have hobs' : fieldObservable a h' =
        ∑ v ∈ S.map e.toEmbedding, (laplacian h' v : ℂ) • staggeredAt a v := by
      unfold fieldObservable
      rw [finsum_eq_sum_of_support_subset]
      intro v hv
      simp only [Function.mem_support] at hv
      rw [Finset.mem_coe, Finset.mem_map]
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      simp only [Set.Finite.mem_toFinset, Function.mem_support, S]
      intro h0
      apply hv
      have hlv : laplacian h' v = 0 := by
        have := hlap (e.symm v)
        have hge : g (e.symm v) = v := e.apply_symm_apply v
        rw [hge, h0, mul_zero] at this
        exact this
      simp [hlv]
    rw [hobs, hobs', map_sum, Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ => ?_
    change relabel g ((laplacian h u : ℂ) • staggeredAt a u) =
      (laplacian h' (g u) : ℂ) • staggeredAt a (g u)
    rw [map_smul, hstag u, smul_smul, hlap u]
    push_cast
    rw [mul_comm]
  · let eb : (Cell × Fin 3) ≃ (Cell × Fin 3) := bondEquiv hg
    have hbond_sq : ∀ b : Cell × Fin 3,
        (h' ((eb b).1, false) - h' ((eb b).1 + step (eb b).2, true)) ^ 2 =
          (h (b.1, false) - h (b.1 + step b.2, true)) ^ 2 := by
      intro b
      have hspec := bondImg_spec hg b
      change (g (b.1, false) = ((eb b).1, false) ∧
          g (b.1 + step b.2, true) = ((eb b).1 + step (eb b).2, true)) ∨
        (g (b.1, false) = ((eb b).1 + step (eb b).2, true) ∧
          g (b.1 + step b.2, true) = ((eb b).1, false)) at hspec
      rcases hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2, hgu, hgu]
        calc (ε * h (b.1, false) - ε * h (b.1 + step b.2, true)) ^ 2
            = (ε * ε) * (h (b.1, false) - h (b.1 + step b.2, true)) ^ 2 := by ring
          _ = (h (b.1, false) - h (b.1 + step b.2, true)) ^ 2 := by rw [hε_sq, one_mul]
      · rw [← h1, ← h2, hgu, hgu]
        calc (ε * h (b.1 + step b.2, true) - ε * h (b.1, false)) ^ 2
            = (ε * ε) * (h (b.1, false) - h (b.1 + step b.2, true)) ^ 2 := by ring
          _ = (h (b.1, false) - h (b.1 + step b.2, true)) ^ 2 := by rw [hε_sq, one_mul]
    let B : Finset (Cell × Fin 3) := bondsMeeting hh.toFinset
    have hen : fieldEnergy h = ∑ b ∈ B, (h (b.1, false) - h (b.1 + step b.2, true)) ^ 2 := by
      unfold fieldEnergy
      rw [finsum_eq_sum_of_support_subset]
      intro b hb
      simp only [Function.mem_support] at hb
      simp only [Finset.mem_coe, B, mem_bondsMeeting, Set.Finite.mem_toFinset, Function.mem_support]
      by_contra h0
      push_neg at h0
      exact hb (by simp [h0.1, h0.2])
    have hen' : fieldEnergy h' =
        ∑ b ∈ B.map eb.toEmbedding, (h' (b.1, false) - h' (b.1 + step b.2, true)) ^ 2 := by
      unfold fieldEnergy
      rw [finsum_eq_sum_of_support_subset]
      intro b' hb'
      simp only [Function.mem_support] at hb'
      rw [Finset.mem_coe, Finset.mem_map]
      refine ⟨eb.symm b', ?_, eb.apply_symm_apply b'⟩
      simp only [B, mem_bondsMeeting, Set.Finite.mem_toFinset, Function.mem_support]
      by_contra h0
      push_neg at h0
      have hterm := hbond_sq (eb.symm b')
      have heq : eb (eb.symm b') = b' := eb.apply_symm_apply b'
      rw [heq] at hterm
      exact hb' (by rw [hterm, h0.1, h0.2]; ring)
    rw [hen', hen, Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact hbond_sq b

private def qPhase : Bool → ℂ
  | false => 1
  | true => -Complex.I

private lemma star_qPhase_mul (b : Bool) : star (qPhase b) * qPhase b = 1 := by
  cases b <;> simp [qPhase, Complex.star_def]

private def qWeight {V : Type*} [Fintype V] (s : V → Bool) : ℂ :=
  ∏ u : V, qPhase (s u)

private lemma star_qWeight_mul {V : Type*} [Fintype V] (s : V → Bool) :
    star (qWeight s) * qWeight s = 1 := by
  unfold qWeight
  rw [Complex.star_def, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun u _ => ?_
  rw [← Complex.star_def]
  exact star_qPhase_mul (s u)

private lemma qWeight_mul_star {V : Type*} [Fintype V] (s : V → Bool) :
    qWeight s * star (qWeight s) = 1 := by
  rw [mul_comm, star_qWeight_mul]

private lemma qWeight_unit (s : Unit → Bool) : qWeight s = qPhase (s ()) := by
  unfold qWeight
  have hu : (Finset.univ : Finset Unit) = {()} := by
    ext ⟨⟩
    simp
  rw [hu, Finset.prod_singleton]

private def qConj {V : Type*} [Fintype V] (A : Op V) : Op V :=
  fun s t => star (qWeight s) * A s t * qWeight t

private def qConjHom (X : Finset Site) : Op X →⋆ₐ[ℂ] Op X where
  toFun := qConj
  map_one' := by
    ext s t
    simp only [qConj, Matrix.one_apply]
    split_ifs with h
    · subst h
      rw [mul_one, star_qWeight_mul]
    · simp
  map_mul' A B := by
    ext s t
    simp only [qConj, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    calc star (qWeight s) * (A s r * B r t) * qWeight t
        = star (qWeight s) * A s r * (1 : ℂ) * B r t * qWeight t := by ring
      _ = star (qWeight s) * A s r * (qWeight r * star (qWeight r)) * B r t * qWeight t := by
            rw [qWeight_mul_star]
      _ = star (qWeight s) * A s r * qWeight r * (star (qWeight r) * B r t * qWeight t) := by ring
  map_zero' := by
    ext s t
    simp [qConj]
  map_add' A B := by
    ext s t
    simp only [qConj, Matrix.add_apply]
    ring
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext s t
    simp only [qConj, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with h
    · subst h
      calc star (qWeight s) * (c * 1) * qWeight s
          = c * (star (qWeight s) * qWeight s) := by ring
        _ = c * 1 := by rw [star_qWeight_mul]
    · simp
  map_star' A := by
    ext s t
    change star (qWeight s) * (Aᴴ) s t * qWeight t = ((qConj A)ᴴ) s t
    simp only [qConj, Matrix.conjTranspose_apply, star_mul, star_star]
    ring

private lemma qConj_embed {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    {f : W → V} (hf : Function.Injective f) (A : Op W) :
    qConj (embed f A) = embed f (qConj A) := by
  ext s t
  by_cases h : ∀ v, v ∉ Set.range f → s v = t v
  · rw [qConj, embed_apply_of f A h, embed_apply_of f (qConj A) h, qConj]
    have hprod : star (qWeight s) * qWeight t = star (qWeight (s ∘ f)) * qWeight (t ∘ f) := by
      unfold qWeight
      rw [Complex.star_def, map_prod, ← Finset.prod_mul_distrib,
        map_prod, ← Finset.prod_mul_distrib]
      have hsub : (Finset.univ.image f : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_subset hsub]
      · rw [Finset.prod_image (fun x _ y _ hxy => hf hxy)]
        rfl
      · intro v _ hv
        have hnot : v ∉ Set.range f := by
          rintro ⟨w, rfl⟩
          exact hv (Finset.mem_image_of_mem f (Finset.mem_univ w))
        rw [h v hnot, ← Complex.star_def]
        exact star_qPhase_mul (t v)
    calc star (qWeight s) * A (s ∘ f) (t ∘ f) * qWeight t
        = (star (qWeight s) * qWeight t) * A (s ∘ f) (t ∘ f) := by ring
      _ = (star (qWeight (s ∘ f)) * qWeight (t ∘ f)) * A (s ∘ f) (t ∘ f) := by rw [hprod]
      _ = star (qWeight (s ∘ f)) * A (s ∘ f) (t ∘ f) * qWeight (t ∘ f) := by ring
  · rw [qConj, embed_apply_of_not f A h, embed_apply_of_not f (qConj A) h]
    simp

private lemma qConj_spin_X {V : Type*} [Fintype V] [DecidableEq V] (u : V) :
    qConj (spin .X u) = spin .Y u := by
  rw [spin_eq_embed_oneSite .X, spin_eq_embed_oneSite .Y,
    qConj_embed (f := fun _ : Unit => u) (fun _ _ _ => rfl)]
  congr 1
  ext s t
  simp only [qConj, qWeight_unit, oneSite_apply]
  cases s () <;> cases t () <;> simp [qPhase, spinMatrix, Complex.star_def] <;> ring

private lemma qConj_spin_Y {V : Type*} [Fintype V] [DecidableEq V] (u : V) :
    qConj (spin .Y u) = -spin .X u := by
  have hneg : ∀ A : Op Unit, embed (fun _ : Unit => u) (-A) = -embed (fun _ : Unit => u) A := by
    intro A
    have h := embed_smul (fun _ : Unit => u) (-1 : ℂ) A
    simpa using h
  rw [spin_eq_embed_oneSite .Y, spin_eq_embed_oneSite .X,
    qConj_embed (f := fun _ : Unit => u) (fun _ _ _ => rfl), ← hneg]
  congr 1
  ext s t
  simp only [qConj, qWeight_unit, oneSite_apply, Matrix.neg_apply]
  cases s () <;> cases t () <;>
    simp [qPhase, spinMatrix, Complex.star_def] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

private lemma qConj_spin_Z {V : Type*} [Fintype V] [DecidableEq V] (u : V) :
    qConj (spin .Z u) = spin .Z u := by
  rw [spin_eq_embed_oneSite .Z,
    qConj_embed (f := fun _ : Unit => u) (fun _ _ _ => rfl)]
  congr 1
  ext s t
  simp only [qConj, qWeight_unit, oneSite_apply]
  cases s () <;> cases t () <;>
    simp [qPhase, spinMatrix, Complex.star_def] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

private def qTurnHom : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra where
  __ := DirectLimit.Algebra.lift (fun X : Finset Site => Op X) (fun _ _ h => inclusion h)
    LocalAlgebra (fun X => ((ofLocal X).comp (qConjHom X)).toAlgHom)
    (fun X Y h M => by
      change ofLocal Y (qConj (inclusion h M)) = ofLocal X (qConj M)
      have hq : qConj (inclusion h M) = inclusion h (qConj M) :=
        qConj_embed (includeSites h).injective M
      rw [hq, ofLocal_inclusion h])
  map_star' A := by
    obtain ⟨X, M, rfl⟩ := exists_ofLocal A
    exact map_star ((ofLocal X).comp (qConjHom X)) M

private lemma qTurnHom_ofLocal (X : Finset Site) (M : Op X) :
    qTurnHom (ofLocal X M) = ofLocal X (qConj M) := rfl

/-- The rotation of all spins by a quarter turn about the third axis. -/
theorem exists_quarterTurn :
    ∃ T : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra, ∀ u, T (spinAt .X u) = spinAt .Y u ∧
      T (spinAt .Y u) = -spinAt .X u ∧ T (spinAt .Z u) = spinAt .Z u := by
  refine ⟨qTurnHom, fun u => ⟨?_, ?_, ?_⟩⟩
  · simp only [spinAt, qTurnHom_ofLocal, qConj_spin_X]
  · simp only [spinAt, qTurnHom_ofLocal, qConj_spin_Y, map_neg]
  · simp only [spinAt, qTurnHom_ofLocal, qConj_spin_Z]

/-- The rotation of all spins by a quarter turn about the third axis. -/
def quarterTurn : LocalAlgebra →⋆ₐ[ℂ] LocalAlgebra := exists_quarterTurn.choose

end HoneycombXXZ
