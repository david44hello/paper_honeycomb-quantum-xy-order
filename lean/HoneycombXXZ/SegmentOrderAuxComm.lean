-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.SegmentOrderAuxShell

/-!
# The commutators of the certificate have expectation zero

The matrix `generatorMatrix n` acts on the hexagon only, and all bonds of the lattice that meet the
hexagon are bonds of the cluster. So the commutator with the Hamiltonian of the cluster is the
commutator with the infinite Hamiltonian, and a stationary state vanishes on it.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

/-! ## The generators act on the hexagon -/

/-- The sites of the hexagon in the cluster. -/
def ringPlace : Fin 6 ↪ Fin 12 := ⟨ring, by decide⟩

theorem clusterPerm_ring : ∀ g j, ∃ j', clusterPerm g (ring j) = ring j' := by decide

/-- The orbit relation depends only on the configurations on the hexagon. -/
theorem InOrbit.congr {p : ℕ × ℕ} {s t s' t' : ClusterConf} (hs : ∀ j, s (ring j) = s' (ring j))
    (ht : ∀ j, t (ring j) = t' (ring j)) (h : InOrbit p s t) : InOrbit p s' t' := by
  obtain ⟨g, f, hgf⟩ := h
  refine ⟨g, f, fun j => ?_⟩
  obtain ⟨j', hj'⟩ := clusterPerm_ring g j
  have h1 := hgf j
  rw [hj'] at h1 ⊢
  rw [← hs, ← ht]
  exact h1

/-- A configuration of the hexagon, with empty outer sites. -/
def ringExtend (s : Fin 6 → Bool) : ClusterConf := Function.extend ring s fun _ => false

theorem ringExtend_ring (s : Fin 6 → Bool) (j : Fin 6) : ringExtend s (ring j) = s j :=
  ringPlace.injective.extend_apply s _ j

theorem ringExtend_outer (s : Fin 6 → Bool) {i : Fin 12} (hi : ∀ j, i ≠ ring j) :
    ringExtend s i = false :=
  Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi j hj.symm

/-- The generator as an operator on the hexagon. -/
def ringGenerator (n : Fin 30) : Op (Fin 6) := fun s t =>
  ((generatorMatrix n (ringExtend s) (ringExtend t) : ℤ) : ℂ)

/-- The generator is the operator on the hexagon times the identity on the outer sites. -/
theorem generator_eq_embed (n : Fin 30) :
    (generatorMatrix n).map (Int.cast : ℤ → ℂ) = embed ringPlace (ringGenerator n) := by
  ext s t
  have hrange : ∀ i, (∀ j, i ≠ ring j) ↔ i ∉ Set.range ringPlace := fun i =>
    ⟨fun h ⟨j, hj⟩ => h j hj.symm, fun h j hj => h ⟨j, hj.symm⟩⟩
  by_cases h : ∀ i, (∀ j, i ≠ ring j) → s i = t i
  · have h1 : ∀ v, v ∉ Set.range ringPlace → s v = t v := fun v hv => h v ((hrange v).mpr hv)
    have h2 : ∀ i, (∀ j, i ≠ ring j) →
        ringExtend (s ∘ ringPlace) i = ringExtend (t ∘ ringPlace) i := fun i hi => by
      rw [ringExtend_outer _ hi, ringExtend_outer _ hi]
    have hs : ∀ j, s (ring j) = ringExtend (s ∘ ringPlace) (ring j) := fun j =>
      (ringExtend_ring (s ∘ ringPlace) j).symm
    have ht : ∀ j, t (ring j) = ringExtend (t ∘ ringPlace) (ring j) := fun j =>
      (ringExtend_ring (t ∘ ringPlace) j).symm
    have e1 : InOrbit (generator n) s t ↔ InOrbit (generator n)
        (ringExtend (s ∘ ringPlace)) (ringExtend (t ∘ ringPlace)) :=
      ⟨fun h => h.congr hs ht, fun h => h.congr (fun j => (hs j).symm) fun j => (ht j).symm⟩
    have e2 : InOrbit (generator n) t s ↔ InOrbit (generator n)
        (ringExtend (t ∘ ringPlace)) (ringExtend (s ∘ ringPlace)) :=
      ⟨fun h => h.congr ht hs, fun h => h.congr (fun j => (ht j).symm) fun j => (hs j).symm⟩
    rw [embed_apply_of _ _ h1, map_apply, ringGenerator, generatorMatrix, generatorMatrix,
      ite_eq_left h, ite_eq_left h2]
    simp only [e1, e2]
  · have h1 : ¬ ∀ v, v ∉ Set.range ringPlace → s v = t v := fun h' =>
      h fun i hi => h' i ((hrange i).mp hi)
    rw [embed_apply_of_not _ _ h1, map_apply, generatorMatrix, ite_eq_right h, Int.cast_zero]

/-! ## The bonds of the cluster in the lattice -/

/-- The bond of the lattice that belongs to a bond of the cluster. -/
def latticeBond (p : Fin 12 × Fin 12) : Cell × Fin 3 :=
  let u : Cell := if (clusterSite p.1).2 then (clusterSite p.2).1 else (clusterSite p.1).1
  let v : Cell := if (clusterSite p.1).2 then (clusterSite p.1).1 else (clusterSite p.2).1
  (u, if v = u + step 0 then 0 else if v = u + step 1 then 1 else 2)

theorem latticeBond_spec : ∀ p ∈ clusterBonds,
    (clusterSite p.1 = ((latticeBond p).1, false) ∧
      clusterSite p.2 = ((latticeBond p).1 + step (latticeBond p).2, true)) ∨
    (clusterSite p.2 = ((latticeBond p).1, false) ∧
      clusterSite p.1 = ((latticeBond p).1 + step (latticeBond p).2, true)) := by
  decide +kernel

theorem latticeBond_nodup : (clusterBonds.map latticeBond).Nodup := by decide +kernel

/-- All bonds that meet the hexagon are bonds of the cluster. -/
theorem bondsMeeting_ring : ∀ b ∈ bondsMeeting (siteRange (ringPlace.trans clusterPlace)),
    b ∈ clusterBonds.map latticeBond := by
  decide +kernel

/-- The bond term of the cluster is the bond term of the lattice. -/
theorem siteHom_bondTerm (Δ : ℝ) {p : Fin 12 × Fin 12} (hp : p ∈ clusterBonds) :
    siteHom clusterPlace (bondTerm Δ p.1 p.2) = bondAt Δ (latticeBond p) := by
  have hcoe : ∀ i, clusterPlace i = clusterSite i := fun _ => rfl
  simp only [bondTerm, bondAt, map_add, map_mul, map_smul, siteHom_spin, hcoe]
  rcases latticeBond_spec p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    have hne : ((latticeBond p).1 + step (latticeBond p).2, true) ≠ ((latticeBond p).1, false) := by
      intro h
      exact Bool.noConfusion (congrArg Prod.snd h)
    rw [spinAt_commute .X .X hne, spinAt_commute .Y .Y hne, spinAt_commute .Z .Z hne]

theorem list_commutator {ι R : Type*} [Ring R] (l : List ι) (f : ι → R) (G : R) :
    (l.map fun i => f i * G - G * f i).sum = (l.map f).sum * G - G * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    noncomm_ring

/-- The commutator of the infinite Hamiltonian with an operator of the hexagon. -/
theorem commutatorH_ring (Δ : ℝ) (B : Op (Fin 6)) :
    commutatorH Δ (siteHom clusterPlace (embed ringPlace B))
      = siteHom clusterPlace ((clusterBonds.map fun p => bondTerm Δ p.1 p.2).sum
          * embed ringPlace B
        - embed ringPlace B * (clusterBonds.map fun p => bondTerm Δ p.1 p.2).sum) := by
  have h1 : bondsMeeting (siteRange (ringPlace.trans clusterPlace))
      ⊆ (clusterBonds.map latticeBond).toFinset := fun b hb =>
    List.mem_toFinset.mpr (bondsMeeting_ring b hb)
  have h2 : siteHom clusterPlace (clusterBonds.map fun p => bondTerm Δ p.1 p.2).sum
      = (clusterBonds.map fun p => bondAt Δ (latticeBond p)).sum := by
    rw [map_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun p hp => siteHom_bondTerm Δ hp)
  rw [map_sub, map_mul, map_mul, h2, siteHom_embed, ← list_commutator]
  conv_lhs => rw [siteHom_eq_ofLocal, commutatorH_ofLocal Δ _ _ h1, ← siteHom_eq_ofLocal]
  rw [List.sum_toFinset _ latticeBond_nodup, List.map_map]
  rfl

/-! ## The value of the commutators -/

theorem stationaryMatrix_map (n : Fin 30) (part : Bool) :
    (stationaryMatrix n part).map (Int.cast : ℤ → ℂ)
      = (if part then parityMatrix else hopMatrix).map (Int.cast : ℤ → ℂ)
          * (generatorMatrix n).map (Int.cast : ℤ → ℂ)
        - (generatorMatrix n).map (Int.cast : ℤ → ℂ)
          * (if part then parityMatrix else hopMatrix).map (Int.cast : ℤ → ℂ) := by
  have hmul : ∀ A B : Matrix ClusterConf ClusterConf ℤ,
      (A * B).map (Int.cast : ℤ → ℂ) = A.map (Int.cast : ℤ → ℂ) * B.map (Int.cast : ℤ → ℂ) :=
    fun A B => Matrix.map_mul (f := Int.castRingHom ℂ)
  rw [stationaryMatrix, ← hmul, ← hmul]
  ext s t
  simp

/-- The commutator of the certificate is four times the commutator with the bonds of the cluster. -/
theorem stationary_complex (n : Fin 30) (Δ : ℝ) :
    ((stationaryMatrix n false).map (Int.cast : ℤ → ℝ)
        + Δ • (stationaryMatrix n true).map (Int.cast : ℤ → ℝ)).map (Complex.ofReal : ℝ → ℂ)
      = (4 : ℂ) • ((clusterBonds.map fun p => bondTerm Δ p.1 p.2).sum
          * embed ringPlace (ringGenerator n)
        - embed ringPlace (ringGenerator n)
          * (clusterBonds.map fun p => bondTerm Δ p.1 p.2).sum) := by
  have h1 : ((stationaryMatrix n false).map (Int.cast : ℤ → ℝ)
        + Δ • (stationaryMatrix n true).map (Int.cast : ℤ → ℝ)).map (Complex.ofReal : ℝ → ℂ)
      = (stationaryMatrix n false).map (Int.cast : ℤ → ℂ)
        + (Δ : ℂ) • (stationaryMatrix n true).map (Int.cast : ℤ → ℂ) := by
    ext s t; simp
  rw [h1, stationaryMatrix_map, stationaryMatrix_map, generator_eq_embed, smul_sub (4 : ℂ),
    ← smul_mul_assoc, ← mul_smul_comm, ← hamiltonian_eq]
  simp only [ite_true, Bool.false_eq_true, ite_false, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, smul_sub]
  abel

/-- **Commutators.** The sum of the commutators has the value zero. -/
theorem IsSymmetricState.clusterValue_stationarySum {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsSymmetricState Δ a ω) (r : SegmentRecord) :
    clusterValue ω (r.stationarySum Δ) = 0 := by
  rw [SegmentRecord.stationarySum, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  have h : clusterValue ω ((stationaryMatrix n false).map (Int.cast : ℤ → ℝ)
        + Δ • (stationaryMatrix n true).map (Int.cast : ℤ → ℝ)) = 0 := by
    rw [clusterValue_apply, stationary_complex, map_smul, ← commutatorH_ring, map_smul,
      hω.stationary, smul_zero, Complex.zero_re]
  rw [map_smul, h, smul_zero]

end HoneycombXXZ
