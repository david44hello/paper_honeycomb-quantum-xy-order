-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.BondReflection
public import HoneycombXXZ.Strips
public import HoneycombXXZ.TorusEnergy
public import HoneycombXXZ.StripInequalityAux
public import HoneycombXY.GaussianDomination

/-!
# The strip inequality for the bond direction `0`
-/

@[expose] public section

open scoped Matrix
open Filter Topology HoneycombXY

noncomputable section

namespace HoneycombXXZ

/-- The ground-state energy of `H_Δ(h)` on the diamond domain with `2 n` strips, for a field `h`
that is periodic on it (the field is read off at representatives). -/
def diamondEnergy (Δ : ℝ) (a : Comp) (n : ℕ) (hn : 0 < n) (h : Site → ℝ) : ℝ :=
  groundEnergy (torusHamiltonian (QuotientAddGroup.mk' (diamondDomain n hn).periods) Δ a
    fun u => h (Quotient.out u.1, u.2))

/-- Reflection positivity at the mirror line between the strips `k - 1` and `k` and the antipodal
one, for fields given by words. -/
theorem diamondEnergy_reflect_le {Δ : ℝ} (hΔ : 0 ≤ Δ) (a : Comp) {n : ℕ} (hn : 0 < n)
    {h : Site → ℝ} (hh : (diamondDomain n hn).IsPeriodic h) (w : Fin (2 * n) → Fin (2 * n))
    (k : Fin (2 * n)) :
    diamondEnergy Δ a n hn (wordField n hn h (leftReflectAt hn k w))
        + diamondEnergy Δ a n hn (wordField n hn h (rightReflectAt hn k w))
      ≤ 2 * diamondEnergy Δ a n hn (wordField n hn h w) := by
  have key := (diamondBonds hn (k : ℕ)).groundEnergy_reflect_le hΔ a
    (descend (diamondDomain n hn) (wordField n hn h w))
  rw [← descend_leftReflectAt hn hh, ← descend_rightReflectAt hn hh, diamondBonds_hamiltonian,
    diamondBonds_hamiltonian, diamondBonds_hamiltonian] at key
  exact key

/-- The strip inequality on the diamond domain. -/
theorem sum_diamondEnergy_stripField_le {Δ : ℝ} (hΔ : 0 ≤ Δ) (a : Comp) {n : ℕ} (hn : 0 < n)
    {h : Site → ℝ} (hh : (diamondDomain n hn).IsPeriodic h) :
    ∑ s : Fin (2 * n), diamondEnergy Δ a n hn (stripField h (s : ℕ))
      ≤ 2 * n * diamondEnergy Δ a n hn h := by
  have key := thm_2_2_cyclic_strip_ineq_proof hn
    (fun w => -diamondEnergy Δ a n hn (wordField n hn h w))
    (fun w k => by
      have := diamondEnergy_reflect_le hΔ a hn hh w k
      linarith) id
  have hpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  rw [le_div_iff₀ hpos, wordField_id hn hh, Finset.sum_neg_distrib] at key
  simp only [id, wordField_const] at key
  push_cast at key
  linarith

/-- The energy of the diamond domain is the bulk energy up to a boundary term. -/
theorem abs_diamondEnergy_sub_le {Δ : ℝ} {a : Comp} {n : ℕ} (hn : 0 < n) {f : Site → ℝ}
    (hf : (diamondDomain n hn).IsPeriodic f) {M : ℝ} (hM0 : 0 ≤ M) (hM : BondBounded f M) {e : ℝ}
    (he : IsEnergyDensity Δ a f e) :
    |diamondEnergy Δ a n hn f - 4 * (n : ℝ) ^ 2 * e| ≤ 48 * bondBound Δ a M * n := by
  have h0 : (fun u => descend (diamondDomain n hn) f ((diamondDomain n hn).proj u)) = f := by
    funext ⟨c, s⟩
    exact descend_mk _ hf c s
  have h1 := abs_torusEnergy_sub_openEnergy_le (Δ := Δ) (a := a) (diamondDomain n hn)
    (descend (diamondDomain n hn) f) (M := M) (by rw [h0]; exact hM)
  rw [h0] at h1
  have h2 := abs_energyDensity_sub_openEnergy_le hM he (diamondDomain n hn) hf
  have hB : 0 ≤ bondBound Δ a M := by unfold bondBound; positivity
  have h3 : ((leavingBonds (diamondDomain n hn).cells).card : ℝ) ≤ 24 * n := by
    exact_mod_cast card_leavingBonds_diamondDomain_le n hn
  have h4 := mul_le_mul_of_nonneg_left h3 hB
  rw [card_diamondDomain] at h2
  push_cast at h2
  change |diamondEnergy Δ a n hn f - _| ≤ _ at h1
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The energy per site of growing diamond domains converges to the bulk energy density. -/
theorem tendsto_diamondEnergy {Δ : ℝ} {a : Comp} {f : Site → ℝ} (hf : IsPeriodicField f) {e : ℝ}
    (he : IsEnergyDensity Δ a f e) {P : ℕ} (hP : 0 < P)
    (hD : ∀ m : ℕ, (diamondDomain (P * (m + 1)) (Nat.mul_pos hP m.succ_pos)).IsPeriodic f) :
    Tendsto (fun m : ℕ => diamondEnergy Δ a (P * (m + 1)) (Nat.mul_pos hP m.succ_pos) f
      / (4 * ((P * (m + 1) : ℕ) : ℝ) ^ 2)) atTop (𝓝 e) := by
  obtain ⟨M, hM0, hM⟩ := hf.exists_bondBounded
  have hB : 0 ≤ bondBound Δ a M := by unfold bondBound; positivity
  have hlim : Tendsto (fun m : ℕ => 12 * bondBound Δ a M * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (12 * bondBound Δ a M)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) ?_ hlim)
  intro m
  have h1 := abs_diamondEnergy_sub_le (Nat.mul_pos hP m.succ_pos) (hD m) hM0 hM he
  set E := diamondEnergy Δ a (P * (m + 1)) (Nat.mul_pos hP m.succ_pos) f
  have hle : ((m : ℝ) + 1) ≤ ((P * (m + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left (m + 1) hP
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  generalize ((P * (m + 1) : ℕ) : ℝ) = N at h1 hle ⊢
  have hN : 0 < N := hm.trans_le hle
  have h2 : E / (4 * N ^ 2) - e = (E - 4 * N ^ 2 * e) / (4 * N ^ 2) := by field_simp
  rw [Real.norm_eq_abs, h2, abs_div, abs_of_pos (by positivity : 0 < 4 * N ^ 2),
    div_le_iff₀ (by positivity)]
  refine h1.trans ?_
  have h3 : N ≤ 1 / ((m : ℝ) + 1) * N ^ 2 := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hm]
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 48 * bondBound Δ a M)
  linarith

/-- The sum of a periodic sequence over several periods. -/
theorem sum_range_mul_period {N : ℕ} {g : ℕ → ℝ} (hg : ∀ i, g (N + i) = g i) (m : ℕ) :
    ∑ i ∈ Finset.range (N * m), g i = m * ∑ i ∈ Finset.range N, g i := by
  have hg' : ∀ m i, g (N * m + i) = g i := by
    intro m i
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, add_right_comm, add_comm, hg, ih]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_congr rfl fun i _ => hg' m i]
    push_cast; ring

/-- The strip inequality for the bulk energy densities. -/
theorem sum_energyDensity_stripField_le {Δ : ℝ} (hΔ : 0 ≤ Δ) (a : Comp) {P : ℕ} (hP : 0 < P)
    {h : Site → ℝ} (hh : ∀ (c d : Cell) (s : Bool), h (c + (P : ℤ) • d, s) = h (c, s))
    {e : ℝ} (he : IsEnergyDensity Δ a h e) {e' : Fin (2 * P) → ℝ}
    (he' : ∀ s : Fin (2 * P), IsEnergyDensity Δ a (stripField h (s : ℕ)) (e' s)) :
    ∑ s, e' s ≤ 2 * P * e := by
  have hhP : IsPeriodicField h := ⟨P, hP, hh⟩
  have hper : ∀ m : ℕ, (diamondDomain (P * (m + 1)) (Nat.mul_pos hP m.succ_pos)).IsPeriodic h :=
    fun m => isPeriodic_diamondDomain _ (Dvd.intro _ rfl) hh
  -- the limits of both sides along the diamond domains with `2 P (m + 1)` strips
  have hlim := tendsto_diamondEnergy hhP he hP hper
  have hlim' : ∀ s : Fin (2 * P), Tendsto (fun m : ℕ =>
      diamondEnergy Δ a (P * (m + 1)) (Nat.mul_pos hP m.succ_pos) (stripField h (s : ℕ))
        / (4 * ((P * (m + 1) : ℕ) : ℝ) ^ 2)) atTop (𝓝 (e' s)) := by
    intro s
    refine tendsto_diamondEnergy (isPeriodicField_stripField hhP _) (he' s) hP fun m => ?_
    have hs : (s : ℕ) < 2 * (P * (m + 1)) :=
      s.isLt.trans_le (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right P m.succ_pos))
    exact isPeriodic_wordField (Nat.mul_pos hP m.succ_pos) (hper m) fun _ => ⟨s, hs⟩
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum Finset.univ fun s _ => hlim' s)
    (hlim.const_mul (2 * (P : ℝ))) fun m => ?_
  -- the strips repeat `m + 1` times
  have key := sum_diamondEnergy_stripField_le hΔ a (Nat.mul_pos hP m.succ_pos) (hper m)
  set E : (Site → ℝ) → ℝ := diamondEnergy Δ a (P * (m + 1)) (Nat.mul_pos hP m.succ_pos)
  have hsum : ∑ s : Fin (2 * (P * (m + 1))), E (stripField h (s : ℕ))
      = ((m : ℝ) + 1) * ∑ s : Fin (2 * P), E (stripField h (s : ℕ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun s : ℕ => E (stripField h (s : ℕ))) (2 * (P * (m + 1))),
      Fin.sum_univ_eq_sum_range (fun s : ℕ => E (stripField h (s : ℕ))) (2 * P), ← mul_assoc,
      sum_range_mul_period]
    · push_cast; rfl
    · intro i
      congr 1
      rw [← stripField_add_period hh (i : ℤ)]
      congr 1
      push_cast; ring
  rw [hsum] at key
  push_cast at key
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have key2 : ∑ s : Fin (2 * P), E (stripField h (s : ℕ)) ≤ 2 * P * E h := by
    refine le_of_mul_le_mul_left ?_ hm
    linarith
  rw [← Finset.sum_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right key2 (by positivity)

end HoneycombXXZ
