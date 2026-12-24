-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# A finite measure on the line is determined by its Stieltjes transform
-/

@[expose] public section

open scoped InnerProductSpace Topology
open MeasureTheory Filter

noncomputable section

namespace HoneycombXXZ

private def resolventKernel (z : ℂ) (E : ℝ) : ℂ :=
  ((E : ℂ) - z)⁻¹

private lemma resolventKernel_den_ne_zero (z : ℂ) (hz : z.im ≠ 0)
    (E : ℝ) : (E : ℂ) - z ≠ 0 := by
  intro heq
  apply hz
  have hi := congrArg Complex.im heq
  simpa using hi

private lemma resolventKernel_norm_le (z : ℂ) (hz : z.im ≠ 0)
    (E : ℝ) : ‖resolventKernel z E‖ ≤ (|z.im|)⁻¹ := by
  have hnorm : |z.im| ≤ ‖(E : ℂ) - z‖ := by
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using
      (Complex.abs_im_le_norm ((E : ℂ) - z))
  simpa only [resolventKernel, norm_inv, one_div] using
    (one_div_le_one_div_of_le (abs_pos.mpr hz) hnorm)

private lemma resolventKernel_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (z : ℂ) (hz : z.im ≠ 0) :
    Integrable (resolventKernel z) μ := by
  have hc : Continuous (resolventKernel z) := by
    unfold resolventKernel
    exact (Complex.continuous_ofReal.sub continuous_const).inv₀
      (resolventKernel_den_ne_zero z hz)
  refine (integrable_const ((|z.im|)⁻¹)).mono' hc.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (resolventKernel_norm_le z hz)

private lemma resolventKernel_mul {z w : ℂ}
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) (hzw : z ≠ w) (E : ℝ) :
    resolventKernel z E * resolventKernel w E =
      (z - w)⁻¹ * (resolventKernel z E - resolventKernel w E) := by
  unfold resolventKernel
  field_simp [resolventKernel_den_ne_zero z hz E,
    resolventKernel_den_ne_zero w hw E, sub_ne_zero.mpr hzw] <;> ring

private def integralEqSubmodule (μ ν : Measure ℝ) :
    Submodule ℂ (ℝ → ℂ) where
  carrier := {f | Integrable f μ ∧ Integrable f ν ∧
    (∫ E : ℝ, f E ∂μ) = ∫ E : ℝ, f E ∂ν}
  zero_mem' := by
    simp
  add_mem' := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
    change (∫ E : ℝ, f E + g E ∂μ) = ∫ E : ℝ, f E + g E ∂ν
    rw [integral_add hf.1 hg.1, integral_add hf.2.1 hg.2.1,
      hf.2.2, hg.2.2]
  smul_mem' := by
    intro c f hf
    refine ⟨?_, ?_, ?_⟩
    · change Integrable (fun E : ℝ => c * f E) μ
      exact hf.1.const_mul c
    · change Integrable (fun E : ℝ => c * f E) ν
      exact hf.2.1.const_mul c
    · change (∫ E : ℝ, c * f E ∂μ) = ∫ E : ℝ, c * f E ∂ν
      rw [integral_const_mul, integral_const_mul, hf.2.2]

private lemma resolventKernel_prod_split (s : Finset ℂ) (z : ℂ)
    (hz : z ∈ s) (E : ℝ) :
    (∏ w ∈ s, resolventKernel w E) =
      resolventKernel z E * ∏ w ∈ s.erase z, resolventKernel w E := by
  classical
  calc
    (∏ w ∈ s, resolventKernel w E) =
        ∏ w ∈ insert z (s.erase z), resolventKernel w E := by
          rw [Finset.insert_erase hz]
    _ = resolventKernel z E * ∏ w ∈ s.erase z, resolventKernel w E := by
      rw [Finset.prod_insert (by simp : z ∉ s.erase z)]

/-- Nonempty products at distinct non-real points belong to every complex
submodule containing the corresponding resolvents. -/
private lemma resolventKernel_prod_mem
    (S : Submodule ℂ (ℝ → ℂ)) (s : Finset ℂ)
    (hs : s.Nonempty) (hreal : ∀ z ∈ s, z.im ≠ 0)
    (hS : ∀ z ∈ s, resolventKernel z ∈ S) :
    (fun E => ∏ z ∈ s, resolventKernel z E) ∈ S := by
  classical
  revert hs hreal hS
  refine Finset.strongInductionOn s ?_
  intro s ih hs hreal hS
  obtain ⟨z, hz⟩ := hs
  by_cases hempty : s.erase z = ∅
  · have hfun :
        (fun E => ∏ w ∈ s, resolventKernel w E) = resolventKernel z := by
      funext E
      rw [resolventKernel_prod_split s z hz E, hempty]
      simp
    rw [hfun]
    exact hS z hz
  · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hwz : w ≠ z := (Finset.mem_erase.mp hw).1
    have hws : w ∈ s := (Finset.mem_erase.mp hw).2
    have hz' : z ∈ s.erase w :=
      Finset.mem_erase.mpr ⟨Ne.symm hwz, hz⟩
    have hleft :
        (fun E => ∏ v ∈ s.erase w, resolventKernel v E) ∈ S := by
      apply ih
      · exact Finset.erase_ssubset hws
      · exact ⟨z, hz'⟩
      · intro v hv
        exact hreal v (Finset.mem_erase.mp hv).2
      · intro v hv
        exact hS v (Finset.mem_erase.mp hv).2
    have hright :
        (fun E => ∏ v ∈ s.erase z, resolventKernel v E) ∈ S := by
      apply ih
      · exact Finset.erase_ssubset hz
      · exact ⟨w, hw⟩
      · intro v hv
        exact hreal v (Finset.mem_erase.mp hv).2
      · intro v hv
        exact hS v (Finset.mem_erase.mp hv).2
    have herase : (s.erase w).erase z = (s.erase z).erase w := by
      ext v
      simp only [Finset.mem_erase]
      tauto
    have hfun :
        (fun E => ∏ v ∈ s, resolventKernel v E) =
          (z - w)⁻¹ •
            ((fun E => ∏ v ∈ s.erase w, resolventKernel v E) -
              (fun E => ∏ v ∈ s.erase z, resolventKernel v E)) := by
      funext E
      change (∏ v ∈ s, resolventKernel v E) =
        (z - w)⁻¹ *
          ((∏ v ∈ s.erase w, resolventKernel v E) -
            (∏ v ∈ s.erase z, resolventKernel v E))
      rw [resolventKernel_prod_split s z hz E,
        resolventKernel_prod_split (s.erase z) w hw E,
        resolventKernel_prod_split (s.erase w) z hz' E, herase]
      calc
        _ = (resolventKernel z E * resolventKernel w E) *
            (∏ v ∈ (s.erase z).erase w, resolventKernel v E) := by
              ring
        _ = _ := by
          rw [resolventKernel_mul (hreal z hz) (hreal w hws)
            (Ne.symm hwz) E]
          ring
    rw [hfun]
    exact S.smul_mem _ (S.sub_mem hleft hright)

/-- A normalization whose limit at `t = 0` is the constant function one. -/
private def normalizedResolvent (t E : ℝ) : ℂ :=
  (1 + (t : ℂ) * (E : ℂ) * Complex.I)⁻¹

private lemma normalizedResolvent_den_re (t E : ℝ) :
    (1 + (t : ℂ) * (E : ℂ) * Complex.I).re = 1 := by
  simp [Complex.mul_re, Complex.mul_im]

private lemma normalizedResolvent_den_ne_zero (t E : ℝ) :
    (1 : ℂ) + (t : ℂ) * (E : ℂ) * Complex.I ≠ 0 := by
  intro heq
  have hre := congrArg Complex.re heq
  simpa [normalizedResolvent_den_re] using hre

private lemma normalizedResolvent_norm_le (t E : ℝ) :
    ‖normalizedResolvent t E‖ ≤ 1 := by
  have hn : 1 ≤ ‖(1 : ℂ) + (t : ℂ) * (E : ℂ) * Complex.I‖ := by
    simpa only [normalizedResolvent_den_re, abs_one] using
      (Complex.abs_re_le_norm
        ((1 : ℂ) + (t : ℂ) * (E : ℂ) * Complex.I))
  simpa only [normalizedResolvent, norm_inv, one_div, inv_one] using
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hn)

private lemma normalizedResolvent_continuous (t : ℝ) :
    Continuous (normalizedResolvent t) := by
  unfold normalizedResolvent
  exact (continuous_const.add
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).inv₀
      (normalizedResolvent_den_ne_zero t)

private lemma normalizedResolvent_tendsto (E : ℝ) :
    Tendsto (fun t : ℝ => normalizedResolvent t E)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
  have hc : Continuous (fun t : ℝ => normalizedResolvent t E) := by
    unfold normalizedResolvent
    exact (continuous_const.add
      ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const)).inv₀
        (fun t => normalizedResolvent_den_ne_zero t E)
  simpa [normalizedResolvent] using
    (hc.tendsto 0).mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)

private lemma normalizedResolvent_eq (t : ℝ) (ht : t ≠ 0) (E : ℝ) :
    normalizedResolvent t E =
      ((t : ℂ) * Complex.I)⁻¹ *
        resolventKernel (((t⁻¹ : ℝ) : ℂ) * Complex.I) E := by
  have ht' : (t : ℂ) ≠ 0 := by
    exact_mod_cast ht
  have hfactor :
      ((t : ℂ) * Complex.I) *
          ((E : ℂ) - ((t⁻¹ : ℝ) : ℂ) * Complex.I) =
        1 + (t : ℂ) * (E : ℂ) * Complex.I := by
    simp only [Complex.ofReal_inv]
    calc
      ((t : ℂ) * Complex.I) *
          ((E : ℂ) - (t : ℂ)⁻¹ * Complex.I) =
          (t : ℂ) * (E : ℂ) * Complex.I -
            ((t : ℂ) * (t : ℂ)⁻¹) * Complex.I ^ 2 := by
              ring
      _ = _ := by
        rw [mul_inv_cancel₀ ht', Complex.I_sq]
        ring
  unfold normalizedResolvent resolventKernel
  rw [← hfactor, mul_inv_rev]
  exact mul_comm _ _

/-- Equality of resolvent integrals also gives equality for the constant one. -/
private lemma integral_one_eq_of_resolvent
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ z : ℂ, z.im ≠ 0 →
      (∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ) =
        ∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂ν) :
    (∫ _ : ℝ, (1 : ℂ) ∂μ) = ∫ _ : ℝ, (1 : ℂ) ∂ν := by
  have hlim (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      Tendsto (fun t : ℝ => ∫ E : ℝ, normalizedResolvent t E ∂ρ)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : ℝ, (1 : ℂ) ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ => (1 : ℝ)) ?_ ?_ (integrable_const (1 : ℝ)) ?_
    · exact Eventually.of_forall fun t =>
        (normalizedResolvent_continuous t).aestronglyMeasurable
    · exact Eventually.of_forall fun t =>
        Eventually.of_forall (normalizedResolvent_norm_le t)
    · exact Eventually.of_forall normalizedResolvent_tendsto
  have heq :
      (fun t : ℝ => ∫ E : ℝ, normalizedResolvent t E ∂μ) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun t : ℝ => ∫ E : ℝ, normalizedResolvent t E ∂ν) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ne_of_gt (show 0 < t from ht)
    have hz : (((t⁻¹ : ℝ) : ℂ) * Complex.I).im ≠ 0 := by
      simpa [Complex.mul_im] using (inv_ne_zero ht0)
    simp_rw [normalizedResolvent_eq t ht0]
    rw [integral_const_mul, integral_const_mul]
    exact congrArg (fun a : ℂ => ((t : ℂ) * Complex.I)⁻¹ * a)
      (h (((t⁻¹ : ℝ) : ℂ) * Complex.I) hz)
  apply tendsto_nhds_unique (hlim μ)
  first
  | exact (hlim ν).congr' heq
  | exact (hlim ν).congr' heq.symm

private lemma resolventKernel_pow_integrable
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (z : ℂ) (hz : z.im ≠ 0) (n : ℕ) :
    Integrable (fun E : ℝ => resolventKernel z E ^ n) μ := by
  have hc : Continuous (resolventKernel z) := by
    unfold resolventKernel
    exact (Complex.continuous_ofReal.sub continuous_const).inv₀
      (resolventKernel_den_ne_zero z hz)
  refine (integrable_const (((|z.im|)⁻¹) ^ n)).mono'
    (hc.pow n).aestronglyMeasurable ?_
  refine Eventually.of_forall fun E => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (resolventKernel_norm_le z hz E) n

/-- Partial fractions with one simple pole and one repeated pole. -/
private lemma resolventKernel_mul_pow_mem
    (S : Submodule ℂ (ℝ → ℂ)) {z w : ℂ}
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) (hwz : w ≠ z)
    (hwS : resolventKernel w ∈ S) (n : ℕ)
    (hpow : ∀ k ≤ n, (fun E : ℝ => resolventKernel z E ^ k) ∈ S) :
    (fun E : ℝ => resolventKernel w E * resolventKernel z E ^ n) ∈ S := by
  revert hpow
  induction n with
  | zero =>
      intro _
      simpa using hwS
  | succ n ih =>
      intro hpow
      have hprev :
          (fun E : ℝ => resolventKernel w E * resolventKernel z E ^ n) ∈ S :=
        ih (fun k hk => hpow k (Nat.le_trans hk (Nat.le_succ n)))
      have hfun :
          (fun E : ℝ => resolventKernel w E * resolventKernel z E ^ (n + 1)) =
            (w - z)⁻¹ •
              ((fun E : ℝ => resolventKernel w E * resolventKernel z E ^ n) -
                (fun E : ℝ => resolventKernel z E ^ (n + 1))) := by
        funext E
        change resolventKernel w E * resolventKernel z E ^ (n + 1) =
          (w - z)⁻¹ *
            (resolventKernel w E * resolventKernel z E ^ n -
              resolventKernel z E ^ (n + 1))
        calc
          _ = (resolventKernel w E * resolventKernel z E) *
              resolventKernel z E ^ n := by
                simp only [pow_succ]
                ring
          _ = _ := by
            rw [resolventKernel_mul hw hz hwz E]
            simp only [pow_succ]
            ring
      rw [hfun]
      exact S.smul_mem _
        (S.sub_mem hprev (hpow (n + 1) le_rfl))

/-- A real displacement keeps the resolvent bound unchanged. -/
private lemma integral_resolventKernel_mul_pow_tendsto
    (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (z : ℂ) (hz : z.im ≠ 0) (n : ℕ) :
    Tendsto
      (fun t : ℝ =>
        ∫ E : ℝ,
          resolventKernel (z + (t : ℂ)) E * resolventKernel z E ^ n ∂ρ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ E : ℝ, resolventKernel z E ^ (n + 1) ∂ρ)) := by
  have hzshift (t : ℝ) : (z + (t : ℂ)).im ≠ 0 := by
    simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using hz
  have hc (w : ℂ) (hw : w.im ≠ 0) :
      Continuous (resolventKernel w) := by
    unfold resolventKernel
    exact (Complex.continuous_ofReal.sub continuous_const).inv₀
      (resolventKernel_den_ne_zero w hw)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ => (|z.im|)⁻¹ * ((|z.im|)⁻¹) ^ n)
    ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun t =>
      ((hc _ (hzshift t)).mul ((hc z hz).pow n)).aestronglyMeasurable
  · refine Eventually.of_forall fun t =>
      Eventually.of_forall fun E => ?_
    have hshift :
        ‖resolventKernel (z + (t : ℂ)) E‖ ≤ (|z.im|)⁻¹ := by
      simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using
        (resolventKernel_norm_le (z + (t : ℂ)) (hzshift t) E)
    simp only [norm_mul, norm_pow]
    exact mul_le_mul hshift
      (pow_le_pow_left₀ (norm_nonneg _)
        (resolventKernel_norm_le z hz E) n)
      (pow_nonneg (norm_nonneg _) n)
      (inv_nonneg.mpr (abs_nonneg _))
  · refine Eventually.of_forall fun E => ?_
    have hct :
        Continuous (fun t : ℝ => resolventKernel (z + (t : ℂ)) E) := by
      unfold resolventKernel
      exact (continuous_const.sub
        (continuous_const.add Complex.continuous_ofReal)).inv₀
          (fun t =>
            resolventKernel_den_ne_zero (z + (t : ℂ)) (hzshift t) E)
    have ht :
        Tendsto (fun t : ℝ => resolventKernel (z + (t : ℂ)) E)
          (𝓝[>] (0 : ℝ)) (𝓝 (resolventKernel z E)) := by
      simpa using
        (hct.tendsto 0).mono_left
          (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
    have hconst :
        Tendsto (fun _ : ℝ => resolventKernel z E ^ n)
          (𝓝[>] (0 : ℝ)) (𝓝 (resolventKernel z E ^ n)) :=
      tendsto_const_nhds
    simpa only [pow_succ, mul_comm] using ht.mul hconst

/-- Repeated poles follow by induction and a real displacement of one factor. -/
private lemma integral_resolventKernel_pow_eq
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hone : (∫ _ : ℝ, (1 : ℂ) ∂μ) = ∫ _ : ℝ, (1 : ℂ) ∂ν)
    (h : ∀ z : ℂ, z.im ≠ 0 →
      (∫ E : ℝ, resolventKernel z E ∂μ) =
        ∫ E : ℝ, resolventKernel z E ∂ν)
    (n : ℕ) (z : ℂ) (hz : z.im ≠ 0) :
    (∫ E : ℝ, resolventKernel z E ^ n ∂μ) =
      ∫ E : ℝ, resolventKernel z E ^ n ∂ν := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero =>
          simpa using hone
      | succ n =>
          let S := integralEqSubmodule μ ν
          have hpows (k : ℕ) (hk : k ≤ n) :
              (fun E : ℝ => resolventKernel z E ^ k) ∈ S := by
            exact ⟨resolventKernel_pow_integrable μ z hz k,
              resolventKernel_pow_integrable ν z hz k,
              ih k (Nat.lt_succ_of_le hk)⟩
          have hmix (t : ℝ) (ht : 0 < t) :
              (∫ E : ℝ,
                resolventKernel (z + (t : ℂ)) E *
                  resolventKernel z E ^ n ∂μ) =
                ∫ E : ℝ,
                  resolventKernel (z + (t : ℂ)) E *
                    resolventKernel z E ^ n ∂ν := by
            have hw : (z + (t : ℂ)).im ≠ 0 := by
              simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using hz
            have hwz : z + (t : ℂ) ≠ z := by
              intro heq
              have hre : z.re + t = z.re := by
                simpa only [Complex.add_re, Complex.ofReal_re] using
                  congrArg Complex.re heq
              linarith
            have hwS : resolventKernel (z + (t : ℂ)) ∈ S := by
              exact ⟨resolventKernel_integrable μ _ hw,
                resolventKernel_integrable ν _ hw, h _ hw⟩
            have hm :=
              resolventKernel_mul_pow_mem S hz hw hwz hwS n hpows
            exact hm.2.2
          have heq :
              (fun t : ℝ =>
                ∫ E : ℝ,
                  resolventKernel (z + (t : ℂ)) E *
                    resolventKernel z E ^ n ∂μ) =ᶠ[𝓝[>] (0 : ℝ)]
              (fun t : ℝ =>
                ∫ E : ℝ,
                  resolventKernel (z + (t : ℂ)) E *
                    resolventKernel z E ^ n ∂ν) := by
            filter_upwards [self_mem_nhdsWithin] with t ht
            exact hmix t ht
          apply tendsto_nhds_unique
            (integral_resolventKernel_mul_pow_tendsto μ z hz n)
          first
          | exact
              (integral_resolventKernel_mul_pow_tendsto ν z hz n).congr' heq
          | exact
              (integral_resolventKernel_mul_pow_tendsto ν z hz n).congr' heq.symm

/-- Mixed powers at two different poles reduce algebraically to pure powers. -/
private lemma resolventKernel_pow_mul_pow_mem
    (S : Submodule ℂ (ℝ → ℂ)) {z w : ℂ}
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) (hzw : z ≠ w)
    (hzS : ∀ n : ℕ, (fun E : ℝ => resolventKernel z E ^ n) ∈ S)
    (hwS : ∀ n : ℕ, (fun E : ℝ => resolventKernel w E ^ n) ∈ S)
    (n m : ℕ) :
    (fun E : ℝ =>
      resolventKernel z E ^ n * resolventKernel w E ^ m) ∈ S := by
  induction n generalizing m with
  | zero =>
      simpa using hwS m
  | succ n ihn =>
      induction m with
      | zero =>
          simpa using hzS (n + 1)
      | succ m ihm =>
          have hfun :
              (fun E : ℝ =>
                resolventKernel z E ^ (n + 1) *
                  resolventKernel w E ^ (m + 1)) =
                (z - w)⁻¹ •
                  ((fun E : ℝ =>
                    resolventKernel z E ^ (n + 1) *
                      resolventKernel w E ^ m) -
                    (fun E : ℝ =>
                      resolventKernel z E ^ n *
                        resolventKernel w E ^ (m + 1))) := by
            funext E
            change
              resolventKernel z E ^ (n + 1) *
                  resolventKernel w E ^ (m + 1) =
                (z - w)⁻¹ *
                  (resolventKernel z E ^ (n + 1) *
                      resolventKernel w E ^ m -
                    resolventKernel z E ^ n *
                      resolventKernel w E ^ (m + 1))
            calc
              _ = (resolventKernel z E * resolventKernel w E) *
                  (resolventKernel z E ^ n * resolventKernel w E ^ m) := by
                    simp only [pow_succ]
                    ring
              _ = _ := by
                rw [resolventKernel_mul hz hw hzw E]
                simp only [pow_succ]
                ring
          rw [hfun]
          exact S.smul_mem _ (S.sub_mem ihm (ihn (m + 1)))

private lemma resolventKernel_pow_mul_pow_integrable
    (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0) (n m : ℕ) :
    Integrable (fun E : ℝ =>
      resolventKernel z E ^ n * resolventKernel w E ^ m) ρ := by
  have hc (v : ℂ) (hv : v.im ≠ 0) :
      Continuous (resolventKernel v) := by
    unfold resolventKernel
    exact (Complex.continuous_ofReal.sub continuous_const).inv₀
      (resolventKernel_den_ne_zero v hv)
  refine (integrable_const
    ((((|z.im|)⁻¹) ^ n) * (((|w.im|)⁻¹) ^ m))).mono'
    (((hc z hz).pow n).mul ((hc w hw).pow m)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun E => ?_
  simp only [norm_mul, norm_pow]
  exact mul_le_mul
    (pow_le_pow_left₀ (norm_nonneg _)
      (resolventKernel_norm_le z hz E) n)
    (pow_le_pow_left₀ (norm_nonneg _)
      (resolventKernel_norm_le w hw E) m)
    (pow_nonneg (norm_nonneg _) m)
    (pow_nonneg (inv_nonneg.mpr (abs_nonneg _)) n)

private def resolventBCF (z : ℂ) (hz : z.im ≠ 0) :
    BoundedContinuousFunction ℝ ℂ where
  toFun := resolventKernel z
  continuous_toFun := by
    unfold resolventKernel
    exact (Complex.continuous_ofReal.sub continuous_const).inv₀
      (resolventKernel_den_ne_zero z hz)
  map_bounded' := by
    refine ⟨2 * (|z.im|)⁻¹, ?_⟩
    intro x y
    calc
      dist (resolventKernel z x) (resolventKernel z y) =
          ‖resolventKernel z x - resolventKernel z y‖ := dist_eq_norm _ _
      _ ≤ ‖resolventKernel z x‖ + ‖resolventKernel z y‖ := norm_sub_le _ _
      _ ≤ 2 * (|z.im|)⁻¹ := by
        linarith [resolventKernel_norm_le z hz x,
          resolventKernel_norm_le z hz y]

/-- The remaining measure-extensionality step only involves the two conjugate
generators at `I` and `-I`, with all their mixed monomials. -/
private lemma measure_eq_of_resolvent_mixed_powers
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n m : ℕ,
      (∫ E : ℝ,
        resolventKernel Complex.I E ^ n *
          resolventKernel (-Complex.I) E ^ m ∂μ) =
        ∫ E : ℝ,
          resolventKernel Complex.I E ^ n *
            resolventKernel (-Complex.I) E ^ m ∂ν) :
    μ = ν := by
  classical
  let a : BoundedContinuousFunction ℝ ℂ :=
    resolventBCF Complex.I (by simp)
  let b : BoundedContinuousFunction ℝ ℂ :=
    resolventBCF (-Complex.I) (by simp)
  let M : Submodule ℂ (BoundedContinuousFunction ℝ ℂ) :=
    Submodule.span ℂ
      (Set.range fun p : ℕ × ℕ => a ^ p.1 * b ^ p.2)
  have hone : (1 : BoundedContinuousFunction ℝ ℂ) ∈ M := by
    apply Submodule.subset_span
    exact ⟨(0, 0), by simp⟩
  have hmulgen (p q : ℕ × ℕ) :
      (a ^ p.1 * b ^ p.2) * (a ^ q.1 * b ^ q.2) ∈ M := by
    have he :
        (a ^ p.1 * b ^ p.2) * (a ^ q.1 * b ^ q.2) =
          a ^ (p.1 + q.1) * b ^ (p.2 + q.2) := by
      simp only [pow_add]
      ring
    rw [he]
    apply Submodule.subset_span
    exact ⟨(p.1 + q.1, p.2 + q.2), rfl⟩
  have hmul :
      ∀ f ∈ M, ∀ g ∈ M, f * g ∈ M := by
    intro f hf g hg
    induction hf using Submodule.span_induction with
    | mem f hf =>
        obtain ⟨p, rfl⟩ := hf
        induction hg using Submodule.span_induction with
        | mem g hg =>
            obtain ⟨q, rfl⟩ := hg
            exact hmulgen p q
        | zero =>
            simpa only [mul_zero] using M.zero_mem
        | add g g' hg hg' ihg ihg' =>
            simpa only [mul_add] using M.add_mem ihg ihg'
        | smul c g hg ihg =>
            simpa only [mul_smul_comm] using M.smul_mem c ihg
    | zero =>
        simpa only [zero_mul] using M.zero_mem
    | add f f' hf hf' ihf ihf' =>
        simpa only [add_mul] using M.add_mem ihf ihf'
    | smul c f hf ihf =>
        simpa only [smul_mul_assoc] using M.smul_mem c ihf
  have hstara : star a = b := by
    ext E
    change star (((E : ℂ) - Complex.I)⁻¹) =
      ((E : ℂ) - -Complex.I)⁻¹
    simp [star_inv₀, star_sub, Complex.star_def]
  have hstarb : star b = a := by
    rw [← hstara, star_star]
  have hstar : ∀ f ∈ M, star f ∈ M := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
        obtain ⟨p, rfl⟩ := hf
        have he :
            star (a ^ p.1 * b ^ p.2) = a ^ p.2 * b ^ p.1 := by
          simp [star_mul, star_pow, hstara, hstarb, mul_comm]
        rw [he]
        apply Submodule.subset_span
        exact ⟨(p.2, p.1), rfl⟩
    | zero =>
        simpa only [star_zero] using M.zero_mem
    | add f g hf hg ihf ihg =>
        simpa only [star_add] using M.add_mem ihf ihg
    | smul c f hf ihf =>
        simpa only [star_smul] using M.smul_mem (star c) ihf
  let A : StarSubalgebra ℂ (BoundedContinuousFunction ℝ ℂ) :=
    { carrier := M
      zero_mem' := M.zero_mem
      add_mem' := fun hf hg => M.add_mem hf hg
      one_mem' := hone
      mul_mem' := fun hf hg => hmul _ hf _ hg
      algebraMap_mem' := by
        intro c
        change algebraMap ℂ (BoundedContinuousFunction ℝ ℂ) c ∈ M
        rw [Algebra.algebraMap_eq_smul_one]
        exact M.smul_mem c hone
      star_mem' := fun hf => hstar _ hf }
  let L : (BoundedContinuousFunction ℝ ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
    { toFun := fun f => (f : ℝ → ℂ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have heqM : M ≤ (integralEqSubmodule μ ν).comap L := by
    apply Submodule.span_le.mpr
    rintro f ⟨⟨n, m⟩, rfl⟩
    change
      Integrable (fun E : ℝ =>
        resolventKernel Complex.I E ^ n *
          resolventKernel (-Complex.I) E ^ m) μ ∧
      Integrable (fun E : ℝ =>
        resolventKernel Complex.I E ^ n *
          resolventKernel (-Complex.I) E ^ m) ν ∧
      (∫ E : ℝ,
        resolventKernel Complex.I E ^ n *
          resolventKernel (-Complex.I) E ^ m ∂μ) =
        ∫ E : ℝ,
          resolventKernel Complex.I E ^ n *
            resolventKernel (-Complex.I) E ^ m ∂ν
    exact ⟨resolventKernel_pow_mul_pow_integrable μ
        Complex.I (-Complex.I) (by simp) (by simp) n m,
      resolventKernel_pow_mul_pow_integrable ν
        Complex.I (-Complex.I) (by simp) (by simp) n m,
      h n m⟩
  have ha : a ∈ A := by
    change a ∈ M
    apply Submodule.subset_span
    exact ⟨(1, 0), by simp⟩
  apply MeasureTheory.ext_of_forall_mem_subalgebra_integral_eq_of_polish
    (A := A)
  · intro x y hxy
    have hma :
        BoundedContinuousFunction.toContinuousMapStarₐ ℂ a ∈
          (StarSubalgebra.map
            (BoundedContinuousFunction.toContinuousMapStarₐ ℂ) A).toSubalgebra := by
      exact ⟨a, ha, rfl⟩
    refine ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℂ a,
      ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℂ a, hma, rfl⟩, ?_⟩
    intro he
    apply hxy
    have hinv :
        ((x : ℂ) - Complex.I)⁻¹ = ((y : ℂ) - Complex.I)⁻¹ := he
    have hsub := congrArg (fun c : ℂ => c⁻¹) hinv
    simp only [inv_inv] at hsub
    have hre := congrArg Complex.re hsub
    simpa only [Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero] using hre
  · intro f hf
    exact (heqM hf).2.2

/-- Remaining step after equality of constant integrals: handle repeated
resolvent factors and apply separating-star-subalgebra extensionality. -/
private lemma measure_eq_of_distinct_resolvent_products_of_integral_one_eq
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hone : (∫ _ : ℝ, (1 : ℂ) ∂μ) = ∫ _ : ℝ, (1 : ℂ) ∂ν)
    (h : ∀ s : Finset ℂ, s.Nonempty → (∀ z ∈ s, z.im ≠ 0) →
      (∫ E : ℝ, (∏ z ∈ s, resolventKernel z E) ∂μ) =
        ∫ E : ℝ, (∏ z ∈ s, resolventKernel z E) ∂ν) :
    μ = ν := by
  classical
  have hsingle : ∀ z : ℂ, z.im ≠ 0 →
      (∫ E : ℝ, resolventKernel z E ∂μ) =
        ∫ E : ℝ, resolventKernel z E ∂ν := by
    intro z hz
    have hreal : ∀ w ∈ ({z} : Finset ℂ), w.im ≠ 0 := by
      intro w hw
      have hwz : w = z := Finset.mem_singleton.mp hw
      simpa only [hwz] using hz
    simpa only [Finset.prod_singleton] using
      h {z} ⟨z, by simp⟩ hreal
  let S := integralEqSubmodule μ ν
  have hpowers (z : ℂ) (hz : z.im ≠ 0) (n : ℕ) :
      (fun E : ℝ => resolventKernel z E ^ n) ∈ S := by
    exact ⟨resolventKernel_pow_integrable μ z hz n,
      resolventKernel_pow_integrable ν z hz n,
      integral_resolventKernel_pow_eq hone hsingle n z hz⟩
  have hI : Complex.I.im ≠ 0 := by
    simp
  have hnegI : (-Complex.I).im ≠ 0 := by
    simp
  have hne : Complex.I ≠ -Complex.I := by
    intro heq
    have him := congrArg Complex.im heq
    norm_num at him
  apply measure_eq_of_resolvent_mixed_powers
  intro n m
  have hm :=
    resolventKernel_pow_mul_pow_mem S hI hnegI hne
      (hpowers Complex.I hI) (hpowers (-Complex.I) hnegI) n m
  exact hm.2.2

/-- Remaining analytic step: pass from distinct products to repeated products
and constants, then apply separating-star-subalgebra measure extensionality. -/
private lemma measure_eq_of_distinct_resolvent_products
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s : Finset ℂ, s.Nonempty → (∀ z ∈ s, z.im ≠ 0) →
      (∫ E : ℝ, (∏ z ∈ s, resolventKernel z E) ∂μ) =
        ∫ E : ℝ, (∏ z ∈ s, resolventKernel z E) ∂ν) :
    μ = ν := by
  classical
  have hsingle : ∀ z : ℂ, z.im ≠ 0 →
      (∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ) =
        ∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂ν := by
    intro z hz
    have hreal : ∀ w ∈ ({z} : Finset ℂ), w.im ≠ 0 := by
      intro w hw
      have hwz : w = z := Finset.mem_singleton.mp hw
      simpa only [hwz] using hz
    simpa only [Finset.prod_singleton, resolventKernel] using
      h {z} ⟨z, by simp⟩ hreal
  exact measure_eq_of_distinct_resolvent_products_of_integral_one_eq
    (integral_one_eq_of_resolvent hsingle) h

/-- A finite measure on the line is determined by its Stieltjes transform. -/
theorem measure_eq_of_resolvent {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ z : ℂ, z.im ≠ 0 → ∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ = ∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂ν) :
    μ = ν := by
  apply measure_eq_of_distinct_resolvent_products
  intro s hs hreal
  let S := integralEqSubmodule μ ν
  have hgen : ∀ z ∈ s, resolventKernel z ∈ S := by
    intro z hz
    exact ⟨resolventKernel_integrable μ z (hreal z hz),
      resolventKernel_integrable ν z (hreal z hz), h z (hreal z hz)⟩
  have hp := resolventKernel_prod_mem S s hs hreal hgen
  exact hp.2.2

end HoneycombXXZ
