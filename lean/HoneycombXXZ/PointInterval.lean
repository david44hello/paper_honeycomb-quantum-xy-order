-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.CapBound
public import HoneycombXXZ.SixSite
public import HoneycombXXZ.CircuitState
public import HoneycombXXZ.StatementsC
public import HoneycombXXZ.Kraus

/-!
# Theorem 6.2(1): order for `Δ ∈ [2, 11/4]`
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

def pointCorrelations (ω : State) (cX cZ : ℝ) : Prop :=
  ∀ (c : Cell) (α : Fin 3),
    ω (spinAt .X (c, false) * spinAt .X (c + step α, true)) = cX ∧
    ω (spinAt .Y (c, false) * spinAt .Y (c + step α, true)) = cX ∧
    ω (spinAt .Z (c, false) * spinAt .Z (c + step α, true)) = cZ

lemma point_state_smul (ω : State) (z : ℂ) (A : LocalAlgebra) :
    ω (z • A) = z * ω A := by
  simpa only [smul_eq_mul] using ω.toLinearMap.map_smul z A

lemma point_state_neg (ω : State) (A : LocalAlgebra) :
    ω (-A) = -ω A := by
  exact ω.toLinearMap.map_neg A

lemma point_spin_swap (ω : State) (b : Axis) (u v : Site) :
    ω (spinAt b u * spinAt b v) = ω (spinAt b v * spinAt b u) := by
  by_cases huv : u = v
  · subst v
    rfl
  · exact congrArg ω (spinAt_commute b b huv)

lemma point_bond_correlation (ω : State) {cX cZ : ℝ}
    (hc : pointCorrelations ω cX cZ) (b : Axis) (c : Cell) (α : Fin 3) :
    ω (spinAt b (c, false) * spinAt b (c + step α, true)) =
      ((if b = .Z then cZ else cX : ℝ) : ℂ) := by
  cases b with
  | X => simpa using (hc c α).1
  | Y => simpa using (hc c α).2.1
  | Z => simpa using (hc c α).2.2

def pointSixSet : Finset Site :=
  Finset.univ.image sixSites

def pointSixEmbedding : Fin 6 ↪ pointSixSet where
  toFun i := ⟨sixSites i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  inj' i j h := by
    have hinj : Function.Injective sixSites := by decide
    exact hinj (congrArg Subtype.val h)

def pointSixMap : Op (Fin 6) →⋆ₐ[ℂ] LocalAlgebra :=
  (ofLocal pointSixSet).comp (embedHom pointSixEmbedding)

def pointSixExpect (ω : State) : Op (Fin 6) →ₗ[ℂ] ℂ :=
  ω.toLinearMap.comp pointSixMap.toAlgHom.toLinearMap

def pointEval (ω : State) (A : Op (Fin 6)) : ℝ :=
  (pointSixExpect ω A).re

lemma pointSixMap_spin (b : Axis) (i : Fin 6) :
    pointSixMap (spin b i) = spinAt b (sixSites i) := by
  change ofLocal pointSixSet (embed pointSixEmbedding (spin b i)) =
    spinAt b (sixSites i)
  rw [embed_spin pointSixEmbedding.injective]
  exact ofLocal_spin pointSixSet b (pointSixEmbedding i)

lemma point_expect_spin_mul (ω : State) (b : Axis) (i j : Fin 6) :
    pointSixExpect ω (spin b i * spin b j) =
      ω (spinAt b (sixSites i) * spinAt b (sixSites j)) := by
  change ω (pointSixMap (spin b i * spin b j)) = _
  rw [map_mul, pointSixMap_spin, pointSixMap_spin]

lemma point_eval_add (ω : State) (A B : Op (Fin 6)) :
    pointEval ω (A + B) = pointEval ω A + pointEval ω B := by
  simp [pointEval, map_add]

lemma point_eval_sub (ω : State) (A B : Op (Fin 6)) :
    pointEval ω (A - B) = pointEval ω A - pointEval ω B := by
  simp [pointEval, map_sub]

lemma point_eval_neg (ω : State) (A : Op (Fin 6)) :
    pointEval ω (-A) = -pointEval ω A := by
  simp [pointEval, map_neg]

lemma point_eval_smul (ω : State) (z : ℂ) (A : Op (Fin 6)) :
    pointEval ω (z • A) =
      z.re * pointEval ω A - z.im * (pointSixExpect ω A).im := by
  simp [pointEval, map_smul, smul_eq_mul, Complex.mul_re]

lemma point_eval_one (ω : State) :
    pointEval ω (1 : Op (Fin 6)) = 1 := by
  change (ω (pointSixMap 1)).re = 1
  rw [map_one, ω.map_one]
  norm_num

lemma point_nearest_sign (p : Fin 6 × Fin 6) (hp : p ∈ shellOne) :
    sixSign p = -1 := by
  simp [shellOne] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [sixSign, sixSites]

lemma point_nearest_spin (ω : State) {cX cZ : ℝ}
    (hc : pointCorrelations ω cX cZ) (b : Axis)
    (p : Fin 6 × Fin 6) (hp : p ∈ shellOne) :
    ω (spinAt b (sixSites p.1) * spinAt b (sixSites p.2)) =
      ((if b = .Z then cZ else cX : ℝ) : ℂ) := by
  have hb := point_bond_correlation ω hc b
  simp [shellOne] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · rw [point_spin_swap ω b]
    simpa [sixSites, step] using hb (0, 0) 1
  · rw [point_spin_swap ω b]
    simpa [sixSites, step] using hb (0, 0) 2
  · simpa [sixSites, step] using hb (0, 0) 0
  · rw [point_spin_swap ω b]
    simpa [sixSites, step] using hb (1, 0) 1
  · rw [point_spin_swap ω b]
    simpa [sixSites, step] using hb (0, 1) 2

lemma point_pair_nearest (ω : State) {cX cZ : ℝ}
    (hc : pointCorrelations ω cX cZ) (b : Comp)
    (p : Fin 6 × Fin 6) (hp : p ∈ shellOne) :
    pointSixExpect ω (pairOperator b p) =
      ((-(if b = .Z then cZ else cX) : ℝ) : ℂ) := by
  have hs := point_nearest_sign p hp
  cases b with
  | X =>
    simp only [pairOperator, map_smul, map_add, point_expect_spin_mul]
    rw [hs, point_nearest_spin ω hc .X p hp,
      point_nearest_spin ω hc .Y p hp]
    norm_num <;> ring
  | Z =>
    simp only [pairOperator, map_smul, point_expect_spin_mul]
    rw [hs, point_nearest_spin ω hc .Z p hp]
    norm_num

lemma point_mean_of_const
    (φ : Op (Fin 6) →ₗ[ℂ] ℂ) (b : Comp)
    (S : List (Fin 6 × Fin 6)) (z : ℂ)
    (hne : S ≠ []) (h : ∀ p ∈ S, φ (pairOperator b p) = z) :
    φ (meanOperator b S) = z := by
  have hsum :
      ∀ T : List (Fin 6 × Fin 6),
        (∀ p ∈ T, φ (pairOperator b p) = z) →
          φ ((T.map (pairOperator b)).sum) = (T.length : ℂ) * z := by
    intro T
    induction T with
    | nil =>
      intro _
      simp
    | cons p T ih =>
      intro hT
      calc
        φ (((p :: T).map (pairOperator b)).sum) =
            φ (pairOperator b p) + φ ((T.map (pairOperator b)).sum) := by
          simp only [List.map_cons, List.sum_cons, map_add]
        _ = z + (T.length : ℂ) * z := by
          rw [hT p (by simp),
            ih (fun q hq => hT q (List.mem_cons_of_mem p hq))]
        _ = ((p :: T).length : ℂ) * z := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring
  have hlen : (S.length : ℂ) ≠ 0 := by
    exact_mod_cast (show S.length ≠ 0 by simpa using hne)
  unfold meanOperator
  rw [map_smul, hsum S h]
  change (1 / (S.length : ℂ)) * ((S.length : ℂ) * z) = z
  rw [one_div, ← mul_assoc, inv_mul_cancel₀ hlen, one_mul]

lemma point_nearest_means (ω : State) {cX cZ : ℝ}
    (hc : pointCorrelations ω cX cZ) :
    pointEval ω (meanOperator .Z shellOne) = -cZ ∧
    pointEval ω (meanOperator .X shellOne) = -cX ∧
    pointEval ω (meanOperator .Z outerOne) = -cZ ∧
    pointEval ω (meanOperator .X outerOne) = -cX := by
  have hmean (b : Comp) (S : List (Fin 6 × Fin 6))
      (hne : S ≠ []) (hsub : ∀ p ∈ S, p ∈ shellOne) :
      pointEval ω (meanOperator b S) = -(if b = .Z then cZ else cX) := by
    have hh :
        pointSixExpect ω (meanOperator b S) =
          ((-(if b = .Z then cZ else cX) : ℝ) : ℂ) :=
      point_mean_of_const (pointSixExpect ω) b S _ hne
        (fun p hp => point_pair_nearest ω hc b p (hsub p hp))
    simpa only [pointEval, Complex.ofReal_re] using congrArg Complex.re hh
  have hsub : ∀ p ∈ outerOne, p ∈ shellOne := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hmean .Z shellOne (by decide) (fun _ hp => hp)
  · simpa using hmean .X shellOne (by decide) (fun _ hp => hp)
  · simpa using hmean .Z outerOne (by decide) hsub
  · simpa using hmean .X outerOne (by decide) hsub

lemma point_walk_zero (ω : State) :
    walkMean ω .Z 0 = 1 / 4 := by
  have hspin :
      ω (staggeredAt .Z ((0, 0), false) *
        staggeredAt .Z ((0, 0), false)) = (1 / 4 : ℂ) := by
    simp [staggeredAt, sublatticeSign, Comp.axis, spinAt_mul_self,
      point_state_smul, ω.map_one]
  simp [walkMean, List.ofFn_zero, hspin]

lemma point_walk_one (ω : State) {cX cZ : ℝ}
    (hc : pointCorrelations ω cX cZ) :
    walkMean ω .Z 1 = -cZ := by
  have hw : ∀ w : Fin 1 → Fin 3,
      (ω (staggeredAt .Z ((0, 0), false) *
        staggeredAt .Z ((List.ofFn w).foldl walkStep ((0, 0), false)))).re = -cZ := by
    intro w
    have hz := (hc (0, 0) (w 0)).2.2
    simpa [List.ofFn_succ, walkStep, staggeredAt, Comp.axis, sublatticeSign,
      mul_smul_comm, point_state_smul] using
      congrArg Complex.re (congrArg Neg.neg hz)
  unfold walkMean
  simp_rw [hw]
  norm_num <;> ring

lemma point_spin_translate {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsSymmetricState Δ a ω) (b : Axis) (d : Cell) (u v : Site) :
    ω (spinAt b (u.1 + d, u.2) * spinAt b (v.1 + d, v.2)) =
      ω (spinAt b u * spinAt b v) := by
  have h := hω.translate d (spinAt b u * spinAt b v)
  simpa only [map_mul, translate_spinAt] using h

lemma point_spin_rotate {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsSymmetricState Δ a ω) (b : Axis) (u v : Site) :
    ω (spinAt b (rotateSite u) * spinAt b (rotateSite v)) =
      ω (spinAt b u * spinAt b v) := by
  have h := hω.rotate (spinAt b u * spinAt b v)
  simpa only [map_mul,
    HoneycombXXZ.relabel_spinAt isLatticeSymmetry_rotateSite.bijective.1] using h

lemma point_spin_reflect {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsSymmetricState Δ a ω) (b : Axis) (u v : Site) :
    ω (spinAt b (reflectSite u) * spinAt b (reflectSite v)) =
      ω (spinAt b u * spinAt b v) := by
  have h := hω.reflect (spinAt b u * spinAt b v)
  simpa only [map_mul,
    HoneycombXXZ.relabel_spinAt isLatticeSymmetry_reflectSite.bijective.1] using h

lemma point_spin_invert {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsSymmetricState Δ a ω) (b : Axis) (u v : Site) :
    ω (spinAt b (invertSite u) * spinAt b (invertSite v)) =
      ω (spinAt b u * spinAt b v) := by
  have h := hω.invert (spinAt b u * spinAt b v)
  simpa only [map_mul,
    HoneycombXXZ.relabel_spinAt isLatticeSymmetry_invertSite.bijective.1] using h

lemma point_second_sign (p : Fin 6 × Fin 6) (hp : p ∈ shellTwo) :
    sixSign p = 1 := by
  simp [shellTwo] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [sixSign, sixSites]

lemma point_second_spin {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsSymmetricState Δ a ω) (b : Axis)
    (p : Fin 6 × Fin 6) (hp : p ∈ shellTwo) :
    ω (spinAt b (sixSites p.1) * spinAt b (sixSites p.2)) =
      ω (spinAt b ((0, 0), false) * spinAt b ((1, 0), false)) := by
  have hr :
      ω (spinAt b ((0, 0), false) * spinAt b ((-1, 1), false)) =
        ω (spinAt b ((0, 0), false) * spinAt b ((1, 0), false)) := by
    simpa [rotateSite] using
      point_spin_rotate hω b ((0, 0), false) ((1, 0), false)
  have hs :
      ω (spinAt b ((0, 0), false) * spinAt b ((0, 1), false)) =
        ω (spinAt b ((0, 0), false) * spinAt b ((1, 0), false)) := by
    simpa [reflectSite] using
      point_spin_reflect hω b ((0, 0), false) ((1, 0), false)
  have ht :
      ω (spinAt b ((1, 0), false) * spinAt b ((0, 1), false)) =
        ω (spinAt b ((0, 0), false) * spinAt b ((-1, 1), false)) := by
    simpa using
      (point_spin_translate hω b (-1, 0) ((1, 0), false) ((0, 1), false)).symm
  simp [shellTwo] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · change
      ω (spinAt b ((-1, 0), true) * spinAt b ((0, -1), true)) = _
    calc
      _ = ω (spinAt b ((1, 0), false) * spinAt b ((0, 1), false)) := by
        simpa [invertSite] using
          (point_spin_invert hω b ((-1, 0), true) ((0, -1), true)).symm
      _ = _ := ht.trans hr
  · change
      ω (spinAt b ((-1, 0), true) * spinAt b ((0, 0), true)) = _
    calc
      _ = ω (spinAt b ((1, 0), false) * spinAt b ((0, 0), false)) := by
        simpa [invertSite] using
          (point_spin_invert hω b ((-1, 0), true) ((0, 0), true)).symm
      _ = _ := point_spin_swap ω b ((1, 0), false) ((0, 0), false)
  · change
      ω (spinAt b ((0, -1), true) * spinAt b ((0, 0), true)) = _
    calc
      _ = ω (spinAt b ((0, 1), false) * spinAt b ((0, 0), false)) := by
        simpa [invertSite] using
          (point_spin_invert hω b ((0, -1), true) ((0, 0), true)).symm
      _ = ω (spinAt b ((0, 0), false) * spinAt b ((0, 1), false)) :=
        point_spin_swap ω b ((0, 1), false) ((0, 0), false)
      _ = _ := hs
  · rfl
  · exact hs
  · exact ht.trans hr

lemma point_second_means {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsSymmetricState Δ a ω) :
    pointEval ω (meanOperator .X outerTwo) =
        pointEval ω (meanOperator .X shellTwo) ∧
    pointEval ω (meanOperator .Z outerTwo) =
        pointEval ω (meanOperator .Z shellTwo) := by
  let z : Axis → ℂ := fun b =>
    ω (spinAt b ((0, 0), false) * spinAt b ((1, 0), false))
  have hpair (b : Comp) (p : Fin 6 × Fin 6) (hp : p ∈ shellTwo) :
      pointSixExpect ω (pairOperator b p) =
        (match b with
        | .X => (1 / 2 : ℂ) * (z .X + z .Y)
        | .Z => z .Z) := by
    cases b with
    | X =>
      simp only [pairOperator, map_smul, map_add, point_expect_spin_mul]
      rw [point_second_sign p hp,
        point_second_spin hω .X p hp, point_second_spin hω .Y p hp]
      norm_num [z, smul_eq_mul]
    | Z =>
      simp only [pairOperator, map_smul, point_expect_spin_mul]
      rw [point_second_sign p hp, point_second_spin hω .Z p hp]
      norm_num [z, smul_eq_mul]
  have hsub : ∀ p ∈ outerTwo, p ∈ shellTwo := by decide
  have heq (b : Comp) :
      pointSixExpect ω (meanOperator b outerTwo) =
        pointSixExpect ω (meanOperator b shellTwo) := by
    let z' : ℂ := match b with
      | .X => (1 / 2 : ℂ) * (z .X + z .Y)
      | .Z => z .Z
    have ho : pointSixExpect ω (meanOperator b outerTwo) = z' :=
      point_mean_of_const (pointSixExpect ω) b outerTwo z' (by decide)
        (fun p hp => hpair b p (hsub p hp))
    have hs : pointSixExpect ω (meanOperator b shellTwo) = z' :=
      point_mean_of_const (pointSixExpect ω) b shellTwo z' (by decide)
        (fun p hp => hpair b p hp)
    exact ho.trans hs.symm
  exact ⟨congrArg Complex.re (heq .X), congrArg Complex.re (heq .Z)⟩

/-- Enumerate the endpoints of the nine walks of length two. -/
lemma point_walk_sum_two (f : Site → ℝ) :
    (∑ w : Fin 2 → Fin 3,
      f ((List.ofFn w).foldl walkStep ((0, 0), false))) =
      3 * f ((0, 0), false) +
        f ((1, 0), false) + f ((-1, 0), false) +
        f ((0, 1), false) + f ((0, -1), false) +
        f ((-1, 1), false) + f ((1, -1), false) := by
  have he :
      (Finset.univ : Finset (Fin 2 → Fin 3)).val.map
        (fun w => (List.ofFn w).foldl walkStep ((0, 0), false)) =
        ((0, 0), false) ::ₘ
        ((0, 0), false) ::ₘ
        ((0, 0), false) ::ₘ
        ((1, 0), false) ::ₘ
        ((-1, 0), false) ::ₘ
        ((0, 1), false) ::ₘ
        ((0, -1), false) ::ₘ
        ((-1, 1), false) ::ₘ
        ((1, -1), false) ::ₘ 0 := by
    decide
  have hs := congrArg (fun s : Multiset Site => (s.map f).sum) he
  simp only [Multiset.map_map, Function.comp_def] at hs
  change (∑ w : Fin 2 → Fin 3,
    f ((List.ofFn w).foldl walkStep ((0, 0), false))) = _ at hs
  rw [hs]
  simp only [Multiset.map_cons, Multiset.map_zero,
    Multiset.sum_cons, Multiset.sum_zero]
  ring

/-- Enumerate the endpoints of the twenty-seven walks of length three. -/
lemma point_walk_sum_three (f : Site → ℝ) :
    (∑ w : Fin 3 → Fin 3,
      f ((List.ofFn w).foldl walkStep ((0, 0), false))) =
      5 * (f ((0, 0), true) + f ((-1, 0), true) + f ((0, -1), true)) +
        2 * (f ((-1, -1), true) + f ((-1, 1), true) + f ((1, -1), true)) +
        f ((-2, 0), true) + f ((0, -2), true) +
        f ((1, 0), true) + f ((0, 1), true) +
        f ((-2, 1), true) + f ((1, -2), true) := by
  have he :
      (Finset.univ : Finset (Fin 3 → Fin 3)).val.map
        (fun w => (List.ofFn w).foldl walkStep ((0, 0), false)) =
        ((0, 0), true) ::ₘ
        ((0, 0), true) ::ₘ
        ((0, 0), true) ::ₘ
        ((0, 0), true) ::ₘ
        ((0, 0), true) ::ₘ
        ((-1, 0), true) ::ₘ
        ((-1, 0), true) ::ₘ
        ((-1, 0), true) ::ₘ
        ((-1, 0), true) ::ₘ
        ((-1, 0), true) ::ₘ
        ((0, -1), true) ::ₘ
        ((0, -1), true) ::ₘ
        ((0, -1), true) ::ₘ
        ((0, -1), true) ::ₘ
        ((0, -1), true) ::ₘ
        ((-1, -1), true) ::ₘ
        ((-1, -1), true) ::ₘ
        ((-1, 1), true) ::ₘ
        ((-1, 1), true) ::ₘ
        ((1, -1), true) ::ₘ
        ((1, -1), true) ::ₘ
        ((-2, 0), true) ::ₘ
        ((0, -2), true) ::ₘ
        ((1, 0), true) ::ₘ
        ((0, 1), true) ::ₘ
        ((-2, 1), true) ::ₘ
        ((1, -2), true) ::ₘ 0 := by
    decide
  have hs := congrArg (fun s : Multiset Site => (s.map f).sum) he
  simp only [Multiset.map_map, Function.comp_def] at hs
  change (∑ w : Fin 3 → Fin 3,
    f ((List.ofFn w).foldl walkStep ((0, 0), false))) = _ at hs
  rw [hs]
  simp only [Multiset.map_cons, Multiset.map_zero,
    Multiset.sum_cons, Multiset.sum_zero]
  ring

/-- The remaining walk-count identities and third/fourth-shell orbit identifications. -/
lemma point_remaining_walks {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsSymmetricState Δ a ω) :
    walkMean ω .Z 2 =
        (1 / 3 : ℝ) * (1 / 4) +
          (2 / 3 : ℝ) * pointEval ω (meanOperator .Z shellTwo) ∧
    walkMean ω .Z 3 =
        (5 / 9 : ℝ) * walkMean ω .Z 1 +
          (2 / 9 : ℝ) * pointEval ω (meanOperator .Z shellThree) +
          (2 / 9 : ℝ) * pointEval ω (meanOperator .Z shellFour) := by
  obtain ⟨cX, cZ, _, _, hc, _⟩ := hω.exists_correlations
  let F : Cell → Bool → ℂ := fun d s =>
    ω (spinAt .Z ((0, 0), false) * spinAt .Z (d, s))
  let G : Site → ℝ := fun u =>
    (ω (staggeredAt .Z ((0, 0), false) * staggeredAt .Z u)).re

  have hf_false (d : Cell) : G (d, false) = (F d false).re := by
    simp [G, F, staggeredAt, Comp.axis, sublatticeSign]
  have hf_true (d : Cell) : G (d, true) = -(F d true).re := by
    simp [G, F, staggeredAt, Comp.axis, sublatticeSign,
      mul_smul_comm, point_state_smul, point_state_neg]
  have hAA0 : (F (0, 0) false).re = (1 / 4 : ℝ) := by
    norm_num [F, spinAt_mul_self, point_state_smul, ω.map_one]

  have hneg (d : Cell) : F (-d) false = F d false := by
    calc
      F (-d) false =
          ω (spinAt .Z (d, false) * spinAt .Z ((0, 0), false)) := by
        have hz : ((0, 0) : Cell) = 0 := rfl
        simpa only [F, hz, zero_add, neg_add_cancel] using
          (point_spin_translate hω .Z d ((0, 0), false) (-d, false)).symm
      _ = F d false :=
        point_spin_swap ω .Z (d, false) ((0, 0), false)

  have h₂r : F (-1, 1) false = F (1, 0) false := by
    convert point_spin_rotate hω .Z ((0, 0), false) ((1, 0), false) using 1 <;>
      norm_num [F, rotateSite]
  have h₂s : F (0, 1) false = F (1, 0) false := by
    convert point_spin_reflect hω .Z ((0, 0), false) ((1, 0), false) using 1 <;>
      norm_num [F, reflectSite]
  have h₂n₁ : F (-1, 0) false = F (1, 0) false := by
    simpa using hneg (1, 0)
  have h₂n₂ : F (0, -1) false = F (1, 0) false := by
    simpa using (hneg (0, 1)).trans h₂s
  have h₂n₃ : F (1, -1) false = F (1, 0) false := by
    simpa using (hneg (-1, 1)).trans h₂r

  have hN (α : Fin 3) : F (step α) true = (cZ : ℂ) := by
    have hz : ((0, 0) : Cell) = 0 := rfl
    simpa only [F, hz, zero_add] using (hc (0, 0) α).2.2
  have hn₀ : F (0, 0) true = (cZ : ℂ) := by
    simpa [step] using hN 0
  have hn₁ : F (-1, 0) true = (cZ : ℂ) := by
    simpa [step] using hN 1
  have hn₂ : F (0, -1) true = (cZ : ℂ) := by
    simpa [step] using hN 2

  have h₃r₁ : F (1, -1) true = F (-1, -1) true := by
    convert point_spin_rotate hω .Z ((0, 0), false) ((-1, -1), true) using 1 <;>
      norm_num [F, rotateSite]
  have h₃r₂ : F (-1, 1) true = F (-1, -1) true := by
    calc
      F (-1, 1) true = F (1, -1) true := by
        convert point_spin_rotate hω .Z ((0, 0), false) ((1, -1), true) using 1 <;>
          norm_num [F, rotateSite]
      _ = F (-1, -1) true := h₃r₁

  have h₄s : F (0, -2) true = F (-2, 0) true := by
    convert point_spin_reflect hω .Z ((0, 0), false) ((-2, 0), true) using 1 <;>
      norm_num [F, reflectSite]
  have h₄r₁ : F (1, -2) true = F (-2, 0) true := by
    convert point_spin_rotate hω .Z ((0, 0), false) ((-2, 0), true) using 1 <;>
      norm_num [F, rotateSite]
  have h₄r₂ : F (0, 1) true = F (-2, 0) true := by
    calc
      F (0, 1) true = F (1, -2) true := by
        convert point_spin_rotate hω .Z ((0, 0), false) ((1, -2), true) using 1 <;>
          norm_num [F, rotateSite]
      _ = F (-2, 0) true := h₄r₁
  have h₄r₃ : F (1, 0) true = F (-2, 0) true := by
    calc
      F (1, 0) true = F (0, -2) true := by
        convert point_spin_rotate hω .Z ((0, 0), false) ((0, -2), true) using 1 <;>
          norm_num [F, rotateSite]
      _ = F (-2, 0) true := h₄s
  have h₄r₄ : F (-2, 1) true = F (-2, 0) true := by
    calc
      F (-2, 1) true = F (1, 0) true := by
        convert point_spin_rotate hω .Z ((0, 0), false) ((1, 0), true) using 1 <;>
          norm_num [F, rotateSite]
      _ = F (-2, 0) true := h₄r₃

  have hm₂ :
      pointSixExpect ω (meanOperator .Z shellTwo) = F (1, 0) false := by
    apply point_mean_of_const (pointSixExpect ω) .Z shellTwo _ (by decide)
    intro p hp
    simp only [pairOperator, map_smul, point_expect_spin_mul]
    rw [point_second_sign p hp, point_second_spin hω .Z p hp]
    norm_num [F, smul_eq_mul]

  have hp₃ (p : Fin 6 × Fin 6) (hp : p ∈ shellThree) :
      ω (spinAt .Z (sixSites p.1) * spinAt .Z (sixSites p.2)) =
        F (-1, -1) true := by
    simp [shellThree] at hp
    rcases hp with rfl | rfl
    · change
        ω (spinAt .Z ((-1, 0), true) * spinAt .Z ((0, 1), false)) = _
      calc
        _ = ω (spinAt .Z ((0, 1), false) * spinAt .Z ((-1, 0), true)) :=
          point_spin_swap ω .Z ((-1, 0), true) ((0, 1), false)
        _ = F (-1, -1) true := by
          convert point_spin_translate hω .Z (0, 1)
            ((0, 0), false) ((-1, -1), true) using 1 <;>
            norm_num [F]
    · change
        ω (spinAt .Z ((0, -1), true) * spinAt .Z ((1, 0), false)) = _
      calc
        _ = ω (spinAt .Z ((1, 0), false) * spinAt .Z ((0, -1), true)) :=
          point_spin_swap ω .Z ((0, -1), true) ((1, 0), false)
        _ = F (-1, -1) true := by
          convert point_spin_translate hω .Z (1, 0)
            ((0, 0), false) ((-1, -1), true) using 1 <;>
            norm_num [F]

  have hp₄ (p : Fin 6 × Fin 6) (hp : p ∈ shellFour) :
      ω (spinAt .Z (sixSites p.1) * spinAt .Z (sixSites p.2)) =
        F (-2, 0) true := by
    simp [shellFour] at hp
    rcases hp with rfl | rfl
    · change
        ω (spinAt .Z ((-1, 0), true) * spinAt .Z ((1, 0), false)) = _
      calc
        _ = ω (spinAt .Z ((1, 0), false) * spinAt .Z ((-1, 0), true)) :=
          point_spin_swap ω .Z ((-1, 0), true) ((1, 0), false)
        _ = F (-2, 0) true := by
          convert point_spin_translate hω .Z (1, 0)
            ((0, 0), false) ((-2, 0), true) using 1 <;>
            norm_num [F]
    · change
        ω (spinAt .Z ((0, -1), true) * spinAt .Z ((0, 1), false)) = _
      calc
        _ = ω (spinAt .Z ((0, 1), false) * spinAt .Z ((0, -1), true)) :=
          point_spin_swap ω .Z ((0, -1), true) ((0, 1), false)
        _ = F (0, -2) true := by
          convert point_spin_translate hω .Z (0, 1)
            ((0, 0), false) ((0, -2), true) using 1 <;>
            norm_num [F]
        _ = F (-2, 0) true := h₄s

  have hs₃ : ∀ p ∈ shellThree, sixSign p = -1 := by decide
  have hs₄ : ∀ p ∈ shellFour, sixSign p = -1 := by decide
  have hm₃ :
      pointSixExpect ω (meanOperator .Z shellThree) = -F (-1, -1) true := by
    apply point_mean_of_const (pointSixExpect ω) .Z shellThree _ (by decide)
    intro p hp
    simp only [pairOperator, map_smul, point_expect_spin_mul]
    rw [hs₃ p hp, hp₃ p hp]
    norm_num [smul_eq_mul]
  have hm₄ :
      pointSixExpect ω (meanOperator .Z shellFour) = -F (-2, 0) true := by
    apply point_mean_of_const (pointSixExpect ω) .Z shellFour _ (by decide)
    intro p hp
    simp only [pairOperator, map_smul, point_expect_spin_mul]
    rw [hs₄ p hp, hp₄ p hp]
    norm_num [smul_eq_mul]

  have hm₂' :
      pointEval ω (meanOperator .Z shellTwo) = (F (1, 0) false).re :=
    congrArg Complex.re hm₂
  have hm₃' :
      pointEval ω (meanOperator .Z shellThree) = -(F (-1, -1) true).re := by
    simpa [pointEval] using congrArg Complex.re hm₃
  have hm₄' :
      pointEval ω (meanOperator .Z shellFour) = -(F (-2, 0) true).re := by
    simpa [pointEval] using congrArg Complex.re hm₄

  constructor
  · change (∑ w : Fin 2 → Fin 3,
      G ((List.ofFn w).foldl walkStep ((0, 0), false))) / (3 : ℝ) ^ 2 = _
    rw [point_walk_sum_two, hm₂']
    simp only [hf_false, hAA0, h₂r, h₂s, h₂n₁, h₂n₂, h₂n₃]
    norm_num <;> ring
  · change (∑ w : Fin 3 → Fin 3,
      G ((List.ofFn w).foldl walkStep ((0, 0), false))) / (3 : ℝ) ^ 3 = _
    rw [point_walk_sum_three, hm₃', hm₄', point_walk_one ω hc]
    simp only [hf_true, hn₀, hn₁, hn₂, h₃r₁, h₃r₂,
      h₄s, h₄r₁, h₄r₂, h₄r₃, h₄r₄, Complex.ofReal_re]
    norm_num <;> ring

/-- The remaining finite shell-orbit and walk-count identities. -/
lemma point_remaining_shells {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsSymmetricState Δ a ω) :
    walkMean ω .Z 2 =
        (1 / 3 : ℝ) * (1 / 4) +
          (2 / 3 : ℝ) * pointEval ω (meanOperator .Z shellTwo) ∧
    walkMean ω .Z 3 =
        (5 / 9 : ℝ) * walkMean ω .Z 1 +
          (2 / 9 : ℝ) * pointEval ω (meanOperator .Z shellThree) +
          (2 / 9 : ℝ) * pointEval ω (meanOperator .Z shellFour) ∧
    pointEval ω (meanOperator .X outerTwo) =
      pointEval ω (meanOperator .X shellTwo) ∧
    pointEval ω (meanOperator .Z outerTwo) =
      pointEval ω (meanOperator .Z shellTwo) := by
  obtain ⟨hw2, hw3⟩ := point_remaining_walks hω
  obtain ⟨hX, hZ⟩ := point_second_means hω
  exact ⟨hw2, hw3, hX, hZ⟩

lemma point_psd_quadratic {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (x : n → ℂ) :
    (0 : ℂ) ≤ star x ⬝ᵥ A *ᵥ x := by
  classical
  let y : n →₀ ℂ :=
    Finsupp.onFinset Finset.univ x (by
      intro i hi
      exact Finset.mem_univ i)
  have hy (i : n) : y i = x i := rfl
  have hsum (f : n → ℂ) (hf : ∀ i, y i = 0 → f i = 0) :
      (∑ i ∈ y.support, f i) = ∑ i, f i := by
    apply Finset.sum_subset (Finset.subset_univ y.support)
    intro i _ hi
    apply hf i
    simpa only [Finsupp.mem_support_iff, not_not] using hi
  have h := hA.2 y
  change (0 : ℂ) ≤
    ∑ i ∈ y.support, ∑ j ∈ y.support, star (y i) * A i j * y j at h
  have hinner (i : n) :
      (∑ j ∈ y.support, star (y i) * A i j * y j) =
        ∑ j, star (y i) * A i j * y j := by
    apply hsum
    intro j hj
    rw [hj, mul_zero]
  simp_rw [hinner] at h
  rw [hsum _ (by
    intro i hi
    simp [hi])] at h
  change (0 : ℂ) ≤ ∑ i, star (x i) * ∑ j, A i j * x j
  simpa only [hy, Finset.mul_sum, mul_assoc] using h

lemma point_diagonal_ofReal_conjTranspose {n : Type*} [DecidableEq n]
    (f : n → ℝ) :
    (diagonal (fun i => (f i : ℂ)))ᴴ = diagonal (fun i => (f i : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  · simp [h, Ne.symm h, Matrix.conjTranspose_apply, Matrix.diagonal_apply]

lemma point_hermitian_spectral {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ (V : Matrix n n ℂ) (d : n → ℝ),
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      A = V * diagonal (fun i => (d i : ℂ)) * Vᴴ := by
  have hu := Unitary.mem_iff.mp hA.eigenvectorUnitary.2
  simp only [Matrix.star_eq_conjTranspose] at hu
  refine ⟨(hA.eigenvectorUnitary : Matrix n n ℂ), hA.eigenvalues, ?_, ?_, ?_⟩
  · tauto
  · tauto
  · have hspec := hA.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using hspec

lemma point_psd_square {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ B : Matrix n n ℂ, A = Bᴴ * B := by
  classical
  obtain ⟨V, d, hV1, _, hEq⟩ := point_hermitian_spectral hA.1
  have hd : ∀ i, 0 ≤ d i := by
    intro i
    let x : n → ℂ := V *ᵥ Pi.single i 1
    have hAx : A *ᵥ x = (d i : ℂ) • x := by
      calc
        A *ᵥ x =
            (V * diagonal (fun j => (d j : ℂ)) * Vᴴ) *ᵥ
              (V *ᵥ Pi.single i 1) := by rw [hEq]
        _ = V *ᵥ
            (diagonal (fun j => (d j : ℂ)) *ᵥ
              ((Vᴴ * V) *ᵥ Pi.single i 1)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = V *ᵥ (diagonal (fun j => (d j : ℂ)) *ᵥ Pi.single i 1) := by
          rw [hV1, Matrix.one_mulVec]
        _ = V *ᵥ ((d i : ℂ) • Pi.single i 1) := by
          congr 1
          ext j
          rw [Matrix.mulVec_diagonal]
          by_cases hji : j = i <;> simp [hji, Pi.single_apply]
        _ = (d i : ℂ) • x := by
          rw [Matrix.mulVec_smul]
    have hxx : star x ⬝ᵥ x = 1 := by
      have hstar :
          star x ⬝ᵥ x =
            star (Pi.single i (1 : ℂ)) ⬝ᵥ
              (Vᴴ * V) *ᵥ Pi.single i 1 := by
        dsimp only [x]
        simp only [star_mulVec, dotProduct_mulVec, vecMul_vecMul]
      rw [hstar, hV1, Matrix.one_mulVec]
      simp [dotProduct, Pi.single_apply]
    have h1 : star x ⬝ᵥ A *ᵥ x = (d i : ℂ) := by
      rw [hAx, dotProduct_smul, hxx, smul_eq_mul, mul_one]
    have hpos : (0 : ℂ) ≤ (d i : ℂ) :=
      h1 ▸ point_psd_quadratic hA x
    have hre := (Complex.le_def.mp hpos).1
    simpa using hre
  let D : Matrix n n ℂ := diagonal (fun i => (Real.sqrt (d i) : ℂ))
  refine ⟨D * Vᴴ, ?_⟩
  have hD_herm : Dᴴ = D := point_diagonal_ofReal_conjTranspose _
  have hDD : D * D = diagonal (fun i => (d i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd i)]
  calc
    A = V * diagonal (fun i => (d i : ℂ)) * Vᴴ := hEq
    _ = V * (D * D) * Vᴴ := by rw [hDD]
    _ = (D * Vᴴ)ᴴ * (D * Vᴴ) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hD_herm, Matrix.mul_assoc]

/-- A square factorization of the already certified positive semidefinite matrix. -/
lemma point_six_square :
    ∃ B : Op (Fin 6), sixSiteOperator = star B * B := by
  obtain ⟨B, hB⟩ := point_psd_square posSemidef_sixSiteOperator
  exact ⟨B, by simpa only [Matrix.star_eq_conjTranspose] using hB⟩

lemma point_six_nonneg (ω : State) :
    0 ≤ pointEval ω sixSiteOperator := by
  obtain ⟨B, hB⟩ := point_six_square
  rw [hB]
  change 0 ≤ (ω (pointSixMap (star B * B))).re
  rw [map_mul, map_star]
  exact (ω.nonneg (pointSixMap B)).1

/-- The expectation of the six-site operator in a symmetric state. -/
theorem IsSymmetricState.expect_sixSite {Δ : ℝ} {a : Comp} {ω : State}
    (hω : IsSymmetricState Δ a ω) {cX cZ : ℝ}
    (hc : ∀ (c : Cell) (α : Fin 3),
      ω (spinAt .X (c, false) * spinAt .X (c + step α, true)) = cX ∧
      ω (spinAt .Y (c, false) * spinAt .Y (c + step α, true)) = cX ∧
      ω (spinAt .Z (c, false) * spinAt .Z (c + step α, true)) = cZ) :
    0 ≤ axisPointCap.staticValue ω .Z - (46 / 1000 + 362 / 1000 * (-cX))
      - 1919 / 1000 * (2 * (-cX) + 2 * (-cZ) - 2 / 3 * (839 / 1000)) - 1 / 25 := by
  obtain ⟨hZ, hX, hZO, hXO⟩ := point_nearest_means ω hc
  obtain ⟨hw2, hw3, hXT, hZT⟩ := point_remaining_shells hω
  have hstatic :
      axisPointCap.staticValue ω .Z =
        (249 / 1000 : ℝ) * (1 / 4) +
        (-705 / 1000 : ℝ) * (-cZ) +
        (-764 / 1000 : ℝ) *
          ((1 / 3 : ℝ) * (1 / 4) +
            (2 / 3 : ℝ) * pointEval ω (meanOperator .Z shellTwo)) +
        (2220 / 1000 : ℝ) *
          ((5 / 9 : ℝ) * (-cZ) +
            (2 / 9 : ℝ) * pointEval ω (meanOperator .Z shellThree) +
            (2 / 9 : ℝ) * pointEval ω (meanOperator .Z shellFour)) := by
    norm_num [CapData.staticValue, axisPointCap, Fin.sum_univ_succ,
      point_walk_zero, point_walk_one ω hc, hw2, hw3] <;> ring
  have hvalue :
      pointEval ω sixSiteOperator =
        axisPointCap.staticValue ω .Z - (46 / 1000 + 362 / 1000 * (-cX))
          - 1919 / 1000 *
            (2 * (-cX) + 2 * (-cZ) - 2 / 3 * (839 / 1000)) - 1 / 25 := by
    rw [hstatic]
    norm_num [sixSiteOperator, point_eval_add, point_eval_sub,
      point_eval_neg, point_eval_smul, point_eval_one,
      hZ, hX, hZO, hXO, hXT, hZT] <;> ring
  rw [← hvalue]
  exact point_six_nonneg ω

/-- The numerical part: energies, cap and target. -/
theorem point_arithmetic {Δ cX cZ ε₀ L J₀ J₁ m : ℝ} (h2 : 2 ≤ Δ) (h11 : Δ ≤ 11 / 4)
    (hX : cX ≤ 0) (hX' : |cX| ≤ 1 / 4) (hZ' : |cZ| ≤ 1 / 4)
    (henergy : 2 * cX + Δ * cZ = 2 / 3 * ε₀)
    (hceil : ε₀ ≤ ((-2 * pointX : ℚ) : ℝ) + ((-pointZ : ℚ) : ℝ) * Δ)
    (hJ₀ : J₀ ≤ ((47447270 / 1073741824 : ℚ) : ℝ)) (hJ₁ : J₁ ≤ ((392126189 / 1073741824 : ℚ) : ℝ))
    (h0 : 0 ≤ J₀) (h1 : 0 ≤ J₁)
    (hop : 0 ≤ L - (46 / 1000 + 362 / 1000 * (-cX))
      - 1919 / 1000 * (2 * (-cX) + 2 * (-cZ) - 2 / 3 * (839 / 1000)) - 1 / 25)
    (hm : L - Real.sqrt (2 / Δ) * (J₀ + J₁ * (-cX)) ≤ m) :
    1 / 25 - 1919 / 1000 * (1 / 50) < m := by
  have hΔ : 0 < Δ := by
    linarith only [h2]
  have hu0 : 0 ≤ -cX := neg_nonneg.mpr hX
  have hu1 : -cX ≤ 1 / 4 := by
    have hx := (abs_le.mp hX').1
    linarith only [hx]
  have hv1 : -cZ ≤ 1 / 4 := by
    have hz := (abs_le.mp hZ').1
    linarith only [hz]

  have hJ₀' : J₀ ≤ (45 / 1000 : ℝ) := by
    norm_num at hJ₀
    linarith only [hJ₀]
  have hJ₁' : J₁ ≤ (366 / 1000 : ℝ) := by
    norm_num at hJ₁
    linarith only [hJ₁]
  have hlinear :
      J₀ + J₁ * (-cX) ≤ 46 / 1000 + 362 / 1000 * (-cX) := by
    have hmul := mul_le_mul_of_nonneg_right hJ₁' hu0
    nlinarith only [hJ₀', hmul, hu1]
  have hnonneg : 0 ≤ J₀ + J₁ * (-cX) :=
    add_nonneg h0 (mul_nonneg h1 hu0)
  have hroot : Real.sqrt (2 / Δ) ≤ 1 := by
    calc
      Real.sqrt (2 / Δ) ≤ Real.sqrt 1 := by
        apply Real.sqrt_le_sqrt
        apply (div_le_iff₀ hΔ).2
        linarith only [h2]
      _ = 1 := Real.sqrt_one
  have hcap :
      Real.sqrt (2 / Δ) * (J₀ + J₁ * (-cX)) ≤
        46 / 1000 + 362 / 1000 * (-cX) := by
    calc
      Real.sqrt (2 / Δ) * (J₀ + J₁ * (-cX)) ≤
          1 * (J₀ + J₁ * (-cX)) :=
        mul_le_mul_of_nonneg_right hroot hnonneg
      _ = J₀ + J₁ * (-cX) := one_mul _
      _ ≤ 46 / 1000 + 362 / 1000 * (-cX) := hlinear

  have hE :
      (4 / 3 : ℝ) * (pointX : ℝ) + (2 / 3 : ℝ) * (pointZ : ℝ) * Δ ≤
        2 * (-cX) + Δ * (-cZ) := by
    push_cast at hceil
    nlinarith only [hceil, henergy]
  have hpoint :
      (839 / 1500 : ℝ) < (4 / 3 : ℝ) * ((pointX : ℝ) + (pointZ : ℝ)) := by
    norm_num [pointX, pointZ]
  have hpointZ :
      -(2 / 75 : ℝ) ≤ (2 / 3 : ℝ) * (pointZ : ℝ) - 1 / 4 := by
    norm_num [pointZ]
  have hcoeff :
      -(2 / 75 : ℝ) ≤ (2 / 3 : ℝ) * (pointZ : ℝ) - (-cZ) := by
    linarith only [hpointZ, hv1]
  have hshift :
      (Δ - 2) * (-(2 / 75 : ℝ)) ≤
        (Δ - 2) * ((2 / 3 : ℝ) * (pointZ : ℝ) - (-cZ)) :=
    mul_le_mul_of_nonneg_left hcoeff (sub_nonneg.mpr h2)
  have hdelta :
      -(1 / 50 : ℝ) ≤ (Δ - 2) * (-(2 / 75 : ℝ)) := by
    nlinarith only [h11]
  have htotal :
      (839 / 1500 : ℝ) - 1 / 50 < 2 * (-cX) + 2 * (-cZ) := by
    nlinarith only [hE, hpoint, hshift, hdelta]
  linarith only [hop, hm, hcap, htotal]

/-- **Theorem 6.2(1).** -/
theorem statement62Part1 : Statement62Part1 := by
  intro hcircuit hcheck Δ h2 h11 ω hω
  have hΔ : 0 < Δ := by
    linarith only [h2]
  have hinf : IsInfraredState Δ .Z ω :=
    IsPeriodicLimit.isInfraredState (a := .Z) (le_of_lt hΔ) hΔ hω
  obtain ⟨ω', hsym, horder⟩ := exists_symmetricState hω hinf
  obtain ⟨cX, cZ, hX', hZ', hcorr, henergy⟩ := hsym.exists_correlations
  have hX : cX ≤ 0 :=
    hsym.correlation_nonpos
      (fun c α => ⟨(hcorr c α).1, (hcorr c α).2.1⟩)

  obtain ⟨ε₀, hε₀⟩ := exists_isEnergyDensity Δ .X isPeriodicField_zero
  have hε : IsGroundEnergyDensity Δ ε₀ := hε₀
  have hceil :
      ε₀ ≤ ((-2 * pointX : ℚ) : ℝ) + ((-pointZ : ℚ) : ℝ) * Δ :=
    circuit_ceiling hcircuit hε

  have hP : ∀ y : ℝ, |y| ≤ 1 → 0 < axisPointCap.tangent y := by
    intro y hy
    norm_num [CapData.tangent, axisPointCap]
  have hsum : ∑ j, axisPointCap.weights j = 1 := by
    norm_num [axisPointCap, Fin.sum_univ_succ]

  let J₀ : ℝ := axisPointCap.bandIntegral (fun y =>
    Real.sqrt (axisPointCap.tangent y) * Real.sqrt (1 + y) /
      (4 * Real.sqrt (1 - y)))
  let J₁ : ℝ := axisPointCap.bandIntegral (fun y =>
    Real.sqrt (1 + y) /
      (4 * Real.sqrt (axisPointCap.tangent y) * Real.sqrt (1 - y)))
  have hJ₀ :
      ((46605149 / 1073741824 : ℚ) : ℝ) ≤ J₀ ∧
        J₀ ≤ ((47447270 / 1073741824 : ℚ) : ℝ) :=
    hcheck (0 : Fin 2)
  have hJ₁ :
      ((385166530 / 1073741824 : ℚ) : ℝ) ≤ J₁ ∧
        J₁ ≤ ((392126189 / 1073741824 : ℚ) : ℝ) :=
    hcheck (1 : Fin 2)
  have h0 : 0 ≤ J₀ :=
    le_trans (by norm_num) hJ₀.1
  have h1 : 0 ≤ J₁ :=
    le_trans (by norm_num) hJ₁.1

  obtain ⟨m, hm, hcap⟩ :=
    IsSymmetricState.order_ge_axisCap hΔ hsym axisPointCap hP hsum
      (fun s k => bandValue_momentMatrix_one_Z hcorr s k)
  refine ⟨m, horder m hm, ?_⟩
  exact point_arithmetic h2 h11 hX hX' hZ' (henergy ε₀ hε) hceil
    hJ₀.2 hJ₁.2 h0 h1 (hsym.expect_sixSite hcorr) hcap

end HoneycombXXZ
