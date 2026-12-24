-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.StripRoundingAuxStep

/-!
# The rounded contraction of a strip compared with the exact one
-/

@[expose] public section

open scoped Matrix
open Matrix

noncomputable section

namespace HoneycombXXZ

namespace Rounding

/-- Insertion into a sorted list of natural numbers. -/
def insertNat (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: insertNat a l

/-- A sorting function that the kernel can evaluate. -/
def sortNat : List ℕ → List ℕ
  | [] => []
  | a :: l => insertNat a (sortNat l)

theorem insertNat_eq (a : ℕ) : ∀ l : List ℕ, l.orderedInsert (· ≤ ·) a = insertNat a l
  | [] => List.orderedInsert_nil _ _
  | b :: l => by rw [List.orderedInsert_cons, insertNat, insertNat_eq a l]

theorem mergeSort_eq_sortNat (l : List ℕ) : l.mergeSort (· ≤ ·) = sortNat l := by
  refine (List.mergeSort_eq_insertionSort _ _).trans ?_
  induction l with
  | nil => exact List.insertionSort_nil _
  | cons a l ih => rw [List.insertionSort_cons, ih, insertNat_eq, sortNat]


/-! ### Exact values along the strip -/

section Chain

variable {N : ℕ} {next : Fin N → Fin N} {dim : Fin N → ℕ}
  (V : ∀ i, SiteData (Fin (dim i)) (Fin (dim (next i))))

/-- Start with `ρ` on the bond before site `i`, run through the sites of the list, take the trace. -/
def val : List Mode → (i : Fin N) → Matrix (Fin (dim i)) (Fin (dim i)) ℝ → ℝ
  | [], _, ρ => ρ.trace
  | μ :: rest, i, ρ => val rest (next i) ((V i).fwd μ ρ)

/-- The same from right to left. -/
def obs : List Mode → (i : Fin N) → Matrix (Fin (dim i)) (Fin (dim i)) ℝ
  | [], _ => 1
  | μ :: rest, i => (V i).bwd μ (obs rest (next i))

theorem ip_obs : ∀ (modes : List Mode) (i : Fin N) (ρ : Matrix (Fin (dim i)) (Fin (dim i)) ℝ),
    ip ρ (obs V modes i) = val V modes i ρ
  | [], i, ρ => by simp [ip_eq_trace, obs, val]
  | μ :: rest, i, ρ => by rw [obs, val, ← SiteData.ip_fwd, ip_obs rest]

theorem obs_swap : ∀ (modes : List Mode) (i : Fin N),
    obs V (modes.map Mode.swap) i = (obs V modes i)ᵀ
  | [], i => by simp [obs]
  | μ :: rest, i => by rw [List.map_cons, obs, obs, obs_swap rest, SiteData.bwd_transpose]

theorem opB_obs : ∀ (modes : List Mode) (i : Fin N), OpB (obs V modes i) 1
  | [], _ => opB_one
  | μ :: rest, i => (V i).opB_bwd zero_le_one (opB_obs rest _) μ

/-- The exchange of all row and column spins does not change the value on a symmetric state. -/
theorem val_swap (modes : List Mode) (i : Fin N) {ρ : Matrix (Fin (dim i)) (Fin (dim i)) ℝ}
    (hρ : ρᵀ = ρ) : val V (modes.map Mode.swap) i ρ = val V modes i ρ := by
  rw [← ip_obs, obs_swap, ← ip_obs]
  conv_lhs => rw [← hρ]
  exact ip_transpose _ _

end Chain

/-! ### The digits of the spin numbers -/

/-- The digits read by the contraction from the left. -/
def markL : List Bool → ℕ → ℕ → List (Option Bool)
  | [], _, _ => []
  | true :: rest, size, a => some (a / size % 2 == 1) :: markL rest (2 * size) a
  | false :: rest, size, a => none :: markL rest size a

/-- The digits read by the contraction from the right. -/
def markR : List Bool → ℕ → List (Option Bool)
  | [], _ => []
  | true :: rest, c => some (c / 2 ^ rest.count true % 2 == 1) :: markR rest c
  | false :: rest, c => none :: markR rest c

/-- The mode of a site from its row digit and its column digit. -/
def pairMode : Option Bool → Option Bool → Mode
  | some s, some t => .keep s t
  | _, _ => .skip

/-- The modes of all sites. -/
def zipModes (u v : List (Option Bool)) : List Mode := List.zipWith pairMode u v

theorem pairMode_swap (u v : Option Bool) : (pairMode u v).swap = pairMode v u := by
  cases u <;> cases v <;> rfl

theorem zipModes_swap (u v : List (Option Bool)) :
    (zipModes u v).map Mode.swap = zipModes v u := by
  unfold zipModes
  rw [List.map_zipWith, List.zipWith_comm]
  simp only [pairMode_swap]

theorem length_markL : ∀ (l : List Bool) (size a : ℕ), (markL l size a).length = l.length
  | [], _, _ => rfl
  | true :: rest, size, a => by simp [markL, length_markL rest]
  | false :: rest, size, a => by simp [markL, length_markL rest]

theorem markR_mod_of_dvd : ∀ (l : List Bool) (c k : ℕ), 2 ^ l.count true ∣ k →
    markR l (c % k) = markR l c
  | [], _, _, _ => rfl
  | true :: rest, c, k, hk => by
    rw [List.count_cons_self] at hk
    have h1 : 2 ^ rest.count true ∣ k := (pow_dvd_pow 2 (Nat.le_succ _)).trans hk
    have h2 : c % k / 2 ^ rest.count true % 2 = c / 2 ^ rest.count true % 2 := by
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_succ,
        Nat.mod_mod_of_dvd _ hk]
    rw [markR, markR, markR_mod_of_dvd rest c k h1, h2]
  | false :: rest, c, k, hk => by
    have h1 : 2 ^ rest.count true ∣ k := by simpa using hk
    rw [markR, markR, markR_mod_of_dvd rest c k h1]

/-! ### The computed contraction -/

/-- The error of one step. -/
def stepErr (χ β e : ℝ) : ℝ := e + 3 * β * (1 + e) + 3 * χ * Real.sqrt χ / 2 ^ 58

theorem le_stepErr {χ β e : ℝ} (hχ : 0 ≤ χ) (hβ : 0 ≤ β) (he : 0 ≤ e) : e ≤ stepErr χ β e := by
  unfold stepErr
  have h1 : 0 ≤ 3 * β * (1 + e) := by positivity
  have h2 : 0 ≤ 3 * χ * Real.sqrt χ / 2 ^ 58 := by positivity
  linarith

theorem iterate_stepErr_nonneg {χ β e : ℝ} (hχ : 0 ≤ χ) (hβ : 0 ≤ β) (he : 0 ≤ e) (k : ℕ) :
    0 ≤ (stepErr χ β)^[k] e := by
  induction k with
  | zero => exact he
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (le_stepErr hχ hβ ih)

theorem iterate_stepErr_mono {χ β e : ℝ} (hχ : 0 ≤ χ) (hβ : 0 ≤ β) (he : 0 ≤ e) {j k : ℕ}
    (hjk : j ≤ k) : (stepErr χ β)^[j] e ≤ (stepErr χ β)^[k] e := by
  induction hjk with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Nat.succ_eq_add_one, Function.iterate_succ_apply']
    exact ih.trans (le_stepErr hχ hβ (iterate_stepErr_nonneg hχ hβ he _))

section Computed

variable {W : ℕ} {D : StripInput W}
  (V : ∀ i, SiteData (Fin (D.dim i)) (Fin (D.dim (nextSite i))))

theorem push_eq (i : Fin (2 * W)) (s t : Bool) (M : Matrix (Fin (D.dim i)) (Fin (D.dim i)) ℤ) :
    D.push i s t M = pushMode (D.tensor i) (.keep s t) M := rfl

theorem pull_eq (i : Fin (2 * W)) (s t : Bool)
    (M : Matrix (Fin (D.dim (nextSite i))) (Fin (D.dim (nextSite i))) ℤ) :
    D.pull i s t M = pullMode (D.tensor i) (.keep s t) M := rfl

theorem pullRun_fst : ∀ (l : List Bool) (i : Fin (2 * W)), (D.pullRun l i).1 = 2 ^ l.count true
  | [], _ => rfl
  | true :: rest, i => by
    rw [StripInput.pullRun, List.count_cons_self, pow_succ]
    simp only [pullRun_fst rest]; ring
  | false :: rest, i => by
    rw [StripInput.pullRun]
    simp only [pullRun_fst rest]; simp

variable {χ β : ℝ} (hV : ∀ i s, (V i).T s = toR (D.tensor i s)) (hdim : ∀ i, (D.dim i : ℝ) ≤ χ)
  (hχ : 1 ≤ χ) (hb : ∀ i, (V i).b ≤ β) (hβ0 : 0 ≤ β) (hβ : β ≤ 3)

include hV hdim hχ hb hβ0 hβ

/-- The contraction from the right. -/
theorem pullRun_close : ∀ (l : List Bool) (i : Fin (2 * W)) (c d : ℕ),
    OpB (toR ((D.pullRun l i).2 c d) - obs V (zipModes (markR l c) (markR l d)) i)
      ((stepErr χ β)^[l.length] 0)
  | [], i, c, d => by
    have h : toR ((D.pullRun [] i).2 c d) - obs V (zipModes (markR [] c) (markR [] d)) i = 0 := by
      change toR (Matrix.diagonal fun _ => 2 ^ 58) - (1 : Matrix _ _ ℝ) = 0
      ext x y
      by_cases hxy : x = y
      · subst hxy; norm_num [toR]
      · simp [toR, hxy]
    rw [h]
    intro x y; simp
  | true :: rest, i, c, d => by
    have ih := pullRun_close rest (nextSite i)
    set size := (D.pullRun rest (nextSite i)).1 with hsize
    have hs : size = 2 ^ rest.count true := pullRun_fst rest _
    -- the stored half of the family is as good as the whole family
    have h1 : ∀ c d, OpB (toR (half (D.pullRun rest (nextSite i)).2 c d)
        - obs V (zipModes (markR rest c) (markR rest d)) (nextSite i))
        ((stepErr χ β)^[rest.length] 0) := fun c d => by
      unfold half
      split_ifs
      · exact ih c d
      · have h2 := (ih d c).transpose
        rwa [transpose_sub, ← toR_transpose, ← obs_swap, zipModes_swap] at h2
    have h3 := h1 (c % size) (d % size)
    rw [hs, markR_mod_of_dvd rest c _ dvd_rfl, markR_mod_of_dvd rest d _ dvd_rfl, ← hs] at h3
    have h4 := bwd_step (V i) (hV i) (by simpa using hdim i) (by simpa using hdim (nextSite i)) hχ
      (hb i) hβ (iterate_stepErr_nonneg (by linarith) hβ0 le_rfl rest.length)
      (.keep (c / size % 2 == 1) (d / size % 2 == 1)) (opB_obs V _ _) h3
    have h5 : toR ((D.pullRun (true :: rest) i).2 c d) = toR (pullMode (D.tensor i)
        (.keep (c / size % 2 == 1) (d / size % 2 == 1))
        (half (D.pullRun rest (nextSite i)).2 (c % size) (d % size))) := rfl
    have h6 : obs V (zipModes (markR (true :: rest) c) (markR (true :: rest) d)) i
        = (V i).bwd (.keep (c / size % 2 == 1) (d / size % 2 == 1))
          (obs V (zipModes (markR rest c) (markR rest d)) (nextSite i)) := by rw [hs]; rfl
    rw [List.length_cons, Function.iterate_succ_apply', h5, h6]
    exact h4
  | false :: rest, i, c, d => by
    have ih := pullRun_close rest (nextSite i) c d
    have h4 := bwd_step (V i) (hV i) (by simpa using hdim i) (by simpa using hdim (nextSite i)) hχ
      (hb i) hβ (iterate_stepErr_nonneg (by linarith) hβ0 le_rfl rest.length) .skip
      (opB_obs V _ _) ih
    rw [List.length_cons, Function.iterate_succ_apply']
    exact h4

omit hV hχ hb hβ0 hβ V in
/-- The pairing: the sum over each pair of charge sectors is rounded separately. -/
theorem pair_close (i : Fin (2 * W)) (L R : Matrix (Fin (D.dim i)) (Fin (D.dim i)) ℤ) :
    |(D.pair i L R : ℝ) / 2 ^ 58 - ip (toR L) (toR R)| ≤ χ ^ 2 / (2 * 2 ^ 58) := by
  classical
  set I := Finset.univ.image fun p : Fin (D.dim i) × Fin (D.dim i) => (D.label i p.1, D.label i p.2)
    with hI
  let z : ℤ × ℤ → ℤ := fun q =>
    ∑ x, ∑ y, if (D.label i x, D.label i y) = q then L x y * R x y else 0
  have h1 : ip (toR L) (toR R) = ∑ q ∈ I, (z q : ℝ) / 2 ^ 58 / 2 ^ 58 := by
    have h2 : ∑ q ∈ I, z q = ∑ x, ∑ y, L x y * R x y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_ite_eq, ite_eq_left]
      exact Finset.mem_image.2 ⟨(x, y), Finset.mem_univ _, rfl⟩
    rw [← Finset.sum_div, ← Finset.sum_div, ← Int.cast_sum, h2]
    push_cast
    simp only [ip, toR, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h3 : (D.pair i L R : ℝ) = ∑ q ∈ I, (roundGrid (z q) : ℝ) := by
    rw [StripInput.pair]; push_cast; rfl
  rw [h1, h3, ← Finset.sum_div, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 58), div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : |∑ q ∈ I, ((roundGrid (z q) : ℝ) - z q / 2 ^ 58)| ≤ (I.card : ℝ) * (1 / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun q _ => roundGrid_error _
  have h5 : (I.card : ℝ) ≤ χ ^ 2 := by
    have h6 : I.card ≤ D.dim i * D.dim i := by
      refine Finset.card_image_le.trans ?_
      simp
    have h7 : (I.card : ℝ) ≤ (D.dim i : ℝ) * D.dim i := by exact_mod_cast h6
    have h8 := hdim i
    have h9 : (0 : ℝ) ≤ D.dim i := Nat.cast_nonneg _
    nlinarith
  nlinarith

/-- The error of one entry. -/
def entryErr (χ E : ℝ) : ℝ := 2 * E + E ^ 2 + χ ^ 2 / (2 * 2 ^ 58)

/-- The contraction from the left and the pairing. The exact family `X` depends only on the digits
below `size`. -/
theorem contract_close {E : ℝ} (right : List Bool) (hE : (stepErr χ β)^[right.length] 0 ≤ E)
    (a b c d : ℕ) : ∀ (left : List Bool) (i : Fin (2 * W)) (size : ℕ) (F : D.Blocks i)
    (X : ℕ → ℕ → Matrix (Fin (D.dim i)) (Fin (D.dim i)) ℝ) (e : ℝ), 0 ≤ e →
    (stepErr χ β)^[left.length] e ≤ E → (∀ a b, TrB (X a b) 1) →
    (∀ a b, TrB (toR (F a b) - X a b) e) → (∀ a b, (X a b)ᵀ = X b a) →
    (∀ a b, X (a % size) (b % size) = X a b) →
    |(D.contract left right i size F a b c d : ℝ) / 2 ^ 58
        - val V (zipModes (markL left size a) (markL left size b)
            ++ zipModes (markR right c) (markR right d)) i (X a b)| ≤ entryErr χ E
  | [], i, size, F, X, e, he, heE, hX, hF, hsymm, hper => by
    have hL : TrB (toR (half F a b) - X a b) E := by
      refine TrB.mono ?_ heE
      unfold half
      split_ifs
      · exact hF a b
      · have h2 := (hF b a).transpose
        rwa [transpose_sub, ← toR_transpose, hsymm] at h2
    have hR : OpB (toR (half (D.pullRun right i).2 c d)
        - obs V (zipModes (markR right c) (markR right d)) i) E := by
      refine OpB.mono ?_ hE
      unfold half
      split_ifs
      · exact pullRun_close V hV hdim hχ hb hβ0 hβ right i c d
      · have h2 := (pullRun_close V hV hdim hχ hb hβ0 hβ right i d c).transpose
        rwa [transpose_sub, ← toR_transpose, ← obs_swap, zipModes_swap] at h2
    have hE0 : 0 ≤ E := he.trans heE
    have h1 := pair_close hdim i (half F a b) (half (D.pullRun right i).2 c d)
    set L := toR (half F a b)
    set R := toR (half (D.pullRun right i).2 c d)
    have hval : val V (zipModes (markL [] size a) (markL [] size b)
        ++ zipModes (markR right c) (markR right d)) i (X a b)
        = ip (X a b) (obs V (zipModes (markR right c) (markR right d)) i) := (ip_obs V _ i _).symm
    rw [hval]
    set Y := obs V (zipModes (markR right c) (markR right d)) i
    have h2 := hL Y 1 zero_le_one (opB_obs V _ _)
    have h3 := hX a b (R - Y) E hE0 hR
    have h4 := hL (R - Y) E hE0 hR
    have h5 : ip L R - ip (X a b) Y = ip (L - X a b) Y + ip (X a b) (R - Y)
        + ip (L - X a b) (R - Y) := by simp only [sub_ip, ip_sub]; ring
    have h6 : (D.contract [] right i size F a b c d : ℝ) / 2 ^ 58 - ip (X a b) Y
        = ((D.pair i (half F a b) (half (D.pullRun right i).2 c d) : ℤ) / 2 ^ 58 - ip L R)
          + (ip (L - X a b) Y + ip (X a b) (R - Y) + ip (L - X a b) (R - Y)) := by
      rw [← h5, StripInput.contract]; ring
    rw [h6]
    refine (abs_add_le _ _).trans ?_
    have h7 := abs_add_three (ip (L - X a b) Y) (ip (X a b) (R - Y)) (ip (L - X a b) (R - Y))
    unfold entryErr
    linarith
  | true :: rest, i, size, F, X, e, he, heE, hX, hF, hsymm, hper => by
    rw [StripInput.contract]
    have h1 : ∀ a b, TrB (toR (half F a b) - X a b) e := fun a b => by
      unfold half
      split_ifs
      · exact hF a b
      · have h2 := (hF b a).transpose
        rwa [transpose_sub, ← toR_transpose, hsymm] at h2
    refine contract_close right hE a b c d rest (nextSite i) (2 * size) (D.pushKeep i size F)
      (fun a b => (V i).fwd (.keep (a / size % 2 == 1) (b / size % 2 == 1)) (X a b))
      (stepErr χ β e) (he.trans (le_stepErr (by linarith) hβ0 he)) heE
      (fun a b => (V i).trB_fwd (hX a b) _) (fun a b => ?_) (fun a b => ?_) fun a b => ?_
    · have h3 := h1 (a % size) (b % size)
      rw [hper] at h3
      exact fwd_step (V i) (hV i) (by simpa using hdim i) (by simpa using hdim (nextSite i))
        (hb i) hβ he (.keep (a / size % 2 == 1) (b / size % 2 == 1)) (hX a b) h3
    · rw [SiteData.fwd_transpose, hsymm]; rfl
    · have h3 : ∀ a, a % (2 * size) / size % 2 = a / size % 2 := fun a => by
        rw [mul_comm, Nat.mod_mul_right_div_self, Nat.mod_mod]
      have h4 : X (a % (2 * size)) (b % (2 * size)) = X a b := by
        rw [← hper, Nat.mod_mod_of_dvd _ (Dvd.intro_left 2 rfl),
          Nat.mod_mod_of_dvd _ (Dvd.intro_left 2 rfl), hper]
      simp only [h3, h4]
  | false :: rest, i, size, F, X, e, he, heE, hX, hF, hsymm, hper => by
    rw [StripInput.contract]
    refine contract_close right hE a b c d rest (nextSite i) size (D.pushSkip i F)
      (fun a b => (V i).fwd .skip (X a b))
      (stepErr χ β e) (he.trans (le_stepErr (by linarith) hβ0 he)) heE
      (fun a b => (V i).trB_fwd (hX a b) _) (fun a b => ?_) (fun a b => ?_) fun a b => ?_
    · exact fwd_step (V i) (hV i) (by simpa using hdim i) (by simpa using hdim (nextSite i))
        (hb i) hβ he .skip (hX a b) (hF a b)
    · rw [SiteData.fwd_transpose, hsymm]; rfl
    · simp only [hper]

/-! ### The reduced density matrices -/

omit hV hdim hχ hb hβ0 hβ V in
variable (D) in
/-- The reference state on the bond before site `i`. -/
def refState (i : Fin (2 * W)) : Matrix (Fin (D.dim i)) (Fin (D.dim i)) ℝ :=
  Matrix.diagonal fun x => (D.weight i x : ℝ) / 2 ^ 58

omit hV hdim hχ hb hβ0 hβ V in
theorem trB_refState (i : Fin (2 * W)) : TrB (refState D i) 1 := fun Y k hk hY => by
  have h1 : ip (refState D i) Y = ∑ x, (D.weight i x : ℝ) / 2 ^ 58 * Y x x := by
    simp only [ip, refState, diagonal_apply, ite_mul, zero_mul]
    exact Finset.sum_congr rfl fun x _ => by simp
  have h2 : ∀ x, |Y x x| ≤ k := fun x => by
    have h := hY (Pi.single x 1) (Pi.single x 1)
    have h3 : len (Pi.single x (1 : ℝ) : Fin (D.dim i) → ℝ) = 1 := by simp [len]
    simpa [h3] using h
  have h3 : ∀ x, 0 ≤ (D.weight i x : ℝ) / 2 ^ 58 := fun x =>
    div_nonneg (by exact_mod_cast D.weight_nonneg i x) (by positivity)
  have h4 : ∑ x, (D.weight i x : ℝ) / 2 ^ 58 = 1 := by
    rw [← Finset.sum_div, div_eq_one_iff_eq (by positivity)]
    exact_mod_cast D.weight_sum i
  rw [h1]
  calc _ ≤ ∑ x, |(D.weight i x : ℝ) / 2 ^ 58 * Y x x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, (D.weight i x : ℝ) / 2 ^ 58 * k := Finset.sum_le_sum fun x _ => by
        rw [abs_mul, abs_of_nonneg (h3 x)]; exact mul_le_mul_of_nonneg_left (h2 x) (h3 x)
    _ = 1 * k := by rw [← Finset.sum_mul, h4]

omit hV hdim hχ hb hβ0 hβ V in
theorem toR_diagonal_weight (i : Fin (2 * W)) :
    toR (Matrix.diagonal (D.weight i)) = refState D i := by
  ext x y
  by_cases h : x = y <;> simp [toR, refState, h]

end Computed

/-- The spin number of the kept sites of one half, as in the definition of `reduced`. -/
def digitsOf (positions : List ℕ) (number : ℕ) (sites : List ℕ) : ℕ :=
  sites.foldr (fun p rest => number / 2 ^ positions.idxOf p % 2 + 2 * rest) 0

/-- The digit that every site from the first to the last position of a list reads from a spin
number; `sorted` is the sorted list. -/
def readDigits (positions sorted : List ℕ) (number : ℕ) : List (Option Bool) :=
  let kept := sorted.take ((sorted.length + 1) / 2)
  let back := (sorted.drop ((sorted.length + 1) / 2)).reverse
  let first := sorted.headD 0
  let cut := kept.getLastD 0
  let last := sorted.getLastD 0
  markL ((List.range (cut + 1 - first)).map fun k => decide (first + k ∈ kept)) 1
      (digitsOf positions number kept)
    ++ markR ((List.range (last - cut)).map fun k => decide (cut + 1 + k ∈ back))
      (digitsOf positions number back)

theorem zipModes_append {u v u' v' : List (Option Bool)} (h : u.length = v.length) :
    zipModes (u ++ u') (v ++ v') = zipModes u v ++ zipModes u' v' := List.zipWith_append h

/-- **Entries of the computed density matrices.** If all sites of the list lie in a window of `n`
sites, then an entry differs from the exact one by at most the entry error after `n` steps. -/
theorem reduced_close {W : ℕ} {D : StripInput W}
    (V : ∀ i, SiteData (Fin (D.dim i)) (Fin (D.dim (nextSite i)))) {χ β : ℝ}
    (hV : ∀ i s, (V i).T s = toR (D.tensor i s)) (hdim : ∀ i, (D.dim i : ℝ) ≤ χ)
    (hχ : 1 ≤ χ) (hb : ∀ i, (V i).b ≤ β) (hβ0 : 0 ≤ β) (hβ : β ≤ 3) (hW : 0 < W)
    {positions sorted : List ℕ} (hsort : positions.mergeSort (· ≤ ·) = sorted) {n : ℕ}
    (hn : sorted.getLastD 0 + 1 ≤ sorted.headD 0 + n)
    (hcut : (sorted.take ((sorted.length + 1) / 2)).getLastD 0 ≤ sorted.getLastD 0)
    (hcut' : sorted.headD 0 ≤ (sorted.take ((sorted.length + 1) / 2)).getLastD 0)
    (row col : ℕ) :
    |(D.reduced hW positions row col : ℝ) / 2 ^ 58
        - val V (zipModes (readDigits positions sorted row) (readDigits positions sorted col))
            (StripData.cellSite hW (sorted.headD 0)) (refState D _)|
      ≤ entryErr χ ((stepErr χ β)^[n] 0) := by
  have hχ0 : 0 ≤ χ := by linarith
  -- the entry for the ordered pair of numbers
  have key : ∀ row col : ℕ, |(D.contract
      ((List.range ((sorted.take ((sorted.length + 1) / 2)).getLastD 0 + 1 - sorted.headD 0)).map
        fun k => decide (sorted.headD 0 + k ∈ sorted.take ((sorted.length + 1) / 2)))
      ((List.range (sorted.getLastD 0 - (sorted.take ((sorted.length + 1) / 2)).getLastD 0)).map
        fun k => decide ((sorted.take ((sorted.length + 1) / 2)).getLastD 0 + 1 + k
          ∈ (sorted.drop ((sorted.length + 1) / 2)).reverse))
      (StripData.cellSite hW (sorted.headD 0)) 1 (fun _ _ => Matrix.diagonal (D.weight _))
      (digitsOf positions row (sorted.take ((sorted.length + 1) / 2)))
      (digitsOf positions col (sorted.take ((sorted.length + 1) / 2)))
      (digitsOf positions row (sorted.drop ((sorted.length + 1) / 2)).reverse)
      (digitsOf positions col (sorted.drop ((sorted.length + 1) / 2)).reverse) : ℝ) / 2 ^ 58
        - val V (zipModes (readDigits positions sorted row) (readDigits positions sorted col))
            (StripData.cellSite hW (sorted.headD 0)) (refState D _)|
      ≤ entryErr χ ((stepErr χ β)^[n] 0) := fun row col => by
    unfold readDigits
    simp only []
    rw [zipModes_append (by rw [length_markL, length_markL])]
    refine contract_close V hV hdim hχ hb hβ0 hβ _ ?_ _ _ _ _ _ _ 1 _
      (fun _ _ => refState D _) 0 le_rfl ?_ (fun _ _ => trB_refState _) (fun _ _ => ?_)
      (fun _ _ => ?_) fun _ _ => rfl
    · refine iterate_stepErr_mono hχ0 hβ0 le_rfl ?_
      rw [List.length_map, List.length_range]; omega
    · refine iterate_stepErr_mono hχ0 hβ0 le_rfl ?_
      rw [List.length_map, List.length_range]; omega
    · rw [toR_diagonal_weight, sub_self]
      intro Y k _ _; simp [ip]
    · rw [refState, diagonal_transpose]
  have hred : D.reduced hW positions row col = D.contract
      ((List.range ((sorted.take ((sorted.length + 1) / 2)).getLastD 0 + 1 - sorted.headD 0)).map
        fun k => decide (sorted.headD 0 + k ∈ sorted.take ((sorted.length + 1) / 2)))
      ((List.range (sorted.getLastD 0 - (sorted.take ((sorted.length + 1) / 2)).getLastD 0)).map
        fun k => decide ((sorted.take ((sorted.length + 1) / 2)).getLastD 0 + 1 + k
          ∈ (sorted.drop ((sorted.length + 1) / 2)).reverse))
      (StripData.cellSite hW (sorted.headD 0)) 1 (fun _ _ => Matrix.diagonal (D.weight _))
      (digitsOf positions (min row col) (sorted.take ((sorted.length + 1) / 2)))
      (digitsOf positions (max row col) (sorted.take ((sorted.length + 1) / 2)))
      (digitsOf positions (min row col) (sorted.drop ((sorted.length + 1) / 2)).reverse)
      (digitsOf positions (max row col) (sorted.drop ((sorted.length + 1) / 2)).reverse) := by
    subst hsort; rfl
  rw [hred]
  rcases le_total row col with h | h
  · rw [min_eq_left h, max_eq_right h]; exact key row col
  · rw [min_eq_right h, max_eq_left h]
    have h1 := key col row
    rwa [← zipModes_swap, val_swap V _ _ (by rw [refState, diagonal_transpose])] at h1

end Rounding

end HoneycombXXZ
