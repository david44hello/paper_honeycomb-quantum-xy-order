-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.StripRoundingAuxData

/-!
# Reference expectations as sums over exact strip values
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

namespace Rounding

/-! ### Sums over spin configurations -/

theorem sum_cons {R : Type*} [AddCommMonoid R] {n : ℕ} (f : (Fin (n + 1) → Bool) → R) :
    ∑ u, f u = ∑ a : Bool, ∑ u : Fin n → Bool, f (Fin.cons a u) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The mode of a site that carries the spin number `j`, or no spin. -/
def mode {K : Type*} (s t : K → Bool) : Option K → Mode
  | some j => .keep (s j) (t j)
  | none => .skip

/-- The row spin `u` and the column spin `v` contribute to the mode. -/
def Hit : Mode → Bool → Bool → Prop
  | .keep s t, u, v => u = s ∧ v = t
  | .skip, u, v => u = v

instance (μ : Mode) (u v : Bool) : Decidable (Hit μ u v) := by
  cases μ <;> unfold Hit <;> infer_instance

section Chain

variable {N : ℕ} {next : Fin N → Fin N} {dim : Fin N → ℕ}
  (V : ∀ i, SiteData (Fin (dim i)) (Fin (dim (next i))))

theorem fwd_add {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (V : SiteData m n) (μ : Mode) (X Y : Matrix m m ℝ) :
    V.fwd μ (X + Y) = V.fwd μ X + V.fwd μ Y := by
  have h : ∀ s t, V.blk s t (X + Y) = V.blk s t X + V.blk s t Y := fun s t => by
    simp only [SiteData.blk, Matrix.mul_add, Matrix.add_mul, smul_add, ip_add]
    split_ifs
    · rw [add_smul]; abel
    · simp
  cases μ with
  | keep s t => exact h s t
  | skip => simp only [SiteData.fwd, h]; abel

theorem val_add : ∀ (modes : List Mode) (i : Fin N) (X Y : Matrix (Fin (dim i)) (Fin (dim i)) ℝ),
    val V modes i (X + Y) = val V modes i X + val V modes i Y
  | [], _, _, _ => trace_add _ _
  | μ :: rest, i, X, Y => by rw [val, val, val, fwd_add, val_add rest]

/-- The value for arbitrary modes is a sum of values with all spins fixed. -/
theorem val_ofFn : ∀ {n : ℕ} (I : Fin n → Mode) (i : Fin N)
    (ρ : Matrix (Fin (dim i)) (Fin (dim i)) ℝ),
    val V (List.ofFn I) i ρ = ∑ u : Fin n → Bool, ∑ v : Fin n → Bool,
      if ∀ k, Hit (I k) (u k) (v k) then val V (List.ofFn fun k => .keep (u k) (v k)) i ρ else 0
  | 0, I, i, ρ => by simp
  | n + 1, I, i, ρ => by
    rw [List.ofFn_succ, val, sum_cons]
    have h1 : ∀ (a : Bool) (u : Fin n → Bool), (∑ v : Fin (n + 1) → Bool,
        if ∀ k, Hit (I k) ((Fin.cons a u : Fin (n + 1) → Bool) k) (v k) then
          val V (List.ofFn fun k => .keep ((Fin.cons a u : Fin (n + 1) → Bool) k) (v k)) i ρ else 0)
        = ∑ b : Bool, if Hit (I 0) a b then ∑ v : Fin n → Bool,
            if ∀ k : Fin n, Hit (I k.succ) (u k) (v k) then
              val V (List.ofFn fun k => .keep (u k) (v k)) (next i) ((V i).blk a b ρ) else 0
          else 0 := fun a u => by
      rw [sum_cons]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ]
      by_cases hb : Hit (I 0) a b
      · simp only [hb, true_and, ite_true]; rfl
      · simp only [hb, false_and, ite_false, Finset.sum_const_zero]
    simp only [h1]
    have h2 : ∀ a : Bool, (∑ u : Fin n → Bool, ∑ b : Bool, if Hit (I 0) a b then ∑ v : Fin n → Bool,
            if ∀ k : Fin n, Hit (I k.succ) (u k) (v k) then
              val V (List.ofFn fun k => .keep (u k) (v k)) (next i) ((V i).blk a b ρ) else 0
          else 0) = ∑ b : Bool, if Hit (I 0) a b then
            val V (List.ofFn fun k : Fin n => I k.succ) (next i) ((V i).blk a b ρ) else 0 := fun a => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : Hit (I 0) a b
      · simp only [hb, ite_true]; exact (val_ofFn (fun k : Fin n => I k.succ) (next i) _).symm
      · simp only [hb, ite_false, Finset.sum_const_zero]
    simp only [h2]
    cases h0 : I 0 with
    | keep s t => cases s <;> cases t <;> simp [Hit, SiteData.fwd]
    | skip => simp [Hit, SiteData.fwd, val_add, add_comm]

/-- Without kept spins the value is the trace. -/
theorem obs_skip : ∀ (n : ℕ) (i : Fin N), obs V (List.ofFn fun _ : Fin n => Mode.skip) i = 1
  | 0, i => by simp [obs]
  | n + 1, i => by
    rw [List.ofFn_succ, obs, obs_skip n, SiteData.bwd, SiteData.bk, SiteData.bk]
    simp only [Matrix.mul_one, one_mulVec, (V i).r_unit, and_self, ite_true, Bool.true_eq_false,
      ite_false, zero_smul, one_smul, add_zero]
    rw [SiteData.D, SiteData.G, smul_add]; abel

/-- The factor of one step of a matrix `A Bᵀ`. -/
def gramFactor {m n κ : Type*} [Fintype m] [Fintype n] [DecidableEq m] (V : SiteData m n) {k : ℕ}
    (E : Matrix (Fin k) m ℝ) (s : Bool) (A : Matrix m κ ℝ) : Matrix n (κ ⊕ (Fin k × κ)) ℝ :=
  fromCols (Real.sqrt V.a • ((V.T s)ᵀ * A))
    (Matrix.of fun x (q : Fin k × κ) => if s = false then V.r x * (E * A) q.1 q.2 else 0)

/-- One step of a matrix `A Bᵀ` is again of this form, with factors that depend only on one side. -/
theorem blk_gram {m n κ : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [Fintype κ] (V : SiteData m n) : ∃ (k : ℕ) (P : Bool → Matrix m κ ℝ →
      Matrix n (κ ⊕ (Fin k × κ)) ℝ), ∀ s t A B, V.blk s t (A * Bᵀ) = P s A * (P t B)ᵀ := by
  obtain ⟨k, E, hE, -⟩ := V.exists_defect_root
  refine ⟨k, gramFactor V E, fun s t A B => ?_⟩
  have h1 : ip V.D (A * Bᵀ) = ∑ q : Fin k × κ, (E * A) q.1 q.2 * (E * B) q.1 q.2 := by
    have h2 : ip V.D (A * Bᵀ) = ip (E * A) (E * B) := by
      rw [ip_eq_trace, ip_eq_trace, SiteData.D_transpose, hE, transpose_mul, ← Matrix.mul_assoc,
        trace_mul_comm, ← trace_transpose]
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [h2, ip, Fintype.sum_prod_type]
  rw [gramFactor, gramFactor, transpose_fromCols, fromCols_mul_fromRows, SiteData.blk]
  congr 1
  · have h3 : (V.T s)ᵀ * (A * Bᵀ) * V.T t = ((V.T s)ᵀ * A) * ((V.T t)ᵀ * B)ᵀ := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [h3, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt V.a_pos.le]
  · ext x y
    rw [Matrix.smul_apply, vecMulVec_apply, mul_apply, h1]
    simp only [of_apply, transpose_apply, smul_eq_mul]
    cases s <;> cases t <;> simp [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by ring

/-- The value as a function of the kept spins is a Gram matrix. -/
theorem val_gram {K : Type*} : ∀ (L : List (Option K)) (i : Fin N) (κ : Type) (_ : Fintype κ)
    (Z : (K → Bool) → Matrix (Fin (dim i)) κ ℝ), ∃ (κ' : Type) (_ : Fintype κ')
    (Y : (K → Bool) → κ' → ℝ), ∀ s t : K → Bool,
      val V (L.map (mode s t)) i (Z s * (Z t)ᵀ) = ∑ k, Y s k * Y t k
  | [], i, κ, _, Z => ⟨Fin (dim i) × κ, inferInstance, fun s q => Z s q.1 q.2, fun s t => by
      simp [val, trace, mul_apply, Fintype.sum_prod_type]⟩
  | none :: rest, i, κ, _, Z => by
    obtain ⟨k, P, hP⟩ := blk_gram (κ := κ) (V i)
    obtain ⟨κ', hκ, Y, hY⟩ := val_gram rest (next i) ((κ ⊕ (Fin k × κ)) ⊕ (κ ⊕ (Fin k × κ)))
      inferInstance fun s => fromCols (P false (Z s)) (P true (Z s))
    refine ⟨κ', hκ, Y, fun s t => ?_⟩
    rw [← hY, List.map_cons, val]
    congr 1
    change (V i).blk false false _ + (V i).blk true true _ = _
    rw [hP, hP, transpose_fromCols, fromCols_mul_fromRows]
  | some j :: rest, i, κ, _, Z => by
    obtain ⟨k, P, hP⟩ := blk_gram (κ := κ) (V i)
    obtain ⟨κ', hκ, Y, hY⟩ := val_gram rest (next i) (κ ⊕ (Fin k × κ)) inferInstance
      fun s => P (s j) (Z s)
    refine ⟨κ', hκ, Y, fun s t => ?_⟩
    rw [← hY, List.map_cons, val]
    congr 1
    exact hP _ _ _ _

end Chain

/-! ### The spins of a set of positions -/

section Positions

variable {K Q : Type*}

theorem forall_hit_iff {I : Q → Option K} {pos : K → Q} (hI : ∀ q j, I q = some j ↔ pos j = q)
    (s t : K → Bool) (u v : Q → Bool) : (∀ q, Hit (mode s t (I q)) (u q) (v q)) ↔
      s = u ∘ pos ∧ t = v ∘ pos ∧ ∀ q, q ∉ Set.range pos → u q = v q := by
  constructor
  · intro h
    have h1 : ∀ j, u (pos j) = s j ∧ v (pos j) = t j := fun j => by
      have := h (pos j); rwa [(hI _ j).2 rfl] at this
    refine ⟨funext fun j => (h1 j).1.symm, funext fun j => (h1 j).2.symm, fun q hq => ?_⟩
    have h2 := h q
    have h3 : I q = none := by
      cases h4 : I q with
      | none => rfl
      | some j => exact absurd ⟨j, (hI q j).1 h4⟩ hq
    rwa [h3] at h2
  · rintro ⟨rfl, rfl, h⟩ q
    cases h4 : I q with
    | none =>
      refine h q ?_
      rintro ⟨j, hj⟩
      rw [(hI q j).2 hj] at h4
      exact absurd h4 (by simp)
    | some j =>
      have h5 := (hI q j).1 h4
      subst h5
      exact ⟨rfl, rfl⟩

/-- The sum over the kept spins gives the embedded operator. -/
theorem sum_hit [Fintype K] [DecidableEq K] [Fintype Q] {I : Q → Option K} {pos : K → Q}
    (hI : ∀ q j, I q = some j ↔ pos j = q) (A : Op K) (u v : Q → Bool) :
    (∑ s : K → Bool, ∑ t : K → Bool,
      if ∀ q, Hit (mode s t (I q)) (u q) (v q) then A t s else 0) = embed pos A v u := by
  classical
  simp only [forall_hit_iff hI]
  by_cases h : ∀ q, q ∉ Set.range pos → u q = v q
  · rw [embed_apply_of _ _ fun q hq => (h q hq).symm,
      Finset.sum_eq_single (u ∘ pos) (fun s _ hs => by simp [hs]) (by simp),
      Finset.sum_eq_single (v ∘ pos) (fun t _ ht => by simp [ht]) (by simp)]
    exact ite_eq_left ⟨rfl, rfl, h⟩
  · rw [embed_apply_of_not _ _ fun h' => h fun q hq => (h' q hq).symm]
    exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ =>
      ite_eq_right fun h' => h h'.2.2

end Positions

section Data

variable {W : ℕ} (D : StripInput W)

/-- The exact value of a list of modes that starts with the reference state before site `i`. -/
def sval (modes : List Mode) (i : Fin (2 * W)) : ℝ := val (siteData D) modes i (refState D i)

/-- **The reduced density matrices have trace norm at most one.** -/
theorem trB_sval {K : Type*} [Fintype K] [DecidableEq K] {n : ℕ} {I : Fin n → Option K}
    {pos : K → Fin n} (hI : ∀ q j, I q = some j ↔ pos j = q) (i : Fin (2 * W)) :
    TrB (fun s t : K → Bool => sval D (List.ofFn fun q => mode s t (I q)) i) 1 := by
  obtain ⟨k, E, hE⟩ := exists_root (posSemidef_refState D i)
  obtain ⟨κ, _, Y, hY⟩ := val_gram (siteData D) (List.ofFn I) i (Fin k) inferInstance fun _ => Eᵀ
  have h1 : ∀ s t : K → Bool, sval D (List.ofFn fun q => mode s t (I q)) i = ∑ k, Y s k * Y t k :=
    fun s t => by
      rw [← hY, sval, transpose_transpose, ← hE, List.map_ofFn]; rfl
  -- the trace is one
  have h2 : ∑ s : K → Bool, sval D (List.ofFn fun q => mode s s (I q)) i = 1 := by
    have h3 : sval D (List.ofFn fun _ : Fin n => Mode.skip) i = 1 := by
      rw [sval, ← ip_obs, obs_skip]
      have h4 : ip (refState D i) 1 = ∑ x, (D.weight i x : ℝ) / 2 ^ 58 := by
        rw [ip_comm, ip_eq_trace, transpose_one, Matrix.one_mul, refState, trace_diagonal]
      rw [h4, ← Finset.sum_div, div_eq_one_iff_eq (by positivity)]
      exact_mod_cast D.weight_sum i
    rw [← h3]
    simp only [sval]
    rw [val_ofFn]
    simp only [val_ofFn (siteData D) (fun q => mode _ _ (I q))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : u = v
    · subst huv
      rw [Finset.sum_eq_single (u ∘ pos)
          (fun s _ hs => ite_eq_right fun h => hs ((forall_hit_iff hI s s u u).1 h).1) (by simp),
        ite_eq_left ((forall_hit_iff hI _ _ u u).2 ⟨rfl, rfl, fun _ _ => rfl⟩)]
      exact (ite_eq_left fun _ => rfl).symm
    · have h5 : ¬ ∀ q, u q = v q := fun h => huv (funext h)
      refine Eq.trans (Finset.sum_eq_zero fun s _ => ite_eq_right fun h => ?_)
        (ite_eq_right h5).symm
      obtain ⟨h6, h7, h8⟩ := (forall_hit_iff hI s s u v).1 h
      refine h5 fun q => ?_
      by_cases hq : q ∈ Set.range pos
      · obtain ⟨j, rfl⟩ := hq
        exact congrFun (h6.symm.trans h7) j
      · exact h8 q hq
  intro C c hc hC
  have h3 : ip (fun s t : K → Bool => sval D (List.ofFn fun q => mode s t (I q)) i) C
      = ∑ k, (fun s => Y s k) ⬝ᵥ C *ᵥ fun s => Y s k := by
    simp only [ip, h1, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h4 : ∀ F : (K → Bool) → (K → Bool) → κ → ℝ, ∑ t, ∑ s, ∑ k, F t s k
        = ∑ k, ∑ s, ∑ t, F t s k := fun F => by
      calc _ = ∑ t, ∑ k, ∑ s, F t s k := Finset.sum_congr rfl fun t _ => Finset.sum_comm
        _ = ∑ k, ∑ t, ∑ s, F t s k := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [h4]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have h4 : ∑ k, len (fun s => Y s k) ^ 2 = 1 := by
    rw [← h2]
    simp only [h1, len_sq, dotProduct]
    exact Finset.sum_comm
  rw [h3, ← h4, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have := hC (fun s => Y s k) fun s => Y s k
  rw [← sq] at this
  linarith

/-- The expectation value of an operator on consecutive spins. -/
theorem expect_eq : ∀ (n : ℕ) (i : Fin (2 * W)) (ρ : Matrix (Fin (D.dim i)) (Fin (D.dim i)) ℝ)
    (A : Op (Fin n)), (stripData D).expect n i (ρ.map Complex.ofReal) A
      = ∑ u : Fin n → Bool, ∑ v : Fin n → Bool,
          A v u * (val (siteData D) (List.ofFn fun k => .keep (u k) (v k)) i ρ : ℂ)
  | 0, i, ρ, A => by
    have h : (ρ.map Complex.ofReal).trace = (ρ.trace : ℂ) := by simp [trace]
    have h1 : (stripData D).expect 0 i (ρ.map Complex.ofReal) A
        = (ρ.map Complex.ofReal).trace * A Fin.elim0 Fin.elim0 := rfl
    refine h1.trans ?_
    rw [h, Fintype.sum_unique, Fintype.sum_unique, mul_comm]
    refine congrArg₂ (· * ·) (congrArg₂ A (Subsingleton.elim _ _) (Subsingleton.elim _ _)) ?_
    simp [val]
  | n + 1, i, ρ, A => by
    have h1 : ∀ s t : Bool, (fun x y => (stripData D).prepare i (ρ.map Complex.ofReal) (s, x) (t, y))
        = ((siteData D i).blk s t ρ).map Complex.ofReal := fun s t => by
      funext x y; exact prepare_eq D i ρ s t x y
    have h2 : (stripData D).expect (n + 1) i (ρ.map Complex.ofReal) A
        = ∑ s : Bool, ∑ t : Bool, (stripData D).expect n (nextSite i)
            (((siteData D i).blk s t ρ).map Complex.ofReal)
            fun u v => A (Fin.cons t u) (Fin.cons s v) := by
      change ∑ s : Bool, ∑ t : Bool, (stripData D).expect n (nextSite i)
        (fun x y => (stripData D).prepare i (ρ.map Complex.ofReal) (s, x) (t, y))
        (fun u v => A (Fin.cons t u) (Fin.cons s v)) = _
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by rw [← h1 s t]
    refine h2.trans ?_
    rw [sum_cons]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h3 : ∀ u : Fin n → Bool, (∑ v : Fin (n + 1) → Bool, A v (Fin.cons s u) *
        (val (siteData D) (List.ofFn fun k => .keep ((Fin.cons s u : Fin (n + 1) → Bool) k) (v k))
          i ρ : ℂ)) = ∑ t : Bool, ∑ v : Fin n → Bool, A (Fin.cons t v) (Fin.cons s u) *
        (val (siteData D) (List.ofFn fun k => .keep (u k) (v k)) (nextSite i)
          ((siteData D i).blk s t ρ) : ℂ) := fun u => by
      rw [sum_cons]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun v _ => ?_
      rw [List.ofFn_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rfl
    rw [Finset.sum_congr rfl fun u _ => h3 u, Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => expect_eq n (nextSite i) _ _

/-- **The reference expectation as a sum over the spins of the sites.** The sites are numbered by
`K`; the functions `I` and `J` say which site has a given position in the lower and in the upper
strip. -/
theorem referenceExpect_eq {K : Type} [Fintype K] [DecidableEq K] (hW : 0 < W)
    (X : Finset BrickSite) (A : Op X) (g : K ≃ X) {lo up : ℤ} {a b : ℕ}
    (hlo : sInf (positions W X false) = lo) (hup : sInf (positions W X true) = up)
    (ha : spanLength W X false = a) (hb : spanLength W X true = b)
    (I : Fin a → Option K) (J : Fin b → Option K)
    (hI : ∀ q j, I q = some j ↔ ((g j : BrickSite).2 < 0 ∧ stripPosition W (g j) = lo + (q : ℕ)))
    (hJ : ∀ q j, J q = some j ↔ (0 ≤ (g j : BrickSite).2 ∧ stripPosition W (g j) = up + (q : ℕ)))
    (hcov : ∀ j, (∃ q, I q = some j) ∨ ∃ q, J q = some j) :
    (stripData D).referenceExpect hW X A = ∑ s : K → Bool, ∑ t : K → Bool,
      A (t ∘ g.symm) (s ∘ g.symm) *
        ((sval D (List.ofFn fun q => mode s t (I q)) (StripData.cellSite hW lo)
          * sval D (List.ofFn fun q => mode s t (J q)) (StripData.cellSite hW up) : ℝ) : ℂ) := by
  classical
  subst hlo hup ha hb
  let place : X → Fin (spanLength W X false) ⊕ Fin (spanLength W X true) → Prop := fun u q =>
    match q with
    | .inl k => u.1.2 < 0 ∧ stripPosition W u.1 = sInf (positions W X false) + (k : ℕ)
    | .inr k => 0 ≤ u.1.2 ∧ stripPosition W u.1 = sInf (positions W X true) + (k : ℕ)
  have h : ∀ u : X, ∃ q, place u q := fun u => by
    obtain ⟨j, rfl⟩ := g.surjective u
    rcases hcov j with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact ⟨.inl q, (hI q j).1 hq⟩
    · exact ⟨.inr q, (hJ q j).1 hq⟩
  let f : X → Fin (spanLength W X false) ⊕ Fin (spanLength W X true) := fun u => (h u).choose
  have hf : ∀ u, place u (f u) := fun u => (h u).choose_spec
  -- the site number of a position
  have hpos : ∀ q j, Sum.elim I J q = some j ↔ f (g j) = q := fun q j => by
    have h1 := hf (g j)
    constructor
    · intro hq
      rcases q with q | q
      · have h2 := (hI q j).1 hq
        generalize f (g j) = p at h1
        rcases p with p | p
        · have h3 : (p : ℕ) = q := by have := h1.2; have := h2.2; omega
          exact congrArg Sum.inl (Fin.ext h3)
        · exact absurd h1.1 (not_le.2 h2.1)
      · have h2 := (hJ q j).1 hq
        generalize f (g j) = p at h1
        rcases p with p | p
        · exact absurd h2.1 (not_le.2 h1.1)
        · have h3 : (p : ℕ) = q := by have := h1.2; have := h2.2; omega
          exact congrArg Sum.inr (Fin.ext h3)
    · rintro rfl
      generalize f (g j) = p at h1
      rcases p with p | p
      · exact (hI p j).2 h1
      · exact (hJ p j).2 h1
  let A' : Op K := fun s t => A (s ∘ g.symm) (t ∘ g.symm)
  have hemb : ∀ U V, embed (fun j => f (g j)) A' U V = embed f A U V := fun U V => by
    have hr : Set.range (fun j => f (g j)) = Set.range f := g.surjective.range_comp f
    by_cases hUV : ∀ q, q ∉ Set.range f → U q = V q
    · refine (embed_apply_of _ A' (by rwa [hr])).trans ((congrArg₂ A ?_ ?_).trans
        (embed_apply_of f A hUV).symm) <;> funext u <;> simp
    · exact (embed_apply_of_not _ A' (by rwa [hr])).trans (embed_apply_of_not f A hUV).symm
  have h0 : (stripData D).referenceExpect hW X A
      = (stripData D).expect _ (StripData.cellSite hW (sInf (positions W X false)))
        ((refState D _).map Complex.ofReal) fun u v =>
          (stripData D).expect _ (StripData.cellSite hW (sInf (positions W X true)))
            ((refState D _).map Complex.ofReal) fun u' v' =>
              embed f A (Sum.elim u u') (Sum.elim v v') := by
    rw [← referenceState_eq, ← referenceState_eq]
    unfold StripData.referenceExpect
    simp only []
    congr 1
    funext u v
    congr 1
    funext u' v'
    exact dite_eq_left h
  refine h0.trans ((expect_eq D _ _ _ _).trans ?_)
  refine (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    congrArg (· * _) (expect_eq D _ _ _ _)).trans ?_
  -- expand the values on the right-hand side
  have h1 : ∀ s t : K → Bool,
      ((sval D (List.ofFn fun q => mode s t (I q)) (StripData.cellSite hW _)
        * sval D (List.ofFn fun q => mode s t (J q)) (StripData.cellSite hW _) : ℝ) : ℂ)
      = ∑ u, ∑ v, ∑ u', ∑ v', if ∀ q, Hit (mode s t (Sum.elim I J q)) (Sum.elim u u' q) (Sum.elim v v' q)
          then (val (siteData D) (List.ofFn fun k => .keep (u k) (v k))
              (StripData.cellSite hW (sInf (positions W X false))) (refState D _) : ℂ)
            * (val (siteData D) (List.ofFn fun k => .keep (u' k) (v' k))
              (StripData.cellSite hW (sInf (positions W X true))) (refState D _) : ℂ) else 0 :=
    fun s t => by
      rw [sval, sval, val_ofFn, val_ofFn, Finset.sum_mul, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun v' _ => ?_
      simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr]
      by_cases h2 : ∀ q, Hit (mode s t (I q)) (u q) (v q)
      · by_cases h3 : ∀ q, Hit (mode s t (J q)) (u' q) (v' q)
        · rw [ite_eq_left h2, ite_eq_left h3, ite_eq_left ⟨h2, h3⟩]; push_cast; rfl
        · rw [ite_eq_right h3, mul_zero, Complex.ofReal_zero]
          exact (ite_eq_right fun h4 => h3 h4.2).symm
      · rw [ite_eq_right h2, zero_mul, Complex.ofReal_zero]
        exact (ite_eq_right fun h4 => h2 h4.1).symm
  simp only [h1, Finset.mul_sum, Finset.sum_mul]
  -- exchange the sums
  have h5 : ∀ {S U V U' V' : Type} [Fintype S] [Fintype U] [Fintype V] [Fintype U'] [Fintype V']
      (F : S → S → U → V → U' → V' → ℂ), ∑ s, ∑ t, ∑ u, ∑ v, ∑ u', ∑ v', F s t u v u' v'
        = ∑ u, ∑ v, ∑ u', ∑ v', ∑ s, ∑ t, F s t u v u' v' := by
    intro S U V U' V' _ _ _ _ _ F
    calc _ = ∑ p : S × S, ∑ q : U × V × U' × V', F p.1 p.2 q.1 q.2.1 q.2.2.1 q.2.2.2 := by
          simp only [Fintype.sum_prod_type]
      _ = ∑ q : U × V × U' × V', ∑ p : S × S, F p.1 p.2 q.1 q.2.1 q.2.2.1 q.2.2.2 :=
          Finset.sum_comm
      _ = _ := by simp only [Fintype.sum_prod_type]
  rw [h5]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => ?_
  rw [← hemb, ← sum_hit hpos A', Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · simp only [A']; ring
  · simp

end Data

end Rounding

end HoneycombXXZ
