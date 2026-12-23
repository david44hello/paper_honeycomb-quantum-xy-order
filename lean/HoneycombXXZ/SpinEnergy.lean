-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.MatrixEnergy

/-!
# Ground-state energies of spin systems: embeddings, product states, spin operators
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace HoneycombXXZ

private lemma re_sum_eq {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma normSq_zero {n : Type*} [Fintype n] : normSq (0 : n → ℂ) = 0 := by
  simp [normSq]

private lemma energy_zero {n : Type*} [Fintype n] (M : Matrix n n ℂ) :
    energy M (0 : n → ℂ) = 0 := by
  simp [energy]

private lemma energy_add {n : Type*} [Fintype n] (M N : Matrix n n ℂ) (v : n → ℂ) :
    energy (M + N) v = energy M v + energy N v := by
  rw [energy, energy, energy, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

private lemma normSq_smul {n : Type*} [Fintype n] (c : ℂ) (v : n → ℂ) :
    normSq (c • v) = (star c * c).re * normSq v := by
  have h : star (c • v) ⬝ᵥ (c • v) = (star c * c) * (star v ⬝ᵥ v) := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have him : (star c * c).im = 0 := by
    simp [Complex.star_def, Complex.mul_im]
    ring
  rw [normSq, h, Complex.mul_re, him, zero_mul, sub_zero]
  rfl

private lemma energy_smul {n : Type*} [Fintype n] (M : Matrix n n ℂ) (c : ℂ) (v : n → ℂ) :
    energy M (c • v) = (star c * c).re * energy M v := by
  have h : star (c • v) ⬝ᵥ (M *ᵥ (c • v)) = (star c * c) * (star v ⬝ᵥ (M *ᵥ v)) := by
    rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have him : (star c * c).im = 0 := by
    simp [Complex.star_def, Complex.mul_im]
    ring
  rw [energy, h, Complex.mul_re, him, zero_mul, sub_zero]
  rfl

private lemma star_mulVec_dotProduct {n : Type*} [Fintype n] (M : Matrix n n ℂ)
    (v u : n → ℂ) : star (M *ᵥ v) ⬝ᵥ u = star v ⬝ᵥ (Mᴴ *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

private lemma smul_one_mulVec {n : Type*} [Fintype n] [DecidableEq n] (r : ℂ) (v : n → ℂ) :
    (r • (1 : Matrix n n ℂ)) *ᵥ v = r • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · intro h
    exact absurd (Finset.mem_univ i) h

private lemma abs_energy_le_of_sq_eq {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℂ} (hS : S.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hSq : S * S = ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)) (v : n → ℂ) :
    |energy S v| ≤ c * normSq v := by
  have hquad : ∀ t : ℝ, 0 ≤ (c ^ 2 + t ^ 2) * normSq v + 2 * t * energy S v := by
    intro t
    have hnn : 0 ≤ normSq (S *ᵥ v + (t : ℂ) • v) := normSq_nonneg _
    have hcalc : star (S *ᵥ v + (t : ℂ) • v) ⬝ᵥ (S *ᵥ v + (t : ℂ) • v) =
        (((c ^ 2 + t ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ v)) +
        (((2 * t : ℝ) : ℂ) * (star v ⬝ᵥ (S *ᵥ v))) := by
      have hst : star ((t : ℂ) • v) = (t : ℂ) • star v := by
        rw [star_smul, Complex.star_def, Complex.conj_ofReal]
      rw [star_add, hst, add_dotProduct, dotProduct_add, dotProduct_add]
      rw [smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul]
      rw [star_mulVec_dotProduct, star_mulVec_dotProduct, show Sᴴ = S from hS]
      rw [Matrix.mulVec_mulVec, hSq, smul_one_mulVec, dotProduct_smul]
      simp only [smul_eq_mul]
      push_cast
      ring
    have hre : normSq (S *ᵥ v + (t : ℂ) • v) =
        (c ^ 2 + t ^ 2) * normSq v + 2 * t * energy S v := by
      rw [normSq, hcalc]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, energy, normSq]
    linarith
  have h1 := hquad c
  have h2 := hquad (-c)
  have hpos : 0 < 2 * c := by linarith
  rw [abs_le]
  constructor
  · exact le_of_mul_le_mul_left
      (by linarith [show (c ^ 2 + c ^ 2) * normSq v = 2 * c * (c * normSq v) by ring] :
        2 * c * -(c * normSq v) ≤ 2 * c * energy S v) hpos
  · exact le_of_mul_le_mul_left
      (by linarith [show (c ^ 2 + (-c) ^ 2) * normSq v = 2 * c * (c * normSq v) by ring] :
        2 * c * energy S v ≤ 2 * c * (c * normSq v)) hpos

open Classical in
private def splitEquiv {W V : Type*} {f : W → V} (hf : Function.Injective f) :
    (V → Bool) ≃ (W → Bool) × ({y : V // y ∉ Set.range f} → Bool) where
  toFun s := (s ∘ f, fun y => s y.1)
  invFun p y := if h : ∃ x, f x = y then p.1 h.choose else p.2 ⟨y, h⟩
  left_inv s := by
    ext y
    by_cases h : ∃ x, f x = y
    · simp only [dif_pos h, Function.comp_apply]
      exact congrArg s h.choose_spec
    · simp only [dif_neg h]
  right_inv := fun ⟨a, r⟩ => by
    apply Prod.ext
    · ext x
      have hex : ∃ x', f x' = f x := ⟨x, rfl⟩
      simp only [Function.comp_apply, dif_pos hex]
      exact congrArg a (hf hex.choose_spec)
    · ext ⟨y, hy⟩
      have hnot : ¬ ∃ x, f x = y := hy
      simp only [dif_neg hnot]

private lemma splitEquiv_symm_comp {W V : Type*} {f : W → V} (hf : Function.Injective f)
    (a : W → Bool) (r : {y : V // y ∉ Set.range f} → Bool) :
    (splitEquiv hf).symm (a, r) ∘ f = a :=
  congrArg Prod.fst ((splitEquiv hf).apply_symm_apply (a, r))

private lemma splitEquiv_symm_off {W V : Type*} {f : W → V} (hf : Function.Injective f)
    (a : W → Bool) (r : {y : V // y ∉ Set.range f} → Bool)
    {y : V} (hy : y ∉ Set.range f) :
    (splitEquiv hf).symm (a, r) y = r ⟨y, hy⟩ :=
  congrFun (congrArg Prod.snd ((splitEquiv hf).apply_symm_apply (a, r))) ⟨y, hy⟩

private lemma normSq_eq_sum_slices {W V : Type*} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V]
    {f : W → V} (hf : Function.Injective f)
    [Fintype {y : V // y ∉ Set.range f}] (v : (V → Bool) → ℂ) :
    normSq v = ∑ r : ({y : V // y ∉ Set.range f} → Bool),
      normSq (fun x => v ((splitEquiv hf).symm (x, r))) := by
  have hsum : star v ⬝ᵥ v = ∑ r : ({y : V // y ∉ Set.range f} → Bool),
      star (fun x => v ((splitEquiv hf).symm (x, r))) ⬝ᵥ
        (fun x => v ((splitEquiv hf).symm (x, r))) := by
    simp only [dotProduct, Pi.star_apply]
    rw [← Fintype.sum_equiv (splitEquiv hf).symm
      (fun p => star (v ((splitEquiv hf).symm p)) * v ((splitEquiv hf).symm p))
      (fun s => star (v s) * v s) (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [normSq, hsum, re_sum_eq]
  rfl

private lemma energy_embed_eq_sum_slices {W V : Type*} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V]
    {f : W → V} (hf : Function.Injective f)
    [Fintype {y : V // y ∉ Set.range f}] (A : Op W) (v : (V → Bool) → ℂ) :
    energy (embed f A) v = ∑ r : ({y : V // y ∉ Set.range f} → Bool),
      energy A (fun x => v ((splitEquiv hf).symm (x, r))) := by
  have hsum : star v ⬝ᵥ (embed f A *ᵥ v) = ∑ r : ({y : V // y ∉ Set.range f} → Bool),
      star (fun x => v ((splitEquiv hf).symm (x, r))) ⬝ᵥ
        (A *ᵥ (fun x => v ((splitEquiv hf).symm (x, r)))) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [← Fintype.sum_equiv (splitEquiv hf).symm
      (fun p => star (v ((splitEquiv hf).symm p)) *
        ∑ t : V → Bool, embed f A ((splitEquiv hf).symm p) t * v t)
      (fun s => star (v s) * ∑ t : V → Bool, embed f A s t * v t) (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [← Fintype.sum_equiv (splitEquiv hf).symm
      (fun q => embed f A ((splitEquiv hf).symm (a, r)) ((splitEquiv hf).symm q) *
        v ((splitEquiv hf).symm q))
      (fun t => embed f A ((splitEquiv hf).symm (a, r)) t * v t) (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun b _ => ?_
      have hagree : ∀ y, y ∉ Set.range f →
          (splitEquiv hf).symm (a, r) y = (splitEquiv hf).symm (b, r) y := fun y hy => by
        rw [splitEquiv_symm_off hf a r hy, splitEquiv_symm_off hf b r hy]
      rw [embed_apply_of f A hagree, splitEquiv_symm_comp, splitEquiv_symm_comp]
    · intro r' _ hr'
      apply Finset.sum_eq_zero
      intro b _
      have hnot : ¬ ∀ y, y ∉ Set.range f →
          (splitEquiv hf).symm (a, r) y = (splitEquiv hf).symm (b, r') y := by
        intro hagree
        apply hr'
        ext ⟨y, hy⟩
        have h := hagree y hy
        rw [splitEquiv_symm_off hf a r hy, splitEquiv_symm_off hf b r' hy] at h
        exact h.symm
      rw [embed_apply_of_not f A hnot, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ r) h
  rw [energy, hsum, re_sum_eq]
  rfl

open Classical in
private def liftVec {W V : Type*} (f : W → V) (w : (W → Bool) → ℂ) : (V → Bool) → ℂ :=
  fun s => if ∀ y, y ∉ Set.range f → s y = false then w (s ∘ f) else 0

private lemma liftVec_slice_false {W V : Type*} {f : W → V} (hf : Function.Injective f)
    (w : (W → Bool) → ℂ) :
    (fun x => liftVec f w ((splitEquiv hf).symm (x, fun _ => false))) = w := by
  ext x
  simp only [liftVec]
  have hcond : ∀ y, y ∉ Set.range f → (splitEquiv hf).symm (x, fun _ => false) y = false :=
    fun y hy => splitEquiv_symm_off hf x (fun _ => false) hy
  rw [if_pos hcond, splitEquiv_symm_comp]

private lemma liftVec_slice_ne {W V : Type*} {f : W → V} (hf : Function.Injective f)
    (w : (W → Bool) → ℂ) {r : {y : V // y ∉ Set.range f} → Bool}
    (hr : r ≠ fun _ => false) :
    (fun x => liftVec f w ((splitEquiv hf).symm (x, r))) = 0 := by
  ext x
  simp only [liftVec, Pi.zero_apply]
  have hnot : ¬ ∀ y, y ∉ Set.range f → (splitEquiv hf).symm (x, r) y = false := by
    intro hcond
    apply hr
    ext ⟨y, hy⟩
    rw [← splitEquiv_symm_off hf x r hy]
    exact hcond y hy
  rw [if_neg hnot]

private lemma normSq_liftVec {W V : Type*} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V]
    {f : W → V} (hf : Function.Injective f) (w : (W → Bool) → ℂ) :
    normSq (liftVec f w) = normSq w := by
  classical
  rw [normSq_eq_sum_slices hf]
  rw [Finset.sum_eq_single (fun _ => false)]
  · rw [liftVec_slice_false]
  · intro r _ hr
    rw [liftVec_slice_ne hf w hr, normSq_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma energy_embed_liftVec {W V : Type*} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V]
    {f : W → V} (hf : Function.Injective f) (A : Op W) (w : (W → Bool) → ℂ) :
    energy (embed f A) (liftVec f w) = energy A w := by
  classical
  rw [energy_embed_eq_sum_slices hf]
  rw [Finset.sum_eq_single (fun _ => false)]
  · rw [liftVec_slice_false]
  · intro r _ hr
    rw [liftVec_slice_ne hf w hr, energy_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

open Classical in
private def prodState {U V W : Type*} (f : W → V) (g : U → V)
    (a : (W → Bool) → ℂ) (b : (U → Bool) → ℂ) : (V → Bool) → ℂ :=
  fun s => if ∀ y, y ∉ Set.range f → y ∉ Set.range g → s y = false then
    a (s ∘ f) * b (s ∘ g)
  else 0

private lemma prodState_comm {U V W : Type*} (f : W → V) (g : U → V)
    (a : (W → Bool) → ℂ) (b : (U → Bool) → ℂ) :
    prodState f g a b = prodState g f b a := by
  ext s
  simp only [prodState]
  have hiff : (∀ y, y ∉ Set.range f → y ∉ Set.range g → s y = false) ↔
      (∀ y, y ∉ Set.range g → y ∉ Set.range f → s y = false) :=
    ⟨fun h y hg hf => h y hf hg, fun h y hf hg => h y hg hf⟩
  by_cases h1 : ∀ y, y ∉ Set.range f → y ∉ Set.range g → s y = false
  · rw [if_pos h1, if_pos (hiff.mp h1), mul_comm]
  · rw [if_neg h1, if_neg (mt hiff.mpr h1)]

private def restrictDisjoint {U V W : Type*} {f : W → V} {g : U → V}
    (hfg : ∀ w u, f w ≠ g u) : U → {y : V // y ∉ Set.range f} :=
  fun u => ⟨g u, by rintro ⟨w, hw⟩; exact hfg w u hw⟩

private lemma prodState_slice {U V W : Type*} {f : W → V} {g : U → V}
    (hf : Function.Injective f) (hfg : ∀ w u, f w ≠ g u)
    (a : (W → Bool) → ℂ) (b : (U → Bool) → ℂ)
    (r : {y : V // y ∉ Set.range f} → Bool) :
    (fun x => prodState f g a b ((splitEquiv hf).symm (x, r))) =
      liftVec (restrictDisjoint hfg) b r • a := by
  ext x
  simp only [prodState, liftVec, Pi.smul_apply, smul_eq_mul]
  have hiff : (∀ y, y ∉ Set.range f → y ∉ Set.range g → (splitEquiv hf).symm (x, r) y = false) ↔
      (∀ z : {y : V // y ∉ Set.range f}, z ∉ Set.range (restrictDisjoint hfg) → r z = false) := by
    constructor
    · intro h1 z hz
      have hzg : z.1 ∉ Set.range g := by
        rintro ⟨u, hu⟩
        exact hz ⟨u, Subtype.ext hu⟩
      rw [← splitEquiv_symm_off hf x r z.2]
      exact h1 z.1 z.2 hzg
    · intro h2 y hyf hyg
      have hy' : (⟨y, hyf⟩ : {y : V // y ∉ Set.range f}) ∉ Set.range (restrictDisjoint hfg) := by
        rintro ⟨u, hu⟩
        exact hyg ⟨u, congrArg Subtype.val hu⟩
      rw [splitEquiv_symm_off hf x r hyf]
      exact h2 ⟨y, hyf⟩ hy'
  by_cases h1 : ∀ y, y ∉ Set.range f → y ∉ Set.range g → (splitEquiv hf).symm (x, r) y = false
  · rw [if_pos h1, if_pos (hiff.mp h1)]
    have hcomp1 : (splitEquiv hf).symm (x, r) ∘ f = x := splitEquiv_symm_comp hf x r
    have hcomp2 : (splitEquiv hf).symm (x, r) ∘ g = r ∘ restrictDisjoint hfg := by
      ext u
      exact splitEquiv_symm_off hf x r (restrictDisjoint hfg u).2
    rw [hcomp1, hcomp2, mul_comm]
  · rw [if_neg h1, if_neg (mt hiff.mpr h1), zero_mul]

private lemma normSq_prodState {U V W : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {f : W → V} {g : U → V} (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ w u, f w ≠ g u) (a : (W → Bool) → ℂ) (b : (U → Bool) → ℂ) :
    normSq (prodState f g a b) = normSq b * normSq a := by
  classical
  have hg' : Function.Injective (restrictDisjoint hfg) :=
    fun u₁ u₂ h => hg (congrArg Subtype.val h)
  rw [normSq_eq_sum_slices hf]
  have hslice : ∀ r : {y : V // y ∉ Set.range f} → Bool,
      (fun x => prodState f g a b ((splitEquiv hf).symm (x, r))) =
        liftVec (restrictDisjoint hfg) b r • a :=
    prodState_slice hf hfg a b
  simp_rw [hslice, normSq_smul]
  rw [← Finset.sum_mul]
  congr 1
  rw [← re_sum_eq]
  simpa only [normSq, dotProduct, Pi.star_apply] using normSq_liftVec hg' b

private lemma energy_embed_prodState {U V W : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {f : W → V} {g : U → V} (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ w u, f w ≠ g u) (A : Op W) (a : (W → Bool) → ℂ) (b : (U → Bool) → ℂ) :
    energy (embed f A) (prodState f g a b) = normSq b * energy A a := by
  classical
  have hg' : Function.Injective (restrictDisjoint hfg) :=
    fun u₁ u₂ h => hg (congrArg Subtype.val h)
  rw [energy_embed_eq_sum_slices hf]
  have hslice : ∀ r : {y : V // y ∉ Set.range f} → Bool,
      (fun x => prodState f g a b ((splitEquiv hf).symm (x, r))) =
        liftVec (restrictDisjoint hfg) b r • a :=
    prodState_slice hf hfg a b
  simp_rw [hslice, energy_smul]
  rw [← Finset.sum_mul]
  congr 1
  rw [← re_sum_eq]
  simpa only [normSq, dotProduct, Pi.star_apply] using normSq_liftVec hg' b

private lemma spinMatrix_conjTranspose (a : Axis) (b c : Bool) :
    star (spinMatrix a c b) = spinMatrix a b c := by
  cases a <;> cases b <;> cases c <;>
    simp [spinMatrix, Complex.star_def] <;> ring

private lemma sum_bool_eq {M : Type*} [AddCommMonoid M] (f : Bool → M) :
    ∑ b : Bool, f b = f false + f true := by
  have h : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [h, Finset.sum_pair (by decide)]

private lemma spinMatrix_mul_self (a : Axis) (b c : Bool) :
    ∑ d : Bool, spinMatrix a b d * spinMatrix a d c = if b = c then (1 / 4 : ℂ) else 0 := by
  rw [sum_bool_eq]
  cases a <;> cases b <;> cases c <;> simp [spinMatrix]
  all_goals first
    | (norm_num; done)
    | (calc _ = -(Complex.I * Complex.I) / 4 := by ring
            _ = 1 / 4 := by rw [Complex.I_mul_I]; norm_num
            _ = 4⁻¹ := by rw [one_div])

private def spinOp1 (a : Axis) : Op Unit :=
  fun s t => spinMatrix a (s ()) (t ())

private lemma spin_apply_of {V : Type*} {a : Axis} {u : V} {s t : V → Bool}
    (h : ∀ v, v ≠ u → s v = t v) :
    spin a u s t = spinMatrix a (s u) (t u) :=
  embed_apply_of (fun _ : Unit => u) (spinOp1 a) fun v hv =>
    h v fun hvu => hv ⟨(), hvu.symm⟩

private lemma spin_apply_of_not {V : Type*} {a : Axis} {u : V} {s t : V → Bool}
    (h : ¬ ∀ v, v ≠ u → s v = t v) :
    spin a u s t = 0 :=
  embed_apply_of_not (fun _ : Unit => u) (spinOp1 a) fun h' =>
    h fun v hvu => h' v fun ⟨_, hu⟩ => hvu hu.symm

private lemma spin_mul_spin_apply {V : Type*} [Fintype V] [DecidableEq V]
    {a b : Axis} {u w : V} (huw : u ≠ w) (s t : V → Bool) :
    (spin a u * spin b w) s t =
      if ∀ v, v ≠ u → v ≠ w → s v = t v then
        spinMatrix a (s u) (t u) * spinMatrix b (s w) (t w)
      else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hst
  · let r0 : V → Bool := fun v => if v = u then t u else s v
    rw [Finset.sum_eq_single r0]
    · have h1 : ∀ v, v ≠ u → s v = r0 v := fun v hv => by simp [r0, hv]
      have h2 : ∀ v, v ≠ w → r0 v = t v := fun v hv => by
        by_cases hvu : v = u
        · subst hvu
          simp [r0]
        · simp [r0, hvu, hst v hvu hv]
      rw [spin_apply_of h1, spin_apply_of h2]
      simp [r0, huw.symm]
    · intro r _ hr
      by_cases h1 : ∀ v, v ≠ u → s v = r v
      · by_cases h2 : ∀ v, v ≠ w → r v = t v
        · exfalso
          apply hr
          ext v
          by_cases hvu : v = u
          · subst hvu
            simp [r0]
            exact h2 v huw
          · simp [r0, hvu]
            exact (h1 v hvu).symm
        · rw [spin_apply_of_not h2, mul_zero]
      · rw [spin_apply_of_not h1, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ r0) h
  · apply Finset.sum_eq_zero
    intro r _
    by_cases h1 : ∀ v, v ≠ u → s v = r v
    · have h2 : ¬ ∀ v, v ≠ w → r v = t v := by
        intro h2
        exact hst fun v hvu hvw => (h1 v hvu).trans (h2 v hvw)
      rw [spin_apply_of_not h2, mul_zero]
    · rw [spin_apply_of_not h1, zero_mul]

private lemma spin_isHermitian_aux {V : Type*} (a : Axis) (u : V) :
    (spin a u).IsHermitian := by
  change (embed (fun _ : Unit => u) (spinOp1 a))ᴴ = embed (fun _ : Unit => u) (spinOp1 a)
  rw [← embed_conjTranspose]
  congr 1
  ext s t
  rw [Matrix.conjTranspose_apply]
  exact spinMatrix_conjTranspose a (s ()) (t ())

private lemma spin_mul_self_aux {V : Type*} [Fintype V] [DecidableEq V] (a : Axis) (u : V) :
    spin a u * spin a u = (1 / 4 : ℂ) • (1 : Op V) := by
  have hf : Function.Injective (fun _ : Unit => u) := fun _ _ _ => Subsingleton.elim _ _
  change embed (fun _ : Unit => u) (spinOp1 a) * embed (fun _ : Unit => u) (spinOp1 a) =
    (1 / 4 : ℂ) • (1 : Op V)
  rw [← embed_mul hf, ← embed_one (fun _ : Unit => u), ← embed_smul]
  congr 1
  ext s t
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  let e : (Unit → Bool) ≃ Bool :=
    ⟨fun r => r (), fun b _ => b, fun r => funext fun x => by cases x; rfl, fun _ => rfl⟩
  have hmul : ∑ r : Unit → Bool, spinOp1 a s r * spinOp1 a r t =
      if s () = t () then (1 / 4 : ℂ) else 0 :=
    (Fintype.sum_equiv e
      (fun r => spinOp1 a s r * spinOp1 a r t)
      (fun d => spinMatrix a (s ()) d * spinMatrix a d (t ()))
      (fun _ => rfl)).trans (spinMatrix_mul_self a (s ()) (t ()))
  refine hmul.trans ?_
  by_cases hst : s = t
  · subst hst
    simp
  · have hne : s () ≠ t () := fun h => hst (funext fun x => by cases x; exact h)
    simp [hst, hne]

private lemma spin_commute_aux {V : Type*} [Fintype V] [DecidableEq V]
    {a b : Axis} {u w : V} (huw : u ≠ w) :
    spin a u * spin b w = spin b w * spin a u := by
  ext s t
  rw [spin_mul_spin_apply huw, spin_mul_spin_apply huw.symm]
  by_cases h : ∀ v, v ≠ u → v ≠ w → s v = t v
  · have h' : ∀ v, v ≠ w → v ≠ u → s v = t v := fun v hvw hvu => h v hvu hvw
    rw [if_pos h, if_pos h', mul_comm]
  · have h' : ¬ ∀ v, v ≠ w → v ≠ u → s v = t v := fun h' => h fun v hvu hvw => h' v hvw hvu
    rw [if_neg h, if_neg h']

section Embed

variable {U V W : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W]

/-- The identity on additional sites does not change the ground-state energy. -/
theorem groundEnergy_embed {f : W → V} (hf : Function.Injective f) (A : Op W) :
    groundEnergy (embed f A) = groundEnergy A := by
  classical
  apply le_antisymm
  · obtain ⟨w, hw_norm, hw_en⟩ := exists_groundVector A
    have hle := groundEnergy_mul_le (embed f A) (liftVec f w)
    rw [normSq_liftVec hf, energy_embed_liftVec hf, hw_norm, hw_en, mul_one] at hle
    exact hle
  · apply le_groundEnergy
    intro v
    rw [normSq_eq_sum_slices hf, energy_embed_eq_sum_slices hf, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => groundEnergy_mul_le A _

/-- Product trial state: two operators on disjoint sets of sites. -/
theorem groundEnergy_embed_add_le {f : W → V} {g : U → V} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ w u, f w ≠ g u) (A : Op W) (B : Op U) :
    groundEnergy (embed f A + embed g B) ≤ groundEnergy A + groundEnergy B := by
  obtain ⟨a, ha_norm, ha_en⟩ := exists_groundVector A
  obtain ⟨b, hb_norm, hb_en⟩ := exists_groundVector B
  have hgf : ∀ u w, g u ≠ f w := fun u w => (hfg w u).symm
  have hle := groundEnergy_mul_le (embed f A + embed g B) (prodState f g a b)
  rw [normSq_prodState hf hg hfg, energy_add, energy_embed_prodState hf hg hfg,
    prodState_comm f g a b, energy_embed_prodState hg hf hgf] at hle
  simp only [ha_norm, hb_norm, ha_en, hb_en, one_mul, mul_one] at hle
  exact hle

/-- Spin operators have quadratic forms at most `1/2`; a product of two of them at different sites
at most `1/4`. -/
theorem abs_energy_spin_le (a : Axis) (u : V) (v : (V → Bool) → ℂ) :
    |energy (spin a u) v| ≤ 1 / 2 * normSq v := by
  refine abs_energy_le_of_sq_eq (spin_isHermitian_aux a u) (by norm_num) ?_ v
  rw [spin_mul_self_aux]
  congr 1
  push_cast
  norm_num

theorem abs_energy_spin_mul_spin_le (a : Axis) {u w : V} (huw : u ≠ w) (v : (V → Bool) → ℂ) :
    |energy (spin a u * spin a w) v| ≤ 1 / 4 * normSq v := by
  have hH : (spin a u * spin a w).IsHermitian := by
    change (spin a u * spin a w)ᴴ = spin a u * spin a w
    rw [Matrix.conjTranspose_mul, show (spin a w)ᴴ = spin a w from spin_isHermitian_aux a w,
      show (spin a u)ᴴ = spin a u from spin_isHermitian_aux a u, spin_commute_aux huw.symm]
  refine abs_energy_le_of_sq_eq hH (by norm_num) ?_ v
  calc (spin a u * spin a w) * (spin a u * spin a w)
      = spin a u * (spin a w * spin a u) * spin a w := by simp only [Matrix.mul_assoc]
    _ = spin a u * (spin a u * spin a w) * spin a w := by rw [spin_commute_aux huw.symm]
    _ = (spin a u * spin a u) * (spin a w * spin a w) := by simp only [Matrix.mul_assoc]
    _ = ((1 / 4 : ℂ) • (1 : Op V)) * ((1 / 4 : ℂ) • (1 : Op V)) := by
        rw [spin_mul_self_aux, spin_mul_self_aux]
    _ = (((1 / 4 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Op V) := by
        rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
        congr 1
        push_cast
        norm_num

theorem spin_isHermitian (a : Axis) (u : V) : (spin a u).IsHermitian :=
  spin_isHermitian_aux a u

theorem spin_mul_self (a : Axis) (u : V) : spin a u * spin a u = (1 / 4 : ℂ) • (1 : Op V) :=
  spin_mul_self_aux a u

theorem spin_commute {a b : Axis} {u w : V} (huw : u ≠ w) :
    spin a u * spin b w = spin b w * spin a u :=
  spin_commute_aux huw

end Embed

end HoneycombXXZ
