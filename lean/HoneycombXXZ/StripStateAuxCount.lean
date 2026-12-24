-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.StripDefs
public import HoneycombXXZ.EnergyGeometry

/-!
# Averages over the bonds of the brick wall

The mean of a periodic bond function over a box of cells is its mean over one period in brick
coordinates, and the bonds of one group of four columns and one strip are the bonds of `bareBonds`
together with the translates of `incidentBonds`.
-/

@[expose] public section

noncomputable section

namespace HoneycombXXZ

namespace StripCount

/-- Sums over several periods. -/
theorem sum_range_mul_periodic {p : ℕ} {g : ℤ → ℝ} (hg : ∀ x, g (x + p) = g x) (m : ℕ) :
    ∑ x ∈ Finset.range (p * m), g x = m * ∑ x ∈ Finset.range p, g x := by
  have hg' : ∀ (n : ℕ) (x : ℤ), g (x + p * n) = g x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [show x + (p : ℤ) * ((n + 1 : ℕ) : ℤ) = x + p * n + p by push_cast; ring, hg, ih]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, ih]
    have h : ∑ x ∈ Finset.range p, g ((p * m + x : ℕ) : ℤ) = ∑ x ∈ Finset.range p, g x :=
      Finset.sum_congr rfl fun x _ => by
        rw [show ((p * m + x : ℕ) : ℤ) = (x : ℤ) + p * m by push_cast; ring, hg']
    rw [h]
    push_cast
    ring

/-- Sums over one period do not change under a shift. -/
theorem sum_range_shift {p : ℕ} {g : ℤ → ℝ} (hg : ∀ x, g (x + p) = g x) (a : ℤ) :
    ∑ x ∈ Finset.range p, g (x + a) = ∑ x ∈ Finset.range p, g x := by
  have hstep : ∀ a : ℤ, ∑ x ∈ Finset.range p, g (x + (a + 1)) = ∑ x ∈ Finset.range p, g (x + a) := by
    intro a
    have h1 := Finset.sum_range_succ (fun x : ℕ => g (x + a)) p
    have h2 := Finset.sum_range_succ' (fun x : ℕ => g (x + a)) p
    have h3 : ∑ x ∈ Finset.range p, g (((x + 1 : ℕ) : ℤ) + a) =
        ∑ x ∈ Finset.range p, g (x + (a + 1)) :=
      Finset.sum_congr rfl fun x _ => by congr 1; push_cast; ring
    rw [h1, h3] at h2
    have h4 : g ((p : ℤ) + a) = g (((0 : ℕ) : ℤ) + a) := by
      rw [add_comm (p : ℤ) a, hg]
      simp
    linarith
  induction a using Int.induction_on with
  | zero => simp
  | succ n ih => rw [hstep, ih]
  | pred n ih =>
    rw [← ih, ← hstep (-(n : ℤ) - 1)]
    simp

/-- The sum over even arguments. -/
theorem sum_range_two_mul {g : ℤ → ℝ} (hg : ∀ x : ℤ, x % 2 = 1 → g x = 0) (n : ℕ) :
    ∑ i ∈ Finset.range n, g (2 * i) = ∑ z ∈ Finset.range (2 * n), g z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, hg ((2 * n + 1 : ℕ) : ℤ) (by push_cast; omega)]
    push_cast
    ring

/-- Sums over groups of `k` consecutive integers. -/
theorem sum_range_groups (g : ℤ → ℝ) (k n : ℕ) :
    ∑ x ∈ Finset.range (k * n), g x =
      ∑ m ∈ Finset.range n, ∑ x ∈ Finset.range k, g (x + k * m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    push_cast
    ring

theorem sum_Ico_eq_range (g : ℤ → ℝ) (n : ℕ) :
    ∑ x ∈ Finset.Ico (0 : ℤ) n, g x = ∑ x ∈ Finset.range n, g x := by
  refine (Finset.sum_nbij (fun x : ℕ => (x : ℤ)) ?_ ?_ ?_ fun _ _ => rfl).symm
  · intro x hx
    have := Finset.mem_range.mp hx
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro x _ y _ h
    exact Int.ofNat.inj h
  · intro x hx
    have := Finset.mem_Ico.mp hx
    exact ⟨x.toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by
      simp only []; omega⟩

/-- **Change of the fundamental domain.** In the coordinates `x = j - i` and `Y = i + j` a sum over
a box of cells is a sum over the pairs `(x, Y)` with even `x + Y`. -/
theorem sum_box_eq {p q : ℕ} (hp : Even p) (hq : Even q) {h : ℤ → ℤ → ℝ}
    (h1 : ∀ x Y, h (x + p) Y = h x Y) (h2 : ∀ x Y, h x (Y + q) = h x Y) :
    ∑ c ∈ box (p * q), h (c.2 - c.1) (c.1 + c.2) =
      2 * (p * q) * ∑ x ∈ Finset.range p, ∑ Y ∈ Finset.range q,
        if ((x : ℤ) + Y) % 2 = 0 then h x Y else 0 := by
  obtain ⟨p', hp'⟩ := hp
  obtain ⟨q', hq'⟩ := hq
  have h1' : ∀ (n : ℕ) x Y, h (x + p * n) Y = h x Y := by
    intro n
    induction n with
    | zero => intro x Y; simp
    | succ n ih =>
      intro x Y
      rw [show x + (p : ℤ) * ((n + 1 : ℕ) : ℤ) = x + p * n + p by push_cast; ring, h1, ih]
  have h2' : ∀ (n : ℕ) x Y, h x (Y + q * n) = h x Y := by
    intro n
    induction n with
    | zero => intro x Y; simp
    | succ n ih =>
      intro x Y
      rw [show Y + (q : ℤ) * ((n + 1 : ℕ) : ℤ) = Y + q * n + q by push_cast; ring, h2, ih]
  -- the sum over the box, with the new variable `x = j - i`
  have hbox : ∑ c ∈ box (p * q), h (c.2 - c.1) (c.1 + c.2) =
      ∑ x ∈ Finset.range (p * q), ∑ i ∈ Finset.range (p * q), h x (x + 2 * i) := by
    rw [box, Finset.sum_product, sum_Ico_eq_range (fun i => ∑ j ∈ Finset.Ico (0 : ℤ) (p * q : ℕ),
      h (j - i) (i + j))]
    rw [Finset.sum_comm' (s := Finset.range (p * q)) (t := fun _ => Finset.range (p * q))
      (t' := Finset.range (p * q)) (s' := fun _ => Finset.range (p * q)) (by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_Ico_eq_range (fun j => h (j - i) (i + j)),
      ← sum_range_shift (p := p * q) (g := fun j => h (j - i) (i + j)) ?_ i]
    · refine Finset.sum_congr rfl fun x _ => ?_
      beta_reduce
      congr 1 <;> ring
    · intro x
      beta_reduce
      rw [show x + ((p * q : ℕ) : ℤ) - (i : ℤ) = x - i + p * q by push_cast; ring,
        show (i : ℤ) + (x + ((p * q : ℕ) : ℤ)) = i + x + q * p by push_cast; ring, h1', h2']
  -- the sum over the second coordinate
  have hinner : ∀ x : ℤ, ∑ i ∈ Finset.range (p * q), h x (x + 2 * i) =
      2 * (p * ∑ Y ∈ Finset.range q, if (x + (Y : ℤ)) % 2 = 0 then h x Y else 0) := by
    intro x
    let G : ℤ → ℝ := fun z => if z % 2 = 0 then h x (x + z) else 0
    have hG : ∀ z, G (z + (q : ℤ)) = G z := by
      intro z
      have e : (z + (q : ℤ)) % 2 = z % 2 := by omega
      simp only [G, e]
      rw [← add_assoc, h2]
    have hGn : ∀ (n : ℕ) z, G (z + ((q * n : ℕ) : ℤ)) = G z := by
      intro n
      induction n with
      | zero => intro z; simp
      | succ n ih =>
        intro z
        rw [show z + ((q * (n + 1) : ℕ) : ℤ) = z + ((q * n : ℕ) : ℤ) + q by push_cast; ring, hG, ih]
    calc ∑ i ∈ Finset.range (p * q), h x (x + 2 * i)
        = ∑ i ∈ Finset.range (p * q), G (2 * i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [G]
      _ = ∑ z ∈ Finset.range (2 * (p * q)), G z :=
          sum_range_two_mul (fun z hz => by simp [G, hz]) _
      _ = ∑ z ∈ Finset.range (q * (2 * p)), G z := by
          rw [show 2 * (p * q) = q * (2 * p) by ring]
      _ = (2 * p : ℕ) * ∑ z ∈ Finset.range q, G z := sum_range_mul_periodic hG _
      _ = (2 * p : ℕ) * ∑ z ∈ Finset.range q, G (z + -x) := by rw [sum_range_shift hG]
      _ = _ := by
          push_cast
          rw [mul_assoc]
          congr 2
          refine Finset.sum_congr rfl fun Y _ => ?_
          have e : ((Y : ℤ) + -x) % 2 = 0 ↔ (x + (Y : ℤ)) % 2 = 0 := by omega
          simp only [G, e]
          rw [show x + ((Y : ℤ) + -x) = Y by ring]
  rw [hbox, Finset.sum_congr rfl fun (x : ℕ) _ => hinner (x : ℤ)]
  rw [sum_range_mul_periodic (p := p)
    (g := fun x => 2 * (p * ∑ Y ∈ Finset.range q, if (x + (Y : ℤ)) % 2 = 0 then h x Y else 0)) ?_ q]
  · rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  · intro x
    beta_reduce
    congr 2
    refine Finset.sum_congr rfl fun Y _ => ?_
    have e : (x + (p : ℤ) + Y) % 2 = (x + (Y : ℤ)) % 2 := by omega
    rw [e, h1]

/-- The sum over the three bonds of each cell is the sum over all bonds with first end in a
rectangle. -/
theorem sum_rectangle_eq {p q : ℕ} (hp : Even p) {v : BrickBond → ℝ}
    (h1 : ∀ x Y k, v (x + p, Y, k) = v (x, Y, k))
    (h0 : ∀ x Y : ℤ, (x + Y) % 2 = 1 → v (x, Y, true) = 0) :
    (∑ x ∈ Finset.range p, ∑ Y ∈ Finset.range q, if ((x : ℤ) + Y) % 2 = 0 then
      v (x, Y, true) + v (x, Y, false) + v ((x : ℤ) - 1, Y, false) else 0) =
    ∑ x ∈ Finset.range p, ∑ Y ∈ Finset.range q, (v (x, Y, true) + v (x, Y, false)) := by
  obtain ⟨p', hp'⟩ := hp
  have hsplit : ∀ x Y : ℕ, (if ((x : ℤ) + Y) % 2 = 0 then
      v (x, Y, true) + v (x, Y, false) + v ((x : ℤ) - 1, Y, false) else 0) =
      v (x, Y, true) + (if ((x : ℤ) + Y) % 2 = 0 then v (x, Y, false) else 0) +
        if ((x : ℤ) + Y) % 2 = 0 then v ((x : ℤ) - 1, Y, false) else 0 := by
    intro x Y
    split_ifs with h
    · rfl
    · rw [h0 x Y (by omega)]
      ring
  have hshift : (∑ x ∈ Finset.range p, ∑ Y ∈ Finset.range q,
      if ((x : ℤ) + Y) % 2 = 0 then v ((x : ℤ) - 1, Y, false) else 0) =
      ∑ x ∈ Finset.range p, ∑ Y ∈ Finset.range q,
        if ((x : ℤ) + Y) % 2 = 0 then 0 else v (x, Y, false) := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range p)]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [← sum_range_shift (p := p)
      (g := fun x : ℤ => if (x + Y) % 2 = 0 then v (x - 1, Y, false) else 0) ?_ 1]
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : ((x : ℤ) + Y) % 2 = 0
      · rw [ite_eq_left h, ite_eq_right (by omega)]
      · rw [ite_eq_right h, ite_eq_left (by omega), add_sub_cancel_right]
    · intro x
      have e : (x + (p : ℤ) + Y) % 2 = (x + (Y : ℤ)) % 2 := by omega
      rw [e, show x + (p : ℤ) - 1 = x - 1 + p by ring, h1]
  simp only [hsplit, Finset.sum_add_distrib]
  rw [hshift, add_assoc]
  congr 1
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun Y _ => ?_
  split_ifs <;> simp

/-- Bonds of the brick wall: vertical bonds start at sites with even `x + Y`. -/
def ValidBond (b : BrickBond) : Prop := b.2.2 = true → (b.1 + b.2.1) % 2 = 0

instance (b : BrickBond) : Decidable (ValidBond b) := by unfold ValidBond; infer_instance

/-- The first ends of the incident bonds lie in the columns `0, .., 3` and the rows `-2, .., 1`. -/
theorem incident_range : ∀ c ∈ incidentBonds,
    0 ≤ c.1 ∧ c.1 < 4 ∧ -2 ≤ c.2.1 ∧ c.2.1 ≤ 1 ∧ ValidBond c := by decide

theorem incident_vertical : (1, -1, true) ∈ incidentBonds ∧ (3, -1, true) ∈ incidentBonds := by
  decide

/-- The bonds that are not bare: they are translates of incident bonds. -/
theorem exists_incident_of_not_bare {W : ℕ} (hWe : Even W) {b : BrickBond} (hv : ValidBond b)
    (hY' : b.2.1 < W)
    (h : ¬ ((b.2.2 = true → (b.1 + b.2.1) % 2 = 0 ∧ b.2.1 + 1 < W) ∧
      ∀ c ∈ incidentBonds, ¬ (c.1 % 4 = b.1 % 4 ∧ c.2.1 % W = b.2.1 % W ∧ c.2.2 = b.2.2))) :
    ∃ c ∈ incidentBonds, c.1 % 4 = b.1 % 4 ∧ c.2.1 % W = b.2.1 % W ∧ c.2.2 = b.2.2 := by
  by_contra hno
  push Not at hno
  apply h
  refine ⟨fun hk => ⟨hv hk, ?_⟩, fun c hc h' => hno c hc h'.1 h'.2.1 h'.2.2⟩
  by_contra hlt
  obtain ⟨w, hw⟩ := hWe
  have hpar := hv hk
  have hYW : b.2.1 = -1 + (W : ℤ) := by omega
  have hmod : (-1 : ℤ) % W = b.2.1 % W := by rw [hYW, Int.add_emod_right]
  have hodd : b.1 % 4 = 1 ∨ b.1 % 4 = 3 := by omega
  rcases hodd with h1 | h3
  · exact hno _ incident_vertical.1 (by simpa using h1.symm) hmod hk.symm
  · exact hno _ incident_vertical.2 (by simpa using h3.symm) hmod hk.symm

/-- Every bond is a translate of a bare bond or of an incident bond. -/
theorem exists_translate {W : ℕ} (hWe : Even W) (hW : 0 < W) {b : BrickBond} (hv : ValidBond b) :
    ∃ b₀, (b₀ ∈ bareBonds W ∨ b₀ ∈ incidentBonds) ∧ ∃ s m : ℤ,
      b = (b₀.1 + 4 * m, b₀.2.1 + W * s, b₀.2.2) := by
  have hWpos : (0 : ℤ) < W := by omega
  have hres : ∀ c : BrickBond, c.1 % 4 = b.1 % 4 → c.2.1 % W = b.2.1 % W → c.2.2 = b.2.2 →
      ∃ s m : ℤ, b = (c.1 + 4 * m, c.2.1 + W * s, c.2.2) := by
    intro c h1 h2 h3
    obtain ⟨m, hm⟩ := Int.ModEq.dvd (show c.1 ≡ b.1 [ZMOD 4] from h1)
    obtain ⟨s, hs⟩ := Int.ModEq.dvd (show c.2.1 ≡ b.2.1 [ZMOD W] from h2)
    exact ⟨s, m, Prod.ext (by simp only []; omega) (Prod.ext (by simp only []; omega) h3.symm)⟩
  let b' : BrickBond := (b.1 % 4, b.2.1 % W, b.2.2)
  have hY0 := Int.emod_nonneg b.2.1 hWpos.ne'
  have hY1 := Int.emod_lt_of_pos b.2.1 hWpos
  have hv' : ValidBond b' := by
    intro hk
    have h := hv hk
    obtain ⟨w, hw⟩ := hWe
    have h1 := Int.emod_add_ediv_mul b.2.1 W
    have h2 : b.2.1 / (W : ℤ) * (W : ℤ) = 2 * (b.2.1 / (W : ℤ) * w) := by
      rw [show (W : ℤ) = w + w by omega]
      ring
    simp only [b']
    omega
  by_cases h : (b'.2.2 = true → (b'.1 + b'.2.1) % 2 = 0 ∧ b'.2.1 + 1 < W) ∧
      ∀ c ∈ incidentBonds, ¬ (c.1 % 4 = b'.1 % 4 ∧ c.2.1 % W = b'.2.1 % W ∧ c.2.2 = b'.2.2)
  · refine ⟨b', Or.inl ?_, hres b' (Int.emod_emod _ _) (Int.emod_emod _ _) rfl⟩
    refine Finset.mem_filter.mpr ⟨?_, h⟩
    simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_univ, and_true, b']
    exact ⟨⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩, hY0, hY1⟩
  · obtain ⟨c, hc, h1, h2, h3⟩ := exists_incident_of_not_bare hWe hv' hY1 h
    exact ⟨c, Or.inr hc, hres c (h1.trans (Int.emod_emod _ _)) (h2.trans (Int.emod_emod _ _)) h3⟩

/-- **The bonds of one group of four columns and one strip.** -/
theorem sum_group_eq {W : ℕ} (hWe : Even W) (hW4 : 4 ≤ W) {u : BrickBond → ℝ}
    (h2 : ∀ x Y k, u (x, Y + W, k) = u (x, Y, k))
    (h0 : ∀ x Y : ℤ, (x + Y) % 2 = 1 → u (x, Y, true) = 0) :
    ∑ x ∈ Finset.range 4, ∑ Y ∈ Finset.range W, (u (x, Y, true) + u (x, Y, false)) =
      ∑ b ∈ bareBonds W, u b + ∑ b ∈ incidentBonds, u b := by
  let cell : Finset BrickBond :=
    Finset.Ico (0 : ℤ) 4 ×ˢ (Finset.Ico (0 : ℤ) W ×ˢ (Finset.univ : Finset Bool))
  let cond : BrickBond → Prop := fun b =>
    (b.2.2 = true → (b.1 + b.2.1) % 2 = 0 ∧ b.2.1 + 1 < W) ∧
      ∀ c ∈ incidentBonds, ¬ (c.1 % 4 = b.1 % 4 ∧ c.2.1 % W = b.2.1 % W ∧ c.2.2 = b.2.2)
  have hWpos : (0 : ℤ) < W := by omega
  obtain ⟨w, hw⟩ := id hWe
  have hcell : ∑ x ∈ Finset.range 4, ∑ Y ∈ Finset.range W, (u (x, Y, true) + u (x, Y, false)) =
      ∑ b ∈ cell, u b := by
    rw [Finset.sum_product]
    refine Eq.trans ?_ (sum_Ico_eq_range (fun x => ∑ y ∈ Finset.Ico (0 : ℤ) W ×ˢ
      (Finset.univ : Finset Bool), u (x, y)) 4).symm
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_product, sum_Ico_eq_range (fun Y => ∑ k, u (x, Y, k)) W]
    refine Finset.sum_congr rfl fun Y _ => ?_
    simp
  have hmem : ∀ b : BrickBond, b ∈ cell ↔ (0 ≤ b.1 ∧ b.1 < 4) ∧ 0 ≤ b.2.1 ∧ b.2.1 < W := by
    intro b
    simp [cell, Finset.mem_product, Finset.mem_Ico]
  have hper : ∀ (n : ℕ) x Y k, u (x, Y + W * n, k) = u (x, Y, k) := by
    intro n
    induction n with
    | zero => intro x Y k; simp
    | succ n ih =>
      intro x Y k
      rw [show Y + (W : ℤ) * ((n + 1 : ℕ) : ℤ) = Y + W * n + W by push_cast; ring, h2, ih]
  have hmod : ∀ c ∈ incidentBonds, c.2.1 % W = if c.2.1 < 0 then c.2.1 + W else c.2.1 := by
    intro c hc
    obtain ⟨-, -, h3, h4, -⟩ := incident_range c hc
    split_ifs with h
    · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    · exact Int.emod_eq_of_lt (by omega) (by omega)
  classical
  rw [hcell, ← Finset.sum_filter_add_sum_filter_not cell cond]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext b
    simp only [bareBonds, Finset.mem_filter, cell, cond]
  · have hvalid : ∑ b ∈ cell.filter (fun b => ¬ cond b), u b =
        ∑ b ∈ cell.filter (fun b => ¬ cond b ∧ ValidBond b), u b := by
      symm
      refine Finset.sum_subset (fun b hb => ?_) fun b hb hb' => ?_
      · simp only [Finset.mem_filter] at hb ⊢
        exact ⟨hb.1, hb.2.1⟩
      · simp only [Finset.mem_filter, not_and] at hb hb'
        have hnv := hb' hb.1 hb.2
        obtain ⟨x, Y, k⟩ := b
        cases k
        · exact absurd (fun h => absurd h (by simp)) hnv
        · refine h0 x Y ?_
          by_contra hpar
          exact hnv fun _ => by simp only []; omega
    rw [hvalid]
    symm
    refine Finset.sum_nbij (fun c => (c.1, c.2.1 % W, c.2.2)) ?_ ?_ ?_ ?_
    · intro c hc
      obtain ⟨h1, h2', h3, h4, h5⟩ := incident_range c hc
      rw [Finset.mem_filter, hmem]
      refine ⟨⟨⟨h1, h2'⟩, Int.emod_nonneg _ hWpos.ne', Int.emod_lt_of_pos _ hWpos⟩, ?_, ?_⟩
      · intro hcond
        exact hcond.2 c hc ⟨rfl, (Int.emod_emod _ _).symm, rfl⟩
      · intro hk
        have h6 := h5 hk
        simp only []
        rw [hmod c hc]
        split_ifs <;> omega
    · intro c hc c' hc' h
      have hc := Finset.mem_coe.mp hc
      have hc' := Finset.mem_coe.mp hc'
      obtain ⟨-, -, h3, h4, -⟩ := incident_range c hc
      obtain ⟨-, -, h3', h4', -⟩ := incident_range c' hc'
      have e1 := congrArg Prod.fst h
      have e2 := congrArg (fun b : BrickBond => b.2.1) h
      have e3 := congrArg (fun b : BrickBond => b.2.2) h
      simp only [] at e1 e2 e3
      rw [hmod c hc, hmod c' hc'] at e2
      refine Prod.ext e1 (Prod.ext ?_ e3)
      split_ifs at e2 <;> omega
    · intro b hb
      have hb := Finset.mem_coe.mp hb
      rw [Finset.mem_filter, hmem] at hb
      obtain ⟨⟨⟨hx, hx'⟩, hY, hY'⟩, hncond, hv⟩ := hb
      obtain ⟨c, hc, e1, e2, e3⟩ := exists_incident_of_not_bare hWe hv hY' hncond
      obtain ⟨h1, h2', -, -, -⟩ := incident_range c hc
      refine ⟨c, Finset.mem_coe.mpr hc, Prod.ext ?_ (Prod.ext ?_ e3)⟩
      · simp only []; omega
      · simp only []
        rw [e2, Int.emod_eq_of_lt hY hY']
    · intro c hc
      obtain ⟨-, -, h3, h4, -⟩ := incident_range c hc
      beta_reduce
      rw [hmod c hc]
      split_ifs
      · rw [h2]
      · rfl

/-- There are `6 W` bonds in one group of four columns and one strip. -/
theorem card_group {W : ℕ} (hWe : Even W) (hW4 : 4 ≤ W) :
    ((bareBonds W).card : ℝ) + incidentBonds.card = 6 * W := by
  obtain ⟨w, hw⟩ := id hWe
  let u : BrickBond → ℝ := fun b => if ValidBond b then 1 else 0
  have hu : ∀ b ∈ bareBonds W, u b = 1 := by
    intro b hb
    rw [bareBonds, Finset.mem_filter] at hb
    exact ite_eq_left fun hk => (hb.2.1 hk).1
  have hu' : ∀ b ∈ incidentBonds, u b = 1 := fun b hb =>
    ite_eq_left (incident_range b hb).2.2.2.2
  have h := sum_group_eq (W := W) hWe hW4 (u := u) (fun x Y k => by
      have e : ValidBond (x, Y + W, k) ↔ ValidBond (x, Y, k) := by
        simp only [ValidBond]
        constructor <;> intro h hk <;> have := h hk <;> omega
      simp only [u, e]) (fun x Y hxY => ite_eq_right fun h => by
        have := h rfl
        simp only [] at this
        omega)
  rw [Finset.sum_congr rfl hu, Finset.sum_congr rfl hu', Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at h
  rw [← h, Finset.sum_comm]
  have hrow : ∀ Y ∈ Finset.range W,
      ∑ x ∈ Finset.range 4, (u ((x : ℤ), (Y : ℤ), true) + u ((x : ℤ), (Y : ℤ), false)) = 6 := by
    intro Y _
    have hf : ∀ x : ℤ, u (x, (Y : ℤ), false) = 1 := fun x =>
      ite_eq_left fun hk => absurd hk (by simp)
    have ht : ∀ x : ℤ, u (x, (Y : ℤ), true) = if (x + Y) % 2 = 0 then 1 else 0 := fun x => by
      have e : ValidBond (x, (Y : ℤ), true) ↔ (x + Y) % 2 = 0 := by simp [ValidBond]
      simp only [u, e]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hf, ht]
    push_cast
    rcases Int.emod_two_eq_zero_or_one (Y : ℤ) with hY | hY
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_right (by omega)]
      norm_num
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
      norm_num
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- **The mean over a box of cells** is the mean over the `L / 2` groups of four columns. -/
theorem sum_box_bonds {W L : ℕ} (hWe : Even W) (hW4 : 4 ≤ W) (hLe : Even L) {v : BrickBond → ℝ}
    (h1 : ∀ x Y k, v (x + (2 * L : ℕ), Y, k) = v (x, Y, k))
    (h2 : ∀ x Y k, v (x, Y + W, k) = v (x, Y, k))
    (h0 : ∀ x Y : ℤ, (x + Y) % 2 = 1 → v (x, Y, true) = 0) :
    ∑ c ∈ box (2 * L * W), (v (c.2 - c.1, c.1 + c.2, true) + v (c.2 - c.1, c.1 + c.2, false) +
        v (c.2 - c.1 - 1, c.1 + c.2, false)) =
      2 * ((2 * L : ℕ) * W) * ∑ m ∈ Finset.range (L / 2),
        (∑ b ∈ bareBonds W, v (b.1 + 4 * m, b.2) + ∑ b ∈ incidentBonds, v (b.1 + 4 * m, b.2)) := by
  rw [sum_box_eq (p := 2 * L) (q := W) (even_two_mul L) hWe
    (h := fun x Y => v (x, Y, true) + v (x, Y, false) + v (x - 1, Y, false))
    (fun x Y => by
      rw [h1, h1, show x + ((2 * L : ℕ) : ℤ) - 1 = x - 1 + (2 * L : ℕ) by ring, h1])
    (fun x Y => by simp only [h2]),
    sum_rectangle_eq (even_two_mul L) h1 h0]
  congr 1
  obtain ⟨l, hl⟩ := hLe
  have hL2 : 2 * L = 4 * (L / 2) := by omega
  rw [hL2, sum_range_groups (fun x => ∑ Y ∈ Finset.range W, (v (x, Y, true) + v (x, Y, false)))]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact sum_group_eq hWe hW4 (u := fun b => v (b.1 + 4 * m, b.2)) (fun x Y k => h2 _ _ _)
    (fun x Y hxY => h0 _ _ (by omega))

end StripCount

end HoneycombXXZ
