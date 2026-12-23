-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXXZ.FamilyState
public import HoneycombXXZ.Layers
public import HoneycombXXZ.VariationalState
public import HoneycombXXZ.Circuits
public import HoneycombXXZ.StatementsB

/-!
# Circuit states of the infinite lattice and their energy ceilings
-/

@[expose] public section

open scoped Matrix ComplexOrder

noncomputable section

namespace HoneycombXXZ

open LocalAlgebra

private lemma star_ratCast_complex (x : ℚ) : star (x : ℂ) = (x : ℂ) := by
  rw [Complex.star_def, map_ratCast]

private def gateEntryQ (q : ℚ) (s s' t t' : Bool) : ℚ :=
  if s = s' then
    if t = t' then
      if s = t then (1 - q ^ 2) / (1 + q ^ 2)
      else if s then 2 * q / (1 + q ^ 2) else -(2 * q / (1 + q ^ 2))
    else 0
  else if s = t ∧ s' = t' then 1 else 0

private lemma gateEntry_eq_ratCast (q : ℚ) (s s' t t' : Bool) :
    gateEntry q s s' t t' = (gateEntryQ q s s' t t' : ℂ) := by
  cases s <;> cases s' <;> cases t <;> cases t' <;> simp [gateEntry, gateEntryQ]

private lemma sum_gateEntryQ_mul (q : ℚ) (a a' b b' : Bool) :
    ∑ r : Bool, ∑ r' : Bool, gateEntryQ q r r' a a' * gateEntryQ q r r' b b' =
      if a = b ∧ a' = b' then 1 else 0 := by
  have hden : (1 : ℚ) + q ^ 2 ≠ 0 := by positivity
  have hcs : ((1 - q ^ 2) / (1 + q ^ 2) : ℚ) * ((1 - q ^ 2) / (1 + q ^ 2)) +
      (2 * q / (1 + q ^ 2)) * (2 * q / (1 + q ^ 2)) = 1 := by
    have hnum : ((1 - q ^ 2) ^ 2 + (2 * q) ^ 2 : ℚ) = (1 + q ^ 2) ^ 2 := by ring
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div, ← sq, ← sq, ← sq, hnum,
      div_self (pow_ne_zero 2 hden)]
  have hcs1 : (2 * q / (1 + q ^ 2) : ℚ) * (2 * q / (1 + q ^ 2)) +
      ((1 - q ^ 2) / (1 + q ^ 2)) * ((1 - q ^ 2) / (1 + q ^ 2)) = 1 := by
    rw [add_comm]; exact hcs
  have hcs2 : ((1 - q ^ 2) / (1 + q ^ 2) : ℚ) * ((1 - q ^ 2) / (1 + q ^ 2)) +
      -(2 * q / (1 + q ^ 2)) * -(2 * q / (1 + q ^ 2)) = 1 := by
    rw [neg_mul_neg]; exact hcs
  cases a <;> cases a' <;> cases b <;> cases b' <;>
    simp only [Fintype.sum_bool, gateEntryQ, Bool.false_eq_true, Bool.true_eq_false, eq_self,
      ite_true, ite_false, and_self, and_false, false_and,
      zero_mul, mul_zero, add_zero, zero_add, mul_one, one_mul] <;>
    first
    | exact hcs
    | exact hcs1
    | exact hcs2
    | (rw [neg_mul_neg, add_comm]; exact hcs)
    | ring

private lemma sum_gateEntry_mul (q : ℚ) (a a' b b' : Bool) :
    ∑ r : Bool, ∑ r' : Bool, star (gateEntry q r r' a a') * gateEntry q r r' b b' =
      if a = b ∧ a' = b' then 1 else 0 := by
  simp_rw [gateEntry_eq_ratCast, star_ratCast_complex]
  have h := sum_gateEntryQ_mul q a a' b b'
  split_ifs at h ⊢ <;> exact_mod_cast h

private lemma partner_ne_self (c : Fin 12) (u : Site) : partner c u ≠ u := by
  intro h
  have h1 := isFirst_partner c u
  rw [h] at h1
  cases hb : isFirst c u <;> simp [hb] at h1

private def pairSupp (c : Fin 12) (u : {u : Site // isFirst c u = true}) : Finset Site :=
  {u.1, partner c u.1}

private lemma pairSupp_disjoint (c : Fin 12) :
    Pairwise fun (u v : {u : Site // isFirst c u = true}) =>
      Disjoint (pairSupp c u) (pairSupp c v) := by
  intro u v huv
  rw [pairSupp, pairSupp, Finset.disjoint_left]
  intro w hwu hwv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hwu hwv
  rcases hwu with rfl | rfl <;> rcases hwv with h | h
  · exact huv (Subtype.ext h)
  · have h1 := u.2
    have h2 := isFirst_partner c v.1
    rw [← h, h1, v.2] at h2
    simp at h2
  · have h1 := v.2
    have h2 := isFirst_partner c u.1
    rw [h, h1, u.2] at h2
    simp at h2
  · apply huv
    apply Subtype.ext
    have := congrArg (partner c) h
    simpa [partner_partner] using this

private def pairGate (c : Fin 12) (q : ℚ) (u : {u : Site // isFirst c u = true}) :
    Op (pairSupp c u) :=
  fun s t =>
    gateEntry q
      (s ⟨u.1, Finset.mem_insert_self _ _⟩)
      (s ⟨partner c u.1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
      (t ⟨u.1, Finset.mem_insert_self _ _⟩)
      (t ⟨partner c u.1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)

private lemma pairGate_unitary (c : Fin 12) (q : ℚ) (u : {u : Site // isFirst c u = true}) :
    (pairGate c q u)ᴴ * pairGate c q u = 1 := by
  let u₀ : pairSupp c u := ⟨u.1, Finset.mem_insert_self _ _⟩
  let u₁ : pairSupp c u :=
    ⟨partner c u.1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hne : partner c u.1 ≠ u.1 := partner_ne_self c u.1
  let e : (pairSupp c u → Bool) ≃ Bool × Bool :=
    { toFun := fun s => (s u₀, s u₁)
      invFun := fun p x => if x.1 = u.1 then p.1 else p.2
      left_inv := fun s => by
        funext x
        have hx2 : x.1 ∈ ({u.1, partner c u.1} : Finset Site) := x.2
        rcases Finset.mem_insert.mp hx2 with hx | hx
        · simp only [if_pos hx]
          exact congrArg s (Subtype.ext hx.symm)
        · have hx' : x.1 = partner c u.1 := Finset.mem_singleton.mp hx
          have hxn : x.1 ≠ u.1 := by rw [hx']; exact hne
          simp only [if_neg hxn]
          exact congrArg s (Subtype.ext hx'.symm)
      right_inv := fun p => by
        ext <;> simp [u₀, u₁, hne] }
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  have hsum :
      (∑ r : pairSupp c u → Bool,
        star (pairGate c q u r s) * pairGate c q u r t) =
      ∑ p : Bool × Bool,
        star (gateEntry q p.1 p.2 (s u₀) (s u₁)) * gateEntry q p.1 p.2 (t u₀) (t u₁) :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  rw [hsum, Fintype.sum_prod_type, sum_gateEntry_mul]
  have heq : (s u₀ = t u₀ ∧ s u₁ = t u₁) ↔ s = t := by
    constructor
    · rintro ⟨h0, h1⟩
      exact e.injective (Prod.ext h0 h1)
    · rintro rfl
      exact ⟨rfl, rfl⟩
  simp only [heq]

private def liftGate {ι : Type*} (supp : ι → Finset Site) (gate : ∀ i, Op (supp i))
    (Y : Finset Site) (i : ι) : Op Y :=
  if h : supp i ≤ Y then
    inclusion h (gate i)
  else 1

private lemma ofLocal_liftGate {ι : Type*} (supp : ι → Finset Site) (gate : ∀ i, Op (supp i))
    (Y : Finset Site) (i : ι) (h : supp i ≤ Y) :
    ofLocal Y (liftGate supp gate Y i) = ofLocal (supp i) (gate i) := by
  simp only [liftGate, dif_pos h, ofLocal_inclusion]

private def listGateProd {ι : Type*} (supp : ι → Finset Site) (gate : ∀ i, Op (supp i))
    (Y : Finset Site) : List ι → Op Y
  | [] => 1
  | a :: L => liftGate supp gate Y a * listGateProd supp gate Y L

private lemma list_prod_ofLocal_liftGate {ι : Type*} (supp : ι → Finset Site)
    (gate : ∀ i, Op (supp i)) (Y : Finset Site) (L : List ι)
    (hL : ∀ i ∈ L, supp i ≤ Y) :
    (L.map fun i => ofLocal (supp i) (gate i)).prod =
      ofLocal Y (listGateProd supp gate Y L) := by
  induction L with
  | nil => simp [listGateProd]
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, listGateProd, map_mul]
    rw [ofLocal_liftGate supp gate Y a (hL a (by simp)),
      ih (fun i hi => hL i (by simp [hi]))]

private lemma listGateProd_apply {ι : Type*} [DecidableEq ι]
    (supp : ι → Finset Site) (hdisj : Pairwise fun i j => Disjoint (supp i) (supp j))
    (gate : ∀ i, Op (supp i)) (Y : Finset Site) (L : List ι) (hnd : L.Nodup)
    (hL : ∀ i ∈ L, supp i ≤ Y) (s t : Y → Bool) :
    listGateProd supp gate Y L s t =
      if ∀ v : Y, (∀ i ∈ L, v.1 ∉ supp i) → s v = t v then
        ∏ i ∈ L.toFinset,
          if h : supp i ≤ Y then
            gate i (s ∘ includeSites h) (t ∘ includeSites h)
          else 1
      else 0 := by
  induction L generalizing s with
  | nil =>
    simp only [listGateProd, Matrix.one_apply, List.toFinset_nil, Finset.prod_empty]
    have hst : (s = t) ↔ ∀ v : Y, (∀ i ∈ ([] : List ι), v.1 ∉ supp i) → s v = t v := by
      constructor
      · intro h v _; exact congrFun h v
      · intro h; funext v; exact h v (by simp)
    simp only [hst]
  | cons a L' ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨ha_not, hnd'⟩ := hnd
    have ha : supp a ≤ Y := hL a (by simp)
    have hL' : ∀ i ∈ L', supp i ≤ Y := fun i hi => hL i (by simp [hi])
    have hdisj_a : ∀ i ∈ L', Disjoint (supp a) (supp i) :=
      fun i hi => hdisj (fun h => ha_not (h ▸ hi))
    simp only [listGateProd, Matrix.mul_apply]
    let r₀ : Y → Bool := fun v => if v.1 ∈ supp a then t v else s v
    have hzero : ∀ r : Y → Bool, r ≠ r₀ →
        liftGate supp gate Y a s r * listGateProd supp gate Y L' r t = 0 := by
      intro r hr
      by_cases h1 : ∀ v : Y, v ∉ Set.range (includeSites ha) → s v = r v
      · by_cases h2 : ∀ v : Y, (∀ i ∈ L', v.1 ∉ supp i) → r v = t v
        · exfalso
          apply hr
          funext v
          by_cases hv : v.1 ∈ supp a
          · simp only [r₀, if_pos hv]
            exact h2 v fun i hi => Finset.disjoint_left.mp (hdisj_a i hi) hv
          · simp only [r₀, if_neg hv]
            have hvr : v ∉ Set.range (includeSites ha) := by
              rintro ⟨⟨w, hw⟩, hweq⟩
              have : w = v.1 := congrArg Subtype.val hweq
              exact hv (this ▸ hw)
            exact (h1 v hvr).symm
        · rw [ih hnd' hL' r, if_neg h2, mul_zero]
      · simp only [liftGate, dif_pos ha, inclusion, embedHom_apply]
        rw [embed_apply_of_not _ _ h1, zero_mul]
    rw [Finset.sum_eq_single r₀ (fun r _ hr => hzero r hr)
      (fun h => absurd (Finset.mem_univ r₀) h)]
    have h1_r0 : ∀ v : Y, v ∉ Set.range (includeSites ha) → s v = r₀ v := by
      intro v hv
      have hvn : v.1 ∉ supp a := by
        intro hmem
        exact hv ⟨⟨v.1, hmem⟩, Subtype.ext rfl⟩
      simp only [r₀, if_neg hvn]
    have hga : liftGate supp gate Y a s r₀ =
        gate a (s ∘ includeSites ha) (t ∘ includeSites ha) := by
      simp only [liftGate, dif_pos ha, inclusion, embedHom_apply]
      rw [embed_apply_of _ _ h1_r0]
      have hreq : r₀ ∘ includeSites ha = t ∘ includeSites ha := by
        funext w
        have hmem : (includeSites ha w).1 ∈ supp a := w.2
        simp only [Function.comp_apply, r₀, if_pos hmem]
      rw [hreq]
    have hcond :
        (∀ v : Y, (∀ i ∈ L', v.1 ∉ supp i) → r₀ v = t v) ↔
        (∀ v : Y, (∀ i ∈ a :: L', v.1 ∉ supp i) → s v = t v) := by
      constructor
      · intro h v hv
        have hva : v.1 ∉ supp a := hv a (by simp)
        have hvt := h v fun i hi => hv i (by simp [hi])
        simpa [r₀, hva] using hvt
      · intro h v hv
        by_cases hva : v.1 ∈ supp a
        · simp [r₀, hva]
        · simp only [r₀, if_neg hva]
          apply h v
          intro i hi
          rcases List.mem_cons.mp hi with rfl | hi'
          · exact hva
          · exact hv i hi'
    have hprod_eq :
        (∏ i ∈ L'.toFinset,
          if h : supp i ≤ Y then gate i (r₀ ∘ includeSites h) (t ∘ includeSites h) else 1) =
        ∏ i ∈ L'.toFinset,
          if h : supp i ≤ Y then gate i (s ∘ includeSites h) (t ∘ includeSites h) else 1 := by
      apply Finset.prod_congr rfl
      intro i hi
      have hi' : i ∈ L' := List.mem_toFinset.mp hi
      split_ifs with h
      · have hreq : r₀ ∘ includeSites h = s ∘ includeSites h := by
          funext w
          have hwn : (includeSites h w).1 ∉ supp a := Finset.disjoint_right.mp (hdisj_a i hi') w.2
          simp only [Function.comp_apply, r₀, if_neg hwn]
        rw [hreq]
      · rfl
    rw [hga, ih hnd' hL' r₀]
    by_cases hc : ∀ v : Y, (∀ i ∈ a :: L', v.1 ∉ supp i) → s v = t v
    · simp only [if_pos (hcond.mpr hc), if_pos hc, hprod_eq, List.toFinset_cons,
        Finset.prod_insert (mt List.mem_toFinset.mp ha_not), dif_pos ha]
    · simp only [if_neg (mt hcond.mp hc), if_neg hc, mul_zero]

private lemma layerProduct_eq_ofLocal_layerUnitary (c : Fin 12) (q : ℚ) (X : Finset Site) :
    layerProduct (pairSupp c) (pairGate c q)
      ((closeUp c X).subtype fun u => isFirst c u = true) =
      ofLocal (closeUp c X) (layerUnitary c q X) := by
  let I : Finset {u : Site // isFirst c u = true} :=
    (closeUp c X).subtype fun u => isFirst c u = true
  have hsub : ∀ u ∈ I, pairSupp c u ≤ closeUp c X := by
    intro u hu w hw
    have huY : u.1 ∈ closeUp c X := Finset.mem_subtype.mp hu
    have hw' : w ∈ ({u.1, partner c u.1} : Finset Site) := hw
    rcases Finset.mem_insert.mp hw' with rfl | hw''
    · exact huY
    · rw [Finset.mem_singleton.mp hw'']
      exact partner_mem_closeUp c X ⟨u.1, huY⟩
  unfold layerProduct
  change (I.toList.map fun u => ofLocal (pairSupp c u) (pairGate c q u)).prod = _
  rw [list_prod_ofLocal_liftGate (pairSupp c) (pairGate c q) (closeUp c X) I.toList
    (fun u hu => hsub u (Finset.mem_toList.mp hu))]
  congr 1
  ext s t
  rw [listGateProd_apply (pairSupp c) (pairSupp_disjoint c) (pairGate c q) (closeUp c X)
    I.toList (Finset.nodup_toList I) (fun u hu => hsub u (Finset.mem_toList.mp hu)) s t]
  have hcov : ∀ v : closeUp c X,
      (∀ u ∈ I.toList, v.1 ∉ pairSupp c u) → s v = t v := by
    intro v hv
    exfalso
    cases hb : isFirst c v.1
    · have hw : partner c v.1 ∈ closeUp c X := partner_mem_closeUp c X v
      have hwf : isFirst c (partner c v.1) = true := by rw [isFirst_partner, hb]; rfl
      let u : {u : Site // isFirst c u = true} := ⟨partner c v.1, hwf⟩
      have hu : u ∈ I.toList := Finset.mem_toList.mpr (Finset.mem_subtype.mpr hw)
      apply hv u hu
      change v.1 ∈ ({partner c v.1, partner c (partner c v.1)} : Finset Site)
      simp only [partner_partner, Finset.mem_insert, Finset.mem_singleton, or_true]
    · let u : {u : Site // isFirst c u = true} := ⟨v.1, hb⟩
      have hu : u ∈ I.toList := Finset.mem_toList.mpr (Finset.mem_subtype.mpr v.2)
      apply hv u hu
      exact Finset.mem_insert_self _ _
  rw [if_pos hcov, Finset.toList_toFinset]
  have hfilt :
      layerUnitary c q X s t =
        ∏ v ∈ Finset.univ.filter (fun v : closeUp c X => isFirst c v.1 = true),
          gateEntry q (s v) (s ⟨partner c v, partner_mem_closeUp c X v⟩)
            (t v) (t ⟨partner c v, partner_mem_closeUp c X v⟩) := by
    rw [Finset.prod_filter]
    rfl
  rw [hfilt]
  refine Finset.prod_bij (fun u hu => (⟨u.1, Finset.mem_subtype.mp hu⟩ : closeUp c X))
    (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
    (fun u₁ _ u₂ _ h => Subtype.ext (Subtype.mk.inj h))
    (fun v hv => ⟨⟨v.1, (Finset.mem_filter.mp hv).2⟩, Finset.mem_subtype.mpr v.2, Subtype.ext rfl⟩)
    (fun u hu => ?_)
  simp only [dif_pos (hsub u hu)]
  rfl

private theorem exists_circuitState_aux (l : List (Fin 12 × ℚ)) :
    ∃ ω : State, ∀ (X : Finset Site) (A : Op X),
      ω (ofLocal X A) = circuitExpect l X A := by
  induction l with
  | nil =>
    let supp : Site → Finset Site := fun u => {u}
    let ρ : ∀ u : Site, Op (supp u) := fun _ s t =>
      if s = (fun _ => false) ∧ t = (fun _ => false) then 1 else 0
    have hdisj : Pairwise fun u v : Site => Disjoint (supp u) (supp v) :=
      fun _ _ h => Finset.disjoint_singleton.mpr h
    have hcover : ∀ u : Site, ∃ i : Site, u ∈ supp i :=
      fun u => ⟨u, Finset.mem_singleton_self u⟩
    have hρ_idem : ∀ u : Site, (ρ u)ᴴ * ρ u = ρ u := by
      intro u
      ext s t
      rw [Matrix.mul_apply]
      simp_rw [Matrix.conjTranspose_apply]
      have hterm : ∀ r : supp u → Bool,
          star (ρ u r s) * ρ u r t =
          if r = (fun _ => false) then
            (if s = (fun _ => false) ∧ t = (fun _ => false) then (1 : ℂ) else 0)
          else 0 := by
        intro r
        dsimp only [ρ]
        by_cases hr : r = (fun _ => false) <;>
        by_cases hs : s = (fun _ => false) <;>
        by_cases ht : t = (fun _ => false) <;>
        simp [hr, hs, ht]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp [ρ]
    have hρ : ∀ u : Site, (ρ u).PosSemidef := fun u => by
      rw [← hρ_idem u]
      exact Matrix.posSemidef_conjTranspose_mul_self (ρ u)
    have htr : ∀ u : Site, (ρ u).trace = 1 := fun u => by
      simp only [Matrix.trace, Matrix.diag, ρ, and_self]
      rw [Finset.sum_ite_eq']
      simp
    obtain ⟨ω, hω⟩ := exists_productState supp hdisj hcover ρ hρ htr
    refine ⟨ω, fun X A => ?_⟩
    have hX : ∀ u ∈ X, supp u ≤ X := fun u hu => Finset.singleton_subset_iff.mpr hu
    have hXcov : ∀ u ∈ X, ∃ i ∈ X, u ∈ supp i := fun u hu => ⟨u, hu, Finset.mem_singleton_self u⟩
    rw [hω X X hX hXcov A]
    have hprod : ∀ s t : X → Bool,
        (∏ i : X, ρ i.1 (fun v => s (includeSites (hX i.1 i.2) v))
          (fun v => t (includeSites (hX i.1 i.2) v))) =
        if s = (fun _ => false) ∧ t = (fun _ => false) then 1 else 0 := by
      intro s t
      by_cases hst : s = (fun _ => false) ∧ t = (fun _ => false)
      · rw [if_pos hst]
        apply Finset.prod_eq_one
        intro i _
        simp only [ρ, hst.1, hst.2, and_self, ite_true]
      · rw [if_neg hst]
        have hex : ∃ i : X, ¬ (s i = false ∧ t i = false) := by
          by_contra hall
          push_neg at hall
          exact hst ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
        obtain ⟨i, hi⟩ := hex
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp only [ρ]
        rw [if_neg]
        intro hpair
        apply hi
        exact ⟨congrFun hpair.1 ⟨i.1, Finset.mem_singleton_self i.1⟩,
          congrFun hpair.2 ⟨i.1, Finset.mem_singleton_self i.1⟩⟩
    simp_rw [hprod]
    have hite : ∀ s t : X → Bool,
        (if s = (fun _ => false) ∧ t = (fun _ => false) then (1 : ℂ) else 0) * A t s =
        if t = (fun _ => false) then (if s = (fun _ => false) then A t s else 0) else 0 := by
      intro s t
      by_cases hs : s = (fun _ => false) <;> by_cases ht : t = (fun _ => false) <;> simp [hs, ht]
    simp_rw [hite]
    simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_ite_eq']
    simp [circuitExpect]
  | cons cq rest ih =>
    rcases cq with ⟨c, q⟩
    obtain ⟨ω', hω'⟩ := ih
    obtain ⟨T, hT⟩ :=
      exists_layer (pairSupp c) (pairSupp_disjoint c) (pairGate c q) (pairGate_unitary c q)
    refine ⟨ω'.comp T, fun X A => ?_⟩
    let I : Finset {u : Site // isFirst c u = true} :=
      (closeUp c X).subtype fun u => isFirst c u = true
    have htouch : ∀ i : {u : Site // isFirst c u = true}, ¬ Disjoint (pairSupp c i) X → i ∈ I := by
      intro i hi
      rw [Finset.not_disjoint_iff] at hi
      obtain ⟨w, hwi, hwX⟩ := hi
      rw [Finset.mem_subtype]
      have hwi' : w ∈ ({i.1, partner c i.1} : Finset Site) := hwi
      rcases Finset.mem_insert.mp hwi' with rfl | hw'
      · exact subset_closeUp c X hwX
      · have hweq : w = partner c i.1 := Finset.mem_singleton.mp hw'
        have hp : partner c i.1 ∈ closeUp c X := subset_closeUp c X (hweq ▸ hwX)
        have hpp := partner_mem_closeUp c X ⟨partner c i.1, hp⟩
        simpa [partner_partner] using hpp
    rw [State.comp_apply, hT I X A htouch]
    rw [layerProduct_eq_ofLocal_layerUnitary c q X]
    rw [← ofLocal_inclusion (subset_closeUp c X) A, ← map_star, ← map_mul, ← map_mul]
    rw [hω']
    rfl

/-- The state of a finite-depth circuit that acts on the product state `|00…0⟩`. -/
theorem exists_circuitState (layers : List (Fin 12 × ℚ)) :
    ∃ ω : State, ∀ (X : Finset Site) (A : Op X),
      ω (ofLocal X A) = circuitExpect layers.reverse X A :=
  exists_circuitState_aux layers.reverse

private lemma shiftSites_apply (d : Cell) (u : Site) : shiftSites d u = (u.1 + d, u.2) := rfl

private lemma isFirst_shift_two (c : Fin 12) (d : Cell) (u : Site) :
    isFirst c (shiftSites ((2 : ℤ) • d) u) = isFirst c u := by
  unfold isFirst
  simp only [shiftSites_apply]
  by_cases h1 : 3 ≤ (c : ℕ) ∧ (c : ℕ) < 9
  · simp only [if_pos h1]
    by_cases h2 : ((c : ℕ) - 3) % 3 = 1
    · simp only [if_pos h2, Prod.snd_add, Prod.smul_snd, smul_eq_mul, decide_eq_decide]
      omega
    · simp only [if_neg h2, Prod.fst_add, Prod.smul_fst, smul_eq_mul, decide_eq_decide]
      omega
  · simp only [if_neg h1]

private lemma partner_shift_two (c : Fin 12) (d : Cell) (u : Site) :
    partner c (shiftSites ((2 : ℤ) • d) u) = shiftSites ((2 : ℤ) • d) (partner c u) := by
  unfold partner
  rw [isFirst_shift_two]
  simp only [shiftSites_apply]
  cases isFirst c u
  · simp only [Bool.false_eq_true, ite_false]
    exact Prod.ext (add_sub_right_comm u.1 ((2 : ℤ) • d) (colorStep c)) rfl
  · simp only [ite_true]
    exact Prod.ext (add_right_comm u.1 ((2 : ℤ) • d) (colorStep c)) rfl

private lemma closeUp_map_shift_two (c : Fin 12) (d : Cell) (X : Finset Site) :
    (closeUp c X).map (shiftSites ((2 : ℤ) • d)) =
      closeUp c (X.map (shiftSites ((2 : ℤ) • d))) := by
  ext u
  simp only [closeUp, Finset.mem_map, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨v, hv | ⟨w, hw, rfl⟩, rfl⟩
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨shiftSites ((2 : ℤ) • d) w, ⟨w, hw, rfl⟩, partner_shift_two c d w⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨v, ⟨w, hw, rfl⟩, rfl⟩)
    · exact ⟨v, Or.inl hv, rfl⟩
    · exact ⟨partner c w, Or.inr ⟨w, hw, rfl⟩, (partner_shift_two c d w).symm⟩

private lemma circuitExpect_embed_of_eq (l : List (Fin 12 × ℚ)) {X Y : Finset Site} (h : X = Y)
    (e : X ≃ Y) (he : ∀ x : X, (e x : Site) = x.1) (A : Op X) :
    circuitExpect l Y (embed e A) = circuitExpect l X A := by
  subst h
  have heid : (e : X → X) = id := funext fun x => Subtype.ext (he x)
  rw [heid, embed_id]

private lemma circuitExpect_map_shift_two (d : Cell) (l : List (Fin 12 × ℚ)) :
    ∀ (X : Finset Site) (A : Op X),
      circuitExpect l (X.map (shiftSites ((2 : ℤ) • d)))
        (embed (mapSites (shiftSites ((2 : ℤ) • d)) X) A) =
      circuitExpect l X A := by
  let φ : Site ↪ Site := shiftSites ((2 : ℤ) • d)
  induction l with
  | nil =>
    intro X A
    simp only [circuitExpect]
    rw [embed_apply_of _ _ (fun _ _ => rfl)]
    rfl
  | cons cq rest ih =>
    rcases cq with ⟨c, q⟩
    intro X A
    simp only [circuitExpect]
    have hclose : (closeUp c X).map φ = closeUp c (X.map φ) := closeUp_map_shift_two c d X
    let e : (closeUp c X).map φ ≃ closeUp c (X.map φ) :=
      { toFun := fun x => ⟨x.1, hclose ▸ x.2⟩
        invFun := fun y => ⟨y.1, hclose.symm ▸ y.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    have he : ∀ x : (closeUp c X).map φ, (e x : Site) = x.1 := fun _ => rfl
    let f : closeUp c X ↪ closeUp c (X.map φ) := (mapSites φ (closeUp c X)).trans e.toEmbedding
    have hf_surj : Function.Surjective f := by
      intro y
      have hy : y.1 ∈ (closeUp c X).map φ := hclose.symm ▸ y.2
      obtain ⟨w, hw, hwy⟩ := Finset.mem_map.mp hy
      exact ⟨⟨w, hw⟩, Subtype.ext hwy⟩
    have hU : embed f (layerUnitary c q X) = layerUnitary c q (X.map φ) := by
      ext s t
      have hrange : ∀ v : closeUp c (X.map φ), v ∉ Set.range f → s v = t v :=
        fun v hv => absurd (hf_surj v) hv
      rw [embed_apply_of f _ hrange]
      let ef : closeUp c X ≃ closeUp c (X.map φ) := Equiv.ofBijective f ⟨f.injective, hf_surj⟩
      simp only [layerUnitary]
      refine Fintype.prod_equiv ef _ _ fun u => ?_
      have hfirst : isFirst c (ef u).1 = isFirst c u.1 := isFirst_shift_two c d u.1
      have hpart :
          f ⟨partner c u.1, partner_mem_closeUp c X u⟩ =
            ⟨partner c (ef u).1, partner_mem_closeUp c (X.map φ) (ef u)⟩ :=
        Subtype.ext (partner_shift_two c d u.1).symm
      rw [hfirst]
      simp only [Function.comp_apply, hpart]
      rfl
    have hA : embed f (inclusion (subset_closeUp c X) A) =
        inclusion (subset_closeUp c (X.map φ)) (embed (mapSites φ X) A) := by
      simp only [inclusion, embedHom_apply]
      rw [embed_embed f.injective, embed_embed (includeSites (subset_closeUp c (X.map φ))).injective]
      congr 1
    have hM :
        (layerUnitary c q (X.map φ))ᴴ *
          inclusion (subset_closeUp c (X.map φ)) (embed (mapSites φ X) A) *
          layerUnitary c q (X.map φ) =
        embed e (embed (mapSites φ (closeUp c X))
          ((layerUnitary c q X)ᴴ * inclusion (subset_closeUp c X) A * layerUnitary c q X)) := by
      rw [embed_embed e.injective]
      change _ = embed f _
      rw [embed_mul f.injective, embed_mul f.injective, embed_conjTranspose, hU, hA]
    rw [hM, circuitExpect_embed_of_eq rest hclose e he]
    exact ih (closeUp c X) _

/-- The circuit energies do not change under translations by two cells. -/
theorem circuitBond_add_two (layers : List (Fin 12 × ℚ)) (a : Axis) (c d : Cell) (α : Fin 3) :
    circuitBond layers a (c + (2 : ℤ) • d) α = circuitBond layers a c α := by
  let φ : Site ↪ Site := shiftSites ((2 : ℤ) • d)
  let X : Finset Site := {(c, false), (c + step α, true)}
  let Y : Finset Site := {(c + (2 : ℤ) • d, false), (c + (2 : ℤ) • d + step α, true)}
  have hXY : X.map φ = Y := by
    ext u
    simp only [X, Y, φ, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
      shiftSites_apply]
    constructor
    · rintro ⟨v, rfl | rfl, rfl⟩
      · left; rfl
      · right; exact Prod.ext (add_right_comm c (step α) ((2 : ℤ) • d)) rfl
    · rintro (rfl | rfl)
      · exact ⟨(c, false), Or.inl rfl, rfl⟩
      · exact ⟨(c + step α, true), Or.inr rfl,
          Prod.ext (add_right_comm c (step α) ((2 : ℤ) • d)) rfl⟩
  let e : X.map φ ≃ Y :=
    { toFun := fun x => ⟨x.1, hXY ▸ x.2⟩
      invFun := fun y => ⟨y.1, hXY.symm ▸ y.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  have he : ∀ x : X.map φ, (e x : Site) = x.1 := fun _ => rfl
  have hspin :
      spin a (⟨(c + (2 : ℤ) • d, false), Finset.mem_insert_self _ _⟩ : Y) *
        spin a (⟨(c + (2 : ℤ) • d + step α, true),
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ : Y) =
      embed e (embed (mapSites φ X)
        (spin a (⟨(c, false), Finset.mem_insert_self _ _⟩ : X) *
          spin a (⟨(c + step α, true),
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ : X))) := by
    rw [embed_mul (mapSites φ X).injective, embed_spin (mapSites φ X).injective,
      embed_spin (mapSites φ X).injective, embed_mul e.injective,
      embed_spin e.injective, embed_spin e.injective]
    have h1 : (⟨(c + (2 : ℤ) • d, false), Finset.mem_insert_self _ _⟩ : Y) =
        e (mapSites φ X ⟨(c, false), Finset.mem_insert_self _ _⟩) := Subtype.ext rfl
    have h2 : (⟨(c + (2 : ℤ) • d + step α, true),
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ : Y) =
        e (mapSites φ X ⟨(c + step α, true),
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩) :=
      Subtype.ext (Prod.ext (add_right_comm c ((2 : ℤ) • d) (step α)) rfl)
    rw [h1, h2]
  unfold circuitBond
  change circuitExpect layers.reverse Y _ = circuitExpect layers.reverse X _
  rw [hspin, circuitExpect_embed_of_eq layers.reverse hXY e he]
  exact circuitExpect_map_shift_two d layers.reverse X _

private lemma re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma box_two : box 2 = ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset Cell) := by
  ext ⟨x, y⟩
  simp only [box, Finset.mem_product, Finset.mem_Ico, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq, Nat.cast_ofNat]
  omega

private lemma two_smul_spinMatrix_Y_unitary :
    ((2 : ℂ) • spinMatrix .Y)ᴴ * ((2 : ℂ) • spinMatrix .Y) = 1 := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    Fintype.sum_bool, smul_eq_mul]
  cases s <;> cases t <;>
    apply Complex.ext <;>
    simp [spinMatrix, Complex.star_def] <;>
    norm_num

private lemma two_smul_spinMatrix_Y_conj (b : Axis) :
    ((2 : ℂ) • spinMatrix .Y)ᴴ * spinMatrix b * ((2 : ℂ) • spinMatrix .Y) =
      (if b = .Y then (1 : ℂ) else -1) • spinMatrix b := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Fintype.sum_bool, smul_eq_mul]
  cases b <;> cases s <;> cases t <;>
    apply Complex.ext <;>
    simp [spinMatrix, Complex.star_def] <;>
    norm_num

private lemma two_smul_spinMatrix_Z_unitary :
    ((2 : ℂ) • spinMatrix .Z)ᴴ * ((2 : ℂ) • spinMatrix .Z) = 1 := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    Fintype.sum_bool, smul_eq_mul]
  cases s <;> cases t <;>
    apply Complex.ext <;>
    simp [spinMatrix, Complex.star_def] <;>
    norm_num

private lemma two_smul_spinMatrix_Z_conj (b : Axis) :
    ((2 : ℂ) • spinMatrix .Z)ᴴ * spinMatrix b * ((2 : ℂ) • spinMatrix .Z) =
      (if b = .Z then (1 : ℂ) else -1) • spinMatrix b := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Fintype.sum_bool, smul_eq_mul]
  cases b <;> cases s <;> cases t <;>
    apply Complex.ext <;>
    simp [spinMatrix, Complex.star_def] <;>
    norm_num

private lemma circuitState_rot_bondAt (layers : List (Fin 12 × ℚ))
    (π : Equiv.Perm Axis) (ε : Bool → Axis → ℂ)
    (V : Bool → Matrix Bool Bool ℂ) (hV : ∀ s, (V s)ᴴ * V s = 1)
    (hrot : ∀ s b, (V s)ᴴ * spinMatrix b * V s = ε s b • spinMatrix (π b)) :
    ∃ φ : State, ∀ (Δ : ℝ) (c : Cell) (α : Fin 3),
      φ (bondAt Δ (c, α)) =
        (ε false .X * ε true .X) * circuitBond layers (π .X) c α +
        (ε false .Y * ε true .Y) * circuitBond layers (π .Y) c α +
        (Δ : ℂ) * ((ε false .Z * ε true .Z) * circuitBond layers (π .Z) c α) := by
  obtain ⟨ω, hω⟩ := exists_circuitState layers
  obtain ⟨T, hT⟩ := exists_siteRotation π ε V hV hrot
  refine ⟨ω.comp T, fun Δ c α => ?_⟩
  have hbond : ∀ b : Axis,
      (ω.comp T) (spinAt b (c, false) * spinAt b (c + step α, true)) =
        (ε false b * ε true b) * circuitBond layers (π b) c α := by
    intro b
    rw [State.comp_apply, map_mul, hT b (c, false), hT b (c + step α, true),
      smul_mul_assoc, mul_smul_comm, smul_smul]
    change ω.toLinearMap _ = _
    rw [map_smul, smul_eq_mul]
    congr 1
    let X : Finset Site := {(c, false), (c + step α, true)}
    have h1 : spinAt (π b) (c, false) =
        ofLocal X (spin (π b) ⟨(c, false), Finset.mem_insert_self _ _⟩) :=
      (ofLocal_spin X (π b) ⟨(c, false), Finset.mem_insert_self _ _⟩).symm
    have h2 : spinAt (π b) (c + step α, true) =
        ofLocal X (spin (π b) ⟨(c + step α, true),
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩) :=
      (ofLocal_spin X (π b) ⟨(c + step α, true),
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩).symm
    rw [h1, h2, ← map_mul]
    exact hω X _
  unfold bondAt
  change (ω.comp T).toLinearMap _ = _
  simp only [map_add, map_smul, smul_eq_mul]
  change (ω.comp T) _ + (ω.comp T) _ + (Δ : ℂ) * (ω.comp T) _ = _
  rw [hbond .X, hbond .Y, hbond .Z]

/-- **The energy ceiling of a circuit.** The checked energy of a circuit bounds the ground-state
energy per site for every anisotropy. -/
theorem circuit_ceiling {a : Comp} {layers : List (Fin 12 × ℚ)} {c₀ c₁ : ℚ}
    (h : CircuitCheck a layers c₀ c₁) {Δ ε₀ : ℝ} (hε : IsGroundEnergyDensity Δ ε₀) :
    ε₀ ≤ c₀ + c₁ * Δ := by
  have hcomp : ∀ b : Axis,
      (∑ c ∈ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset Cell),
        ∑ α : Fin 3, (circuitBond layers b c α).re) =
      8 * circuitComponent layers b := by
    intro b
    unfold circuitComponent
    rw [re_sum]
    simp_rw [re_sum]
    ring
  cases a with
  | Z =>
    let V : Bool → Matrix Bool Bool ℂ := fun s => if s then (2 : ℂ) • spinMatrix .Y else 1
    let ε : Bool → Axis → ℂ := fun s b => if s then (if b = .Y then 1 else -1) else 1
    have hV : ∀ s, (V s)ᴴ * V s = 1 := by
      intro s
      cases s
      · simp [V]
      · exact two_smul_spinMatrix_Y_unitary
    have hrot : ∀ s b, (V s)ᴴ * spinMatrix b * V s = ε s b • spinMatrix ((1 : Equiv.Perm Axis) b) := by
      intro s b
      cases s
      · simp [V, ε]
      · simpa [V, ε] using two_smul_spinMatrix_Y_conj b
    obtain ⟨φ, hφ_raw⟩ := circuitState_rot_bondAt layers 1 ε V hV hrot
    have hφ : ∀ (c : Cell) (α : Fin 3),
        φ (bondAt Δ (c, α)) =
          -circuitBond layers .X c α + circuitBond layers .Y c α +
            (Δ : ℂ) * (-circuitBond layers .Z c α) := by
      intro c α
      simpa [ε] using hφ_raw Δ c α
    have hper : ∀ (c d : Cell) (α : Fin 3),
        φ (bondAt Δ (c + (2 : ℤ) • d, α)) = φ (bondAt Δ (c, α)) := by
      intro c d α
      rw [hφ, hφ, circuitBond_add_two, circuitBond_add_two, circuitBond_add_two]
    calc ε₀
        ≤ (∑ c ∈ box 2, ∑ α : Fin 3, (φ (bondAt Δ (c, α))).re) / (2 * (2 : ℕ) ^ 2) :=
          φ.energyDensity_le (P := 2) (by norm_num) hper hε
      _ = (c₀ : ℝ) + (c₁ : ℝ) * Δ := by
        rw [box_two]
        have hterm : ∀ (c : Cell) (α : Fin 3),
            (φ (bondAt Δ (c, α))).re =
              -(circuitBond layers .X c α).re + (circuitBond layers .Y c α).re +
                (-Δ) * (circuitBond layers .Z c α).re := by
          intro c α
          rw [hφ]
          simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
        rw [hcomp .X, hcomp .Y, hcomp .Z]
        rcases h with ⟨h0, h1⟩
        rw [← h0, ← h1, Nat.cast_ofNat]
        ring
  | X =>
    let π : Equiv.Perm Axis := Equiv.swap Axis.Y Axis.Z
    obtain ⟨V₀, ε₀', hV₀, hε₀', hrot₀⟩ := exists_axisRotation π
    let σZ : Matrix Bool Bool ℂ := (2 : ℂ) • spinMatrix .Z
    let η : Axis → ℂ := fun b => if b = .Z then 1 else -1
    have hσZ_unit : σZᴴ * σZ = 1 := two_smul_spinMatrix_Z_unitary
    have hσZ_conj : ∀ b, σZᴴ * spinMatrix b * σZ = η b • spinMatrix b := two_smul_spinMatrix_Z_conj
    let V : Bool → Matrix Bool Bool ℂ := fun s => if s then σZ * V₀ else V₀
    let ε : Bool → Axis → ℂ := fun s b => if s then η b * ε₀' b else ε₀' b
    have hV : ∀ s, (V s)ᴴ * V s = 1 := by
      intro s
      cases s
      · exact hV₀
      · show (σZ * V₀)ᴴ * (σZ * V₀) = 1
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc σZᴴ,
          hσZ_unit, Matrix.one_mul, hV₀]
    have hrot : ∀ s b, (V s)ᴴ * spinMatrix b * V s = ε s b • spinMatrix (π b) := by
      intro s b
      cases s
      · exact hrot₀ b
      · show (σZ * V₀)ᴴ * spinMatrix b * (σZ * V₀) = (η b * ε₀' b) • spinMatrix (π b)
        calc (σZ * V₀)ᴴ * spinMatrix b * (σZ * V₀)
            = V₀ᴴ * (σZᴴ * spinMatrix b * σZ) * V₀ := by
              rw [Matrix.conjTranspose_mul]
              simp only [Matrix.mul_assoc]
          _ = V₀ᴴ * (η b • spinMatrix b) * V₀ := by rw [hσZ_conj b]
          _ = η b • (V₀ᴴ * spinMatrix b * V₀) := by rw [Matrix.mul_smul, Matrix.smul_mul]
          _ = η b • (ε₀' b • spinMatrix (π b)) := by rw [hrot₀ b]
          _ = (η b * ε₀' b) • spinMatrix (π b) := by rw [smul_smul]
    have hε_prod : ∀ b : Axis, ε false b * ε true b = η b := by
      intro b
      simp only [ε, Bool.false_eq_true, ite_false, ite_true]
      rcases hε₀' b with h1 | h1 <;> rw [h1] <;> ring
    have hπX : π .X = .X := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have hπY : π .Y = .Z := Equiv.swap_apply_left Axis.Y Axis.Z
    have hπZ : π .Z = .Y := Equiv.swap_apply_right Axis.Y Axis.Z
    obtain ⟨φ, hφ_raw⟩ := circuitState_rot_bondAt layers π ε V hV hrot
    have hφ : ∀ (c : Cell) (α : Fin 3),
        φ (bondAt Δ (c, α)) =
          -circuitBond layers .X c α + -circuitBond layers .Z c α +
            (Δ : ℂ) * circuitBond layers .Y c α := by
      intro c α
      have h1 := hφ_raw Δ c α
      rw [hε_prod .X, hε_prod .Y, hε_prod .Z, hπX, hπY, hπZ] at h1
      simpa [η] using h1
    have hper : ∀ (c d : Cell) (α : Fin 3),
        φ (bondAt Δ (c + (2 : ℤ) • d, α)) = φ (bondAt Δ (c, α)) := by
      intro c d α
      rw [hφ, hφ, circuitBond_add_two, circuitBond_add_two, circuitBond_add_two]
    calc ε₀
        ≤ (∑ c ∈ box 2, ∑ α : Fin 3, (φ (bondAt Δ (c, α))).re) / (2 * (2 : ℕ) ^ 2) :=
          φ.energyDensity_le (P := 2) (by norm_num) hper hε
      _ = (c₀ : ℝ) + (c₁ : ℝ) * Δ := by
        rw [box_two]
        have hterm : ∀ (c : Cell) (α : Fin 3),
            (φ (bondAt Δ (c, α))).re =
              -(circuitBond layers .X c α).re + -(circuitBond layers .Z c α).re +
                Δ * (circuitBond layers .Y c α).re := by
          intro c α
          rw [hφ]
          simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
        rw [hcomp .X, hcomp .Y, hcomp .Z]
        rcases h with ⟨h0, h1⟩
        rw [← h0, ← h1, Nat.cast_ofNat]
        ring

end HoneycombXXZ
