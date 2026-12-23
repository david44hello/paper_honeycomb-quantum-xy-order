-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HoneycombXY.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Abstract Interface Consistency Examples for `HoneycombXY.Defs`

Constructs concrete mathematical instances of every typed hypothesis structure in
`HoneycombXY.Defs`, showing that each abstract interface is inhabited and logically
consistent (these are minimal abstract consistency examples — e.g. a singleton
zero-energy bulk system, `1 × 1` identity witnesses, a sample integral value `3/2`,
and interior Table 5 bracket values — rather than the physical multi-MB replay
instances verified externally).
-/

namespace HoneycombXY.NonVacuity

open scoped Matrix BigOperators

lemma posDef_one_fin1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one, fun x hx => ?_⟩
  have hx0 : x 0 ≠ 0 := by
    intro h0; apply hx; ext i; fin_cases i; exact h0
  simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, star_trivial]
  exact mul_self_pos.mpr hx0

/-- Concrete `GNSSSBData` instance on `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) with `m² = 1/4`. -/
noncomputable def gnsWitness : GNSSSBData (EuclideanSpace ℝ (Fin 2)) where
  Ω := EuclideanSpace.equiv (Fin 2) ℝ |>.symm ![1, 0]
  ψ := EuclideanSpace.equiv (Fin 2) ℝ |>.symm ![0, 1 / 2]
  D0 :=
    { toFun := fun v => EuclideanSpace.equiv (Fin 2) ℝ |>.symm ![(1 / 2) * v 1, (1 / 2) * v 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  mSq := 1 / 4
  hmSq_pos := by norm_num
  hΩ_norm := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  hψ_norm := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
    norm_num
  horth := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
  hD0_ΩΩ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
  hD0_ψψ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
  hD0_Ωψ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
    norm_num
  hD0_ψΩ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
    norm_num

/-- Concrete `BulkFieldSystem Unit` instance with constant pressure `p = 0`. -/
def bulkFieldWitness : BulkFieldSystem Unit where
  zero := ()
  g := 1
  hg_pos := by norm_num
  p := fun _ => 0
  D := fun _ _ => 0
  hD_nonneg := fun _ _ => le_rfl
  hD_zero := fun _ => rfl
  hCS := fun _ => by simp
  hStrip := fun _ _ => ⟨1, by norm_num, fun _ => (), by simp, fun _ => rfl, by simp⟩

/-- Concrete `KrausIRData` instance with Dirac mass at `E = 1`, `ρ ≡ 1`, `g = 1`, `κ = 2`. -/
noncomputable def krausIRWitness : KrausIRData where
  g := 1
  hg_pos := by norm_num
  κ := 2
  hκ_nonneg := by norm_num
  commExp := 1
  hcomm_nonneg := by norm_num
  crossExp := 0
  rem := fun _ _ => 0
  hrem_bound := fun _ => ⟨0, fun _ _ _ => by simp⟩
  hchannel := fun ζ t ht => by
    simp only [mul_zero, Complex.zero_re, sub_zero, add_zero, mul_one]
    have h1 : 0 ≤ Complex.normSq ζ := Complex.normSq_nonneg ζ
    positivity
  μF := MeasureTheory.Measure.dirac 1
  hμF_support := by
    have hms : MeasurableSet {E : ℝ | (0 : ℝ) ≤ E} := measurableSet_Ici
    rw [MeasureTheory.ae_dirac_iff hms]
    norm_num
  ρ := fun _ => 1
  hρ_meas := measurable_const
  hρ_nonneg := Filter.Eventually.of_forall fun _ => by norm_num
  hρ_int := MeasureTheory.integrable_dirac (by norm_num)
  hρ_norm := by
    rw [MeasureTheory.integral_dirac' _ _
      (by fun_prop : MeasureTheory.StronglyMeasurable (fun E : ℝ => (1 : ℝ) ^ 2 * E))]
    norm_num
  hμF_radon := by
    classical
    ext s hs
    rw [MeasureTheory.withDensity_apply _ hs, MeasureTheory.setLIntegral_dirac' _ hs]
    · by_cases h1 : (1 : ℝ) ∈ s <;> simp [h1]
    · exact (measurable_const.mul measurable_id).ennreal_ofReal
  hμF_finite := by simp
  M_ir := fun _ _ => 0
  hM_ir_bound := fun k1 k2 v => by
    dsimp only
    rw [Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re, mul_zero, one_div, inv_one, one_mul]
    simp only [blochK, blochA, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte, Fin.zero_ne_one, Fin.one_eq_zero_iff,
      show (2 : ℕ) ≠ 1 by decide, mul_one, mul_zero]
    have hnorm : ‖blochF k1 k2‖ ≤ 3 := by
      unfold blochF
      calc ‖1 + Complex.exp (-(Complex.I * (k1 : ℂ))) + Complex.exp (-(Complex.I * (k2 : ℂ)))‖
          ≤ ‖(1 : ℂ) + Complex.exp (-(Complex.I * (k1 : ℂ)))‖
            + ‖Complex.exp (-(Complex.I * (k2 : ℂ)))‖ := norm_add_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖Complex.exp (-(Complex.I * (k1 : ℂ)))‖)
            + ‖Complex.exp (-(Complex.I * (k2 : ℂ)))‖ := by
            linarith [norm_add_le (1 : ℂ) (Complex.exp (-(Complex.I * (k1 : ℂ))))]
        _ = 3 := by
            have hexp : ∀ θ : ℝ, ‖Complex.exp (-(Complex.I * (θ : ℂ)))‖ = 1 := fun θ => by
              rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]
            rw [norm_one, hexp k1, hexp k2]
            norm_num
    have hcs : |(star (v 0) * (blochF k1 k2 * v 1)).re| ≤ 3 * ‖v 0‖ * ‖v 1‖ := by
      calc |(star (v 0) * (blochF k1 k2 * v 1)).re|
          ≤ ‖star (v 0) * (blochF k1 k2 * v 1)‖ := Complex.abs_re_le_norm _
        _ = ‖v 0‖ * (‖blochF k1 k2‖ * ‖v 1‖) := by rw [norm_mul, norm_mul, norm_star]
        _ ≤ ‖v 0‖ * (3 * ‖v 1‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)) (norm_nonneg _)
        _ = 3 * ‖v 0‖ * ‖v 1‖ := by ring
    have hconj : (star (v 1) * (star (blochF k1 k2) * v 0)).re
        = (star (v 0) * (blochF k1 k2 * v 1)).re := by
      have h : star (star (v 1) * (star (blochF k1 k2) * v 0))
          = star (v 0) * (blochF k1 k2 * v 1) := by
        simp only [star_mul', star_star]; ring
      rw [← h, Complex.star_def, Complex.conj_re]
    have hsq0 : (star (v 0) * ((3 : ℂ) * v 0)).re = 3 * ‖v 0‖ ^ 2 := by
      rw [show star (v 0) * ((3 : ℂ) * v 0) = (3 : ℂ) * (star (v 0) * v 0) by ring,
        Complex.star_def, Complex.conj_mul']
      norm_cast
    have hsq1 : (star (v 1) * ((3 : ℂ) * v 1)).re = 3 * ‖v 1‖ ^ 2 := by
      rw [show star (v 1) * ((3 : ℂ) * v 1) = (3 : ℂ) * (star (v 1) * v 1) by ring,
        Complex.star_def, Complex.conj_mul']
      norm_cast
    have hgoal_eq : (star (v 0) * (((3 : ℂ) - 0) * v 0 + (0 - blochF k1 k2) * v 1)
        + star (v 1) * ((0 - star (blochF k1 k2)) * v 0 + ((3 : ℂ) - 0) * v 1)).re
        = 3 * ‖v 0‖ ^ 2 + 3 * ‖v 1‖ ^ 2 - 2 * (star (v 0) * (blochF k1 k2 * v 1)).re := by
      have h1 : star (v 0) * (((3 : ℂ) - 0) * v 0 + (0 - blochF k1 k2) * v 1)
          + star (v 1) * ((0 - star (blochF k1 k2)) * v 0 + ((3 : ℂ) - 0) * v 1)
          = star (v 0) * ((3 : ℂ) * v 0) + star (v 1) * ((3 : ℂ) * v 1)
            - star (v 0) * (blochF k1 k2 * v 1)
            - star (v 1) * (star (blochF k1 k2) * v 0) := by ring
      rw [h1]
      simp only [Complex.sub_re, Complex.add_re, hsq0, hsq1, hconj]
      ring
    rw [hgoal_eq]
    have habs : (star (v 0) * (blochF k1 k2 * v 1)).re ≤ 3 * ‖v 0‖ * ‖v 1‖ :=
      le_trans (le_abs_self _) hcs
    nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖)]

/-- Concrete `C6vStateData Bool Unit` instance with `m² = 1/10`, `ε₀ = -1/2`. -/
noncomputable def c6vWitness : C6vStateData Bool Unit where
  ω := fun _ b => if b then (-1 / 3 : ℂ) else 0
  g := 1
  hg_pos := by norm_num
  ε0 := -1 / 2
  bondOp := fun _ => true
  hbond_avg := fun _ => by
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h12_nat : Fintype.card (DihedralGroup 6) = 12 := by decide
    have h12 : (Fintype.card (DihedralGroup 6) : ℂ) = 12 := by exact_mod_cast h12_nat
    rw [h12]
    norm_num
  commH := fun _ => false
  hstat := fun _ _ => by simp
  pertOp := fun _ => false
  hpert := fun _ _ => by simp
  sourceOp := fun _ _ => false
  kappa := fun _ => 0
  hkraus := fun _ _ _ => by simp
  ballSeq := fun _ _ => 1 / 10
  mSq := 1 / 10
  hball_tendsto := tendsto_const_nhds
  hball_diff := ⟨0, fun _ _ => by simp⟩

/-- Concrete `EvenJQuadratureData 1` instance (1-node Dirac mass at `t = 1`). -/
def evenJWitness : EvenJQuadratureData 1 where
  hk_pos := by norm_num
  A := 1
  mom := fun _ => 1
  m := 1
  hm_pos := by norm_num
  hm_le := le_rfl
  w := fun _ => 1
  t := fun _ => 1
  hw_pos := fun _ => by norm_num
  ht_nonneg := fun _ => by norm_num
  hmatch0 := by simp
  hmatch := fun _ _ => by simp
  hpos_top := fun _ _ => by simp

/-- Concrete `StripMPSData` instance with `W = 10, Lpatch = 10, ε₀(Δ) = -1/2 - (1/4) Δ`. -/
noncomputable def stripMPSWitness : StripMPSData where
  W := 10
  hW_ge := by norm_num
  Lpatch := 10
  hL_ge := by norm_num
  δch := 0
  hδ_nonneg := le_rfl
  eX := -1 / 4
  eY := -1 / 4
  eZ := -1 / 4
  eX_exact := -1 / 4
  eY_exact := -1 / 4
  eZ_exact := -1 / 4
  ρX := 0
  ρY := 0
  ρZ := 0
  hρX_nonneg := le_rfl
  hρY_nonneg := le_rfl
  hρZ_nonneg := le_rfl
  herrX := by simp
  herrY := by simp
  herrZ := by simp
  ε0 := fun Δ => -(1 / 2 : ℝ) - (1 / 4 : ℝ) * Δ
  hvar_patch := fun Δ hΔ => by
    have hmax : (1 : ℝ) ≤ max (1 : ℝ) ((1 + Δ) / 2) := le_max_left _ _
    linarith
  eRotX := fun Δ => ((1 + Δ) / 2) * (-(1 / 2 : ℝ) - (1 / 4 : ℝ) * (2 / (1 + Δ)))
  eRotY := fun Δ => ((1 + Δ) / 2) * (-(1 / 2 : ℝ) - (1 / 4 : ℝ) * (2 / (1 + Δ)))
  hrot_varX := fun Δ hΔ _ => by
    have hpos : (0 : ℝ) < 1 + Δ := by linarith
    have hval : ((1 + Δ) / 2) * (-(1 / 2 : ℝ) - (1 / 4 : ℝ) * (2 / (1 + Δ)))
        = -(1 / 2 : ℝ) - (1 / 4 : ℝ) * Δ := by field_simp [ne_of_gt hpos]; ring
    linarith
  hrot_varY := fun Δ hΔ _ => by
    have hpos : (0 : ℝ) < 1 + Δ := by linarith
    have hval : ((1 + Δ) / 2) * (-(1 / 2 : ℝ) - (1 / 4 : ℝ) * (2 / (1 + Δ)))
        = -(1 / 2 : ℝ) - (1 / 4 : ℝ) * Δ := by field_simp [ne_of_gt hpos]; ring
    linarith
  hrot_avg := fun _ _ _ => by ring

/-- Concrete `ContractionNormData 2` instance with `W = 10` and `Ωskew = !![0, 1; -1, 0]`. -/
def contractionWitness : ContractionNormData 2 where
  W := 10
  hW_ge := by norm_num
  U := 2 ^ 58
  hU_pos := by norm_num
  dIn := 2
  dOut := 2
  dVirt := 2
  hdIn_nonneg := by norm_num
  hdOut_nonneg := by norm_num
  hdVirt_pos := by norm_num
  normR_F := 0
  normN_F := 0
  hR_nonneg := le_rfl
  hN_nonneg := le_rfl
  bMax := 1
  hb_i_le := by norm_num
  hb_i_small := by norm_num
  Ωskew := !![0, 1; -1, 0]
  hΩ_skew := by ext i j; fin_cases i <;> fin_cases j <;> simp
  εgate := 0
  hεgate_nonneg := le_rfl

def mkPt6 (b μ mVal : ℝ) (hμ : 0 ≤ μ) (hb : b < mVal) :
    Σ N, PointWitness6 N :=
  ⟨1, {
    b := b
    μ := μ
    hμ_nonneg := hμ
    energyGain := 0
    henergy_nonneg := le_rfl
    M := 1
    hPos := posDef_one_fin1
    evalM := mVal - b
    heval_pos := fun _ => by linarith
    mSqVal := mVal
    heval_upper := by linarith
  }⟩

noncomputable def mkEP (ΔL ΔR b : ℝ) (hΔ : ΔL ≤ ΔR) (hb : b < 1 / 4) :
    Σ N, EasyPlaneSegmentWitness N :=
  ⟨1, {
    ΔL := ΔL
    ΔR := ΔR
    hΔ_le := hΔ
    b := b
    M0 := 1
    M1 := 0
    hPosL := by simpa using posDef_one_fin1
    hPosR := by simpa using posDef_one_fin1
    evalM := fun _ => 1 / 4 - b
    heval_pos := fun _ _ _ _ => by linarith
    mXSq := fun _ => 1 / 4
    heval_upper := fun _ _ _ => le_rfl
  }⟩

noncomputable def mkEA (ΔL ΔR b : ℝ) (hLpos : 0 < ΔL) (hΔ : ΔL < ΔR) (hb : b < 1 / 4) :
    Σ N, EasyAxisSegmentWitness N :=
  ⟨1, {
    ΔL := ΔL
    ΔR := ΔR
    hΔL_pos := hLpos
    hΔ_lt := hΔ
    b := b
    yL := Real.sqrt (2 / ΔL)
    yR := Real.sqrt (2 / ΔR)
    hyL := le_rfl
    hyR := le_rfl
    M0 := 1
    M1 := 0
    hPosL := by simpa using posDef_one_fin1
    hPosR := by simpa using posDef_one_fin1
    α0 := 0
    αX := 0
    hα0_nonneg := le_rfl
    hαX_nonneg := le_rfl
    cBarX := fun _ => 0
    hcBarX_nonneg := fun _ _ _ => le_rfl
    evalM := fun _ => 1 / 4 - b
    heval_pos := fun _ _ _ _ => by linarith
    mZSq := fun _ => 1 / 4
    heval_upper := fun _ _ _ => by simp
  }⟩

/-- Concrete `IntervalCertBundle` instance with `m_X² ≡ 1/4`, `m_Z² ≡ 1/4`. -/
noncomputable def intervalCertWitness : IntervalCertBundle where
  mXSq := fun _ => 1 / 4
  mZSq := fun _ => 1 / 4
  pt0 := mkPt6 (1 / 100) (1522 / 1000) (1 / 4) (by norm_num) (by norm_num)
  hpt0 := ⟨rfl, rfl, rfl⟩
  pt2 := mkPt6 (1 / 25) (1919 / 1000) (1 / 4) (by norm_num) (by norm_num)
  hpt2 := ⟨rfl, rfl, rfl⟩
  ep1 := mkEP 0 (8 / 25) (1 / 1000) (by norm_num) (by norm_num)
  hep1_range := ⟨rfl, rfl, rfl, rfl⟩
  ep2 := mkEP (8 / 25) (2 / 5) (1 / 20000) (by norm_num) (by norm_num)
  hep2_range := ⟨rfl, rfl, rfl, rfl⟩
  ep3 := mkEP (2 / 5) (203 / 500) (1 / 100000) (by norm_num) (by norm_num)
  hep3_range := ⟨rfl, rfl, rfl, rfl⟩
  ep4 := mkEP (203 / 500) (821 / 2000) (1 / 100000) (by norm_num) (by norm_num)
  hep4_range := ⟨rfl, rfl, rfl, rfl⟩
  ep5 := mkEP (821 / 2000) (47 / 100) (1 / 100000) (by norm_num) (by norm_num)
  hep5_range := ⟨rfl, rfl, rfl, rfl⟩
  ea1 := mkEA (13399 / 10000) (2731 / 2000) (1 / 200000) (by norm_num) (by norm_num) (by norm_num)
  hea1_range := ⟨rfl, rfl, rfl, rfl⟩
  ea2 := mkEA (2731 / 2000) (1367 / 1000) (1 / 200000) (by norm_num) (by norm_num) (by norm_num)
  hea2_range := ⟨rfl, rfl, rfl, rfl⟩
  ea3 := mkEA (1367 / 1000) (11 / 8) (1 / 10000) (by norm_num) (by norm_num) (by norm_num)
  hea3_range := ⟨rfl, rfl, rfl, rfl⟩
  ea4 := mkEA (11 / 8) (7 / 5) (1 / 10000) (by norm_num) (by norm_num) (by norm_num)
  hea4_range := ⟨rfl, rfl, rfl, rfl⟩
  ea5 := mkEA (7 / 5) 2 (1 / 1000) (by norm_num) (by norm_num) (by norm_num)
  hea5_range := ⟨rfl, rfl, rfl, rfl⟩

/-- Concrete `TailCertData` instance (`c̄_X = 1/12`, `c̄_Z = 1/4`, `ε₀(Δ) = -1/4 - (3/8) Δ`,
`m_Z²(Δ) = 1/4`), sharing `m_Z² ≡ 1/4` with `intervalCertWitness`. -/
noncomputable def tailCertWitness : TailCertData where
  mZSq := fun _ => 1 / 4
  ε0 := fun Δ => -(1 / 4 : ℝ) - (3 / 8 : ℝ) * Δ
  cBarX := fun _ => 1 / 12
  cBarZ := fun _ => 1 / 4
  henergy := fun _ _ => by ring
  hcBarX_nonneg := fun _ _ => by norm_num
  hcBarZ_le := fun _ _ => le_rfl
  hcircuit3 := fun Δ hΔ => by linarith
  evalM2 := fun _ => 1 / 1000
  hevalM2_pos := fun _ _ => by norm_num
  hevalM2_upper := fun _ _ => by norm_num
  handerson := fun _ _ _ => by norm_num
  hneel := fun _ Δ _ => by linarith
  I_BZ := 3 / 2
  hIBZ_nonneg := by norm_num
  hIBZ_upper := by norm_num
  hsumrule_const := fun Δ hΔ => by
    have hnonneg : 0 ≤ Real.sqrt ((1 / 12 : ℝ) / (2 * Δ)) * (3 / 2 : ℝ) := by positivity
    linarith

/-- Concrete abstract consistency example for `HexagonBracketCertData` using interior
values inside the Table 5 intervals. -/
def hexagonBracketWitness : HexagonBracketCertData where
  L_stat := ![0.0414974, 0.02668905, 0.00404855, 0.0779565]
  S_stat := ![0.0444268, 0.0282361, 0.00551635, 0.08244737]
  F_exc := ![0.04442682, 0.02823612, 0.00551636, 0.08244738]
  hchain := fun i => by fin_cases i <;> constructor <;> norm_num
  hL_bounds := by norm_num
  hSF_bounds := by norm_num

end HoneycombXY.NonVacuity
