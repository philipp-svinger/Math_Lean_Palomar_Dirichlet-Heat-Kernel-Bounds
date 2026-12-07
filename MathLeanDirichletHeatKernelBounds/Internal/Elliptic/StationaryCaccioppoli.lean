/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryTailL2Bound
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Stationary
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffLevelHomogeneousCaccioppoli
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An all-dimension stationary fractional Caccioppoli estimate obtained from
the actual parabolic weak-solution estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

private theorem stationaryCaccioppoli_eLpNorm_two_toReal_sq_eq_integral_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : α → ℝ) (hg : MemLp g (2 : ℝ≥0∞) μ) :
    (eLpNorm g 2 μ).toReal ^ 2 = ∫ x, g x ^ 2 ∂μ := by
  have hnorm : eLpNorm g 2 μ = ENNReal.ofReal
      (Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) := by
    have h := hg.eLpNorm_eq_integral_rpow_norm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    simpa [Real.sqrt_eq_rpow] using h
  rw [hnorm, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt]
  · simp only [Real.norm_eq_abs, sq_abs]
  · exact integral_nonneg (fun x => sq_nonneg ‖g x‖)

private theorem stationaryCaccioppoli_integral_const_Ioo
    (a b c : ℝ) (hab : a < b) :
    (∫ _t in Ioo a b, c) = (b - a) * c := by
  rw [integral_const]
  simp only [smul_eq_mul, Measure.restrict_apply_univ, measureReal_def,
    Real.volume_Ioo]
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]

private theorem stationaryCaccioppoli_remove_time_scale
    {d : ℕ} {s R C mass tailValue : ℝ} {energy massNorm tailNorm : ℝ≥0∞}
    (hR : 0 < R) (hC : 0 ≤ C) (hMassFin : massNorm < ∞) (hTailFin : tailNorm < ∞)
    (hMass : massNorm.toReal ^ 2 = R ^ (2 * s) * mass)
    (hTail : tailNorm.toReal ^ 2 = R ^ (2 * s) * tailValue ^ 2)
    (hBound : ENNReal.ofReal ((R / 2) ^ (2 * s)) * energy ≤ ENNReal.ofReal C *
      (ENNReal.ofReal (R ^ (-2 * s)) * massNorm ^ 2 +
        ENNReal.ofReal (R ^ ((d : ℝ) - 2 * s)) * tailNorm ^ 2)) :
    energy < ∞ ∧ energy.toReal ≤ (C * (2 : ℝ) ^ (2 * s)) *
      (R ^ (-2 * s) * mass + R ^ ((d : ℝ) - 2 * s) * tailValue ^ 2) := by
  have hL := Real.rpow_pos_of_pos hR (2 * s)
  have hLh := Real.rpow_pos_of_pos (half_pos hR) (2 * s)
  have hMassTop : ENNReal.ofReal (R ^ (-2 * s)) * massNorm ^ 2 < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hMassFin)
  have hTailTop : ENNReal.ofReal (R ^ ((d : ℝ) - 2 * s)) * tailNorm ^ 2 < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hTailFin)
  have hTop := ENNReal.mul_lt_top (show ENNReal.ofReal C < ∞ from ENNReal.ofReal_lt_top)
    (ENNReal.add_lt_top.mpr ⟨hMassTop, hTailTop⟩)
  refine ⟨ENNReal.lt_top_of_mul_ne_top_right (hBound.trans_lt hTop).ne
    (ENNReal.ofReal_pos.mpr hLh).ne', ?_⟩
  have hReal := ENNReal.toReal_mono hTop.ne hBound
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add hMassTop.ne hTailTop.ne, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hLh.le, ENNReal.toReal_ofReal hC,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _), hMass, hTail] at hReal
  have hScale : (R / 2) ^ (2 * s) = R ^ (2 * s) * ((2 : ℝ) ^ (2 * s))⁻¹ := by
    rw [Real.div_rpow hR.le (by norm_num), div_eq_mul_inv]
  rw [hScale] at hReal
  have hCancel : ((2 : ℝ) ^ (2 * s))⁻¹ * energy.toReal ≤
      C * (R ^ (-2 * s) * mass + R ^ ((d : ℝ) - 2 * s) * tailValue ^ 2) := by
    apply (mul_le_mul_iff_right₀ hL).mp
    convert hReal using 1
    · ring
    · ring
  exact ((inv_mul_le_iff₀' (Real.rpow_pos_of_pos (by norm_num) _)).mp hCancel).trans_eq (by ring)

/-- A nonnegative stationary weakly harmonic interaction lift satisfies the
all-dimension regional fractional Caccioppoli estimate. The constant is fixed
before the center, radius, kernel and solution. The only solution hypotheses
are its actual zero energy equation and global almost-everywhere nonnegativity. -/
theorem stationary_caccioppoli_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : Space d) (R : ℝ) (_hR : 0 < R)
        (K0 : Space d → Space d → ℝ≥0∞)
        (_hK : IsEllipticKernel s lambda Lambda (fun _ => K0))
        (u : InteractionLift d s (Metric.ball x₀ R)),
        (∀ p : HsZero d s (Metric.ball x₀ R),
          energyForm (fun _ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
        (∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x) →
        fractionalEnergy s (Metric.ball x₀ (R / 2))
            (Metric.ball x₀ (R / 2)) u < ∞ ∧
          (fractionalEnergy s (Metric.ball x₀ (R / 2))
              (Metric.ball x₀ (R / 2)) u).toReal ≤
            C * (R ^ (-2 * s) * (∫ x in Metric.ball x₀ R, (u x) ^ 2) +
              R ^ ((d : ℝ) - 2 * s) *
                (tail s (R / 2) x₀
                  (fun z : SpaceTime d => u z.2) 0).toReal ^ 2) := by
  obtain ⟨Cbase, hCbase, hCaccioppoli⟩ :=
    publicWeak_zero_ballCutoff_positiveLevel_caccioppoli_sq_finiteTail
      hd hs0 hs1 lambda Lambda hlambda hLambda
  refine ⟨Cbase * (2 : ℝ) ^ (2 * s),
    mul_pos hCbase (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _), ?_⟩
  intro x₀ R hR K0 hK u hform hnonneg
  let L : ℝ := R ^ (2 * s)
  let Lh : ℝ := (R / 2) ^ (2 * s)
  let I : Set ℝ := Ioo (0 - L) 0
  let Ih : Set ℝ := Ioo (0 - Lh) 0
  let B : Set (Space d) := Metric.ball x₀ R
  let Bh : Set (Space d) := Metric.ball x₀ (R / 2)
  let uST : SpaceTime d → ℝ := fun z => u z.2
  let tailValue : ℝ :=
    (tail s (R / 2) x₀ uST 0).toReal
  let tailFun : ℝ → ℝ := fun _ => tailValue
  let mass : ℝ := ∫ x in B, (u x) ^ 2
  let innerEnergy : ℝ≥0∞ := fractionalEnergy s Bh Bh u
  let massNorm : ℝ≥0∞ :=
    eLpNorm (fun z : SpaceTime d => levelPositivePart 0 (uST z)) 2
      (volume.restrict (I ×ˢ B))
  let tailNorm : ℝ≥0∞ := eLpNorm tailFun 2 (volume.restrict I)
  let massTerm : ℝ≥0∞ :=
    ENNReal.ofReal (R ^ (-2 * s)) * massNorm ^ 2
  let tailTerm : ℝ≥0∞ :=
    ENNReal.ofReal (R ^ ((d : ℝ) - 2 * s)) * tailNorm ^ 2
  let rhs : ℝ≥0∞ := ENNReal.ofReal Cbase * (massTerm + tailTerm)
  have hL : 0 < L := by
    dsimp [L]
    exact Real.rpow_pos_of_pos hR _
  have hLh : 0 < Lh := by
    dsimp [Lh]
    exact Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < R / 2) _
  have hI : 0 - L < 0 := by linarith
  have hIlength : (0 : ℝ) - (0 - L) = L := by ring
  have hIhlength : (0 : ℝ) - (0 - Lh) = Lh := by ring
  let : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hmassLp : MemLp u 2 (volume.restrict B) := u.localEnergy.2.1
  have hmassST : MemLp uST 2 (volume.restrict (I ×ˢ B)) := by
    rw [spacetime_restrict_eq_prod I B]
    exact hmassLp.comp_snd (volume.restrict I)
  have htailFinite : tail s (R / 2) x₀ uST 0 < ∞ :=
    tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 u.tail x₀ (R / 2)
      (by linarith : (0 : ℝ) < R / 2)
  have htailRealized : ∀ t : ℝ,
      tail s (R / 2) x₀ uST t = ENNReal.ofReal tailValue := by
    intro t
    have hconstant : tail s (R / 2) x₀ uST t =
        tail s (R / 2) x₀ uST 0 := by rfl
    rw [hconstant]
    exact (ENNReal.ofReal_toReal htailFinite.ne).symm
  have htailFunEq :
      (fun t => (tail s (R / 2) x₀ uST t).toReal) = tailFun := by
    funext t
    rw [htailRealized t]
    dsimp [tailFun]
    exact ENNReal.toReal_ofReal ENNReal.toReal_nonneg
  have htailLp : MemLp tailFun 2 (volume.restrict I) := by
    dsimp [tailFun]
    exact memLp_const tailValue
  have htailLpActual :
      MemLp (fun t => (tail s (R / 2) x₀ uST t).toReal) 2
        (volume.restrict I) := by
    rw [htailFunEq]
    exact htailLp
  have hnonnegB : ∀ᵐ x ∂volume.restrict B, 0 ≤ u x :=
    ae_restrict_of_ae hnonneg
  have hlevelB : u =ᵐ[volume.restrict B]
      (fun x => levelPositivePart 0 (u x)) := by
    filter_upwards [hnonnegB] with x hx
    simp only [levelPositivePart, sub_zero, max_eq_left hx]
  have hnonnegBh : ∀ᵐ x ∂volume.restrict Bh, 0 ≤ u x :=
    ae_restrict_of_ae hnonneg
  have hlevelBh : u =ᵐ[volume.restrict Bh]
      (fun x => levelPositivePart 0 (u x)) := by
    filter_upwards [hnonnegBh] with x hx
    simp only [levelPositivePart, sub_zero, max_eq_left hx]
  have hlevelST : uST =ᵐ[volume.restrict (I ×ˢ B)]
      (fun z => levelPositivePart 0 (uST z)) := by
    rw [spacetime_restrict_eq_prod I B]
    exact Measure.quasiMeasurePreserving_snd.ae hlevelB
  have hzero : uST =ᵐ[volume.restrict (I ×ˢ (B \ (univ : Set (Space d))))] 0 := by
    simp only [sdiff_univ, prod_empty, Measure.restrict_empty, ae_zero]
    exact Filter.eventually_bot
  have hf0 : MemLp (0 : Space d → ℝ) 2 (volume.restrict B) := MemLp.zero
  have hweak : IsWeakSolution s (fun _ => K0) I B uST 0 := by
    apply stationary_isWeakSolution_of_energyForm_eq hd hs0 hs1 hI
      B isOpen_ball isBounded_ball K0 hK hlambda hLambda
      (0 : Space d → ℝ) hf0 u
    intro p
    have hz : hf0.toLp (0 : Space d → ℝ) = 0 := MemLp.toLp_zero hf0
    have hpivot :
        (energyTriple hd s hs0 hs1 B isOpen_ball).pivot
          (hf0.toLp (0 : Space d → ℝ)) p = 0 := by
      rw [hz]
      simp only [HilbertTriple.pivot_apply, inner_zero_left]
    exact (hform p).trans hpivot.symm
  have hweakUniv : IsWeakSolution s (fun _ => K0) I
      ((univ : Set (Space d)) ∩ B) uST 0 := by
    simpa only [univ_inter] using hweak
  have haccRaw := hCaccioppoli 0 x₀ R hR (univ : Set (Space d))
    isOpen_univ (fun _ : ℝ => K0) hK uST hweakUniv hzero htailLpActual
    (0 : ℝ) le_rfl
  have henergyPartRaw :=
    (le_add_of_nonneg_left (show (0 : ℝ≥0∞) ≤ _ from bot_le)).trans haccRaw
  rw [htailFunEq] at henergyPartRaw
  have henergyPart :
      (∫⁻ t in Ih, fractionalEnergy s Bh Bh
        (fun x => levelPositivePart 0 (u x))) ≤ rhs := by
    simpa only [rhs, massTerm, tailTerm, massNorm, tailNorm, I, Ih, B, Bh,
      uST, tailFun] using henergyPartRaw
  have hmassProductIntegrable :
      Integrable (fun z : SpaceTime d => (uST z) ^ 2)
        ((volume.restrict I).prod (volume.restrict B)) := by
    simpa only [Real.norm_eq_abs, sq_abs, spacetime_restrict_eq_prod I B] using
      hmassST.integrable_sq
  have hmassNormIdentity :
      (eLpNorm uST 2 (volume.restrict (I ×ˢ B))).toReal ^ 2 = L * mass := by
    rw [stationaryCaccioppoli_eLpNorm_two_toReal_sq_eq_integral_sq uST hmassST]
    calc
      (∫ z : SpaceTime d, (uST z) ^ 2
          ∂(volume.restrict (I ×ˢ B))) =
        ∫ z : SpaceTime d, (uST z) ^ 2
          ∂((volume.restrict I).prod (volume.restrict B)) := by
            rw [spacetime_restrict_eq_prod I B]
      _ = ∫ t in I, ∫ x in B, (u x) ^ 2 := by
        simpa only [uST] using (integral_prod _ hmassProductIntegrable)
      _ = ∫ t in I, mass := by
        apply integral_congr_ae
        filter_upwards [] with t
        rfl
      _ = L * mass := by
        simpa only [I, hIlength] using
          (stationaryCaccioppoli_integral_const_Ioo (0 - L) 0 mass hI)
  have hmassNormEq : massNorm = eLpNorm uST 2 (volume.restrict (I ×ˢ B)) := by
    dsimp [massNorm]
    exact (eLpNorm_congr_ae (p := (2 : ℝ≥0∞)) hlevelST).symm
  have hmassNormRealIdentity : massNorm.toReal ^ 2 = L * mass := by
    rw [hmassNormEq]
    exact hmassNormIdentity
  have htailNormIdentity : tailNorm.toReal ^ 2 = L * tailValue ^ 2 := by
    rw [stationaryCaccioppoli_eLpNorm_two_toReal_sq_eq_integral_sq tailFun htailLp]
    simpa only [tailFun, I, hIlength] using
      (stationaryCaccioppoli_integral_const_Ioo (0 - L) 0 (tailValue ^ 2) hI)
  have henergyPoint :
      fractionalEnergy s Bh Bh (fun x => levelPositivePart 0 (u x)) = innerEnergy := by
    dsimp [innerEnergy]
    exact (fractionalEnergy_congr_ae_restrict s Bh Bh hlevelBh).symm
  have henergyIntegral :
      (∫⁻ t in Ih, fractionalEnergy s Bh Bh
        (fun x => levelPositivePart 0 (u x))) = ENNReal.ofReal Lh * innerEnergy := by
    have hconstant :
        (fun _ : ℝ => fractionalEnergy s Bh Bh
          (fun x => levelPositivePart 0 (u x))) = fun _ => innerEnergy :=
      funext fun _ => henergyPoint
    rw [show (fun t : ℝ => fractionalEnergy s Bh Bh
        (fun x => levelPositivePart 0 (u x)) : ℝ → ℝ≥0∞) =
          (fun _ => innerEnergy) from hconstant, lintegral_const]
    dsimp only [Ih]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    rw [hIhlength]
    rw [mul_comm]
  have hmassNormFinite : massNorm < ∞ := by
    rw [hmassNormEq]
    exact MemLp.eLpNorm_lt_top hmassST
  have htailNormFinite : tailNorm < ∞ :=
    MemLp.eLpNorm_lt_top htailLp
  have henergyIntegralLe : ENNReal.ofReal Lh * innerEnergy ≤ rhs :=
    henergyIntegral ▸ henergyPart
  exact stationaryCaccioppoli_remove_time_scale hR hCbase.le hmassNormFinite htailNormFinite
    hmassNormRealIdentity htailNormIdentity henergyIntegralLe

/-- The actual positive-tail weak Harnack estimate removes the tail term from
Caccioppoli for a globally nonnegative harmonic interaction lift. -/
theorem stationary_caccioppoli_l2_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lambda Lambda (fun _ => K0) →
      ∀ (u : InteractionLift d s (ball x₀ R)),
      (∀ p : HsZero d s (ball x₀ R),
        energyForm (fun _ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
      (∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x) →
      fractionalEnergy s (ball x₀ (R / 2)) (ball x₀ (R / 2)) u < ∞ ∧
      (fractionalEnergy s (ball x₀ (R / 2)) (ball x₀ (R / 2)) u).toReal ≤
        C * R ^ (-2 * s) * (∫ x in ball x₀ R, (u x) ^ 2) := by
  obtain ⟨Ce, hCe, henergy⟩ := stationary_caccioppoli_exists hd hs0 hs1 hlambda hLambda
  obtain ⟨Ct, hCt, htail⟩ := elliptic_stationary_tail_sq_le_l2_exists hd hs0 hs1 hlambda hLambda
  refine ⟨Ce * (1 + Ct), mul_pos hCe (by linarith only [hCt]), ?_⟩
  intro x₀ R hR K0 hK u hform hn
  obtain ⟨hfinite, he⟩ := henergy x₀ R hR K0 hK u hform hn
  obtain ⟨_, ht⟩ := htail x₀ R hR K0 hK u hform hn
  have hscale : R ^ ((d : ℝ) - 2 * s) * R ^ (-(d : ℝ)) = R ^ (-2 * s) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  refine ⟨hfinite, he.trans ?_⟩
  calc
    Ce * (R ^ (-2 * s) * (∫ x in ball x₀ R, (u x) ^ 2) +
        R ^ ((d : ℝ) - 2 * s) *
          (tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0).toReal ^ 2) ≤
      Ce * (R ^ (-2 * s) * (∫ x in ball x₀ R, (u x) ^ 2) +
        R ^ ((d : ℝ) - 2 * s) *
          (Ct * R ^ (-(d : ℝ)) * (∫ x in ball x₀ R, (u x) ^ 2))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hR.le _))) hCe.le
    _ = Ce * (R ^ (-2 * s) * (∫ x in ball x₀ R, (u x) ^ 2) +
        Ct * (R ^ ((d : ℝ) - 2 * s) * R ^ (-(d : ℝ))) *
          (∫ x in ball x₀ R, (u x) ^ 2)) := by ring
    _ = Ce * (1 + Ct) * R ^ (-2 * s) * (∫ x in ball x₀ R, (u x) ^ 2) := by
      rw [hscale]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
