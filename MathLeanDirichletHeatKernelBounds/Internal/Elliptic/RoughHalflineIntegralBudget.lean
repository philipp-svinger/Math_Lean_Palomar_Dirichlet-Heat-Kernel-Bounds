/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HalflineIntegralBudget
import Mathlib.Tactic.Positivity

/-! The actual half-line dilation budget for a raw a.e.-measurable profile. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Filter
open scoped ENNReal

/-- A finite weighted tail controls the actual local average and exterior
integral of a raw profile, and the scaled weighted mass is genuinely finite.
The local absolute integrability is obtained from the restricted weighted
integral, rather than from a continuous representative or global Sobolev data. -/
theorem rough_halfline_scaled_weighted_budget {s R : ℝ} (hs : 0 < s) (hR : 0 < R)
    {v : ℝ → ℝ} (hv : AEMeasurable v (volume : Measure ℝ))
    (hzero : v =ᵐ[volume.restrict (Iic 0)] 0)
    (hfin : (∫⁻ t : ℝ,
      ENNReal.ofReal (|v t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤) :
    IntegrableOn (fun t => |v t|) (Ioo 0 R) ∧
    IntegrableOn (fun t => |v t| / |t| ^ (1 + 2 * s)) (Ici R) ∧
    (∫⁻ t : ℝ,
      ENNReal.ofReal (|v (R * t)| / (1 + |t|) ^ (1 + 2 * s))) < ⊤ ∧
    (∫⁻ t : ℝ,
      ENNReal.ofReal (|v (R * t)| / (1 + |t|) ^ (1 + 2 * s))).toReal ≤
      R⁻¹ * (∫ t in Ioo 0 R, |v t|) +
        R ^ (2 * s) * ∫ t in Ici R, |v t| / |t| ^ (1 + 2 * s) := by
  let q : ℝ := 1 + 2 * s
  let C : ℝ := (1 + R) ^ q
  let vm : ℝ → ℝ := hv.mk v
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hC : 0 ≤ C := by
    dsimp [C]
    exact Real.rpow_nonneg (by positivity) _
  have hvm : Measurable vm := hv.measurable_mk
  have hvmAE : v =ᵐ[volume] vm := hv.ae_eq_mk
  have hweightAE :
      (fun t : ℝ => ENNReal.ofReal (|v t| / (1 + |t|) ^ q)) =ᵐ[volume]
        fun t => ENNReal.ofReal (|vm t| / (1 + |t|) ^ q) := by
    filter_upwards [hvmAE] with t ht
    rw [ht]
  have hfinModel : (∫⁻ t : ℝ,
      ENNReal.ofReal (|vm t| / (1 + |t|) ^ q)) < ⊤ := by
    calc
      _ = ∫⁻ t : ℝ, ENNReal.ofReal (|v t| / (1 + |t|) ^ q) :=
        lintegral_congr_ae hweightAE.symm
      _ < ⊤ := by simpa only [q] using hfin
  have hlocalPoint (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) R) :
      |vm t| ≤ C * (|vm t| / (1 + |t|) ^ q) := by
    have htpos : 0 < t := ht.1
    have hbase : 1 + |t| ≤ 1 + R := by
      rw [abs_of_pos htpos]
      linarith [ht.2]
    have hpow := Real.rpow_le_rpow (by positivity) hbase hq
    have hden : 0 < (1 + |t|) ^ q := Real.rpow_pos_of_pos (by positivity) q
    calc
      |vm t| = (|vm t| / (1 + |t|) ^ q) * (1 + |t|) ^ q := by
        rw [div_mul_cancel₀ _ hden.ne']
      _ ≤ (|vm t| / (1 + |t|) ^ q) * C :=
        mul_le_mul_of_nonneg_left hpow (div_nonneg (abs_nonneg _) (hden.le))
      _ = C * (|vm t| / (1 + |t|) ^ q) := by ring
  have hlocalLin :
      (∫⁻ t in Ioo (0 : ℝ) R, ENNReal.ofReal |vm t|) ≤
        ENNReal.ofReal C *
          (∫⁻ t : ℝ, ENNReal.ofReal (|vm t| / (1 + |t|) ^ q)) := by
    calc
      _ ≤ ∫⁻ t in Ioo (0 : ℝ) R,
          ENNReal.ofReal C * ENNReal.ofReal (|vm t| / (1 + |t|) ^ q) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [← ENNReal.ofReal_mul hC]
        exact ENNReal.ofReal_le_ofReal (hlocalPoint t ht)
      _ = ENNReal.ofReal C *
          (∫⁻ t in Ioo (0 : ℝ) R,
            ENNReal.ofReal (|vm t| / (1 + |t|) ^ q)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C *
          (∫⁻ t : ℝ, ENNReal.ofReal (|vm t| / (1 + |t|) ^ q)) :=
        mul_le_mul_right (setLIntegral_le_lintegral _ _) _
  have hlocalLinTop :
      (∫⁻ t in Ioo (0 : ℝ) R, ENNReal.ofReal |vm t|) < ⊤ :=
    hlocalLin.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinModel)
  have hlocalModel : IntegrableOn (fun t => |vm t|) (Ioo 0 R) := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      ((continuous_abs.measurable.comp hvm).aestronglyMeasurable.restrict)
      (Eventually.of_forall fun t => abs_nonneg (vm t))).mp
    exact hlocalLinTop.ne
  have hvmAElocal : vm =ᵐ[volume.restrict (Ioo (0 : ℝ) R)] v := by
    filter_upwards [ae_restrict_of_ae hvmAE] with t ht
    exact ht.symm
  have hlocal : IntegrableOn (fun t => |v t|) (Ioo 0 R) := by
    apply hlocalModel.congr
    filter_upwards [hvmAElocal] with t ht
    rw [ht]
  have hfarModel := halfline_far_integrable_of_weighted hq hR hvm hfinModel
  have hfar : IntegrableOn (fun t => |v t| / |t| ^ q) (Ici R) := by
    apply hfarModel.congr
    filter_upwards [ae_restrict_of_ae hvmAE] with t ht
    rw [ht]
  have hzero' : ∀ᵐ t ∂volume, t ≤ 0 → v t = 0 := by
    have h := (ae_restrict_iff' measurableSet_Iic).mp hzero
    filter_upwards [h] with t ht
    intro ht0
    exact ht ht0
  have hmass := halfline_scaled_weighted_mass_le_average_add_tail s R hs hR v hzero'
  rw [← ofReal_integral_eq_lintegral_ofReal hlocal
      (Eventually.of_forall fun t => abs_nonneg (v t)),
    ← ofReal_integral_eq_lintegral_ofReal hfar
      (Eventually.of_forall fun t =>
        div_nonneg (abs_nonneg (v t)) (Real.rpow_nonneg (abs_nonneg t) q)),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hR.le),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hmass
  have hmassTop :
      (∫⁻ t : ℝ,
        ENNReal.ofReal (|v (R * t)| / (1 + |t|) ^ (1 + 2 * s))) < ⊤ :=
    hmass.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hlocal, hfar, hmassTop, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
