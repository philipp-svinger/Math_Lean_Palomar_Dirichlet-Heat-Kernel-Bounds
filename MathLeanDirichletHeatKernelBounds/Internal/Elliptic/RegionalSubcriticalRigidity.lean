/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HalflineSubcriticalLiouville
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OneDimensionalSourceCoordinates
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ScalarBoundaryRepresentative
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.NormNum

/-! Subcritical half-line rigidity from local continuous representatives of a regional profile. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal

/-- An almost-everywhere power bound outside the unit interval extends to a global
pointwise bound at any larger exponent for a continuous representative. -/
theorem scalar_pointwise_growth_of_ae_bound {W : ℝ → ℝ} (hW : Continuous W)
    {β γ M : ℝ} (hM : 0 ≤ M) (hβγ : β ≤ γ)
    (hgrowth : ∀ᵐ x ∂volume.restrict {x : ℝ | 1 < |x|}, |W x| ≤ M * (1 + |x| ^ β)) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ x, |W x| ≤ N * (1 + |x| ^ γ) := by
  let U : Set ℝ := {x : ℝ | 1 < |x|}
  let b (x : ℝ) : ℝ := M * (1 + |x| ^ β)
  have hU : IsOpen U := isOpen_lt continuous_const continuous_id.abs
  have hbAt (x : ℝ) (hx : x ∈ U) : ContinuousAt b x := by
    have hx' : 1 < |x| := hx
    have hbase : |x| ≠ 0 := (zero_lt_one.trans hx').ne'
    have hpow : ContinuousAt (fun t : ℝ => |t| ^ β) x :=
      (Real.continuousAt_rpow_const |x| β (Or.inl hbase)).comp continuous_id.abs.continuousAt
    exact (continuousAt_const.add hpow).const_mul M
  have hmax : ContinuousOn (fun x => max |W x| (b x)) U :=
    continuousOn_of_forall_continuousAt fun x hx => by
      have hWx : ContinuousAt (fun t => |W t|) x := hW.abs.continuousAt
      exact Filter.Tendsto.max hWx (hbAt x hx)
  have hmaxAE : (fun x => max |W x| (b x)) =ᵐ[volume.restrict U] b := by
    filter_upwards [hgrowth] with x hx
    exact max_eq_right hx
  have heq := Measure.eqOn_open_of_ae_eq hmaxAE hU hmax
    (continuousOn_of_forall_continuousAt hbAt)
  obtain ⟨a, _, ha⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hW.abs.continuousOn
  let N := max M |W a|
  have hN : 0 ≤ N := hM.trans (le_max_left _ _)
  refine ⟨N, hN, ?_⟩
  intro x
  have hfactor : 1 ≤ 1 + |x| ^ γ := le_add_of_nonneg_right
    (Real.rpow_nonneg (abs_nonneg _) _)
  by_cases hx : 1 < |x|
  · calc
      |W x| ≤ b x := (le_max_left _ _).trans_eq (heq hx)
      _ ≤ M * (1 + |x| ^ γ) := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le hx.le hβγ)) hM
      _ ≤ N * (1 + |x| ^ γ) := mul_le_mul_of_nonneg_right (le_max_left _ _)
        (zero_le_one.trans hfactor)
  · calc
      |W x| ≤ |W a| := ha (abs_le.mp (le_of_not_gt hx))
      _ ≤ N := le_max_right _ _
      _ ≤ N * (1 + |x| ^ γ) := le_mul_of_one_le_right hN hfactor

/-- A raw regional scalar profile with local continuous representatives, zero exterior values
a.e., and signed homogeneous graph tests has subcritical Liouville rigidity. Regional
`L²` and fractional energy are required on centered intervals of every positive radius. -/
theorem raw_halfline_subcritical_liouville_of_local_representatives {s β lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hβ : β < s) (K₀ : Space 1 → Space 1 → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (ht : ∀ x y a, K₀ (x + a) (y + a) = K₀ x y)
    (v : ℝ → ℝ)
    (hlocal : ∀ R : ℝ, 0 < R → MemLp v 2 (volume.restrict (Ioo (-R) R)) ∧
      (∫⁻ z in Ioo (-R) R ×ˢ Ioo (-R) R,
        ENNReal.ofReal ((v z.1 - v z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤)
    (hz : v =ᵐ[volume.restrict (Iic 0)] 0)
    (hform : ∀ R : ℝ, 0 < R → ∀ p : HsZero 1 s ({x : Space 1 | 0 < x 0} ∩ ball 0 R),
      energyForm (fun _ : ℝ => K₀) 0 (fun x => v (x 0)) (Hs.toL2 s (p : Hs 1 s)) = 0)
    (hrep : ∀ R : ℝ, 0 < R → ∃ w : ℝ → ℝ,
      ContinuousOn w (Ioo (-R) R) ∧ v =ᵐ[volume.restrict (Ioo (-R) R)] w)
    (M : ℝ) (hM : 0 ≤ M)
    (hgrowth : ∀ᵐ x ∂volume.restrict {x : ℝ | 1 < |x|}, |v x| ≤ M * (1 + |x| ^ β)) :
    v =ᵐ[volume] 0 := by
  obtain ⟨W, hW, hvW⟩ := continuous_representative_of_centered_intervals hrep
  have hcoord : (fun x : Space 1 => v (x 0)) =ᵐ[volume] (fun x => W (x 0)) :=
    one_dimensional_coordinate_measurePreserving.1.quasiMeasurePreserving.ae hvW
  have hWlocal (R : ℝ) (hR : 0 < R) :
      MemLp W 2 (volume.restrict (Ioo (-R) R)) ∧
      (∫⁻ z in Ioo (-R) R ×ˢ Ioo (-R) R,
        ENNReal.ofReal ((W z.1 - W z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ := by
    obtain ⟨hvL2, hvEnergy⟩ := hlocal R hR
    refine ⟨(memLp_congr_ae (ae_restrict_of_ae hvW)).mp hvL2, ?_⟩
    have hEnergy := fractionalEnergy_congr_ae s (ball (0 : Space 1) R) (ball 0 R) hcoord
    simp only [one_dimensional_regional_fractionalEnergy_eq_scalar, PiLp.single_eq_same] at hEnergy
    rw [← hEnergy]
    exact hvEnergy
  have hWzero : W =ᵐ[volume.restrict (Iic 0)] 0 := by
    filter_upwards [ae_restrict_of_ae hvW, hz] with x hx hzero
    exact hx.symm.trans hzero
  have hWform (R : ℝ) (hR : 0 < R)
      (p : HsZero 1 s ({x : Space 1 | 0 < x 0} ∩ ball 0 R)) :
      energyForm (fun _ : ℝ => K₀) 0 (fun x => W (x 0)) (Hs.toL2 s (p : Hs 1 s)) = 0 := by
    calc
      _ = energyForm (fun _ : ℝ => K₀) 0 (fun x => v (x 0)) (Hs.toL2 s (p : Hs 1 s)) :=
        energyForm_congr_ae _ 0 hcoord.symm Filter.EventuallyEq.rfl
      _ = 0 := hform R hR p
  have hWgrowth : ∀ᵐ x ∂volume.restrict {x : ℝ | 1 < |x|}, |W x| ≤ M * (1 + |x| ^ β) := by
    filter_upwards [ae_restrict_of_ae hvW, hgrowth] with x hx hxGrowth
    simpa only [← hx] using hxGrowth
  obtain ⟨N, hN, hbound⟩ := scalar_pointwise_growth_of_ae_bound hW hM (le_max_left β 0) hWgrowth
  have hvanish := halfline_subcritical_liouville hs hs₁ hlower hupper (max_lt hβ hs)
    K₀ hK ht W hW hWlocal hWzero hWform N hN hbound
  simpa only [hvanish] using hvW

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
