/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.OrderedExterior
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing

/-! Bounds for actual ordered-exterior truncations in the interior/interaction graph.
These estimates control a single truncated vector; they are not difference
contractions in the Hˢ norm. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

private theorem realLp_norm_sq_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (w : Lp ℝ 2 μ) : ‖w‖ ^ 2 = ∫ x, (w x) ^ 2 ∂μ := by
  calc
    ‖w‖ ^ 2 = ⟪w, w⟫_ℝ := (real_inner_self_eq_norm_sq w).symm
    _ = ∫ x, w x * w x ∂μ := by
      simpa only [Real.inner_apply] using L2.inner_def (𝕜 := ℝ) w w
    _ = ∫ x, (w x) ^ 2 ∂μ := by simp only [pow_two]

private theorem nonneg_le_sum_of_sq_le (x y z : ℝ) (_hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x ^ 2 ≤ y ^ 2 + z ^ 2) : x ≤ y + z := by
  nlinarith only [h, hy, hz, mul_nonneg hy hz]

/-- An actual zero-exterior positive part is bounded by the norms of the
original interior L² vector and interaction Gagliardo vector. The original
function need not belong to full-space L² or Hˢ. -/
theorem orderedExterior_positivePart_norm_le_of_graph {d : ℕ} (s : ℝ)
    (D : Set (Space d)) (hD : MeasurableSet D) (u : Space d → ℝ)
    (hu : MemLocalEnergy s D univ u) (P : HsZero d s D)
    (hP : (Hs.toL2 s (P : Hs d s) : Space d → ℝ) =ᵐ[volume]
      (fun x => positivePart (u x)))
    (U : Lp ℝ 2 (volume.restrict D))
    (G : Lp ℝ 2 ((volume : Measure (Space d × Space d)).restrict
      (energyInteraction D univ)))
    (hU : (U : Space d → ℝ) =ᵐ[volume.restrict D] u)
    (hG : (G : Space d × Space d → ℝ) =ᵐ[volume.restrict (energyInteraction D univ)]
      gagliardoDifference s u) :
    ‖P‖ ≤ ‖U‖ + ‖G‖ := by
  have hPD : (HsZero.toL2Domain s D P : Space d → ℝ) =ᵐ[volume.restrict D]
      (fun x => positivePart (u x)) :=
    (LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (P : Hs d s))).trans
      (ae_restrict_of_ae hP)
  have hL : ‖Hs.toL2 s (P : Hs d s)‖ ≤ ‖U‖ := by
    rw [HsZero.norm_toL2_eq_norm_toL2Domain s D hD P]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hPD, hU] with x hx hux
    have hb : ‖positivePart (u x)‖ ≤ ‖u x‖ := by
      simpa only [positivePart, max_self, dist_zero_right, NNReal.coe_one, one_mul]
        using positivePart_lipschitz.dist_le_mul (u x) 0
    exact (congrArg norm hx).trans_le (hb.trans_eq (congrArg norm hux).symm)
  have hE : fractionalEnergy s univ univ
      (Hs.toL2 s (P : Hs d s) : Space d → ℝ) ≤ fractionalEnergy s D univ u :=
    (fractionalEnergy_zeroExterior_ae_eq_global s D hD
      (Hs.toL2 s (P : Hs d s) : Space d → ℝ)
      (HsZero.exterior_ae_zero s D P)).symm.trans_le
        ((fractionalEnergy_congr_ae s D univ hP).trans_le
          (fractionalEnergy_positivePart_le s D univ u))
  have hGradMem := memLp_gagliardo_localInteraction s D univ hu.1 hu.2.2
  have hGsq : ‖G‖ ^ 2 = (fractionalEnergy s D univ u).toReal := by
    calc
      ‖G‖ ^ 2 = ∫ z in energyInteraction D univ, (G z) ^ 2 := realLp_norm_sq_integral G
      _ = ∫ z in energyInteraction D univ, (gagliardoDifference s u z) ^ 2 := by
        apply integral_congr_ae
        filter_upwards [hG] with z hz
        exact congrArg (fun x : ℝ => x ^ 2) hz
      _ = (fractionalEnergy s D univ u).toReal :=
        integral_gagliardo_localInteraction_sq s D univ u hGradMem
  have hsq : ‖P‖ ^ 2 ≤ ‖U‖ ^ 2 + ‖G‖ ^ 2 := by
    calc
      ‖P‖ ^ 2 = ‖Hs.toL2 s (P : Hs d s)‖ ^ 2 +
          (fractionalEnergy s univ univ
            (Hs.toL2 s (P : Hs d s) : Space d → ℝ)).toReal :=
        Hs.norm_sq_eq_energy s (P : Hs d s)
      _ ≤ ‖U‖ ^ 2 + (fractionalEnergy s D univ u).toReal :=
        add_le_add (pow_le_pow_left₀ (norm_nonneg _) hL 2)
          (ENNReal.toReal_mono hu.2.2.ne hE)
      _ = ‖U‖ ^ 2 + ‖G‖ ^ 2 := congrArg (fun x : ℝ => ‖U‖ ^ 2 + x) hGsq.symm
  exact nonneg_le_sum_of_sq_le _ _ _ (norm_nonneg P) (norm_nonneg U) (norm_nonneg G) hsq

/-- The same bound in the literal interior and interaction seminorms of the
original function. Membership of the original local energy class supplies
both graph vectors. -/
theorem orderedExterior_positivePart_norm_le {d : ℕ} (s : ℝ)
    (D : Set (Space d)) (hD : MeasurableSet D) (u : Space d → ℝ)
    (hu : MemLocalEnergy s D univ u) (P : HsZero d s D)
    (hP : (Hs.toL2 s (P : Hs d s) : Space d → ℝ) =ᵐ[volume]
      (fun x => positivePart (u x))) :
    ‖P‖ ≤ (eLpNorm u 2 (volume.restrict D)).toReal +
      (eLpNorm (gagliardoDifference s u) 2
        ((volume : Measure (Space d × Space d)).restrict (energyInteraction D univ))).toReal := by
  have hGradMem := memLp_gagliardo_localInteraction s D univ hu.1 hu.2.2
  have h := orderedExterior_positivePart_norm_le_of_graph s D hD u hu P hP
    (hu.2.1.toLp u) (hGradMem.toLp (gagliardoDifference s u))
    hu.2.1.coeFn_toLp hGradMem.coeFn_toLp
  simpa only [Lp.norm_toLp] using h

end MathLeanDirichletHeatKernelBounds.Internal.Variational
