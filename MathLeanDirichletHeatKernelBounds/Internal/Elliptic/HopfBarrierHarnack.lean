/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalL1WeakHarnack
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedTailTimeNorm
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.BoundedOrdinaryTail
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfClosenessHarnackTransfer

/-! Weak Harnack on the actual variable barrier, followed by the lower
bound at the original solution's continuous terminal value. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Interior Variational.Applications
open scoped ENNReal Topology

/-- A lower L¹ mass of the actual homogeneous barrier on the early
weak-Harnack cylinder transfers to the original continuous solution at
the center of the later slab. The order between the functions is needed
only before the target time. -/
theorem hopf_point_lower_of_homogeneous_barrier_early_mass
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (t₀ : ℝ) (x₀ : Space d) (r : ℝ), 0 < r →
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      let R := r ^ (2 * s)
      let t₁ := t₀ - R / 2
      let I := Ioo (t₁ - R) (t₁ + R)
      let B := ball x₀ (16 * r / 7)
      let Q := Ioo (t₁ + R * (-1 / 2 - (1 / 2 : ℝ) / 2)) (t₁ + R * (-1 / 2 + (1 / 2 : ℝ) / 2)) ×ˢ
        ball x₀ (r * (1 / 2 : ℝ) / 2)
      let A := Ioo (t₁ + R * (1 / 2 - (1 / 4 : ℝ) / 2)) t₀ ×ˢ ball x₀ (r * (1 / 4 : ℝ) / 2)
      ∀ (φ u U : SpaceTime d → ℝ) (V : Set (SpaceTime d)) (m c : ℝ), 0 < m → 0 < c →
        IsWeakSolution s K I B φ 0 →
        (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) →
        m * r ^ ((d : ℝ) + 2 * s) ≤ (∫ z in Q, φ z) →
        (fun z => c * φ z) ≤ᵐ[volume.restrict A] u →
        (t₀, x₀) ∈ V → A ⊆ V → IsContinuousRepresentativeOn V u U →
        C * c * m ≤ U (t₀, x₀) := by
  obtain ⟨H, hH, hHarnack⟩ :=
    publicWeak_physical_l1_weak_harnack_at_radii_exists hd hs hs₁ hlower hupper
      (1 / 2) (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  obtain ⟨M, hM, hTail⟩ := bounded_ordinary_tail_time_memLp_all hd hs
  refine ⟨H⁻¹, inv_pos.mpr hH, ?_⟩
  intro t₀ x₀ r hr K hK R t₁ I B Q A φ u U V m c hm hc hφ hRange hMass hOrder
    hTarget hAV hU
  have hR : 0 < R := Real.rpow_pos_of_pos hr _
  have hab : t₁ - R < t₁ + R := by linarith only [hR]
  have h8 : 0 < 8 * r / 7 := by positivity
  have hBound : ∀ᵐ z ∂volume.restrict (I ×ˢ (univ : Set (Space d))), |φ z| ≤ 1 :=
    Eventually.of_forall fun z => (abs_of_nonneg (hRange z).1).trans_le (hRange z).2
  have hTailData := hTail (t₁ - R) (t₁ + R) hab x₀ (8 * r / 7) 1 h8 zero_le_one ∞ φ
    hφ.2.2.2.1 hBound
  have hTailFinite : tailTimeNorm ∞ I s (8 * r / 7) x₀ φ < ∞ :=
    (ordinaryTailTimeNorm_top_le_of_ae_bound I s _ x₀ φ hφ.2.2.2.1 (M * 1)
      (mul_nonneg hM.le zero_le_one) hTailData.1).trans_lt
      ENNReal.ofReal_lt_top
  let F := Ioo (t₁ + R * (1 / 2 - (1 / 4 : ℝ) / 2))
    (t₁ + R * (1 / 2 + (1 / 4 : ℝ) / 2)) ×ˢ ball x₀ (r * (1 / 4 : ℝ) / 2)
  have hHF : eLpNorm φ 1 (volume.restrict Q) < ∞ ∧
      ∀ᵐ z ∂volume.restrict F, eLpNorm φ 1 (volume.restrict Q) ≤
        ENNReal.ofReal (H * r ^ ((d : ℝ) + 2 * s) * φ z) := by
    exact hHarnack t₁ x₀ r hr K hK φ hφ ∞ le_top hTailFinite
      (Eventually.of_forall fun z => (hRange z).1)
  have hMem : MemLp φ 1 (volume.restrict Q) :=
    (memLp_iff_eLpNorm_of_ne_zero (p := 1) (by norm_num)).2 hHF.1
  have hNorm : eLpNorm φ 1 (volume.restrict Q) = ENNReal.ofReal (∫ z in Q, φ z) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hMem.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal (memLp_one_iff_integrable.mp hMem)
        (Eventually.of_forall fun z => (hRange z).1)]
    exact lintegral_congr fun z => Real.eNorm_eq_ofReal (hRange z).1
  have hLeft : t₁ + R * (1 / 2 - (1 / 4 : ℝ) / 2) < t₀ := by dsimp only [t₁]; linarith only [hR]
  have hA : A ⊆ F := prod_mono (Ioo_subset_Ioo le_rfl
    (by dsimp only [t₁]; linarith only [hR])) Subset.rfl
  have hPhi : ∀ᵐ z ∂volume.restrict A, H⁻¹ * m ≤ φ z := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hA hHF.2] with z hz
    have h := (ENNReal.ofReal_le_ofReal hMass).trans (hNorm ▸ hz)
    have hx : m * r ^ ((d : ℝ) + 2 * s) ≤ H * r ^ ((d : ℝ) + 2 * s) * φ z :=
      (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (mul_nonneg hH.le (Real.rpow_nonneg hr.le _)) (hRange z).1)).mp h
    have hScale : m ≤ H * φ z := by
      have hProduct : m * r ^ ((d : ℝ) + 2 * s) ≤ (H * φ z) * r ^ ((d : ℝ) + 2 * s) :=
        hx.trans_eq (mul_right_comm H _ _)
      exact le_of_mul_le_mul_right hProduct (Real.rpow_pos_of_pos hr _)
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ hH).2 (hScale.trans_eq (mul_comm _ _))
  have hAu : ∀ᵐ z ∂volume.restrict A, H⁻¹ * c * m ≤ U z := by
    filter_upwards [hPhi, hOrder, ae_restrict_of_ae_restrict_of_subset hAV hU.2] with z hz hz' he
    calc
      _ = c * (H⁻¹ * m) := by ring
      _ ≤ c * φ z := mul_le_mul_of_nonneg_left hz hc.le
      _ ≤ u z := hz'
      _ = U z := he
  have hOpen : IsOpen A := isOpen_Ioo.prod isOpen_ball
  have hPoint := continuous_lower_bound_of_ae_on_open hOpen U (hU.1.mono hAV) (H⁻¹ * c * m) hAu
  have hClosure : (t₀, x₀) ∈ closure A := by
    rw [show A = _ ×ˢ _ from rfl, closure_prod_eq, closure_Ioo hLeft.ne]
    exact ⟨⟨hLeft.le, le_rfl⟩, subset_closure (mem_ball_self (by positivity))⟩
  let : (𝓝[A] ((t₀, x₀) : SpaceTime d)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hClosure
  exact ge_of_tendsto ((hU.1 _ hTarget).mono hAV) (eventually_nhdsWithin_of_forall hPoint)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
