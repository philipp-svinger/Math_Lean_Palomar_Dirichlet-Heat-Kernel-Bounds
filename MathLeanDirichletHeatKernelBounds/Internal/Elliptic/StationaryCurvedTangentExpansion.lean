/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryTangentUniformProjection
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryBoundaryDistanceAlmostS
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryTangentCoefficientLimit
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryTangentResidualExterior
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NormalizedUniqueNaturalNormalBarrier
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.NaturalStationaryEquation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.HsAffineTransport

/-! The stationary boundary expansion for the actual auxiliary energy profile. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set DomainClosing
open scoped ENNReal InnerProductSpace Topology

private structure StationaryAuxiliaryProfile {d : ℕ}
    (D : Set (Space d)) (s lower upper : ℝ) where
  kernel : Space d → Space d → ℝ≥0∞
  value : Space d → ℝ
  elliptic : IsEllipticKernel s lower upper (fun _ : ℝ => kernel)
  translation : ∀ x y a, kernel (x + a) (y + a) = kernel x y
  energy : MemHs s value
  continuous : Continuous value
  bounded : ∀ x, |value x| ≤ 1
  exterior : ∀ x ∈ ball (0 : Space d) 3 \ D, value x = 0
  equation : ∀ p : HsZero d s D,
    energyForm (fun _ : ℝ => kernel) 0 value (Hs.toL2 s (p : Hs d s)) = 0

/-- The homogeneous finite-energy specialization of the stationary
C¹,α boundary expansion, uniform in the auxiliary profile and the
translation-invariant kernel on a fixed curved domain. The planar
factor is the original normalized same-kernel barrier. -/
theorem bounded_stationary_harmonic_tangent_expansion_exists
    {d : ℕ} {s lower upper α ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hαs : α < s) (hε : 0 < ε) (hεα : ε < α * s)
    (D : Set (Space d)) (hD : IsC1AlphaDomain α D) (hSmall : D ⊆ ball 0 2) :
    ∃ R₀ C₀ c P C : ℝ, 0 < R₀ ∧ R₀ ≤ 1 ∧ 0 < C₀ ∧ 0 < c ∧ 0 < P ∧ 0 < C ∧
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∀ u : Space d → ℝ, MemHs s u → Continuous u → (∀ x, |u x| ≤ 1) →
        (∀ x ∈ ball (0 : Space d) 3 \ D, u x = 0) →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
      ∀ z ∈ frontier D,
        ∃ chart : TangentIntersectionChart D z α R₀ C₀, ∃ b : Space 1 → ℝ,
          let B (x : Space d) := b (PiLp.single 2 (0 : Fin 1) (inner ℝ x chart.normal))
          Continuous B ∧ (∀ x, 0 ≤ B x) ∧ B chart.normal = 1 ∧
          (∀ x, inner ℝ x chart.normal ≤ 0 → B x = 0) ∧
          (∀ x, 0 < inner ℝ x chart.normal →
            c * (inner ℝ x chart.normal) ^ s ≤ B x ∧ B x ≤ P * (inner ℝ x chart.normal) ^ s) ∧
          (∀ x y, |B x - B y| ≤ P * ‖x - y‖ ^ s) ∧
          (∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) B) ∧
          weightedTailNorm s B < ⊤ ∧
          (∀ L : ℝ, 0 < L → ∀ p : HsZero d s
            (ball (0 : Space d) L ∩ {x | 0 < inner ℝ x chart.normal}),
            energyForm (fun _ : ℝ => K) 0 B (Hs.toL2 s (p : Hs d s)) = 0) ∧
          ∃ q : ℝ, |q| ≤ C ∧
            ∀ x ∈ ball (0 : Space d) (1 / 2), |u (z + x) - q * B x| ≤ C * ‖x‖ ^ (s + ε) := by
  classical
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  have hεs : ε < s :=
    hεα.trans_le (mul_le_of_le_one_left hs.le (hαs.trans hs₁).le)
  have hDb : Bornology.IsBounded D := isBounded_ball.subset hSmall
  have hFrontSub : frontier D ⊆ closedBall (0 : Space d) 2 :=
    frontier_subset_closure.trans ((closure_mono hSmall).trans closure_ball_subset_closedBall)
  have hCompact : IsCompact (frontier D) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_frontier hFrontSub
  obtain ⟨β, hβ, hβs, hExp⟩ := exists_stationary_tangent_strip_exponent hs hα hε hεα
  obtain ⟨A, hA, hHeight⟩ := bounded_stationary_harmonic_distance_height_almost_s_exists
    hs hs₁ hds hlower hupper hα hβ hβs D hD hSmall
  obtain ⟨R₀, C₀, hR, hR₁, hC₀, hChart⟩ :=
    exists_compact_patch_tangent_intersection_charts hD hα (frontier D) hCompact Subset.rfl
  obtain ⟨c, P, hc, hP, hBarrier⟩ :=
    exists_normalized_unique_natural_normal_barrier_uniform_dimension hs hs₁ hlower hupper
  let I := StationaryAuxiliaryProfile D s lower upper × ↥(frontier D)
  let z (i : I) := (i.2 : Space d)
  let chart (i : I) : TangentIntersectionChart D (z i) α R₀ C₀ :=
    Classical.choice (hChart (z i) i.2.property)
  let K (i : I) := i.1.kernel
  let u (i : I) (x : Space d) := i.1.value (z i + x)
  have hBarrierI (i : I) := hBarrier d hd (K i) i.1.elliptic i.1.translation
    (chart i).normal (chart i).normal_unit
  choose b hbC hbN hbZ _ hbPower hbHolder hbTail hbEnergy hbForm hbNorm _ using hBarrierI
  let B (i : I) (x : Space d) := b i
    (PiLp.single 2 (0 : Fin 1) (inner ℝ x (chart i).normal))
  have hu (i : I) : Continuous (u i) := i.1.continuous.comp (continuous_const.add continuous_id)
  have huEnergy (i : I) (L : ℝ) (_hL : 0 < L) :
      MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) (u i) := by
    have h := i.1.energy.comp_spatialAffine s 1 (z i) 1 one_pos
      (LinearIsometryEquiv.refl ℝ (Space d))
    have hE : MemHs s (u i) := by
      simpa only [spatialAffine_apply, LinearIsometryEquiv.coe_refl, id_eq, one_smul, one_mul, u]
        using h
    exact ⟨(hu i).measurable.aemeasurable.restrict, hE.1.mono_measure Measure.restrict_le_self,
      (fractionalEnergy_mono s (u i) (subset_univ _) (subset_univ _)).trans_lt hE.2⟩
  have huWeak (i : I) (a b' : ℝ) (hab : a < b') :
      IsWeakSolution s (fun _ => K i) (Ioo a b') ({x | z i + x ∈ D} ∩ ball 0 1)
        (fun p => u i p.2) 0 := by
    have hWeak := stationary_isWeakSolution_of_homogeneous_memHs hd hs hs₁ hlower hupper
      (K i) i.1.elliptic D hD.1 hDb i.1.value i.1.energy i.1.equation a b' hab
    have hCap := IsWeakSolution.restrict_space s (fun _ => K i) (Ioo a b') D
      (D ∩ ball (z i) 1) _ _ hWeak (hD.1.inter isOpen_ball) inter_subset_left
    exact stationary_weak_translate_boundary_cap hd hs D (z i) (Ioo a b') (K i)
      i.1.translation i.1.value 0 hCap
  have hbWeak (i : I) (L : ℝ) (hL : 0 < L) (a b' : ℝ) (hab : a < b') :
      IsWeakSolution s (fun _ => K i) (Ioo a b')
        ({x | 0 < inner ℝ x (chart i).normal} ∩ ball 0 L) (fun p => B i p.2) 0 := by
    let H : Set (Space d) := {x | 0 < inner ℝ x (chart i).normal}
    have hH : IsOpen H := isOpen_lt continuous_const (continuous_id.inner continuous_const)
    have hU : Bornology.IsBounded (ball (0 : Space d) L ∩ H) :=
      isBounded_ball.subset inter_subset_left
    have h := Variational.natural_stationary_isWeakSolution_of_energyForm_eq_zero hd hs hs₁
      hlower hupper (K i) i.1.elliptic (B i) (hbC i) (hbEnergy i) (hbTail i)
      (ball 0 L ∩ H) (isOpen_ball.inter hH) hU (hbForm i L hL) a b' hab
    simpa only [inter_comm] using h
  have hNear (i : I) (x : Space d) (hx : x ∈ ball (0 : Space d) R₀) :
      z i + x ∈ ball (0 : Space d) 3 := by
    have hz := mem_closedBall_zero_iff.mp (hFrontSub i.2.property)
    have hx' := mem_ball_zero_iff.mp hx
    exact mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt (by linarith only [hz, hx', hR₁]))
  have hUHeight (i : I) (x : Space d) (hx : x ∈ ball (0 : Space d) R₀) :
      |u i x| ≤ A * boundaryDistance D (z i + x) ^ β :=
    hHeight (K i) i.1.elliptic i.1.translation i.1.value i.1.energy i.1.continuous
      i.1.bounded i.1.exterior i.1.equation _ (hNear i x hx)
  have hUZero (i : I) (x : Space d) (hx : x ∈ ball (0 : Space d) R₀) (h : z i + x ∉ D) :
      u i x = 0 := i.1.exterior _ ⟨hNear i x hx, h⟩
  have hBUp (i : I) (x : Space d) (hx : 0 < inner ℝ x (chart i).normal) :
      |B i x| ≤ P * (inner ℝ x (chart i).normal) ^ s := by
    rw [abs_of_nonneg (hbN i x)]
    exact (hbPower i x hx).2
  have hBH (i : I) (x y : Space d) : |B i x - B i y| ≤ P * ‖x - y‖ ^ s := by
    simpa only [dist_eq_norm] using hbHolder i x y
  obtain ⟨M, hM, hScore⟩ := stationary_tangent_projection_residual_bound_exists hs hs₁ hds
    hlower hupper hα hβ hβs.le hε hεs hExp hR hC₀ hA.le hP hc D hD.1 z chart K
    (fun i => i.1.elliptic) (fun i => i.1.translation)
    u B hu hbC (fun i x => i.1.bounded (z i + x)) hUHeight hUZero
    (fun i x hx => (hbPower i x hx).1) hBUp hbZ hBH huEnergy hbEnergy huWeak hbWeak
  obtain ⟨m, a, hm, ha, hMass⟩ := exists_tangent_barrier_projection_mass (d := d) hd hs hc
  obtain ⟨C, hC, hLimit⟩ := stationary_tangent_expansion_of_uniform_projection_bound_exists
    hd hs hε hP hm ha hM.le
  have hBAbs (i : I) (x : Space d) : |B i x| ≤ P * ‖x‖ ^ s := by
    by_cases h : 0 < inner ℝ x (chart i).normal
    · have hn := real_inner_le_norm x (chart i).normal
      rw [(chart i).normal_unit, mul_one] at hn
      exact (hBUp i x h).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h.le hn hs.le) hP.le)
    · have hZero : B i x = 0 := hbZ i x (le_of_not_gt h)
      rw [hZero, abs_zero]
      positivity
  refine ⟨R₀, C₀, c, P, C, hR, hR₁, hC₀, hc, hP, hC, ?_⟩
  intro K₀ hK₀ hTrans u₀ hu₀ hu₀C hu₀B hu₀Z hu₀Eq z₀ hz₀
  let i : I := (⟨K₀, u₀, hK₀, hTrans, hu₀, hu₀C, hu₀B, hu₀Z, hu₀Eq⟩, ⟨z₀, hz₀⟩)
  have hBounds := hLimit (u i) (B i) (hu i) (hbC i) (fun x => i.1.bounded (z i + x))
    (hBAbs i) (hMass (chart i).normal (chart i).normal_unit (B i)
      (fun x hx => (hbPower i x hx).1)) (hScore i)
  exact ⟨chart i, b i, hbC i, hbN i, hbNorm i, hbZ i, hbPower i, hBH i,
    hbEnergy i, hbTail i, hbForm i, hBounds⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
