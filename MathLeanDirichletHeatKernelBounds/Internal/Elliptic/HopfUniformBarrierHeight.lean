/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.HopfUpperGraphContainment
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfUpperBarrierComparison
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfFixedBarrierHeight
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.HopfReferenceDepth
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpBoundaryAffineData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ClosedCylinderHolderAffine

/-! Radius-uniform sharp height of the actual variable Hopf barrier. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set DomainClosing
open scoped ENNReal

/-- Sharp height for the variable barrier with one constant over normalized
caps. Comparison is on the physical caps with the same exterior indicator
and closed initial trace. The rescaled upper barrier lives on a single
fixed domain where the checked sharp boundary estimate applies. -/
theorem hopf_indicator_barrier_sharp_height_exists
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (t₀ : ℝ) (z : Space d) {A C R : ℝ}, 0 < A → 0 < R → R ≤ 1 →
        R ≤ A → C * R ^ α ≤ 1 / 4 →
      ∀ (chart : TangentIntersectionChart Ω z α A C),
        centeredCylinder s univ t₀ z R ⊆ cylinder s univ 1 →
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (cylinder s univ 1) K →
      let a := t₀ - R ^ (2 * s)
      let I := backwardInterval s t₀ R
      let D := Ω ∩ ball z R
      let y := z + (4 * R) • chart.normal
      let B := ball y R
      ∀ (φ : SpaceTime d → ℝ) (H : ℝ → Lp ℝ 2 (volume.restrict D)),
        IsWeakSolution s K I D φ 0 →
        (∀ t x, x ∉ D → φ (t, x) = B.indicator (fun _ => (1 : ℝ)) x) →
        (∀ w, 0 ≤ φ w) →
        ContinuousOn H (Icc a t₀) → H a = 0 →
        (∀ᵐ t ∂volume.restrict I, (H t : Space d → ℝ) =ᵐ[volume.restrict D]
          fun x => φ (t, x)) →
        ∀ᵐ w ∂volume.restrict (centeredCylinder s univ t₀ z (R / 2)),
          |φ w| ≤ C₀ * R ^ (-s) * ‖w.2 - z‖ ^ s := by
  have hd : 0 < d := by exact_mod_cast (lt_trans (show 0 < 2 * s by positivity) hds)
  let e : Space d := PiLp.single 2 (β := fun _ : Fin d => ℝ) (⟨0, hd⟩ : Fin d) 1
  have he : ‖e‖ = 1 := by simp only [e, PiLp.norm_single, norm_one]
  have hα₁ : α ≤ 1 := (hαs.trans hs₁).le
  let Ω₀ := hopfUpperGraphDomain α e
  obtain ⟨hΩ₀, hFront⟩ := hopf_upper_graph_domain_isC1Alpha hα hα₁ e he
  obtain ⟨C₀, hC₀, hHeight⟩ := hopf_bounded_homogeneous_unit_height_exists hs hs₁ hds
    hα hαs hσ hσs hlower hupper Ω₀ hΩ₀ hFront
  refine ⟨C₀, hC₀, ?_⟩
  intro Ω hΩ t₀ z A C R hA hR hR₁ hRA hSmall chart hFit K hK hKH a I D y B φ H
    hu huExt hu₀ hH hH₀ hTrace
  obtain ⟨O, hO⟩ := exists_reference_normal_isometry e chart.normal he chart.normal_unit
  let S := spatialAffine z R hR O
  let P := spacetimeAffine t₀ z R s hR O
  let Ω₁ := S.symm ⁻¹' Ω₀
  let D₁ := Ω₁ ∩ ball z R
  have hΩ₁ : IsOpen Ω₁ := hΩ₀.1.preimage S.symm.continuous
  have hΩEq : S ⁻¹' Ω₁ = Ω₀ := by
    ext x
    simp only [Ω₁, mem_preimage, S.symm_apply_apply]
  have hD₁ : D ⊆ D₁ := by
    intro x hx
    have hx' : S.symm x ∈ S ⁻¹' D := by
      change S (S.symm x) ∈ D
      rwa [S.apply_symm_apply]
    have hSub := (chart.preimage_cap_subset_hopf_upper_graph hA hα hα₁ hR hRA hSmall e O hO) hx'
    exact ⟨hSub.1, hx.2⟩
  have hy : dist y z = 4 * R := by
    change dist (z + (4 * R) • chart.normal) z = 4 * R
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, chart.normal_unit, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hBD : B ⊆ D₁ᶜ := by
    intro x hx hxD
    have hTri := dist_triangle y x z
    have hY : dist y x < R := by rw [dist_comm]; exact mem_ball.mp hx
    linarith only [hTri, hY, mem_ball.mp hxD.2, hy, hR]
  obtain ⟨v, J, hv, hvExt, _, hvRange, hvZero, hJ, hJ₀, hJrep, _, _, _⟩ :=
    hopf_exterior_ball_barrier_exists hd hs hs₁ hlower hupper Ω₁ hΩ₁ t₀ z y hR hy.ge K hK
  have hab : a < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  have hvOrder := hopf_indicator_barriers_order_of_subset hd hs hs₁ hab hlower hupper
    (hΩ.inter isOpen_ball) hD₁ hBD K hK φ v hu hv huExt hvExt (fun w => (hvRange w).1)
    H J hH hH₀ hJ hJ₀ hTrace hJrep
  have hvZeroAE : v =ᵐ[volume.restrict (I ×ˢ (ball z R \ Ω₁))] 0 := by
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioo.prod (measurableSet_ball.diff hΩ₁.measurableSet))] with w hw
    exact hvZero w.1 w.2 ⟨ball_subset_ball (by linarith only [hR]) hw.2.1,
      fun h => hw.2.2 h.1⟩
  let K₁ := rescaleKernel K s t₀ z R hR O
  let V (w : SpaceTime d) := v (P w)
  obtain ⟨hVweak, hVzero, _⟩ := sharp_boundary_equation_affine_data hd hs Ω₁ hΩ₁ K t₀ z R hR
    O ∞ ∞ v (fun _ => 0) hv hvZeroAE
  change IsWeakSolution s K₁ (Ioo (-1 : ℝ) 0) ((S ⁻¹' Ω₁) ∩ ball 0 1)
    V (fun _ => R ^ (2 * s) * 0) at hVweak
  change V =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ S ⁻¹' Ω₁))] 0 at hVzero
  rw [hΩEq] at hVweak hVzero
  have hWeak : IsWeakSolution s K₁ (Ioo (-1 : ℝ) 0) (Ω₀ ∩ ball 0 1) V 0 := by
    change IsWeakSolution s K₁ (Ioo (-1 : ℝ) 0) (Ω₀ ∩ ball 0 1) V (fun _ => 0)
    simpa only [mul_zero] using hVweak
  have hK₁ : IsEllipticKernel s lower upper K₁ := IsEllipticKernel.rescale hK t₀ z R hR O
  have hPre (q : ℝ) (hq : 0 < q) :
      P ⁻¹' centeredCylinder s univ t₀ z (R * q) = cylinder s univ q :=
    by simpa only [preimage_univ] using
      spacetimeAffine_preimage_centeredCylinder_mul s t₀ z hR O univ hq.le
  have hNear : cylinder s (univ : Set (Space d)) 1 ⊆ P ⁻¹' cylinder s univ 1 := by
    have hSub : P ⁻¹' centeredCylinder s univ t₀ z R ⊆ P ⁻¹' cylinder s univ 1 :=
      preimage_mono hFit
    have hEq : P ⁻¹' centeredCylinder s univ t₀ z R = cylinder s univ 1 := by
      simpa only [mul_one] using hPre 1 one_pos
    exact hEq.symm.subset.trans hSub
  have hHolder : IsHolderKernelOn s σ upper (cylinder s univ 1) K₁ := by
    have hV := IsHolderKernelOn.rescale hKH hs hσ (hlower.le.trans hupper) t₀ z R hR hR₁ O
    intro t x x' hx hx' hxx' τ hτ h hh
    exact hV t x x' (hNear hx) (hNear hx') hxx' τ hτ h hh
  have hVbound : ∀ᵐ w ∂volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (univ : Set (Space d))),
      |V w| ≤ 1 := Eventually.of_forall fun w =>
    (abs_of_nonneg (hvRange (P w)).1).trans_le (hvRange (P w)).2
  have hScaled := hHeight K₁ hK₁ hHolder V hWeak hVzero hVbound
  let Q := centeredCylinder s (univ : Set (Space d)) t₀ z (R / 2)
  have hQ : P ⁻¹' Q = cylinder s (univ : Set (Space d)) (1 / 2) := by
    dsimp only [Q]
    rw [show R / 2 = R * (1 / 2 : ℝ) by ring]
    exact hPre (1 / 2) (by norm_num)
  have hScaled' : ∀ᵐ w ∂volume.restrict (P ⁻¹' Q), |V w| ≤ C₀ * ‖w.2‖ ^ s := by
    rw [hQ]
    exact hScaled
  have hActual := spacetimeAffine_ae_push t₀ z R s hR O Q hScaled'
  have hQI : Q ⊆ I ×ˢ univ :=
    (centeredCylinder_mono hs (half_pos hR) (by linarith only [hR])).trans
      (prod_mono Subset.rfl (subset_univ _))
  filter_upwards [hActual, ae_restrict_of_ae_restrict_of_subset hQI hvOrder] with w h wOrder
  let x := (P.symm w).2
  have hx : S x = w.2 := congrArg Prod.snd (P.apply_symm_apply w)
  have hxNorm : ‖w.2 - z‖ = R * ‖x‖ := by
    rw [← hx, show S x = z + R • O x from rfl, add_sub_cancel_left, norm_smul,
      O.norm_map, Real.norm_eq_abs, abs_of_pos hR]
  have hReal : |v w| ≤ C₀ * ‖x‖ ^ s := by
    change |v (P (P.symm w))| ≤ C₀ * ‖x‖ ^ s at h
    simpa only [P.apply_symm_apply] using h
  calc
    |φ w| ≤ |v w| := by rw [abs_of_nonneg (hu₀ w), abs_of_nonneg (hvRange w).1]; exact wOrder
    _ ≤ C₀ * ‖x‖ ^ s := hReal
    _ = _ := by
      rw [hxNorm, Real.mul_rpow hR.le (norm_nonneg _), Real.rpow_neg hR.le]
      calc
        _ = C₀ * ((R ^ s)⁻¹ * (R ^ s)) * ‖x‖ ^ s := by
          rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hR s).ne', mul_one]
        _ = _ := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
