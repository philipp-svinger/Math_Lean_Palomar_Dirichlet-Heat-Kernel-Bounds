/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.TangentProjectedKernel
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Absolute integrability and the signed pairing identity on tangent fibers at distinct normal
coordinates. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace

private theorem tangentFiber_tangent_norm_le {d : ℕ}
    (ν : Space d) (hν : ‖ν‖ = 1) (z : TangentPlane ν) (t : ℝ) :
    ‖z‖ ≤ ‖(z : Space d) + t • ν‖ := by
  have hperp : ⟪(z : Space d), ν⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property
  have hsq : ‖(z : Space d) + t • ν‖ ^ 2 = ‖z‖ ^ 2 + t ^ 2 := by
    rw [norm_add_sq_real]
    simp only [real_inner_smul_right, hperp, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, hν, mul_one, sq_abs, Submodule.norm_coe]
  nlinarith only [hsq, sq_nonneg t, norm_nonneg z,
    norm_nonneg ((z : Space d) + t • ν)]

private theorem tangentFiber_section_integrable {d : ℕ}
    (ν : Space d) (hν : ‖ν‖ = 1) (φ : Space d → ℝ)
    (hφ : Continuous φ) (hcompact : HasCompactSupport φ) (t : ℝ) :
    Integrable (fun z : TangentPlane ν => φ ((z : Space d) + t • ν)) volume := by
  classical
  have hScompact : IsCompact (tsupport φ) := hcompact
  obtain ⟨R, hR⟩ := hScompact.isBounded.subset_ball (0 : Space d)
  let A : ℝ := |R| + 1
  have hsupp : Function.support
      (fun z : TangentPlane ν => φ ((z : Space d) + t • ν)) ⊆ ball 0 A := by
    intro z hz
    have hw : ‖(z : Space d) + t • ν‖ < R := by
      simpa only [mem_ball, dist_zero_right] using hR (subset_tsupport φ hz)
    have hzn := tangentFiber_tangent_norm_le ν hν z t
    change dist z 0 < A
    rw [dist_zero_right]
    dsimp only [A]
    linarith only [hw, hzn, le_abs_self R]
  have hsectionCompact : HasCompactSupport
      (fun z : TangentPlane ν => φ ((z : Space d) + t • ν)) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : TangentPlane ν) A)
    intro z hz
    exact Function.notMem_support.mp (fun hn => hz (ball_subset_closedBall (hsupp hn)))
  exact (hφ.comp (continuous_subtypeVal.add continuous_const)).integrable_of_hasCompactSupport
    hsectionCompact

private theorem tangentFiber_first_term {d : ℕ} (ν : Space d)
    (f k : TangentPlane ν → ℝ) (hfm : Measurable f) (hkm : Measurable k)
    (hf : Integrable f volume) (hk : Integrable k volume) :
    Integrable (fun p : TangentPlane ν × TangentPlane ν => f p.1 * k (p.2 - p.1))
        (volume.prod volume) ∧
      (∫ p : TangentPlane ν × TangentPlane ν, f p.1 * k (p.2 - p.1)
        ∂(volume.prod volume)) = (∫ z, f z) * (∫ z, k z) := by
  have hm : Measurable
      (fun p : TangentPlane ν × TangentPlane ν => f p.1 * k (p.2 - p.1)) :=
    (hfm.comp measurable_fst).mul (hkm.comp (measurable_snd.sub measurable_fst))
  have hi : Integrable
      (fun p : TangentPlane ν × TangentPlane ν => f p.1 * k (p.2 - p.1))
      (volume.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    constructor
    · exact Eventually.of_forall fun z => (hk.comp_sub_right z).const_mul (f z)
    · have hrow : (fun x : TangentPlane ν => ∫ y : TangentPlane ν, ‖f x * k (y - x)‖) =
          (fun x => ‖f x‖ * (∫ y : TangentPlane ν, ‖k y‖)) := by
        funext x
        simp_rw [norm_mul, integral_const_mul,
          integral_sub_right_eq_self (μ := volume) (fun y : TangentPlane ν => ‖k y‖) x]
      rw [hrow]
      exact hf.norm.mul_const _
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  simp_rw [integral_const_mul, integral_sub_right_eq_self]
  exact integral_mul_const _ _

private theorem tangentFiber_second_term {d : ℕ} (ν : Space d)
    (f k : TangentPlane ν → ℝ) (hfm : Measurable f) (hkm : Measurable k)
    (hf : Integrable f volume) (hk : Integrable k volume) :
    Integrable (fun p : TangentPlane ν × TangentPlane ν => f p.2 * k (p.2 - p.1))
        (volume.prod volume) ∧
      (∫ p : TangentPlane ν × TangentPlane ν, f p.2 * k (p.2 - p.1)
        ∂(volume.prod volume)) = (∫ z, f z) * (∫ z, k z) := by
  have hm : Measurable
      (fun p : TangentPlane ν × TangentPlane ν => f p.2 * k (p.2 - p.1)) :=
    (hfm.comp measurable_snd).mul (hkm.comp (measurable_snd.sub measurable_fst))
  have hi : Integrable
      (fun p : TangentPlane ν × TangentPlane ν => f p.2 * k (p.2 - p.1))
      (volume.prod volume) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).2
    constructor
    · exact Eventually.of_forall fun z => (hk.comp_sub_left z).const_mul (f z)
    · have hrow : (fun y : TangentPlane ν => ∫ x : TangentPlane ν, ‖f y * k (y - x)‖) =
          (fun y => ‖f y‖ * (∫ x : TangentPlane ν, ‖k x‖)) := by
        funext y
        simp_rw [norm_mul, integral_const_mul,
          integral_sub_left_eq_self (fun x : TangentPlane ν => ‖k x‖) volume y]
      rw [hrow]
      exact hf.norm.mul_const _
  refine ⟨hi, ?_⟩
  rw [integral_prod_symm _ hi]
  simp_rw [integral_const_mul,
    integral_sub_left_eq_self k volume]
  exact integral_mul_const _ _

/-- At distinct normal coordinates, the signed test-difference times the
actual kernel is absolutely integrable on the tangent product. Its integral
is the difference of the two signed marginals times the actual projected
kernel mass. The tangent volume may have dimension zero. -/
theorem tangent_kernel_fiber_pairing
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (htrans : ∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y)
    (ν : Space d) (hν : ‖ν‖ = 1) (φ : Space d → ℝ)
    (hφ : Continuous φ) (hcompact : HasCompactSupport φ)
    (t u : ℝ) (htu : t ≠ u) :
    let a : ℝ → TangentPlane ν → Space d := fun q z => (z : Space d) + q • ν
    let ktilde : ℝ → ℝ≥0∞ := fun r =>
      ∫⁻ z : TangentPlane ν, K0 0 ((z : Space d) + r • ν)
    Integrable (fun p : TangentPlane ν × TangentPlane ν =>
        (φ (a t p.1) - φ (a u p.2)) * (K0 (a t p.1) (a u p.2)).toReal) volume ∧
      (∫ p : TangentPlane ν × TangentPlane ν,
        (φ (a t p.1) - φ (a u p.2)) * (K0 (a t p.1) (a u p.2)).toReal) =
        ((∫ z : TangentPlane ν, φ (a t z)) - (∫ z : TangentPlane ν, φ (a u z))) *
          (ktilde (u - t)).toReal := by
  classical
  dsimp only
  let a : ℝ → TangentPlane ν → Space d := fun q z => (z : Space d) + q • ν
  let r : ℝ := u - t
  have hr : r ≠ 0 := sub_ne_zero.mpr (Ne.symm htu)
  let κ : TangentPlane ν → ℝ≥0∞ := fun z => K0 0 ((z : Space d) + r • ν)
  let k : TangentPlane ν → ℝ := fun z => (κ z).toReal
  have hκmeas : Measurable κ :=
    hK.1.comp
      ((measurable_const : Measurable (fun _ : TangentPlane ν => (0 : ℝ))).prodMk
        ((measurable_const : Measurable (fun _ : TangentPlane ν => (0 : Space d))).prodMk
          (continuous_subtypeVal.add continuous_const).measurable))
  obtain ⟨c0, _hc0, _hcanonical, hprojection⟩ :=
    exists_tangent_projected_elliptic_kernel_constant hd hs
  have hmass_finite : (∫⁻ z : TangentPlane ν, κ z) < ⊤ :=
    (hprojection lower upper hlower hupper K0 hK htrans ν hν).2.2.2 r hr
  have hk : Integrable k volume :=
    integrable_toReal_of_lintegral_ne_top hκmeas.aemeasurable hmass_finite.ne
  have hkm : Measurable k := hκmeas.ennreal_toReal
  have hmass : (∫ z : TangentPlane ν, k z) = (∫⁻ z : TangentPlane ν, κ z).toReal :=
    integral_toReal hκmeas.aemeasurable (ae_lt_top hκmeas hmass_finite.ne)
  have hft : Integrable (fun z : TangentPlane ν => φ (a t z)) volume :=
    tangentFiber_section_integrable ν hν φ hφ hcompact t
  have hfu : Integrable (fun z : TangentPlane ν => φ (a u z)) volume :=
    tangentFiber_section_integrable ν hν φ hφ hcompact u
  have hftm : Measurable (fun z : TangentPlane ν => φ (a t z)) :=
    (hφ.comp (continuous_subtypeVal.add continuous_const)).measurable
  have hfum : Measurable (fun z : TangentPlane ν => φ (a u z)) :=
    (hφ.comp (continuous_subtypeVal.add continuous_const)).measurable
  obtain ⟨hfirst, hfirst_integral⟩ := tangentFiber_first_term ν
    (fun z => φ (a t z)) k hftm hkm hft hk
  obtain ⟨hsecond, hsecond_integral⟩ := tangentFiber_second_term ν
    (fun z => φ (a u z)) k hfum hkm hfu hk
  have hdisplacement (z₁ z₂ : TangentPlane ν) :
      K0 (a t z₁) (a u z₂) = κ (z₂ - z₁) := by
    have hshift := htrans (a t z₁) (a u z₂) (-(a t z₁))
    rw [add_neg_cancel] at hshift
    have hvector : a u z₂ + -(a t z₁) = ((z₂ - z₁ : TangentPlane ν) : Space d) + r • ν := by
      change (z₂ : Space d) + u • ν + -((z₁ : Space d) + t • ν) =
        (z₂ : Space d) - (z₁ : Space d) + (u - t) • ν
      rw [sub_smul]
      abel
    rw [hvector] at hshift
    exact hshift.symm
  have hsplit : (fun p : TangentPlane ν × TangentPlane ν =>
      (φ (a t p.1) - φ (a u p.2)) * (K0 (a t p.1) (a u p.2)).toReal) =
      (fun p => φ (a t p.1) * k (p.2 - p.1) - φ (a u p.2) * k (p.2 - p.1)) := by
    funext p
    rw [hdisplacement]
    exact sub_mul _ _ _
  change Integrable (fun p : TangentPlane ν × TangentPlane ν =>
      (φ (a t p.1) - φ (a u p.2)) * (K0 (a t p.1) (a u p.2)).toReal) volume ∧
    (∫ p : TangentPlane ν × TangentPlane ν,
      (φ (a t p.1) - φ (a u p.2)) * (K0 (a t p.1) (a u p.2)).toReal) =
      ((∫ z : TangentPlane ν, φ (a t z)) - (∫ z : TangentPlane ν, φ (a u z))) *
        (∫⁻ z : TangentPlane ν, κ z).toReal
  simp_rw [hsplit, Measure.volume_eq_prod]
  refine ⟨hfirst.sub hsecond, ?_⟩
  rw [integral_sub hfirst hsecond, hfirst_integral, hsecond_integral, ← sub_mul, hmass]

end MathLeanDirichletHeatKernelBounds.Internal
