/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.TangentReferenceProjection
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The literal nonnegative tangent projection of an actual elliptic kernel.
The reference constant is selected before ellipticity bounds, kernel or normal.
The diagonal value is the literal lintegral, with infinity permitted. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

private theorem tangentProjectedKernel_one_dim_norm (x : Space 1) : ‖x‖ = |x 0| := by
  have hx : x = (PiLp.single 2 (0 : Fin 1) (x 0) : Space 1) := by
    ext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    simp
  calc
    ‖x‖ = ‖(PiLp.single 2 (0 : Fin 1) (x 0) : Space 1)‖ := congrArg norm hx
    _ = |x 0| := by rw [PiLp.norm_single, Real.norm_eq_abs]

/-- Integrating in the tangent directions gives a one-dimensional elliptic translation-invariant
kernel. The reference constant is independent of the normal and the input kernel. -/
theorem exists_tangent_projected_elliptic_kernel_constant
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ c0 : ℝ, 0 < c0 ∧
      c0 = (∫ z : Space (d - 1), (1 + ‖z‖ ^ 2) ^ (-((d : ℝ) + 2 * s) / 2)) ∧
      ∀ (lower upper : ℝ), 0 < lower → lower ≤ upper →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        (∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y) →
      ∀ (ν : Space d), ‖ν‖ = 1 →
        let ktilde : ℝ → ℝ≥0∞ := fun r =>
          ∫⁻ z : TangentPlane ν, K0 0 ((z : Space d) + r • ν)
        let K1 : Kernel 1 := fun _ x y => ktilde (y 0 - x 0)
        IsEllipticKernel s (c0 * lower) (c0 * upper) K1 ∧
          (∀ (t : ℝ) (x y a : Space 1), K1 t (x + a) (y + a) = K1 t x y) ∧
          (∀ r : ℝ, ktilde (-r) = ktilde r) ∧
          (∀ r : ℝ, r ≠ 0 → ktilde r < ⊤) := by
  classical
  obtain ⟨c0, hc0, hc0formula, hreference⟩ := exists_tangent_reference_projection_constant hd hs
  refine ⟨c0, hc0, hc0formula, ?_⟩
  intro lower upper hlower hupper K0 hK htrans ν hν
  dsimp only
  let ktilde : ℝ → ℝ≥0∞ := fun r =>
    ∫⁻ z : TangentPlane ν, K0 0 ((z : Space d) + r • ν)
  let K1 : Kernel 1 := fun _ x y => ktilde (y 0 - x 0)
  have hupper0 : 0 ≤ upper := hlower.le.trans hupper
  have hmap : Continuous (fun q : ℝ × TangentPlane ν => (q.2 : Space d) + q.1 • ν) :=
    (continuous_subtypeVal.comp continuous_snd).add (continuous_fst.smul continuous_const)
  have hsection : Measurable (fun q : ℝ × TangentPlane ν =>
      K0 0 ((q.2 : Space d) + q.1 • ν)) :=
    hK.1.comp
      ((measurable_const : Measurable (fun _ : ℝ × TangentPlane ν => (0 : ℝ))).prodMk
        ((measurable_const : Measurable (fun _ : ℝ × TangentPlane ν => (0 : Space d))).prodMk
          hmap.measurable))
  have hkmeas : Measurable ktilde := hsection.lintegral_prod_right'
  have hslice (r : ℝ) : Measurable (fun z : TangentPlane ν => K0 0 ((z : Space d) + r • ν)) :=
    hsection.comp (measurable_const.prodMk measurable_id)
  have hdispEven (h : Space d) : K0 0 (-h) = K0 0 h := by
    have hshift := htrans (0 : Space d) (-h) h
    rw [zero_add, neg_add_cancel] at hshift
    exact hshift.symm.trans (hK.2.1 0 h 0)
  have hkeven (r : ℝ) : ktilde (-r) = ktilde r := by
    calc
      ktilde (-r) = ∫⁻ z : TangentPlane ν,
          K0 0 (((-z : TangentPlane ν) : Space d) + (-r) • ν) := by
        exact ((Measure.measurePreserving_neg (volume : Measure (TangentPlane ν))).lintegral_comp
          (hslice (-r))).symm
      _ = ktilde r := by
        apply lintegral_congr
        intro z
        have hvec : (((-z : TangentPlane ν) : Space d) + (-r) • ν) =
            -((z : Space d) + r • ν) := by
          change -(z : Space d) + (-r) • ν = -((z : Space d) + r • ν)
          rw [neg_smul, neg_add_rev]
          exact add_comm _ _
        rw [hvec, hdispEven]
  have hoff (r : ℝ) (hr : r ≠ 0) (z : TangentPlane ν) :
      (z : Space d) + r • ν ≠ 0 := by
    have hperp : ⟪(z : Space d), ν⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property
    have hinner : ⟪(z : Space d) + r • ν, ν⟫_ℝ = r := by
      simp only [inner_add_left, real_inner_smul_left, hperp,
        real_inner_self_eq_norm_sq, hν, one_pow, mul_one, zero_add]
    intro hz
    rw [hz, inner_zero_left] at hinner
    exact hr hinner.symm
  have hcoefficient (b : ℝ) (hb : 0 ≤ b) (w : Space d) :
      ENNReal.ofReal (b / ‖w‖ ^ ((d : ℝ) + 2 * s)) =
        ENNReal.ofReal b * ENNReal.ofReal (‖w‖ ^ (-((d : ℝ) + 2 * s))) := by
    rw [← ENNReal.ofReal_mul hb, Real.rpow_neg (norm_nonneg w), div_eq_mul_inv]
  have hbounds (r : ℝ) (hr : r ≠ 0) :
      ENNReal.ofReal ((c0 * lower) / |r| ^ (1 + 2 * s)) ≤ ktilde r ∧
        ktilde r ≤ ENNReal.ofReal ((c0 * upper) / |r| ^ (1 + 2 * s)) := by
    have href := hreference ν hν r hr
    have hpoint (z : TangentPlane ν) :
        ENNReal.ofReal lower *
            ENNReal.ofReal (‖(z : Space d) + r • ν‖ ^ (-((d : ℝ) + 2 * s))) ≤
          K0 0 ((z : Space d) + r • ν) ∧
        K0 0 ((z : Space d) + r • ν) ≤ ENNReal.ofReal upper *
            ENNReal.ofReal (‖(z : Space d) + r • ν‖ ^ (-((d : ℝ) + 2 * s))) := by
      have hk := hK.2.2 0 (0 : Space d) ((z : Space d) + r • ν) (hoff r hr z).symm
      have hk' : ENNReal.ofReal (lower / ‖(z : Space d) + r • ν‖ ^ ((d : ℝ) + 2 * s)) ≤
          K0 0 ((z : Space d) + r • ν) ∧
          K0 0 ((z : Space d) + r • ν) ≤
            ENNReal.ofReal (upper / ‖(z : Space d) + r • ν‖ ^ ((d : ℝ) + 2 * s)) := by
        simpa only [zero_sub, norm_neg] using hk
      rw [hcoefficient lower hlower.le, hcoefficient upper hupper0] at hk'
      exact hk'
    have hfactor (b : ℝ) (hb : 0 ≤ b) :
        (∫⁻ z : TangentPlane ν, ENNReal.ofReal b *
          ENNReal.ofReal (‖(z : Space d) + r • ν‖ ^ (-((d : ℝ) + 2 * s)))) =
          ENNReal.ofReal ((c0 * b) / |r| ^ (1 + 2 * s)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, href.2.2.1,
        ← ENNReal.ofReal_mul hb]
      congr 1
      ring
    constructor
    · calc
        _ = ∫⁻ z : TangentPlane ν, ENNReal.ofReal lower *
            ENNReal.ofReal (‖(z : Space d) + r • ν‖ ^ (-((d : ℝ) + 2 * s))) :=
          (hfactor lower hlower.le).symm
        _ ≤ ktilde r := lintegral_mono (fun z => (hpoint z).1)
    · calc
        ktilde r ≤ ∫⁻ z : TangentPlane ν, ENNReal.ofReal upper *
            ENNReal.ofReal (‖(z : Space d) + r • ν‖ ^ (-((d : ℝ) + 2 * s))) :=
          lintegral_mono (fun z => (hpoint z).2)
        _ = _ := hfactor upper hupper0
  have hkfinite (r : ℝ) (hr : r ≠ 0) : ktilde r < ⊤ :=
    (hbounds r hr).2.trans_lt ENNReal.ofReal_lt_top
  let e : Space 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  have hcoord : Measurable (fun x : Space 1 => x 0) := by
    change Measurable (fun x => e x)
    exact e.continuous.measurable
  have hK1 : IsEllipticKernel s (c0 * lower) (c0 * upper) K1 := by
    refine ⟨?_, ?_, ?_⟩
    · exact hkmeas.comp ((hcoord.comp (measurable_snd.comp measurable_snd)).sub
        (hcoord.comp (measurable_fst.comp measurable_snd)))
    · intro t x y
      change ktilde (y 0 - x 0) = ktilde (x 0 - y 0)
      rw [show x 0 - y 0 = -(y 0 - x 0) by ring, hkeven]
    · intro t x y hxy
      have hdiff : y 0 - x 0 ≠ 0 := by
        intro hz
        have hc : y 0 = x 0 := sub_eq_zero.mp hz
        apply hxy
        ext i
        have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
        subst i
        exact hc.symm
      have hnorm : ‖x - y‖ = |y 0 - x 0| := by
        rw [tangentProjectedKernel_one_dim_norm, PiLp.sub_apply, abs_sub_comm]
      change ENNReal.ofReal ((c0 * lower) / ‖x - y‖ ^ (((1 : ℕ) : ℝ) + 2 * s)) ≤
          ktilde (y 0 - x 0) ∧ ktilde (y 0 - x 0) ≤
          ENNReal.ofReal ((c0 * upper) / ‖x - y‖ ^ (((1 : ℕ) : ℝ) + 2 * s))
      simpa only [hnorm, Nat.cast_one] using hbounds (y 0 - x 0) hdiff
  refine ⟨hK1, ?_, hkeven, hkfinite⟩
  intro t x y a
  change ktilde ((y + a) 0 - (x + a) 0) = ktilde (y 0 - x 0)
  rw [PiLp.add_apply, PiLp.add_apply]
  congr 1
  ring

end MathLeanDirichletHeatKernelBounds.Internal
