/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceLinearity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual rescaled equations for the residual and its stationary barrier. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The same rescaled density has the original ellipticity constants and
translation invariance. -/
theorem centered_scaled_density_elliptic
    {d : ℕ} {s lower upper r : ℝ} (hr : 0 < r)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) :
    let K (x y : Space d) := ENNReal.ofReal (r ^ ((d : ℝ) + 2 * s)) * K₀ (r • x) (r • y)
    IsEllipticKernel s lower upper (fun _ : ℝ => K) ∧
      ∀ x y a : Space d, K (x + a) (y + a) = K x y := by
  intro K
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  have hScaled : rescaleKernel (fun _ => K₀) s 0 0 r hr O = (fun _ => K) := by
    funext t x y
    simp only [rescaleKernel, spatialAffine_apply, O, LinearIsometryEquiv.coe_refl, id_eq,
      zero_add, K]
  have hE : IsEllipticKernel s lower upper (fun _ => K) :=
    hScaled ▸ IsEllipticKernel.rescale hK 0 0 r hr O
  exact ⟨hE, fun x y a => by simp only [K, smul_add, htrans]⟩

/-- Restrict the fully rescaled weak problem to a fixed cap that fits within
its original physical time and spatial bounds. The weighted energy and
original exterior values are transported through the true affine map. -/
theorem centered_parabolic_rescale_on_cap
    {d : ℕ} (hd : 0 < d) {s r a R F : ℝ} (hs : 0 < s)
    (hr : 0 < r) (ha : 0 < a) (hR : 0 < R) (hFit : r * R ≤ 1)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (K₀ : Space d → Space d → ℝ≥0∞)
    (u f : SpaceTime d → ℝ) :
    let J := Ioo (-1 : ℝ) 0
    let B := ball (0 : Space d) 1
    IsWeakSolution s (fun _ => K₀) J (Ω ∩ B) u f →
    (u =ᵐ[(volume : Measure (SpaceTime d)).restrict (J ×ˢ (B \ Ω))] 0) →
    (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ (Ω ∩ B)), |f z| ≤ F) →
    let I := Ioo (-(R ^ (2 * s))) 0
    let Ωr : Set (Space d) := {x | r • x ∈ Ω}
    let Br := ball (0 : Space d) R
    let K (x y : Space d) := ENNReal.ofReal (r ^ ((d : ℝ) + 2 * s)) * K₀ (r • x) (r • y)
    let ur (z : SpaceTime d) := u (r ^ (2 * s) * z.1, r • z.2) / a
    let fr (z : SpaceTime d) := (r ^ (2 * s) / a) * f (r ^ (2 * s) * z.1, r • z.2)
    IsWeakSolution s (fun _ => K) I (Ωr ∩ Br) ur fr ∧
    (ur =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ (Br \ Ωr))] 0) ∧
    (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ (Ωr ∩ Br)),
      |fr z| ≤ (r ^ (2 * s) / a) * F) := by
  intro J B hu hZero hForcing I Ωr Br K ur fr
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let T := timeAffine 0 r s hr
  let X := spatialAffine (0 : Space d) r hr O
  let A := spacetimeAffine 0 (0 : Space d) r s hr O
  have hT (t : ℝ) : T t = r ^ (2 * s) * t := by simp only [T, timeAffine_apply, zero_add]
  have hX (x : Space d) : X x = r • x := by
    simp only [X, O, spatialAffine_apply, LinearIsometryEquiv.coe_refl, id_eq, zero_add]
  have hA (z : SpaceTime d) : A z = (r ^ (2 * s) * z.1, r • z.2) :=
    congrArg₂ Prod.mk (hT z.1) (hX z.2)
  have hTimePower : r ^ (2 * s) * R ^ (2 * s) ≤ 1 := by
    rw [← Real.mul_rpow hr.le hR.le]
    exact Real.rpow_le_one (mul_nonneg hr.le hR.le) hFit (mul_nonneg (by norm_num) hs.le)
  have hTimeScale : 0 < r ^ (2 * s) := Real.rpow_pos_of_pos hr _
  have htCap : I ⊆ T ⁻¹' J := by
    intro t ht
    change T t ∈ J
    rw [hT]
    exact ⟨by linarith only [mul_lt_mul_of_pos_left ht.1 hTimeScale, hTimePower],
      mul_neg_of_pos_of_neg hTimeScale ht.2⟩
  have hxCap : Br ⊆ X ⁻¹' B := by
    intro x hx
    change X x ∈ B
    rw [hX]
    apply mem_ball_zero_iff.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) hr).trans_le hFit
  have hDomain : Ωr ∩ Br ⊆ X ⁻¹' (Ω ∩ B) :=
    fun x hx => ⟨(hX x).symm ▸ hx.1, hxCap hx.2⟩
  have hScaleContinuous : Continuous (fun x : Space d => r • x) := continuous_id.const_smul r
  have hOpen : IsOpen (Ωr ∩ Br) := (hΩ.preimage hScaleContinuous).inter isOpen_ball
  let K' := energyFormScaledKernel (fun _ => K₀) s 0 0 r hr O
  let u' : SpaceTime d → ℝ := fun z => a⁻¹ * u (A z)
  let f' : SpaceTime d → ℝ := fun z => (r ^ (2 * s) / a) * f (A z)
  have hRescaled : IsWeakSolution s K' (T ⁻¹' J) (X ⁻¹' (Ω ∩ B)) u' f' :=
    IsWeakSolution.rescale hd s hs (fun _ => K₀) J (Ω ∩ B) u f hu 0 0 r a hr ha O
  have hTime := IsWeakSolution.restrict_time s K' (T ⁻¹' J) I (X ⁻¹' (Ω ∩ B))
    u' f' hRescaled isOpen_Ioo htCap
  have hCap := IsWeakSolution.restrict_space s K' I (X ⁻¹' (Ω ∩ B)) (Ωr ∩ Br)
    u' f' hTime hOpen hDomain
  have hK' : K' = (fun _ => K) := by
    funext t x y
    simp only [K', K, energyFormScaledKernel, spatialAffine_apply,
      O, LinearIsometryEquiv.coe_refl, id_eq, zero_add]
  have hu' : u' = ur := by
    funext z
    simp only [u', ur, hA, div_eq_mul_inv, mul_comm]
  have hf' : f' = fr := by funext z; simp only [f', fr, hA]
  have hExterior : I ×ˢ (Br \ Ωr) ⊆ A ⁻¹' (J ×ˢ (B \ Ω)) := by
    intro z hz
    have hNot : r • z.2 ∉ Ω := hz.2.2
    exact ⟨htCap hz.1, hxCap hz.2.1, fun h => hNot (by simpa only [hA z] using h)⟩
  have hSource : I ×ˢ (Ωr ∩ Br) ⊆ A ⁻¹' (J ×ˢ (Ω ∩ B)) :=
    fun z hz => ⟨htCap hz.1, hDomain hz.2⟩
  have hZeroPull := spacetimeAffine_ae_pull 0 (0 : Space d) r s hr O (J ×ˢ (B \ Ω)) hZero
  have hForcePull := spacetimeAffine_ae_pull 0 (0 : Space d) r s hr O (J ×ˢ (Ω ∩ B)) hForcing
  refine ⟨by simpa only [hK', hu', hf'] using hCap, ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hExterior hZeroPull] with z hz
    have hz' : u (A z) = 0 := hz
    simp only [ur, ← hA, hz', zero_div, Pi.zero_apply]
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hSource hForcePull] with z hz
    have hz' : |f (A z)| ≤ F := hz
    have hCoeff : 0 ≤ r ^ (2 * s) / a := div_nonneg hTimeScale.le ha.le
    rw [show fr z = (r ^ (2 * s) / a) * f (A z) by simp only [fr, hA],
      abs_mul, abs_of_nonneg hCoeff]
    exact mul_le_mul_of_nonneg_left hz' hCoeff

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
