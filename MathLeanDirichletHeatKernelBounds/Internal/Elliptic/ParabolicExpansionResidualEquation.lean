/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicExpansionRescale
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceLinearity
import Mathlib.Tactic.Ring

/-! The residual and barrier use the same kernel on each actual rescaled cap. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- Pull back the two literal profiles after subtracting the projection on
the original physical problem. The normalized forcing has the source
factor (r^{s-ε}/T). -/
theorem parabolic_expansion_residual_and_barrier_on_cap
    {d : ℕ} (hd : 0 < d) {s ε lower upper r R T : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hR : 0 < R) (hFit : r * R ≤ 1) (hT : 0 < T)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (u f : SpaceTime d → ℝ) (ψ : Space d → ℝ) (q : ℝ) :
    let J := Ioo (-1 : ℝ) 0
    let B := ball (0 : Space d) 1
    IsWeakSolution s (fun _ => K₀) J (Ω ∩ B) u f →
    (u =ᵐ[(volume : Measure (SpaceTime d)).restrict (J ×ˢ (B \ Ω))] 0) →
    (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ (Ω ∩ B)), |f z| ≤ 1) →
    IsWeakSolution s (fun _ => K₀) J (Ω ∩ B) (fun z => ψ z.2) 0 →
    (∀ x ∈ B \ Ω, ψ x = 0) →
    let I := Ioo (-(R ^ (2 * s))) 0
    let Ωr : Set (Space d) := {x | r • x ∈ Ω}
    let Br := ball (0 : Space d) R
    let K (x y : Space d) := ENNReal.ofReal (r ^ ((d : ℝ) + 2 * s)) * K₀ (r • x) (r • y)
    let v (z : SpaceTime d) :=
      (u (r ^ (2 * s) * z.1, r • z.2) - q * ψ (r • z.2)) / (r ^ (s + ε) * T)
    let φ (z : SpaceTime d) := ψ (r • z.2) / r ^ s
    let g (z : SpaceTime d) := (r ^ (s - ε) / T) * f (r ^ (2 * s) * z.1, r • z.2)
    IsEllipticKernel s lower upper (fun _ : ℝ => K) ∧
    (∀ x y a : Space d, K (x + a) (y + a) = K x y) ∧
    IsWeakSolution s (fun _ => K) I (Ωr ∩ Br) v g ∧
    IsWeakSolution s (fun _ => K) I (Ωr ∩ Br) φ 0 ∧
    (v =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ (Br \ Ωr))] 0) ∧
    (φ =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ (Br \ Ωr))] 0) ∧
    (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ (Ωr ∩ Br)),
      |g z| ≤ r ^ (s - ε) / T) := by
  intro J B hu huZero hf hψ hψZero I Ωr Br K v φ g
  let p : SpaceTime d → ℝ := fun z => ψ z.2
  let w : SpaceTime d → ℝ := fun z => u z - q * p z
  let a := r ^ (s + ε) * T
  have ha : 0 < a := mul_pos (Real.rpow_pos_of_pos hr _) hT
  have hpZero : p =ᵐ[(volume : Measure (SpaceTime d)).restrict (J ×ˢ (B \ Ω))] 0 := by
    apply ae_restrict_of_forall_mem (measurableSet_Ioo.prod (measurableSet_ball.diff
      hΩ.measurableSet))
    exact fun z hz => hψZero z.2 hz.2
  have hwZero : w =ᵐ[(volume : Measure (SpaceTime d)).restrict (J ×ˢ (B \ Ω))] 0 := by
    filter_upwards [huZero, hpZero] with z huz hpz
    simp only [w, huz, hpz, Pi.zero_apply, mul_zero, sub_zero]
  have hw : IsWeakSolution s (fun _ => K₀) J (Ω ∩ B) w f := by
    simpa only [w, p, one_mul, mul_zero, add_zero, Pi.zero_apply, neg_mul, ← sub_eq_add_neg]
      using Variational.publicWeakSolution_linear_sources hu hψ 1 (-q)
  have hCoefficient : r ^ (2 * s) / (r ^ (s + ε) * T) = r ^ (s - ε) / T := by
    rw [div_mul_eq_div_div, ← Real.rpow_sub hr]
    ring_nf
  have hV := centered_parabolic_rescale_on_cap (a := a) (F := 1)
    hd hs hr ha hR hFit Ω hΩ K₀ w f hw hwZero hf
  have hP := centered_parabolic_rescale_on_cap (a := r ^ s) (F := 0)
    hd hs hr (Real.rpow_pos_of_pos hr _) hR hFit Ω hΩ K₀ p 0 hψ hpZero
    (Eventually.of_forall fun _ => by simp)
  have hVEq : IsWeakSolution s (fun _ => K) I (Ωr ∩ Br) v g := by
    simpa only [v, g, w, p, a, hCoefficient] using hV.1
  have hPEq : IsWeakSolution s (fun _ => K) I (Ωr ∩ Br) φ 0 := by
    change IsWeakSolution s (fun _ => K) I (Ωr ∩ Br) φ (fun _ => 0)
    simpa only [φ, p, Pi.zero_apply, mul_zero, K, I, Ωr, Br] using hP.1
  have hFBound : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ (Ωr ∩ Br)),
      |g z| ≤ r ^ (s - ε) / T := by
    simpa only [g, a, hCoefficient, mul_one] using hV.2.2
  have hKernel := centered_scaled_density_elliptic hr K₀ hK htrans
  exact ⟨hKernel.1, hKernel.2, hVEq, hPEq, hV.2.1, hP.2.1, hFBound⟩

/-- Small positive scales give vanishing forcing with the original
normalizing envelope bounded below by one. -/
theorem parabolic_expansion_rescaled_forcing_envelope_tendsto_zero
    {s ε : ℝ} (hε : ε < s)
    (r T : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hT : ∀ n, 1 ≤ T n)
    (hrLim : Tendsto r atTop (𝓝 0)) :
    (∀ n, 0 ≤ r n ^ (s - ε) / T n) ∧
      Tendsto (fun n => r n ^ (s - ε) / T n) atTop (𝓝 0) := by
  have h₀ (n : ℕ) : 0 ≤ r n ^ (s - ε) / T n :=
    div_nonneg (Real.rpow_nonneg (hr n).le _) (zero_le_one.trans (hT n))
  refine ⟨h₀, squeeze_zero h₀ (fun n => ?_) (hrLim.rpow_const_nhds_zero (sub_pos.mpr hε))⟩
  exact div_le_self (Real.rpow_nonneg (hr n).le _) (hT n)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
