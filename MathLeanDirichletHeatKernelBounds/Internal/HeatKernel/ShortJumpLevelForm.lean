/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.TruncatedForms

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The regional positive-level spatial form input for the literal short-jump
kernel. Coercivity is used only on the inner ball, where the truncated kernel
agrees with the original elliptic kernel. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

private theorem shortJump_level_cutoff_monotonicity (k a b α β : ℝ) :
    (a - b) * (α ^ 2 * levelPositivePart k a - β ^ 2 * levelPositivePart k b) ≥
      (levelPositivePart k a - levelPositivePart k b) *
        (α ^ 2 * levelPositivePart k a - β ^ 2 * levelPositivePart k b) := by
  by_cases ha : k ≤ a
  · have hla : levelPositivePart k a = a - k := by
      unfold levelPositivePart
      exact max_eq_left (sub_nonneg.mpr ha)
    by_cases hb : k ≤ b
    · have hlb : levelPositivePart k b = b - k := by
        unfold levelPositivePart
        exact max_eq_left (sub_nonneg.mpr hb)
      rw [hla, hlb]
      exact le_of_eq (by ring)
    · have hb' : b ≤ k := le_of_not_ge hb
      have hlb : levelPositivePart k b = 0 := by
        unfold levelPositivePart
        exact max_eq_right (sub_nonpos.mpr hb')
      rw [hla, hlb]
      have hgap : 0 ≤ k - b := sub_nonneg.mpr hb'
      have htest : 0 ≤ α ^ 2 * (a - k) :=
        mul_nonneg (sq_nonneg α) (sub_nonneg.mpr ha)
      nlinarith [mul_nonneg hgap htest]
  · have ha' : a ≤ k := le_of_not_ge ha
    have hla : levelPositivePart k a = 0 := by
      unfold levelPositivePart
      exact max_eq_right (sub_nonpos.mpr ha')
    by_cases hb : k ≤ b
    · have hlb : levelPositivePart k b = b - k := by
        unfold levelPositivePart
        exact max_eq_left (sub_nonneg.mpr hb)
      rw [hla, hlb]
      have hgap : a - k ≤ 0 := sub_nonpos.mpr ha'
      have htest : - (β ^ 2 * (b - k)) ≤ 0 :=
        neg_nonpos.mpr (mul_nonneg (sq_nonneg β) (sub_nonneg.mpr hb))
      have hprod : 0 ≤ (a - k) * (-(β ^ 2 * (b - k))) :=
        mul_nonneg_of_nonpos_of_nonpos hgap htest
      nlinarith
    · have hb' : b ≤ k := le_of_not_ge hb
      have hlb : levelPositivePart k b = 0 := by
        unfold levelPositivePart
        exact max_eq_right (sub_nonpos.mpr hb')
      rw [hla, hlb]
      exact le_of_eq (by ring)

/-- Positive-level testing has the exact cutoff algebra, with no kernel
assumptions and no sign restriction on the cutoff values. -/
theorem shortJump_positiveLevel_cutoff_pointwise (k a b α β : ℝ) :
    (a - b) * (α ^ 2 * levelPositivePart k a - β ^ 2 * levelPositivePart k b) ≥
      (α * levelPositivePart k a - β * levelPositivePart k b) ^ 2 -
        levelPositivePart k a * levelPositivePart k b * (α - β) ^ 2 := by
  have hmono := shortJump_level_cutoff_monotonicity k a b α β
  calc
    (a - b) * (α ^ 2 * levelPositivePart k a - β ^ 2 * levelPositivePart k b) ≥
        (levelPositivePart k a - levelPositivePart k b) *
          (α ^ 2 * levelPositivePart k a - β ^ 2 * levelPositivePart k b) := hmono
    _ = (α * levelPositivePart k a - β * levelPositivePart k b) ^ 2 -
        levelPositivePart k a * levelPositivePart k b * (α - β) ^ 2 := by ring

/-- If the second cutoff value vanishes, the only possible negative loss is
the unsquared positive-level cross product. -/
theorem shortJump_positiveLevel_far_pointwise (k a b α : ℝ) :
    (a - b) * (α ^ 2 * levelPositivePart k a) ≥
      -α ^ 2 * levelPositivePart k a * levelPositivePart k b := by
  have h := shortJump_positiveLevel_cutoff_pointwise k a b α 0
  simp only [zero_mul, sub_zero] at h
  nlinarith only [h, sq_nonneg (α * levelPositivePart k a)]

/-- The literal truncated kernel equals the original kernel on an inner ball
whose radius is at most `ρ / 2`. -/
theorem jumpTruncatedKernel_eq_on_ball {K : Kernel d} (ρ t : ℝ)
    (x₀ : Space d) {R : ℝ} (hRρ : R ≤ ρ / 2)
    {x y : Space d} (hx : x ∈ Metric.ball x₀ R)
    (hy : y ∈ Metric.ball x₀ R) :
    jumpTruncatedKernel K ρ t x y = K t x y := by
  have hx' : dist x x₀ < R := Metric.mem_ball.mp hx
  have hy' : dist x₀ y < R := by
    rw [dist_comm]
    exact Metric.mem_ball.mp hy
  have hxy : ‖x - y‖ < 2 * R := by
    calc
      ‖x - y‖ = dist x y := by rw [dist_eq_norm]
      _ ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
      _ < R + R := add_lt_add hx' hy'
      _ = 2 * R := by ring
  have h2R : 2 * R ≤ ρ := by nlinarith only [hRρ]
  have hshort : ‖x - y‖ ≤ ρ := le_trans hxy.le h2R
  simp [jumpTruncatedKernel, hshort]

/-- Pointwise lower coercivity for the short-jump kernel, restricted to the
inner ball. No ellipticity claim is made outside this region. -/
theorem jumpTruncatedKernel_gagliardo_coercive_on_ball
    {s lambda Lambda : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K) (hlambda : 0 < lambda)
    (hLambda : lambda ≤ Lambda) (ρ t : ℝ) (x₀ : Space d) {R : ℝ}
    (hRρ : R ≤ ρ / 2) (u : Space d → ℝ)
    {x y : Space d} (hx : x ∈ Metric.ball x₀ R)
    (hy : y ∈ Metric.ball x₀ R) :
    lambda * (gagliardoDifference s u (x, y)) ^ 2 ≤
      (u x - u y) ^ 2 * (jumpTruncatedKernel K ρ t x y).toReal := by
  by_cases hxy : x = y
  · subst y
    simp [gagliardoDifference]
  · have hkernel := kernel_toReal_bounds hK hlambda hLambda t hxy
    have htruncated : jumpTruncatedKernel K ρ t x y = K t x y :=
      jumpTruncatedKernel_eq_on_ball ρ t x₀ hRρ hx hy
    rw [htruncated, gagliardoDifference_sq]
    calc
      lambda * ((u x - u y) ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) =
          (u x - u y) ^ 2 *
            (lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by ring
      _ ≤ (u x - u y) ^ 2 * (K t x y).toReal :=
        mul_le_mul_of_nonneg_left hkernel.1 (sq_nonneg _)

/-- The cutoff-support condition turns the positive-level algebra into the
one-sided far loss used by the short-jump tail estimate. -/
theorem shortJump_positiveLevel_far_cutoff_pointwise
    (x₀ : Space d) {R r : ℝ} (hr : 0 < r) (ξ : Space d → ℝ)
    (hξsupport : Function.support ξ ⊆ Metric.ball x₀ (R + r / 2))
    {u : Space d → ℝ} (k : ℝ) {x y : Space d}
    (hy : y ∉ Metric.ball x₀ (R + r)) :
    (u x - u y) *
        (ξ x ^ 2 * levelPositivePart k (u x) -
          ξ y ^ 2 * levelPositivePart k (u y)) ≥
      -ξ x ^ 2 * levelPositivePart k (u x) * levelPositivePart k (u y) := by
  have hξy : ξ y = 0 := by
    by_contra hne
    have hsubset : Metric.ball x₀ (R + r / 2) ⊆ Metric.ball x₀ (R + r) := by
      intro z hz
      change dist z x₀ < R + r
      have hz' : dist z x₀ < R + r / 2 := Metric.mem_ball.mp hz
      linarith
    exact hy (hsubset (hξsupport (Function.mem_support.mpr hne)))
  simpa [hξy] using
    shortJump_positiveLevel_far_pointwise k (u x) (u y) (ξ x)

theorem shortJump_integrand_integrable_of_memHs
    {s lambda Lambda : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) (ρ t : ℝ)
    {f g : Space d → ℝ} (hf : MemHs s f) (hg : MemHs s g) :
    Integrable (energyIntegrand (jumpTruncatedKernel K ρ) t f g) volume := by
  let F : Hs d s := Hs.ofMemHs s f hf
  let G : Hs d s := Hs.ofMemHs s g hg
  have hF : (Hs.toL2 s F : Space d → ℝ) =ᵐ[volume] f :=
    Hs.ofMemHs_ae s f hf
  have hG : (Hs.toL2 s G : Space d → ℝ) =ᵐ[volume] g :=
    Hs.ofMemHs_ae s g hg
  have heq : energyIntegrand (jumpTruncatedKernel K ρ) t
      (Hs.toL2 s F) (Hs.toL2 s G) =ᵐ[volume]
        energyIntegrand (jumpTruncatedKernel K ρ) t f g := by
    filter_upwards [ae_pair_difference_product hF hG] with z hz
    exact congrArg
      (fun a : ℝ => a * (jumpTruncatedKernel K ρ t z.1 z.2).toReal) hz
  exact (jumpTruncated_integrand_integrable hd hK hlambda hLambda ρ t F G).congr heq

private theorem shortJump_cutoff_square_defect_identity
    (J : Kernel d) (t : ℝ) (ξ w : Space d → ℝ)
    (z : Space d × Space d) :
    energyIntegrand J t (fun x => ξ x * w x) (fun x => ξ x * w x) z -
      energyIntegrand J t w (fun x => ξ x ^ 2 * w x) z =
        w z.1 * w z.2 * (ξ z.1 - ξ z.2) ^ 2 * (J t z.1 z.2).toReal := by
  simp only [energyIntegrand]
  ring

/-- The integrated regional positive-level form inequality. The two explicit
`MemHs` inputs are the multiplier regularity needed to make the short-jump
pairings finite. The bounded Lipschitz multiplier theorem supplies them.
Lower ellipticity is used only on
`B_R × B_R`. -/
theorem shortJump_positiveLevel_regional_cutoff_integral
    {s lambda Lambda : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) (x₀ : Space d) {R ρ : ℝ} (hRρ : R ≤ ρ / 2)
    (u : Space d → ℝ) (hu : MemHs s u) (k : ℝ) (hk : 0 ≤ k)
    (ξ : Space d → ℝ)
    (hξw : MemHs s (fun x => ξ x * levelPositivePart k (u x)))
    (hξ2w : MemHs s (fun x => ξ x ^ 2 * levelPositivePart k (u x))) :
    lambda * ∫ z in
        (Metric.ball x₀ R ×ˢ Metric.ball x₀ R),
          (gagliardoDifference s (fun x => ξ x * levelPositivePart k (u x)) z) ^ 2 ≤
      (∫ z in
        (Metric.ball x₀ R ×ˢ Metric.ball x₀ R),
          energyIntegrand (jumpTruncatedKernel K ρ) t u
            (fun x => ξ x ^ 2 * levelPositivePart k (u x)) z) +
      (∫ z in
        (Metric.ball x₀ R ×ˢ Metric.ball x₀ R),
          levelPositivePart k (u z.1) * levelPositivePart k (u z.2) *
            (ξ z.1 - ξ z.2) ^ 2 *
              (jumpTruncatedKernel K ρ t z.1 z.2).toReal) := by
  let N : Set (Space d) := Metric.ball x₀ R
  let w : Space d → ℝ := fun x => levelPositivePart k (u x)
  let q : Space d → ℝ := fun x => ξ x * w x
  let p : Space d → ℝ := fun x => ξ x ^ 2 * w x
  let J : Kernel d := jumpTruncatedKernel K ρ
  let A : Space d × Space d → ℝ := energyIntegrand J t u p
  let Q : Space d × Space d → ℝ := energyIntegrand J t q q
  let E : Space d × Space d → ℝ := fun z =>
    w z.1 * w z.2 * (ξ z.1 - ξ z.2) ^ 2 * (J t z.1 z.2).toReal
  let G : Space d × Space d → ℝ := fun z =>
    (gagliardoDifference s q z) ^ 2
  have hw : MemHs s w := by
    exact hu.levelPositivePart s hk
  have hA : Integrable A volume := by
    exact shortJump_integrand_integrable_of_memHs hd hK hlambda hLambda ρ t hu hξ2w
  have hQ : Integrable Q volume := by
    exact shortJump_integrand_integrable_of_memHs hd hK hlambda hLambda ρ t hξw hξw
  have hB : Integrable (energyIntegrand J t w p) volume := by
    exact shortJump_integrand_integrable_of_memHs hd hK hlambda hLambda ρ t hw hξ2w
  have hE : Integrable E volume := by
    have hdiff : Integrable (fun z => Q z - energyIntegrand J t w p z) volume :=
      hQ.sub hB
    apply hdiff.congr
    filter_upwards [] with z
    dsimp [Q, E, q, w, J, p]
    exact shortJump_cutoff_square_defect_identity (jumpTruncatedKernel K ρ) t ξ
      (fun x => levelPositivePart k (u x)) z
  have hGsq : Integrable G volume := by
    have hG := ((memHs_iff_memLp_gagliardo s q).1 hξw).2
    simpa only [G, Real.norm_eq_abs, sq_abs] using
      hG.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hlocal : lambda * (∫ z in N ×ˢ N, G z) ≤ ∫ z in N ×ˢ N, Q z := by
    have hpoint : ∀ᵐ z ∂(volume : Measure (Space d × Space d)).restrict (N ×ˢ N),
        lambda * G z ≤ Q z := by
      filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.prod
        Metric.isOpen_ball.measurableSet)] with z hz
      have hleft := jumpTruncatedKernel_gagliardo_coercive_on_ball
        hK hlambda hLambda ρ t x₀ hRρ q hz.1 hz.2
      simpa only [G, Q, energyIntegrand, pow_two] using hleft
    simpa only [integral_const_mul] using
      integral_mono_ae (hGsq.const_mul lambda).integrableOn hQ.integrableOn hpoint
  have hregionalPoint : ∀ z, Q z ≤ A z + E z := by
    intro z
    have hscalar := shortJump_positiveLevel_cutoff_pointwise k (u z.1) (u z.2)
      (ξ z.1) (ξ z.2)
    have hJ : 0 ≤ (J t z.1 z.2).toReal := ENNReal.toReal_nonneg
    dsimp [Q, A, E, energyIntegrand, q, p, w, J]
    calc
      _ = ((ξ z.1 * levelPositivePart k (u z.1) -
            ξ z.2 * levelPositivePart k (u z.2)) ^ 2 -
          levelPositivePart k (u z.1) * levelPositivePart k (u z.2) *
            (ξ z.1 - ξ z.2) ^ 2) *
          (jumpTruncatedKernel K ρ t z.1 z.2).toReal +
          (levelPositivePart k (u z.1) * levelPositivePart k (u z.2) *
            (ξ z.1 - ξ z.2) ^ 2) *
          (jumpTruncatedKernel K ρ t z.1 z.2).toReal := by ring
      _ ≤ (u z.1 - u z.2) *
          (ξ z.1 ^ 2 * levelPositivePart k (u z.1) -
            ξ z.2 ^ 2 * levelPositivePart k (u z.2)) *
          (jumpTruncatedKernel K ρ t z.1 z.2).toReal +
          (levelPositivePart k (u z.1) * levelPositivePart k (u z.2) *
            (ξ z.1 - ξ z.2) ^ 2) *
          (jumpTruncatedKernel K ρ t z.1 z.2).toReal :=
        add_le_add (mul_le_mul_of_nonneg_right hscalar hJ) le_rfl
  have hRegional : (∫ z in N ×ˢ N, Q z) ≤
      ∫ z in N ×ˢ N, A z + E z :=
    integral_mono_ae hQ.integrableOn (hA.add hE).integrableOn
      (Filter.Eventually.of_forall hregionalPoint)
  rw [integral_add hA.integrableOn hE.integrableOn] at hRegional
  exact hlocal.trans hRegional

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
