/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoffEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoffNearGeneric
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoffSignedGeneric
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoffFarBounds
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.CutoffCommutatorIdentity

/-! The actual nested cutoff gives a signed two-radius spatial energy identity,
with near and far errors evaluated using that same cutoff. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

private theorem nestedBallCutoff_memHs_congr_ae {s : ℝ}
    {v w : Space d → ℝ} (hv : MemHs s v)
    (hvw : v =ᵐ[(volume : Measure (Space d))] w) : MemHs s w := by
  refine ⟨hv.1.ae_eq hvw, ?_⟩
  rw [← fractionalEnergy_congr_ae s Set.univ Set.univ hvw]
  exact hv.2

/-- On a ball where the cutoff is one, the regional squared difference is
bounded by the full cutoff energy. -/
theorem integral_gagliardo_sq_ball_le_cutoff_energy
    {s : ℝ} (x₀ : Space d) (rho : ℝ) (eta uₜ : Space d → ℝ)
    (hone : ∀ x ∈ Metric.closedBall x₀ rho, eta x = 1)
    (hηuHs : MemHs s (fun x => eta x * uₜ x)) :
    (∫ z in Metric.ball x₀ rho ×ˢ Metric.ball x₀ rho, (gagliardoDifference s uₜ z) ^ 2) ≤
      (fractionalEnergy s Set.univ Set.univ (fun x => eta x * uₜ x)).toReal := by
  let Bρ : Set (Space d) := Metric.ball x₀ rho
  let f : Space d → ℝ := fun x => eta x * uₜ x
  have hGsq : Integrable (fun z => (gagliardoDifference s f z) ^ 2) volume := by
    have hG := ((memHs_iff_memLp_gagliardo s f).1 hηuHs).2
    simpa only [Real.norm_eq_abs, sq_abs] using
      hG.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hP : MeasurableSet (Bρ ×ˢ Bρ) :=
    Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet
  have hinnerEq :
      (∫ z in Bρ ×ˢ Bρ, (gagliardoDifference s uₜ z) ^ 2) =
        ∫ z in Bρ ×ˢ Bρ, (gagliardoDifference s f z) ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hP] with z hz
    have hx : eta z.1 = 1 := hone _ (Metric.mem_closedBall.mpr hz.1.le)
    have hy : eta z.2 = 1 := hone _ (Metric.mem_closedBall.mpr hz.2.le)
    simp only [gagliardoDifference, f, hx, hy, one_mul]
  have hinnerLe :
      (∫ z in Bρ ×ˢ Bρ, (gagliardoDifference s uₜ z) ^ 2) ≤
        (fractionalEnergy s Set.univ Set.univ f).toReal := by
    rw [hinnerEq, fractionalEnergy_toReal_eq_integral_gagliardo_sq s f hGsq]
    exact setIntegral_le_integral hGsq (ae_of_all _ (fun _ => sq_nonneg _))
  exact hinnerLe

/-- Choose the actual nested cutoff before the kernel and original data. For
arbitrary ordered radii, its signed spatial identity has the exact `1/2`
near normalization and the original ordinary `R/2` tail in the far bound.
The final lower bound controls the original regional Gagliardo energy on the
inner ball. -/
theorem exists_nested_ball_cutoff_signed_energy_identity
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ Cchi : ℝ, 0 < Cchi ∧
      ∃ Cnear : ℝ, 0 < Cnear ∧
        Cnear = (Cchi ^ 2 + 1) *
          ((d : ℝ) * (volume : Measure (Space d)).real
            (Metric.ball (0 : Space d) 1) *
              ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)) ∧
        ∀ (x₀ : Space d) (R rho sigma : ℝ),
          0 < R → R / 2 ≤ rho → rho < sigma → sigma ≤ R →
          ∃ eta : Space d → ℝ,
            ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
            (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
            (∀ x ∈ Metric.closedBall x₀ rho, eta x = 1) ∧
            HasCompactSupport eta ∧
            tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2) ∧
            LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
            ∀ {lambda Lambda : ℝ} {K : Kernel d},
              0 < lambda → lambda ≤ Lambda →
              IsEllipticKernel s lambda Lambda K →
              ∀ (t : ℝ) (u : SpaceTime d → ℝ),
                MemLocalEnergy s (Metric.ball x₀ sigma) (Metric.ball x₀ sigma)
                  (fun x => u (t, x)) →
                AEMeasurable (fun y : Space d => u (t, y))
                  ((volume : Measure (Space d)).restrict
                    (Metric.ball x₀ sigma)ᶜ) →
                weightedTailNorm s (fun y : Space d => u (t, y)) < ∞ →
                tail s (R / 2) x₀ u t < ∞ →
                MemHs s (fun x => eta x * u (t, x)) ∧
                MemHs s (fun x => eta x ^ 2 * u (t, x)) ∧
                Integrable
                  (energyIntegrand K t
                    (fun x => eta x * u (t, x))
                    (fun x => eta x * u (t, x))) volume ∧
                Integrable
                  (energyIntegrand K t (fun x => u (t, x))
                    (fun x => eta x ^ 2 * u (t, x))) volume ∧
                IntegrableOn
                  (fun z : Space d × Space d =>
                    u (t, z.1) * u (t, z.2) * (eta z.1 - eta z.2) ^ 2 *
                      (K t z.1 z.2).toReal)
                  (Metric.ball x₀ sigma ×ˢ Metric.ball x₀ sigma) volume ∧
                IntegrableOn
                  (fun z : Space d × Space d =>
                    eta z.1 ^ 2 * u (t, z.1) * u (t, z.2) *
                      (K t z.1 z.2).toReal)
                  (Metric.ball x₀ sigma ×ˢ (Metric.ball x₀ sigma)ᶜ) volume ∧
                energyForm K t (fun x => u (t, x))
                    (fun x => eta x ^ 2 * u (t, x)) =
                  energyForm K t (fun x => eta x * u (t, x))
                      (fun x => eta x * u (t, x)) -
                    (1 / 2 : ℝ) *
                      (∫ z : Space d × Space d in
                        Metric.ball x₀ sigma ×ˢ Metric.ball x₀ sigma,
                        u (t, z.1) * u (t, z.2) *
                          (eta z.1 - eta z.2) ^ 2 *
                            (K t z.1 z.2).toReal) -
                    (∫ z : Space d × Space d in
                      Metric.ball x₀ sigma ×ˢ (Metric.ball x₀ sigma)ᶜ,
                      eta z.1 ^ 2 * u (t, z.1) * u (t, z.2) *
                        (K t z.1 z.2).toReal) ∧
                |(1 / 2 : ℝ) *
                    (∫ z : Space d × Space d in
                      Metric.ball x₀ sigma ×ˢ Metric.ball x₀ sigma,
                      u (t, z.1) * u (t, z.2) *
                        (eta z.1 - eta z.2) ^ 2 *
                          (K t z.1 z.2).toReal)| ≤
                  Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
                    (∫ x : Space d in Metric.ball x₀ sigma,
                      (u (t, x)) ^ 2) ∧
                (∫ z : Space d × Space d in
                    Metric.ball x₀ sigma ×ˢ (Metric.ball x₀ sigma)ᶜ,
                  |eta z.1 ^ 2 * u (t, z.1) * u (t, z.2) *
                    (K t z.1 z.2).toReal|) ≤
                  Lambda * (2 * sigma / (sigma - rho)) ^
                      ((d : ℝ) + 2 * s) *
                    (∫ x : Space d in Metric.ball x₀ sigma,
                      |u (t, x)|) *
                    ((R / 2) ^ (-2 * s) *
                      (tail s (R / 2) x₀ u t).toReal) ∧
                energyForm K t (fun x => u (t, x))
                    (fun x => eta x ^ 2 * u (t, x)) ≥
                  (lambda / 2) *
                    (∫ z : Space d × Space d in
                      Metric.ball x₀ rho ×ˢ Metric.ball x₀ rho,
                      (gagliardoDifference s
                        (fun x => u (t, x)) z) ^ 2) -
                    Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
                      (∫ x : Space d in Metric.ball x₀ sigma,
                        (u (t, x)) ^ 2) -
                    Lambda * (2 * sigma / (sigma - rho)) ^
                        ((d : ℝ) + 2 * s) *
                      (∫ x : Space d in Metric.ball x₀ sigma,
                        |u (t, x)|) *
                      ((R / 2) ^ (-2 * s) *
                        (tail s (R / 2) x₀ u t).toReal) := by
  obtain ⟨Cchi, hCchi, _, _, hgeometry⟩ :=
    exists_nested_ball_cutoff_regional_energy_bound hd hs0 hs1
  let Cnear : ℝ := (Cchi ^ 2 + 1) *
    ((d : ℝ) * (volume : Measure (Space d)).real
      (Metric.ball (0 : Space d) 1) *
        ((2 - 2 * s)⁻¹ + (2 * s)⁻¹))
  have hA : 0 < (d : ℝ) * (volume : Measure (Space d)).real
      (Metric.ball (0 : Space d) 1) *
        ((2 - 2 * s)⁻¹ + (2 * s)⁻¹) := by
    exact mul_pos
      (mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd))
      (add_pos (inv_pos.mpr (by linarith)) (inv_pos.mpr (by linarith)))
  have hCnear : 0 < Cnear := by
    dsimp [Cnear]
    exact mul_pos (by positivity) hA
  have hCnearEq : Cnear = (Cchi ^ 2 + 1) *
      ((d : ℝ) * (volume : Measure (Space d)).real
        (Metric.ball (0 : Space d) 1) *
          ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)) := rfl
  refine ⟨Cchi, hCchi, Cnear, hCnear, hCnearEq, ?_⟩
  intro x₀ R rho sigma hR hRrho hrhosigma hSigmaR
  have hrho : 0 ≤ rho := by nlinarith only [hR, hRrho]
  obtain ⟨eta, heta, hrange, hone, hcompact, houter, hlip, henergy⟩ :=
    hgeometry x₀ rho sigma hrho hrhosigma
  refine ⟨eta, heta, hrange, hone, hcompact, houter, hlip, ?_⟩
  intro lambda Lambda K hlambda hLambda hK t u hu hext hweighted htail
  let N : Set (Space d) := Metric.ball x₀ sigma
  let uₜ : Space d → ℝ := fun x => u (t, x)
  let f : Space d → ℝ := fun x => eta x * uₜ x
  let gNested : Space d → ℝ := fun x => eta x * (eta x * uₜ x)
  let g : Space d → ℝ := fun x => eta x ^ 2 * uₜ x
  have hηuHs : MemHs s f := (henergy uₜ hu).1
  have hηuLocal : MemLocalEnergy s N N f := by
    refine ⟨(hηuHs.1.aestronglyMeasurable.aemeasurable.mono_measure
      Measure.restrict_le_self),
      hηuHs.1.mono_measure Measure.restrict_le_self, ?_⟩
    exact (fractionalEnergy_mono s f (Set.subset_univ N)
      (Set.subset_univ N)).trans_lt hηuHs.2
  have hηηuHs₀ : MemHs s gNested :=
    (henergy f hηuLocal).1
  have hEta2Eq : gNested =ᵐ[(volume : Measure (Space d))] g := by
    filter_upwards [] with x
    dsimp [gNested, g]
    ring
  have hη2Hs : MemHs s g :=
    nestedBallCutoff_memHs_congr_ae hηηuHs₀ hEta2Eq
  obtain ⟨hf, hg, hcut, hraw, hnear, hfar, hid, hnearBound, hfarBound, hglobal⟩ :=
    nestedBallCutoff_signed_energy_identity_global_lower_bound hd hs0 hs1 Cchi hCchi.le
      x₀ R rho sigma hR hRrho hrhosigma hSigmaR eta hrange hone houter hlip
      hlambda hLambda hK t u hu hext hweighted htail hηuHs hη2Hs
  refine ⟨hf, hg, hcut, hraw, hnear, hfar, hid, hnearBound, hfarBound, ?_⟩
  have hinnerLe := integral_gagliardo_sq_ball_le_cutoff_energy x₀ rho eta uₜ hone hηuHs
  have hscaled := mul_le_mul_of_nonneg_left hinnerLe (by positivity : 0 ≤ lambda / 2)
  exact (sub_le_sub_right (sub_le_sub_right hscaled _) _).trans hglobal

end MathLeanDirichletHeatKernelBounds.Internal.Variational
