/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.NestedBallCutoffWeightedBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoffSignedGeneric
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalEnergyTailSections

/-! A single spatial cutoff and its energy path give both the weighted balance and global spatial
coercivity. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace Interval

private instance nestedCoercive_normedHs (d : ℕ) (s : ℝ) :
    NormedAddCommGroup (Hs d s) := inferInstance

private instance nestedCoercive_innerHs (d : ℕ) (s : ℝ) :
    InnerProductSpace ℝ (Hs d s) := inferInstance

private instance nestedCoercive_normedHsZero (d : ℕ) (s : ℝ) (E : Set (Space d)) :
    NormedAddCommGroup (HsZero d s E) := inferInstance

private instance nestedCoercive_innerHsZero (d : ℕ) (s : ℝ) (E : Set (Space d)) :
    InnerProductSpace ℝ (HsZero d s E) := inferInstance

private theorem nestedCoercive_memHs_of_ae {d : ℕ} {s : ℝ}
    {v w : Space d → ℝ} (hv : MemHs s v) (hvw : v =ᵐ[volume] w) :
    MemHs s w := by
  refine ⟨hv.1.ae_eq hvw, ?_⟩
  rw [← fractionalEnergy_congr_ae s univ univ hvw]
  exact hv.2

private theorem nestedCoercive_mul_square {a b c : ℝ} (h : b = a * c) :
    a * b = a ^ 2 * c := by
  rw [h]
  ring

private theorem nestedCoercive_cutoff_memHs {d : ℕ} {s : ℝ}
    {eta u : Space d → ℝ} {v : Hs d s} (M : Hs d s →L[ℝ] Hs d s)
    (hM : ∀ v : Hs d s, (Hs.toL2 s (M v) : Space d → ℝ) =ᵐ[volume]
      fun x => eta x * Hs.toL2 s v x)
    (hv : (Hs.toL2 s v : Space d → ℝ) =ᵐ[volume] fun x => eta x * u x) :
    MemHs s (fun x => eta x * u x) ∧ MemHs s (fun x => eta x ^ 2 * u x) :=
  ⟨nestedCoercive_memHs_of_ae (Hs.memHs_rep s v) hv,
    nestedCoercive_memHs_of_ae (Hs.memHs_rep s (M v))
      ((hM v).trans (hv.mono fun _ hx => nestedCoercive_mul_square hx))⟩

private theorem nestedCoercive_ae_spatial_bound
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {a b R rho sigma Cchi : ℝ} (hCchi : 0 ≤ Cchi)
    (x₀ : Space d) (hR : 0 < R) (hhalf : R / 2 ≤ rho) (hrs : rho < sigma) (hsR : sigma ≤ R)
    {Ω E : Set (Space d)} (eta : Space d → ℝ) (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x ∈ Metric.closedBall x₀ rho, eta x = 1)
    (hsupport : tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2))
    (hlip : LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta)
    {lambda Lambda : ℝ} {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) (Ω ∩ Metric.ball x₀ R) u f)
    (hzero : u =ᵐ[volume.restrict (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0)
    (M : Hs d s →L[ℝ] Hs d s)
    (hM : ∀ v : Hs d s, (Hs.toL2 s (M v) : Space d → ℝ) =ᵐ[volume]
      fun x => eta x * Hs.toL2 s v x)
    (W : Lp (HsZero d s E) 2 (volume.restrict (Ioo a b)))
    (hWrep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (Hs.toL2 s (W t : Hs d s) : Space d → ℝ) =ᵐ[volume] fun x => eta x * u (t, x)) :
    let I := Ioo a b
    let Cnear := (Cchi ^ 2 + 1) * ((d : ℝ) *
      (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) *
        ((2 - 2 * s)⁻¹ + (2 * s)⁻¹))
    ∀ᵐ t ∂volume.restrict I,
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
        (fractionalEnergy s Set.univ Set.univ
          (fun x => eta x * u (t, x))).toReal -
        Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
          (∫ x : Space d in Metric.ball x₀ sigma,
            (u (t, x)) ^ 2) -
        Lambda * (2 * sigma / (sigma - rho)) ^
            ((d : ℝ) + 2 * s) *
          (∫ x : Space d in Metric.ball x₀ sigma,
            |u (t, x)|) *
          ((R / 2) ^ (-2 * s) *
            (tail s (R / 2) x₀ u t).toReal) := by
  intro I Cnear
  let N := Metric.ball x₀ sigma
  let D := Ω ∩ Metric.ball x₀ R
  have hNsubR : N ⊆ Metric.ball x₀ R := Metric.ball_subset_ball hsR
  have hzeroN : u =ᵐ[volume.restrict (I ×ˢ (N \ D))] 0 :=
    ae_restrict_of_ae_restrict_of_subset (Set.prod_mono_right
      (show N \ D ⊆ Metric.ball x₀ R \ Ω from fun _ hx =>
        ⟨hNsubR hx.1, fun hxΩ => hx.2 ⟨hxΩ, hNsubR hx.1⟩⟩)) hzero
  have hdata := publicWeak_localZero_regionalData hd hs0 a b K D N u f hu
    Metric.isOpen_ball.measurableSet hzeroN
  have hsections := localEnergy_tail_ae s I N N u hu.2.2.2.1 hdata.1 hdata.2.1
    hu.2.2.2.2.2.2.2.2.1
  filter_upwards [hWrep, hdata.2.2, hsections] with t hWt hlocal hsection
  obtain ⟨hetaHs, heta2Hs⟩ := nestedCoercive_cutoff_memHs M hM hWt
  have hordinary : tail s (R / 2) x₀ u t < ∞ :=
    tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 hsection.2.2.2 x₀ (R / 2) (half_pos hR)
  exact nestedBallCutoff_signed_energy_identity_global_lower_bound
    hd hs0 hs1 Cchi hCchi x₀ R rho sigma hR hhalf hrs hsR
    eta hrange hone hsupport hlip hlambda hLambda hK t u hlocal
    hsection.1.aemeasurable.restrict hsection.2.2.2 hordinary hetaHs heta2Hs

/-- Definitional normalization of the checked weighted constructor. -/
private theorem nestedCoercive_weighted_base
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ Cchi : ℝ, 0 < Cchi ∧
      ∀ (x₀ : Space d) (R rho sigma : ℝ), 0 < R →
        R / 2 ≤ rho → rho < sigma → sigma ≤ R →
        ∃ eta : Space d → ℝ,
          ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
          (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
          (∀ x ∈ Metric.closedBall x₀ rho, eta x = 1) ∧
          HasCompactSupport eta ∧
          tsupport eta ⊆ Metric.ball x₀ ((rho + ((rho + 3 * sigma) / 4)) / 2) ∧
          tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2) ∧
          LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
        ∃ M : Hs d s →L[ℝ] Hs d s,
          (∀ v : Hs d s,
            (Hs.toL2 s (M v) : Space d → ℝ) =ᵐ[volume]
              (fun x => eta x * Hs.toL2 s v x)) ∧
        ∀ (a b : ℝ), a < b → ∀ (Ω : Set (Space d)), IsOpen Ω →
          ∀ (lambda Lambda : ℝ) (K : Kernel d),
            IsEllipticKernel s lambda Lambda K →
            0 < lambda → lambda ≤ Lambda →
          ∀ (u f : SpaceTime d → ℝ),
            IsWeakSolution s K (Ioo a b) (Ω ∩ Metric.ball x₀ R) u f →
            u =ᵐ[volume.restrict
              (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0 →
            MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
              (volume.restrict (Ioo a b)) →
            mixedLpNorm q r (Ioo a b) (Ω ∩ Metric.ball x₀ R) f < ∞ →
            ∃ (M_E : HsZero d s (Ω ∩ Metric.ball x₀ ((rho + 3 * sigma) / 4)) →L[ℝ] HsZero d s
              (Ω ∩ Metric.ball x₀ ((rho + 3 * sigma) / 4)))
              (W : Lp (HsZero d s (Ω ∩ Metric.ball x₀ ((rho + 3 * sigma) / 4))) 2 (volume.restrict
                (Ioo a b)))
              (U : ParabolicEnergy d s (Ω ∩ Metric.ball x₀ ((rho + 3 * sigma) / 4)) (Ioo a b))
              (h : ℝ → Lp ℝ 2 (volume.restrict (Ω ∩ Metric.ball x₀ ((rho + 3 * sigma) / 4)))),
              (∀ v : HsZero d s (Ω ∩ Metric.ball x₀ ((rho + 3 * sigma) / 4)), (M_E v : Hs d s) =
                M (v : Hs d s)) ∧
              (∀ v : HsZero d s (Ω ∩ Metric.ball x₀ ((rho + 3 * sigma) / 4)),
                (Hs.toL2 s (M_E v : Hs d s) : Space d → ℝ) =ᵐ[volume]
                  (fun x => eta x * Hs.toL2 s (v : Hs d s) x)) ∧
              (∀ᵐ t ∂volume.restrict (Ioo a b),
                (Hs.toL2 s ((W : ℝ → HsZero d s (Ω ∩ Metric.ball x₀ ((rho + 3 * sigma) / 4))) t :
                  Hs d s) : Space d → ℝ)
                  =ᵐ[volume] (fun x => eta x * u (t, x))) ∧
              U.val.1 = W ∧
              ParabolicEnergy.Represents U (fun z => eta z.2 * u z) ∧
              ContinuousOn h (Icc a b) ∧
              (h =ᵐ[volume.restrict (Ioo a b)]
                (fun t => HsZero.toL2Domain s (Ω ∩ Metric.ball x₀ ((rho + 3 * sigma) / 4))
                  ((W : ℝ → HsZero d s (Ω ∩ Metric.ball x₀ ((rho + 3 * sigma) / 4))) t))) ∧
              Integrable (fun z => f z * eta z.2 ^ 2 * u z)
                (volume.restrict ((Ioo a b) ×ˢ (Ω ∩ Metric.ball x₀ ((rho + 3 * sigma) / 4)))) ∧
              AbsolutelyContinuousOnInterval (fun t => (1 / 2 : ℝ) * ‖h t‖ ^ 2) a b ∧
              (∀ᵐ t ∂volume.restrict (Ioo a b),
                Integrable (energyIntegrand K t (fun x => u (t, x))
                  (fun x => eta x ^ 2 * u (t, x))) volume) ∧
              Integrable (fun t => energyForm K t (fun x => u (t, x))
                (fun x => eta x ^ 2 * u (t, x))) (volume.restrict (Ioo a b)) ∧
              ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
                ∀ (chi : ℝ → ℝ), ContDiff ℝ 1 chi →
                IntervalIntegrable
                  (fun t => deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) volume c e ∧
                IntervalIntegrable (fun t => chi t * energyForm K t
                  (fun x => u (t, x)) (fun x => eta x ^ 2 * u (t, x))) volume c e ∧
                Integrable (fun z : SpaceTime d => chi z.1 * f z * eta z.2 ^ 2 * u z)
                  (volume.restrict (Ioo c e ×ˢ (Ω ∩ Metric.ball x₀ ((rho + 3 * sigma) / 4)))) ∧
                chi e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) -
                    chi c * ((1 / 2 : ℝ) * ‖h c‖ ^ 2) +
                    (∫ t in c..e, chi t * energyForm K t
                      (fun x => u (t, x)) (fun x => eta x ^ 2 * u (t, x))) =
                  (∫ t in c..e, deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) +
                    ∫ z in Ioo c e ×ˢ (Ω ∩ Metric.ball x₀ ((rho + 3 * sigma) / 4)), chi z.1 *
                      f z * eta z.2 ^ 2 * u z := by
  exact publicWeak_nestedBallCutoff_weighted_balance_exists hd hs0 hs1 hds q r hq hr hgap

/-- Construct a single nested cutoff before time, domain, kernel and data.
Its natural public solution has both the physical weighted balance on every
ordered subinterval with every C¹ weight, and a common a.e. spatial signed
identity, near/far control and full global eta*u coercivity. Both product Hs
classes are proved from the actual path and its ambient multiplier. The
continuous trace is the constructed eta*u trace. -/
theorem publicWeak_nestedBallCutoff_coercive_balance_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ Cchi : ℝ, 0 < Cchi ∧
      ∃ Cnear : ℝ, 0 < Cnear ∧
        Cnear = (Cchi ^ 2 + 1) *
          ((d : ℝ) * (volume : Measure (Space d)).real
            (Metric.ball (0 : Space d) 1) *
              ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)) ∧
      ∀ (x₀ : Space d) (R rho sigma : ℝ), 0 < R →
        R / 2 ≤ rho → rho < sigma → sigma ≤ R →
        let theta := (rho + 3 * sigma) / 4
        ∃ eta : Space d → ℝ,
          ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
          (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
          (∀ x ∈ Metric.closedBall x₀ rho, eta x = 1) ∧
          HasCompactSupport eta ∧
          tsupport eta ⊆ Metric.ball x₀ ((rho + theta) / 2) ∧
          tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2) ∧
          LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
        ∃ M : Hs d s →L[ℝ] Hs d s,
          (∀ v : Hs d s,
            (Hs.toL2 s (M v) : Space d → ℝ) =ᵐ[volume]
              (fun x => eta x * Hs.toL2 s v x)) ∧
        ∀ (a b : ℝ), a < b → ∀ (Ω : Set (Space d)), IsOpen Ω →
          ∀ (lambda Lambda : ℝ) (K : Kernel d),
            IsEllipticKernel s lambda Lambda K →
            0 < lambda → lambda ≤ Lambda →
          ∀ (u f : SpaceTime d → ℝ),
            IsWeakSolution s K (Ioo a b) (Ω ∩ Metric.ball x₀ R) u f →
            u =ᵐ[volume.restrict
              (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0 →
            MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
              (volume.restrict (Ioo a b)) →
            mixedLpNorm q r (Ioo a b) (Ω ∩ Metric.ball x₀ R) f < ∞ →
            let I := Ioo a b
            let E := Ω ∩ Metric.ball x₀ theta
            letI : NormedAddCommGroup (HsZero d s E) := inferInstance
            letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
            ∃ (M_E : HsZero d s E →L[ℝ] HsZero d s E)
              (W : Lp (HsZero d s E) 2 (volume.restrict I))
              (U : ParabolicEnergy d s E I)
              (h : ℝ → Lp ℝ 2 (volume.restrict E)),
              (∀ v : HsZero d s E, (M_E v : Hs d s) = M (v : Hs d s)) ∧
              (∀ v : HsZero d s E,
                (Hs.toL2 s (M_E v : Hs d s) : Space d → ℝ) =ᵐ[volume]
                  (fun x => eta x * Hs.toL2 s (v : Hs d s) x)) ∧
              (∀ᵐ t ∂volume.restrict I,
                (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s) : Space d → ℝ)
                  =ᵐ[volume] (fun x => eta x * u (t, x))) ∧
              U.val.1 = W ∧
              ParabolicEnergy.Represents U (fun z => eta z.2 * u z) ∧
              ContinuousOn h (Icc a b) ∧
              (h =ᵐ[volume.restrict I]
                (fun t => HsZero.toL2Domain s E ((W : ℝ → HsZero d s E) t))) ∧
              Integrable (fun z => f z * eta z.2 ^ 2 * u z)
                (volume.restrict (I ×ˢ E)) ∧
              AbsolutelyContinuousOnInterval (fun t => (1 / 2 : ℝ) * ‖h t‖ ^ 2) a b ∧
              (∀ᵐ t ∂volume.restrict I,
                Integrable (energyIntegrand K t (fun x => u (t, x))
                  (fun x => eta x ^ 2 * u (t, x))) volume) ∧
              Integrable (fun t => energyForm K t (fun x => u (t, x))
                (fun x => eta x ^ 2 * u (t, x))) (volume.restrict I) ∧
              (∀ᵐ t ∂volume.restrict I,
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
                    (fractionalEnergy s Set.univ Set.univ
                      (fun x => eta x * u (t, x))).toReal -
                    Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
                      (∫ x : Space d in Metric.ball x₀ sigma,
                        (u (t, x)) ^ 2) -
                    Lambda * (2 * sigma / (sigma - rho)) ^
                        ((d : ℝ) + 2 * s) *
                      (∫ x : Space d in Metric.ball x₀ sigma,
                        |u (t, x)|) *
                      ((R / 2) ^ (-2 * s) *
                        (tail s (R / 2) x₀ u t).toReal)) ∧
              ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
                ∀ (chi : ℝ → ℝ), ContDiff ℝ 1 chi →
                IntervalIntegrable
                  (fun t => deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) volume c e ∧
                IntervalIntegrable (fun t => chi t * energyForm K t
                  (fun x => u (t, x)) (fun x => eta x ^ 2 * u (t, x))) volume c e ∧
                Integrable (fun z : SpaceTime d => chi z.1 * f z * eta z.2 ^ 2 * u z)
                  (volume.restrict (Ioo c e ×ˢ E)) ∧
                chi e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) -
                    chi c * ((1 / 2 : ℝ) * ‖h c‖ ^ 2) +
                    (∫ t in c..e, chi t * energyForm K t
                      (fun x => u (t, x)) (fun x => eta x ^ 2 * u (t, x))) =
                  (∫ t in c..e, deriv chi t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) +
                    ∫ z in Ioo c e ×ˢ E, chi z.1 * f z * eta z.2 ^ 2 * u z := by
  obtain ⟨Cchi, hCchi, hCspec⟩ := nestedCoercive_weighted_base
    hd hs0 hs1 hds q r hq hr hgap
  let Cnear : ℝ := (Cchi ^ 2 + 1) *
    ((d : ℝ) * (volume : Measure (Space d)).real
      (Metric.ball (0 : Space d) 1) *
        ((2 - 2 * s)⁻¹ + (2 * s)⁻¹))
  have hCnear : 0 < Cnear := by
    have hV := unit_ball_volume_real_pos hd
    have hExp : 0 < 2 - 2 * s := by linarith
    dsimp only [Cnear]
    positivity
  refine ⟨Cchi, hCchi, Cnear, hCnear, rfl, ?_⟩
  intro x₀ R rho sigma hR hhalf hrs hsR theta
  obtain ⟨eta, hsmooth, hrange, hone, hcompact, hsupportTheta, hsupport, hlip, M, hM, hpaths⟩ :=
    hCspec x₀ R rho sigma hR hhalf hrs hsR
  refine ⟨eta, hsmooth, hrange, hone, hcompact, hsupportTheta, hsupport, hlip, M, hM, ?_⟩
  intro a b hab Ω hΩ lambda Lambda K hK hlambda hLambda u f hu hzero hTail2 hN
  let I : Set ℝ := Ioo a b
  let E : Set (Space d) := Ω ∩ Metric.ball x₀ theta
  obtain ⟨M_E, W, U, h, hp⟩ := hpaths a b hab Ω hΩ lambda Lambda K hK hlambda hLambda
    u f hu hzero hTail2 hN
  have hWrep : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s) : Space d → ℝ)
        =ᵐ[volume] (fun x => eta x * u (t, x)) := hp.2.2.1
  have hspatial := nestedCoercive_ae_spatial_bound hd hs0 hs1 hCchi.le
    x₀ hR hhalf hrs hsR eta hrange hone hsupport hlip hK hlambda hLambda hu hzero M hM W hWrep
  refine ⟨M_E, W, U, h, hp.1, hp.2.1, hWrep, hp.2.2.2.1,
    hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1,
    hspatial, hp.2.2.2.2.2.2.2.2.2.2.2⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
