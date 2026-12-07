/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source: Byun2023-main.tex 1750–1830, especially 1810–1826;
DirichletHeatKernelBounds.tex 1122–1179 and 627–647.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenReplacementPhysicalEstimate
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ComparisonHigherHolder
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenHigherHolderScaling
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Interior higher Hölder regularity of the actual frozen replacement.
The correction, its uniform spatial L² budget, and every comparison input
are produced from the original forced weak solution. This retains the
existing construction's global original bound and explicit `2*s < d` scope.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Interior
open scoped Topology ENNReal

/-- The same correction constructed by the physical freezing theorem gives
a homogeneous comparison with a continuous closed-top representative. The
literal construction budget is retained, including its all-time supremum,
full energy and genuine zero initial trace. Constants precede all PDE data.
The small output cylinder uses the rescaling radius `R/2`, hence its effective
comparison radius is `R/8`. No value of the raw original function at `t₀`
is asserted. -/
theorem frozenReplacement_higher_parabolic_holder_closedTop_exists
    {d : ℕ} (hd : 0 < d) {s alpha lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (halpha : 0 ≤ alpha) (halpha2s : alpha < 2 * s)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (gamma : ℝ) (hgamma : 0 < gamma)
    (hgammaMax : gamma < min (2 * s) 1) :
    ∃ Cf TAU RHO Ch : ℝ,
      0 < Cf ∧ 0 < TAU ∧ TAU ≤ (1 / 4 : ℝ) ∧
      0 < RHO ∧ RHO ≤ (1 / 4 : ℝ) ∧ 0 < Ch ∧
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s alpha Lambda (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R M : ℝ),
        t₀ ∈ Ioo (-1 : ℝ) 0 → x₀ ∈ ball (0 : Space d) (1 / 2) →
        0 < R → R ≤ 1 / 8 → 0 ≤ M →
      ∀ (u f : SpaceTime d → ℝ),
        IsWeakSolution s K (Ioo (t₀ - R ^ (2 * s)) t₀)
          (ball x₀ (4 * R)) u f →
        mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀)
          (ball x₀ (4 * R)) f < ∞ →
        (∀ᵐ z ∂volume.restrict
          (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ (Set.univ : Set (Space d))), |u z| ≤ M) →
      let I := Ioo (t₀ - R ^ (2 * s)) t₀
      let Bactual := Cf * (R ^ (2 * alpha) *
          (∫⁻ t in I, fractionalEnergy s (ball x₀ (2 * R))
            (ball x₀ (2 * R)) (fun x => u (t, x))).toReal +
        R ^ ((d : ℝ) - 2 * s + 2 * alpha) *
          (∫ t in I, (modifiedTail s alpha (ball (0 : Space d) 1) R x₀
            (fun z => u z - (⨍ y in ball x₀ R, u (t, y) ∂volume)) t).toReal ^ 2) +
        R ^ ((d : ℝ) + 4 * s) * M ^ 2 +
        R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
          4 * s * invExponent q) * (mixedLpNorm q r I (ball x₀ R) f).toReal ^ 2)
      let D := Ioc (t₀ - (TAU * (1 / 4 : ℝ) ^ (2 * s)) * (R / 2) ^ (2 * s)) t₀ ×ˢ
        ball x₀ ((RHO * (1 / 4 : ℝ)) * (R / 2))
      ∃ w : SpaceTime d → ℝ,
        IsWeakSolution s (frozenKernel K t₀ x₀) I (ball x₀ R)
          (fun z => u z - w z) 0 ∧
        (∀ t x, x ∉ ball x₀ R → w (t, x) = 0) ∧
        (∀ A : Set (Space d), A ⊆ ball x₀ R →
          Tendsto (fun t => eLpNorm (fun x => w (t, x) - (0 : ℝ)) 2
            (volume.restrict A)) (𝓝[>] (t₀ - R ^ (2 * s))) (𝓝 0)) ∧
        (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
        ((⨆ t : ℝ, ⨆ (_ht : t ∈ I),
            (eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R))) ^ 2) +
          ∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) ≤
            ENNReal.ofReal Bactual ∧
        ∃ v : {z : SpaceTime d // z ∈ D} → ℝ,
          Continuous v ∧
          (∀ᵐ z : {z : SpaceTime d // z ∈ D} ∂
            (volume : Measure (SpaceTime d)).comap
              (Subtype.val : {z : SpaceTime d // z ∈ D} → SpaceTime d),
            u z.val - w z.val = v z) ∧
          ∀ z p : {z : SpaceTime d // z ∈ D},
            |v z - v p| ≤ Ch * (M + R ^ (-(d : ℝ) / 2) * Real.sqrt Bactual) *
              ((‖z.val.2 - p.val.2‖ / R) ^ gamma +
                (|z.val.1 - p.val.1| / R ^ (2 * s)) ^ (gamma / (2 * s))) := by
  obtain ⟨Cf, hCf, hPhysical⟩ := frozenReplacement_physical_estimate_exists
    hd hs0 hs1 hds halpha halpha2s hlambda hLambda q r hq hr hgap
  obtain ⟨TAU, RHO, C, hTAU, hTAU1, hRHO, hRHO1, hC, hComparison⟩ :=
    publicWeak_comparison_higher_parabolic_holder_closedTop_exists
      hd hs0 hs1 hds hlambda hLambda gamma hgamma hgammaMax
  let Da : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) + 1
  let Dg : ℝ := (2 : ℝ) ^ gamma +
    ((2 : ℝ) ^ (2 * s)) ^ (gamma / (2 * s)) + 1
  have hDa : 0 < Da := by dsimp [Da]; positivity
  have hDg : 0 < Dg := by dsimp [Dg]; positivity
  refine ⟨Cf, TAU, RHO, C * Da * Dg, hCf, hTAU, hTAU1, hRHO, hRHO1,
    mul_pos (mul_pos hC hDa) hDg, ?_⟩
  intro K hK hHolder t₀ x₀ R M ht₀ hx₀ hR hRsmall hM u f hu hsource huBound I Bactual D
  have hu' : IsWeakSolution s K I (univ ∩ ball x₀ (4 * R)) u f := by
    simpa only [univ_inter, I] using hu
  have hzero : u =ᵐ[volume.restrict (I ×ˢ (ball x₀ (4 * R) \ univ))] 0 := by
    simp only [sdiff_univ, prod_empty, Measure.restrict_empty, Filter.EventuallyEq,
      ae_zero, Filter.eventually_bot]
  obtain ⟨w, hwWeak, hwZero, hwTrace, hwEnergy, hwBudget⟩ :=
    hPhysical K hK hHolder t₀ x₀ R M ht₀ hx₀ hR hRsmall hM univ isOpen_univ u f hu'
      hzero (by simpa only [univ_inter, I] using hsource) huBound
  simp only [univ_inter] at hwWeak hwZero hwTrace hwBudget
  change IsWeakSolution s (frozenKernel K t₀ x₀) I (ball x₀ R)
    (fun z => u z - w z) 0 at hwWeak
  change _ ≤ ENNReal.ofReal Bactual at hwBudget
  have hBnonneg : 0 ≤ Bactual := by
    have hint : 0 ≤ ∫ t in I, (modifiedTail s alpha (ball (0 : Space d) 1) R x₀
        (fun z => u z - (⨍ y in ball x₀ R, u (t, y) ∂volume)) t).toReal ^ 2 :=
      integral_nonneg (fun _ => sq_nonneg _)
    dsimp [Bactual]
    positivity
  have hwL2 := frozenHigher_physical_section_bound w hBnonneg
    (le_self_add.trans hwBudget)
  have huMeas : AEStronglyMeasurable u (volume.restrict (I ×ˢ (univ : Set (Space d)))) :=
    hu.2.2.2.1
  have hwMeas : AEStronglyMeasurable w (volume.restrict (I ×ˢ (univ : Set (Space d)))) := by
    have h := huMeas.sub hwWeak.2.2.2.1
    have heq : (fun z => u z - (u z - w z)) = w := by funext z; ring
    change AEStronglyMeasurable (fun z => u z - (u z - w z))
      (volume.restrict (I ×ˢ (univ : Set (Space d)))) at h
    rwa [heq] at h
  let A : ℝ := R / 2
  have hA : 0 < A := div_pos hR (by norm_num)
  have hAR : A ≤ R := by dsimp [A]; linarith only [hR]
  let J : Set ℝ := Ioo (t₀ - A ^ (2 * s)) t₀
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let T : ℝ ≃ₜ ℝ := timeAffine t₀ A s hA
  let S : Space d ≃ₜ Space d := spatialAffine x₀ A hA O
  let P : SpaceTime d ≃ₜ SpaceTime d := spacetimeAffine t₀ x₀ A s hA O
  let Iunit : Set ℝ := Ioo (-1 : ℝ) 0
  let Dunit : Set (SpaceTime d) :=
    Ioc (-(TAU * (1 / 4 : ℝ) ^ (2 * s))) 0 ×ˢ ball (0 : Space d) (RHO * (1 / 4 : ℝ))
  let U : SpaceTime d → ℝ := fun z => u (P z)
  let W : SpaceTime d → ℝ := fun z => w (P z)
  let L : ℝ := A ^ (-(d : ℝ) / 2) * Real.sqrt Bactual
  have hL : 0 ≤ L := mul_nonneg (Real.rpow_nonneg hA.le _) (Real.sqrt_nonneg _)
  obtain ⟨hJI, hIpre, hBpre, hpreGlobal⟩ :=
    frozenHigher_half_geometry (x₀ := x₀) (t₀ := t₀) hs0 hR
  have hglobalSubset : J ×ˢ (univ : Set (Space d)) ⊆ I ×ˢ univ := prod_mono hJI Subset.rfl
  have huJ := huMeas.mono_measure (Measure.restrict_mono hglobalSubset le_rfl)
  have hwJ := hwMeas.mono_measure (Measure.restrict_mono hglobalSubset le_rfl)
  have hU : AEStronglyMeasurable U (volume.restrict (Iunit ×ˢ (univ : Set (Space d)))) := by
    have h := aestronglyMeasurable_affine_mul s 1 _ u huJ t₀ x₀ A hA O
    change AEStronglyMeasurable (fun z => (1 : ℝ) * u (P z))
      (volume.restrict (P ⁻¹' (J ×ˢ univ))) at h
    have hPre : P ⁻¹' (J ×ˢ (univ : Set (Space d))) = Iunit ×ˢ univ := hpreGlobal
    simpa only [hPre, one_mul, U] using h
  have hUBound : ∀ᵐ z ∂volume.restrict (Iunit ×ˢ (univ : Set (Space d))), |U z| ≤ M := by
    have h := spacetimeAffine_ae_pull t₀ x₀ A s hA O (J ×ˢ univ)
      (ae_mono (Measure.restrict_mono hglobalSubset le_rfl) huBound)
    change ∀ᵐ z ∂volume.restrict (P ⁻¹' (J ×ˢ univ)), |U z| ≤ M at h
    have hPre : P ⁻¹' (J ×ˢ (univ : Set (Space d))) = Iunit ×ˢ univ := hpreGlobal
    rwa [hPre] at h
  obtain ⟨hW, hWZero, hUnitWeak, hKunit, htransUnit, hWL2⟩ :=
    frozenHigher_scaled_correction hd hs0 hR K hK u w
      hJI hIpre hBpre hpreGlobal hwWeak hwJ hwZero hwL2
  -- Fix the whole existential's carrier before choosing its representative.
  have hrep : ∃ v : {z : SpaceTime d // z ∈ Dunit} → ℝ,
      Continuous v ∧
      (∀ᵐ z : {z : SpaceTime d // z ∈ Dunit} ∂(volume : Measure (SpaceTime d)).comap
        (Subtype.val : {z : SpaceTime d // z ∈ Dunit} → SpaceTime d), U z.val - W z.val = v z) ∧
      ∀ z p : {z : SpaceTime d // z ∈ Dunit},
        |v z - v p| ≤ C * (M + L) * (‖z.val.2 - p.val.2‖ ^ gamma +
          |z.val.1 - p.val.1| ^ (gamma / (2 * s))) := by
    exact hComparison hKunit htransUnit U W hU M hM hUBound hW hWZero L hL hWL2 hUnitWeak
  have hLscale : L = (2 : ℝ) ^ ((d : ℝ) / 2) *
      (R ^ (-(d : ℝ) / 2) * Real.sqrt Bactual) :=
    frozenHigher_half_mass_scale d hR
  have hAmp : M + L ≤ Da * (M + R ^ (-(d : ℝ) / 2) * Real.sqrt Bactual) := by
    rw [hLscale]
    have hp : 0 ≤ R ^ (-(d : ℝ) / 2) * Real.sqrt Bactual := by positivity
    have hc : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by positivity
    dsimp [Da]
    nlinarith only [hM, hp, mul_nonneg hc hM]
  refine ⟨w, hwWeak, hwZero, hwTrace, hwEnergy, hwBudget, ?_⟩
  exact frozenHigher_push_representative hR hC (add_nonneg hM hL) hAmp u w hrep

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
