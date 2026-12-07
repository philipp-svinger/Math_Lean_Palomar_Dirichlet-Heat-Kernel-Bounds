/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source: Byun2023-main.tex 1750–1830, especially 1810–1826;
DirichletHeatKernelBounds.tex 1122–1179 and 627–647.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.NaturalFrozenReplacementPhysicalEstimate
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NaturalComparisonHigherHolder
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.LocalOrdinaryTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenHigherHolderScaling
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Interior higher Hölder regularity of the actual frozen replacement.
The correction, its uniform spatial L² budget, and every comparison input
are produced from the original forced weak solution, its local B1 bound,
and its original extended infinity-tail. The explicit `2*s < d` scope remains.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Interior
open scoped Topology ENNReal

private theorem naturalFrozenHigher_scaled_tail
    {d : ℕ} (hd : 0 < d) {s t₀ R M : ℝ} {x₀ : Space d}
    (hs0 : 0 < s) (hR : 0 < R) (hRsmall : R ≤ 1 / 8) (hM : 0 ≤ M)
    (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 2)) (u : SpaceTime d → ℝ) :
    let A := R / 2
    let hA : 0 < A := div_pos hR (by norm_num)
    let I := Ioo (t₀ - R ^ (2 * s)) t₀
    let J := Ioo (t₀ - A ^ (2 * s)) t₀
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    let T := timeAffine t₀ A s hA
    let P := spacetimeAffine t₀ x₀ A s hA O
    let Iunit := Ioo (-1 : ℝ) 0
    let U := fun z : SpaceTime d => u (P z)
    let Soriginal := tailTimeNorm ∞ I s 1 (0 : Space d) u
    let Crad := (d : ℝ) * (volume : Measure (Space d)).real (ball (0 : Space d) 1) / (2 * s)
    let Ktail := (2 : ℝ) ^ ((d : ℝ) + 2 * s)
    let H := Crad * M + Ktail * Soriginal.toReal
    let Sscaled := tailTimeNorm ∞ Iunit s 1 (0 : Space d) U
    J ⊆ I → T ⁻¹' J = Iunit →
    AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
    AEStronglyMeasurable U (volume.restrict (Iunit ×ˢ univ)) →
    (∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
    Soriginal < ∞ → Sscaled < ∞ ∧ Sscaled.toReal ≤ H := by
  intro A hA I J O T P Iunit U Soriginal Crad Ktail H Sscaled hJI hIpre
    huMeas hU huBound huTail
  let S := spatialAffine x₀ A hA O
  have hcenter : S (0 : Space d) = x₀ := by simp [S, spatialAffine_apply]
  have hAR : A ≤ R := by dsimp [A]; linarith only [hR]
  have hCrad : 0 ≤ Crad := (tail_radial_coefficient_pos hd hs0).le
  have hKtail : 0 ≤ Ktail := Real.rpow_nonneg (by norm_num) _
  have huJ : AEStronglyMeasurable u (volume.restrict (J ×ˢ univ)) :=
    huMeas.mono_measure (Measure.restrict_mono (prod_mono hJI Subset.rfl) le_rfl)
  -- Control the original physical tail before changing spatial representatives.
  have hSoriginal : 0 ≤ Soriginal.toReal := ENNReal.toReal_nonneg
  have hH : 0 ≤ H := add_nonneg (mul_nonneg hCrad hM)
    (mul_nonneg hKtail hSoriginal)
  have hAone : A ≤ 1 := by linarith only [hAR, hRsmall]
  have hPhysicalTail : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      tail s A x₀ u t ≤ ENNReal.ofReal H :=
    (local_ordinaryTail_time_bound_memLp_two_of_original_infinityTail hd hs0
      (t₀ - R ^ (2 * s)) t₀ x₀ hx₀ A hA hAone M hM u huMeas huBound huTail).1
  -- Spatial scaling is exact for a measurable model. Its AE slice identities
  -- are pulled through the actual affine maps, so the resulting bound is on U.
  let uModel : SpaceTime d → ℝ := huJ.mk u
  have huModel : Measurable uModel := huJ.measurable_mk
  have huSlices : ∀ᵐ t ∂(volume : Measure ℝ).restrict J,
      (fun x : Space d => u (t, x)) =ᵐ[volume] (fun x => uModel (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict huJ.ae_eq_mk
  have hTailSlices : ∀ᵐ t ∂(volume : Measure ℝ).restrict J,
      ((fun x : Space d => u (t, x)) =ᵐ[volume] (fun x => uModel (t, x))) ∧
      tail s A x₀ u t ≤ ENNReal.ofReal H := by
    filter_upwards [huSlices,
      ae_mono (Measure.restrict_mono hJI le_rfl) hPhysicalTail] with t ht hb
    exact ⟨ht, hb⟩
  have hTailPull := timeAffine_ae_pull t₀ A s hA J hTailSlices
  rw [hIpre] at hTailPull
  have hScaledTail : ∀ᵐ t ∂(volume : Measure ℝ).restrict Iunit,
      tail s 1 (0 : Space d) U t ≤ ENNReal.ofReal H := by
    filter_upwards [hTailPull] with t ht
    have hslice : (fun x => u (T t, x)) =ᵐ[volume.restrict (univ : Set (Space d))]
        (fun x => uModel (T t, x)) := by
      simpa only [Measure.restrict_univ] using ht.1
    have hpull := spatialAffine_ae_pull x₀ A hA O univ hslice
    simp only [preimage_univ, Measure.restrict_univ] at hpull
    have heq : tail s 1 (0 : Space d) U t =
        tail s 1 (0 : Space d) (fun z => uModel (P z)) t :=
      tail_congr_ae s 1 (0 : Space d) t hpull
    have hscale := tail_spatialAffine hd s hs0 uModel huModel
      t₀ x₀ A hA O t (0 : Space d) 1 (by norm_num)
    change tail s 1 (0 : Space d) (fun z => uModel (P z)) t =
      tail s (A * 1) (S 0) uModel (T t) at hscale
    rw [mul_one, hcenter] at hscale
    calc
      _ = tail s 1 (0 : Space d) (fun z => uModel (P z)) t := heq
      _ = tail s A x₀ uModel (T t) := hscale
      _ = tail s A x₀ u (T t) := (tail_congr_ae s A x₀ (T t) ht.1).symm
      _ ≤ ENNReal.ofReal H := ht.2
  have hSscaledBound : Sscaled ≤ ENNReal.ofReal H :=
    ordinaryTailTimeNorm_top_le_of_ae_bound Iunit s 1 (0 : Space d) U hU H hH hScaledTail
  have hSscaledFinite : Sscaled < ∞ := hSscaledBound.trans_lt ENNReal.ofReal_lt_top
  have hSscaledReal : Sscaled.toReal ≤ H := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hSscaledBound
    simpa only [ENNReal.toReal_ofReal hH] using h
  exact ⟨hSscaledFinite, hSscaledReal⟩

/-- The same correction constructed by the physical freezing theorem gives
a homogeneous comparison with a continuous closed-top representative. The
literal construction budget is retained, including its all-time supremum,
full energy and genuine zero initial trace. Constants precede all PDE data.
The small output cylinder uses the rescaling radius `R/2`, hence its effective
comparison radius is `R/8`. No value of the raw original function at `t₀`
is asserted. -/
theorem frozenReplacement_higher_parabolic_holder_closedTop_exists_of_tail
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
          (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
        tailTimeNorm ∞ (Ioo (t₀ - R ^ (2 * s)) t₀) s 1 (0 : Space d) u < ∞ →
      let I := Ioo (t₀ - R ^ (2 * s)) t₀
      let Soriginal := tailTimeNorm ∞ I s 1 (0 : Space d) u
      let Bactual := Cf * (R ^ (2 * alpha) *
          (∫⁻ t in I, fractionalEnergy s (ball x₀ (2 * R))
            (ball x₀ (2 * R)) (fun x => u (t, x))).toReal +
        R ^ ((d : ℝ) - 2 * s + 2 * alpha) *
          (∫ t in I, (modifiedTail s alpha (ball (0 : Space d) 1) R x₀
            (fun z => u z - (⨍ y in ball x₀ R, u (t, y) ∂volume)) t).toReal ^ 2) +
        R ^ ((d : ℝ) + 4 * s) * (M + Soriginal.toReal) ^ 2 +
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
            |v z - v p| ≤ Ch * (M + Soriginal.toReal +
              R ^ (-(d : ℝ) / 2) * Real.sqrt Bactual) *
              ((‖z.val.2 - p.val.2‖ / R) ^ gamma +
                (|z.val.1 - p.val.1| / R ^ (2 * s)) ^ (gamma / (2 * s))) := by
  obtain ⟨Cf, hCf, hPhysical⟩ := frozenReplacement_physical_estimate_exists_of_tail
    hd hs0 hs1 hds halpha halpha2s hlambda hLambda q r hq hr hgap
  obtain ⟨TAU, RHO, C, hTAU, hTAU1, hRHO, hRHO1, hC, hComparison⟩ :=
    publicWeak_natural_comparison_higher_parabolic_holder_closedTop_exists
      hd hs0 hs1 hds hlambda hLambda gamma hgamma hgammaMax
  let Crad : ℝ := (d : ℝ) * (volume : Measure (Space d)).real
    (ball (0 : Space d) 1) / (2 * s)
  let Ktail : ℝ := (2 : ℝ) ^ ((d : ℝ) + 2 * s)
  have hCrad : 0 ≤ Crad := (tail_radial_coefficient_pos hd hs0).le
  have hKtail : 0 ≤ Ktail := Real.rpow_nonneg (by norm_num) _
  let Da : ℝ := Crad + Ktail + (2 : ℝ) ^ ((d : ℝ) / 2) + 1
  let Dg : ℝ := (2 : ℝ) ^ gamma +
    ((2 : ℝ) ^ (2 * s)) ^ (gamma / (2 * s)) + 1
  have hDa : 0 < Da := by dsimp [Da]; positivity
  have hDg : 0 < Dg := by dsimp [Dg]; positivity
  refine ⟨Cf, TAU, RHO, C * Da * Dg, hCf, hTAU, hTAU1, hRHO, hRHO1,
    mul_pos (mul_pos hC hDa) hDg, ?_⟩
  intro K hK hHolder t₀ x₀ R M ht₀ hx₀ hR hRsmall hM u f hu hsource huBound huTail
    I Soriginal Bactual D
  have hu' : IsWeakSolution s K I (univ ∩ ball x₀ (4 * R)) u f := by
    simpa only [univ_inter, I] using hu
  have hzero : u =ᵐ[volume.restrict (I ×ˢ (ball x₀ (4 * R) \ univ))] 0 := by
    simp only [sdiff_univ, prod_empty, Measure.restrict_empty, Filter.EventuallyEq,
      ae_zero, Filter.eventually_bot]
  obtain ⟨w, hwWeak, hwZero, hwTrace, hwEnergy, hwBudget⟩ :=
    hPhysical K hK hHolder t₀ x₀ R M ht₀ hx₀ hR hRsmall hM univ isOpen_univ u f hu'
      hzero (by simpa only [univ_inter, I] using hsource) huBound huTail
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
  have hpreLocal : P ⁻¹' (J ×ˢ ball x₀ R) = Iunit ×ˢ ball (0 : Space d) 2 := by
    change ((T ⁻¹' J) ×ˢ (S ⁻¹' ball x₀ R)) = Iunit ×ˢ ball (0 : Space d) 2
    rw [hIpre, hBpre]
  have hglobalSubset : J ×ˢ (univ : Set (Space d)) ⊆ I ×ˢ univ := prod_mono hJI Subset.rfl
  have huJ := huMeas.mono_measure (Measure.restrict_mono hglobalSubset le_rfl)
  have hwJ := hwMeas.mono_measure (Measure.restrict_mono hglobalSubset le_rfl)
  have hU : AEStronglyMeasurable U (volume.restrict (Iunit ×ˢ (univ : Set (Space d)))) := by
    have h := aestronglyMeasurable_affine_mul s 1 _ u huJ t₀ x₀ A hA O
    change AEStronglyMeasurable (fun z => (1 : ℝ) * u (P z))
      (volume.restrict (P ⁻¹' (J ×ˢ univ))) at h
    have hPre : P ⁻¹' (J ×ˢ (univ : Set (Space d))) = Iunit ×ˢ univ := hpreGlobal
    simpa only [hPre, one_mul, U] using h
  have hBRone : ball x₀ R ⊆ ball (0 : Space d) 1 := by
    intro x hx
    have hxR := mem_ball.mp hx
    have hxhalf := mem_ball.mp hx₀
    apply mem_ball.mpr
    calc
      dist x (0 : Space d) ≤ dist x x₀ + dist x₀ 0 := dist_triangle _ _ _
      _ < R + 1 / 2 := add_lt_add hxR hxhalf
      _ ≤ 1 := by linarith only [hRsmall]
  have hUBound : ∀ᵐ z ∂volume.restrict
      (Iunit ×ˢ ball (0 : Space d) 2), |U z| ≤ M := by
    have h := spacetimeAffine_ae_pull t₀ x₀ A s hA O (J ×ˢ ball x₀ R)
      (ae_mono (Measure.restrict_mono (prod_mono hJI hBRone) le_rfl) huBound)
    change ∀ᵐ z ∂volume.restrict (P ⁻¹' (J ×ˢ ball x₀ R)), |U z| ≤ M at h
    rwa [hpreLocal] at h
  let H : ℝ := Crad * M + Ktail * Soriginal.toReal
  have hSoriginal : 0 ≤ Soriginal.toReal := ENNReal.toReal_nonneg
  let Sscaled := tailTimeNorm ∞ Iunit s 1 (0 : Space d) U
  obtain ⟨hSscaledFinite, hSscaledReal⟩ :=
    naturalFrozenHigher_scaled_tail hd hs0 hR hRsmall hM hx₀ u hJI hIpre huMeas hU huBound huTail
  obtain ⟨hW, hWZero, hUnitWeak, hKunit, htransUnit, hWL2⟩ :=
    frozenHigher_scaled_correction hd hs0 hR K hK u w
      hJI hIpre hBpre hpreGlobal hwWeak hwJ hwZero hwL2
  -- Fix the whole existential's carrier before choosing its representative.
  have hrep : ∃ v : {z : SpaceTime d // z ∈ Dunit} → ℝ,
      Continuous v ∧
      (∀ᵐ z : {z : SpaceTime d // z ∈ Dunit} ∂(volume : Measure (SpaceTime d)).comap
        (Subtype.val : {z : SpaceTime d // z ∈ Dunit} → SpaceTime d), U z.val - W z.val = v z) ∧
      ∀ z p : {z : SpaceTime d // z ∈ Dunit},
        |v z - v p| ≤ C * (M + Sscaled.toReal + L) * (‖z.val.2 - p.val.2‖ ^ gamma +
          |z.val.1 - p.val.1| ^ (gamma / (2 * s))) := by
    exact hComparison hKunit htransUnit U W hU hW M hM hUBound hSscaledFinite
      hWZero L hL hWL2 hUnitWeak
  have hLscale : L = (2 : ℝ) ^ ((d : ℝ) / 2) *
      (R ^ (-(d : ℝ) / 2) * Real.sqrt Bactual) :=
    frozenHigher_half_mass_scale d hR
  have hAmp : M + Sscaled.toReal + L ≤
      Da * (M + Soriginal.toReal + R ^ (-(d : ℝ) / 2) * Real.sqrt Bactual) := by
    let Pbudget : ℝ := R ^ (-(d : ℝ) / 2) * Real.sqrt Bactual
    let Qbudget : ℝ := M + Soriginal.toReal + Pbudget
    have hp : 0 ≤ Pbudget := by dsimp [Pbudget]; positivity
    have hc : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by positivity
    have hMQ : M ≤ Qbudget := by dsimp [Qbudget]; linarith only [hSoriginal, hp]
    have hSQ : Soriginal.toReal ≤ Qbudget := by dsimp [Qbudget]; linarith only [hM, hp]
    have hPQ : Pbudget ≤ Qbudget := by dsimp [Qbudget]; linarith only [hM, hSoriginal]
    calc
      _ ≤ M + H + L := add_le_add (add_le_add le_rfl hSscaledReal) le_rfl
      _ = Crad * M + Ktail * Soriginal.toReal +
          (2 : ℝ) ^ ((d : ℝ) / 2) * Pbudget + M := by
        rw [hLscale]
        dsimp [H, Pbudget]
        ring
      _ ≤ Crad * Qbudget + Ktail * Qbudget +
          (2 : ℝ) ^ ((d : ℝ) / 2) * Qbudget + Qbudget :=
        add_le_add (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left hMQ hCrad)
            (mul_le_mul_of_nonneg_left hSQ hKtail))
          (mul_le_mul_of_nonneg_left hPQ hc)) hMQ
      _ = _ := by dsimp [Da, Qbudget, Pbudget]; ring
  refine ⟨w, hwWeak, hwZero, hwTrace, hwEnergy, hwBudget, ?_⟩
  exact frozenHigher_push_representative hR hC
    (add_nonneg (add_nonneg hM ENNReal.toReal_nonneg) hL) hAmp u w hrep

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
