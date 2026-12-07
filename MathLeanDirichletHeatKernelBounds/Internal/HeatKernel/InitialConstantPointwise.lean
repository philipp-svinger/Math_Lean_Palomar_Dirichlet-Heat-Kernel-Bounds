/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalWeakHolderClosedTop
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedTailTimeNorm
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ConstantTailFormula
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicDepthRepresentative
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A literal constant past and the closed-top interior Hölder estimate give
quantitative continuity of an already extended homogeneous weak solution at
its actual terminal point. The time modulus is written in dimensionless
parabolic form; its spatial scale is fixed before the time interval and kernel.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Interior
open scoped ENNReal Topology

private theorem initialConstant_tail_le_one {d : ℕ} (r s : ℝ) (y : Space d)
    (w : SpaceTime d → ℝ) (t : ℝ) (ht : ∀ᵐ x ∂volume, |w (t, x)| ≤ 1) :
    tail s r y w t ≤ tail s r y (fun _ => (1 : ℝ)) t := by
  have hTailPoint : tail s r y w t ≤
      tail s r y (fun _ => (1 : ℝ)) t := by
    unfold tail
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae ht] with x hx
    simpa only [abs_one] using
      ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right hx (by positivity :
          0 ≤ ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
  exact hTailPoint

/-- A bounded homogeneous weak solution which is literally one on its past
has a uniform parabolic modulus of continuity at a left-continuous terminal
point. The chosen `δ` and constants depend only on the structural parameters
and the fixed interior ball around `y`, before `a`, `b`, `K`, and `w` are
quantified. The input is an actual weak solution on a time cylinder with a
fixed four-window backward margin. -/
theorem homogeneous_initial_constant_pointwise_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (Ω : Set (Space d)) (hΩopen : IsOpen Ω)
    (_hΩbounded : Bornology.IsBounded Ω) (y : Space d) (hy : y ∈ Ω) :
    ∃ δ C β : ℝ, 0 < δ ∧ 0 < C ∧ 0 < β ∧ β < min 1 (2 * s) ∧
      ∀ a b : ℝ, a < b → b - a < δ →
        ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
        ∀ w : SpaceTime d → ℝ,
          IsWeakSolution s K (Ioo (a - 4 * δ) b) Ω w (fun _ => 0) →
          (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
            (Ioo (a - 4 * δ) b ×ˢ (Set.univ : Set (Space d))), |w z| ≤ 1) →
          (∀ t x, t ≤ a → w (t, x) = 1) →
          ContinuousWithinAt w (Iic b ×ˢ Ω) (b, y) →
          |w (b, y) - 1| ≤ C * ((b - a) / (4 * δ)) ^ (β / (2 * s)) := by
  classical
  obtain ⟨R, hR, hBall⟩ := Metric.mem_nhds_iff.mp (hΩopen.mem_nhds hy)
  obtain ⟨β, H, hβ, hβcap, hHpos, hH⟩ :=
    publicWeak_physical_bounded_parabolic_holder_closedTop_exists
      hd hs hs₁ lambda Lambda hlambda hLambda
  let q : ℝ := R ^ (2 * s)
  let δ : ℝ := (1 / 4 : ℝ) * q
  let D : ℝ := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)
  let C : ℝ := H * (1 + D)
  have hq : 0 < q := Real.rpow_pos_of_pos hR _
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hqδ : q = 4 * δ := by
    dsimp [δ]
    ring
  have hD : 0 < D := tail_radial_coefficient_pos hd hs
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos hHpos (by linarith)
  have hScale : 0 < R / 4 := by positivity
  refine ⟨δ, C, β, hδ, hC, hβ, hβcap, ?_⟩
  intro a b hab hshort K hK w hweak hbound hpast hcont
  let J : Set ℝ := Ioo (b - q) b
  let B : Set (Space d) := ball y R
  let U : Set (SpaceTime d) := Ioo (b - δ) b ×ˢ ball y (R / 4)
  let E : Set (SpaceTime d) := Ioc (b - δ) b ×ˢ ball y (R / 4)
  let A : Set (SpaceTime d) := Ioc (b - δ) a ×ˢ ball y (R / 4)
  let p : SpaceTime d := (b, y)
  let q₀ : SpaceTime d := (a, y)
  have hJsubset : J ⊆ Ioo (a - 4 * δ) b := by
    intro t ht
    constructor
    · have hleft := ht.1
      rw [hqδ] at hleft
      linarith
    · exact ht.2
  have hBallΩ : B ⊆ Ω := hBall
  have hBallQuarter : ball y (R / 4) ⊆ B :=
    Metric.ball_subset_ball (by linarith)
  have hWeakTime := IsWeakSolution.restrict_time s K
    (Ioo (a - 4 * δ) b) J Ω w (fun _ => 0) hweak isOpen_Ioo hJsubset
  have hWeakBall := IsWeakSolution.restrict_space s K J Ω B w (fun _ => 0)
    hWeakTime isOpen_ball hBallΩ
  have hLocal : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ B),
      |w z| ≤ 1 := by
    apply ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Subset.rfl : J ⊆ J) (Set.subset_univ B))
    exact ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono_left hJsubset) hbound
  have hBoundJ : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (J ×ˢ (Set.univ : Set (Space d))), |w z| ≤ 1 :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono_left hJsubset) hbound
  have hBoundProd : ∀ᵐ z ∂((volume : Measure ℝ).restrict J).prod
      (volume : Measure (Space d)), |w z| ≤ 1 := by
    simpa only [spacetime_restrict_eq_prod, Measure.restrict_univ] using hBoundJ
  have hSlices := Measure.ae_ae_of_ae_prod hBoundProd
  have hMeas : AEStronglyMeasurable w
      ((volume : Measure (SpaceTime d)).restrict
        (J ×ˢ (Set.univ : Set (Space d)))) :=
    hWeakBall.2.2.2.1
  have hTailBound : ∀ᵐ t ∂(volume : Measure ℝ).restrict J,
      tail s (R / 2) y w t ≤ ENNReal.ofReal D := by
    filter_upwards [hSlices] with t ht
    have hp := initialConstant_tail_le_one (R / 2) s y w t ht
    rwa [tail_const_eq hd hs (R / 2) (by positivity) y 1 t, abs_one, one_mul] at hp
  have hTailNorm := ordinaryTailTimeNorm_top_le_of_ae_bound
    J s (R / 2) y w hMeas D hD.le hTailBound
  have hTailFinite : tailTimeNorm ∞ J s (R / 2) y w < ∞ :=
    hTailNorm.trans_lt ENNReal.ofReal_lt_top
  have hTailReal : (tailTimeNorm ∞ J s (R / 2) y w).toReal ≤ D := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hTailNorm
    rw [ENNReal.toReal_ofReal hD.le] at h
    exact h
  obtain ⟨v, hv, hRep, hHolder⟩ :=
    hH b y R hR K hK w hWeakBall hTailFinite 1 (by norm_num) hLocal
  have hUopen : IsOpen U := by
    dsimp [U]
    exact isOpen_Ioo.prod Metric.isOpen_ball
  have hEmeas : MeasurableSet E := by
    dsimp [E]
    exact measurableSet_Ioc.prod Metric.isOpen_ball.measurableSet
  have hAmeas : MeasurableSet A := by
    dsimp [A]
    exact measurableSet_Ioc.prod Metric.isOpen_ball.measurableSet
  have hUtoE : U ⊆ E := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨⟨ht.1, ht.2.le⟩, hx⟩
  have hAtoE : A ⊆ E := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨⟨ht.1, ht.2.trans hab.le⟩, hx⟩
  have hUtoDomain : U ⊆ Iic b ×ˢ Ω := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨ht.2.le, hBallΩ (hBallQuarter hx)⟩
  have hLowA : b - δ < a := by linarith
  have hpE : p ∈ E := by
    change b ∈ Ioc (b - δ) b ∧ y ∈ ball y (R / 4)
    exact ⟨⟨by linarith, le_rfl⟩, Metric.mem_ball_self hScale⟩
  have hqE : q₀ ∈ E := by
    change a ∈ Ioc (b - δ) b ∧ y ∈ ball y (R / 4)
    exact ⟨⟨hLowA, hab.le⟩, Metric.mem_ball_self hScale⟩
  have hqA : q₀ ∈ A := by
    change a ∈ Ioc (b - δ) a ∧ y ∈ ball y (R / 4)
    exact ⟨⟨hLowA, le_rfl⟩, Metric.mem_ball_self hScale⟩
  let pE : E := ⟨p, hpE⟩
  let qE : E := ⟨q₀, hqE⟩
  let V (z : SpaceTime d) : ℝ := if hz : z ∈ E then v ⟨z, hz⟩ else 0
  have hVOn : ContinuousOn V E := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert hv using 1
    funext z
    exact dite_eq_left z.property
  have hRepAmbient : w =ᵐ[volume.restrict E] V := by
    apply (ae_restrict_iff_subtype hEmeas).2
    filter_upwards [hRep] with z hz
    exact hz.trans (show V z.val = v z from dite_eq_left z.property).symm
  have hPast : V =ᵐ[volume.restrict A] (fun _ => (1 : ℝ)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hAtoE hRepAmbient,
      ae_restrict_mem hAmeas] with z hz hzA
    exact hz.symm.trans (hpast z.1 z.2 hzA.1.2)
  have hAClosure : A ⊆ closure (interior A) :=
    closedTop_prod_subset_closure_interior (b - δ) a _ isOpen_ball
  have hBase : v qE = 1 :=
    (show V q₀ = v qE from dite_eq_left hqE).symm.trans
      (Measure.eqOn_of_ae_eq hPast (hVOn.mono hAtoE) continuousOn_const hAClosure hqA)
  have hRepU := ae_restrict_of_ae_restrict_of_subset hUtoE hRepAmbient
  let G : Set (SpaceTime d) := {z | z ∈ U ∧ w z = V z}
  have hGood : ∀ᵐ z ∂(volume : Measure (SpaceTime d)), z ∉ U ∨ w z = V z := by
    filter_upwards [(ae_restrict_iff' hUopen.measurableSet).mp hRepU] with z hz
    by_cases hzU : z ∈ U
    · exact Or.inr (hz hzU)
    · exact Or.inl hzU
  have hDense : Dense {z : SpaceTime d | z ∉ U ∨ w z = V z} :=
    Measure.dense_of_ae (μ := (volume : Measure (SpaceTime d))) hGood
  have hpU : p ∈ closure U := by
    change (b, y) ∈ closure (Ioo (b - δ) b ×ˢ ball y (R / 4))
    rw [closure_prod_eq, closure_Ioo (sub_lt_self b hδ).ne]
    exact ⟨⟨by linarith, le_rfl⟩, subset_closure (mem_ball_self hScale)⟩
  have hpG : p ∈ closure G := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨z₀, hz₀U, hz₀dist⟩ := Metric.mem_closure_iff.mp hpU ε hε
    have hz₀ball : z₀ ∈ ball p ε :=
      mem_ball.mpr (by simpa only [dist_comm] using hz₀dist)
    obtain ⟨z, hzGood, hzOpen⟩ :=
      hDense.exists_mem_open (isOpen_ball.inter hUopen) ⟨z₀, hz₀ball, hz₀U⟩
    refine ⟨z, ⟨hzOpen.2, hzGood.resolve_left (fun hn => hn hzOpen.2)⟩, ?_⟩
    simpa only [dist_comm] using mem_ball.mp hzOpen.1
  have hGU : G ⊆ U := fun _ hz => hz.1
  let : NeBot (𝓝[G] p) := mem_closure_iff_nhdsWithin_neBot.mp hpG
  have hEq : w =ᶠ[𝓝[G] p] V :=
    eventually_mem_nhdsWithin.mono fun _ hz => hz.2
  have hwlim := (hcont.mono (hGU.trans hUtoDomain)).tendsto.congr' hEq
  have hvlim := ((hVOn p hpE).mono (hGU.trans hUtoE)).tendsto
  have hTerminal : w p = v pE :=
    (tendsto_nhds_unique hwlim hvlim).trans (dite_eq_left hpE)
  have hPair := hHolder pE qE
  have hPairEval : |v pE - v qE| ≤ H *
      ((b - a) / q) ^ (β / (2 * s)) *
        (1 + (tailTimeNorm ∞ J s (R / 2) y w).toReal) := by
    simpa [pE, qE, p, q₀, Real.zero_rpow (ne_of_gt hβ),
      abs_of_pos (sub_pos.mpr hab)] using hPair
  have hX : 0 ≤ ((b - a) / q) ^ (β / (2 * s)) := by
    exact Real.rpow_nonneg (by positivity) _
  have hFactor : 1 + (tailTimeNorm ∞ J s (R / 2) y w).toReal ≤ 1 + D :=
    add_le_add le_rfl hTailReal
  have hHolderBound : |v pE - v qE| ≤ C *
      ((b - a) / q) ^ (β / (2 * s)) := by
    calc
      |v pE - v qE| ≤ H * ((b - a) / q) ^ (β / (2 * s)) *
          (1 + (tailTimeNorm ∞ J s (R / 2) y w).toReal) := hPairEval
      _ ≤ H * ((b - a) / q) ^ (β / (2 * s)) * (1 + D) :=
        mul_le_mul_of_nonneg_left hFactor (mul_nonneg hHpos.le hX)
      _ = C * ((b - a) / q) ^ (β / (2 * s)) := by
        dsimp [C]
        ring
  have hActual : |w p - 1| = |v pE - v qE| := by
    rw [hTerminal, hBase]
  calc
    |w (b, y) - 1| = |w p - 1| := by rfl
    _ = |v pE - v qE| := hActual
    _ ≤ C * ((b - a) / (4 * δ)) ^ (β / (2 * s)) := by
      simpa only [hqδ] using hHolderBound

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
