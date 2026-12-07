/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalFiniteLpFiniteness
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.FiniteCylinderCover
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.SharpCutoffMixedNorm
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.WeightedTailTimeLp
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.WeightedTailRecenter
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedMixedForcing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Qualitative finite-Lᵖ tail boundedness on every strictly interior unit
cylinder, assembled from actual physical third-cylinder finiteness. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

/-- A finite ordinary-tail time norm gives actual essential boundedness on
any fixed smaller cylinder, with no original supremum or global mixed norm
assumed. The result is qualitative: the finite-cover bound may depend on the
solution and source. -/
theorem publicWeak_finiteLp_tail_unit_theta_finite
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) (q r qprime rprime : ℝ≥0∞)
    [ENNReal.HolderConjugate q qprime] [ENNReal.HolderConjugate r rprime]
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (K : Kernel d)
    (hK : IsEllipticKernel s lambda Lambda K)
    (u f : SpaceTime d → ℝ)
    (hweak : IsWeakSolution s K (Ioo (-1) 0)
      (Ω ∩ Metric.ball 0 (1 : ℝ)) u f)
    (hzero : u =ᵐ[volume.restrict
      (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0)
    (hsource : mixedLpNorm q r (Ioo (-1) 0)
      (Ω ∩ Metric.ball 0 (1 : ℝ)) f < ∞)
    (htail : tailTimeNorm p (Ioo (-1) 0) s (1 / 2 : ℝ) 0 u < ∞) :
    ∀ θ : ℝ, 0 < θ → θ < 1 →
      eLpNorm u ∞ (volume.restrict
        (centeredCylinder s (Set.univ : Set (Space d)) 0 0 θ)) < ∞ := by
  classical
  intro θ hθ hθ1
  let Iunit : Set ℝ := Ioo (-1) 0
  let Bunit : Set (Space d) := Metric.ball 0 (1 : ℝ)
  let Dunit : Set (Space d) := Ω ∩ Bunit
  let Qθ : Set (SpaceTime d) :=
    centeredCylinder s (Set.univ : Set (Space d)) 0 0 θ
  have hweakMeas : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (Iunit ×ˢ (Set.univ : Set (Space d)))) := by
    simpa only [Iunit] using hweak.2.2.2.1
  have hunitMixed : mixedLpNorm ∞ 2 Iunit Dunit u < ∞ := by
    simpa only [Iunit, Dunit, Bunit] using hweak.2.2.2.2.2.1
  have hBmeas : MeasurableSet Bunit := Metric.isOpen_ball.measurableSet
  let cutoff : SpaceTime d → ℝ := fun z =>
    Bunit.indicator (fun x => u (z.1, x)) z.2
  have hcutoffNorm : mixedLpNorm ∞ 2 Iunit Set.univ cutoff =
      mixedLpNorm ∞ 2 Iunit Bunit u := by
    unfold mixedLpNorm
    simp only [Measure.restrict_univ]
    apply eLpNorm_congr_ae
    filter_upwards [] with t
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hBmeas.nullMeasurableSet]
  have hsharp : mixedLpNorm ∞ 2 Iunit Set.univ cutoff =
      mixedLpNorm ∞ 2 Iunit Dunit u := by
    simpa [cutoff, Bunit, Dunit] using
      (mixedLpNorm_sharp_ball_cutoff_eq_of_zero_exterior Iunit Ω
        hΩ.measurableSet (1 : ℝ) (0 : Space d) u hzero)
  have hunitBallMixed : mixedLpNorm ∞ 2 Iunit Bunit u < ∞ := by
    calc
      mixedLpNorm ∞ 2 Iunit Bunit u = mixedLpNorm ∞ 2 Iunit Set.univ cutoff :=
        hcutoffNorm.symm
      _ = mixedLpNorm ∞ 2 Iunit Dunit u := hsharp
      _ < ∞ := hunitMixed
  have hweighted := eLpNorm_weightedTailNorm_lt_top_of_local_mixed_top_two
    hd hs0 p (le_trans (by norm_num : (1 : ℝ≥0∞) ≤ 2) hp)
    Iunit measure_Ioo_lt_top u hweakMeas hunitBallMixed htail
  obtain ⟨R, hR, centers, htime, hspace, hcover⟩ :=
    finite_cylinder_cover s θ hs0 hθ hθ1
  let child : (ℝ × Space d) → Set (SpaceTime d) := fun c =>
    centeredCylinder s (Set.univ : Set (Space d)) c.1 c.2 (R / 3)
  have hchildMeas (c : ℝ × Space d) : MeasurableSet (child c) := by
    simp only [child, centeredCylinder, backwardInterval]
    exact measurableSet_Ioo.prod
      (MeasurableSet.univ.inter Metric.isOpen_ball.measurableSet)
  have hlocalFinite (c : ℝ × Space d) (hc : c ∈ centers) :
      eLpNorm u ∞ (volume.restrict (child c)) < ∞ := by
    let J : Set ℝ := backwardInterval s c.1 R
    let E : Set (Space d) := Ω ∩ Metric.ball c.2 R
    have hJI : J ⊆ Iunit := by
      simpa only [J, Iunit] using htime c hc
    have hED : E ⊆ Dunit := by
      intro x hx
      exact ⟨hx.1, hspace c hc hx.2⟩
    have htimeWeak : IsWeakSolution s K J Dunit u f := by
      apply IsWeakSolution.restrict_time s K Iunit J Dunit u f
        (by simpa only [Iunit] using hweak) isOpen_Ioo
      exact hJI
    have hdomainOpen : IsOpen E := hΩ.inter Metric.isOpen_ball
    have hchildWeak : IsWeakSolution s K J E u f :=
      IsWeakSolution.restrict_space s K J Dunit E u f htimeWeak
        hdomainOpen hED
    have hsourceTime : mixedLpNorm q r J Dunit f < ∞ := by
      exact (mixedLpNorm_mono_time q r hJI Dunit f).trans_lt
        (by simpa only [Iunit, Dunit, Bunit] using hsource)
    have hsourceRestrict := mixedLpNorm_spatial_mul_restrict_le q r J
      hdomainOpen.measurableSet hED (fun _ : Space d => (1 : ℝ))
      measurable_const (fun _ _ => by norm_num) f
      htimeWeak.2.2.2.2.1
    have hsourceChild : mixedLpNorm q r J E f < ∞ := by
      have hle : mixedLpNorm q r J E f ≤ mixedLpNorm q r J Dunit f := by
        simpa only [one_mul] using hsourceRestrict.2
      exact hle.trans_lt hsourceTime
    have hbadSubset : J ×ˢ (Metric.ball c.2 R \ Ω) ⊆
        Iunit ×ˢ (Bunit \ Ω) := by
      apply Set.prod_mono hJI
      intro x hx
      exact ⟨hspace c hc hx.1, hx.2⟩
    have hzeroChild : u =ᵐ[volume.restrict
        (J ×ˢ (Metric.ball c.2 R \ Ω))] 0 :=
      ae_restrict_of_ae_restrict_of_subset hbadSubset hzero
    have htailFull : tailTimeNorm p Iunit s (R / 2) c.2 u < ∞ :=
      tailTimeNorm_lt_top_of_weightedTailTimeLp hd hs0
        (by positivity) c.2 p Iunit u hweakMeas hweighted
    have htailChild : tailTimeNorm p J s (R / 2) c.2 u < ∞ := by
      apply lt_of_le_of_lt _ htailFull
      unfold tailTimeNorm
      exact eLpNorm_mono_measure _ (Measure.restrict_mono hJI le_rfl)
    have hphysical := publicWeak_physical_finiteLp_tail_local_finite
      hd hs0 hs1 hds q r qprime rprime hq hr hgap p hp lambda Lambda
      hlambda hLambda Ω hΩ K hK c.1 c.2 R hR u f hchildWeak
      hzeroChild hsourceChild htailChild
    exact hphysical
  let localHeight : (ℝ × Space d) → ℝ := fun c =>
    (eLpNorm u ∞ (volume.restrict (child c))).toReal
  let M : ℝ := ∑ c ∈ centers, localHeight c
  have hheightLE (c : ℝ × Space d) (hc : c ∈ centers) : localHeight c ≤ M := by
    dsimp [M]
    exact Finset.single_le_sum (f := localHeight)
      (fun _ _ => ENNReal.toReal_nonneg) hc
  let μθ : Measure (SpaceTime d) := volume.restrict Qθ
  have hconditional (c : ℝ × Space d) (hc : c ∈ centers) :
      ∀ᵐ z ∂μθ, z ∈ child c → |u z| ≤ M := by
    have hlocal := ae_abs_le_eLpNorm_top_toReal
      (volume.restrict (child c)) u (hlocalFinite c hc)
    have hwhole := (ae_restrict_iff' (hchildMeas c)).1 hlocal
    have hwholeM : ∀ᵐ z ∂volume, z ∈ child c → |u z| ≤ M :=
      hwhole.mono fun z hz hzc => (hz hzc).trans (hheightLE c hc)
    exact hwholeM.filter_mono (ae_mono Measure.restrict_le_self)
  have hconditions (F : Finset (ℝ × Space d)) (hFC : F ⊆ centers) :
      ∀ᵐ z ∂μθ, ∀ c ∈ F, z ∈ child c → |u z| ≤ M := by
    classical
    induction F using Finset.induction_on with
    | empty =>
        filter_upwards [] with z
        intro c hc _
        simp at hc
    | @insert c F hnot ih =>
        have hc : c ∈ centers := hFC (Finset.mem_insert_self c F)
        have hFC' : F ⊆ centers := by
          intro y hy
          exact hFC (Finset.mem_insert_of_mem hy)
        have hthis := hconditional c hc
        have hrest := ih hFC'
        filter_upwards [hthis, hrest] with z hz hzrest
        intro c' hc' hzc
        rcases Finset.mem_insert.mp hc' with rfl | hc'
        · exact hz hzc
        · exact hzrest c' hc' hzc
  have hQmeas : MeasurableSet Qθ := by
    dsimp [Qθ, centeredCylinder, backwardInterval]
    exact measurableSet_Ioo.prod
      (MeasurableSet.univ.inter Metric.isOpen_ball.measurableSet)
  have hthetaPow : θ ^ (2 * s) < 1 :=
    Real.rpow_lt_one hθ.le hθ1 (by positivity)
  have hQsub : Qθ ⊆ Iunit ×ˢ (Set.univ : Set (Space d)) := by
    intro z hz
    rcases z with ⟨t, x⟩
    change t ∈ backwardInterval s 0 θ ∧
      x ∈ Set.univ ∩ Metric.ball (0 : Space d) θ at hz
    simp only [backwardInterval, zero_sub] at hz
    change t ∈ Iunit ∧ x ∈ Set.univ
    exact ⟨⟨(neg_lt_neg hthetaPow).trans hz.1.1, hz.1.2⟩,
      Set.mem_univ _⟩
  have hglobalBound : ∀ᵐ z ∂μθ, |u z| ≤ M := by
    filter_upwards [hconditions centers (Subset.rfl), ae_restrict_mem hQmeas]
      with z hz hzQ
    obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.mp (hcover hzQ)
    exact hz c hc hzc
  have huθ : AEStronglyMeasurable u μθ :=
    hweakMeas.mono_measure (Measure.restrict_mono hQsub le_rfl)
  have huθMemLp : MemLp u ∞ μθ :=
    memLp_top_of_bound huθ M (hglobalBound.mono fun _ hz => by
      simpa only [Real.norm_eq_abs] using hz)
  exact huθMemLp.eLpNorm_lt_top

end MathLeanDirichletHeatKernelBounds.Internal.Interior
