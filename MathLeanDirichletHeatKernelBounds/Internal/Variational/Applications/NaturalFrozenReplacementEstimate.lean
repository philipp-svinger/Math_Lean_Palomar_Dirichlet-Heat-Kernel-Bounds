/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenReplacementEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.NaturalFrozenCorrectionEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.LocalOrdinaryTail
import MathLeanDirichletHeatKernelBounds.Internal.Interior.InitialOscillationTailBounds
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData

/-! Freezing estimate on `I_R` with enclosing spatial radius `4 * R`. The input bounds are local
boundedness on the unit ball and a finite time-essential-supremum tail. See
`DirichletHeatKernelBounds.tex`, lines 1122–1179, and `Byun2023-main.tex`, lines 1750–1830. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Filter Metric
open MathLeanDirichletHeatKernelBounds.Internal.Interior
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal Interval

/-- Transport a path equality through its named evaluation and inclusion maps
without rewriting the represented path's dependent type. -/
private theorem naturalReplacementEstimate_trace_of_path_eq
    {α P V H : Type*} [MeasurableSpace α] {μ : Measure α}
    (eval : P → α → V) (F : V → H) {p p' : P} (hpp : p = p')
    {h : α → H} (htrace : h =ᵐ[μ] (fun t => F (eval p' t))) :
    (fun t => F (eval p t)) =ᵐ[μ] h := by
  have heq (t : α) : F (eval p t) = F (eval p' t) :=
    congrArg (fun q : P => F (eval q t)) hpp
  have hevent : (fun t => F (eval p t)) =ᵐ[μ]
      (fun t => F (eval p' t)) := Eventually.of_forall heq
  exact hevent.trans htrace.symm

/-- Quantitative freezing for the correction produced from the original public
solution. The original solution is used only with local Hs data; the correction
retains the genuine full-space energy path and zero initial trace. -/
theorem frozenReplacement_estimate_exists_of_tail
    {d : ℕ} (hd : 0 < d) {s alpha lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (halpha : 0 ≤ alpha) (halpha2s : alpha < 2 * s)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s alpha Lambda (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R M : ℝ),
        t₀ ∈ Ioo (-1 : ℝ) 0 → x₀ ∈ Metric.ball (0 : Space d) (1 / 2) →
        0 < R → R ≤ 1 / 8 → 0 ≤ M →
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (u f : SpaceTime d → ℝ),
        IsWeakSolution s K (Ioo (t₀ - R ^ (2 * s)) t₀)
          (Ω ∩ Metric.ball x₀ (4 * R)) u f →
        u =ᵐ[volume.restrict
          (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ (Metric.ball x₀ (4 * R) \ Ω))] 0 →
        mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀)
          (Ω ∩ Metric.ball x₀ (4 * R)) f < ∞ →
        (∀ᵐ z ∂volume.restrict
          (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ Metric.ball (0 : Space d) 1), |u z| ≤ M) →
        tailTimeNorm ∞ (Ioo (t₀ - R ^ (2 * s)) t₀) s 1 (0 : Space d) u < ∞ →
      let a := t₀ - R ^ (2 * s)
      let I := Ioo a t₀
      let E := Ω ∩ Metric.ball x₀ R
      let K₀ := frozenKernel K t₀ x₀
      ∃ (w vGood uGood : SpaceTime d → ℝ)
        (h : ℝ → Lp ℝ 2 (volume.restrict E)),
        IsWeakSolution s K₀ I E (fun z => u z - w z) 0 ∧
        IsWeakSolution s K₀ I E vGood 0 ∧
        IsWeakSolution s K I (Ω ∩ Metric.ball x₀ (4 * R)) uGood f ∧
        vGood =ᵐ[volume.restrict (I ×ˢ univ)] (fun z => u z - w z) ∧
        uGood =ᵐ[volume.restrict (I ×ˢ univ)] u ∧
        (∀ t x, x ∉ E → w (t, x) = 0) ∧
        (∀ z, uGood z = vGood z + w z) ∧
        ContinuousOn h (Icc a t₀) ∧ h a = 0 ∧
        (∀ t ∈ Icc a t₀, ∃ hm : MemLp (fun x => w (t, x)) 2
          (volume.restrict E), hm.toLp (fun x => w (t, x)) = h t) ∧
        (∀ A : Set (Space d), A ⊆ E →
          Tendsto (fun t => eLpNorm (fun x => w (t, x) - (0 : ℝ)) 2
            (volume.restrict A)) (𝓝[>] a) (𝓝 0)) ∧
        (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
        2 * traceWeightedSup a t₀ (fun _ => 1) h +
          (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))).toReal ≤
        C * (R ^ (2 * alpha) *
            (∫⁻ t in I, fractionalEnergy s (Metric.ball x₀ (2 * R))
              (Metric.ball x₀ (2 * R)) (fun x => u (t, x))).toReal +
          R ^ ((d : ℝ) - 2 * s + 2 * alpha) *
            (∫ t in I, (modifiedTail s alpha (Metric.ball (0 : Space d) 1) R x₀
              (fun z => u z - (⨍ y in Metric.ball x₀ R, u (t, y) ∂volume)) t).toReal ^ 2) +
          R ^ ((d : ℝ) + 4 * s) * (M + (tailTimeNorm ∞ I s 1 (0 : Space d) u).toReal) ^ 2 +
          R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
            4 * s * invExponent q) * (mixedLpNorm q r I E f).toReal ^ 2) := by
  obtain ⟨C, hC, hfreeze⟩ := frozenCorrection_energy_bound_of_endpoint_identity_of_tail
    hd hs0 hs1 hds halpha halpha2s hlambda hLambda q r hq hr hgap
  refine ⟨C, hC, ?_⟩
  intro K hK hHolder t₀ x₀ R M ht₀ hx₀ hR hRsmall hM Ω hΩ u f hu hzero hsourceN huBound huTail
    a I E K₀
  -- Normalize the two radii before constructing any dependent energy path.
  -- After eliminating this equality, E and the producer's domain have the
  -- same literal radius A / 4, including in the HsZero instance heads.
  generalize hAdef : 4 * R = A at hu hzero hsourceN ⊢
  have hA4 : A / 4 = R := by rw [← hAdef]; ring
  subst R
  let R : ℝ := A / 4
  let D := Ω ∩ Metric.ball x₀ A
  let N := Metric.ball x₀ (2 * R)
  have hA : 0 < A := by linarith only [hR]
  have hA2 : A / 2 = 2 * R := by dsimp only [R]; ring
  have hIend : a < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  have hE : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hEB : E ⊆ Metric.ball x₀ R := inter_subset_right
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have huMeas : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) :=
    hu.2.2.2.1
  have htail2 := local_ordinaryTail_time_bound_memLp_two_of_original_infinityTail hd hs0
    a t₀ x₀ hx₀ (2 * R) (by positivity) (by dsimp only [R]; linarith only [hRsmall]) M hM
    u huMeas huBound huTail
  have hTail2 : MemLp (fun t => (tail s (A / 2) x₀ u t).toReal) 2
      (volume.restrict I) := by
    simpa only [hA2] using htail2.2.2
  have h2A : 2 * R < A := by dsimp only [R]; linarith only [hR]
  have hNoutside : N \ D ⊆ Metric.ball x₀ A \ Ω := by
    intro x hx
    rcases hx with ⟨hxN, hxD⟩
    have hxA := Metric.ball_subset_ball h2A.le hxN
    refine ⟨hxA, ?_⟩
    intro hxΩ
    exact hxD ⟨hxΩ, hxA⟩
  have hzeroN : u =ᵐ[volume.restrict (I ×ˢ (N \ D))] 0 :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono_right hNoutside) hzero
  have hNmeas : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hregional := publicWeak_localZero_regionalData hd hs0 a t₀ K D N u f
    hu hNmeas hzeroN
  have huEnergy := hregional.2.1
  have huLocal := hregional.2.2
  have hED : E ⊆ D := by
    intro x hx
    refine ⟨hx.1, Metric.ball_subset_ball ?_ hx.2⟩
    linarith only [hR]
  have hfD : AEStronglyMeasurable f (volume.restrict (I ×ˢ D)) :=
    hu.2.2.2.2.1
  have hfE : AEStronglyMeasurable f (volume.restrict (I ×ˢ E)) :=
    hfD.mono_measure (Measure.restrict_mono (prod_mono_right hED) le_rfl)
  have hfEq : f =ᵐ[volume.restrict (I ×ˢ E)] hfD.mk f :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono_right hED) hfD.ae_eq_mk
  have hNE : mixedLpNorm q r I E f < ∞ := by
    calc
      mixedLpNorm q r I E f = mixedLpNorm q r I E (hfD.mk f) :=
        mixedLpNorm_congr_ae q r I E hfEq
      _ ≤ mixedLpNorm q r I D (hfD.mk f) :=
        mixedLpNorm_mono_space q r I hED _ hfD.measurable_mk
      _ = mixedLpNorm q r I D f :=
        (mixedLpNorm_congr_ae q r I D hfD.ae_eq_mk).symm
      _ < ∞ := hsourceN
  have hreplacement₀ := frozenReplacement_weighted_energy_exists hd hs0 hs1 hds
    q r hq hr hgap hIend Ω hΩ x₀ A hA K hK hlambda hLambda t₀ x₀ u f hu hzero
    hTail2 hsourceN
  dsimp only at hreplacement₀
  obtain ⟨w, pw⟩ := hreplacement₀
  obtain ⟨vGood, pv⟩ := pw
  obtain ⟨uGood, pu⟩ := pv
  obtain ⟨_, pU⟩ := pu
  obtain ⟨h, ph⟩ := pU
  obtain ⟨_, pV⟩ := ph
  obtain ⟨W, pW⟩ := pV
  obtain ⟨U, pEnergy⟩ := pW
  rcases pEnergy with ⟨hLiteral, hGoodV, hGoodU, hvAE, huAE, hwzero,
    _, _, huAdd, _, _, hcont, _, _,
    hInitial, hSections, _, _, hzeroTrace, hfullEnergy,
    _, hUeq, hRepresents, hwW, _, _, hrawPairs, _, _, _, hphysicalBalance⟩
  have htrace : ∀ᵐ t ∂volume.restrict I,
      HsZero.toL2Domain s E (U.val.1 t) = h t := by
    exact naturalReplacementEstimate_trace_of_path_eq
      (fun p : Lp (HsZero d s E) 2 (volume.restrict I) => fun t => p t)
      (HsZero.toL2Domain s E) hUeq hwW
  have hpair : ∀ᵐ t ∂volume.restrict I,
      Integrable (energyIntegrand K₀ t (fun x => u (t, x)) (fun x => w (t, x))) volume ∧
      Integrable (energyIntegrand K t (fun x => u (t, x)) (fun x => w (t, x))) volume := by
    filter_upwards [hrawPairs] with t ht
    exact ⟨ht.2.1, ht.2.2⟩
  have hbalance : ∀ e ∈ Icc a t₀,
      (1 / 2 : ℝ) * ‖h e‖ ^ 2 +
        (∫ t in a..e, energyForm K₀ t (fun x => w (t, x)) (fun x => w (t, x))) =
      (∫ z in Ioo a e ×ˢ E, f z * w z) +
        (∫ t in a..e, energyForm K₀ t (fun x => u (t, x)) (fun x => w (t, x)) -
          energyForm K t (fun x => u (t, x)) (fun x => w (t, x))) := by
    intro e he
    have hca : a ∈ Icc a t₀ := ⟨le_rfl, hIend.le⟩
    have hce : a ≤ e := he.1
    have hb := hphysicalBalance a e hca he hce (fun _ => (1 : ℝ)) contDiff_const
    rcases hb with ⟨_, _, _, _, hidentity⟩
    simpa only [one_mul, deriv_const, zero_mul, intervalIntegral.integral_zero,
      hInitial, norm_zero, show (0 : ℝ) ^ 2 = 0 by norm_num,
      mul_zero, sub_zero, zero_add] using hidentity
  have hestimate := hfreeze K hK hHolder t₀ x₀ R M ht₀ hx₀ hR hRsmall hM
    E hE hEB u f w U huMeas huLocal huEnergy huBound huTail hfE hNE hRepresents hwzero
    h hcont htrace hpair hbalance
  refine ⟨w, vGood, uGood, h, hLiteral, hGoodV, hGoodU, hvAE, huAE, hwzero,
    huAdd, hcont, hInitial, hSections, hzeroTrace, hfullEnergy, hestimate⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

end
