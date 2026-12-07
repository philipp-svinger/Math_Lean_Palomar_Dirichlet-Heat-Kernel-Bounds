/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.OrderedTruncationContinuity
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.OrderedTruncationNorm
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.VectorMajorantConvergence

/-! Strong L²-time convergence of actual ordered-exterior positive-part paths,
from strong convergence of the original interior and interaction graph paths. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology

private theorem memLp_norm_path
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (f : Lp E 2 μ) :
    MemLp (fun t => ‖f t‖) 2 μ :=
  (Lp.memLp f).norm

private theorem memLp_norm_sub_path
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (f g : Lp E 2 μ) :
    MemLp (fun t => ‖f t - g t‖) 2 μ := by
  apply (Lp.memLp (f - g)).norm.ae_eq
  filter_upwards [Lp.coeFn_sub f g] with t ht
  exact congrArg norm ht

private theorem tendsto_eLpNorm_norm_sub_of_tendsto
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : ℕ → Lp E 2 μ} {f₀ : Lp E 2 μ}
    (hf : Tendsto f atTop (𝓝 f₀)) :
    Tendsto (fun n => eLpNorm (fun t => ‖f n t - f₀ t‖) 2 μ)
      atTop (𝓝 0) := by
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hf
  have hEq (n : ℕ) :
      eLpNorm (fun t => ‖f n t - f₀ t‖) 2 μ =
        eLpNorm ((f n : α → E) - (f₀ : α → E)) 2 μ := by
    simpa only [Pi.sub_apply] using
      eLpNorm_norm ((f n : α → E) - (f₀ : α → E))
        ((Lp.aestronglyMeasurable (f n)).sub (Lp.aestronglyMeasurable f₀))
  exact (funext hEq).symm ▸ hLp

private theorem gagliardoDifference_sub {d : ℕ} (s : ℝ)
    (u v : Space d → ℝ) :
    gagliardoDifference s (u - v) =
      gagliardoDifference s u - gagliardoDifference s v := by
  funext z
  simp only [gagliardoDifference, Pi.sub_apply]
  ring

/-- Strong convergence in the actual interior and interaction graph paths gives
strong L²-time convergence of the supplied actual positive-part paths. At
almost every time, the spatial ordered-exterior theorem identifies their
sections and bounds their norms by the two graph components. -/
theorem orderedExterior_positivePart_time_tendsto_of_graph
    {d : ℕ} {s : ℝ} (D : Set (Space d)) (hD : MeasurableSet D)
    (μ : Measure ℝ)
    (u : ℕ → ℝ → Space d → ℝ) (u₀ : ℝ → Space d → ℝ)
    (hlocal : ∀ n, ∀ᵐ t ∂μ, MemLocalEnergy s D univ (u n t))
    (hlocal₀ : ∀ᵐ t ∂μ, MemLocalEnergy s D univ (u₀ t))
    (horder : ∀ n, ∀ᵐ t ∂μ,
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, u n t x ≤ 0)
    (horder₀ : ∀ᵐ t ∂μ,
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, u₀ t x ≤ 0)
    (P : ℕ → Lp (HsZero d s D) 2 μ) (P₀ : Lp (HsZero d s D) 2 μ)
    (hP : ∀ n, ∀ᵐ t ∂μ,
      (Hs.toL2 s ((P n t : HsZero d s D) : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => positivePart (u n t x)))
    (hP₀ : ∀ᵐ t ∂μ,
      (Hs.toL2 s ((P₀ t : HsZero d s D) : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => positivePart (u₀ t x)))
    (U : ℕ → Lp (Lp ℝ 2 ((volume : Measure (Space d)).restrict D)) 2 μ)
    (U₀ : Lp (Lp ℝ 2 ((volume : Measure (Space d)).restrict D)) 2 μ)
    (hU : ∀ n, ∀ᵐ t ∂μ,
      ((U n t : Lp ℝ 2 ((volume : Measure (Space d)).restrict D)) : Space d → ℝ)
        =ᵐ[(volume : Measure (Space d)).restrict D] (u n t))
    (hU₀ : ∀ᵐ t ∂μ,
      ((U₀ t : Lp ℝ 2 ((volume : Measure (Space d)).restrict D)) : Space d → ℝ)
        =ᵐ[(volume : Measure (Space d)).restrict D] (u₀ t))
    (G : ℕ → Lp
      (Lp ℝ 2 ((volume : Measure (Space d × Space d)).restrict
        (energyInteraction D univ))) 2 μ)
    (G₀ : Lp
      (Lp ℝ 2 ((volume : Measure (Space d × Space d)).restrict
        (energyInteraction D univ))) 2 μ)
    (hG : ∀ n, ∀ᵐ t ∂μ,
      ((G n t : Lp ℝ 2 ((volume : Measure (Space d × Space d)).restrict
        (energyInteraction D univ))) : Space d × Space d → ℝ) =ᵐ[(volume : Measure (Space d ×
          Space d)).restrict (energyInteraction D univ)]
        gagliardoDifference s (u n t))
    (hG₀ : ∀ᵐ t ∂μ,
      ((G₀ t : Lp ℝ 2 ((volume : Measure (Space d × Space d)).restrict
        (energyInteraction D univ))) : Space d × Space d → ℝ) =ᵐ[(volume : Measure (Space d ×
          Space d)).restrict (energyInteraction D univ)]
        gagliardoDifference s (u₀ t))
    (hUconv : Tendsto U atTop (𝓝 U₀))
    (hGconv : Tendsto G atTop (𝓝 G₀)) :
    Tendsto P atTop (𝓝 P₀) := by
  classical
  let μD : Measure (Space d) := (volume : Measure (Space d)).restrict D
  let μE : Measure (Space d × Space d) :=
    (volume : Measure (Space d × Space d)).restrict (energyInteraction D univ)
  have hlocalAll : ∀ᵐ t ∂μ, ∀ n, MemLocalEnergy s D univ (u n t) := ae_all_iff.mpr hlocal
  have horderAll : ∀ᵐ t ∂μ, ∀ n,
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, u n t x ≤ 0 := ae_all_iff.mpr horder
  have hPrepAll : ∀ᵐ t ∂μ, ∀ n,
      (Hs.toL2 s ((P n t : HsZero d s D) : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => positivePart (u n t x)) := ae_all_iff.mpr hP
  have hUrepAll : ∀ᵐ t ∂μ, ∀ n,
      ((U n t : Lp ℝ 2 μD) : Space d → ℝ) =ᵐ[μD] u n t := ae_all_iff.mpr hU
  have hGrepAll : ∀ᵐ t ∂μ, ∀ n,
      ((G n t : Lp ℝ 2 μE) : Space d × Space d → ℝ) =ᵐ[μE]
        gagliardoDifference s (u n t) := ae_all_iff.mpr hG
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hUseq : Tendsto (fun k => U (ns k)) atTop (𝓝 U₀) := hUconv.comp hns
  obtain ⟨ms, hms, haeU⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hUseq).exists_seq_tendsto_ae
  let r : ℕ → ℕ := fun k => ns (ms k)
  have hr : Tendsto r atTop atTop := hns.comp hms.tendsto_atTop
  have hGseq : Tendsto (fun k => G (r k)) atTop (𝓝 G₀) := hGconv.comp hr
  obtain ⟨ls, hls, haeG⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hGseq).exists_seq_tendsto_ae
  let seq : ℕ → ℕ := fun k => r (ls k)
  have hseq : Tendsto seq atTop atTop := hr.comp hls.tendsto_atTop
  have haeU' : ∀ᵐ t ∂μ, Tendsto (fun k => U (seq k) t) atTop (𝓝 (U₀ t)) := by
    filter_upwards [haeU] with t ht
    exact ht.comp hls.tendsto_atTop
  have hpoint : ∀ᵐ t ∂μ,
      Tendsto (fun k => P (seq k) t) atTop (𝓝 (P₀ t)) := by
    filter_upwards [hlocalAll, hlocal₀, horderAll, horder₀, hPrepAll, hP₀,
      hUrepAll, hU₀, hGrepAll, hG₀, haeU', haeG] with t hloc hloc₀ hord hord₀
        hprep hprep₀ hurep hurep₀ hgrep hgrep₀ hUlim hGlim
    have hL2 : Tendsto (fun k => eLpNorm
        (fun x => u (seq k) t x - u₀ t x) 2 μD) atTop (𝓝 0) := by
      have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hUlim
      have hEq (k : ℕ) :
          eLpNorm (fun x => u (seq k) t x - u₀ t x) 2 μD =
            eLpNorm ((U (seq k) t : Space d → ℝ) - (U₀ t : Space d → ℝ)) 2 μD := by
        apply eLpNorm_congr_ae
        filter_upwards [hurep (seq k), hurep₀] with x hu hu₀
        exact congrArg₂ (fun a b : ℝ => a - b) hu.symm hu₀.symm
      exact (funext hEq).symm ▸ hLp
    have hGrad : Tendsto (fun k => eLpNorm
        (gagliardoDifference s (fun x => u (seq k) t x - u₀ t x)) 2 μE)
        atTop (𝓝 0) := by
      have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hGlim
      have hEq (k : ℕ) :
          eLpNorm (gagliardoDifference s (fun x => u (seq k) t x - u₀ t x)) 2 μE =
            eLpNorm ((G (seq k) t : Space d × Space d → ℝ) -
              (G₀ t : Space d × Space d → ℝ)) 2 μE := by
        apply eLpNorm_congr_ae
        filter_upwards [hgrep (seq k), hgrep₀] with z hg hg₀
        exact (congrFun (gagliardoDifference_sub s (u (seq k) t) (u₀ t)) z).trans
          (congrArg₂ (fun a b : ℝ => a - b) hg.symm hg₀.symm)
      exact (funext hEq).symm ▸ hLp
    obtain ⟨Q, Q₀, hQ, hQ₀, hQconv⟩ :=
      orderedExterior_positivePart_graph_tendsto D hD
        (fun k => u (seq k) t) (u₀ t)
        (fun k => hloc (seq k)) hloc₀
        (fun k => hord (seq k)) hord₀ hL2 hGrad
    have hPathEq (k : ℕ) : P (seq k) t = Q k := by
      apply Subtype.ext
      apply Hs.toL2_injective s
      apply Lp.ext
      exact (hprep (seq k)).trans (hQ k).symm
    have hPathEq₀ : P₀ t = Q₀ := by
      apply Subtype.ext
      apply Hs.toL2_injective s
      apply Lp.ext
      exact hprep₀.trans hQ₀.symm
    have hQlim : Tendsto (fun k => P (seq k) t) atTop (𝓝 Q₀) :=
      hQconv.congr' (Filter.Eventually.of_forall fun k => (hPathEq k).symm)
    rw [← hPathEq₀] at hQlim
    exact hQlim
  let M : ℕ → ℝ → ℝ := fun n t =>
    ‖U n t - U₀ t‖ + (‖U₀ t‖ + ‖U₀ t‖) +
      (‖G n t - G₀ t‖ + (‖G₀ t‖ + ‖G₀ t‖))
  let M₀ : ℝ → ℝ := fun t =>
    (‖U₀ t‖ + ‖U₀ t‖) + (‖G₀ t‖ + ‖G₀ t‖)
  have hMmem (n : ℕ) : MemLp (M n) 2 μ := by
    dsimp [M]
    exact ((memLp_norm_sub_path (U n) U₀).add
      ((memLp_norm_path U₀).add (memLp_norm_path U₀))).add
        ((memLp_norm_sub_path (G n) G₀).add
          ((memLp_norm_path G₀).add (memLp_norm_path G₀)))
  have hM₀mem : MemLp M₀ 2 μ := by
    dsimp [M₀]
    exact ((memLp_norm_path U₀).add (memLp_norm_path U₀)).add
      ((memLp_norm_path G₀).add (memLp_norm_path G₀))
  have hMdiffEq (n : ℕ) :
      eLpNorm (M n - M₀) 2 μ =
        eLpNorm (fun t => ‖U n t - U₀ t‖ + ‖G n t - G₀ t‖) 2 μ := by
    apply eLpNorm_congr_ae
    exact Filter.Eventually.of_forall (fun t => by
      dsimp only [M, M₀, Pi.sub_apply]
      ring)
  have hUnorm := tendsto_eLpNorm_norm_sub_of_tendsto hUconv
  have hGnorm := tendsto_eLpNorm_norm_sub_of_tendsto hGconv
  have hsum : Tendsto
      (fun n => eLpNorm (fun t => ‖U n t - U₀ t‖) 2 μ +
        eLpNorm (fun t => ‖G n t - G₀ t‖) 2 μ) atTop (𝓝 0) := by
    simpa using hUnorm.add hGnorm
  have hMdiff : Tendsto (fun n => eLpNorm (M n - M₀) 2 μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hsum (fun n => bot_le)
    intro n
    exact (hMdiffEq n).trans_le
      (eLpNorm_add_le (f := fun t => ‖U n t - U₀ t‖)
        (g := fun t => ‖G n t - G₀ t‖) (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hbound : ∀ n, ∀ᵐ t ∂μ,
      ‖P (seq n) t - P₀ t‖ ≤ ‖M (seq n) t‖ := by
    intro n
    filter_upwards [hlocalAll, hlocal₀, hPrepAll, hP₀, hUrepAll, hU₀, hGrepAll, hG₀]
      with t hloc hloc₀ hprep hprep₀ hurep hurep₀ hgrep hgrep₀
    have hPn := orderedExterior_positivePart_norm_le_of_graph s D hD
      (u (seq n) t) (hloc (seq n)) (P (seq n) t) (hprep (seq n))
      (U (seq n) t) (G (seq n) t) (hurep (seq n)) (hgrep (seq n))
    have hP₀n := orderedExterior_positivePart_norm_le_of_graph s D hD
      (u₀ t) hloc₀ (P₀ t) hprep₀ (U₀ t) (G₀ t) hurep₀ hgrep₀
    have hUtriangle : ‖U (seq n) t‖ ≤
        ‖U (seq n) t - U₀ t‖ + ‖U₀ t‖ := by
      calc
        ‖U (seq n) t‖ = ‖(U (seq n) t - U₀ t) + U₀ t‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have hGtriangle : ‖G (seq n) t‖ ≤
        ‖G (seq n) t - G₀ t‖ + ‖G₀ t‖ := by
      calc
        ‖G (seq n) t‖ = ‖(G (seq n) t - G₀ t) + G₀ t‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have hMnonneg : 0 ≤ M (seq n) t := by dsimp [M]; positivity
    calc
      ‖P (seq n) t - P₀ t‖ ≤ ‖P (seq n) t‖ + ‖P₀ t‖ := norm_sub_le _ _
      _ ≤ (‖U (seq n) t‖ + ‖G (seq n) t‖) + (‖U₀ t‖ + ‖G₀ t‖) :=
        add_le_add hPn hP₀n
      _ ≤ M (seq n) t := by
        dsimp [M]
        linarith only [hUtriangle, hGtriangle]
      _ = ‖M (seq n) t‖ := (Real.norm_of_nonneg hMnonneg).symm
  have htime : Tendsto (fun n => eLpNorm
      ((P (seq n) : ℝ → HsZero d s D) - (P₀ : ℝ → HsZero d s D)) 2 μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_of_ae_of_real_difference_majorant
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (fun n => Lp.aestronglyMeasurable (P (seq n)))
      (Lp.aestronglyMeasurable P₀) (fun n => hMmem (seq n)) hM₀mem hbound hpoint
      (hMdiff.comp hseq)
  exact ⟨fun n => ms (ls n), (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 htime⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
