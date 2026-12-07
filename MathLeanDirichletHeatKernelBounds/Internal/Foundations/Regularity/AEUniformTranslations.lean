/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! A common full-measure set for all spatial first differences. See the terminal Besov estimate
in `Byun2023-main.tex`, lines 1441–1450. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Strong continuity of genuine spatial translation, expressed as continuity
of the actual extended Lq norm of the first difference. Finite q is essential.
No representative of `f` is assumed continuous. -/
theorem continuous_eLpNorm_spatial_difference
    {d : ℕ} {q : ENNReal} (hq : 1 ≤ q) (hqTop : q ≠ ∞)
    {f : Space d → ℝ} (hf : MemLp f q volume) :
    Continuous (fun h : Space d =>
      eLpNorm (fun x : Space d => f (x + h) - f x) q volume) := by
  let : Fact (1 ≤ q) := ⟨hq⟩
  let F : Lp ℝ q (volume : Measure (Space d)) := hf.toLp f
  let g : Space d → C(Space d, Space d) :=
    fun h => ⟨fun x => x + h, continuous_id.add continuous_const⟩
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : Space d × Space d => z.2 + z.1)
    exact continuous_snd.add continuous_fst
  have hpres (h : Space d) :
      MeasurePreserving (g h) (volume : Measure (Space d)) volume :=
    measurePreserving_add_right (volume : Measure (Space d)) h
  let T : Space d → Lp ℝ q (volume : Measure (Space d)) :=
    fun h => Lp.compMeasurePreserving (g h) (hpres h) F
  have hT : Continuous T :=
    (continuous_const : Continuous (fun _ : Space d => F)).compMeasurePreservingLp
      hg hpres hqTop
  let D : Space d → Lp ℝ q (volume : Measure (Space d)) := fun h => T h - F
  have hD : Continuous D := hT.sub continuous_const
  have hF : (F : Space d → ℝ) =ᵐ[volume] f := hf.coeFn_toLp
  have hactual (h : Space d) :
      (T h : Space d → ℝ) =ᵐ[volume] f ∘ (g h) :=
    (Lp.coeFn_compMeasurePreserving F (hpres h)).trans
      ((hpres h).quasiMeasurePreserving.ae_eq_comp hF)
  have hDae (h : Space d) :
      (D h : Space d → ℝ) =ᵐ[volume]
        (fun x : Space d => f (x + h) - f x) := by
    filter_upwards [Lp.coeFn_sub (T h) F, hactual h, hF] with x hs ht hf'
    exact hs.trans (congrArg₂ (fun a b : ℝ => a - b) ht hf')
  have hnorm (h : Space d) :
      ENNReal.ofReal ‖D h‖ =
        eLpNorm (fun x : Space d => f (x + h) - f x) q volume := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (D h))]
    exact eLpNorm_congr_ae (hDae h)
  have hc : Continuous (fun h : Space d => ENNReal.ofReal ‖D h‖) :=
    ENNReal.continuous_ofReal.comp hD.norm
  have heq : (fun h : Space d => ENNReal.ofReal ‖D h‖) =
      (fun h : Space d =>
        eLpNorm (fun x : Space d => f (x + h) - f x) q volume) :=
    funext hnorm
  rw [heq] at hc
  exact hc

/-- Bounds given separately almost everywhere for each spatial shift hold on
one common full-measure set for every shift, including zero and arbitrarily
large shifts. The time measure is arbitrary; no joint measurability or time
regularity is needed. Actual difference membership is also produced. -/
theorem ae_uniform_spatial_difference_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d : ℕ} {q : ENNReal} (hq : 1 ≤ q) (hqTop : q ≠ ∞)
    {β M : ℝ} (hβ : 0 < β) (_hM : 0 ≤ M)
    (f : α → Space d → ℝ)
    (hmem : ∀ᵐ t ∂μ, MemLp (f t) q volume)
    (hbound : ∀ h : Space d, ∀ᵐ t ∂μ,
      eLpNorm (fun x : Space d => f t (x + h) - f t x) q volume ≤
        ENNReal.ofReal (M * ‖h‖ ^ β)) :
    ∀ᵐ t ∂μ, ∀ h : Space d,
      MemLp (fun x : Space d => f t (x + h) - f t x) q volume ∧
      eLpNorm (fun x : Space d => f t (x + h) - f t x) q volume ≤
        ENNReal.ofReal (M * ‖h‖ ^ β) := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (Space d)
  let : Countable S := hSc.to_subtype
  have hcommon : ∀ᵐ t ∂μ, ∀ h : S,
      eLpNorm (fun x : Space d => f t (x + (h : Space d)) - f t x) q volume ≤
        ENNReal.ofReal (M * ‖(h : Space d)‖ ^ β) :=
    ae_all_iff.mpr (fun h : S => hbound (h : Space d))
  have hrhs : Continuous (fun h : Space d => ENNReal.ofReal (M * ‖h‖ ^ β)) :=
    ENNReal.continuous_ofReal.comp
      (continuous_const.mul ((Real.continuous_rpow_const hβ.le).comp continuous_norm))
  filter_upwards [hmem, hcommon] with t ht hgood
  have hclosed : IsClosed {h : Space d |
      eLpNorm (fun x : Space d => f t (x + h) - f t x) q volume ≤
        ENNReal.ofReal (M * ‖h‖ ^ β)} :=
    isClosed_le (continuous_eLpNorm_spatial_difference hq hqTop ht) hrhs
  have hall : ∀ h : Space d,
      eLpNorm (fun x : Space d => f t (x + h) - f t x) q volume ≤
        ENNReal.ofReal (M * ‖h‖ ^ β) := by
    intro h
    exact hSd.induction (fun k hk => hgood ⟨k, hk⟩) hclosed h
  intro h
  exact ⟨(ht.comp_measurePreserving
    (measurePreserving_add_right (volume : Measure (Space d)) h)).sub ht, hall h⟩

end MathLeanDirichletHeatKernelBounds.Internal
