/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceInteriorChart
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.RoughOpenEvaluationGluing
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionOperator
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.CanonicalWholeSpaceEvolution
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.RelativeRepresentativeGluing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicDepthRepresentative

/-! Interior point evaluations of the signed whole-space energy evolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal Topology

/-- On every positive-time slab, the original whole-space energy evolution
has evaluations continuous in operator norm. Each time section represents
the canonical (L^2) value for every signed load. The operator norm bound
is independent of the spatial point and the terminal time. -/
theorem wholeSpace_evolution_evaluations_exist
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b : ℝ), a < b → ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      let S := Ioc a b ×ˢ (univ : Set (Space d))
      let L := Lp ℝ 2 (volume : Measure (Space d))
      ∃ ev : S → (L →L[ℝ] ℝ), Continuous ev ∧
        (∀ (t : ℝ) (ht : t ∈ Ioc a b) (g : L), ∀ᵐ x ∂volume,
          ev ⟨(t, x), ⟨ht, mem_univ x⟩⟩ g =
            evolution (wholeSpaceEnergyTriple hd s hs hs₁)
              (wholeSpaceKernelForm hd hs hs₁ hK hlower hupper) a t ht.1.le g x) ∧
        ∀ z : S, ‖ev z‖ ≤ C * ((((z.val.1 - a) / 2) ^ (2 * s)⁻¹) / 2) ^ (-(d : ℝ) / 2) := by
  obtain ⟨β, C, hβ, _, hC, hChart⟩ :=
    wholeSpace_weak_interior_chart_exists hd hs hs₁ hlower hupper
  refine ⟨C, hC, ?_⟩
  intro a b hab K hK S L
  classical
  let J := Ioc a b
  let T := wholeSpaceEnergyTriple hd s hs hs₁
  let A := wholeSpaceKernelForm hd hs hs₁ hK hlower hupper
  have hA (t : ℝ) (v w : Hs d s) :
      A.form t v w = energyForm K t (Hs.toL2 s v) (Hs.toL2 s w) :=
    hsKernelBilin_apply hd hK hlower hupper t v w
  have hNonneg (t : ℝ) (v : Hs d s) : 0 ≤ A.form t v v := by
    change 0 ≤ hsEnergyForm K t v v
    exact (mul_nonneg (div_nonneg hlower.le zero_le_two) ENNReal.toReal_nonneg).trans
      (hsEnergyForm_lower_bound hd hK hlower hupper t v)
  let E (t : ℝ) (ht : t ∈ J) : L →L[ℝ] L :=
    homogeneous_evolution_operator T A hNonneg a t ht.1.le
  have hPath (g : L) := canonical_wholeSpace_evolution_exists hd hs hs₁ hab K
    (hlower.le.trans hupper) hK.1 (fun t x y hxy => (hK.2.2 t x y hxy).2) A hA g
  choose u h _hu _hEnergy hWeak hCont _hInit hSec hEvo hNorm _hTrace using hPath
  have hSecBound (g : L) (t : ℝ) (ht : t ∈ Ioo a b) :
      MemLp (fun x => u g (t, x)) 2 volume ∧
        eLpNorm (fun x => u g (t, x)) 2 volume ≤ ENNReal.ofReal ‖g‖ := by
    obtain ⟨hm, heq⟩ := hSec g t
    refine ⟨hm, ?_⟩
    rw [← ENNReal.ofReal_toReal hm.eLpNorm_ne_top]
    apply ENNReal.ofReal_le_ofReal
    rw [← Lp.norm_toLp _ hm, heq]
    exact hNorm g t (Ioo_subset_Icc_self ht)
  have hTrace (g : L) (t : ℝ) (_ht : t ∈ J) :
      (h g t : Space d → ℝ) =ᵐ[volume] fun x => u g (t, x) := by
    obtain ⟨hm, heq⟩ := hSec g t
    exact heq ▸ hm.coeFn_toLp
  have hE (g : L) (t : ℝ) (ht : t ∈ J) : h g t = E t ht g :=
    hEvo g t (Ioc_subset_Icc_self ht)
  let δ (i : S) : ℝ := (i.val.1 - a) / 2
  let r (i : S) : ℝ := (δ i) ^ (2 * s)⁻¹ / 2
  have hδ (i : S) : 0 < δ i := half_pos (sub_pos.mpr i.property.1.1)
  have hr (i : S) : 0 < r i := half_pos (Real.rpow_pos_of_pos (hδ i) _)
  have hPow (i : S) : (2 * r i) ^ (2 * s) = δ i := by
    rw [show 2 * r i = (δ i) ^ (2 * s)⁻¹ by dsimp [r]; ring,
      ← Real.rpow_mul (hδ i).le, inv_mul_cancel₀ (show 2 * s ≠ 0 by positivity),
      Real.rpow_one]
  have hp (i : S) : 0 < (r i) ^ (2 * s) := Real.rpow_pos_of_pos (hr i) _
  let top (i : S) := min b (i.val.1 + (r i) ^ (2 * s) / 8)
  let upperTime (i : S) := if top i = b then b + 1 else top i
  let left (i : S) := top i - (1 / 4 : ℝ) * (r i) ^ (2 * s)
  let D (i : S) : Set (SpaceTime d) := Ioc (left i) (top i) ×ˢ ball i.val.2 (r i / 4)
  let W (i : S) : Set (SpaceTime d) := Ioo (left i) (upperTime i) ×ˢ ball i.val.2 (r i / 4)
  have hTop (i : S) : top i ≤ b := min_le_left _ _
  have hBefore (i : S) : i.val.1 ≤ top i :=
    le_min i.property.1.2 (by linarith only [hp i])
  have hStart (i : S) : a < top i - (2 * r i) ^ (2 * s) := by
    rw [hPow]
    have ha := i.property.1.1
    dsimp only [δ]
    linarith only [ha, hBefore i]
  have hW (i : S) : IsOpen (W i) := isOpen_Ioo.prod isOpen_ball
  have hCenter (i : S) : i.val ∈ W i := by
    refine ⟨⟨?_, ?_⟩, mem_ball_self (div_pos (hr i) (by norm_num))⟩
    · have hi : top i ≤ i.val.1 + (r i) ^ (2 * s) / 8 := min_le_right _ _
      change left i < i.val.1
      dsimp only [left]
      linarith only [hi, hp i]
    · change i.val.1 < upperTime i
      by_cases hi : top i = b
      · simp only [upperTime, ite_eq_left hi]
        linarith only [i.property.1.2]
      · simp only [upperTime, ite_eq_right hi]
        have htb : i.val.1 < b := (hBefore i).trans_lt (lt_of_le_of_ne (hTop i) hi)
        exact lt_min htb (by linarith only [hp i])
  have hWD (i : S) : W i ∩ S ⊆ D i := by
    intro z hz
    refine ⟨⟨hz.1.1.1, ?_⟩, hz.1.2⟩
    by_cases hi : top i = b
    · exact hi ▸ hz.2.1.2
    · have h := hz.1.1.2
      change z.1 < upperTime i at h
      simpa only [upperTime, ite_eq_right hi] using h.le
  have hCover : S ⊆ ⋃ i, W i :=
    fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hCenter ⟨z, hz⟩⟩
  let B (i : S) : ℝ := C * (r i) ^ (-(d : ℝ) / 2)
  let G (i : S) (z w : SpaceTime d) :=
    (‖z.2 - w.2‖ / r i) ^ β + (|z.1 - w.1| / (r i) ^ (2 * s)) ^ (β / (2 * s))
  have hCharts (i : S) (g : L) :=
    hChart a b (top i) i.val.2 (r i) (hr i) (hStart i) (hTop i)
      K hK (u g) ‖g‖ (norm_nonneg _) (hWeak g) (hSecBound g)
  choose v hRep hHeight hPair using hCharts
  have hGlue (g : L) :
      ∃ U : SpaceTime d → ℝ, IsContinuousRepresentativeOn S (u g) U ∧
        ∀ i, EqOn U (v i g) (W i ∩ S) :=
    continuousRepresentative_glue_relative_openCover
      (measurableSet_Ioc.prod MeasurableSet.univ)
      (closedTop_prod_subset_closure_interior a b univ isOpen_univ)
      W hW hCover (u g) (fun i => v i g)
      (fun i => continuousRepresentative_restrict (hWD i) (hRep i g))
  choose U hU hAgree using hGlue
  have hSections (t : ℝ) (ht : t ∈ J) (g : L) :
      (fun x => U g (t, x)) =ᵐ[volume] (E t ht g : Space d → ℝ) := by
    have hAlign := continuous_evolution_sections_eq_on hab
      (univ : Set (Space d)) isOpen_univ J Ioo_subset_Ioc_self Ioc_subset_Icc_self
    rw [Measure.restrict_univ] at hAlign
    have hUrep : U g =ᵐ[volume.restrict (Ioo a b ×ˢ univ)] u g :=
      ae_restrict_of_ae_restrict_of_subset (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl)
        (hU g).2.symm
    have hAligned := hAlign (h g) ((hCont g).mono Ioc_subset_Icc_self)
      (u g) (U g) (hU g).1 hUrep (hTrace g) t ht
    rw [← hE g t ht]
    exact hAligned.1.trans (hTrace g t ht).symm
  have hB (i : S) : 0 ≤ B i :=
    mul_nonneg hC.le (Real.rpow_nonneg (hr i).le _)
  have hPoint (i : S) (g : L) : ‖U g i.val‖ ≤ B i * ‖g‖ := by
    have hi : i.val ∈ W i ∩ S := ⟨hCenter i, i.property⟩
    rw [Real.norm_eq_abs, hAgree g i hi]
    exact hHeight i g i.val (hWD i hi)
  have hMakeEval := continuous_sections_point_evaluation_exists (univ : Set (Space d))
    isOpen_univ J
  rw [Measure.restrict_univ] at hMakeEval
  obtain ⟨ev, hEval⟩ := hMakeEval (fun t ht => (E t ht).toLinearMap) U
    (fun g => (hU g).1) hSections
    (fun z hz => ⟨B ⟨z, hz⟩, hB ⟨z, hz⟩, hPoint ⟨z, hz⟩⟩)
  refine ⟨ev, ?_, ?_, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro i
    have hi : i.val ∈ W i ∩ S := ⟨hCenter i, i.property⟩
    have hNear : ∀ᶠ j : S in 𝓝 i, j.val ∈ W i :=
      ((continuous_subtypeVal : Continuous (fun j : S => j.val)).tendsto i).eventually
        ((hW i).mem_nhds (hCenter i))
    have hG : Continuous (fun j : S => G i j.val i.val) := by
      have hTime : Continuous (fun j : S => j.val.1 - i.val.1) :=
        (continuous_fst.comp continuous_subtypeVal).sub continuous_const
      have hSpace : Continuous (fun j : S => j.val.2 - i.val.2) :=
        (continuous_snd.comp continuous_subtypeVal).sub continuous_const
      exact ((Real.continuous_rpow_const hβ.le).comp (hSpace.norm.div_const (r i))).add
        ((Real.continuous_rpow_const (div_nonneg hβ.le (by positivity))).comp
          ((continuous_abs.comp hTime).div_const ((r i) ^ (2 * s))))
    have hβt : 0 < β / (2 * s) := div_pos hβ (by positivity)
    have hGzero : G i i.val i.val = 0 := by
      simp [G, hβ.ne', hβt.ne']
    have hDiff : ∀ᶠ j : S in 𝓝 i, ‖ev j - ev i‖ ≤ B i * G i j.val i.val := by
      filter_upwards [hNear] with j hj
      have hjS : j.val ∈ W i ∩ S := ⟨hj, j.property⟩
      have hGnonneg : 0 ≤ G i j.val i.val := by
        dsimp only [G]
        exact add_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) (hr i).le) _)
          (Real.rpow_nonneg (div_nonneg (abs_nonneg _) (hp i).le) _)
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (hB i) hGnonneg)
      intro g
      calc
        ‖(ev j - ev i) g‖ = |v i g j.val - v i g i.val| := by
          rw [_root_.sub_apply, hEval j g, hEval i g,
            hAgree g i hjS, hAgree g i hi, Real.norm_eq_abs]
        _ ≤ B i * ‖g‖ * G i j.val i.val :=
          hPair i g j.val (hWD i hjS) i.val (hWD i hi)
        _ = (B i * G i j.val i.val) * ‖g‖ := by ring
    have hLim : Tendsto (fun j : S => B i * G i j.val i.val) (𝓝 i) (𝓝 0) := by
      have h : Continuous (fun j : S => B i * G i j.val i.val) := continuous_const.mul hG
      simpa only [hGzero, mul_zero] using h.tendsto i
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hDiff hLim)
  · intro t ht g
    filter_upwards [hSections t ht g] with x hx
    exact (hEval ⟨(t, x), ⟨ht, mem_univ x⟩⟩ g).trans hx
  · intro i
    apply ContinuousLinearMap.opNorm_le_bound _ (hB i)
    intro g
    rw [hEval i g]
    exact hPoint i g

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
