/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Continuous representatives across the zero boundary of a forced half-line. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped Topology

section Gluing

variable {X : Type*} [TopologicalSpace X] [HereditarilyLindelofSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]

/-- Glue local representatives by uniqueness and use a countable subcover for a.e. equality. -/
private theorem glue_open_representatives {A : Set X} {u : X → ℝ}
    (hLocal : ∀ x ∈ A, ∃ (U : Set X) (w : X → ℝ),
      IsOpen U ∧ x ∈ U ∧ U ⊆ A ∧ ContinuousOn w U ∧ u =ᵐ[μ.restrict U] w) :
    ∃ v : X → ℝ, ContinuousOn v A ∧ u =ᵐ[μ.restrict A] v ∧
      ∀ x ∉ A, v x = 0 := by
  classical
  have hAt (x : A) := hLocal x.val x.property
  choose U w hU hmem hsub hw hrep using hAt
  let v (x : X) : ℝ := if hx : x ∈ A then w ⟨x, hx⟩ x else 0
  have hpatch (i : A) : EqOn v (w i) (U i) := by
    intro x hx
    have hxA := hsub i hx
    let j : A := ⟨x, hxA⟩
    have hj : x ∈ U j := hmem j
    have hleft : u =ᵐ[μ.restrict (U j ∩ U i)] w j := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_left : U j ∩ U i ⊆ U j) (hrep j)
    have hright : u =ᵐ[μ.restrict (U j ∩ U i)] w i := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_right : U j ∩ U i ⊆ U i) (hrep i)
    have hagree := Measure.eqOn_open_of_ae_eq (hleft.symm.trans hright)
      ((hU j).inter (hU i)) ((hw j).mono inter_subset_left) ((hw i).mono inter_subset_right)
    calc
      v x = w j x := by simp only [v, dite_eq_left hxA, j]
      _ = w i x := hagree ⟨hj, hx⟩
  refine ⟨v, ?_, ?_, fun x hx => by simp only [v, dite_eq_right hx]⟩
  · intro x hx
    let i : A := ⟨x, hx⟩
    exact (((hw i).congr (hpatch i)).continuousAt
      ((hU i).mem_nhds (hmem i))).continuousWithinAt
  · have hcover : A ⊆ ⋃ i, U i := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
    have hL : IsLindelof A := HereditarilyLindelofSpace.isLindelof A
    obtain ⟨J, hJ, hcoverJ⟩ := hL.elim_countable_subcover U hU hcover
    apply ae_restrict_of_ae_restrict_of_subset hcoverJ
    apply (ae_eq_restrict_biUnion_iff U hJ u v).mpr
    intro i _
    exact (hrep i).trans ((hpatch i).symm.aeEq_restrict (hU i).measurableSet)

/-- The positive-side representative extends by zero through the zero level of the coordinate. -/
private theorem boundary_representative {A : Set X} (hA : IsOpen A)
    {t u : X → ℝ} (ht : Continuous t) {s δ P : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hzero : u =ᵐ[μ.restrict (t ⁻¹' Iic 0)] 0)
    (hheight : ∀ᵐ x ∂μ.restrict (t ⁻¹' Ioo 0 δ), |u x| ≤ P * (t x) ^ s)
    (hLocal : ∀ x ∈ A ∩ (t ⁻¹' Ioi 0), ∃ (U : Set X) (w : X → ℝ),
      IsOpen U ∧ x ∈ U ∧ U ⊆ A ∩ (t ⁻¹' Ioi 0) ∧ ContinuousOn w U ∧
        u =ᵐ[μ.restrict U] w) :
    ∃ v : X → ℝ, ContinuousOn v A ∧ u =ᵐ[μ.restrict A] v ∧
      ∀ x, t x ≤ 0 → v x = 0 := by
  let D := A ∩ (t ⁻¹' Ioi 0)
  let B := D ∩ (t ⁻¹' Iio δ)
  have hD : IsOpen D := hA.inter (isOpen_Ioi.preimage ht)
  have hB : IsOpen B := hD.inter (isOpen_Iio.preimage ht)
  obtain ⟨v, hv, huv, hvzero⟩ := glue_open_representatives (μ := μ) hLocal
  have hnonpos (x : X) (hx : t x ≤ 0) : v x = 0 :=
    hvzero x (fun h => (not_lt_of_ge hx) h.2)
  let g (x : X) : ℝ := P * (max (t x) 0) ^ s
  have hg : Continuous g :=
    ((Real.continuous_rpow_const hs.le).comp (ht.max continuous_const)).const_mul P
  have hgzero (x : X) (hx : t x ≤ 0) : g x = 0 := by
    simp only [g, max_eq_right hx, Real.zero_rpow hs.ne', mul_zero]
  have hBsub : B ⊆ t ⁻¹' Ioo 0 δ := fun _ hx => ⟨hx.1.2, hx.2⟩
  have hBae : (fun x => max ‖v x‖ (g x)) =ᵐ[μ.restrict B] g := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBsub hheight,
      ae_restrict_of_ae_restrict_of_subset (inter_subset_left : B ⊆ D) huv,
      ae_restrict_mem hB.measurableSet] with x hheightx hux hx
    have hxpos : 0 < t x := hx.1.2
    apply max_eq_right
    simpa only [Real.norm_eq_abs, ← hux, g, max_eq_left hxpos.le] using hheightx
  have hMax : ContinuousOn (fun x => max ‖v x‖ (g x)) B := by
    apply continuousOn_of_forall_continuousAt
    intro x hx
    have hvx : Tendsto (fun y => ‖v y‖) (𝓝 x) (𝓝 ‖v x‖) :=
      (hv.continuousAt (hD.mem_nhds hx.1)).norm
    exact hvx.max (hg.tendsto x)
  have hBeq := Measure.eqOn_open_of_ae_eq hBae hB hMax hg.continuousOn
  have hBbound (x : X) (hx : x ∈ B) : ‖v x‖ ≤ g x :=
    (le_max_left ‖v x‖ (g x)).trans_eq (hBeq hx)
  refine ⟨v, ?_, ?_, hnonpos⟩
  · apply continuousOn_of_forall_continuousAt
    intro x hx
    by_cases hpos : 0 < t x
    · exact hv.continuousAt (hD.mem_nhds ⟨hx, hpos⟩)
    · have htx := le_of_not_gt hpos
      have hnear : ∀ᶠ y in 𝓝 x, ‖v y‖ ≤ g y := by
        filter_upwards [hA.mem_nhds hx,
          (isOpen_Iio.preimage ht).mem_nhds (show t x < δ from htx.trans_lt hδ)]
          with y hyA hyδ
        by_cases hy : 0 < t y
        · exact hBbound y ⟨⟨hyA, hy⟩, hyδ⟩
        · simp only [hnonpos y (le_of_not_gt hy), hgzero y (le_of_not_gt hy), norm_zero, le_refl]
      have hg0 : Tendsto g (𝓝 x) (𝓝 0) := hg.tendsto' x 0 (hgzero x htx)
      have hv0 : Tendsto v (𝓝 x) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr
          (squeeze_zero' (Eventually.of_forall fun y => norm_nonneg (v y)) hnear hg0)
      simpa only [ContinuousAt, hnonpos x htx] using hv0
  · apply (ae_restrict_iff' hA.measurableSet).mpr
    filter_upwards [ae_imp_of_ae_restrict huv, ae_imp_of_ae_restrict hzero] with x hxpos hxzero hx
    by_cases hpos : 0 < t x
    · exact hxpos ⟨hx, hpos⟩
    · have htx := le_of_not_gt hpos
      rw [hnonpos x htx]
      exact hxzero htx

end Gluing

/-- Representatives on arbitrarily large intervals determine a global continuous
representative of the same scalar profile. -/
theorem continuous_representative_of_centered_intervals {u : ℝ → ℝ}
    (hrep : ∀ R : ℝ, 0 < R → ∃ w : ℝ → ℝ,
      ContinuousOn w (Ioo (-R) R) ∧ u =ᵐ[volume.restrict (Ioo (-R) R)] w) :
    ∃ v : ℝ → ℝ, Continuous v ∧ u =ᵐ[volume] v := by
  have hlocal (x : ℝ) (_hx : x ∈ (univ : Set ℝ)) :
      ∃ (U : Set ℝ) (w : ℝ → ℝ),
        IsOpen U ∧ x ∈ U ∧ U ⊆ univ ∧ ContinuousOn w U ∧ u =ᵐ[volume.restrict U] w := by
    obtain ⟨w, hw, heq⟩ := hrep (|x| + 1) (by positivity)
    have hx' : x ∈ Ioo (-(|x| + 1)) (|x| + 1) := by
      constructor <;> linarith [le_abs_self x, neg_abs_le x]
    exact ⟨_, w, isOpen_Ioo, hx', subset_univ _, hw, heq⟩
  obtain ⟨v, hv, huv, _⟩ := glue_open_representatives hlocal
  exact ⟨v, continuousOn_univ.mp hv, by simpa only [Measure.restrict_univ] using huv⟩

/-- Local continuous representatives and signed essential height give one representative on the
scalar interval, with pointwise zero values on the nonpositive half-line. -/
theorem scalar_halfline_boundary_representative {u : ℝ → ℝ} {s δ P : ℝ}
    (hs : 0 < s) (_hs₁ : s < 1) (hδ : 0 < δ)
    (_huMeas : AEMeasurable u volume)
    (hzero : u =ᵐ[volume.restrict (Iic 0)] 0)
    (hheight : ∀ᵐ x ∂volume.restrict (Ioo 0 δ), |u x| ≤ P * x ^ s)
    (hLocal : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ (r : ℝ) (w : ℝ → ℝ), 0 < r ∧
      ContinuousOn w (ball x r) ∧ u =ᵐ[volume.restrict (ball x r)] w) :
    ∃ v : ℝ → ℝ, ContinuousOn v (Ioo (-1) 1) ∧ u =ᵐ[volume.restrict (Ioo (-1) 1)] v ∧
      ∀ x ≤ 0, v x = 0 := by
  apply boundary_representative (μ := volume) (A := Ioo (-1) 1)
    isOpen_Ioo (t := id) continuous_id hs hδ hzero hheight
  intro x hx
  have hxpos : 0 < x := hx.2
  obtain ⟨r, w, hr, hw, huw⟩ := hLocal x ⟨hxpos, hx.1.2⟩
  let D := Ioo (-1 : ℝ) 1 ∩ (id ⁻¹' Ioi 0)
  refine ⟨ball x r ∩ D, w, isOpen_ball.inter (isOpen_Ioo.inter (isOpen_Ioi.preimage continuous_id)),
    ⟨mem_ball_self hr, hx⟩, inter_subset_right, hw.mono inter_subset_left, ?_⟩
  exact ae_restrict_of_ae_restrict_of_subset inter_subset_left huw

/-- The same representative construction on the carrier used by the stationary weak equation. -/
theorem spaceOne_halfline_boundary_representative {u : Space 1 → ℝ} {s δ P : ℝ}
    (hs : 0 < s) (_hs₁ : s < 1) (hδ : 0 < δ)
    (_huMeas : AEMeasurable u volume)
    (hzero : u =ᵐ[volume.restrict {x : Space 1 | x 0 ≤ 0}] 0)
    (hheight : ∀ᵐ x ∂volume.restrict {x : Space 1 | 0 < x 0 ∧ x 0 < δ},
      |u x| ≤ P * (x 0) ^ s)
    (hLocal : ∀ x ∈ ball (0 : Space 1) 1, 0 < x 0 →
      ∃ (r : ℝ) (w : Space 1 → ℝ), 0 < r ∧ ContinuousOn w (ball x r) ∧
        u =ᵐ[volume.restrict (ball x r)] w) :
    ∃ v : Space 1 → ℝ, ContinuousOn v (ball (0 : Space 1) 1) ∧
      u =ᵐ[volume.restrict (ball (0 : Space 1) 1)] v ∧ ∀ x, x 0 ≤ 0 → v x = 0 := by
  let t (x : Space 1) : ℝ := x 0
  have ht : Continuous t := PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0
  apply boundary_representative (μ := volume) (A := ball (0 : Space 1) 1)
    isOpen_ball ht hs hδ hzero hheight
  intro x hx
  obtain ⟨r, w, hr, hw, huw⟩ := hLocal x hx.1 hx.2
  let D := ball (0 : Space 1) 1 ∩ (t ⁻¹' Ioi 0)
  refine ⟨ball x r ∩ D, w, isOpen_ball.inter (isOpen_ball.inter (isOpen_Ioi.preimage ht)),
    ⟨mem_ball_self hr, hx⟩, inter_subset_right, hw.mono inter_subset_left, ?_⟩
  exact ae_restrict_of_ae_restrict_of_subset inter_subset_left huw

/-- Multiplication by a continuous cutoff with topological support in the open representative
region gives a globally continuous representative of the original product. -/
theorem continuous_cutoff_representative {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {A : Set X} {η u v : X → ℝ} (hA : IsOpen A) (hη : Continuous η)
    (hsupp : tsupport η ⊆ A) (hv : ContinuousOn v A)
    (huv : u =ᵐ[μ.restrict A] v) :
    Continuous (fun x => η x * v x) ∧
      (fun x => η x * u x) =ᵐ[μ] (fun x => η x * v x) := by
  constructor
  · apply continuous_of_tsupport
    intro x hx
    exact hη.continuousAt.mul (hv.continuousAt
      (hA.mem_nhds (hsupp (tsupport_mul_subset_left (f := η) (g := v) hx))))
  · filter_upwards [(ae_restrict_iff' hA.measurableSet).mp huv] with x hx
    by_cases hxs : x ∈ Function.support η
    · rw [hx (hsupp (subset_tsupport η hxs))]
    · have hηx : η x = 0 := by
        by_contra h
        exact hxs (Function.mem_support.mpr h)
      simp only [hηx, zero_mul]

/-- The actual unit `ballCutoff` product in the buffered cutoff weak form has a global
continuous representative on `Space 1`. -/
theorem spaceOne_ballCutoff_representative {u v : Space 1 → ℝ}
    (hv : ContinuousOn v (ball (0 : Space 1) 1))
    (huv : u =ᵐ[volume.restrict (ball (0 : Space 1) 1)] v) :
    let η : Space 1 → ℝ := ballCutoff 0 1 zero_lt_one
    Continuous (fun x => η x * v x) ∧
      (fun x => η x * u x) =ᵐ[volume] (fun x => η x * v x) := by
  dsimp only
  refine continuous_cutoff_representative isOpen_ball
    (ballCutoff_contDiff (0 : Space 1) 1 zero_lt_one).continuous ?_ hv huv
  change closure (Function.support (ballCutoff (0 : Space 1) 1 zero_lt_one)) ⊆ ball 0 1
  rw [ballCutoff_support]
  exact closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
