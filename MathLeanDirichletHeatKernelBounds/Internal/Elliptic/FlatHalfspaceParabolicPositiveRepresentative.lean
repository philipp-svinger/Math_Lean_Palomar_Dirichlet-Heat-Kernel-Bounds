/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FlatHalfspaceParabolicDepthHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicDepthGeometry
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives

/-! Compatibility of the positive-side parabolic representatives on the
open interior depth patches. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

/-- Glue the actual interior representatives within the positive cap,
preserving every pair estimate on its open depth patch. -/
theorem parabolic_flat_halfspace_positive_representative_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ θ τ ρ C : ℝ, 0 < θ ∧ θ ≤ 1 / 8 ∧ 0 < τ ∧ τ ≤ 1 / 4 ∧ 0 < ρ ∧ ρ ≤ 1 / 4 ∧ 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (ν : Space d), ‖ν‖ = 1 →
      let H := {x | 0 < inner ℝ x ν}
      let I := Ioo (-1 : ℝ) 0
      let A := Ioo (-1 / 8 : ℝ) 0 ×ˢ (H ∩ ball (0 : Space d) (1 / 32))
      ∀ (u : SpaceTime d → ℝ),
      IsWeakSolution s (fun _ => K₀) I (H ∩ ball 0 1) u 0 →
      u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ (ball 0 1 \ H))] 0 →
      ∀ (M T : ℝ), 0 ≤ M → 0 ≤ T →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ ball (0 : Space d) (3 / 4)),
        |u z| ≤ M) →
      (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        weightedTailNorm s (fun x => u (t, x)) ≤ ENNReal.ofReal T) →
      ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn A u v ∧
        ∀ x ∈ H ∩ ball (0 : Space d) (1 / 32), ∀ t₀ ∈ Ioo (-1 / 4 : ℝ) 0,
        let R := θ * inner ℝ x ν
        let Q := Ioo (t₀ - τ * R ^ (2 * s)) t₀ ×ˢ ball x (ρ * R)
        ∀ z ∈ A ∩ Q, ∀ w ∈ A ∩ Q, |v z - v w| ≤ C * (M + T) *
          (‖z.2 - w.2‖ ^ s + |z.1 - w.1| ^ (1 / 2 : ℝ)) := by
  classical
  obtain ⟨θ, τ, ρ, C, hθ, hθ₈, hτ, hτ₄, hρ, hρ₄, hC, hDepth⟩ :=
    parabolic_flat_halfspace_depth_holder_exists hd hs hs₁ hlower hupper
  obtain ⟨ε, hε, _, hClose⟩ := exists_parabolic_depth_close_patch (d := d) hs hτ hρ
  refine ⟨θ, τ, ρ, C, hθ, hθ₈, hτ, hτ₄, hρ, hρ₄, hC, ?_⟩
  intro K₀ hK htrans ν hν H I A u hu hZero M T hM hT hAmp hTail
  let J := Ioo (-1 / 4 : ℝ) 0
  let S := H ∩ ball (0 : Space d) (1 / 32)
  let Idx := {z : SpaceTime d // z ∈ J ×ˢ S}
  let R (i : Idx) := θ * inner ℝ i.val.2 ν
  let Q (i : Idx) := Ioc (i.val.1 - τ * R i ^ (2 * s)) i.val.1 ×ˢ ball i.val.2 (ρ * R i)
  let U (i : Idx) := A ∩
    (Ioo (i.val.1 - τ * R i ^ (2 * s)) i.val.1 ×ˢ ball i.val.2 (ρ * R i))
  have hH : IsOpen H := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hA : IsOpen A := isOpen_Ioo.prod (hH.inter isOpen_ball)
  have hU (i : Idx) : IsOpen (U i) :=
    hA.inter (isOpen_Ioo.prod isOpen_ball)
  have hUQ (i : Idx) : U i ⊆ Q i := inter_subset_right.trans
    (prod_mono_left Ioo_subset_Ioc_self)
  have hQQ (i : Idx) : MeasurableSet (Q i) := measurableSet_Ioc.prod measurableSet_ball
  have hLocal (i : Idx) : ∃ v : Q i → ℝ, Continuous v ∧
      (∀ᵐ z : Q i ∂(volume : Measure (SpaceTime d)).comap
        (Subtype.val : Q i → SpaceTime d), u z.val = v z) ∧
      ∀ z w : Q i, |v z - v w| ≤ C * (M + T) *
        (‖z.val.2 - w.val.2‖ ^ s + |z.val.1 - w.val.1| ^ (1 / 2 : ℝ)) :=
    hDepth K₀ hK htrans ν hν u hu hZero M T hM hT hAmp hTail
      i.val.2 i.property.2 i.val.1 i.property.1
  let v (i : Idx) := Classical.choose (hLocal i)
  have hv (i : Idx) := Classical.choose_spec (hLocal i)
  let g (i : Idx) (z : SpaceTime d) := if hz : z ∈ Q i then v i ⟨z, hz⟩ else 0
  have hg (i : Idx) : IsContinuousRepresentativeOn (U i) u (g i) := by
    have hDom : (Q i).domRestrict (g i) = v i := by
      funext z
      change g i z.val = v i z
      exact dite_eq_left z.property
    have hGCont : ContinuousOn (g i) (Q i) :=
      continuousOn_iff_continuous_domRestrict.mpr (hDom.symm ▸ (hv i).1)
    have hGEq : u =ᵐ[volume.restrict (Q i)] g i := by
      apply (ae_restrict_iff_subtype (hQQ i)).2
      filter_upwards [(hv i).2.1] with z hz
      have hgZ : g i z.val = v i z := dite_eq_left z.property
      exact hz.trans hgZ.symm
    exact ⟨hGCont.mono (hUQ i), ae_restrict_of_ae_restrict_of_subset (hUQ i) hGEq⟩
  have hCover : A ⊆ ⋃ i, U i := by
    intro z hz
    have hzPos : 0 < inner ℝ z.2 ν := hz.2.1
    let R₀ := θ * inner ℝ z.2 ν
    have hr : 0 < R₀ := mul_pos hθ hzPos
    obtain ⟨b, hb, hB, _⟩ := hClose R₀ hr z.1 hz.1 z.1 hz.1 z.2 z.2
      (by rw [sub_self, norm_zero]; exact mul_pos hε hr)
      (by rw [sub_self, abs_zero]; exact Real.rpow_pos_of_pos (mul_pos hε hr) _)
    let i : Idx := ⟨(b, z.2), hb, hz.2⟩
    exact mem_iUnion.mpr ⟨i, hz, hB⟩
  obtain ⟨w, hw, hAgree⟩ := continuousRepresentative_glue_openCover U hU
    (fun _ => inter_subset_left) hCover u g hg
  refine ⟨w, hw, ?_⟩
  intro x hx t₀ ht₀ R₀ Q₀ z hz y hy
  let i : Idx := ⟨(t₀, x), ht₀, hx⟩
  have hzU : z ∈ U i := hz
  have hyU : y ∈ U i := hy
  have hzQ := hUQ i hzU
  have hyQ := hUQ i hyU
  rw [hAgree i hzU, hAgree i hyU, show g i z = v i ⟨z, hzQ⟩ from dite_eq_left hzQ,
    show g i y = v i ⟨y, hyQ⟩ from dite_eq_left hyQ]
  exact (hv i).2.2 ⟨z, hzQ⟩ ⟨y, hyQ⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
