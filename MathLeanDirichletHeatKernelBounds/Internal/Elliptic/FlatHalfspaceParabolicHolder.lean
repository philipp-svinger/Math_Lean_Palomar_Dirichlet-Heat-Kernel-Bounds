/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FlatHalfspaceParabolicPositiveRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicDepthGeometry
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Sharp joint parabolic Hölder continuity across the flat boundary. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

private theorem continuousOn_of_parabolic_pair_power
    {d : ℕ} {s C : ℝ} (hs : 0 < s) (A : Set (SpaceTime d)) (v : SpaceTime d → ℝ)
    (hp : ∀ z ∈ A, ∀ w ∈ A, |v z - v w| ≤ C *
      (‖z.2 - w.2‖ ^ s + |z.1 - w.1| ^ (1 / 2 : ℝ))) : ContinuousOn v A := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_iff_continuousAt.mpr
  intro z
  let F : A → ℝ := fun w => C * (‖w.val.2 - z.val.2‖ ^ s + |w.val.1 - z.val.1| ^ (1 / 2 : ℝ))
  have hx : Continuous (fun w : A => ‖w.val.2 - z.val.2‖ ^ s) :=
    (((continuous_snd.comp continuous_subtypeVal).sub continuous_const).norm).rpow_const
      (fun _ => Or.inr hs.le)
  have ht : Continuous (fun w : A => |w.val.1 - z.val.1| ^ (1 / 2 : ℝ)) :=
    (((continuous_fst.comp continuous_subtypeVal).sub continuous_const).abs).rpow_const
      (fun _ => Or.inr (by norm_num))
  have hF : Continuous F := continuous_const.mul (hx.add ht)
  have hF₀ : F z = 0 := by
    simp only [F, sub_self, norm_zero, abs_zero, Real.zero_rpow hs.ne',
      Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), add_zero, mul_zero]
  have hLim : Tendsto F (𝓝 z) (𝓝 0) := by rw [← hF₀]; exact hF.tendsto z
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := (0 : ℝ))) hLim (fun _ => dist_nonneg)
  intro w
  change dist (v w.val) (v z.val) ≤ F w
  rw [Real.dist_eq]
  exact hp w.val w.property z.val z.property

/-- For homogeneous weak data on the flat unit cap, the same continuous
representative has the sharp spatial s and temporal one-half pair bound
all the way across the plane in a fixed smaller open cylinder. -/
theorem parabolic_homogeneous_flat_halfspace_holder_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (ν : Space d), ‖ν‖ = 1 →
      let H := {x | 0 < inner ℝ x ν}
      let I := Ioo (-1 : ℝ) 0
      let Q := Ioo (-1 / 8 : ℝ) 0 ×ˢ ball (0 : Space d) (1 / 32)
      ∀ (u : SpaceTime d → ℝ),
      IsWeakSolution s (fun _ => K₀) I (H ∩ ball 0 1) u 0 →
      u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ (ball 0 1 \ H))] 0 →
      ∀ (M T : ℝ), 0 ≤ M → 0 ≤ T →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ ball (0 : Space d) (3 / 4)),
        |u z| ≤ M) →
      (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        weightedTailNorm s (fun x => u (t, x)) ≤ ENNReal.ofReal T) →
      ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn Q u v ∧
        (∀ z ∈ Q, inner ℝ z.2 ν ≤ 0 → v z = 0) ∧
        ∀ z ∈ Q, ∀ w ∈ Q, |v z - v w| ≤ C * (M + T) *
          (‖z.2 - w.2‖ ^ s + |z.1 - w.1| ^ (1 / 2 : ℝ)) := by
  classical
  obtain ⟨θ, τ, ρ, B, hθ, _, hτ, _, hρ, _, hB, hPosRep⟩ :=
    parabolic_flat_halfspace_positive_representative_exists hd hs hs₁ hlower hupper
  obtain ⟨ε, hε, _, hClose⟩ := exists_parabolic_depth_close_patch (d := d) hs hτ hρ
  obtain ⟨A, hA, hPower⟩ := parabolic_homogeneous_flat_halfspace_boundary_power_exists
    hd hs hs₁ hlower hupper
  let S := 2 / (ε * θ) ^ s + 1
  have hS : 1 ≤ S := le_add_of_nonneg_left (by positivity)
  let C := max B (A * S)
  have hC : 0 < C := hB.trans_le (le_max_left _ _)
  have hAC : A ≤ C := by
    calc
      A = A * 1 := (mul_one _).symm
      _ ≤ A * S := mul_le_mul_of_nonneg_left hS hA.le
      _ ≤ C := le_max_right _ _
  refine ⟨C, hC, ?_⟩
  intro K₀ hK htrans ν hν H I Q u hu huZero M T hM hT hAmp hTail
  let J := Ioo (-1 / 8 : ℝ) 0
  let P := J ×ˢ (H ∩ ball (0 : Space d) (1 / 32))
  let M₀ := M + T
  have hM₀ : 0 ≤ M₀ := add_nonneg hM hT
  have hH : IsOpen H := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hP : IsOpen P := isOpen_Ioo.prod (hH.inter isOpen_ball)
  have hQ : IsOpen Q := isOpen_Ioo.prod isOpen_ball
  have hPQ : P ⊆ Q := prod_mono_right inter_subset_right
  obtain ⟨w, hw, hPatch⟩ := hPosRep K₀ hK htrans ν hν u hu huZero M T hM hT hAmp hTail
  let G : SpaceTime d → ℝ := fun z => A * M₀ * (inner ℝ z.2 ν) ^ s
  have hG : Continuous G := continuous_const.mul
    (((continuous_snd.inner continuous_const)).rpow_const (fun _ => Or.inr hs.le))
  have hBndAE : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict P, |w z| ≤ G z := by
    have hSub : P ⊆ Ioo (-1 / 2 : ℝ) 0 ×ˢ (H ∩ ball (0 : Space d) (1 / 8)) :=
      prod_mono (Ioo_subset_Ioo_left (by norm_num))
        (inter_subset_inter_right H (ball_subset_ball (by norm_num)))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSub
      (hPower K₀ hK htrans ν hν u hu huZero M T hM hT hAmp hTail), hw.2] with z hz hwz
    rw [← hwz]
    exact hz
  have hMax : (fun z => max (|w z|) (G z)) =ᵐ[volume.restrict P] G := by
    filter_upwards [hBndAE] with z hz
    exact max_eq_right hz
  have hBoundEq := Measure.eqOn_of_ae_eq hMax
    ((continuous_abs.comp_continuousOn hw.1).sup hG.continuousOn) hG.continuousOn
    (by rw [hP.interior_eq]; exact subset_closure)
  have hBound : ∀ z ∈ P, |w z| ≤ G z := fun _ hz => max_eq_right_iff.mp (hBoundEq hz)
  let v := P.indicator w
  have hvIn (z : SpaceTime d) (hz : z ∈ P) : v z = w z := indicator_of_mem hz _
  have hvOut (z : SpaceTime d) (hz : z ∉ P) : v z = 0 := indicator_of_notMem hz _
  have hvZero : ∀ z ∈ Q, inner ℝ z.2 ν ≤ 0 → v z = 0 := by
    intro z _ hz
    exact hvOut z (fun h => (not_lt_of_ge hz) (show 0 < inner ℝ z.2 ν from h.2.1))
  have hRep : u =ᵐ[(volume : Measure (SpaceTime d)).restrict Q] v := by
    apply ae_of_ae_restrict_of_ae_restrict_compl P
    · rw [Measure.restrict_restrict hP.measurableSet, inter_eq_left.mpr hPQ]
      filter_upwards [hw.2, ae_restrict_mem hP.measurableSet] with z hzw hzp
      exact hzw.trans (hvIn z hzp).symm
    · rw [Measure.restrict_restrict hP.measurableSet.compl, inter_comm, ← sdiff_eq]
      have hSub : Q \ P ⊆ I ×ˢ (ball (0 : Space d) 1 \ H) := by
        intro z hz
        refine ⟨(Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ -1 / 8)) hz.1.1,
          ball_subset_ball (by norm_num : (1 / 32 : ℝ) ≤ 1) hz.1.2, ?_⟩
        exact fun h => hz.2 ⟨hz.1.1, h, hz.1.2⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hSub huZero,
        ae_restrict_mem (hQ.measurableSet.diff hP.measurableSet)] with z hz hzp
      exact (show u z = 0 from hz).trans (hvOut z hzp.2).symm
  have hPairPos (z y : SpaceTime d) (hz : z ∈ P) (hy : y ∈ P)
      :
      |v z - v y| ≤ C * M₀ * (‖z.2 - y.2‖ ^ s + |z.1 - y.1| ^ (1 / 2 : ℝ)) := by
    let δ := inner ℝ z.2 ν
    let δ' := inner ℝ y.2 ν
    let X := ‖z.2 - y.2‖
    let T' := |z.1 - y.1|
    let R := θ * δ
    have hδ : 0 < δ := hz.2.1
    have hδ' : 0 < δ' := hy.2.1
    have hR : 0 < R := mul_pos hθ hδ
    have hGap : 0 ≤ X ^ s + T' ^ (1 / 2 : ℝ) :=
      add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [hvIn z hz, hvIn y hy]
    by_cases hNear : X < ε * R ∧ T' < (ε * R) ^ (2 * s)
    · obtain ⟨b, hb, hzB, hyB⟩ := hClose R hR z.1 hz.1 y.1 hy.1 z.2 y.2 hNear.1 hNear.2
      have h := hPatch z.2 hz.2 b hb z ⟨hz, hzB⟩ y ⟨hy, hyB⟩
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hM₀) hGap)
    · have hFar : (ε * θ) * δ ≤ X ∨ ((ε * θ) * δ) ^ (2 * s) ≤ T' := by
        rw [mul_assoc]
        rcases not_and_or.mp hNear with h | h
        · exact Or.inl (le_of_not_gt h)
        · exact Or.inr (le_of_not_gt h)
      have hΔ : δ' ≤ δ + X := by
        have h := neg_le_of_abs_le (abs_real_inner_le_norm (z.2 - y.2) ν)
        rw [hν, mul_one, inner_sub_left] at h
        change -X ≤ δ - δ' at h
        linarith only [h]
      have hCoeff : δ ^ s + (δ') ^ s ≤ S * (X ^ s + T' ^ (1 / 2 : ℝ)) :=
        parabolic_depth_pair_power_le_of_far hs hs₁.le (mul_pos hε hθ) hδ.le hδ'.le
          (norm_nonneg _) (abs_nonneg _) hΔ hFar
      calc
        _ ≤ |w z| + |w y| := abs_sub _ _
        _ ≤ A * M₀ * δ ^ s + A * M₀ * (δ') ^ s := add_le_add (hBound z hz) (hBound y hy)
        _ = A * M₀ * (δ ^ s + (δ') ^ s) := (mul_add _ _ _).symm
        _ ≤ A * M₀ * (S * (X ^ s + T' ^ (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hCoeff (mul_nonneg hA.le hM₀)
        _ = (A * S) * M₀ * (X ^ s + T' ^ (1 / 2 : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hM₀) hGap
  have hPairOutside (z y : SpaceTime d) (hz : z ∈ P) (hy : y ∈ Q) (hyOut : y ∉ P) :
      |v z - v y| ≤ C * M₀ * (‖z.2 - y.2‖ ^ s + |z.1 - y.1| ^ (1 / 2 : ℝ)) := by
    rw [hvIn z hz, hvOut y hyOut, sub_zero]
    have hδ : 0 < inner ℝ z.2 ν := hz.2.1
    have hyδ : inner ℝ y.2 ν ≤ 0 := le_of_not_gt (fun h => hyOut ⟨hy.1, h, hy.2⟩)
    have h := le_of_abs_le (abs_real_inner_le_norm (z.2 - y.2) ν)
    rw [hν, mul_one, inner_sub_left] at h
    have hδX : inner ℝ z.2 ν ≤ ‖z.2 - y.2‖ := by linarith only [h, hyδ]
    calc
      _ ≤ G z := hBound z hz
      _ ≤ A * M₀ * ‖z.2 - y.2‖ ^ s :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le hδX hs.le) (mul_nonneg hA.le hM₀)
      _ ≤ C * M₀ * ‖z.2 - y.2‖ ^ s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAC hM₀)
          (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)) (mul_nonneg hC.le hM₀)
  have hPairs (z : SpaceTime d) (hz : z ∈ Q) (y : SpaceTime d) (hy : y ∈ Q) :
      |v z - v y| ≤ C * M₀ * (‖z.2 - y.2‖ ^ s + |z.1 - y.1| ^ (1 / 2 : ℝ)) := by
    by_cases hzp : z ∈ P
    · by_cases hyp : y ∈ P
      · exact hPairPos z y hzp hyp
      · exact hPairOutside z y hzp hy hyp
    · by_cases hyp : y ∈ P
      · rw [abs_sub_comm (v z), norm_sub_rev z.2, abs_sub_comm z.1]
        exact hPairOutside y z hyp hz hzp
      · rw [hvOut z hzp, hvOut y hyp, sub_self, abs_zero]
        positivity
  exact ⟨v, ⟨continuousOn_of_parabolic_pair_power hs Q v hPairs, hRep⟩, hvZero, hPairs⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
