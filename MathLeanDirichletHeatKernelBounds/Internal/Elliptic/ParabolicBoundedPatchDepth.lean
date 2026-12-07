/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicBoundedInteriorRepresentative
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicTranslatedPatchHeight
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicClosedTopLocalGluing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Pointwise growth by the actual depth for a bounded comparison. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- One continuous representative of the actual bounded comparison obeys the
subcritical depth bound in a fixed inner strip, including every terminal
section. The boundary constants are uniform in the first normalization. -/
theorem parabolic_bounded_patch_depth_rep_exists
    {d : ℕ} (hd : 0 < d) {s lower upper α β : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hβ₀ : 0 < β) (hβ : β < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty)
    (E : Set (Space d)) (hE : IsCompact E) (hEfront : E ⊆ frontier Ω) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : Space d) (R : ℝ), 0 < R → R ≤ 1 →
      let D := {x : Space d | x₀ + R • x ∈ Ω}
      (∀ y ∈ frontier D ∩ ball (0 : Space d) (1 / 8), x₀ + R • y ∈ E) →
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∀ (u f : SpaceTime d → ℝ) (A : ℝ), 0 < A →
        let J := backwardInterval s 0 (1 / 2)
        let B := ball (0 : Space d) (1 / 4)
        let S := Ioc (-((1 / 16 : ℝ) ^ (2 * s))) 0 ×ˢ
          (D ∩ ball (0 : Space d) (1 / 16))
        IsWeakSolution s (fun _ => K) J (D ∩ B) u f →
        u =ᵐ[volume.restrict (J ×ˢ (B \ D))] 0 →
        (∀ᵐ z ∂volume.restrict (J ×ˢ univ), |u z| ≤ A) →
        (∀ᵐ z ∂volume.restrict (J ×ˢ (D ∩ B)), |f z| ≤ A) →
        ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn S u v ∧
          (∀ z ∈ S, |v z| ≤ A) ∧
          ∀ z ∈ S, |v z| ≤ C * A * boundaryDistance D z.2 ^ β := by
  obtain ⟨C₀, δ, hC₀, hδ, hδHalf, hHeight⟩ :=
    parabolic_translated_patch_top_height_exists hd hs hs₁ hds hlower hupper
      hα hβ₀ hβ Ω hΩ E hE hEfront
  let b : ℝ := (1 / 16 : ℝ) ^ (2 * s)
  let c : ℝ := (1 / 2 : ℝ) ^ (2 * s) - b
  have hc : 0 < c := sub_pos.mpr (Real.rpow_lt_rpow
    (by norm_num) (by norm_num) (by positivity : 0 < 2 * s))
  let r : ℝ := min (1 / 16) (c ^ (2 * s)⁻¹)
  have hr : 0 < r := lt_min (by norm_num) (Real.rpow_pos_of_pos hc _)
  have hr₁ : r ≤ 1 / 16 := min_le_left _ _
  have hδr : 0 < r * δ := mul_pos hr hδ
  have hδr₁ : r * δ ≤ 1 / 16 :=
    (mul_le_of_le_one_right hr.le (hδHalf.trans (by norm_num))).trans hr₁
  have hrTime : r ^ (2 * s) ≤ c :=
    (Real.rpow_le_rpow hr.le (min_le_right _ _) (by positivity)).trans_eq
      (Real.rpow_inv_rpow hc.le (mul_pos (by norm_num) hs).ne')
  let C := max (C₀ * r ^ (-β)) ((r * δ) ^ (-β))
  have hC : 0 < C := (Real.rpow_pos_of_pos hδr _).trans_le (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro x₀ R hR hR₁ D hPatch K hK hTrans u f A hA J B S hu hZero hBound hf
  let X := spatialAffine x₀ R hR (LinearIsometryEquiv.refl ℝ (Space d))
  have hX (x : Space d) : X x = x₀ + R • x := by simp only [X, spatialAffine_apply,
    LinearIsometryEquiv.coe_refl, id_eq]
  have hPre : D = X ⁻¹' Ω := by ext x; change _ ↔ X x ∈ Ω; rw [hX]; rfl
  have hD : IsOpen D := hPre.symm ▸ hΩ.1.preimage X.continuous
  have hDc : Dᶜ.Nonempty := by
    obtain ⟨x, hx⟩ := hΩc
    refine ⟨X.symm x, ?_⟩
    rwa [hPre, ← preimage_compl, mem_preimage, X.apply_symm_apply]
  let U := D ∩ ball (0 : Space d) (1 / 16)
  have hU : IsOpen U := hD.inter isOpen_ball
  have hJ (t : ℝ) (ht : t ∈ Ioc (-b) 0) {q : ℝ} (hq : 0 < q) (hqr : q ≤ r) :
      backwardInterval s t q ⊆ J := by
    have hqTime := (Real.rpow_le_rpow hq.le hqr (by positivity : 0 ≤ 2 * s)).trans hrTime
    intro v hv
    change v ∈ Ioo (0 - (1 / 2 : ℝ) ^ (2 * s)) 0
    change t - q ^ (2 * s) < v ∧ v < t at hv
    exact ⟨by linarith only [hv.1, ht.1, hqTime, show c = (1 / 2 : ℝ) ^ (2 * s) - b from rfl],
      hv.2.trans_le ht.2⟩
  have hB (y : Space d) (hy : y ∈ ball (0 : Space d) (1 / 8)) {q : ℝ} (hqr : q ≤ r) :
      ball y q ⊆ B := by
    intro v hv
    have hdist := dist_triangle v y (0 : Space d)
    change dist y 0 < 1 / 8 at hy
    change dist v y < q at hv
    change dist v 0 < 1 / 4
    linarith only [hdist, hv, hy, hqr, hr₁]
  let q (x : Space d) := min (boundaryDistance D x) r
  have hq (x : Space d) (hx : x ∈ U) : 0 < q x :=
    lt_min (boundaryDistance_pos hD hDc hx.1) hr
  have hInt (x : Space d) (hx : x ∈ U) (t : ℝ) (ht : t ∈ Ioc (-b) 0) :
      ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn
        (Ioc (t - (1 / 4 : ℝ) * (q x) ^ (2 * s)) t ×ˢ ball x (q x / 8)) u v := by
    have hqr : q x ≤ r := min_le_right _ _
    have hJ' := hJ t ht (hq x hx) hqr
    have hBU : ball x (q x) ⊆ D ∩ B :=
      subset_inter ((ball_subset_ball (min_le_left _ _)).trans
        (ball_boundaryDistance_subset hx.1 hD hDc))
        (hB x (ball_subset_ball (by norm_num : (1 / 16 : ℝ) ≤ 1 / 8) hx.2) hqr)
    exact parabolic_bounded_interior_representative hd hs hs₁ hds hlower hupper
      (hq x hx) (hqr.trans (hr₁.trans (by norm_num))) hA x K hK hTrans u f
      (IsWeakSolution.restrict s (fun _ => K) J (backwardInterval s t (q x))
        (D ∩ B) (ball x (q x)) u f hu isOpen_Ioo hJ' isOpen_ball hBU)
      (ae_restrict_of_ae_restrict_of_subset (Set.prod_mono_left hJ') hBound)
      (ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hJ' hBU) hf)
  obtain ⟨v, hv⟩ := parabolic_closed_top_rep_of_local U hU
    (fun x => (1 / 4 : ℝ) * (q x) ^ (2 * s)) (fun x => q x / 8)
    (fun x hx => mul_pos (by norm_num) (Real.rpow_pos_of_pos (hq x hx) _))
    (fun x hx => div_pos (hq x hx) (by norm_num)) u hInt
  have hvS : IsContinuousRepresentativeOn S u v := hv
  have hOpenSub : Ioo (-b) 0 ×ˢ U ⊆ J ×ˢ (univ : Set (Space d)) := by
    apply Set.prod_mono _ (subset_univ _)
    apply Ioo_subset_Ioo_left
    linarith only [hc, show c = (1 / 2 : ℝ) ^ (2 * s) - b from rfl]
  have hBoundS : ∀ᵐ z ∂volume.restrict S, |u z| ≤ A := by
    have he := ae_restrict_of_ae_restrict_of_subset hOpenSub hBound
    rwa [spacetime_volume_restrict_Ioo_eq_Ioc] at he
  have hLimit := abs_le_on_of_ae_of_continuousOn
    (closedTop_prod_subset_closure_interior (-b) 0 U hU) hv.1
    (continuousOn_const (c := A)) (show ∀ᵐ z ∂volume.restrict S, |v z| ≤ A from by
      filter_upwards [hvS.2, hBoundS] with z he hb'
      exact he ▸ hb')
  refine ⟨v, hvS, hLimit, ?_⟩
  intro z hz
  let x := z.2
  let t := z.1
  let h := boundaryDistance D x
  have hh : 0 < h := boundaryDistance_pos hD hDc hz.2.1
  by_cases hNear : h < r * δ
  · obtain ⟨y, hy, hxy⟩ := exists_nearest_frontier hz.2.1 hDc
    have hyB : y ∈ ball (0 : Space d) (1 / 8) := by
      have hxB : dist x 0 < 1 / 16 := hz.2.2
      have he := dist_triangle y x (0 : Space d)
      rw [dist_comm y x, ← hxy] at he
      change dist y 0 < 1 / 8
      linarith only [he, hxB, hNear, hδr₁, show h = boundaryDistance D x from rfl]
    have hJ' := hJ t hz.1 hr le_rfl
    have hB' := hB y hyB (q := r) le_rfl
    have hDom := inter_subset_inter_right D hB'
    let Q := Ioc (t - (r * δ) ^ (2 * s)) t ×ˢ ball y (r * δ)
    obtain ⟨w, hw, hHeight'⟩ := hHeight x₀ R hR hR₁ t y (hPatch y ⟨hy, hyB⟩) r A hr
      (hr₁.trans (by norm_num)) hA K hK hTrans u f
      (IsWeakSolution.restrict s (fun _ => K) J (backwardInterval s t r)
        (D ∩ B) (D ∩ ball y r) u f hu isOpen_Ioo hJ' (hD.inter isOpen_ball) hDom)
      (ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hJ' (sdiff_subset_sdiff_left hB')) hZero)
      (ae_restrict_of_ae_restrict_of_subset (Set.prod_mono_left hJ') hBound)
      (ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hJ' hDom) hf)
    have hxQ : x ∈ ball y (r * δ) := by change dist x y < _; rwa [← hxy]
    have hzQ : z ∈ Q := ⟨⟨sub_lt_self _ (Real.rpow_pos_of_pos hδr _), le_rfl⟩, hxQ⟩
    have hv' := continuousRepresentative_restrict (show Q ∩ S ⊆ S from inter_subset_right) hvS
    have hw' := continuousRepresentative_restrict (show Q ∩ S ⊆ Q from inter_subset_left) hw
    have hAgreement := Measure.eqOn_of_ae_eq (hv'.2.symm.trans hw'.2) hv'.1 hw'.1
      (closedTop_prod_inter_subset_closure_interior _ _ _ _ _ _ isOpen_ball hU)
    rw [hAgreement (show z ∈ Q ∩ S from ⟨hzQ, hz⟩)]
    have hFrom := hHeight' x hxQ
    rw [← hxy, div_eq_mul_inv, Real.mul_rpow hh.le (inv_nonneg.mpr hr.le),
      Real.inv_rpow hr.le, ← Real.rpow_neg hr.le] at hFrom
    refine hFrom.trans ?_
    rw [show (C₀ * A) * (h ^ β * r ^ (-β)) = ((C₀ * r ^ (-β)) * A) * h ^ β by ring]
    gcongr
    exact le_max_left _ _
  · have hδle : r * δ ≤ h := le_of_not_gt hNear
    have he : 1 ≤ (r * δ) ^ (-β) * h ^ β := by
      rw [Real.rpow_neg hδr.le, ← div_eq_inv_mul]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hδr _)).2
        (by simpa only [one_mul] using Real.rpow_le_rpow hδr.le hδle hβ₀.le)
    refine (hLimit z hz).trans ?_
    calc
      A = A * 1 := (mul_one _).symm
      _ ≤ A * ((r * δ) ^ (-β) * h ^ β) := mul_le_mul_of_nonneg_left he hA.le
      _ = (r * δ) ^ (-β) * A * h ^ β := by ring
      _ ≤ C * A * h ^ β := by gcongr; exact le_max_right _ _

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
