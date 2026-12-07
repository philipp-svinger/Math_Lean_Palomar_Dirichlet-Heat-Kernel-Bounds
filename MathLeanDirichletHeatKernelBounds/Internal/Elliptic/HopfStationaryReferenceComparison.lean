/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.HopfReferenceDomain
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Exterior
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfSeparatedSourceOrder
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SeparatedExteriorSharpBounds
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HarmonicReplacementKernelError
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.OrderedEllipticComparison
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Transferring a sharp stationary lower bound from one fixed domain to
every normalized cap that contains it. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational DomainClosing
open scoped ENNReal

private theorem memLocalEnergy_of_memHs {d : ℕ} {s : ℝ} {g : Space d → ℝ}
    (hg : MemHs s g) (D : Set (Space d)) : MemLocalEnergy s D univ g :=
  ⟨hg.1.aemeasurable.mono_measure Measure.restrict_le_self,
    hg.1.mono_measure Measure.restrict_le_self,
    (fractionalEnergy_mono s g (subset_univ D) Subset.rfl).trans_lt hg.2⟩

private theorem continuousOn_le_of_ae_le {d : ℕ} {D : Set (Space d)} (hD : IsOpen D)
    {u v : Space d → ℝ} (hu : ContinuousOn u D) (hv : ContinuousOn v D)
    (hle : u ≤ᵐ[volume.restrict D] v) : ∀ x ∈ D, u x ≤ v x := by
  have hmin : (fun x => min (u x) (v x)) =ᵐ[volume.restrict D] u := by
    filter_upwards [hle] with x hx
    exact min_eq_left hx
  have hEq := Measure.eqOn_open_of_ae_eq hmin hD (hu.inf hv) hu
  intro x hx
  exact (hEq hx).symm.le.trans (min_le_right _ _)

private theorem unit_donor_distance_bounds {d : ℕ} {D : Set (Space d)}
    (hD : D ⊆ ball 0 1) (y : Space d) (hy : ‖y‖ = 4) :
    (∀ x ∈ D, ∀ z ∈ ball y 1, 1 ≤ ‖x - z‖) ∧
      (∀ x ∈ D, ∀ z ∈ ball y 1, ‖x - z‖ ≤ 6) := by
  constructor
  · intro x hx z hz
    have hZX : ‖z‖ - ‖x‖ ≤ ‖x - z‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le z x
    have hY := norm_sub_norm_le y z
    rw [hy, ← dist_eq_norm, dist_comm] at hY
    linarith only [hZX, hY, mem_ball.mp hz, mem_ball_zero_iff.mp (hD hx)]
  · intro x hx z hz
    have h := (dist_triangle x (0 : Space d) z).trans
      (add_le_add le_rfl (dist_triangle (0 : Space d) y z))
    rw [dist_zero_right, dist_zero_left, dist_comm y z, hy] at h
    rw [← dist_eq_norm]
    linarith only [h, mem_ball_zero_iff.mp (hD hx), mem_ball.mp hz]

/-- The true unit donor solution dominates a uniform sharp depth power on
the fixed model contained in its cap. The constant is selected before the
larger domain, donor center, and translation-invariant kernel. -/
theorem hopf_stationary_unit_reference_comparison_exists
    {d : ℕ} {s lower upper α : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : 0 < α) (hαs : α < s)
    (e : Space d) (he : ‖e‖ = 1) :
    let E := hopfReferenceDomain α e
    ∃ c : ℝ, 0 < c ∧ ∀ (D : Set (Space d)), IsOpen D →
      E ⊆ D → D ⊆ ball 0 1 →
      ∀ y : Space d, ‖y‖ = 4 →
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x z a, K (x + a) (z + a) = K x z) →
      ∀ u : InteractionLift d s D, ContinuousOn (u : Space d → ℝ) D →
        (u : Space d → ℝ) =ᵐ[volume.restrict Dᶜ]
          (ball y 1).indicator (fun _ => (1 : ℝ)) →
        (0 : Space d → ℝ) ≤ᵐ[volume] (u : Space d → ℝ) →
        (∀ v : HsZero d s D, energyForm (fun _ : ℝ => K) 0 u (Hs.toL2 s (v : Hs d s)) = 0) →
      ∀ x ∈ E, c * boundaryDistance E x ^ s ≤ u x := by
  intro E
  have hd : 0 < d := by exact_mod_cast (lt_trans (show 0 < 2 * s by positivity) hds)
  obtain ⟨hE, hE₁⟩ := hopf_reference_domain_isC1Alpha hα (hαs.trans hs₁).le e he
  have hEb : Bornology.IsBounded E := isBounded_ball.subset hE₁
  obtain ⟨g, c, _, hc, _, hg, hgComp, hgSupp, _, hgRange, _, hProfile⟩ :=
    separated_exterior_harmonic_sharp_bounds_exists hs hs₁ hds hlower hupper hα hαs
      E hE (hE₁.trans (ball_subset_ball (by norm_num)))
  let A : Set (Space d) := {x | 4 < ‖x‖} ∩ ball 0 5
  have hAm : MeasurableSet A :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter measurableSet_ball
  have hAb : Bornology.IsBounded A := isBounded_ball.subset inter_subset_right
  have hgLe (x : Space d) : g x ≤ A.indicator (fun _ => (1 : ℝ)) x := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact (hgRange x).2
    · rw [indicator_of_notMem hx]
      by_contra! hn
      have h := hgSupp (subset_tsupport g hn.ne')
      exact hx ⟨h.1, mem_ball_zero_iff.mpr h.2⟩
  have hgZero (x : Space d) (hx : x ∈ E) : g x = 0 := by
    by_contra h
    have hq := (hgSupp (subset_tsupport g h)).1
    linarith only [hq, mem_ball_zero_iff.mp (hE₁ hx)]
  have hSepA (x : Space d) (hx : x ∈ E) (z : Space d) (hz : z ∈ A) :
      1 ≤ ‖x - z‖ := by
    have h := norm_sub_norm_le z x
    rw [norm_sub_rev] at h
    have hzNorm : 4 < ‖z‖ := hz.1
    linarith only [h, hzNorm, mem_ball_zero_iff.mp (hE₁ hx)]
  let M := exteriorIndicatorMass s lower 6 (ball (0 : Space d) 1)
  have hM : 0 < M :=
    exteriorIndicatorMass_pos hlower (by norm_num) isBounded_ball
      (measure_ball_pos volume _ one_pos)
  let U := upper * (volume A).toReal
  have hU : 0 ≤ U := mul_nonneg (hlower.le.trans hupper) ENNReal.toReal_nonneg
  let k := M / (1 + U)
  have hk : 0 < k := div_pos hM (by positivity)
  have hkU : k * U ≤ M :=
    (mul_le_mul_of_nonneg_left (by linarith : U ≤ 1 + U) hk.le).trans_eq
      (div_mul_cancel₀ M (by positivity : 1 + U ≠ 0))
  refine ⟨k * c, mul_pos hk hc, ?_⟩
  intro D hD hED hD₁ y hy K hK hTrans u huC huExt hu₀ huForm
  let L : Kernel d := fun _ => K
  let B := ball y 1
  have hDb : Bornology.IsBounded D := isBounded_ball.subset hD₁
  have hBm : MeasurableSet B := measurableSet_ball
  have hBb : Bornology.IsBounded B := isBounded_ball
  obtain ⟨hSepB, hFarB⟩ := unit_donor_distance_bounds hD₁ y hy
  have hBZero (x : Space d) (hx : x ∈ D) : B.indicator (fun _ => (1 : ℝ)) x = 0 := by
    apply indicator_of_notMem
    intro hb
    exact zero_lt_one.not_ge (by simpa only [sub_self, norm_zero] using hSepB x hx x hb)
  have hMOrder (x : Space d) (hx : x ∈ E) :
      k * (∫ z in A, (K x z).toReal) ≤ ∫ z in B, (K x z).toReal := by
    have hUpper := separated_bounded_set_kernel_mass_le hd hs hK hlower hupper hAm hAb
      zero_lt_one hSepA 0 hx
    have hMass := exteriorIndicator_kernel_mass_lower hd hs hBm hBb zero_lt_one hSepB
      (by norm_num : 0 < (6 : ℝ)) hFarB hK hlower hupper 0 (hED hx)
    have hv : volume B = volume (ball (0 : Space d) 1) :=
      Measure.addHaar_ball_center volume y 1
    have hUpper' : (∫ z in A, (K x z).toReal) ≤ U := by
      simpa only [U, Real.one_rpow, div_one] using hUpper
    exact ((mul_le_mul_of_nonneg_left hUpper' hk.le).trans hkU).trans
      (by simpa only [M, exteriorIndicatorMass, hv] using hMass)
  let GB := separatedIndicator_interactionLift hd ⟨hs, hs₁⟩ D B hD.measurableSet
    hBm hDb hBb 1 zero_lt_one hSepB
  let GE := separatedIndicator_interactionLift hd ⟨hs, hs₁⟩ E B hE.1.measurableSet
    hBm hEb hBb 1 zero_lt_one (fun x hx => hSepB x (hED hx))
  have hGB : (GB : Space d → ℝ) = B.indicator (fun _ => (1 : ℝ)) := rfl
  have hGE : (GE : Space d → ℝ) = (GB : Space d → ℝ) := rfl
  have hExt : (u : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (GB : Space d → ℝ) := by
    rw [hGB]
    exact huExt
  let w : Space d → ℝ := fun x => u x - GB x
  have hw : MemHs s w := interactionLift_sub_memHs hD.measurableSet u GB hExt
  let wH := Hs.ofMemHs s w hw
  have hwH : (Hs.toL2 s wH : Space d → ℝ) =ᵐ[volume] w := Hs.ofMemHs_ae s w hw
  obtain ⟨v, hvHs, hvC, hvExt, _, _, hvForm, _, _, hvDepth⟩ := hProfile K hK hTrans
  let r : Space d → ℝ := fun x => v x - g x
  have hgHs : MemHs s g := memHs_of_contDiff_compact hd hs hs₁ g hg hgComp
  have hr : MemHs s r := by
    have h := MemHs.add s hvHs (hgHs.smul s (-1))
    have hRep : v + (-1 : ℝ) • g = r := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul, r, sub_eq_add_neg]
    exact hRep ▸ h
  have hExtOrder : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Eᶜ, (k • r) x ≤ w x := by
    have hwExt := (ae_restrict_iff' hD.measurableSet.compl).mp hExt
    filter_upwards [ae_restrict_of_ae hu₀, ae_restrict_of_ae hwExt,
      ae_restrict_mem hE.1.measurableSet.compl] with x hx hxExt hxE
    have hrx : r x = 0 := sub_eq_zero.mpr (hvExt x hxE)
    rw [Pi.smul_apply, hrx, smul_zero]
    by_cases hxD : x ∈ D
    · change 0 ≤ u x - GB x
      rw [congrFun hGB x, hBZero x hxD, sub_zero]
      exact hx
    · exact (sub_eq_zero.mpr (hxExt hxD)).symm.le
  let F := -interactionLiftFunctional hd hK hlower hupper 0 GE
  have hRight (p : HsZero d s E) :
      energyForm L 0 w (Hs.toL2 s (p : Hs d s)) = F p := by
    have heq : (fun x => GE x + Hs.toL2 s wH x) =ᵐ[volume] (u : Space d → ℝ) := by
      filter_upwards [hwH] with x hx
      rw [hx, congrFun hGE x]
      change GB x + (u x - GB x) = u x
      rw [add_comm, sub_add_cancel]
    have hSum := interactionLift_energyForm_add hd hK hlower hupper 0 GE wH p
    have hRaw := energyForm_harmonic_on_subdomain hED huForm p
    let ζ : Space d → ℝ := Hs.toL2 s (p : Hs d s)
    have hζ : ζ =ᵐ[volume] ζ := EventuallyEq.rfl
    have hCO := energyForm_congr_ae L 0 heq hζ
    have hCW := energyForm_congr_ae L 0 hwH hζ
    rw [hCO, hRaw, hCW] at hSum
    change _ = -(energyForm L 0 GE (Hs.toL2 s (p : Hs d s)))
    linarith only [hSum]
  have hLeft (p : HsZero d s E)
      (hp : (0 : Space d → ℝ) ≤ᵐ[volume] (Hs.toL2 s (p : Hs d s) : Space d → ℝ)) :
      energyForm L 0 (k • r) (Hs.toL2 s (p : Hs d s)) ≤ F p := by
    let ζ : Space d → ℝ := Hs.toL2 s (p : Hs d s)
    have hζ := Hs.memHs_rep s (p : Hs d s)
    have hSum := energyForm_add_left hd hK hlower hupper 0 g r ζ hgHs hr hζ
    have hAdd : g + r = v := by
      funext x
      change g x + (v x - g x) = v x
      rw [add_comm, sub_add_cancel]
    rw [hAdd] at hSum
    rw [hvForm p] at hSum
    have hG := separated_exterior_energyForm_ge_indicator hd ⟨hs, hs₁⟩ hK hlower hupper
      E A hE.1.measurableSet hAm hEb hAb zero_lt_one hSepA 0 g hgHs hgLe hgZero p hp
    have hMle := scaled_exterior_indicator_energyForm_order hd ⟨hs, hs₁⟩ hK hlower hupper
      E A B hE.1.measurableSet hEb hAm hAb hBm hBb zero_lt_one hSepA
      (fun x hx => hSepB x (hED hx)) 0 k hMOrder p hp
    change energyForm L 0 (k • r) ζ ≤ -(energyForm L 0 GE ζ)
    rw [energyForm_smul_left hd hK hlower hupper 0 k r ζ hr hζ]
    have h := hMle.trans (mul_le_mul_of_nonneg_left hG hk.le)
    change energyForm L 0 GE ζ ≤ k * energyForm L 0 g ζ at h
    have hEq : 0 = energyForm L 0 g ζ + energyForm L 0 r ζ := hSum
    have hR : energyForm L 0 r ζ = -(energyForm L 0 g ζ) := by linarith only [hEq]
    rw [hR, mul_neg]
    exact neg_le_neg h
  have hCompare : (k • r) ≤ᵐ[volume] w := by
    apply orderedElliptic_comparison hd hs E hE.1 hEb hK hlower hupper 0 _ _
      (memLocalEnergy_of_memHs (hr.smul s k) E) (memLocalEnergy_of_memHs hw E)
      hExtOrder F F (fun _ _ => le_rfl)
    · intro p hp
      rw [energyForm_congr_ae L 0 EventuallyEq.rfl (energyTestRep_spec hE.1.measurableSet p).1]
      exact hLeft p hp
    · intro p _
      rw [energyForm_congr_ae L 0 EventuallyEq.rfl (energyTestRep_spec hE.1.measurableSet p).1]
      exact (hRight p).ge
  have hOnE : (fun x => k * v x) ≤ᵐ[volume.restrict E] (u : Space d → ℝ) := by
    filter_upwards [ae_restrict_of_ae (s := E) hCompare, ae_restrict_mem hE.1.measurableSet]
      with x hx hxE
    simpa only [Pi.smul_apply, smul_eq_mul, r, w, hgZero x hxE, congrFun hGB x,
      hBZero x (hED hxE), sub_zero] using hx
  have hPoint := continuousOn_le_of_ae_le hE.1 (continuousOn_const.mul hvC.continuousOn)
    (huC.mono hED) hOnE
  intro x hx
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hvDepth x hx).1 hk.le).trans (hPoint x hx)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
