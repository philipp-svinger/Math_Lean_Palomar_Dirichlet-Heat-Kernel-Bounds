/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FrozenBarrierQuotientDecay
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FrozenBarrierCenterVariation
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.MovingBarrierDiagonal
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.MovingBarrierQuotientOscillation
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SubcriticalBoundaryGrowthOnPatch
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ParabolicPatchFit
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DepthWeightedDistanceMoment
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! Campanato oscillation for the true moving quotient on the original eighth patch. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open Variational.Applications
open scoped ENNReal

private theorem quarter_patch_boundary_weight_exists
    {d : ℕ} {s α η : ℝ} {Ω : Set (Space d)}
    (hs : 0 < s) (hη : 0 < η) (hηone : η < 1) (hηs : η < s)
    (hd : 0 < d) (hα : α ∈ Ioo 0 1)
    (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty)
    (h₀ : (0 : Space d) ∈ frontier Ω) :
    ∃ W : ℝ, 0 < W ∧
      Integrable (fun z : SpaceTime d => boundaryDistance Ω z.2 ^ (-η))
        ((volume : Measure (SpaceTime d)).restrict (cylinder s Ω (1 / 4))) ∧
      (∫ z, boundaryDistance Ω z.2 ^ (-η)
        ∂((volume : Measure (SpaceTime d)).restrict (cylinder s Ω (1 / 4)))) ≤ W := by
  obtain ⟨W, hW, hMoment⟩ :=
    DistanceIntegrals.integral_boundaryDistance_neg_rpow_le_depth_weight_exists
      hd hΩ hα hΩc ⟨hη, hηone⟩ 1 1
  let rP : ℝ := 1 / 4
  let P := cylinder s Ω rP
  let weight (z : SpaceTime d) := boundaryDistance Ω z.2 ^ (-η)
  let p := (d : ℝ) + 2 * s
  let I := backwardInterval s 0 rP
  let Dp := Ω ∩ ball (0 : Space d) rP
  let κ := (volume : Measure ℝ).restrict I
  let ν := (volume : Measure (Space d)).restrict Dp
  let : IsFiniteMeasure κ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hProd : (volume : Measure (SpaceTime d)).restrict P = κ.prod ν := by
    change (volume : Measure (SpaceTime d)).restrict (cylinder s Ω rP) = _
    rw [← centeredCylinder_zero_eq, centeredCylinder, spacetime_restrict_eq_prod]
  obtain ⟨hWInt, hWBound⟩ := hMoment 0 (mem_ball_self one_pos) rP (by norm_num) (by norm_num)
  have hWeight : Integrable weight ((volume : Measure (SpaceTime d)).restrict P) :=
    hProd ▸ hWInt.comp_snd κ
  have hWeightMass : (∫ z, weight z ∂((volume : Measure (SpaceTime d)).restrict P)) ≤ W := by
    have hTime : κ.real univ = rP ^ (2 * s) := by
      rw [measureReal_def, Measure.restrict_apply_univ]
      change ((volume : Measure ℝ) (Ioo (0 - rP ^ (2 * s)) 0)).toReal = _
      rw [Real.volume_Ioo, sub_sub_cancel, ENNReal.toReal_ofReal (by positivity)]
    have hrP : 0 < rP := by norm_num [rP]
    have he : max rP (boundaryDistance Ω (0 : Space d)) = rP := by
      rw [boundaryDistance_zero_of_frontier h₀, max_eq_left hrP.le]
    calc
      _ = rP ^ (2 * s) * (∫ y, boundaryDistance Ω y ^ (-η) ∂ν) := by
        rw [hProd, integral_prod _ (hWInt.comp_snd κ)]
        change (∫ _t, (∫ y, boundaryDistance Ω y ^ (-η) ∂ν) ∂κ) = _
        rw [integral_const, smul_eq_mul, hTime]
      _ ≤ rP ^ (2 * s) * (W * rP ^ (d : ℝ) * rP ^ (-η)) := by
        rw [he] at hWBound
        exact mul_le_mul_of_nonneg_left hWBound (by positivity)
      _ = W * rP ^ (p - η) := by
        calc
          _ = W * ((rP ^ (d : ℝ) * rP ^ (2 * s)) * rP ^ (-η)) := by ring
          _ = _ := by rw [← Real.rpow_add hrP, ← Real.rpow_add hrP, sub_eq_add_neg]
      _ ≤ W := mul_le_of_le_one_right hW.le (Real.rpow_le_one hrP.le (by norm_num [rP])
        (by dsimp only [p]; linarith only [hs, hηs, Nat.cast_nonneg (α := ℝ) d]))
  refine ⟨W, hW, ?_, ?_⟩
  · change Integrable weight ((volume : Measure (SpaceTime d)).restrict P)
    exact hWeight
  · change (∫ z, weight z ∂((volume : Measure (SpaceTime d)).restrict P)) ≤ W
    exact hWeightMass

private theorem integrable_abs_bound_of_weight
    {d : ℕ} (P : Set (SpaceTime d)) (v weight : SpaceTime d → ℝ) (L W : ℝ)
    (hV : AEStronglyMeasurable v ((volume : Measure (SpaceTime d)).restrict P))
    (hWeight : Integrable weight ((volume : Measure (SpaceTime d)).restrict P))
    (hWeightMass : (∫ z, weight z ∂((volume : Measure (SpaceTime d)).restrict P)) ≤ W)
    (hL : 0 ≤ L)
    (hDom : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict P), |v z| ≤ L * weight z) :
    Integrable v ((volume : Measure (SpaceTime d)).restrict P) ∧
      (∫ z, |v z| ∂((volume : Measure (SpaceTime d)).restrict P)) ≤ L * W := by
  have hv : Integrable v ((volume : Measure (SpaceTime d)).restrict P) :=
    (hWeight.const_mul L).mono' hV (by simpa only [Real.norm_eq_abs] using hDom)
  have hMass :
      (∫ z, |v z| ∂((volume : Measure (SpaceTime d)).restrict P)) ≤ L * W := by
    have h := integral_mono_ae hv.abs (hWeight.const_mul L) hDom
    rw [integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hWeightMass hL)
  exact ⟨hv, hMass⟩

private theorem moving_quotient_integrable_mass_of_weight
    {d : ℕ} {α s η : ℝ} {Ω : Set (Space d)}
    (P : Set (SpaceTime d)) (hPMeas : MeasurableSet P)
    (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty)
    (hPΩ : ∀ z ∈ P, z.2 ∈ Ω)
    (u a : SpaceTime d → ℝ) (b G N W : ℝ)
    (hHu : AEStronglyMeasurable u ((volume : Measure (SpaceTime d)).restrict P))
    (hMeas : AEMeasurable a ((volume : Measure (SpaceTime d)).restrict P))
    (hUE : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict P),
      |u z| ≤ G * N * boundaryDistance Ω z.2 ^ (s - η))
    (hLower : ∀ z ∈ P, b * boundaryDistance Ω z.2 ^ s ≤ a z)
    (hWeight : Integrable
      (fun z : SpaceTime d => boundaryDistance Ω z.2 ^ (-η))
      ((volume : Measure (SpaceTime d)).restrict P))
    (hWeightMass :
      (∫ z, boundaryDistance Ω z.2 ^ (-η)
        ∂((volume : Measure (SpaceTime d)).restrict P)) ≤ W)
    (hb : 0 < b) (hG : 0 < G) (hN : 0 ≤ N) :
    Integrable (fun z => u z / a z) ((volume : Measure (SpaceTime d)).restrict P) ∧
      (∫ z, |u z / a z| ∂((volume : Measure (SpaceTime d)).restrict P)) ≤
        (G * b⁻¹ * W) * N := by
  let weight (z : SpaceTime d) := boundaryDistance Ω z.2 ^ (-η)
  let L := G * b⁻¹ * N
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hDom : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict P),
      |u z / a z| ≤ L * weight z := by
    filter_upwards [hUE, ae_restrict_mem hPMeas] with z hz hzP
    let δ := boundaryDistance Ω z.2
    have hδ : 0 < δ := boundaryDistance_pos hΩ.1 hΩc (hPΩ z hzP)
    have hPos := mul_pos hb (Real.rpow_pos_of_pos hδ s)
    change |u z / a z| ≤ L * δ ^ (-η)
    rw [abs_div, abs_of_pos (hPos.trans_le (hLower z hzP))]
    calc
      _ ≤ |u z| / (b * δ ^ s) := div_le_div_of_nonneg_left (abs_nonneg _) hPos (hLower z hzP)
      _ ≤ G * N * δ ^ (s - η) / (b * δ ^ s) :=
        div_le_div_of_nonneg_right hz hPos.le
      _ = _ := by
        rw [sub_eq_add_neg, Real.rpow_add hδ, div_eq_mul_inv, mul_inv_rev]
        dsimp only [L]
        have hCancel : δ ^ s * (δ ^ s)⁻¹ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hδ s).ne'
        calc
          _ = (G * b⁻¹ * N * δ ^ (-η)) * (δ ^ s * (δ ^ s)⁻¹) := by ring
          _ = _ := by rw [hCancel, mul_one]
  have hV : AEStronglyMeasurable (fun z => u z / a z)
      ((volume : Measure (SpaceTime d)).restrict P) :=
    (hHu.aemeasurable.div hMeas).aestronglyMeasurable
  obtain ⟨hv, hWeightedMass⟩ :=
    integrable_abs_bound_of_weight P (fun z => u z / a z) weight L W hV hWeight hWeightMass hL hDom
  have hMass :
      (∫ z, |u z / a z| ∂((volume : Measure (SpaceTime d)).restrict P)) ≤
        (G * b⁻¹ * W) * N := by
    calc
      _ ≤ L * W := hWeightedMass
      _ = (G * b⁻¹ * W) * N := by dsimp only [L]; ring
  exact ⟨hv, hMass⟩

-- The proof specializes three quantitative estimates to one common family and carrier.
/-- The same exterior datum defines every frozen barrier. The resulting moving
quotient is integrable on the quarter patch and has the original Campanato
decay about every center in the eighth patch. -/
theorem moving_frozen_barrier_quotient_campanato_on_fixed_cap_exists
    {d : ℕ} {s α σ β lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hβ : 0 < β) (hβσ : β < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hβk : β ≤ s - ((d : ℝ) * invExponent r + 2 * s * invExponent q))
    (Ω D : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hD : IsC1AlphaDomain α D)
    (h₀ : (0 : Space d) ∈ frontier Ω) (hIn : Ω ∩ ball 0 1 ⊆ D) (hOut : D ⊆ Ω ∩ ball 0 2) :
    ∃ (g : Space d → ℝ) (b H C R : ℝ), 0 < b ∧ 0 < H ∧ 0 < C ∧ 0 < R ∧ R ≤ 1 / 16 ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧ HasCompactSupport g ∧
      tsupport g ⊆ {x | 4 < ‖x‖ ∧ ‖x‖ < 5} ∧
      (∀ x y, ‖x‖ = ‖y‖ → g x = g y) ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ g ≠ 0 ∧
      let J := Ioo (-1 : ℝ) 0
      let P := cylinder s Ω (1 / 4)
      let A := cylinder s Ω (1 / 8)
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (J ×ˢ univ) K →
      ∃ ψ : SpaceTime d → Space d → ℝ,
        (∀ z, MemHs s (ψ z) ∧ Continuous (ψ z) ∧ (∀ x ∉ D, ψ z x = g x) ∧
          (∀ x ∈ ball (0 : Space d) 3 \ D, ψ z x = 0) ∧
          (∀ x, 0 ≤ ψ z x ∧ ψ z x ≤ 1) ∧
          (∀ w : HsZero d s D,
            energyForm (frozenKernel K z.1 z.2) 0 (ψ z) (Hs.toL2 s (w : Hs d s)) = 0) ∧
          (∀ v : Space d → ℝ, MemHs s v → v =ᵐ[volume.restrict Dᶜ] g →
            (∀ w : HsZero d s D,
              energyForm (frozenKernel K z.1 z.2) 0 v (Hs.toL2 s (w : Hs d s)) = 0) →
            v =ᵐ[volume] ψ z) ∧
          (∀ x y, |ψ z x - ψ z y| ≤ H * ‖x - y‖ ^ s) ∧
          (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4),
            b * boundaryDistance Ω x ^ s ≤ ψ z x ∧ ψ z x ≤ H * boundaryDistance Ω x ^ s)) ∧
        ContinuousOn (fun z => ψ z z.2) P ∧
        ∀ (u f : SpaceTime d → ℝ),
          let B := Ω ∩ ball (0 : Space d) 1
          let M := eLpNorm u ∞ (volume.restrict (J ×ˢ univ))
          let F := mixedLpNorm q r J B f
          let N := M.toReal + F.toReal
          let v (z : SpaceTime d) := u z / ψ z z.2
          IsWeakSolution s K J B u f →
          u =ᵐ[volume.restrict (J ×ˢ (ball (0 : Space d) 1 \ Ω))] 0 →
          M < ∞ → F < ∞ →
          IntegrableOn v P volume ∧ (∫ z in P, |v z|) ≤ C * N ∧
          ∀ z₀ ∈ A, ∀ ρ : ℝ, 0 < ρ → ρ ≤ R →
            let Q := centeredCylinder s Ω z₀.1 z₀.2 ρ
            Q ⊆ P ∧
            (∫ z in Q, |v z - cylinderAverage s Ω z₀.1 z₀.2 ρ v|) ≤
              C * N * ρ ^ ((d : ℝ) + 2 * s + β) := by
  have hd : 0 < d := by exact_mod_cast (lt_trans (show 0 < 2 * s by positivity) hds)
  have hα₁ : α ∈ Ioo 0 1 := ⟨hα, hαs.trans hs₁⟩
  have hσ : 0 < σ := hβ.trans hβσ
  have hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s := by
    linarith only [hβ, hβk]
  have hΩc : Ωᶜ.Nonempty := by
    have h := h₀
    rw [hΩ.1.frontier_eq] at h
    exact ⟨0, h.2⟩
  let η := min s (min (1 - s) (σ - β)) / 4
  have hη : 0 < η := div_pos (lt_min hs (lt_min (sub_pos.mpr hs₁) (sub_pos.mpr hβσ))) (by norm_num)
  have hηs : η < s := by
    dsimp only [η]
    linarith only [hs, min_le_left s (min (1 - s) (σ - β))]
  have hLoss : 2 * η ≤ σ - β := by
    have h := (min_le_right s (min (1 - s) (σ - β))).trans (min_le_right (1 - s) (σ - β))
    dsimp only [η]
    linarith only [h, hβσ]
  have hη₁ : 2 * η < 1 := by linarith only [hLoss, hβ, hσs, hs₁]
  have hηone : η < 1 := by linarith only [hη, hη₁]
  obtain ⟨g, b, H, C₀, R₀, hb, hH, hC₀, hR₀, hR₀16, hg, hgComp, hgSupp, hgRad, hgRange, hgNZ,
    hFixed⟩ := frozen_barrier_quotient_decay_on_fixed_cap_exists hs hs₁ hds hα hαs hβ hβσ
      hσs hlower hupper hq hr hβk Ω D hΩ hD h₀ hIn hOut
  have hgAway : tsupport g ⊆ (ball (0 : Space d) 3)ᶜ := by
    intro x hx hxBall
    have h₄ := (hgSupp hx).1
    have h₃ : ‖x‖ < 3 := by simpa only [mem_ball, dist_zero_right] using hxBall
    linarith only [h₃, h₄]
  obtain ⟨Cv, hCv, hClose⟩ := frozen_barrier_center_variation_exists
    (σ := σ) hs hs₁ hds hα hαs hη hηs hlower hupper Ω D hΩ.1 hΩc hD hOut
    g hg hgComp hgAway hgRange
  obtain ⟨G, hG, hGrow⟩ := subcritical_boundary_growth_on_compact_patch_exists
    hs hs₁ hds hα₁ hσ hσs hη hηs hlower hupper hq hr hGap Ω hΩ hΩc
  obtain ⟨C₁, hC₁, hOsc⟩ := moving_barrier_quotient_oscillation_exists
    (s := s) (σ := σ) (β := β) hd hα₁ hη hη₁ (by linarith only [hLoss]) hb hC₀ hG
    (show 0 < 2 * Cv by positivity) Ω hΩ hΩc
  obtain ⟨Rfit, hRfit, hFit⟩ := centered_cylinders_fit_inside_origin_patch_exists
    (d := d) (a := 1 / 8) (b := 1 / 4) hs (by norm_num) (by norm_num)
  obtain ⟨W, hW, hWeight, hWeightMass⟩ :=
    quarter_patch_boundary_weight_exists hs hη hηone hηs hd hα₁ hΩ hΩc h₀
  let R := min R₀ Rfit
  let C := G * b⁻¹ * W + C₁
  have hR : 0 < R := lt_min hR₀ hRfit
  have hR16 : R ≤ 1 / 16 := (min_le_left _ _).trans hR₀16
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨g, b, H, C, R, hb, hH, hC, hR, hR16, hg, hgComp, hgSupp, hgRad, hgRange, hgNZ, ?_⟩
  intro J P A K hK hKH
  classical
  choose ψ hψ using hFixed K hK hKH
  let Ψ (z : SpaceTime d) := ψ z.1 z.2
  let a (z : SpaceTime d) := Ψ z z.2
  have hPacket (z : SpaceTime d) := hψ z.1 z.2
  have hA_P : A ⊆ P := by
    simpa only [A, P, centeredCylinder_zero_eq] using
      centeredCylinder_mono (D := Ω) (t₀ := 0) (x₀ := 0) hs
        (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4)
  have hP_half : P ⊆ cylinder s Ω (1 / 2) := by
    change cylinder s Ω (1 / 4) ⊆ cylinder s Ω (1 / 2)
    rw [← centeredCylinder_zero_eq s Ω (1 / 4), ← centeredCylinder_zero_eq s Ω (1 / 2)]
    exact centeredCylinder_mono hs (by norm_num) (by norm_num)
  have hP_J : P ⊆ J ×ˢ (univ : Set (Space d)) := by
    intro z hz
    have h := hz.1.1
    have hPow : (1 / 4 : ℝ) ^ (2 * s) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
    exact ⟨⟨by linarith only [h, hPow], hz.1.2⟩, mem_univ _⟩
  have hPMeas : MeasurableSet P :=
    measurableSet_Ioo.prod (hΩ.1.measurableSet.inter measurableSet_ball)
  have hSpace (z : SpaceTime d) (hz : z ∈ P) (w : SpaceTime d) (hw : w ∈ P) :
      dist z.2 w.2 < 1 := by
    exact (dist_triangle_right z.2 w.2 (0 : Space d)).trans_lt
      (by linarith only [mem_ball.mp hz.2.2, mem_ball.mp hw.2.2])
  have hDepth (z : SpaceTime d) (hz : z ∈ P) : boundaryDistance Ω z.2 ≤ 1 := by
    have h := boundaryDistance_le_add_dist Ω z.2 0
    rw [boundaryDistance_zero_of_frontier h₀, zero_add] at h
    exact (h.trans (show dist z.2 (0 : Space d) < 1 / 4 from hz.2.2).le).trans (by norm_num)
  have hVar (z : SpaceTime d) (hz : z ∈ P) (w : SpaceTime d) (hw : w ∈ P) :
      ∀ x ∈ Ω, |Ψ z x - Ψ w x| ≤ Cv * (‖z.2 - w.2‖ ^ σ + |z.1 - w.1| ^ (σ / (2 * s))) *
        boundaryDistance Ω x ^ (s - η) := by
    obtain ⟨hzHs, hzCont, hzExt, _, _, hzForm, _, _, _, _⟩ := hPacket z
    obtain ⟨hwHs, hwCont, hwExt, _, _, hwForm, _, _, _, _⟩ := hPacket w
    have h := (hClose K hK hKH z.1 w.1 z.2 w.2 (hP_J hz).1 (hP_J hw).1
      (hSpace w hw z hz) (Ψ z) (Ψ w) hzHs hwHs hzCont hwCont hzExt hwExt hzForm hwForm).2
    simpa only [norm_sub_rev w.2 z.2, abs_sub_comm w.1 z.1] using h
  have hContinuous : ContinuousOn a P :=
    moving_barrier_diagonal_continuousOn hs hσ hσs.le (sub_nonneg.mpr hηs.le) hH.le hCv.le Ω P Ψ
      (fun z hz w hw => by simpa only [dist_eq_norm] using (hSpace z hz w hw).le)
      hDepth (fun z _ => (hPacket z).2.2.2.2.2.2.2.1)
      (fun z hz w hw => hVar z hz w hw z.2 hz.2.1)
  refine ⟨Ψ, ?_, hContinuous, ?_⟩
  · intro z
    obtain ⟨hHs, hCont, hExt, hZero, hRange, hForm, hUnique, hHold, hPowers, _⟩ := hPacket z
    exact ⟨hHs, hCont, hExt, hZero, hRange, hForm, hUnique, hHold, hPowers⟩
  intro u f B M F N v hu huZero hM hF
  have hN : 0 ≤ N := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  obtain ⟨U, hRep, _, hGrowth⟩ := hGrow K hK hKH u f hu huZero hM hF
  let μ := (volume : Measure (SpaceTime d)).restrict P
  have hHu : AEStronglyMeasurable u μ := hu.2.2.2.1.mono_measure (Measure.restrict_mono hP_J le_rfl)
  have hMeas : AEMeasurable a μ := hContinuous.aemeasurable hPMeas
  have hLower (z : SpaceTime d) (hz : z ∈ P) : b * boundaryDistance Ω z.2 ^ s ≤ a z :=
    ((hPacket z).2.2.2.2.2.2.2.2.1 z.2 hz.2).1
  have hUE : ∀ᵐ z ∂μ, |u z| ≤ G * N * boundaryDistance Ω z.2 ^ (s - η) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hP_half hRep.2, ae_restrict_mem hPMeas]
      with z hz hzP
    rw [hz]
    exact hGrowth z hzP
  obtain ⟨hv, hWeightedMass⟩ := moving_quotient_integrable_mass_of_weight
    P hPMeas hΩ hΩc (fun _ hz => hz.2.1) u a b G N W
      hHu hMeas hUE hLower hWeight hWeightMass hb hG hN
  have hMass : (∫ z in P, |v z|) ≤ C * N := by
    calc
      _ ≤ (G * b⁻¹ * W) * N := hWeightedMass
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₁.le) hN
  refine ⟨hv, hMass, ?_⟩
  intro z₀ hz₀ ρ hρ hρR Q
  have hzTop : z₀ ∈ cylinder s univ (1 / 8) := ⟨hz₀.1, mem_univ _, hz₀.2.2⟩
  obtain ⟨hTimeρ, hSpaceρ⟩ := hFit z₀.1 z₀.2 hzTop ρ hρ (hρR.trans (min_le_right _ _))
  have hQP : Q ⊆ P := by
    change Q ⊆ cylinder s Ω (1 / 4)
    rw [← centeredCylinder_zero_eq]
    exact prod_mono hTimeρ (inter_subset_inter_right Ω hSpaceρ)
  have hρR₀ : ρ ≤ R₀ := hρR.trans (min_le_left _ _)
  have hρ₁ : ρ ≤ 1 := (hρR.trans hR16).trans (by norm_num)
  obtain ⟨_, _, _, _, _, _, _, _, _, hDecay⟩ := hPacket z₀
  obtain ⟨hI, _, hOsc₀⟩ := hDecay hz₀ u f hu huZero hM hF
  have hq₀ := hI.mono_set (centeredCylinder_mono hs hρ hρR₀)
  have hVarρ (z : SpaceTime d) (hz : z ∈ Q) :
      |Ψ z₀ z.2 - a z| ≤ (2 * Cv) * ρ ^ σ * boundaryDistance Ω z.2 ^ (s - η) := by
    have h := hVar z₀ (hA_P hz₀) z (hQP hz) z.2 hz.2.1
    have hNorm : ‖z₀.2 - z.2‖ ≤ ρ := by
      rw [← dist_eq_norm, dist_comm]
      exact (mem_ball.mp hz.2.2).le
    have ht : |z₀.1 - z.1| ≤ ρ ^ (2 * s) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1.2.le)]
      have h := hz.1.1
      change z₀.1 - ρ ^ (2 * s) < z.1 at h
      linarith only [h]
    have hTP := Real.rpow_le_rpow (abs_nonneg _) ht (by positivity : 0 ≤ σ / (2 * s))
    rw [← Real.rpow_mul hρ.le, show 2 * s * (σ / (2 * s)) = σ by field_simp] at hTP
    refine h.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add (Real.rpow_le_rpow (norm_nonneg _) hNorm hσ.le) hTP)
        hCv.le) (Real.rpow_nonneg (boundaryDistance_nonneg _ _) _)).trans_eq ?_)
    ring
  obtain ⟨_, hOsc'⟩ := hOsc z₀.1 z₀.2 hz₀.2.2 ρ hρ hρ₁ u a (Ψ z₀) N hN
    (hHu.mono_measure (Measure.restrict_mono hQP le_rfl))
    (hMeas.mono_measure (Measure.restrict_mono hQP le_rfl)) hq₀
    (fun z hz => ((hPacket z₀).2.2.2.2.2.2.2.2.1 z.2 (hQP hz).2).1)
    (fun z hz => hLower z (hQP hz)) hVarρ (ae_restrict_of_ae_restrict_of_subset hQP hUE)
    (hOsc₀ ρ hρ hρR₀)
  exact ⟨hQP, hOsc'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hN)
    (Real.rpow_nonneg hρ.le _))⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
