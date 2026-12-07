/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientExcess
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.MorreyExcessPreIteration
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SeparatedBarrierQuotientExcess
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FrozenBarrierQuotientComparison
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FrozenQuotientCampanatoBudget
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientExcessAlgebra
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.BoundedPatchCylinderDensity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenWeightedReplacement
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenMorreyTailData
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.VariableFrozenQuotientEstimates
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.BoundedOrdinaryTail
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorShiftedData
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation

/-! The variable-coefficient quotient Campanato estimate with the actual frozen barrier. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open Variational.Applications
open scoped ENNReal

-- Elaborating the three comparison theorems requires unfolding their restricted norms.
/-- The Campanato estimate for the actual frozen barrier on the supplied
fixed cap. The finite global height and source norms control the actual
correction on the parent eighth-cylinder. The estimate uses the
unbarred ordinary tail and the original modified-tail Morrey excess. -/
theorem variable_frozen_barrier_quotient_campanato_on_local_parent_exists
    {d : ℕ} {s α σ ε lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hε : 0 < ε) (hεs : ε < s) (hlower : 0 < lower) (hupper : lower ≤ upper)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω D : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hD : IsC1AlphaDomain α D)
    (h₀ : (0 : Space d) ∈ frontier Ω) (hIn : Ω ∩ ball 0 1 ⊆ D) (hOut : D ⊆ Ω ∩ ball 0 2) :
    ∃ (g : Space d → ℝ) (b H C R₀ : ℝ), 0 < b ∧ 0 < H ∧ 0 < C ∧ 0 < R₀ ∧ R₀ ≤ 1 / 16 ∧
      R₀ ^ (2 * s) ≤ (1 - (1 / 8 : ℝ) ^ (2 * s)) / 2 ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧ HasCompactSupport g ∧
      tsupport g ⊆ {x | 4 < ‖x‖ ∧ ‖x‖ < 5} ∧
      (∀ x y, ‖x‖ = ‖y‖ → g x = g y) ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ g ≠ 0 ∧
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d),
      ∃ ψ : Space d → ℝ, MemHs s ψ ∧ Continuous ψ ∧ (∀ x ∉ D, ψ x = g x) ∧
        (∀ x ∈ ball (0 : Space d) 3 \ D, ψ x = 0) ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
        (∀ w : HsZero d s D, energyForm (frozenKernel K t₀ x₀) 0 ψ (Hs.toL2 s (w : Hs d s)) = 0) ∧
        (∀ v : Space d → ℝ, MemHs s v → v =ᵐ[volume.restrict Dᶜ] g →
          (∀ w : HsZero d s D, energyForm (frozenKernel K t₀ x₀) 0 v (Hs.toL2 s (w : Hs d s)) = 0) →
          v =ᵐ[volume] ψ) ∧
        (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) ∧
        (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4),
          b * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s) ∧
        ((t₀, x₀) ∈ cylinder s Ω (1 / 8) → ∀ R : ℝ, 0 < R → R ≤ R₀ →
          ∀ (u f : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
          let I := backwardInterval s t₀ R
          let E := Ω ∩ ball x₀ R
          let F := mixedLpNorm q r I E f
          let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
          let p := (d : ℝ) + 2 * s
          let X (a : ℝ) := barrierQuotientExcess s Ω t₀ x₀ ψ u a (a / 128)
          let T (a : ℝ) := barrierQuotientTailNorm s Ω t₀ x₀ ψ u a (a / 128)
          IsWeakSolution s K I E u f →
          u =ᵐ[volume.restrict (I ×ˢ (ball x₀ R \ Ω))] 0 →
          (∀ᵐ z ∂volume.restrict (I ×ˢ univ), |u z| ≤ M) → F < ∞ →
          ∀ m : ℕ,
            let ρ := ((128 : ℝ)⁻¹) ^ m * R
            T ρ < ∞ ∧
            X ρ ≤ C * ((((128 : ℝ)⁻¹) ^ m) ^ (p + ε) * X R +
              R ^ σ * morreyExcess s σ Ω t₀ x₀ R u +
              R ^ ((d : ℝ) + 3 * s - k) * (M + F.toReal))) := by
  have hs₂ : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hs₂.trans hds
  have hΩc : Ωᶜ.Nonempty := ⟨0, ((hΩ.1.frontier_eq ▸ h₀)).2⟩
  have hσ₂ : σ < 2 * s := hσs.trans (by linarith only [hs])
  obtain ⟨g, _, b, H, A, C₀, _, _, hb, hH, hA, hC₀, hg, hgComp, hgSupp, hgRad, hgRange, hgNZ,
    hBarriers⟩ := separated_exterior_barrier_quotient_excess_decay_exists
      hs hs₁ hds hlower hupper hα hαs hε hεs Ω D hΩ hD h₀ hIn hOut
  obtain ⟨b₀, hb₀, hDensity⟩ := bounded_patch_cylinder_real_volume_lower_exists
    hd hΩ hα hΩc hs 0 (1 / 8) (1 / 8) (by norm_num) (by norm_num)
  obtain ⟨C₁, hC₁, hCompare⟩ := frozen_barrier_quotient_excess_of_correction_exists
    hd hs hε hb hH hb₀ hA hC₀
  obtain ⟨Cf, Rf, hCf, hRf, hFreeze⟩ := frozen_weighted_replacement_with_integrability_exists
    hd hs hs₁ hds ⟨hα, hαs.trans hs₁⟩ hσ.le hσ₂ hlower hupper hq hr
    (by linarith only [hgap, hs]) hΩ hΩc
  obtain ⟨Cb, hCb, hBoundedTail⟩ := bounded_ordinary_tail_time_memLp_all hd hs
  let β := (1 / 8 : ℝ) ^ (2 * s)
  have hβ : β < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs₂
  let Rt := ((1 - β) / 2) ^ (2 * s)⁻¹
  have hRt : 0 < Rt := Real.rpow_pos_of_pos (by linarith only [hβ]) _
  have hRtPow : Rt ^ (2 * s) = (1 - β) / 2 :=
    Real.rpow_inv_rpow (by linarith only [hβ]) hs₂.ne'
  let R₀ := min (1 / 16 : ℝ) (min (8 * Rf) Rt)
  have hR₀ : 0 < R₀ := lt_min (by norm_num) (lt_min (by positivity) hRt)
  have hR₀₁ : R₀ ≤ 1 / 16 := min_le_left _ _
  let G := (64 : ℝ) ^ (2 * s - σ)
  let B₀ := 1 + Cf * (G + (1 + Cb))
  have hB₀ : 0 < B₀ := by dsimp only [B₀]; positivity
  let C := 1 + C₁ * B₀
  have hC : 0 < C := by dsimp only [C]; positivity
  have hRTime : R₀ ^ (2 * s) ≤ (1 - β) / 2 :=
    (Real.rpow_le_rpow hR₀.le ((min_le_right _ _).trans (min_le_right (8 * Rf) Rt)) hs₂.le)
      |>.trans_eq hRtPow
  refine ⟨g, b, H, C, R₀, hb, hH, hC, hR₀, hR₀₁, hRTime,
    hg, hgComp, hgSupp, hgRad, hgRange, hgNZ, ?_⟩
  intro K hK hHolder t₀ x₀
  let K₀ := frozenKernel K t₀ x₀ 0
  have hK₀ : IsEllipticKernel s lower upper (fun _ : ℝ => K₀) := frozenKernel_isElliptic hK t₀ x₀
  have hTrans : ∀ x y a, K₀ (x + a) (y + a) = K₀ x y :=
    fun x y a => frozenKernel_translation_invariant K t₀ x₀ 0 a x y
  obtain ⟨ψ, hHs, hψ, hExt, hZero, hRange, hForm, hUnique, hHold, hPowers, _, hAll⟩ :=
    hBarriers K₀ hK₀ hTrans
  refine ⟨ψ, hHs, hψ, hExt, hZero, hRange, hForm, hUnique, hHold, hPowers, ?_⟩
  intro hz R hR hRR u f M hM0 I₀ E₀ F k p X T hBase hLocalZero hMabs hLocalFin
  have hx : x₀ ∈ Ω ∩ ball (0 : Space d) (1 / 8) := hz.2
  have ht : t₀ ∈ Ioo (-β) 0 := hz.1
  have htJ : t₀ ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith only [ht.1, hβ], ht.2⟩
  let I (r : ℝ) := backwardInterval s t₀ r
  let Q (r : ℝ) := centeredCylinder s Ω t₀ x₀ r
  let a := R / 8
  let ℓ := max R (boundaryDistance Ω x₀)
  have hR8 : R ≤ 1 / 8 := hRR.trans (hR₀₁.trans (by norm_num))
  have hR1 : R ≤ 1 := hR8.trans (by norm_num)
  have ha : 0 < a := by dsimp only [a]; positivity
  have haR : a ≤ R := by dsimp only [a]; linarith only [hR]
  have hℓ : 0 < ℓ := hR.trans_le (le_max_left _ _)
  have haRf : a ≤ Rf := by
    have h := (hRR.trans (min_le_right _ _)).trans (min_le_left _ _ : min (8 * Rf) Rt ≤ 8 * Rf)
    dsimp only [a]
    linarith only [h]
  have hIaR : I a ⊆ I R := backwardInterval_subset
    (sub_le_sub_left (radius_two_mul_s_mono hs ha haR) _) le_rfl
  have hBall : ball x₀ R ⊆ ball (0 : Space d) (1 / 4) :=
    ball_subset_ball' (by linarith only [mem_ball.mp hx.2, hR8])
  have hMlocal : ∀ᵐ z ∂volume.restrict (I R ×ˢ ball (0 : Space d) 1), |u z| ≤ M :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono le_rfl (subset_univ _)) hMabs
  have hTimeLen : t₀ - R ^ (2 * s) < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  let S := tailTimeNorm ∞ (I R) s 1 (0 : Space d) u
  have hFar := (hBoundedTail _ _ hTimeLen 0 1 M one_pos hM0 ∞ u hBase.2.2.2.1 hMabs).1
  have hS : S ≤ ENNReal.ofReal (Cb * M) :=
    ordinaryTailTimeNorm_top_le_of_ae s 1 (I R) 0 u hBase.2.2.2.1 _ hFar
  have hSFin := hS.trans_lt ENNReal.ofReal_lt_top
  have hSReal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hS).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hCb.le hM0))
  let P := modifiedTailTimeNorm ∞ (I R) s σ (ball 0 1) (R / 128) x₀ u
  let Tₐ := G * P.toReal
  obtain ⟨hTₐ, hTailₐ⟩ := frozen_quotient_modified_tail_bound hd hσ₂ hR hM0
    (I R) x₀ u hBase.2.2.2.1 hMlocal
  have hEight : 8 * a = R := by dsimp only [a]; ring
  have hxHalf : x₀ ∈ ball (0 : Space d) (1 / 2) := ball_subset_ball (by norm_num) hx.2
  obtain ⟨w, hv, hwSupport, _, hw, hNFin, _, hWu, hWw, hBudget⟩ :=
    hFreeze K hK hHolder t₀ x₀ htJ hxHalf a ha haRf u f M Tₐ hM0 hTₐ
      (by simpa only [hEight] using hBase) (by simpa only [hEight] using hLocalZero)
      (by simpa only [hEight] using hLocalFin) (by simpa only [hEight] using hMlocal)
      (by simpa only [hEight] using hSFin) (by simpa only [hEight] using hTailₐ)
  let N := ⨆ t : ℝ, ⨆ (_ : t ∈ Ioc (t₀ - a ^ (2 * s)) t₀),
    eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ a))
  let L := N.toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hEqNorm : ENNReal.ofReal L = N := ENNReal.ofReal_toReal hNFin.ne
  have hwL2 : ∀ᵐ t ∂volume.restrict (I a),
      eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ a)) ≤ ENNReal.ofReal L := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (I a))] with t ht'
    rw [hEqNorm]
    exact le_iSup_of_le t (le_iSup_of_le ⟨ht'.1, ht'.2.le⟩ le_rfl)
  have hPowersR (x : Space d) (hx' : x ∈ Ω ∩ ball x₀ R) :=
    hPowers x ⟨hx'.1, hBall hx'.2⟩
  have hZeroR (x : Space d) (hx' : x ∈ ball x₀ R \ Ω) : ψ x = 0 :=
    hZero x ⟨ball_subset_ball (by norm_num) (hBall hx'.1), fun h => hx'.2 (hOut h).1⟩
  have hQuM : AEStronglyMeasurable u (volume.restrict (Q R)) :=
    hBase.2.2.2.1.mono_measure (Measure.restrict_mono
      (prod_mono le_rfl (subset_univ _)) le_rfl)
  have hQu := (barrier_quotient_integrable_and_mass_le hb Ω hΩ.1 hΩc t₀ x₀ R ψ hψ.measurable u
    (fun x hx' => (hPowersR x hx').1) hQuM
    (by simpa only [hEight, centeredCylinder] using hWu)).1
  have hTR : T R < ∞ := bounded_barrier_quotient_tail_finite hd hs Ω t₀ x₀ hR
    (by positivity) hM0 ψ hψ hRange u hBase.2.2.2.1 hMabs
  let v (z : SpaceTime d) := u z - w z
  have hvZero : v =ᵐ[volume.restrict (I a ×ˢ (ball x₀ a \ Ω))] 0 :=
    frozen_quotient_correction_zero_exterior hΩ.1.measurableSet measurableSet_Ioo hIaR
      measurableSet_ball (ball_subset_ball haR) hLocalZero hwSupport
  have hDens (r₀ : ℝ) (hr₀ : 0 < r₀) (hrR : r₀ ≤ R) :
      b₀ * r₀ ^ p ≤ (volume : Measure (SpaceTime d)).real (Q r₀) :=
    hDensity x₀ (subset_closure hx.1) hx.2 t₀ r₀ hr₀ (hrR.trans hR8)
  have hSplit := hCompare Ω hΩ.1 hΩc t₀ x₀ hx.1 R hR ψ hψ hHold hPowersR hZeroR
    u w L hL hBase.2.2.2.1 hLocalZero hQu hTR hDens hw hwSupport hwL2 hWw
    (fun hqv htV => (hAll t₀ x₀ hx a ha (haR.trans hR8)).2 v hv hvZero hqv htV)
  let E := (∫ z in Q a, |w z| / boundaryDistance Ω z.2 ^ s) +
    (max a (boundaryDistance Ω x₀)) ^ (-s) * a ^ (2 * s + (d : ℝ) / 2) * L
  let Φ := morreyExcess s σ Ω t₀ x₀ R u
  let Z := R ^ ((d : ℝ) + 3 * s - k) * (M + F.toReal)
  let Y := R ^ σ * Φ
  have hΦ : 0 ≤ Φ := morreyExcess_nonneg s σ Ω t₀ x₀ hR u
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hk : 0 ≤ k := add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
    (mul_nonneg hs₂.le ENNReal.toReal_nonneg)
  have hk₂ : k < 2 * s := hgap.trans (by linarith only [hs])
  have hError := eighth_radius_frozen_quotient_budget_le (d := d)
    (s := s) (σ := σ) (k := k) (R := R) (ℓ := ℓ)
    (W := ∫ z in Q R, |u z| / boundaryDistance Ω z.2 ^ s) (T := P.toReal)
    (M := M) (S := S.toReal) (F := F.toReal)
    (F₀ := (mixedLpNorm q r (I R) (Ω ∩ ball x₀ R) f).toReal) (C := Cb)
    hs hσ.le hσ₂ hk hk₂ hR hR1 hℓ
    (integral_nonneg fun _ => div_nonneg (abs_nonneg _)
      (Real.rpow_nonneg (boundaryDistance_nonneg _ _) _))
    ENNReal.toReal_nonneg hM0 ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    le_rfl hCb.le hSReal
  have hE : E ≤ Cf * (G * Y + (1 + Cb) * Z) := by
    rw [hEight] at hBudget
    change E ≤ Cf * (G * (R ^ σ * Φ) +
      (1 + Cb) * (R ^ ((d : ℝ) + 3 * s - k) * (M + F.toReal)))
    rw [← mul_assoc G, ← mul_assoc (1 + Cb)]
    exact hBudget.trans (mul_le_mul_of_nonneg_left hError hCf.le)
  have hB₀One : 1 ≤ B₀ := le_add_of_nonneg_right (by positivity)
  have hE' : E ≤ B₀ * (Y + Z) :=
    frozen_quotient_error_le hCf.le (by dsimp only [G]; positivity) hCb.le hY hZ hE
  have hX : 0 ≤ X R := barrierQuotientExcess_nonneg s Ω t₀ x₀ ψ u hR
  exact frozen_barrier_quotient_geometric_recurrence hR hC₁ hB₀One hY hZ X T hX hTR hE' hSplit

/-- The original global unit-cylinder formulation follows by restriction
to the actual parent. -/
theorem variable_frozen_barrier_quotient_campanato_exists
    {d : ℕ} {s α σ ε lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hε : 0 < ε) (hεs : ε < s) (hlower : 0 < lower) (hupper : lower ≤ upper)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω D : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hD : IsC1AlphaDomain α D)
    (h₀ : (0 : Space d) ∈ frontier Ω) (hIn : Ω ∩ ball 0 1 ⊆ D) (hOut : D ⊆ Ω ∩ ball 0 2) :
    ∃ (g : Space d → ℝ) (b H C R₀ : ℝ), 0 < b ∧ 0 < H ∧ 0 < C ∧ 0 < R₀ ∧ R₀ ≤ 1 / 16 ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧ HasCompactSupport g ∧
      tsupport g ⊆ {x | 4 < ‖x‖ ∧ ‖x‖ < 5} ∧
      (∀ x y, ‖x‖ = ‖y‖ → g x = g y) ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ g ≠ 0 ∧
      let J := Ioo (-1 : ℝ) 0
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (J ×ˢ univ) K →
      ∀ (t₀ : ℝ) (x₀ : Space d),
      ∃ ψ : Space d → ℝ, MemHs s ψ ∧ Continuous ψ ∧ (∀ x ∉ D, ψ x = g x) ∧
        (∀ x ∈ ball (0 : Space d) 3 \ D, ψ x = 0) ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
        (∀ w : HsZero d s D, energyForm (frozenKernel K t₀ x₀) 0 ψ (Hs.toL2 s (w : Hs d s)) = 0) ∧
        (∀ v : Space d → ℝ, MemHs s v → v =ᵐ[volume.restrict Dᶜ] g →
          (∀ w : HsZero d s D, energyForm (frozenKernel K t₀ x₀) 0 v (Hs.toL2 s (w : Hs d s)) = 0) →
          v =ᵐ[volume] ψ) ∧
        (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) ∧
        (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4),
          b * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s) ∧
        ((t₀, x₀) ∈ cylinder s Ω (1 / 8) → ∀ (u f : SpaceTime d → ℝ),
          let B := Ω ∩ ball (0 : Space d) 1
          let M := eLpNorm u ∞ (volume.restrict (J ×ˢ univ))
          let F := mixedLpNorm q r J B f
          let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
          let p := (d : ℝ) + 2 * s
          let X (a : ℝ) := barrierQuotientExcess s Ω t₀ x₀ ψ u a (a / 128)
          let T (a : ℝ) := barrierQuotientTailNorm s Ω t₀ x₀ ψ u a (a / 128)
          IsWeakSolution s K J B u f →
          u =ᵐ[volume.restrict (J ×ˢ (ball (0 : Space d) 1 \ Ω))] 0 →
          M < ∞ → F < ∞ →
          ∀ R : ℝ, 0 < R → R ≤ R₀ → ∀ m : ℕ,
            let ρ := ((128 : ℝ)⁻¹) ^ m * R
            T ρ < ∞ ∧
            X ρ ≤ C * ((((128 : ℝ)⁻¹) ^ m) ^ (p + ε) * X R +
              R ^ σ * morreyExcess s σ Ω t₀ x₀ R u +
              R ^ ((d : ℝ) + 3 * s - k) * (M.toReal + F.toReal))) := by
  obtain ⟨g, b, H, C, R₀, hb, hH, hC, hR₀, hR16, hRTime,
      hg, hgComp, hgSupp, hgRad, hgRange, hgNZ, hLocal⟩ :=
    variable_frozen_barrier_quotient_campanato_on_local_parent_exists
      hs hs₁ hds hα hαs hσ hσs hε hεs hlower hupper hq hr hgap Ω D hΩ hD h₀ hIn hOut
  refine ⟨g, b, H, C, R₀, hb, hH, hC, hR₀, hR16, hg, hgComp, hgSupp, hgRad, hgRange, hgNZ, ?_⟩
  intro J K hK hHolder t₀ x₀
  have hKernel : IsHolderKernelOn s σ upper (cylinder s univ 1) K := by
    intro t x y hx hy hxy
    apply hHolder t x y _ _ hxy
    · exact ⟨by simpa only [J, cylinder, Real.one_rpow] using hx.1, mem_univ _⟩
    · exact ⟨by simpa only [J, cylinder, Real.one_rpow] using hy.1, mem_univ _⟩
  obtain ⟨ψ, hHs, hψ, hExt, hZero, hRange, hForm, hUnique, hHold, hDepth, hStep⟩ :=
    hLocal K hK hKernel t₀ x₀
  refine ⟨ψ, hHs, hψ, hExt, hZero, hRange, hForm, hUnique, hHold, hDepth, ?_⟩
  intro hz u f B M F k p X T hu huZero hM hF R hR hRR m ρ
  let I := backwardInterval s t₀ R
  let E := Ω ∩ ball x₀ R
  let F₀ := mixedLpNorm q r I E f
  let β := (1 / 8 : ℝ) ^ (2 * s)
  have hβ₁ : β < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (mul_pos zero_lt_two hs)
  have hTime : R ^ (2 * s) ≤ (1 - β) / 2 :=
    (Real.rpow_le_rpow hR.le hRR (mul_pos zero_lt_two hs).le).trans hRTime
  have hT : I ⊆ J := Ioo_subset_Ioo (by
    have hStart : -β < t₀ := hz.1.1
    linarith only [hStart, hTime, hβ₁]) hz.1.2.le
  have hB : ball x₀ R ⊆ ball (0 : Space d) 1 := by
    intro x hx
    have hDist := mem_ball.mp hx
    have hCenter := mem_ball.mp hz.2.2
    have hRfit := hRR.trans hR16
    exact mem_ball.mpr ((dist_triangle x x₀ 0).trans_lt
      (by linarith only [hDist, hCenter, hRfit]))
  have hE : E ⊆ B := inter_subset_inter_right _ hB
  have hU := IsWeakSolution.restrict s K J I B E u f hu isOpen_Ioo hT
    (hΩ.1.inter isOpen_ball) hE
  have hUZero := ae_restrict_of_ae_restrict_of_subset
    (prod_mono hT (Set.sdiff_subset_sdiff_left hB)) huZero
  have hHeight : ∀ᵐ z ∂volume.restrict (I ×ˢ (univ : Set (Space d))), |u z| ≤ M.toReal :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono hT Subset.rfl)
      (Interior.ae_abs_le_eLpNorm_top_toReal (volume.restrict (J ×ˢ univ)) u hM)
  have hF₀ : F₀ ≤ F := frozen_mixed_source_norm_mono q r hT hE hu.2.2.2.2.1
  obtain ⟨hTail, hExcess⟩ := hStep hz R hR hRR u f M.toReal ENNReal.toReal_nonneg
    hU hUZero hHeight (hF₀.trans_lt hF) m
  refine ⟨hTail, hExcess.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (ENNReal.toReal_mono hF.ne hF₀)) (Real.rpow_nonneg hR.le _)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
