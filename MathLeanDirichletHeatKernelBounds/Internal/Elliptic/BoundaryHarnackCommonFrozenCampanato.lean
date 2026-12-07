/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.VariableBarrierQuotientCampanato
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

/-! A single stationary frozen-barrier profile for every forcing exponent class. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open Variational.Applications
open scoped ENNReal

private abbrev CommonFrozenProfile {d : ℕ} (s b H : ℝ) (Ω D : Set (Space d))
    (g ψ : Space d → ℝ) (K : Kernel d) : Prop :=
  MemHs s ψ ∧ Continuous ψ ∧ (∀ x ∉ D, ψ x = g x) ∧
  (∀ x ∈ ball (0 : Space d) 3 \ D, ψ x = 0) ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
  (∀ p : HsZero d s D, energyForm K 0 ψ (Hs.toL2 s (p : Hs d s)) = 0) ∧
  (∀ v : Space d → ℝ, MemHs s v → v =ᵐ[volume.restrict Dᶜ] g →
    (∀ p : HsZero d s D, energyForm K 0 v (Hs.toL2 s (p : Hs d s)) = 0) →
    v =ᵐ[volume] ψ) ∧
  (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) ∧
  (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4),
    b * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s)

private abbrev CommonFrozenHomogeneous {d : ℕ} (s ε a₀ H A C : ℝ) (Ω : Set (Space d))
    (K : Kernel d) (ψ : Space d → ℝ) : Prop :=
  HasPhysicalBoundaryExpansionOnPatch s ε a₀ H Ω K ψ ∧
  ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ Ω ∩ ball (0 : Space d) (1 / 8) →
  ∀ R : ℝ, 0 < R → R ≤ 1 / 8 →
  let I (r : ℝ) := backwardInterval s t₀ r
  let Q (r : ℝ) := centeredCylinder s Ω t₀ x₀ r
  IsWeakSolution s K (I R) (Ω ∩ ball x₀ R) (fun z => ψ z.2) 0 ∧
  ∀ u : SpaceTime d → ℝ,
    let q (z : SpaceTime d) := u z / ψ z.2
    let m (r : ℝ) := cylinderAverage s Ω t₀ x₀ r q
    let U (r : ℝ) (z : SpaceTime d) := u z - m r * ψ z.2
    let p := (d : ℝ) + 2 * s
    let ℓ (r : ℝ) := max r (boundaryDistance Ω x₀)
    let T (r : ℝ) := tailTimeNorm ∞ (I r) s (r / 4) x₀ (U r)
    let X (r : ℝ) := (∫ z in Q r, |q z - m r|) + (ℓ r) ^ (-s) * r ^ p * (T r).toReal
    IsWeakSolution s K (I R) (Ω ∩ ball x₀ R) u 0 →
    u =ᵐ[volume.restrict (I R ×ˢ (ball x₀ R \ Ω))] 0 →
    IntegrableOn q (Q R) volume → T R < ∞ →
    (∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 16 →
      ∀ᵐ t ∂volume.restrict (I ρ),
        (∫ x in Ω ∩ ball x₀ ρ, |q (t, x) - m ρ|) ≤
          A * ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) * X R) ∧
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 16 → T ρ < ∞ ∧
      X ρ ≤ C * (ρ / R) ^ (p + ε) * X R

private theorem commonFrozen_select_profile {d : ℕ} {s lower upper b H ε a₀ A C : ℝ}
    {Ω D : Set (Space d)} {g : Space d → ℝ}
    (hBarriers : ∀ (K : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K) →
      (∀ x y a, K (x + a) (y + a) = K x y) →
      ∃ ψ : Space d → ℝ,
        MemHs s ψ ∧ Continuous ψ ∧ (∀ x ∉ D, ψ x = g x) ∧
        (∀ x ∈ ball (0 : Space d) 3 \ D, ψ x = 0) ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K) 0 ψ (Hs.toL2 s (p : Hs d s)) = 0) ∧
        (∀ v : Space d → ℝ, MemHs s v → v =ᵐ[volume.restrict Dᶜ] g →
          (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K) 0 v (Hs.toL2 s (p : Hs d s)) = 0) →
          v =ᵐ[volume] ψ) ∧
        (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) ∧
        (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4),
          b * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s) ∧
        CommonFrozenHomogeneous s ε a₀ H A C Ω (fun _ => K) ψ) :
    ∃ ψ : Kernel d → ℝ → Space d → Space d → ℝ,
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
      ∀ (t₀ : ℝ) (x₀ : Space d),
        CommonFrozenProfile s b H Ω D g (ψ K t₀ x₀) (frozenKernel K t₀ x₀) ∧
        CommonFrozenHomogeneous s ε a₀ H A C Ω (frozenKernel K t₀ x₀) (ψ K t₀ x₀) := by
  classical
  let ψ : Kernel d → ℝ → Space d → Space d → ℝ :=
    fun K t₀ x₀ =>
      let K₀ := frozenKernel K t₀ x₀ 0
      if hK₀ : IsEllipticKernel s lower upper (fun _ : ℝ => K₀) then
        Classical.choose (hBarriers K₀ hK₀
          (fun x y a => frozenKernel_translation_invariant K t₀ x₀ 0 a x y))
      else fun _ => 0
  refine ⟨ψ, ?_⟩
  intro K hK t₀ x₀
  let K₀ := frozenKernel K t₀ x₀ 0
  have hK₀ : IsEllipticKernel s lower upper (fun _ : ℝ => K₀) :=
    frozenKernel_isElliptic hK t₀ x₀
  have hTrans : ∀ x y a, K₀ (x + a) (y + a) = K₀ x y :=
    fun x y a => frozenKernel_translation_invariant K t₀ x₀ 0 a x y
  have hBarrier := Classical.choose_spec (hBarriers K₀ hK₀ hTrans)
  have hK₀' : IsEllipticKernel s lower upper (fun _ : ℝ => frozenKernel K t₀ x₀ 0) := hK₀
  have hChoice : ψ K t₀ x₀ = Classical.choose (hBarriers K₀ hK₀ hTrans) := by
    simp only [ψ, dite_eq_left hK₀']
  rw [hChoice]
  rcases hBarrier with ⟨hHs, hψ, hExt, hZero, hRange, hForm, hUnique, hHold, hPowers, hRest⟩
  exact ⟨⟨hHs, hψ, hExt, hZero, hRange, hForm, hUnique, hHold, hPowers⟩, hRest⟩

private theorem commonFrozen_parent_data {d : ℕ}
    {s R t₀ : ℝ} {q r : ℝ≥0∞} {x₀ : Space d} {Ω : Set (Space d)} (hΩ : IsOpen Ω)
    (hR8 : R ≤ 1 / 8) (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 8))
    (K : Kernel d) (u f : SpaceTime d → ℝ) (J : Set ℝ) :
    let I := backwardInterval s t₀ R
    let B := Ω ∩ ball (0 : Space d) 1
    let M := eLpNorm u ∞ (volume.restrict (J ×ˢ univ))
    let F := mixedLpNorm q r J B f
    I ⊆ J → IsWeakSolution s K J B u f →
    (u =ᵐ[volume.restrict (J ×ˢ (ball (0 : Space d) 1 \ Ω))] 0) →
    M < ∞ → F < ∞ →
    ball x₀ R ⊆ ball (0 : Space d) (1 / 4) ∧
    IsWeakSolution s K I (Ω ∩ ball x₀ R) u f ∧
    (u =ᵐ[volume.restrict (I ×ˢ (ball x₀ R \ Ω))] 0) ∧
    mixedLpNorm q r I (Ω ∩ ball x₀ R) f ≤ F ∧
    mixedLpNorm q r I (Ω ∩ ball x₀ R) f < ∞ ∧
    (∀ᵐ z ∂volume.restrict (I ×ˢ (univ : Set (Space d))), |u z| ≤ M.toReal) ∧
    (∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) 1), |u z| ≤ M.toReal) := by
  intro I B M F hIJ hu huZero hM hF
  have hBall : ball x₀ R ⊆ ball (0 : Space d) (1 / 4) :=
    ball_subset_ball' (by linarith only [mem_ball.mp hx₀, hR8])
  have hBall₁ := hBall.trans (ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1))
  have hBody : Ω ∩ ball x₀ R ⊆ B := inter_subset_inter_right Ω hBall₁
  have hBase := IsWeakSolution.restrict s K J (I) B (Ω ∩ ball x₀ R) u f hu
    isOpen_Ioo hIJ (hΩ.inter isOpen_ball) hBody
  have hLocalZero : u =ᵐ[volume.restrict (I ×ˢ (ball x₀ R \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono hIJ (Set.sdiff_subset_sdiff_left hBall₁)) huZero
  have hLocalF := frozen_mixed_source_norm_mono q r hIJ hBody hu.2.2.2.2.1
  have hLocalFin := hLocalF.trans_lt hF
  have hMabs : ∀ᵐ z ∂volume.restrict (I ×ˢ (univ : Set (Space d))), |u z| ≤ M.toReal :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono hIJ le_rfl)
      (Interior.ae_abs_le_eLpNorm_top_toReal (volume.restrict (J ×ˢ univ)) u hM)
  have hMlocal : ∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) 1), |u z| ≤ M.toReal :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono le_rfl (subset_univ _)) hMabs
  exact ⟨hBall, hBase, hLocalZero, hLocalF, hLocalFin, hMabs, hMlocal⟩

private theorem commonFrozen_radii {s Rf : ℝ} (hs₂ : 0 < 2 * s) (hRf : 0 < Rf) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ ≤ 1 / 16 ∧
      ∀ t₀ R : ℝ, 0 < R → R ≤ R₀ → t₀ ∈ Ioo (-((1 / 8 : ℝ) ^ (2 * s))) 0 →
        let a := R / 8
        let I (r : ℝ) := backwardInterval s t₀ r
        let J := Ioo (-1 : ℝ) 0
        0 < a ∧ a ≤ R ∧ a ≤ Rf ∧ t₀ ∈ J ∧ I R ⊆ J ∧ I a ⊆ I R := by
  let β := (1 / 8 : ℝ) ^ (2 * s)
  have hβ : β < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs₂
  let Rt := ((1 - β) / 2) ^ (2 * s)⁻¹
  have hRt : 0 < Rt := Real.rpow_pos_of_pos (by linarith only [hβ]) _
  have hRtPow : Rt ^ (2 * s) = (1 - β) / 2 :=
    Real.rpow_inv_rpow (by linarith only [hβ]) hs₂.ne'
  let R₀ := min (1 / 16 : ℝ) (min (8 * Rf) Rt)
  have hR₀ : 0 < R₀ := lt_min (by norm_num) (lt_min (by positivity) hRt)
  have hR₀₁ : R₀ ≤ 1 / 16 := min_le_left _ _
  refine ⟨R₀, hR₀, hR₀₁, ?_⟩
  intro t₀ R hR hRR ht a I J
  have htJ : t₀ ∈ J := ⟨by linarith only [ht.1, hβ], ht.2⟩
  have ha : 0 < a := by dsimp only [a]; positivity
  have haR : a ≤ R := by dsimp only [a]; linarith only [hR]
  have haRf : a ≤ Rf := by
    have h := (hRR.trans (min_le_right _ _)).trans (min_le_left _ _ : min (8 * Rf) Rt ≤ 8 * Rf)
    dsimp only [a]
    linarith only [h]
  have hRtR := (hRR.trans (min_le_right _ _)).trans (min_le_right (8 * Rf) Rt)
  have hRPow := (Real.rpow_le_rpow hR.le hRtR hs₂.le).trans_eq hRtPow
  have hIJ : I R ⊆ J := Ioo_subset_Ioo (by linarith only [ht.1, hβ, hRPow]) ht.2.le
  have hs : 0 < s := by linarith only [hs₂]
  have hIaR : I a ⊆ I R := backwardInterval_subset
    (sub_le_sub_left (radius_two_mul_s_mono hs ha haR) _) le_rfl
  exact ⟨ha, haR, haRf, htJ, hIJ, hIaR⟩

private theorem commonFrozen_correction_norm {d : ℕ} {s t₀ a : ℝ} {x₀ : Space d}
    (w : SpaceTime d → ℝ) :
    let N := ⨆ t : ℝ, ⨆ (_ : t ∈ Ioc (t₀ - a ^ (2 * s)) t₀),
      eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ a))
    N < ∞ →
    let L := N.toReal
    0 ≤ L ∧
      (∀ᵐ t ∂volume.restrict (backwardInterval s t₀ a),
        eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ a)) ≤ ENNReal.ofReal L) := by
  intro N hNFin L
  let I := backwardInterval s t₀
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hEqNorm : ENNReal.ofReal L = N := ENNReal.ofReal_toReal hNFin.ne
  have hwL2 : ∀ᵐ t ∂volume.restrict (I a),
      eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ a)) ≤ ENNReal.ofReal L := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (I a))] with t ht'
    rw [hEqNorm]
    exact le_iSup_of_le t (le_iSup_of_le ⟨ht'.1, ht'.2.le⟩ le_rfl)
  exact ⟨hL, hwL2⟩

private theorem commonFrozen_tail_data {d : ℕ} (hd : 0 < d)
    {s σ R t₀ Cb M : ℝ} (hσ₂ : σ < 2 * s) (hR : 0 < R) (hCb : 0 < Cb) (hM0 : 0 ≤ M)
    (x₀ : Space d) (u : SpaceTime d → ℝ)
    (hBoundedTail : ∀ (a b : ℝ), a < b → ∀ (x₀ : Space d) (R U : ℝ), 0 < R → 0 ≤ U →
        ∀ (p : ℝ≥0∞) (u : SpaceTime d → ℝ),
          AEStronglyMeasurable u
            ((volume : Measure (SpaceTime d)).restrict
              (Ioo a b ×ˢ (Set.univ : Set (Space d)))) →
          (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
              (Ioo a b ×ˢ (Set.univ : Set (Space d))), |u z| ≤ U) →
          (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
            tail s R x₀ u t ≤ ENNReal.ofReal (Cb * U)) ∧
          (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b), tail s R x₀ u t < ∞) ∧
          MemLp (fun t => (tail s R x₀ u t).toReal) p
            ((volume : Measure ℝ).restrict (Ioo a b))) :
    let I := backwardInterval s t₀ R
    let S := tailTimeNorm ∞ I s 1 (0 : Space d) u
    let P := modifiedTailTimeNorm ∞ I s σ (ball 0 1) (R / 128) x₀ u
    let Tₐ := (64 : ℝ) ^ (2 * s - σ) * P.toReal
    AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
    (∀ᵐ z ∂volume.restrict (I ×ˢ (univ : Set (Space d))), |u z| ≤ M) →
    (∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
    S < ∞ ∧ S.toReal ≤ Cb * M ∧ 0 ≤ Tₐ ∧
      (∀ᵐ t ∂volume.restrict I, modifiedTail s σ (ball 0 1) (4 * (R / 8)) x₀ u t ≤
        ENNReal.ofReal Tₐ) := by
  intro I S P Tₐ hu hMabs hMlocal
  have hTimeLen : t₀ - R ^ (2 * s) < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  have hFar := (hBoundedTail _ _ hTimeLen 0 1 M one_pos hM0 ∞ u hu hMabs).1
  have hS : S ≤ ENNReal.ofReal (Cb * M) :=
    ordinaryTailTimeNorm_top_le_of_ae s 1 I 0 u hu _ hFar
  have hSFin := hS.trans_lt ENNReal.ofReal_lt_top
  have hSReal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hS).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hCb.le hM0))
  obtain ⟨hTₐ, hTailₐ⟩ := frozen_quotient_modified_tail_bound hd hσ₂ hR hM0
    I x₀ u hu hMlocal
  exact ⟨hSFin, hSReal, hTₐ, hTailₐ⟩

private theorem commonFrozen_holder_unit {d : ℕ} {s σ upper : ℝ} {K : Kernel d}
    (hHolder : IsHolderKernelOn s σ upper (Ioo (-1 : ℝ) 0 ×ˢ univ) K) :
    IsHolderKernelOn s σ upper (cylinder s univ 1) K := by
  intro t x y hx hy
  exact hHolder t x y ⟨by simpa only [cylinder, Real.one_rpow] using hx.1, mem_univ _⟩
    ⟨by simpa only [cylinder, Real.one_rpow] using hy.1, mem_univ _⟩

-- The barrier and its homogeneous recurrence are fixed before the exponent pair.
/-- One canonical separated stationary barrier family works for every
admissible mixed source exponent pair. For each pair, the actual frozen
correction proof gives the full variable-coefficient Campanato estimate for
that same profile. The constants may depend on the exponent pair, but are
chosen before the time-dependent kernel and center. -/
theorem boundary_harnack_common_frozen_barrier_quotient_campanato_exists
    {d : ℕ} {s α σ ε lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hε : 0 < ε) (hεs : ε < s) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω D : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hD : IsC1AlphaDomain α D)
    (h₀ : (0 : Space d) ∈ frontier Ω) (hIn : Ω ∩ ball 0 1 ⊆ D)
    (hOut : D ⊆ Ω ∩ ball 0 2) :
    ∃ (g : Space d → ℝ) (b H : ℝ)
      (ψ : Kernel d → ℝ → Space d → Space d → ℝ),
      0 < b ∧ 0 < H ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧ HasCompactSupport g ∧
      tsupport g ⊆ {x | 4 < ‖x‖ ∧ ‖x‖ < 5} ∧
      (∀ x y, ‖x‖ = ‖y‖ → g x = g y) ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ g ≠ 0 ∧
      (∀ K : Kernel d, IsEllipticKernel s lower upper K →
        ∀ (t₀ : ℝ) (x₀ : Space d),
          MemHs s (ψ K t₀ x₀) ∧ Continuous (ψ K t₀ x₀) ∧
          (∀ x ∉ D, ψ K t₀ x₀ x = g x) ∧
          (∀ x ∈ ball (0 : Space d) 3 \ D, ψ K t₀ x₀ x = 0) ∧
          (∀ x, 0 ≤ ψ K t₀ x₀ x ∧ ψ K t₀ x₀ x ≤ 1) ∧
          (∀ w : HsZero d s D,
            energyForm (frozenKernel K t₀ x₀) 0 (ψ K t₀ x₀)
              (Hs.toL2 s (w : Hs d s)) = 0) ∧
          (∀ v : Space d → ℝ, MemHs s v → v =ᵐ[volume.restrict Dᶜ] g →
            (∀ w : HsZero d s D,
              energyForm (frozenKernel K t₀ x₀) 0 v
                (Hs.toL2 s (w : Hs d s)) = 0) →
            v =ᵐ[volume] (ψ K t₀ x₀)) ∧
          (∀ x y, |ψ K t₀ x₀ x - ψ K t₀ x₀ y| ≤ H * ‖x - y‖ ^ s) ∧
          (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4),
            b * boundaryDistance Ω x ^ s ≤ ψ K t₀ x₀ x ∧
            ψ K t₀ x₀ x ≤ H * boundaryDistance Ω x ^ s)) ∧
      ∀ {q r : ℝ≥0∞}, (hq : 1 ≤ q) → (hr : 1 ≤ r) →
        (hgap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s) →
        ∃ (C R₀ : ℝ), 0 < C ∧ 0 < R₀ ∧ R₀ ≤ 1 / 16 ∧
          let J := Ioo (-1 : ℝ) 0
          ∀ K : Kernel d, IsEllipticKernel s lower upper K →
          IsHolderKernelOn s σ upper (J ×ˢ univ) K →
          ∀ (t₀ : ℝ) (x₀ : Space d),
          (t₀, x₀) ∈ cylinder s Ω (1 / 8) →
          ∀ (u f : SpaceTime d → ℝ),
            let B := Ω ∩ ball (0 : Space d) 1
            let M := eLpNorm u ∞ (volume.restrict (J ×ˢ univ))
            let F := mixedLpNorm q r J B f
            let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
            let p := (d : ℝ) + 2 * s
            let X (a : ℝ) := barrierQuotientExcess s Ω t₀ x₀ (ψ K t₀ x₀) u a (a / 128)
            let T (a : ℝ) := barrierQuotientTailNorm s Ω t₀ x₀ (ψ K t₀ x₀) u a (a / 128)
            IsWeakSolution s K J B u f →
            u =ᵐ[volume.restrict (J ×ˢ (ball (0 : Space d) 1 \ Ω))] 0 →
            M < ∞ → F < ∞ →
            ∀ R : ℝ, 0 < R → R ≤ R₀ → ∀ m : ℕ,
              let ρ := ((128 : ℝ)⁻¹) ^ m * R
              T ρ < ∞ ∧
              X ρ ≤ C * ((((128 : ℝ)⁻¹) ^ m) ^ (p + ε) * X R +
                R ^ σ * morreyExcess s σ Ω t₀ x₀ R u +
                R ^ ((d : ℝ) + 3 * s - k) * (M.toReal + F.toReal)) := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (show 0 < 2 * s by positivity) hds)
  have hΩc : Ωᶜ.Nonempty := by
    have hFront := h₀
    rw [hΩ.1.frontier_eq] at hFront
    exact ⟨0, hFront.2⟩
  classical
  have hs₂ : 0 < 2 * s := by positivity
  have hσ₂ : σ < 2 * s := hσs.trans (by linarith only [hs])
  refine (separated_exterior_barrier_quotient_excess_decay_exists
    hs hs₁ hds hlower hupper hα hαs hε hεs Ω D hΩ hD h₀ hIn hOut).elim fun g hSeparated =>
      hSeparated.elim fun a₀ h => h.elim fun b h => h.elim fun H h =>
        h.elim fun A h => h.elim fun C₀ h => ?_
  rcases h.2.2 with ⟨hb, hH, hA, hC₀, hg, hgComp, hgSupp, hgRad, hgRange, hgNZ, hBarriers⟩
  refine (bounded_patch_cylinder_real_volume_lower_exists
    hd hΩ hα hΩc hs 0 (1 / 8) (1 / 8) (by norm_num) (by norm_num)).elim fun b₀ hDensityData => ?_
  have hb₀ := hDensityData.1
  have hDensity := hDensityData.2
  refine (frozen_barrier_quotient_excess_of_correction_exists
    hd hs hε hb hH hb₀ hA hC₀).elim fun C₁ hCompareData => ?_
  have hC₁ := hCompareData.1
  have hCompare := hCompareData.2
  refine (bounded_ordinary_tail_time_memLp_all hd hs).elim fun Cb hTailData => ?_
  have hCb := hTailData.1
  have hBoundedTail := hTailData.2
  obtain ⟨ψ, hBarrierData⟩ := commonFrozen_select_profile hBarriers
  have hProfile (K : Kernel d) (hK : IsEllipticKernel s lower upper K) (t₀ : ℝ) (x₀ : Space d) :=
    (hBarrierData K hK t₀ x₀).1
  refine ⟨g, b, H, ψ, hb, hH, hg, hgComp, hgSupp, hgRad, hgRange, hgNZ,
    hProfile, ?_⟩
  intro q r hq hr hgap
  obtain ⟨Cf, Rf, hCf, hRf, hFreeze⟩ := frozen_weighted_replacement_with_integrability_exists
    hd hs hs₁ hds ⟨hα, hαs.trans hs₁⟩ hσ.le hσ₂ hlower hupper hq hr
    (by linarith only [hgap, hs]) hΩ hΩc
  obtain ⟨R₀, hR₀, hR₀₁, hRadii⟩ := commonFrozen_radii hs₂ hRf
  let G := (64 : ℝ) ^ (2 * s - σ)
  let B₀ := 1 + Cf * (G + (1 + Cb))
  have hB₀ : 0 < B₀ := by dsimp only [B₀]; positivity
  let C := 1 + C₁ * B₀
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, R₀, hC, hR₀, hR₀₁, ?_⟩
  intro J K hK hHolder t₀ x₀ hz u f B M F k p X T hu huZero hM hF R hR hRR
  obtain ⟨hψData, _, hAll⟩ := hBarrierData K hK t₀ x₀
  have hψ := hψData.2.1
  have hZero := hψData.2.2.2.1
  have hRange := hψData.2.2.2.2.1
  have hHold := hψData.2.2.2.2.2.2.2.1
  have hPowers := hψData.2.2.2.2.2.2.2.2
  have hx : x₀ ∈ Ω ∩ ball (0 : Space d) (1 / 8) := hz.2
  have ht : t₀ ∈ Ioo (-((1 / 8 : ℝ) ^ (2 * s))) 0 := hz.1
  let I (r : ℝ) := backwardInterval s t₀ r
  let Q (r : ℝ) := centeredCylinder s Ω t₀ x₀ r
  let a := R / 8
  let ℓ := max R (boundaryDistance Ω x₀)
  have hR16 : R ≤ 1 / 16 := hRR.trans hR₀₁
  have hR1 : R ≤ 1 := hR16.trans (by norm_num)
  have hR8 : R ≤ 1 / 8 := hR16.trans (by norm_num)
  have hℓ : 0 < ℓ := hR.trans_le (le_max_left _ _)
  obtain ⟨ha, haR, haRf, htJ, hIJ, hIaR⟩ := hRadii t₀ R hR hRR ht
  obtain ⟨hBall, hBase, hLocalZero, hLocalF, hLocalFin, hMabs, hMlocal⟩ :=
    commonFrozen_parent_data (q := q) (r := r) hΩ.1 hR8 hx.2 K u f J hIJ hu huZero hM hF
  have hM0 : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  let S := tailTimeNorm ∞ (I R) s 1 (0 : Space d) u
  let P := modifiedTailTimeNorm ∞ (I R) s σ (ball 0 1) (R / 128) x₀ u
  let Tₐ := G * P.toReal
  obtain ⟨hSFin, hSReal, hTₐ, hTailₐ⟩ := commonFrozen_tail_data hd hσ₂ hR hCb hM0 x₀ u
    hBoundedTail hBase.2.2.2.1 hMabs hMlocal
  have hHolder' := commonFrozen_holder_unit hHolder
  have hEight : 8 * a = R := by dsimp only [a]; ring
  have hxHalf : x₀ ∈ ball (0 : Space d) (1 / 2) := ball_subset_ball (by norm_num) hx.2
  obtain ⟨w, hv, hwSupport, _, hw, hNFin, _, hWu, hWw, hBudget⟩ :=
    hFreeze K hK hHolder' t₀ x₀ htJ hxHalf a ha haRf u f M.toReal Tₐ hM0 hTₐ
      (by simpa only [hEight] using hBase) (by simpa only [hEight] using hLocalZero)
      (by simpa only [hEight] using hLocalFin) (by simpa only [hEight] using hMlocal)
      (by simpa only [hEight] using hSFin) (by simpa only [hEight] using hTailₐ)
  let N := ⨆ t : ℝ, ⨆ (_ : t ∈ Ioc (t₀ - a ^ (2 * s)) t₀),
    eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ a))
  let L := N.toReal
  obtain ⟨hL, hwL2⟩ := commonFrozen_correction_norm w hNFin
  have hPowersR (x : Space d) (hx' : x ∈ Ω ∩ ball x₀ R) :=
    hPowers x ⟨hx'.1, hBall hx'.2⟩
  have hZeroR (x : Space d) (hx' : x ∈ ball x₀ R \ Ω) : ψ K t₀ x₀ x = 0 :=
    hZero x ⟨ball_subset_ball (by norm_num) (hBall hx'.1), fun h => hx'.2 (hOut h).1⟩
  have hDens (r₀ : ℝ) (hr₀ : 0 < r₀) (hrR : r₀ ≤ R) :
      b₀ * r₀ ^ p ≤ (volume : Measure (SpaceTime d)).real (Q r₀) :=
    hDensity x₀ (subset_closure hx.1) hx.2 t₀ r₀ hr₀ (hrR.trans hR8)
  have hQuM : AEStronglyMeasurable u (volume.restrict (Q R)) :=
    hBase.2.2.2.1.mono_measure (Measure.restrict_mono
      (prod_mono le_rfl (subset_univ _)) le_rfl)
  have hQu := (barrier_quotient_integrable_and_mass_le hb Ω hΩ.1 hΩc t₀ x₀ R
    (ψ K t₀ x₀) hψ.measurable u (fun x hx' => (hPowersR x hx').1) hQuM
    (by simpa only [hEight, centeredCylinder] using hWu)).1
  have hTR : T R < ∞ := bounded_barrier_quotient_tail_finite hd hs Ω t₀ x₀ hR
    (by positivity) hM0 (ψ K t₀ x₀) hψ hRange u hBase.2.2.2.1 hMabs
  let v (z : SpaceTime d) := u z - w z
  have hvZero : v =ᵐ[volume.restrict (I a ×ˢ (ball x₀ a \ Ω))] 0 :=
    frozen_quotient_correction_zero_exterior hΩ.1.measurableSet measurableSet_Ioo hIaR
      measurableSet_ball (ball_subset_ball haR) hLocalZero hwSupport
  have hSplit := hCompare Ω hΩ.1 hΩc t₀ x₀ hx.1 R hR (ψ K t₀ x₀) hψ hHold hPowersR hZeroR
    u w L hL hBase.2.2.2.1 hLocalZero hQu hTR hDens hw hwSupport hwL2 hWw
    (fun hqv htV => (hAll t₀ x₀ hx a ha (haR.trans hR8)).2 v hv hvZero hqv htV)
  let E := (∫ z in Q a, |w z| / boundaryDistance Ω z.2 ^ s) +
    (max a (boundaryDistance Ω x₀)) ^ (-s) * a ^ (2 * s + (d : ℝ) / 2) * L
  let Φ := morreyExcess s σ Ω t₀ x₀ R u
  let Z := R ^ ((d : ℝ) + 3 * s - k) * (M.toReal + F.toReal)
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
    (M := M.toReal) (S := S.toReal) (F := F.toReal)
    (F₀ := (mixedLpNorm q r (I R) (Ω ∩ ball x₀ R) f).toReal) (C := Cb)
    hs hσ.le hσ₂ hk hk₂ hR hR1 hℓ
    (integral_nonneg fun _ => div_nonneg (abs_nonneg _)
      (Real.rpow_nonneg (boundaryDistance_nonneg _ _) _))
    ENNReal.toReal_nonneg hM0 ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (ENNReal.toReal_mono hF.ne hLocalF) hCb.le hSReal
  have hE : E ≤ Cf * (G * Y + (1 + Cb) * Z) := by
    rw [hEight] at hBudget
    change E ≤ Cf * (G * (R ^ σ * Φ) +
      (1 + Cb) * (R ^ ((d : ℝ) + 3 * s - k) * (M.toReal + F.toReal)))
    rw [← mul_assoc G, ← mul_assoc (1 + Cb)]
    exact hBudget.trans (mul_le_mul_of_nonneg_left hError hCf.le)
  have hB₀One : 1 ≤ B₀ := le_add_of_nonneg_right (by positivity)
  have hE' : E ≤ B₀ * (Y + Z) :=
    frozen_quotient_error_le hCf.le (by dsimp only [G]; positivity) hCb.le hY hZ hE
  have hX : 0 ≤ X R := barrierQuotientExcess_nonneg s Ω t₀ x₀ (ψ K t₀ x₀) u hR
  exact frozen_barrier_quotient_geometric_recurrence hR hC₁ hB₀One hY hZ X T hX hTR hE' hSplit

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
