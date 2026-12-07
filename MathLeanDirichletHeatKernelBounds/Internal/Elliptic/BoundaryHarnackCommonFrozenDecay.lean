/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundaryHarnackCommonFrozenCampanato
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundaryHarnackSharpData
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientScaleIteration
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientInitialExcess
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientExcessAlgebra
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.BoundedPatchCylinderDensity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.BoundedOrdinaryTail
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation

/-! Endpoint scale decay for the same frozen barrier across source exponents. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open Variational.Applications
open scoped ENNReal

-- Each mixed exponent pair specializes the same barrier and its actual initial excess.
/-- The fixed profile is chosen once before all source exponents. For each
admissible mixed pair, the sharp Morrey budget gives the endpoint quotient
oscillation without changing that profile. -/
theorem boundary_harnack_common_frozen_barrier_decay_exists
    {d : ℕ} {s α σ β lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hβ : 0 < β) (hβσ : β ≤ σ)
    (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω D : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hD : IsC1AlphaDomain α D)
    (h₀ : (0 : Space d) ∈ frontier Ω) (hIn : Ω ∩ ball 0 1 ⊆ D) (hOut : D ⊆ Ω ∩ ball 0 2) :
    ∃ (g : Space d → ℝ) (b H : ℝ)
      (profile : Kernel d → ℝ → Space d → Space d → ℝ),
      0 < b ∧ 0 < H ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧ HasCompactSupport g ∧
      tsupport g ⊆ {x | 4 < ‖x‖ ∧ ‖x‖ < 5} ∧
      (∀ x y, ‖x‖ = ‖y‖ → g x = g y) ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ g ≠ 0 ∧
      (∀ K : Kernel d, IsEllipticKernel s lower upper K →
        ∀ (t₀ : ℝ) (x₀ : Space d),
          MemHs s (profile K t₀ x₀) ∧ Continuous (profile K t₀ x₀) ∧
          (∀ x ∉ D, profile K t₀ x₀ x = g x) ∧
          (∀ x ∈ ball (0 : Space d) 3 \ D, profile K t₀ x₀ x = 0) ∧
          (∀ x, 0 ≤ profile K t₀ x₀ x ∧ profile K t₀ x₀ x ≤ 1) ∧
          (∀ w : HsZero d s D,
            energyForm (frozenKernel K t₀ x₀) 0 (profile K t₀ x₀)
              (Hs.toL2 s (w : Hs d s)) = 0) ∧
          (∀ v : Space d → ℝ, MemHs s v → v =ᵐ[volume.restrict Dᶜ] g →
            (∀ w : HsZero d s D,
              energyForm (frozenKernel K t₀ x₀) 0 v
                (Hs.toL2 s (w : Hs d s)) = 0) →
            v =ᵐ[volume] (profile K t₀ x₀)) ∧
          (∀ x y, |profile K t₀ x₀ x - profile K t₀ x₀ y| ≤ H * ‖x - y‖ ^ s) ∧
          (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4),
            b * boundaryDistance Ω x ^ s ≤ profile K t₀ x₀ x ∧
            profile K t₀ x₀ x ≤ H * boundaryDistance Ω x ^ s)) ∧
      ∀ {q r : ℝ≥0∞}, (hq : 1 ≤ q) → (hr : 1 ≤ r) →
        β ≤ s - ((d : ℝ) * invExponent r + 2 * s * invExponent q) →
        ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ R₀ ≤ 1 / 16 ∧
          let J := Ioo (-1 : ℝ) 0
          ∀ K : Kernel d, IsEllipticKernel s lower upper K →
          IsHolderKernelOn s σ upper (J ×ˢ univ) K →
          ∀ (t₀ : ℝ) (x₀ : Space d), (t₀, x₀) ∈ cylinder s Ω (1 / 8) →
          ∀ (u f : SpaceTime d → ℝ),
          let ψ := profile K t₀ x₀
          let B := Ω ∩ ball (0 : Space d) 1
          let M := eLpNorm u ∞ (volume.restrict (J ×ˢ univ))
          let F := mixedLpNorm q r J B f
          let p := (d : ℝ) + 2 * s
          let X (a : ℝ) := barrierQuotientExcess s Ω t₀ x₀ ψ u a (a / 128)
          let T (a : ℝ) := barrierQuotientTailNorm s Ω t₀ x₀ ψ u a (a / 128)
          IsWeakSolution s K J B u f →
          u =ᵐ[volume.restrict (J ×ˢ (ball (0 : Space d) 1 \ Ω))] 0 →
          M < ∞ → F < ∞ →
          IntegrableOn (fun z => u z / ψ z.2) (centeredCylinder s Ω t₀ x₀ R₀) volume ∧
          (∀ m : ℕ, let ρ := ((128 : ℝ)⁻¹) ^ m * R₀
            T ρ < ∞ ∧ X ρ ≤ C * (M.toReal + F.toReal) * ρ ^ (p + β)) ∧
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ R₀ →
            barrierQuotientMass s Ω t₀ x₀ ψ u ρ ≤ C * (M.toReal + F.toReal) * ρ ^ (p + β) := by
  let p := (d : ℝ) + 2 * s
  let ε := (σ + s) / 2
  let ε₀ := σ - β
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (show 0 < 2 * s by positivity) hds)
  have hΩc : Ωᶜ.Nonempty := by
    have hF := h₀
    rw [hΩ.1.frontier_eq] at hF
    exact ⟨0, hF.2⟩
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hεs : ε < s := by dsimp only [ε]; linarith only [hσs]
  have hβε : β < ε := by dsimp only [ε]; linarith only [hβσ, hσs]
  have hε₀ : 0 ≤ ε₀ := sub_nonneg.mpr hβσ
  obtain ⟨g, b, H, profile, hb, hH, hg, hgComp, hgSupp, hgRad, hgRange, hgNZ, hProperties,
    hCommon⟩ := boundary_harnack_common_frozen_barrier_quotient_campanato_exists
      hs hs₁ hds hα hαs hσ hσs hε hεs hlower hupper Ω D hΩ hD h₀ hIn hOut
  refine ⟨g, b, H, profile, hb, hH, hg, hgComp, hgSupp, hgRad, hgRange, hgNZ, hProperties, ?_⟩
  intro q r hq hr hβk
  let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
  have hk : k < s := by dsimp only [k] at hβk ⊢; linarith only [hβ, hβk]
  obtain ⟨A, R₁, hA, hR₁, _, hVariable⟩ := hCommon hq hr hk
  have hSharpMorreyBudget := boundary_harnack_sharp_morrey_of_unit_data_exists
    hs hs₁ hds hα hαs hσ hσs hlower hupper hq hr hk Ω hΩ hΩc
  have hs₂ : 0 < 2 * s := by positivity
  let windowPower := (1 / 8 : ℝ) ^ (2 * s)
  have hWindowPower : windowPower < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs₂
  let Rt := ((1 - windowPower) / 2) ^ (2 * s)⁻¹
  have hRt : 0 < Rt := Real.rpow_pos_of_pos (by linarith only [hWindowPower]) _
  have hRtPow : Rt ^ (2 * s) = (1 - windowPower) / 2 :=
    Real.rpow_inv_rpow (by linarith only [hWindowPower]) hs₂.ne'
  obtain ⟨Cm, Rsharp, hCm, hRsharp, _, hSharp⟩ := hSharpMorreyBudget
  let Rcap := min Rsharp (1 / 16 : ℝ)
  have hRcap : 0 < Rcap := lt_min hRsharp (by norm_num)
  let R₀ := min (min R₁ Rt) Rcap
  have hR₀ : 0 < R₀ := lt_min (lt_min hR₁ hRt) hRcap
  have hR₀16 : R₀ ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
  have hR₀c : R₀ ≤ min R₁ Rt := min_le_left _ _
  have hR₀sharp : R₀ ≤ Rsharp := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨b₀, hb₀, hDensity⟩ := bounded_patch_cylinder_real_volume_lower_exists
    hd hΩ hα hΩc hs 0 (1 / 8) (1 / 8) (by norm_num) (by norm_num)
  obtain ⟨Ci, hCi, hInitial⟩ := barrier_quotient_initial_excess_le_exists hd hs hb hH hb₀
  obtain ⟨Cb, hCb, hRawTail⟩ := bounded_ordinary_tail_time_memLp_all hd hs
  let Bm := Cm
  have hBm : 0 < Bm := hCm
  have hp : 0 < p := by dsimp only [p]; positivity
  have hγ : p + β ≤ (d : ℝ) + 3 * s - k := by dsimp only [p]; linarith only [hβk]
  obtain ⟨C₁, hC₁, hIter⟩ :=
    barrier_quotient_excess_geometric_decay_exists (σ := σ) hp hβ hβε hγ hA hBm
  let B₀ := Ci * (Bm * R₀ ^ (p - ε₀) + Cb)
  let B₁ := C₁ * (B₀ / R₀ ^ (p + β) + 1)
  let θ := (128 : ℝ)⁻¹
  have hθ : 0 < θ := by norm_num [θ]
  have hθ₁ : θ < 1 := by norm_num [θ]
  let C := B₁ + 2 * θ⁻¹ ^ (p + β) * B₁
  have hB₀ : 0 < B₀ := by dsimp only [B₀]; positivity
  have hB₁ : 0 < B₁ := by dsimp only [B₁]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, R₀, hC, hR₀, hR₀16, ?_⟩
  intro J K hK hHolder t₀ x₀ hz u f ψ B M F p' X T hu huZero hM hF
  obtain ⟨_, hψ, _, _, hRange, _, _, hHold, hPowers⟩ := hProperties K hK t₀ x₀
  let I := backwardInterval s t₀ R₀
  let Q := centeredCylinder s Ω t₀ x₀ R₀
  let N := M.toReal + F.toReal
  let Φ (r : ℝ) := morreyExcess s σ Ω t₀ x₀ r u
  have hN : 0 ≤ N := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hM₀ : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  have hx : x₀ ∈ Ω ∩ ball (0 : Space d) (1 / 8) := hz.2
  have ht : t₀ ∈ Ioo (-windowPower) 0 := hz.1
  have hR₀8 : R₀ ≤ 1 / 8 := hR₀16.trans (by norm_num)
  have hR₀1 : R₀ ≤ 1 := hR₀16.trans (by norm_num)
  have hPow := (Real.rpow_le_rpow hR₀.le (hR₀c.trans (min_le_right _ _)) hs₂.le).trans_eq hRtPow
  have hIJ : I ⊆ J := Ioo_subset_Ioo (by linarith only [ht.1, hWindowPower, hPow]) ht.2.le
  have hBall : ball x₀ R₀ ⊆ ball (0 : Space d) (1 / 4) :=
    ball_subset_ball' (by linarith only [mem_ball.mp hx.2, hR₀8])
  have hBall₁ := hBall.trans (ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1))
  have hBody : Ω ∩ ball x₀ R₀ ⊆ B := inter_subset_inter_right Ω hBall₁
  have hU := IsWeakSolution.restrict s K J I B (Ω ∩ ball x₀ R₀) u f hu
    isOpen_Ioo hIJ (hΩ.1.inter isOpen_ball) hBody
  have hZeroU : u =ᵐ[volume.restrict (I ×ˢ (ball x₀ R₀ \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono hIJ (Set.sdiff_subset_sdiff_left hBall₁)) huZero
  have hHeight : ∀ᵐ z ∂volume.restrict (I ×ˢ (univ : Set (Space d))), |u z| ≤ M.toReal :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono hIJ le_rfl)
      (Interior.ae_abs_le_eLpNorm_top_toReal (volume.restrict (J ×ˢ univ)) u hM)
  have hTimeLen : t₀ - R₀ ^ (2 * s) < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR₀ _)
  let L := Cb * M.toReal
  have hL : 0 ≤ L := mul_nonneg hCb.le hM₀
  have hSharpAt (R : ℝ) (hR : 0 < R) (hRR : R ≤ R₀) :=
    hSharp K hK hHolder t₀ x₀ hz u f hu huZero hM hF R hR (hRR.trans hR₀sharp)
  have hΦ (R : ℝ) (hR : 0 < R) (hRR : R ≤ R₀) : Φ R ≤ Bm * R ^ (p - ε₀) * N := by
    have hBudget := (hSharpAt R hR hRR).2
    have hR1 : R ≤ 1 := hRR.trans hR₀1
    have hPower : R ^ p ≤ R ^ (p - ε₀) :=
      Real.rpow_le_rpow_of_exponent_ge hR hR1 (sub_le_self p hε₀)
    have hExact : Φ R ≤ Cm * N * R ^ p := by
      simpa only [Φ, N, p] using hBudget
    exact hExact.trans ((mul_le_mul_of_nonneg_left hPower (mul_nonneg hCm.le hN)).trans_eq
      (by dsimp only [Bm]; ring))
  have hAt := hPowers x₀ ⟨hx.1, ball_subset_ball (by norm_num) hx.2⟩
  have hAt' : |ψ x₀| ≤ H * boundaryDistance Ω x₀ ^ s := by
    rw [abs_of_nonneg (hRange x₀).1]
    exact hAt.2
  have hRaw := (hRawTail _ _ hTimeLen x₀ (R₀ / 128) M.toReal
    (by positivity) hM₀ ∞ u hU.2.2.2.1 hHeight).1
  obtain ⟨hqU, _, hInitialX⟩ := hInitial Ω hΩ.1 hΩc t₀ x₀ R₀ hR₀ hR₀1 ψ hψ hHold
    (fun x hx' => (hPowers x ⟨hx'.1, hBall hx'.2⟩).1) hAt' u L hL hU.2.2.2.1
    (hSharpAt R₀ hR₀ le_rfl).1
    (hDensity x₀ (subset_closure hx.1) hx.2 t₀ R₀ hR₀ hR₀8) hRaw
  refine ⟨hqU, ?_⟩
  have hℓ : 0 < max R₀ (boundaryDistance Ω x₀) := hR₀.trans_le (le_max_left _ _)
  have hW : (∫ z in Q, |u z| / boundaryDistance Ω z.2 ^ s) ≤ Φ R₀ :=
    le_add_of_nonneg_right (by positivity)
  have hXinit : X R₀ ≤ B₀ * N := by
    refine hInitialX.trans ((mul_le_mul_of_nonneg_left (add_le_add (hW.trans (hΦ R₀ hR₀ le_rfl))
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (ENNReal.toReal_nonneg (a := F))) hCb.le))
      hCi.le).trans_eq ?_)
    dsimp only [B₀]
    ring
  have hCamp (R : ℝ) (hR : 0 < R) (hRR : R ≤ R₀) (m : ℕ) :=
    hVariable K hK hHolder t₀ x₀ hz u f hu huZero hM hF R hR (hRR.trans (hR₀c.trans (min_le_left _
      _))) m
  have hGeometric := hIter R₀ N hR₀ hR₀1 hN X Φ
    (fun R hR => barrierQuotientExcess_nonneg s Ω t₀ x₀ ψ u hR)
    hΦ (fun R hR hRR m => (hCamp R hR hRR m).2) R₀ hR₀ le_rfl
  have hGeo (m : ℕ) : X (θ ^ m * R₀) ≤ B₁ * N * (θ ^ m * R₀) ^ (p + β) := by
    refine (hGeometric m).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add
        (div_le_div_of_nonneg_right hXinit (Real.rpow_nonneg hR₀.le _)) le_rfl) hC₁.le)
      (Real.rpow_nonneg (mul_nonneg (pow_nonneg hθ.le m) hR₀.le) _)).trans_eq ?_)
    dsimp only [B₁]
    ring
  constructor
  · intro m ρ
    refine ⟨(hCamp R₀ hR₀ le_rfl m).1, (hGeo m).trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hN)
      (Real.rpow_nonneg (mul_nonneg (pow_nonneg hθ.le m) hR₀.le) _)
  · intro ρ hρ hρR
    have h := barrier_quotient_mass_all_radii_of_geometric_decay hd hs hθ hθ₁
      (add_nonneg hp.le hβ.le) hR₀ (mul_nonneg hB₁.le hN) Ω t₀ x₀ ψ u hqU hGeo ρ hρ hρR
    refine h.trans ?_
    calc
      _ = (2 * θ⁻¹ ^ (p + β) * B₁) * N * ρ ^ (p + β) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB₁.le) hN)
        (Real.rpow_nonneg hρ.le _)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
