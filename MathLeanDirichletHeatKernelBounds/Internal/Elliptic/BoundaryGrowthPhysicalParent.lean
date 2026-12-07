/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.VariableBarrierQuotientCampanato
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientInitialExcess
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientScaleIteration
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.TerminalQuotientMean
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.MorreyExcessParentScale
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.BoundedOrdinaryTail
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorShiftedData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientExcessAlgebra
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.BoundedPatchCylinderDensity

/-! Sharp terminal boundary growth with the radius of the actual physical parent. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational.Applications
open scoped ENNReal

private theorem terminal_growth_morrey_bounds
    {R p s β B N W : ℝ} (hR : 0 < R) (hRone : R ≤ 1) (hβ : 0 ≤ β)
    (hB : 0 ≤ B) (hN : 0 ≤ N) (Φ : ℝ → ℝ)
    (hMor : ∀ r : ℝ, 0 < r → r ≤ R → Φ r ≤ B * (r ^ (p - β) * R ^ (-(s - β))) * N)
    (hLocal : W ≤ Φ R) :
    (∀ r : ℝ, 0 < r → r ≤ R → Φ r ≤ B * r ^ (p - β) * (R ^ (-(s + β)) * N)) ∧
      W ≤ B * R ^ (p - s) * N := by
  have hΦphys (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      Φ r ≤ B * r ^ (p - β) * R ^ (-(s - β)) * N := by
    exact (hMor r hr hrR).trans_eq (by ring)
  have hΦsmall (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      Φ r ≤ B * r ^ (p - β) * (R ^ (-(s + β)) * N) := by
    have hExp : R ^ (-(s - β)) ≤ R ^ (-(s + β)) :=
      Real.rpow_le_rpow_of_exponent_ge hR hRone (by linarith only [hβ])
    calc
      _ ≤ B * r ^ (p - β) * R ^ (-(s - β)) * N := hΦphys r hr hrR
      _ ≤ (B * r ^ (p - β)) * R ^ (-(s + β)) * N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by positivity)) hN
      _ = _ := by ring
  have hW : W ≤ B * R ^ (p - s) * N := by
    have hExp : R ^ (p - β) * R ^ (-(s - β)) = R ^ (p - s) := by
      rw [← Real.rpow_add hR]
      congr 1
      ring
    calc
      _ ≤ Φ R := hLocal
      _ ≤ B * R ^ (p - β) * R ^ (-(s - β)) * N := hΦphys R hR le_rfl
      _ = _ := by rw [mul_assoc B, hExp]
  exact ⟨hΦsmall, hW⟩

private theorem terminal_growth_forcing_bound
    {p s β r R M F L : ℝ} (hs : 0 < s) (hβs : β ≤ s)
    (hr : 0 < r) (hrR : r ≤ R) (hR : 0 < R) (hRone : R ≤ 1)
    (hM : 0 ≤ M) (hF : 0 ≤ F) (hLF : L ≤ F) :
    r ^ (p + s) * (M + L) ≤ r ^ (p + β) * (R ^ (-(s + β)) * (M + R ^ (2 * s) * F)) := by
  have hPower : r ^ (p + s) = r ^ (p + β) * r ^ (s - β) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have hRPower : R ^ (s - β) = R ^ (-(s + β)) * R ^ (2 * s) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  have hMForce : R ^ (2 * s) * (M + F) ≤ M + R ^ (2 * s) * F := by
    rw [mul_add]
    exact add_le_add (mul_le_of_le_one_left hM
      (Real.rpow_le_one hR.le hRone (mul_pos zero_lt_two hs).le)) le_rfl
  have hForcing : r ^ (p + s) * (M + L) ≤
      r ^ (p + β) * (R ^ (-(s + β)) * (M + R ^ (2 * s) * F)) := by
    rw [hPower, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le _)
    calc
      _ ≤ r ^ (s - β) * (M + F) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hLF)
          (Real.rpow_nonneg hr.le _)
      _ ≤ R ^ (s - β) * (M + F) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hr.le hrR (sub_nonneg.mpr hβs))
          (add_nonneg hM hF)
      _ = R ^ (-(s + β)) * (R ^ (2 * s) * (M + F)) := by rw [hRPower, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hMForce (Real.rpow_nonneg hR.le _)
  exact hForcing

private theorem terminal_growth_base_excess
    {p s β R depth B b C N M W X : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hC : 0 ≤ C) (hb : 0 ≤ b) (hM : 0 ≤ M) (hMN : M ≤ N)
    (hW : W ≤ B * R ^ (p - s) * N)
    (hInit : X ≤ C * (W + (max R depth) ^ (-s) * R ^ p * (b * M))) :
    X / R ^ (p + β) ≤ (C * (B + b)) * (R ^ (-(s + β)) * N) := by
  have hInitialX : X ≤ (C * (B + b)) * R ^ (p - s) * N := by
    have hFactor : (max R depth) ^ (-s) * R ^ p ≤ R ^ (p - s) := by
      calc
        _ ≤ R ^ (-s) * R ^ p :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hR (le_max_left _ _) (neg_nonpos.mpr hs.le))
            (Real.rpow_nonneg hR.le _)
        _ = _ := by rw [← Real.rpow_add hR]; congr 1; ring
    calc
      _ ≤ C * (W + (max R depth) ^ (-s) * R ^ p * (b * M)) := hInit
      _ ≤ C * (B * R ^ (p - s) * N + R ^ (p - s) * (b * N)) :=
        mul_le_mul_of_nonneg_left (add_le_add hW
          (mul_le_mul hFactor (mul_le_mul_of_nonneg_left hMN hb)
            (mul_nonneg hb hM) (Real.rpow_nonneg hR.le _))) hC
      _ = _ := by ring
  have hDivX : X / R ^ (p + β) ≤ (C * (B + b)) * (R ^ (-(s + β)) * N) := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hR _)).mpr
    have hPow : R ^ (-(s + β)) * R ^ (p + β) = R ^ (p - s) := by
      rw [← Real.rpow_add hR]
      congr 1
      ring
    calc
      _ ≤ (C * (B + b)) * R ^ (p - s) * N := hInitialX
      _ = _ := by rw [← hPow]; ring
  exact hDivX

private theorem terminal_growth_average_bound
    {d : ℕ} (hd : 0 < d) {s R b₀ b B N W : ℝ} (hR : 0 < R)
    (hb₀ : 0 < b₀) (hb : 0 < b) (Ω : Set (Space d)) (t₀ : ℝ) (x₀ : Space d)
    (q : SpaceTime d → ℝ)
    (hDensity : b₀ * R ^ ((d : ℝ) + 2 * s) ≤
      (volume : Measure (SpaceTime d)).real (centeredCylinder s Ω t₀ x₀ R))
    (hMass : ∫ z in centeredCylinder s Ω t₀ x₀ R, |q z| ≤ b⁻¹ * W)
    (hW : W ≤ B * R ^ ((d : ℝ) + 2 * s - s) * N) :
    |cylinderAverage s Ω t₀ x₀ R q| ≤ (B / (b₀ * b)) * R ^ (-s) * N := by
  let p := (d : ℝ) + 2 * s
  let Q := centeredCylinder s Ω t₀ x₀ R
  let μ : Measure (SpaceTime d) := volume.restrict Q
  let m := cylinderAverage s Ω t₀ x₀ R q
  let : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (centeredCylinder_volume_ne_top hd s t₀ R x₀ hR Ω)
  have hVol : b₀ * R ^ p ≤ μ.real univ := by
    simpa only [μ, measureReal_restrict_apply_univ] using hDensity
  have hMeanEq : μ.real univ * m = ∫ z, q z ∂μ := by
    simpa only [m, μ, cylinderAverage, smul_eq_mul] using
      (measure_smul_average (μ := μ) (f := q))
  have hAbsMean : (b₀ * R ^ p) * |m| ≤ b⁻¹ * W := by
    calc
      _ ≤ μ.real univ * |m| := mul_le_mul_of_nonneg_right hVol (abs_nonneg _)
      _ = |∫ z, q z ∂μ| := by
        rw [← hMeanEq, abs_mul, abs_of_nonneg (measureReal_nonneg (μ := μ))]
      _ ≤ ∫ z, |q z| ∂μ := abs_integral_le_integral_abs
      _ ≤ _ := hMass
  apply (mul_le_mul_iff_of_pos_left (mul_pos hb₀ (Real.rpow_pos_of_pos hR p))).mp
  refine hAbsMean.trans ((mul_le_mul_of_nonneg_left hW (inv_nonneg.mpr hb.le)).trans_eq ?_)
  have hPow : R ^ p * R ^ (-s) = R ^ (p - s) := by
    rw [← Real.rpow_add hR]
    rfl
  rw [← hPow]
  field_simp [hb.ne', hb₀.ne']

private theorem terminal_growth_from_quotient
    {u ψ m R s β N Cmean Cosc Dθ depthFactor H : ℝ}
    (hR : 0 < R) (hψ : 0 < ψ) (hUpper0 : 0 ≤ H * depthFactor)
    (hψUpper : ψ ≤ H * depthFactor)
    (hMean : |m| ≤ Cmean * R ^ (-s) * N)
    (hPoint : |u / ψ| ≤ |m| + (Cosc * (R ^ (-(s + β)) * N) / Dθ) * R ^ β) :
    |u| ≤ (H * (Cmean + Cosc / Dθ)) * R ^ (-s) * N * depthFactor := by
  have hRpower : R ^ (-(s + β)) * R ^ β = R ^ (-s) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  have hBound : |u / ψ| ≤ (Cmean + Cosc / Dθ) * R ^ (-s) * N := by
    refine (hPoint.trans (add_le_add hMean le_rfl)).trans_eq ?_
    rw [← hRpower]
    ring
  have hAbs : |u| = ψ * |u / ψ| := by
    rw [abs_div, abs_of_pos hψ]
    field_simp [hψ.ne']
  calc
    _ = ψ * |u / ψ| := hAbs
    _ ≤ (H * depthFactor) * ((Cmean + Cosc / Dθ) * R ^ (-s) * N) :=
      mul_le_mul hψUpper hBound (abs_nonneg _) hUpper0
    _ = _ := by ring

-- The comparison and iteration use the same locally restricted source and quotient.
/-- At a terminal point in a fixed physical chart, the sharp order-s boundary
growth is uniform over all sufficiently small fitted parent cylinders. -/
theorem sharp_boundary_terminal_growth_on_fixed_cap_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω D : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hD : IsC1AlphaDomain α D)
    (h₀ : (0 : Space d) ∈ frontier Ω) (hIn : Ω ∩ ball 0 1 ⊆ D) (hOut : D ⊆ Ω ∩ ball 0 2) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ R₀ ≤ 1 / 16 ∧
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d), (t₀, x₀) ∈ cylinder s Ω (1 / 8) →
      ∀ R : ℝ, 0 < R → R ≤ R₀ →
      ∀ (u f : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
        let I := backwardInterval s t₀ R
        let E := Ω ∩ ball x₀ R
        let F := mixedLpNorm ∞ ∞ I E f
        IsWeakSolution s K I E u f →
        u =ᵐ[volume.restrict (I ×ˢ (ball x₀ R \ Ω))] 0 →
        (∀ᵐ z ∂volume.restrict (I ×ˢ univ), |u z| ≤ M) →
        F < ∞ →
        ContinuousWithinAt u (Ioc (t₀ - R ^ (2 * s)) t₀ ×ˢ Ω) (t₀, x₀) →
        |u (t₀, x₀)| ≤ C * R ^ (-s) * (M + R ^ (2 * s) * F.toReal) *
          boundaryDistance Ω x₀ ^ s := by
  have hΩc : Ωᶜ.Nonempty := ⟨0, (hΩ.1.frontier_eq ▸ h₀).2⟩
  have hα₁ : α ∈ Ioo (0 : ℝ) 1 := ⟨hα, hαs.trans hs₁⟩
  let p := (d : ℝ) + 2 * s
  let β := σ / 2
  let ε := (σ + s) / 2
  let θ : ℝ := (128 : ℝ)⁻¹
  have hp : 0 < p := add_pos (Nat.cast_pos.mpr hd) (mul_pos zero_lt_two hs)
  have hβ : 0 < β := half_pos hσ
  have hβs : β < s := by dsimp only [β]; linarith only [hσs, hσ]
  have hβε : β < ε := by dsimp only [β, ε]; linarith only [hs]
  have hε : 0 < ε := hβ.trans hβε
  have hεs : ε < s := by dsimp only [ε]; linarith only [hσs]
  have hθ : 0 < θ := by norm_num [θ]
  have hθ₁ : θ < 1 := by norm_num [θ]
  have hShift : σ - β = β := by dsimp only [β]; ring
  have hMix : (d : ℝ) * invExponent ∞ + 2 * s * invExponent ∞ = 0 := by
    simp only [invExponent_top, mul_zero, add_zero]
  have hGap : (d : ℝ) * invExponent ∞ + 2 * s * invExponent ∞ < s :=
    hMix ▸ hs
  obtain ⟨g, b, H, Cv, Rv, hb, hH, hCv, hRv, hRv16, _, _, _, _, _, _, _, hVariable⟩ :=
    variable_frozen_barrier_quotient_campanato_on_local_parent_exists hs hs₁ hds hα hαs
      hσ hσs hε hεs hlower hupper (by simp) (by simp) hGap Ω D hΩ hD h₀ hIn hOut
  obtain ⟨Cm, Rm, hCm, hRm, _, hMorrey⟩ :=
    morrey_excess_all_radii_with_parent_scale_on_compact_patch_exists hd hs hs₁ hds
      hα₁ hσ hσs hβ hβs hlower hupper hΩ hΩc
  obtain ⟨Cb, hCb, hRaw⟩ := bounded_ordinary_tail_time_memLp_all hd hs
  obtain ⟨b₀, hb₀, hDensity⟩ := bounded_patch_cylinder_real_volume_lower_exists hd hΩ hα hΩc
    hs 0 (1 / 8) (1 / 8) (by norm_num) (by norm_num)
  obtain ⟨Ci, hCi, hInitial⟩ := barrier_quotient_initial_excess_with_scale_le_exists
    hd hs hb hH hb₀
  let B := Cm * (1 + Cb)
  let Cinit := Ci * (B + Cb)
  let Cmean := B / (b₀ * b)
  have hB : 0 < B := mul_pos hCm (add_pos one_pos hCb)
  have hCinit : 0 < Cinit := mul_pos hCi (add_pos hB hCb)
  have hCmean : 0 < Cmean := div_pos hB (mul_pos hb₀ hb)
  obtain ⟨Cg, hCg, hIter⟩ := barrier_quotient_excess_geometric_decay_exists
    (σ := σ) (γ := p + β) hp hβ hβε le_rfl hCv hB
  let Cosc := Cg * (Cinit + 1)
  let Dθ := b₀ * θ ^ p * (1 - θ ^ β)
  let C := H * (Cmean + Cosc / Dθ)
  let R₀ := min Rv Rm
  have hDθ : 0 < Dθ := mul_pos (mul_pos hb₀ (Real.rpow_pos_of_pos hθ _))
    (sub_pos.mpr (Real.rpow_lt_one hθ.le hθ₁ hβ))
  have hCosc : 0 < Cosc := mul_pos hCg (add_pos hCinit one_pos)
  have hC : 0 < C := mul_pos hH (add_pos hCmean (div_pos hCosc hDθ))
  refine ⟨C, R₀, hC, lt_min hRv hRm, (min_le_left _ _).trans hRv16, ?_⟩
  intro K hK hKH t₀ x₀ hz R hR hRR u f M hM I E F hu huZero hBound hF hCont
  have hx : x₀ ∈ Ω := hz.2.1
  have hx₈ : x₀ ∈ ball (0 : Space d) (1 / 8) := hz.2.2
  have hxhalf : x₀ ∈ ball (0 : Space d) (1 / 2) := ball_subset_ball (by norm_num) hx₈
  have ht : t₀ ∈ Ioo (-1 : ℝ) 0 := by
    have htScale := Real.rpow_le_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
      (mul_pos zero_lt_two hs).le
    exact ⟨(neg_le_neg htScale).trans_lt hz.1.1, hz.1.2⟩
  have hRRv : R ≤ Rv := hRR.trans (min_le_left _ _)
  have hRRm : R ≤ Rm := hRR.trans (min_le_right _ _)
  have hR₁₆ : R ≤ 1 / 16 := hRRv.trans hRv16
  have hRone : R ≤ 1 := hR₁₆.trans (by norm_num)
  have hR₈ : R ≤ 1 / 8 := hR₁₆.trans (by norm_num)
  have hIR : t₀ - R ^ (2 * s) < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  obtain ⟨ψ, _, hψ, _, _, hRange, _, _, hHold, hPowers, hStep⟩ :=
    hVariable K hK hKH t₀ x₀
  have hPowersR (x : Space d) (hx' : x ∈ E) :
      b * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s := by
    apply hPowers x
    refine ⟨hx'.1, ?_⟩
    exact mem_ball.mpr ((dist_triangle x x₀ 0).trans_lt (by
      linarith only [mem_ball.mp hx'.2, mem_ball.mp hx₈, hR₈]))
  have hDepth : 0 < boundaryDistance Ω x₀ := boundaryDistance_pos hΩ.1 hΩc hx
  have hAt := hPowersR x₀ ⟨hx, mem_ball_self hR⟩
  have hψ₀ : 0 < ψ x₀ := (mul_pos hb (Real.rpow_pos_of_pos hDepth _)).trans_le hAt.1
  have hAtAbs : |ψ x₀| ≤ H * boundaryDistance Ω x₀ ^ s := by
    rw [abs_of_pos hψ₀]
    exact hAt.2
  let S := tailTimeNorm ∞ I s 1 (0 : Space d) u
  let N := M + R ^ (2 * s) * F.toReal
  let V := R ^ (-(s + β)) * N
  let Φ (r : ℝ) := morreyExcess s σ Ω t₀ x₀ r u
  let X (r : ℝ) := barrierQuotientExcess s Ω t₀ x₀ ψ u r (r / 128)
  let Q (r : ℝ) := centeredCylinder s Ω t₀ x₀ r
  let W := ∫ z in Q R, |u z| / boundaryDistance Ω z.2 ^ s
  have hN : 0 ≤ N := add_nonneg hM (mul_nonneg (Real.rpow_nonneg hR.le _) ENNReal.toReal_nonneg)
  have hV : 0 ≤ V := mul_nonneg (Real.rpow_nonneg hR.le _) hN
  have hMle : M ≤ N := le_add_of_nonneg_right
    (mul_nonneg (Real.rpow_nonneg hR.le _) ENNReal.toReal_nonneg)
  have hSbound := (hRaw _ _ hIR 0 1 M one_pos hM ∞ u hu.2.2.2.1 hBound).1
  have hSle : S ≤ ENNReal.ofReal (Cb * M) :=
    ordinaryTailTimeNorm_top_le_of_ae s 1 I 0 u hu.2.2.2.1 _ hSbound
  have hSFin := hSle.trans_lt ENNReal.ofReal_lt_top
  have hSReal : S.toReal ≤ Cb * M :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hSle).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hCb.le hM))
  have hMor := hMorrey K hK hKH t₀ x₀ ht hxhalf R hR hRRm u f M hM hu huZero hF
    (ae_restrict_of_ae_restrict_of_subset (prod_mono_right (subset_univ _)) hBound) hSFin
  have hData : M + S.toReal + R ^ (2 * s) * F.toReal ≤ (1 + Cb) * N := by
    calc
      _ ≤ M + Cb * M + R ^ (2 * s) * F.toReal := add_le_add (add_le_add le_rfl hSReal) le_rfl
      _ = N + Cb * M := by dsimp only [N]; ring
      _ ≤ N + Cb * N := add_le_add le_rfl (mul_le_mul_of_nonneg_left hMle hCb.le)
      _ = _ := by ring
  obtain ⟨hΦsmall', hW⟩ := terminal_growth_morrey_bounds hR hRone hβ.le hB.le hN Φ
    (fun r hr hrR => ((hMor r hr hrR).2.2.trans
      (mul_le_mul_of_nonneg_left hData (by positivity))).trans_eq (by dsimp [B, p]; ring))
    (show W ≤ Φ R from le_add_of_nonneg_right (by positivity))
  have hΦsmall (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) : Φ r ≤ B * r ^ (p - (σ - β)) * V := by
    rw [hShift]
    exact hΦsmall' r hr hrR
  have hSmallStep (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) (m : ℕ) :
      let a := θ ^ m
      X (a * r) ≤ Cv * (a ^ (p + ε) * X r + r ^ σ * Φ r + r ^ (p + β) * V) := by
    intro a
    let I₁ := backwardInterval s t₀ r
    let E₁ := Ω ∩ ball x₀ r
    let F₁ := mixedLpNorm ∞ ∞ I₁ E₁ f
    have hSubI : I₁ ⊆ I := backwardInterval_subset
      (sub_le_sub_left (radius_two_mul_s_mono hs hr hrR) _) le_rfl
    have hSubB : ball x₀ r ⊆ ball x₀ R := ball_subset_ball hrR
    have hSubE : E₁ ⊆ E := inter_subset_inter_right _ hSubB
    have hf₁ : F₁ ≤ F := frozen_mixed_source_norm_mono ∞ ∞ hSubI hSubE hu.2.2.2.2.1
    have hPde := IsWeakSolution.restrict s K I I₁ E E₁ u f hu isOpen_Ioo hSubI
      (hΩ.1.inter isOpen_ball) hSubE
    have hZero := ae_restrict_of_ae_restrict_of_subset
      (prod_mono hSubI (sdiff_subset_sdiff_left hSubB)) huZero
    have hHeight := ae_restrict_of_ae_restrict_of_subset (prod_mono_left hSubI) hBound
    have hRawStep := (hStep hz r hr (hrR.trans hRRv) u f M hM
      hPde hZero hHeight (hf₁.trans_lt hF) m).2
    have hRaw' : X (a * r) ≤ Cv * (a ^ (p + ε) * X r + r ^ σ * Φ r +
        r ^ (p + s) * (M + F₁.toReal)) := by
      have hExp : (d : ℝ) + 3 * s - ((d : ℝ) * invExponent ∞ + 2 * s * invExponent ∞) = p + s := by
        rw [hMix, sub_zero]
        dsimp only [p]
        ring
      simpa only [hExp] using hRawStep
    have hForcing : r ^ (p + s) * (M + F₁.toReal) ≤ r ^ (p + β) * V :=
      terminal_growth_forcing_bound hs hβs.le hr hrR hR hRone hM ENNReal.toReal_nonneg
        (ENNReal.toReal_mono hF.ne hf₁)
    exact hRaw'.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hForcing) hCv.le)
  have hDensityR (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      b₀ * r ^ p ≤ (volume : Measure (SpaceTime d)).real (Q r) :=
    hDensity x₀ (subset_closure hx) hx₈ t₀ r hr (hrR.trans hR₈)
  have hRawR := (hRaw _ _ hIR x₀ (R / 128) M (by positivity) hM ∞ u
    hu.2.2.2.1 hBound).1
  obtain ⟨hIntQ, hTailQ, hInitQ⟩ := hInitial Ω hΩ.1 hΩc t₀ x₀ R hR hRone ψ hψ hHold
    (fun x hx' => (hPowersR x hx').1) hAtAbs u (Cb * M) (mul_nonneg hCb.le hM)
    hu.2.2.2.1 (hMor R hR le_rfl).1 (hDensityR R hR le_rfl) hRawR
  have hDivX : X R / R ^ (p + β) ≤ Cinit * V :=
    terminal_growth_base_excess hs hR hCi.le hCb.le hM hMle hW hInitQ
  have hGeo (m : ℕ) : X (θ ^ m * R) ≤ Cosc * V * (θ ^ m * R) ^ (p + β) := by
    have he := hIter R V hR hRone hV X Φ
      (fun r hr => barrierQuotientExcess_nonneg s Ω t₀ x₀ ψ u hr)
      hΦsmall hSmallStep R hR le_rfl m
    refine he.trans ?_
    calc
      _ ≤ Cg * (Cinit * V + V) * (θ ^ m * R) ^ (p + β) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add hDivX le_rfl) hCg.le)
          (Real.rpow_nonneg (mul_nonneg (pow_nonneg hθ.le m) hR.le) _)
      _ = _ := by dsimp only [Cosc]; ring
  let q (z : SpaceTime d) := u z / ψ z.2
  have hqCont : ContinuousWithinAt q (Ioc (t₀ - R ^ (2 * s)) t₀ ×ˢ Ω) (t₀, x₀) :=
    hCont.div (hψ.comp continuous_snd).continuousWithinAt hψ₀.ne'
  have hMass : ∫ z in Q R, |q z| ≤ b⁻¹ * W :=
    (barrier_quotient_integrable_and_mass_le hb Ω hΩ.1 hΩc t₀ x₀ R ψ hψ.measurable u
      (fun x hx' => (hPowersR x hx').1)
      (hu.2.2.2.1.mono_measure (Measure.restrict_mono_set _ (prod_mono_right (subset_univ _))))
      (hMor R hR le_rfl).1).2
  have hMean : |cylinderAverage s Ω t₀ x₀ R q| ≤ Cmean * R ^ (-s) * N :=
    terminal_growth_average_bound hd hR hb₀ hb Ω t₀ x₀ q (hDensityR R hR le_rfl) hMass hW
  have hqPoint := abs_terminal_le_of_geometric_cylinder_oscillation hd hs hθ hθ₁ hβ hR hb₀
    (mul_nonneg hCosc.le hV) Ω hΩ.1 t₀ x₀ q hqCont hIntQ
    (fun n => hDensityR _ (mul_pos (pow_pos hθ n) hR)
      (mul_le_of_le_one_left hR.le (pow_le_one₀ hθ.le hθ₁.le)))
    (fun n => (le_add_of_nonneg_right (by positivity)).trans (hGeo n))
  exact terminal_growth_from_quotient hR hψ₀ (mul_nonneg hH.le (Real.rpow_nonneg hDepth.le _))
    hAt.2 hMean hqPoint

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
