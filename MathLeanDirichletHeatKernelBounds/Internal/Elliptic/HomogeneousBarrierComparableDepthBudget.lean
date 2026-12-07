/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousBarrierParentCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.LocalPowerOrdinaryTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.LocalMeanOscillation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorShiftedData

/-! Centered data on an interior cap at a fixed fraction of the parent scale. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- At comparable depth the parent height and ordinary tail bound the
actual centered data on an interior cylinder of radius `θ * R`. -/
theorem homogeneous_barrier_comparable_depth_budget_exists
    {d : ℕ} (hd : 0 < d) {s lower upper b₀ H θ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hb₀ : 0 < b₀) (hH : 0 < H)
    (hθ : 0 < θ) (hθ₄ : θ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ (K : Space d → Space d → ℝ≥0∞), IsEllipticKernel s lower upper (fun _ : ℝ => K) →
      ∀ ψ : Space d → ℝ, Measurable ψ →
        (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) →
        (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4),
          b₀ * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s) →
        (∀ x ∈ ball (0 : Space d) (1 / 4) \ Ω, ψ x = 0) →
      ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ Ω ∩ ball (0 : Space d) (1 / 8) →
      ∀ R : ℝ, 0 < R → R ≤ 1 / 8 →
      ∀ (u : SpaceTime d → ℝ) (T : ℝ), 0 ≤ T →
        let b := boundaryDistance Ω x₀
        let r := θ * R
        let I := backwardInterval s t₀ R
        let B := ball x₀ R
        let Q := I ×ˢ (Ω ∩ B)
        let q (z : SpaceTime d) := u z / ψ z.2
        let c := ⨍ z in Q, q z ∂volume
        let U (z : SpaceTime d) := u z - c * ψ z.2
        let p := (d : ℝ) + 2 * s
        let X := (∫ z in Q, |q z - c|) + R ^ (-s) * R ^ p * T
        r ≤ b → b ≤ R →
        IsWeakSolution s (fun _ => K) I (Ω ∩ B) u 0 →
        IsWeakSolution s (fun _ => K) I (Ω ∩ B) (fun z => ψ z.2) 0 →
        u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
        IntegrableOn q Q volume →
        (∀ᵐ t ∂volume.restrict I, tail s (R / 4) x₀ U t ≤ ENNReal.ofReal T) →
        (∀ᵐ z ∂volume.restrict (backwardInterval s t₀ (R / 2) ×ˢ ball x₀ (R / 2)),
          |U z| ≤ C * (R ^ (s - p) * X)) ∧
        let J := backwardInterval s t₀ r
        let Qr := J ×ˢ ball x₀ r
        let cr := ⨍ z in Qr, q z ∂volume
        let Ur (z : SpaceTime d) := u z - cr * ψ z.2
        ∃ Tr : ℝ, 0 ≤ Tr ∧
          (∀ᵐ t ∂volume.restrict J, tail s (r / 4) x₀ Ur t ≤ ENNReal.ofReal Tr) ∧
          (∫ z in Qr, |q z - cr|) + b ^ (-s) * r ^ p * Tr ≤ C * X := by
  obtain ⟨L, hL, hParent⟩ :=
    homogeneous_barrier_parent_cutoff_budget_exists hd hs hs₁ hds hlower hupper hb₀ hH
  obtain ⟨A, hA, hTailHeight⟩ := tail_le_of_local_height_and_outer_tail_exists hd hs
  obtain ⟨D, hD, hPsiTail⟩ := tail_le_of_holder_barrier_zero_exists hd hs
  let p : ℝ := (d : ℝ) + 2 * s
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let Z := (θ ^ p * V)⁻¹
  let P := D * (H * (1 + 4 / θ) ^ s)
  let G := A * L + Z * P
  let C := L + (2 + G)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hZ : 0 < Z := by dsimp only [Z]; positivity
  have hP : 0 < P := by dsimp only [P]; positivity
  have hG : 0 < G := by dsimp only [G]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ hΩc K hK ψ hψ hHold hPowers hψZero t₀ x₀ hx₀ R hR hR₈ u T hT
    b r I B Q q c U p' X hrb hbR hu hψWeak hZero hq hTail
  let M := L * (R ^ (s - p) * X)
  let W := ((univ : Set ℝ) ×ˢ ball x₀ (R / 2)).indicator U
  obtain ⟨hTM, f, _, hWBound, _, _⟩ := hParent Ω hΩ hΩc K hK ψ hPowers hψZero
    t₀ x₀ hx₀ R hR hR₈ hbR u T hT hu hψWeak hZero hq hTail
  have hM : 0 ≤ M := hT.trans hTM
  have hX : 0 ≤ X := add_nonneg (integral_nonneg fun _ => abs_nonneg _) (by positivity)
  let IHalf := backwardInterval s t₀ (R / 2)
  let BHalf := ball x₀ (R / 2)
  have hUHeight : ∀ᵐ z ∂volume.restrict (IHalf ×ˢ BHalf), |U z| ≤ M := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (prod_mono_right (subset_univ BHalf)) hWBound,
      ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball :
        MeasurableSet (IHalf ×ˢ BHalf))] with z hz hmem
    change |W z| ≤ M at hz
    have he : W z = U z := indicator_of_mem (mem_prod.mpr ⟨mem_univ _, hmem.2⟩) U
    rwa [he] at hz
  refine ⟨hUHeight.mono (fun _ hz => hz.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) (by positivity))), ?_⟩
  intro J Qr cr Ur
  have hr : 0 < r := mul_pos hθ hR
  have hrR : r ≤ R := hrb.trans hbR
  have hr₄ : r ≤ R / 4 := (mul_le_mul_of_nonneg_right hθ₄ hR.le).trans_eq (by ring)
  have hTime {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
      backwardInterval s t₀ r₁ ⊆ backwardInterval s t₀ r₂ :=
    backwardInterval_subset
      (sub_le_sub_left (Real.rpow_le_rpow hr₁.le hle (by positivity)) _) le_rfl
  have hIn : ball x₀ r ⊆ Ω := (ball_subset_ball hrb).trans
    (ball_boundaryDistance_subset hx₀.1 hΩ hΩc)
  have hQrQ : Qr ⊆ Q := prod_mono (hTime hr hrR)
    (subset_inter hIn (ball_subset_ball hrR))
  have hqr : IntegrableOn q Qr volume := hq.mono_set hQrQ
  have hVol : (volume : Measure (SpaceTime d)) Qr = ENNReal.ofReal (r ^ p * V) :=
    Variational.Applications.interior_cylinder_volume_eq hd s t₀ x₀ hr
  let μ := (volume : Measure (SpaceTime d)).restrict Qr
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (hVol ▸ ENNReal.ofReal_ne_top)
  have hVolR : μ.real univ = r ^ p * V := by
    rw [measureReal_def, Measure.restrict_apply_univ, hVol, ENNReal.toReal_ofReal (by positivity)]
  let : NeZero μ := ⟨fun he => by
    have hf : μ.real univ = 0 := by rw [he]; simp
    rw [hVolR] at hf
    exact (mul_pos (Real.rpow_pos_of_pos hr _) hV).ne' hf⟩
  have hParFin : (volume : Measure (SpaceTime d)) Q ≠ ∞ := by
    apply ((measure_mono (show Q ⊆ I ×ˢ B from prod_mono_right inter_subset_right)).trans_lt _).ne
    rw [Variational.Applications.interior_cylinder_volume_eq hd s t₀ x₀ hR]
    exact ENNReal.ofReal_lt_top
  let : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict Q) :=
    isFiniteMeasure_restrict.mpr hParFin
  have hMass : (∫ z in Qr, |q z - c|) ≤ X := by
    calc
      _ ≤ ∫ z in Q, |q z - c| := setIntegral_mono_set (hq.sub (integrable_const c)).abs
        (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall hQrQ)
      _ ≤ X := le_add_of_nonneg_right (by positivity)
  have hInverse : (r ^ p * V)⁻¹ = Z * R ^ (-p) := by
    change ((θ * R) ^ p * V)⁻¹ = Z * R ^ (-p)
    rw [Real.mul_rpow hθ.le hR.le, Real.rpow_neg hR.le]
    dsimp only [Z]
    rw [mul_inv, mul_inv, mul_inv]
    ring
  have hMean : |cr - c| ≤ Z * R ^ (-p) * X := by
    have hAvg := abs_average_sub_le_average_abs μ q hqr c
    change |cr - c| ≤ _
    refine hAvg.trans ?_
    rw [average_eq, hVolR, hInverse, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hMass (by positivity)
  have hMassCentered : (∫ z in Qr, |q z - cr|) ≤ 2 * X :=
    (integral_abs_sub_average_le_twice_abs_sub_const μ q hqr c).trans
      (mul_le_mul_of_nonneg_left hMass (by norm_num))
  obtain ⟨z, hz, hzDist⟩ := exists_nearest_frontier hx₀.1 hΩc
  have hzLocal : z ∈ ball (0 : Space d) (1 / 4) := by
    apply mem_ball.mpr
    have hTri := dist_triangle z x₀ (0 : Space d)
    rw [dist_comm z x₀, ← hzDist] at hTri
    linarith only [hTri, hbR, hR₈, mem_ball.mp hx₀.2]
  have hzZero : ψ z = 0 := by
    rw [hΩ.frontier_eq] at hz
    exact hψZero z ⟨hzLocal, hz.2⟩
  have hSmallQuarter : 0 < r / 4 := by positivity
  have hzRelative : dist x₀ z ≤ (4 / θ) * (r / 4) := by
    rw [← hzDist, show (4 / θ) * (r / 4) = R from by
      dsimp only [r]; field_simp [hθ.ne']]
    exact hbR
  let Tr := G * (R ^ (s - p) * X)
  have hTr : 0 ≤ Tr := by dsimp only [Tr]; positivity
  refine ⟨Tr, hTr, ?_, ?_⟩
  · have hUloc : ∀ᵐ z ∂volume.restrict (J ×ˢ ball x₀ (R / 4)), |U z| ≤ M :=
      ae_restrict_of_ae_restrict_of_subset (prod_mono (hTime hr (hr₄.trans (by linarith only [hR])))
        (ball_subset_ball (by linarith only [hR]))) hUHeight
    filter_upwards [ae_slices_of_ae_spacetime_restrict hUloc,
      ae_restrict_of_ae_restrict_of_subset (hTime hr hrR) hTail] with t ht hF
    have hTailU := hTailHeight U x₀ t (r / 4) (R / 4) M hSmallQuarter
      (by positivity) (by linarith only [hrR]) hM ht (hF.trans (ENNReal.ofReal_le_ofReal hTM))
    have hQuarterR : r / 4 ≤ R := by linarith only [hrR, hR]
    have hTailPsi : tail s (r / 4) x₀ (fun w => ψ w.2) t ≤ ENNReal.ofReal (P * R ^ s) :=
      (hPsiTail ψ H (4 / θ) hH.le (by positivity) hHold z hzZero
      x₀ (r / 4) hSmallQuarter hzRelative t).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hSmallQuarter.le
          hQuarterR hs.le) hP.le))
    have hSubtract := tail_sub_stationary_le_of_real_bounds s (r / 4) t x₀ U ψ hψ
      (cr - c) (A * M) (P * R ^ s) (Z * R ^ (-p) * X)
      (by positivity) (by positivity) hTailU hTailPsi hMean
    have he : (fun z => U z - (cr - c) * ψ z.2) = Ur := by
      funext z
      dsimp only [U, Ur]
      ring
    rw [he] at hSubtract
    refine hSubtract.trans_eq ?_
    congr 1
    calc
      _ = A * M + Z * P * X * (R ^ (-p) * R ^ s) := by ring
      _ = Tr := by rw [← Real.rpow_add hR, show -p + s = s - p by ring]
                   dsimp only [M, G, Tr]
                   ring
  have hRadiusWeight : b ^ (-s) * r ^ p ≤ R ^ (p - s) := by
    calc
      _ ≤ r ^ (-s) * r ^ p := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hr hrb (by linarith only [hs])) (by positivity)
      _ = r ^ (p - s) := by rw [← Real.rpow_add hr, show -s + p = p - s by ring]
      _ ≤ R ^ (p - s) := Real.rpow_le_rpow hr.le hrR (by
        dsimp only [p]
        linarith only [hs, show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d])
  calc
    _ ≤ 2 * X + R ^ (p - s) * Tr :=
      add_le_add hMassCentered (mul_le_mul_of_nonneg_right hRadiusWeight hTr)
    _ = (2 + G) * X := by
      dsimp only [Tr]
      have he : R ^ (p - s) * R ^ (s - p) = 1 := by
        rw [← Real.rpow_add hR, show (p - s) + (s - p) = 0 by ring, Real.rpow_zero]
      calc
        _ = 2 * X + G * X * (R ^ (p - s) * R ^ (s - p)) := by ring
        _ = _ := by rw [he, mul_one]; dsimp only [G]; ring
    _ ≤ C * X := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL.le) hX

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
