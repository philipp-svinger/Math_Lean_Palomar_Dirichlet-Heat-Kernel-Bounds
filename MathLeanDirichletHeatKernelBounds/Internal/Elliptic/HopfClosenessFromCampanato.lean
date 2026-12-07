/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CampanatoSectionDecay
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientScaleIteration
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance

/-! From the actual quotient's Campanato bound to the Hopf L¹ defect. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The initial quotient mean and decaying oscillation give an L¹ bound on the barrier difference
on every smaller cap. The frozen profile's upper depth bound converts the quotient estimate to an
unweighted one. -/
theorem hopf_cap_l1_closeness_of_quotient_campanato_exists
    {d : ℕ} (hd : 0 < d) {s σ β b H : ℝ}
    (hs : 0 < s) (hβ : 0 < β) (hb : 0 < b) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (t₀ : ℝ) (z₀ : Space d), z₀ ∈ frontier Ω →
      ∀ {R : ℝ}, 0 < R → ∀ (w : SpaceTime d → ℝ) (ψ : Space d → ℝ) (N : ℝ), 0 ≤ N →
      let P := fun r => centeredCylinder s Ω t₀ z₀ r
      let v := fun z : SpaceTime d => w z / ψ z.2
      let p := (d : ℝ) + 2 * s
      IntegrableOn w (P R) volume → IntegrableOn v (P R) volume →
      (∀ x ∈ Ω ∩ ball z₀ R, 0 < ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s) →
      |cylinderAverage s Ω t₀ z₀ R v| ≤ N * R ^ (σ - s) →
      (∀ r : ℝ, 0 < r → r ≤ R → b * r ^ p ≤ (volume : Measure (SpaceTime d)).real (P r)) →
      (∀ r : ℝ, 0 < r → r ≤ R →
        (∫ z in P r, |v z - cylinderAverage s Ω t₀ z₀ r v|) ≤
          (N * R ^ (σ - s - β)) * r ^ (p + β)) →
      ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ z in P r, |w z|) ≤ C * N * R ^ (σ - s) * r ^ (p + s) := by
  obtain ⟨A, hA, hLimit⟩ := campanato_single_center_mean_limit_exists hd hs hβ hb
  let V := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let C := H * (1 + (1 + 2 * A) * V)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ t₀ z₀ hz₀ R hR w ψ N hN P v p hw hv hψ hBase hDensity hOsc
  let M := N * R ^ (σ - s)
  let S := N * R ^ (σ - s - β)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hScale : S * R ^ β = M := by
    dsimp only [S, M]
    rw [mul_assoc, ← Real.rpow_add hR, show σ - s - β + β = σ - s by ring]
  obtain ⟨q, hRate⟩ := hLimit Ω t₀ z₀ R hR v S hS hv hDensity hOsc
  intro r hr hrR
  let m := cylinderAverage s Ω t₀ z₀ r v
  let m₀ := cylinderAverage s Ω t₀ z₀ R v
  have hRP : P r ⊆ P R := centeredCylinder_mono hs hr hrR
  have hVol := centeredCylinder_volume_real_upper hd s t₀ r z₀ hr Ω
  have hFin := centeredCylinder_volume_ne_top hd s t₀ r z₀ hr Ω
  have hMeas : MeasurableSet (P r) :=
    measurableSet_Ioo.prod (hΩ.measurableSet.inter measurableSet_ball)
  have hrβ : r ^ β ≤ R ^ β := Real.rpow_le_rpow hr.le hrR hβ.le
  have hSβ : S * r ^ β ≤ M :=
    (mul_le_mul_of_nonneg_left hrβ hS).trans_eq hScale
  have hMean : |m| ≤ (1 + 2 * A) * M := by
    have h₁ : |m - q| ≤ A * M := by
      rw [abs_sub_comm]
      refine (hRate r hr hrR).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hSβ hA.le
    have h₂ : |q - m₀| ≤ A * M := (hRate R hR le_rfl).trans_eq (by rw [mul_assoc, hScale])
    have h₃ : |m₀| ≤ M := hBase
    calc
      _ = |m - q + (q - m₀ + m₀)| := congrArg abs (by ring)
      _ ≤ |m - q| + (|q - m₀| + |m₀|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ _ := by linarith only [h₁, h₂, h₃]
  have hOsc' : (∫ z in P r, |v z - m|) ≤ M * r ^ p := by
    refine (hOsc r hr hrR).trans ?_
    rw [Real.rpow_add hr, show S * (r ^ p * r ^ β) = (S * r ^ β) * r ^ p by ring]
    exact mul_le_mul_of_nonneg_right hSβ (Real.rpow_nonneg hr.le _)
  have hvR : IntegrableOn v (P r) volume := hv.mono_set hRP
  have hiConst : IntegrableOn (fun _ : SpaceTime d => m) (P r) volume :=
    integrableOn_const hFin
  have hiOsc : IntegrableOn (fun z => |v z - m|) (P r) volume := by
    simpa only [IntegrableOn, Pi.sub_apply] using (hvR.sub hiConst).abs
  have hi := integral_mono_ae hvR.abs (hiOsc.add (integrableOn_const hFin (C := |m|)))
    (Eventually.of_forall fun z => show |v z| ≤ |v z - m| + |m| by
      calc
        _ = |v z - m + m| := congrArg abs (sub_add_cancel _ _).symm
        _ ≤ _ := abs_add_le _ _)
  have hL1 : (∫ z in P r, |v z|) ≤ (1 + (1 + 2 * A) * V) * M * r ^ p := by
    refine hi.trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hiOsc (integrableOn_const hFin (C := |m|)), setIntegral_const, smul_eq_mul]
    refine (add_le_add hOsc' (mul_le_mul hVol hMean (abs_nonneg _) (by positivity))).trans_eq ?_
    ring
  have hHpow : 0 ≤ H * r ^ s := by positivity
  have hwPoint : ∀ᵐ z ∂volume.restrict (P r), |w z| ≤ (H * r ^ s) * |v z| := by
    filter_upwards [ae_restrict_mem hMeas] with z hz
    have hx : z.2 ∈ Ω ∩ ball z₀ R := (hRP hz).2
    obtain ⟨hpos, hUp⟩ := hψ z.2 hx
    have hdistance := boundaryDistance_le_add_dist Ω z.2 z₀
    rw [boundaryDistance_zero_of_frontier hz₀, zero_add] at hdistance
    have hRad : boundaryDistance Ω z.2 ≤ r := hdistance.trans (mem_ball.mp hz.2.2).le
    have hψR : ψ z.2 ≤ H * r ^ s := hUp.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (boundaryDistance_nonneg _ _) hRad hs.le) hH.le)
    have hExact : |w z| = ψ z.2 * |v z| := by
      dsimp only [v]
      rw [abs_div, abs_of_pos hpos, mul_comm (ψ z.2), div_mul_cancel₀ _ hpos.ne']
    rw [hExact]
    exact mul_le_mul_of_nonneg_right hψR (abs_nonneg _)
  have h := integral_mono_ae (hw.mono_set hRP).abs (hvR.abs.const_mul (H * r ^ s)) hwPoint
  rw [integral_const_mul] at h
  calc
    _ ≤ (H * r ^ s) * ((1 + (1 + 2 * A) * V) * M * r ^ p) :=
      h.trans (mul_le_mul_of_nonneg_left hL1 hHpow)
    _ = C * M * (r ^ p * r ^ s) := by dsimp only [C]; ring
    _ = _ := by rw [← Real.rpow_add hr]; dsimp only [M]; ring

/-- The geometric excess estimate and the initial quotient mean give
closeness at every cap radius, including radii between grid points. -/
theorem hopf_cap_l1_closeness_of_geometric_quotient_decay_exists
    {d : ℕ} (hd : 0 < d) {s σ β b H : ℝ}
    (hs : 0 < s) (hβ : 0 < β) (hb : 0 < b) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (t₀ : ℝ) (z₀ : Space d), z₀ ∈ frontier Ω →
      ∀ {R : ℝ}, 0 < R → ∀ (w : SpaceTime d → ℝ) (ψ : Space d → ℝ) (N : ℝ), 0 ≤ N →
      let P := fun r => centeredCylinder s Ω t₀ z₀ r
      let v := fun z : SpaceTime d => w z / ψ z.2
      let p := (d : ℝ) + 2 * s
      IntegrableOn w (P R) volume →
      IntegrableOn v (P R) volume →
      (∀ x ∈ Ω ∩ ball z₀ R, 0 < ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s) →
      |cylinderAverage s Ω t₀ z₀ R v| ≤ N * R ^ (σ - s) →
      (∀ r : ℝ, 0 < r → r ≤ R → b * r ^ p ≤ (volume : Measure (SpaceTime d)).real (P r)) →
      (∀ m : ℕ,
        let r := ((128 : ℝ)⁻¹) ^ m * R
        barrierQuotientExcess s Ω t₀ z₀ ψ w r (r / 128) ≤
          (N * R ^ (σ - s - β)) * r ^ (p + β)) →
      ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ z in P r, |w z|) ≤ C * N * R ^ (σ - s) * r ^ (p + s) := by
  obtain ⟨C₀, hC₀, hClose⟩ :=
    hopf_cap_l1_closeness_of_quotient_campanato_exists (σ := σ) hd hs hβ hb hH
  let p := (d : ℝ) + 2 * s
  let θ := (128 : ℝ)⁻¹
  let D := 2 * θ⁻¹ ^ (p + β)
  have hθ : 0 < θ := by norm_num [θ]
  have hθ₁ : θ < 1 := by norm_num [θ]
  have hp : 0 ≤ p + β := by dsimp only [p]; positivity
  have hD : 1 ≤ D := by
    have h := Real.one_le_rpow (one_le_inv_iff₀.2 ⟨hθ, hθ₁.le⟩) hp
    dsimp only [D]
    linarith only [h]
  refine ⟨C₀ * D, mul_pos hC₀ (zero_lt_one.trans_le hD), ?_⟩
  intro Ω hΩ t₀ z₀ hz₀ R hR w ψ N hN P v p' hw hv hψ hBase hDensity hGeo r hr hrR
  let M := D * N
  have hM : 0 ≤ M := mul_nonneg (zero_le_one.trans hD) hN
  have hBase' : |cylinderAverage s Ω t₀ z₀ R v| ≤ M * R ^ (σ - s) :=
    hBase.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hN hD)
      (Real.rpow_nonneg hR.le _))
  have hMass := barrier_quotient_mass_all_radii_of_geometric_decay hd hs hθ hθ₁ hp hR
    (show 0 ≤ N * R ^ (σ - s - β) by positivity) Ω t₀ z₀ ψ w hv hGeo
  have hOsc (l : ℝ) (hl : 0 < l) (hlR : l ≤ R) :
      (∫ w in P l, |v w - cylinderAverage s Ω t₀ z₀ l v|) ≤
        (M * R ^ (σ - s - β)) * l ^ (p' + β) := by
    exact (hMass l hl hlR).trans_eq (by dsimp only [M, D, p, p']; ring)
  exact (hClose Ω hΩ t₀ z₀ hz₀ hR w ψ M hM hw hv hψ hBase' hDensity hOsc r hr hrR).trans_eq
    (by dsimp only [M]; ring)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
