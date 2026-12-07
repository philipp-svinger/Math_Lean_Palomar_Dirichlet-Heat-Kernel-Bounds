/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientExcess
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FrozenCorrectionQuotientExcess
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientParentComparison
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientExcessAlgebra
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientChildCutoff

/-! Combine the homogeneous comparison and its actual frozen correction. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The frozen comparison on `R/8` yields the original unbarred quotient
decay up to the two correction errors. The homogeneous hypothesis is
the section and barred estimate for the literal difference `u - w`. -/
theorem frozen_barrier_quotient_excess_of_correction_at_center_exists
    {d : ℕ} (hd : 0 < d) {s ε b H b₀ A C₀ : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hb : 0 < b) (hH : 0 < H) (hb₀ : 0 < b₀)
    (hA : 0 < A) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ (t₀ : ℝ) (x₀ : Space d), ∀ R : ℝ, 0 < R →
      ∀ (ψ : Space d → ℝ), Continuous ψ →
        (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) →
        (∀ x ∈ Ω ∩ ball x₀ R,
          b * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s) →
        (∀ x ∈ ball x₀ R \ Ω, ψ x = 0) →
      ∀ (u w : SpaceTime d → ℝ) (L : ℝ), 0 ≤ L →
        let a := R / 8
        let I (r : ℝ) := backwardInterval s t₀ r
        let Q (r : ℝ) := centeredCylinder s Ω t₀ x₀ r
        let p := (d : ℝ) + 2 * s
        let E := (∫ z in Q a, |w z| / boundaryDistance Ω z.2 ^ s) +
          (max a (boundaryDistance Ω x₀)) ^ (-s) * a ^ (2 * s + (d : ℝ) / 2) * L
        let v (z : SpaceTime d) := u z - w z
        let X (f : SpaceTime d → ℝ) (ρ r : ℝ) := barrierQuotientExcess s Ω t₀ x₀ ψ f ρ r
        let T (f : SpaceTime d → ℝ) (ρ r : ℝ) := barrierQuotientTailNorm s Ω t₀ x₀ ψ f ρ r
        AEStronglyMeasurable u (volume.restrict (I R ×ˢ univ)) →
        u =ᵐ[volume.restrict (I R ×ˢ (ball x₀ R \ Ω))] 0 →
        IntegrableOn (fun z => u z / ψ z.2) (Q R) volume →
        T u R (R / 128) < ∞ →
        (∀ r : ℝ, 0 < r → r ≤ R → b₀ * r ^ p ≤ (volume : Measure (SpaceTime d)).real (Q r)) →
        AEStronglyMeasurable w (volume.restrict (I a ×ˢ univ)) →
        (∀ t x, x ∉ Ω ∩ ball x₀ a → w (t, x) = 0) →
        (∀ᵐ t ∂volume.restrict (I a),
          eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ a)) ≤ ENNReal.ofReal L) →
        IntegrableOn (fun z : SpaceTime d => |w z| / boundaryDistance Ω z.2 ^ s) (Q a) volume →
        (let q (z : SpaceTime d) := v z / ψ z.2
         IntegrableOn q (Q a) volume → T v a (a / 4) < ∞ →
         (∀ ρ : ℝ, 0 < ρ → ρ ≤ a / 16 →
           ∀ᵐ t ∂volume.restrict (I ρ),
             (∫ x in Ω ∩ ball x₀ ρ, |q (t, x) - cylinderAverage s Ω t₀ x₀ ρ q|) ≤
               A * ρ ^ (-(2 * s)) * (ρ / a) ^ (p + ε) * X v a (a / 4)) ∧
         ∀ ρ : ℝ, 0 < ρ → ρ ≤ a / 16 → T v ρ (ρ / 4) < ∞ ∧
           X v ρ (ρ / 4) ≤ C₀ * (ρ / a) ^ (p + ε) * X v a (a / 4)) →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 128 → T u ρ (ρ / 128) < ∞ ∧
          X u ρ (ρ / 128) ≤ C * ((ρ / R) ^ (p + ε) * X u R (R / 128) + E) := by
  obtain ⟨Cw, hCw, hCorrection⟩ := frozen_correction_barrier_quotient_excess_le_exists
    hd hs hb hH hb₀
  obtain ⟨Cu, hCu, hParent⟩ := barrier_quotient_smaller_parent_excess_le_exists hd hs hH hb₀
  let p := (d : ℝ) + 2 * s
  let H₁ := H * (2 : ℝ) ^ s
  let J := C₀ + (128 : ℝ) ^ (d : ℝ) * H₁ * A
  let C₁ := J * (8 : ℝ) ^ (p + ε) * Cu
  let C₂ := J * Cw + Cw
  let C := C₁ + C₂
  have hH₁ : 0 < H₁ := by dsimp only [H₁]; positivity
  have hJ : 0 < J := by dsimp only [J]; positivity
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 < C₂ := by dsimp only [C₂]; positivity
  have hp : 0 ≤ p + ε := by dsimp only [p]; positivity
  refine ⟨C, add_pos hC₁ hC₂, ?_⟩
  intro Ω hΩ hΩc t₀ x₀ R hR ψ hψ hHold hPowers hψZero u w L hL
    a I Q p' E v X T hu huZero hqu hTu hDensity hw hSupport hL2 hWeight hHom
  have ha : 0 < a := by dsimp only [a]; positivity
  have haR : a ≤ R := by dsimp only [a]; linarith only [hR]
  have hE : 0 ≤ E :=
    add_nonneg (integral_nonneg fun _ => div_nonneg (abs_nonneg _)
      (Real.rpow_nonneg (boundaryDistance_nonneg _ _) _))
      (by have := ha.trans_le (le_max_left a (boundaryDistance Ω x₀)); positivity)
  have hI (r r' : ℝ) (hr : 0 < r) (hle : r ≤ r') : I r ⊆ I r' :=
    backwardInterval_subset (sub_le_sub_left (radius_two_mul_s_mono hs hr hle) _) le_rfl
  have hURestrict (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      AEStronglyMeasurable u (volume.restrict (I r ×ˢ univ)) :=
    hu.mono_measure (Measure.restrict_mono (prod_mono (hI r R hr hrR) le_rfl) le_rfl)
  have hWRestrict (r : ℝ) (hr : 0 < r) (hra : r ≤ a) :
      AEStronglyMeasurable w (volume.restrict (I r ×ˢ univ)) :=
    hw.mono_measure (Measure.restrict_mono (prod_mono (hI r a hr hra) le_rfl) le_rfl)
  have hAt' : |ψ x₀| ≤ H * boundaryDistance Ω x₀ ^ s := by
    by_cases hx₀ : x₀ ∈ Ω
    · have hDepth : 0 < boundaryDistance Ω x₀ := boundaryDistance_pos hΩ hΩc hx₀
      have hAt := hPowers x₀ ⟨hx₀, mem_ball_self hR⟩
      have hPos : 0 < ψ x₀ := (mul_pos hb (Real.rpow_pos_of_pos hDepth _)).trans_le hAt.1
      exact (abs_of_pos hPos).symm ▸ hAt.2
    · rw [hψZero x₀ ⟨mem_ball_self hR, hx₀⟩, abs_zero]
      exact mul_nonneg hH.le (Real.rpow_nonneg (boundaryDistance_nonneg Ω x₀) s)
  obtain ⟨hqw, hW⟩ := hCorrection Ω hΩ hΩc t₀ x₀ a ha ψ hψ hHold
    (fun x hx => (hPowers x ⟨hx.1, ball_subset_ball haR hx.2⟩).1) hAt' w L hL hw
    (fun t x hx => hSupport t x (fun h => hx h.2)) hL2 hWeight
    (fun r hr hra => hDensity r hr (hra.trans haR))
  obtain ⟨hTua, hXua⟩ := hParent Ω t₀ x₀ R hR ψ hψ hHold hAt' u hu hqu (hDensity a ha haR) hTu
  obtain ⟨hTwa, hXwa⟩ := hW a ha le_rfl (a / 4) (by linarith only [ha]) (by linarith only [ha])
  have hqa := hqu.mono_set (centeredCylinder_mono hs ha haR)
  have hV := barrier_quotient_excess_add_smul_le hd s Ω t₀ x₀ ψ hψ u w (-1)
    (by norm_num) ha (hURestrict a ha haR) hw hqa hqw hTua hTwa
  have heV : (fun z : SpaceTime d => u z + (-1 : ℝ) * w z) = v := by
    funext z; dsimp only [v]; ring
  rw [heV] at hV
  obtain ⟨hqv, hTva, hXva⟩ := hV
  have hParentBound : X v a (a / 4) ≤ Cu * X u R (R / 128) + Cw * E :=
    hXva.trans (add_le_add hXua hXwa)
  obtain ⟨hSections, hBar⟩ := hHom hqv hTva
  intro ρ hρ hρR
  have hρa₁ : ρ ≤ a / 16 := hρR.trans_eq (by dsimp only [a]; ring)
  have hρa : ρ ≤ a := hρa₁.trans (by linarith only [ha])
  have hρR' : ρ ≤ R := hρa.trans haR
  have hQρ : Q ρ ⊆ Q a := centeredCylinder_mono hs hρ hρa
  have hVρ : AEStronglyMeasurable v (volume.restrict (I ρ ×ˢ univ)) :=
    (hURestrict ρ hρ hρR').sub (hWRestrict ρ hρ hρa)
  have hVZero : v =ᵐ[volume.restrict (I ρ ×ˢ (ball x₀ ρ \ Ω))] 0 := by
    have hSub : I ρ ×ˢ (ball x₀ ρ \ Ω) ⊆ I R ×ˢ (ball x₀ R \ Ω) :=
      prod_mono (hI ρ R hρ hρR') (Set.sdiff_subset_sdiff_left (ball_subset_ball hρR'))
    have hMeas : MeasurableSet (I ρ ×ˢ (ball x₀ ρ \ Ω)) :=
      measurableSet_Ioo.prod (measurableSet_ball.diff hΩ.measurableSet)
    filter_upwards [ae_mono (Measure.restrict_mono hSub le_rfl) huZero, ae_restrict_mem hMeas]
      with z hz hzMem
    change u z - w z = 0
    rw [show u z = 0 from hz, hSupport z.1 z.2 (fun hx => hzMem.2.2 hx.1), sub_zero]
  have hHeight (x : Space d) (hx : x ∈ Ω ∩ ball x₀ ρ) :
      0 < ψ x ∧ ψ x ≤ H₁ * (max ρ (boundaryDistance Ω x₀)) ^ s := by
    obtain ⟨hLower, hUpper⟩ := hPowers x ⟨hx.1, ball_subset_ball hρR' hx.2⟩
    have hδ := boundaryDistance_le_add_dist Ω x x₀
    have hDist := mem_ball.mp hx.2
    have hMax₁ := le_max_left ρ (boundaryDistance Ω x₀)
    have hMax₂ := le_max_right ρ (boundaryDistance Ω x₀)
    have hδ' : boundaryDistance Ω x ≤ 2 * max ρ (boundaryDistance Ω x₀) := by
      linarith only [hδ, hDist, hMax₁, hMax₂]
    refine ⟨(mul_pos hb (Real.rpow_pos_of_pos (boundaryDistance_pos hΩ hΩc hx.1) _)).trans_le
      hLower, hUpper.trans ?_⟩
    have hPow := Real.rpow_le_rpow (boundaryDistance_nonneg Ω x) hδ' hs.le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (hρ.le.trans hMax₁)] at hPow
    exact (mul_le_mul_of_nonneg_left hPow hH.le).trans_eq (by dsimp only [H₁]; ring)
  let S := A * ρ ^ (-(2 * s)) * (ρ / a) ^ (p + ε) * X v a (a / 4)
  have hXv : 0 ≤ X v a (a / 4) :=
    barrierQuotientExcess_nonneg s Ω t₀ x₀ ψ v ha
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  obtain ⟨hTbar, hXbar⟩ := hBar ρ hρ hρa₁
  obtain ⟨hTv, hXv'⟩ := barrier_quotient_child_excess_le_of_sections hs hH₁.le hρ hS
    Ω hΩ t₀ x₀ ψ hψ v hVρ (hqv.mono_set hQρ) hVZero
    (fun x hx => hψZero x ⟨ball_subset_ball hρR' hx.1, hx.2⟩) hHeight
    (hSections ρ hρ hρa₁) hTbar
  have hVBound : X v ρ (ρ / 128) ≤ J * (ρ / a) ^ (p + ε) * X v a (a / 4) := by
    refine hXv'.trans ((add_le_add hXbar le_rfl).trans_eq ?_)
    have hCancel : ρ ^ (2 * s) * ρ ^ (-(2 * s)) = 1 := by
      rw [← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero]
    dsimp only [S, J]
    calc
      _ = C₀ * (ρ / a) ^ (p + ε) * X v a (a / 4) +
          (128 : ℝ) ^ (d : ℝ) * H₁ * A * (ρ ^ (2 * s) * ρ ^ (-(2 * s))) *
            (ρ / a) ^ (p + ε) * X v a (a / 4) := by ring
      _ = _ := by rw [hCancel, mul_one]; ring
  obtain ⟨hTw, hXw⟩ := hW ρ hρ hρa (ρ / 128) le_rfl (by linarith only [hρ])
  have hSum := barrier_quotient_excess_add_smul_le hd s Ω t₀ x₀ ψ hψ v w 1 (by norm_num)
    hρ hVρ (hWRestrict ρ hρ hρa) (hqv.mono_set hQρ) (hqw.mono_set hQρ) hTv hTw
  have heU : (fun z : SpaceTime d => v z + (1 : ℝ) * w z) = u := by
    funext z; dsimp only [v]; ring
  rw [heU] at hSum
  obtain ⟨_, hTchild, hXchild⟩ := hSum
  refine ⟨hTchild, ?_⟩
  have hRatio : (ρ / a) ^ (p + ε) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hρ.le ha.le) ((div_le_one ha).mpr hρa) hp
  have hRatioEq : (ρ / a) ^ (p + ε) = (8 : ℝ) ^ (p + ε) * (ρ / R) ^ (p + ε) := by
    have h : ρ / a = 8 * (ρ / R) := by dsimp only [a]; field_simp
    rw [h, Real.mul_rpow (by norm_num) (div_nonneg hρ.le hR.le)]
  have hXparent : 0 ≤ X u R (R / 128) :=
    barrierQuotientExcess_nonneg s Ω t₀ x₀ ψ u hR
  calc
    _ ≤ J * (ρ / a) ^ (p + ε) * X v a (a / 4) + Cw * E :=
      hXchild.trans (add_le_add hVBound hXw)
    _ ≤ J * (ρ / a) ^ (p + ε) * (Cu * X u R (R / 128) + Cw * E) + Cw * E :=
      add_le_add (mul_le_mul_of_nonneg_left hParentBound (by positivity)) le_rfl
    _ = C₁ * ((ρ / R) ^ (p + ε) * X u R (R / 128)) +
          (J * Cw * E * (ρ / a) ^ (p + ε) + Cw * E) := by
      rw [mul_add, hRatioEq]
      dsimp only [C₁]
      ring
    _ ≤ C₁ * ((ρ / R) ^ (p + ε) * X u R (R / 128)) + C₂ * E := by
      apply add_le_add le_rfl
      have h := mul_le_of_le_one_right (mul_nonneg (mul_nonneg hJ.le hCw.le) hE) hRatio
      exact (add_le_add h (le_refl (Cw * E))).trans_eq (by dsimp only [C₂]; ring)
    _ ≤ C * ((ρ / R) ^ (p + ε) * X u R (R / 128)) + C * E :=
      add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂.le)
        (mul_nonneg (Real.rpow_nonneg (div_nonneg hρ.le hR.le) _) hXparent))
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le) hE)
    _ = _ := (mul_add C _ E).symm

/-- The original interior-center form of the frozen comparison. -/
theorem frozen_barrier_quotient_excess_of_correction_exists
    {d : ℕ} (hd : 0 < d) {s ε b H b₀ A C₀ : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hb : 0 < b) (hH : 0 < H) (hb₀ : 0 < b₀)
    (hA : 0 < A) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ Ω → ∀ R : ℝ, 0 < R →
      ∀ (ψ : Space d → ℝ), Continuous ψ →
        (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) →
        (∀ x ∈ Ω ∩ ball x₀ R,
          b * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s) →
        (∀ x ∈ ball x₀ R \ Ω, ψ x = 0) →
      ∀ (u w : SpaceTime d → ℝ) (L : ℝ), 0 ≤ L →
        let a := R / 8
        let I (r : ℝ) := backwardInterval s t₀ r
        let Q (r : ℝ) := centeredCylinder s Ω t₀ x₀ r
        let p := (d : ℝ) + 2 * s
        let E := (∫ z in Q a, |w z| / boundaryDistance Ω z.2 ^ s) +
          (max a (boundaryDistance Ω x₀)) ^ (-s) * a ^ (2 * s + (d : ℝ) / 2) * L
        let v (z : SpaceTime d) := u z - w z
        let X (f : SpaceTime d → ℝ) (ρ r : ℝ) := barrierQuotientExcess s Ω t₀ x₀ ψ f ρ r
        let T (f : SpaceTime d → ℝ) (ρ r : ℝ) := barrierQuotientTailNorm s Ω t₀ x₀ ψ f ρ r
        AEStronglyMeasurable u (volume.restrict (I R ×ˢ univ)) →
        u =ᵐ[volume.restrict (I R ×ˢ (ball x₀ R \ Ω))] 0 →
        IntegrableOn (fun z => u z / ψ z.2) (Q R) volume →
        T u R (R / 128) < ∞ →
        (∀ r : ℝ, 0 < r → r ≤ R → b₀ * r ^ p ≤ (volume : Measure (SpaceTime d)).real (Q r)) →
        AEStronglyMeasurable w (volume.restrict (I a ×ˢ univ)) →
        (∀ t x, x ∉ Ω ∩ ball x₀ a → w (t, x) = 0) →
        (∀ᵐ t ∂volume.restrict (I a),
          eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ a)) ≤ ENNReal.ofReal L) →
        IntegrableOn (fun z : SpaceTime d => |w z| / boundaryDistance Ω z.2 ^ s) (Q a) volume →
        (let q (z : SpaceTime d) := v z / ψ z.2
         IntegrableOn q (Q a) volume → T v a (a / 4) < ∞ →
         (∀ ρ : ℝ, 0 < ρ → ρ ≤ a / 16 →
           ∀ᵐ t ∂volume.restrict (I ρ),
             (∫ x in Ω ∩ ball x₀ ρ, |q (t, x) - cylinderAverage s Ω t₀ x₀ ρ q|) ≤
               A * ρ ^ (-(2 * s)) * (ρ / a) ^ (p + ε) * X v a (a / 4)) ∧
         ∀ ρ : ℝ, 0 < ρ → ρ ≤ a / 16 → T v ρ (ρ / 4) < ∞ ∧
           X v ρ (ρ / 4) ≤ C₀ * (ρ / a) ^ (p + ε) * X v a (a / 4)) →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 128 → T u ρ (ρ / 128) < ∞ ∧
          X u ρ (ρ / 128) ≤ C * ((ρ / R) ^ (p + ε) * X u R (R / 128) + E) := by
  obtain ⟨C, hC, hCompare⟩ := frozen_barrier_quotient_excess_of_correction_at_center_exists
    hd hs hε hb hH hb₀ hA hC₀
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ hΩc t₀ x₀ hx₀ R hR ψ hψ hHold hPowers hψZero u w L hL
  exact hCompare Ω hΩ hΩc t₀ x₀ R hR ψ hψ hHold hPowers hψZero u w L hL

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
