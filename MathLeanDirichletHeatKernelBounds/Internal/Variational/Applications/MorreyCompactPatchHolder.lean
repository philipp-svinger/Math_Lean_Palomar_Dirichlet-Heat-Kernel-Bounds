/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.MorreyAllScalesCampanato
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CampanatoConstruction
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderTools

/-! The subcritical Hölder representative on a fixed compact boundary patch. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open Filter MeasureTheory Metric Set
open scoped ENNReal

private theorem morrey_cylinder_integral_congr {d : ℕ} {s t ρ : ℝ}
    {Ω : Set (Space d)} {x : Space d} {u v : SpaceTime d → ℝ}
    (h : u =ᵐ[volume.restrict (centeredCylinder s Ω t x ρ)] v) :
    (∫ w in centeredCylinder s Ω t x ρ, |u w - cylinderAverage s Ω t x ρ u|) =
      ∫ w in centeredCylinder s Ω t x ρ, |v w - cylinderAverage s Ω t x ρ v| := by
  have ha : cylinderAverage s Ω t x ρ u = cylinderAverage s Ω t x ρ v := average_congr h
  rw [ha]
  exact integral_congr_ae (h.mono fun _ hw => congrArg (fun y => |y - _|) hw)

/-- The proved boundary and interior Campanato estimates yield the original
solution's subcritical representative through the closure of the half
cylinder on a fixed `C^{1,α}` patch. The exterior datum is its true ordinary
tail. -/
theorem morrey_holder_on_compact_patch_exists
    {d : ℕ} (hd : 0 < d) {s α σ ε lambda Lambda : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : α ∈ Ioo 0 1) (hσ : 0 < σ) (hσs : σ < s)
    (hε : 0 < ε) (hεs : ε < s) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ C : ℝ, 0 < C ∧
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s σ Lambda (cylinder s univ 1) K →
      ∀ (u f : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
        let I := Ioo (-1 : ℝ) 0
        let D := Ω ∩ ball (0 : Space d) 1
        let S := tailTimeNorm ∞ I s 1 (0 : Space d) u
        let F := mixedLpNorm q r I D f
        let β := min (s - ε) (2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q))
        let A := cylinder s Ω (1 / 2)
        IsWeakSolution s K I D u f →
        u =ᵐ[volume.restrict (I ×ˢ (ball 0 1 \ Ω))] 0 →
        F < ∞ →
        (∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
        S < ∞ →
        ∃ v : SpaceTime d → ℝ,
          IsContinuousRepresentativeOn A u v ∧ ContinuousOn v (closure A) ∧
          parabolicHolderNorm s β (closure A) v ≤ ENNReal.ofReal (C * (M + S.toReal +
            F.toReal)) := by
  let p : ℝ := (d : ℝ) + 2 * s
  let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
  let β := min (s - ε) (2 * s - k)
  have hs₂ : 0 < 2 * s := by positivity
  have hβ : 0 < β := lt_min (by linarith only [hεs]) (by dsimp only [k]; linarith only [hgap])
  have hβs : β < s := (min_le_left _ _).trans_lt (by linarith only [hε])
  have hβ₁ : β < 1 := hβs.trans hs₁
  have hβ₂ : β < 2 * s := hβs.trans (by linarith only [hs])
  obtain ⟨C₀, R₀, hC₀, hR₀, hR₀₁, hOsc⟩ := morrey_campanato_on_compact_patch_exists
    hd hs hs₁ hds hα hσ hσs hε hεs hlambda hLambda hq hr hgap hΩ hΩc
  obtain ⟨L₀, δ, hδ, hDensity⟩ := IsC1AlphaDomain.local_uniform_closure_cylinder_volume_lower
    hΩ hα.1 hΩc hd (0 : Space d) 1 one_pos
  let a := (1 / 2 : ℝ) ^ (2 * s)
  have ha : a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs₂
  let τ := ((1 - a) / 2) ^ (2 * s)⁻¹
  have hτ : 0 < τ := Real.rpow_pos_of_pos (by linarith only [ha]) _
  have hτp : τ ^ (2 * s) = (1 - a) / 2 :=
    Real.rpow_inv_rpow (by linarith only [ha]) hs₂.ne'
  let R := min (min R₀ δ) τ
  have hR : 0 < R := lt_min (lt_min hR₀ hδ) hτ
  have hRR₀ : R ≤ R₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hRδ : R ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hR₁ : R ≤ 1 / 16 := hRR₀.trans hR₀₁
  have hRp : R ^ (2 * s) ≤ (1 - a) / 2 :=
    (Real.rpow_le_rpow hR.le (min_le_right _ _) hs₂.le).trans_eq hτp
  let A := cylinder s Ω (1 / 2)
  let B := cylinder s Ω 1
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let d₀ := 64 * (2 + (L₀ : ℝ))
  let θ := ENNReal.ofReal (1 / d₀ ^ d)
  let c := V / d₀ ^ d
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hd₀ : 0 < d₀ := by dsimp only [d₀]; positivity
  have hc : 0 < c := by dsimp only [c]; positivity
  have hθ0 : θ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hθfin : θ ≠ ∞ := ENNReal.ofReal_ne_top
  have hAopen : IsOpen A := isOpen_Ioo.prod (hΩ.1.inter isOpen_ball)
  have hAmeas : MeasurableSet A := hAopen.measurableSet
  have hBmeas : MeasurableSet B := measurableSet_Ioo.prod (hΩ.1.measurableSet.inter
    measurableSet_ball)
  have hAfin : (volume : Measure (SpaceTime d)) A ≠ ∞ := by
    rw [show A = centeredCylinder s Ω 0 0 (1 / 2) by simp only [A, centeredCylinder_zero_eq]]
    exact centeredCylinder_volume_ne_top hd s 0 (1 / 2) 0 (by norm_num) Ω
  have hBfin : (volume : Measure (SpaceTime d)) B ≠ ∞ := by
    rw [show B = centeredCylinder s Ω 0 0 1 by simp only [B, centeredCylinder_zero_eq]]
    exact centeredCylinder_volume_ne_top hd s 0 1 0 one_pos Ω
  have hAB : A ⊆ B := by
    rw [show A = centeredCylinder s Ω 0 0 (1 / 2) by simp only [A, centeredCylinder_zero_eq],
      show B = centeredCylinder s Ω 0 0 1 by simp only [B, centeredCylinder_zero_eq]]
    exact centeredCylinder_mono hs (by norm_num) (by norm_num)
  have hFit (z : SpaceTime d) (hz : z ∈ A) (ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ R) :
      centeredCylinder s Ω z.1 z.2 ρ ⊆ B := by
    have ht : z.1 ∈ Ioo (-a) 0 := hz.1
    have hx : ‖z.2‖ < (1 / 2 : ℝ) := by simpa only [mem_ball, dist_zero_right] using hz.2.2
    have hp := (Real.rpow_le_rpow hρ.le hρR hs₂.le).trans hRp
    have hTime : backwardInterval s z.1 ρ ⊆ Ioo (-1 : ℝ) 0 :=
      Ioo_subset_Ioo (by linarith only [ht.1, ha, hp]) ht.2.le
    have hSpace : ball z.2 ρ ⊆ ball (0 : Space d) 1 := by
      apply ball_subset_of_center_distance
      simp only [sub_zero]
      linarith only [hx, hρR, hR₁]
    simpa only [centeredCylinder, B, cylinder, Real.one_rpow] using
      prod_mono hTime (inter_subset_inter_right Ω hSpace)
  have hLower (z : SpaceTime d) (hz : z ∈ A) (ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ R) :
      c * ρ ^ p ≤ (volume : Measure (SpaceTime d)).real (centeredCylinder s Ω z.1 z.2 ρ) := by
    have hx : z.2 ∈ ball (0 : Space d) 1 := ball_subset_ball (by norm_num) hz.2.2
    have hρδ : ρ / 2 ≤ δ := by linarith only [hρ.le, hρR, hRδ]
    have hh := hDensity z.2 (subset_closure hz.2.1) hx s z.1 ρ hρ hρδ
    have he := ENNReal.toReal_mono (centeredCylinder_volume_ne_top hd s z.1 ρ z.2 hρ Ω) hh
    rw [cylinder_density_factorization s z.1 ρ d₀ hρ hd₀] at he
    exact he
  have hDen (ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ < R) (z : SpaceTime d) (hz : z ∈ A) :
      θ * (ENNReal.ofReal (ρ ^ p) * (volume : Measure (Space d)) (ball 0 1)) ≤
        (volume : Measure (SpaceTime d)) (centeredCylinder s Ω z.1 z.2 ρ) := by
    have hf : θ * (ENNReal.ofReal (ρ ^ p) * (volume : Measure (Space d)) (ball 0 1)) ≠ ∞ :=
      ENNReal.mul_ne_top hθfin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
    apply (ENNReal.toReal_le_toReal hf (centeredCylinder_volume_ne_top hd s z.1 ρ z.2 hρ Ω)).1
    have hθReal : θ.toReal = 1 / d₀ ^ d := ENNReal.toReal_ofReal (by positivity)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, hθReal,
      ENNReal.toReal_ofReal (show 0 ≤ ρ ^ p by positivity)]
    exact (show 1 / d₀ ^ d * (ρ ^ p * V) = c * ρ ^ p by dsimp only [c]; ring).le.trans
      (hLower z hz ρ hρ hρR.le)
  let χ := cylinderEnlargementFactor s
  have hχ : 0 < χ := (by norm_num : (0 : ℝ) < 2).trans_le
    (cylinderEnlargementFactor_bounds hs).1
  let B₀ := max 1 (((1 / (c * (1 / 2 : ℝ) ^ p)) / (1 - (1 / 2 : ℝ) ^ β) +
    1 / (c * (1 / 2 : ℝ) ^ p)) / (1 / 2 : ℝ) ^ β)
  let B₁ := 2 * B₀ + 2 * χ ^ (p + β) / c
  let η := (R / χ) ^ β
  have hB₀ : 0 ≤ B₀ := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨C₁, hC₁, hEmbed⟩ := ParabolicCampanato.quantitative_unique_representative
    hd s β hs hβ hβ₁ hβ₂ Ω hΩ.1.measurableSet
    (-1) 1 (-a) 0 (1 / 2) (3 / 4) R (0 : Space d)
    hR (by linarith only [ha, hRp]) (by norm_num) (by linarith only [hR₁])
    A A B hAopen hAmeas hAfin
    (fun _ hz => hz.1.1.le) (fun _ hz => hz.1.2.le)
    (fun z hz => (show dist z.2 (0 : Space d) < (1 / 2 : ℝ) from hz.2.2).le)
    (fun _ hz => hz.2.1) Subset.rfl θ hθ0 hθfin hDen
    (1 / 2) R c B₀ B₁ η (by norm_num) (by norm_num) hR hc hB₀ hB₁ hη
    (le_max_right _ _) le_rfl le_rfl
    (fun z => hFit z.val z.property R hR le_rfl)
    (fun z w => ⟨⟨lt_max_of_lt_left z.property.1.1,
      max_lt z.property.1.2 w.property.1.2⟩, z.property.2⟩)
  let C := C₁ * (R ^ (-p) * V + C₀ * R ^ β) * (1 + R ^ (-β))
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro K hK hKH u f M hM I D S F β' A' hu hZero hF hHeight hS
  let G := M + S.toReal + F.toReal
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hMG : M ≤ G := by dsimp only [G]; linarith only [ENNReal.toReal_nonneg (a := S),
    ENNReal.toReal_nonneg (a := F)]
  have hBD : B = I ×ˢ D := by simp only [B, cylinder, Real.one_rpow, I, D]
  have huB : AEStronglyMeasurable u (volume.restrict B) := by
    rw [hBD]
    exact hu.2.2.2.1.mono_measure (Measure.restrict_mono_set _
      (prod_mono_right (subset_univ D)))
  let U := B.indicator (huB.mk u)
  have hU : Measurable U := huB.measurable_mk.indicator hBmeas
  have hEq : u =ᵐ[volume.restrict B] U := by
    filter_upwards [huB.ae_eq_mk, ae_restrict_mem hBmeas] with z hz hzB
    simpa only [U, indicator_of_mem hzB] using hz
  have hUH : ∀ᵐ z ∂volume.restrict B, |U z| ≤ M := by
    have hLocal : ∀ᵐ z ∂volume.restrict B, |u z| ≤ M := by
      rw [hBD]
      exact ae_restrict_of_ae_restrict_of_subset (prod_mono_right inter_subset_right) hHeight
    filter_upwards [hEq, hLocal] with z hz hh
    exact hz ▸ hh
  let : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict B) :=
    isFiniteMeasure_restrict.mpr hBfin
  have hUB : IntegrableOn U B volume := memLp_one_iff_integrable.1
    (MemLp.of_bound (hU.aestronglyMeasurable.mono_measure Measure.restrict_le_self) M
      (by simpa only [Real.norm_eq_abs] using hUH))
  have hUInt : Integrable U volume := by
    change Integrable (B.indicator (huB.mk u)) volume
    apply (integrable_indicator_iff hBmeas).2
    exact hUB.congr ((ae_restrict_mem hBmeas).mono fun _ hz => indicator_of_mem hz _)
  have hMass : (∫ z in B, |U z|) ≤ V * M := by
    have hBV : (volume : Measure (SpaceTime d)).real B ≤ V := by
      rw [show B = centeredCylinder s Ω 0 0 1 by simp only [B, centeredCylinder_zero_eq]]
      simpa only [Real.one_rpow, mul_one] using
        centeredCylinder_volume_real_upper hd s 0 1 0 zero_lt_one Ω
    have hI := integral_mono_ae hUB.abs (integrable_const M) hUH
    rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ] at hI
    exact hI.trans (mul_le_mul_of_nonneg_right hBV hM)
  have hOscU (z : A) (ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ R) :
      (∫ w in centeredCylinder s Ω z.val.1 z.val.2 ρ,
        |U w - cylinderAverage s Ω z.val.1 z.val.2 ρ U|) ≤ (C₀ * G) * ρ ^ (p + β) := by
    rw [← morrey_cylinder_integral_congr
      (ae_restrict_of_ae_restrict_of_subset (hFit z.val z.property ρ hρ hρR) hEq)]
    have h := hOsc K hK hKH u f M hM hu hZero hF hHeight hS z.val.1 z.val.2 z.property ρ hρ
      (hρR.trans hRR₀)
    exact h.trans_eq (by change C₀ * ρ ^ (p + β) * G = _; ring)
  obtain ⟨v, hv, hNorm, _, _⟩ :=
    hEmbed U hU hUInt.integrableOn hUB (C₀ * G) (V * M) (by positivity) (by positivity)
      (fun z ρ hρ hρR => hLower z.val z.property ρ hρ hρR) hOscU hMass
  have hNorm' : parabolicHolderNorm s β A v ≤ ENNReal.ofReal (C * G) := by
    refine hNorm.trans (ENNReal.ofReal_le_ofReal ?_)
    have hN := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMG hV.le)
      (Real.rpow_nonneg hR.le (-p))
    calc
      _ ≤ C₁ * (R ^ (-p) * (V * G) + (C₀ * G) * R ^ β) * (1 + R ^ (-β)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hN le_rfl) hC₁.le)
          (by positivity)
      _ = C * G := by dsimp only [C]; ring
  obtain ⟨w, hw, hwv, _, _, hwNorm, _⟩ :=
    parabolicHolder_extend_closure s β hs hβ A v (hNorm'.trans_lt ENNReal.ofReal_lt_top).ne
  have hUA : u =ᵐ[volume.restrict A] U := ae_restrict_of_ae_restrict_of_subset hAB hEq
  have hWRep : u =ᵐ[volume.restrict A] w := by
    filter_upwards [hUA.trans hv.2, ae_restrict_mem hAmeas] with z hz hzA
    exact hz.trans (hwv hzA).symm
  exact ⟨w, ⟨hw.mono subset_closure, hWRep⟩, hw, hwNorm.trans hNorm'⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
