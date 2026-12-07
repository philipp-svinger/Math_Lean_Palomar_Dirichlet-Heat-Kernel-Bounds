/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OneDimensionalSourceCoordinates
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation

/-! Derive signed zero tests for the scalar homogeneous half-line equation from nonnegative tests
on the bounded interval. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

/-- Nonnegative scalar source tests on `(0,R)` imply the signed project energy
equation for every zero-exterior graph test on the positive half-ball.

The scalar profile is supplied with its actual global `L²` representative and
finite whole-line Gagliardo integral. The source pairing is the unnormalized
full product integral on the complement of the exterior-exterior region. -/
theorem halfline_nonnegative_scalar_tests_to_signed_energyForm
    {s lower upper : ℝ} (hlower : 0 < lower) (hupper : lower ≤ upper)
    (k : ℝ → ℝ≥0∞) (hk : Measurable k)
    (heven : ∀ t, k (-t) = k t)
    (hkBounds : ∀ t : ℝ, t ≠ 0 →
      ENNReal.ofReal (lower / |t| ^ (1 + 2 * s)) ≤ k t ∧
      k t ≤ ENNReal.ofReal (upper / |t| ^ (1 + 2 * s)))
    (u : ℝ → ℝ) (huL2 : MemLp u 2 volume)
    (huEnergy : (∫⁻ z : ℝ × ℝ, ENNReal.ofReal
      ((u z.1 - u z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤)
    (hweak : ∀ (R : ℝ), 0 < R → ∀ (φ : ℝ → ℝ),
      MemLp φ 2 volume →
      (∫⁻ z : ℝ × ℝ, ENNReal.ofReal
        ((φ z.1 - φ z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ →
      (∀ x, 0 ≤ φ x) → (∀ x ∉ Ioo 0 R, φ x = 0) →
      (∫ z : ℝ × ℝ in ((Ioo 0 R)ᶜ ×ˢ (Ioo 0 R)ᶜ)ᶜ,
        (u z.1 - u z.2) * (φ z.1 - φ z.2) * (k (z.1 - z.2)).toReal) = 0) :
    ∀ (R : ℝ), 0 < R →
      ∀ p : HsZero 1 s
        ({x : Space 1 | 0 < x (0 : Fin 1)} ∩ Metric.ball (0 : Space 1) R),
        energyForm (fun _ : ℝ => fun x y : Space 1 =>
          k (x (0 : Fin 1) - y (0 : Fin 1))) 0
          (fun x : Space 1 => u (x (0 : Fin 1)))
          (Hs.toL2 s (p : Hs 1 s)) = 0 := by
  let U : Space 1 → ℝ := fun x => u (x (0 : Fin 1))
  have hsingle (t : ℝ) :
      (PiLp.single 2 (0 : Fin 1) t : Space 1) (0 : Fin 1) = t := by
    simp
  have hUMem : MemHs s U := by
    apply (one_dimensional_memHs_iff_scalar s U).2
    constructor
    · simpa only [U, hsingle] using huL2
    · simpa only [U, hsingle] using huEnergy
  let K : Kernel 1 := fun _ x y => k (x (0 : Fin 1) - y (0 : Fin 1))
  have hK : IsEllipticKernel s lower upper K := by
    simpa only [K] using
      (one_dimensional_displacement_kernel k hk heven hkBounds).1
  intro R hR p
  let D : Set (Space 1) :=
    {x : Space 1 | 0 < x (0 : Fin 1)} ∩ Metric.ball (0 : Space 1) R
  change HsZero 1 s D at p
  have hcoordCont : Continuous (fun x : Space 1 => x (0 : Fin 1)) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0
  have hcoordMeas : Measurable (fun x : Space 1 => x (0 : Fin 1)) :=
    hcoordCont.measurable
  have hDmeas : MeasurableSet D :=
    (measurableSet_lt measurable_const hcoordMeas).inter measurableSet_ball
  have hballCoord (t : ℝ) :
      (PiLp.single 2 (0 : Fin 1) t : Space 1) ∈ Metric.ball (0 : Space 1) R ↔
        t ∈ Ioo (-R) R := by
    rw [mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs, abs_lt, mem_Ioo]
  have hDcoord (t : ℝ) :
      (PiLp.single 2 (0 : Fin 1) t : Space 1) ∈ D ↔ t ∈ Ioo 0 R := by
    change 0 < (PiLp.single 2 (0 : Fin 1) t : Space 1) (0 : Fin 1) ∧
      (PiLp.single 2 (0 : Fin 1) t : Space 1) ∈ Metric.ball (0 : Space 1) R ↔
        t ∈ Ioo 0 R
    rw [hsingle, hballCoord, mem_Ioo]
    constructor
    · rintro ⟨ht, _, htR⟩
      exact ⟨ht, htR⟩
    · rintro ⟨ht, htR⟩
      exact ⟨ht, by constructor <;> linarith⟩
  have hnonnegative_test (q : HsZero 1 s D)
      (hqNonneg : ∀ᵐ x ∂(volume : Measure (Space 1)),
        0 ≤ (Hs.toL2 s (q : Hs 1 s) : Space 1 → ℝ) x) :
      energyForm K 0 U (Hs.toL2 s (q : Hs 1 s)) = 0 := by
    let qrep : Space 1 → ℝ := Hs.toL2 s (q : Hs 1 s)
    let w : Space 1 → ℝ := D.indicator (fun x => max (qrep x) 0)
    have hwNonneg (x : Space 1) : 0 ≤ w x := by
      by_cases hx : x ∈ D
      · simp only [w, indicator_of_mem hx]
        exact le_max_right _ _
      · simp only [w, indicator_of_notMem hx, le_refl]
    have hqExterior : ∀ᵐ x ∂(volume : Measure (Space 1)),
        x ∉ D → qrep x = 0 :=
      (ae_restrict_iff' hDmeas.compl).1 (HsZero.exterior_ae_zero s D q)
    have hqrepW : qrep =ᵐ[volume] w := by
      filter_upwards [hqNonneg, hqExterior] with x hxpos hxext
      change 0 ≤ qrep x at hxpos
      by_cases hxD : x ∈ D
      · simp only [w, indicator_of_mem hxD, max_eq_left hxpos]
      · have hxzero := hxext hxD
        simp only [w, indicator_of_notMem hxD, hxzero]
    have hqMem := Hs.memHs_rep s (q : Hs 1 s)
    have hwMem : MemHs s w := ⟨(memLp_congr_ae hqrepW).mp hqMem.1, by
      rw [← fractionalEnergy_congr_ae s univ univ hqrepW]; exact hqMem.2⟩
    let φ (t : ℝ) := w (PiLp.single 2 (0 : Fin 1) t)
    obtain ⟨hφL2, hφEnergy⟩ := (one_dimensional_memHs_iff_scalar s w).mp hwMem
    have hwSupport (t : ℝ) (ht : t ∉ Ioo 0 R) : w (PiLp.single 2 (0 : Fin 1) t) = 0 :=
      indicator_of_notMem (fun h => ht ((hDcoord t).mp h)) _
    have hraw := hweak R hR φ hφL2 hφEnergy (fun t => hwNonneg _) hwSupport
    have hcoordPair := one_dimensional_supported_energyForm_eq_scalar
      K hK hlower hupper 0 U w hUMem hwMem (Ioo 0 R) measurableSet_Ioo hwSupport
    have henergy : energyForm K 0 U w = 0 := by
      have htwice : 2 * energyForm K 0 U w = 0 := by
        rw [hcoordPair]
        simpa only [U, K, hsingle, φ] using hraw
      nlinarith only [htwice]
    have hformRep : energyForm K 0 U qrep = energyForm K 0 U w :=
      energyForm_congr_ae K 0 Filter.EventuallyEq.rfl hqrepW
    exact hformRep.trans henergy
  let pPos : HsZero 1 s D := HsZero.positivePart s D p
  let pNeg : HsZero 1 s D := HsZero.negativePart s D p
  have hpPosRep :
      (Hs.toL2 s (pPos : Hs 1 s) : Space 1 → ℝ) =ᵐ[volume]
        Internal.positivePart ∘ (Hs.toL2 s (p : Hs 1 s) : Space 1 → ℝ) := by
    simpa only [pPos] using HsZero.positivePart_ae s D p
  have hpNegRep :
      (Hs.toL2 s (pNeg : Hs 1 s) : Space 1 → ℝ) =ᵐ[volume]
        Internal.negativePart ∘ (Hs.toL2 s (p : Hs 1 s) : Space 1 → ℝ) := by
    simpa only [pNeg, HsZero.negativePart] using
      (HsZero.comp_lipschitz_ae s D p negativePart_lipschitz (by
        simp [Internal.negativePart]))
  have hpPosNonneg : ∀ᵐ x ∂(volume : Measure (Space 1)),
      0 ≤ (Hs.toL2 s (pPos : Hs 1 s) : Space 1 → ℝ) x := by
    filter_upwards [hpPosRep] with x hx
    rw [hx]
    exact le_max_right _ _
  have hpNegNonneg : ∀ᵐ x ∂(volume : Measure (Space 1)),
      0 ≤ (Hs.toL2 s (pNeg : Hs 1 s) : Space 1 → ℝ) x := by
    filter_upwards [hpNegRep] with x hx
    rw [hx]
    exact le_max_right _ _
  have hpPosZero := hnonnegative_test pPos hpPosNonneg
  have hpNegZero := hnonnegative_test pNeg hpNegNonneg
  let pPosRep : Space 1 → ℝ := Hs.toL2 s (pPos : Hs 1 s)
  let pNegRep : Space 1 → ℝ := Hs.toL2 s (pNeg : Hs 1 s)
  have hpDecomp :
      (Hs.toL2 s (p : Hs 1 s) : Space 1 → ℝ) =ᵐ[volume] pPosRep - pNegRep := by
    filter_upwards [hpPosRep, hpNegRep] with x hxpos hxneg
    have hscalar (a : ℝ) :
        a = Internal.positivePart a - Internal.negativePart a := by
      by_cases ha : 0 ≤ a
      · simp [Internal.positivePart, Internal.negativePart, max_eq_left ha,
          max_eq_right (neg_nonpos.mpr ha)]
      · have ha' : a ≤ 0 := le_of_not_ge ha
        simp [Internal.positivePart, Internal.negativePart, max_eq_right ha',
          max_eq_left (neg_nonneg.mpr ha')]
    calc
      _ = Internal.positivePart ((Hs.toL2 s (p : Hs 1 s) : Space 1 → ℝ) x) -
          Internal.negativePart ((Hs.toL2 s (p : Hs 1 s) : Space 1 → ℝ) x) :=
        hscalar _
      _ = pPosRep x - pNegRep x := by
        change pPosRep x = Internal.positivePart _ at hxpos
        change pNegRep x = Internal.negativePart _ at hxneg
        rw [hxpos, hxneg]
  have hposMem : MemHs s pPosRep := Hs.memHs_rep s (pPos : Hs 1 s)
  have hnegMem : MemHs s pNegRep := Hs.memHs_rep s (pNeg : Hs 1 s)
  have hlin : energyForm K 0 U (pPosRep - pNegRep) =
      energyForm K 0 U pPosRep - energyForm K 0 U pNegRep := by
    calc
      _ = energyForm K 0 U (pPosRep + (-1 : ℝ) • pNegRep) := by
        congr 1
        ext x
        simp [sub_eq_add_neg]
      _ = energyForm K 0 U pPosRep +
          energyForm K 0 U ((-1 : ℝ) • pNegRep) :=
        energyForm_add_right (by norm_num) hK hlower hupper 0 U pPosRep
          ((-1 : ℝ) • pNegRep) hUMem hposMem (hnegMem.smul s (-1))
      _ = energyForm K 0 U pPosRep - energyForm K 0 U pNegRep := by
        rw [energyForm_smul_right (by norm_num) hK hlower hupper 0 (-1) U pNegRep
          hUMem hnegMem]
        ring
  change energyForm K 0 U (Hs.toL2 s (p : Hs 1 s)) = 0
  calc
    _ = energyForm K 0 U (pPosRep - pNegRep) :=
      energyForm_congr_ae K 0 Filter.EventuallyEq.rfl hpDecomp
    _ = _ := hlin
    _ = 0 := by
      change energyForm K 0 U pPosRep = 0 at hpPosZero
      change energyForm K 0 U pNegRep = 0 at hpNegZero
      rw [hpPosZero, hpNegZero, sub_zero]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
