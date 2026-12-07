/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RawRegionalHalflineLiouville
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FlatHalfspaceLiouville
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OneDimensionalSourceCoordinates
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RegionalHalflineNonnegativeTests
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ScalarBoundaryRepresentative

/-! Classification of regional scalar weak profiles for even translation-invariant kernels. -/

public section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal

/-- Every scalar regional weak solution with power growth strictly below `2s`
agrees almost everywhere with a multiple of a normalized nonnegative harmonic
barrier. All local continuous representatives are constructed from the weak data. -/
theorem raw_regional_scalar_barrier_classification
    {s lower upper β : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hβ₂ : β < 2 * s)
    (k : ℝ → ℝ≥0∞) (hk : Measurable k) (heven : ∀ t, k (-t) = k t)
    (hkBounds : ∀ t : ℝ, t ≠ 0 →
      ENNReal.ofReal (lower / |t| ^ (1 + 2 * s)) ≤ k t ∧
      k t ≤ ENNReal.ofReal (upper / |t| ^ (1 + 2 * s)))
    (v : ℝ → ℝ) (hv : AEMeasurable v (volume : Measure ℝ))
    (hlocal : ∀ R : ℝ, 0 < R →
      MemLp v 2 (volume.restrict (Ioo (-R) R)) ∧
      (∫⁻ z in Ioo (-R) R ×ˢ Ioo (-R) R,
        ENNReal.ofReal ((v z.1 - v z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤)
    (hzero : v =ᵐ[volume.restrict (Iic 0)] 0)
    (hTail : (∫⁻ t : ℝ, ENNReal.ofReal
      (|v t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤)
    (hweak : ∀ R : ℝ, 0 < R → ∀ φ : ℝ → ℝ,
      MemLp φ 2 volume →
      (∫⁻ z : ℝ × ℝ, ENNReal.ofReal
        ((φ z.1 - φ z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ →
      (∀ x, 0 ≤ φ x) → (∀ x ∉ Ioo 0 R, φ x = 0) →
      (∫ z : ℝ × ℝ in ((Ioo 0 R)ᶜ ×ˢ (Ioo 0 R)ᶜ)ᶜ,
        (v z.1 - v z.2) * (φ z.1 - φ z.2) *
          (k (z.1 - z.2)).toReal) = 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hgrowth : ∀ᵐ x ∂volume.restrict {x : ℝ | 1 < |x|},
      |v x| ≤ M * (1 + |x| ^ β)) :
    ∃ B : ℝ → ℝ, ∃ c : ℝ,
      Continuous B ∧ B 1 = 1 ∧ (∀ t, 0 ≤ B t) ∧ (∀ t ≤ 0, B t = 0) ∧
      (∫⁻ t : ℝ, ENNReal.ofReal
        (|B t| / (1 + |t|) ^ (1 + 2 * s)) < ⊤) ∧
      (∀ R : ℝ, 0 < R →
        MemLp B 2 (volume.restrict (Ioo (-R) R)) ∧
        (∫⁻ z in Ioo (-R) R ×ˢ Ioo (-R) R,
          ENNReal.ofReal ((B z.1 - B z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤) ∧
      (let K₀ : Space 1 → Space 1 → ℝ≥0∞ := fun x y => k (x 0 - y 0)
       ∀ R : ℝ, 0 < R → ∀ p : HsZero 1 s
          ({x : Space 1 | 0 < x 0} ∩ ball 0 R),
          energyForm (fun _ : ℝ => K₀) 0 (fun x => B (x 0))
            (Hs.toL2 s (p : Hs 1 s)) = 0) ∧
      v =ᵐ[volume] (fun t => c * B t) := by
  have hrep := raw_homogeneous_halfline_local_representatives hs hs₁ hlower hupper
    k hk heven hkBounds v hv hlocal hTail hzero hweak
  obtain ⟨W, hW, hvW⟩ := continuous_representative_of_centered_intervals hrep
  let K₀ (x y : Space 1) := k (x 0 - y 0)
  let uW (x : Space 1) := W (x 0)
  let ν : Space 1 := PiLp.single 2 (0 : Fin 1) (1 : ℝ)
  have hKData := one_dimensional_displacement_kernel k hk heven hkBounds
  have hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀) := by
    change IsEllipticKernel s lower upper (fun _ : ℝ => fun x y => k (x 0 - y 0))
    exact hKData.1
  have htrans : ∀ x y a : Space 1, K₀ (x + a) (y + a) = K₀ x y := hKData.2
  have hν : ‖ν‖ = 1 := by simp [ν, PiLp.norm_single]
  have hInner (x : Space 1) : inner ℝ x ν = x 0 := by
    simp [ν, PiLp.inner_apply, PiLp.single_apply]
  have hcoordAE : (fun x : Space 1 => v (x 0)) =ᵐ[volume]
      (fun x => W (x 0)) :=
    one_dimensional_coordinate_measurePreserving.1.quasiMeasurePreserving.ae hvW
  have hWlocal (R : ℝ) (hR : 0 < R) :
      MemLp W 2 (volume.restrict (Ioo (-R) R)) ∧
      (∫⁻ z in Ioo (-R) R ×ˢ Ioo (-R) R,
        ENNReal.ofReal ((W z.1 - W z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ := by
    obtain ⟨hvL2, hvEnergy⟩ := hlocal R hR
    refine ⟨(memLp_congr_ae (ae_restrict_of_ae hvW)).mp hvL2, ?_⟩
    have hEnergy := fractionalEnergy_congr_ae s (ball (0 : Space 1) R) (ball 0 R) hcoordAE
    simp only [one_dimensional_regional_fractionalEnergy_eq_scalar,
      PiLp.single_eq_same] at hEnergy
    rw [← hEnergy]
    exact hvEnergy
  have hWzero : W =ᵐ[volume.restrict (Iic 0)] 0 := by
    filter_upwards [ae_restrict_of_ae hvW, hzero] with x hxV hx0
    exact hxV.symm.trans hx0
  have hWzeroPointwise : ∀ x, x ≤ 0 → W x = 0 :=
    fun _ hx => Measure.eqOn_of_ae_eq hWzero hW.continuousOn continuousOn_const
      (by rw [interior_Iic, closure_Iio]) hx
  have hformV : ∀ R : ℝ, 0 < R →
      ∀ p : HsZero 1 s ({x : Space 1 | 0 < x 0} ∩ ball 0 R),
        energyForm (fun _ : ℝ => K₀) 0 (fun x => v (x 0))
          (Hs.toL2 s (p : Hs 1 s)) = 0 := by
    intro R hR p
    exact (raw_halfline_nonnegative_tests_to_signed_energyForm
      hs hlower hupper k hk heven hkBounds v hv hlocal hTail hweak R hR p).2
  have hWform (R : ℝ) (hR : 0 < R)
      (p : HsZero 1 s ({x : Space 1 | 0 < x 0} ∩ ball 0 R)) :
      energyForm (fun _ : ℝ => K₀) 0 uW (Hs.toL2 s (p : Hs 1 s)) = 0 := by
    calc
      _ = energyForm (fun _ : ℝ => K₀) 0 (fun x => v (x 0))
          (Hs.toL2 s (p : Hs 1 s)) :=
        energyForm_congr_ae _ 0 hcoordAE.symm Filter.EventuallyEq.rfl
      _ = 0 := hformV R hR p
  have hWgrowth : ∀ᵐ x ∂volume.restrict {x : ℝ | 1 < |x|},
      |W x| ≤ M * (1 + |x| ^ β) := by
    filter_upwards [ae_restrict_of_ae hvW, hgrowth] with x hx hxGrowth
    simpa only [← hx] using hxGrowth
  let γ : ℝ := max s β
  have hγ0 : 0 < γ := by
    dsimp only [γ]
    exact lt_of_lt_of_le hs (le_max_left _ _)
  have hγ₂ : γ < 2 * s := by
    dsimp only [γ]
    exact max_lt (by linarith only [hs]) hβ₂
  have hβγ : β ≤ γ := le_max_right _ _
  obtain ⟨A, hA, hWgrowthPointwise⟩ :=
    scalar_pointwise_growth_of_ae_bound hW hM hβγ hWgrowth
  have hWlocalEnergy (R : ℝ) (hR : 0 < R) :
      MemLocalEnergy s (ball (0 : Space 1) R) (ball 0 R) uW := by
    apply (one_dimensional_memLocalEnergy_iff_scalar s R uW).2
    simpa only [uW, PiLp.single_eq_same] using hWlocal R hR
  have hUcontinuous : Continuous uW :=
    hW.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0)
  have hplane : {x : Space 1 | 0 < inner ℝ x ν} = {x : Space 1 | 0 < x 0} := by
    ext x
    change 0 < inner ℝ x ν ↔ 0 < x 0
    rw [hInner]
  let harmonic (D : Set (Space 1)) (u : Space 1 → ℝ) : Prop :=
    ∀ R : ℝ, 0 < R → ∀ p : HsZero 1 s (D ∩ ball 0 R),
      energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs 1 s)) = 0
  have hWformFlat : ∀ R : ℝ, 0 < R →
      ∀ p : HsZero 1 s ({x : Space 1 | 0 < inner ℝ x ν} ∩ ball 0 R),
        energyForm (fun _ : ℝ => K₀) 0 uW (Hs.toL2 s (p : Hs 1 s)) = 0 := by
    change harmonic {x | 0 < inner ℝ x ν} uW
    rw [hplane]
    exact hWform
  have hGrowthFlat (x : Space 1) : |uW x| ≤ A * (1 + ‖x‖ ^ γ) := by
    rw [one_dimensional_norm_eq_abs_coordinate]
    exact hWgrowthPointwise (x 0)
  have hzeroFlat (x : Space 1) (hx : inner ℝ x ν ≤ 0) : uW x = 0 :=
    hWzeroPointwise (x 0) (hInner x ▸ hx)
  obtain ⟨b, c, hB⟩ := (flat_halfspace_liouville Nat.zero_lt_one hs hs₁ hlower hupper
    hγ0 hγ₂ K₀ hK htrans ν hν uW hUcontinuous hWlocalEnergy hzeroFlat hWformFlat
    A hA hGrowthFlat).2 (le_max_left s β)
  let e (t : ℝ) : Space 1 := PiLp.single 2 (0 : Fin 1) t
  let B (t : ℝ) := b (e t)
  let V (x : Space 1) := B (x 0)
  have he : Isometry e := isometry_iff_dist_eq.mpr fun x y => PiLp.dist_single_same ..
  have hecord (t : ℝ) : e t 0 = t := PiLp.single_eq_same ..
  have hV (t : ℝ) : V (e t) = B t := congrArg B (hecord t)
  simp only [hInner] at hB
  obtain ⟨hcont, hnn, hnorm, hz, hlocalB, htailB, hformB, heq⟩ := hB
  change Continuous V at hcont
  change V ν = 1 at hnorm
  change ∀ x, 0 ≤ V x at hnn
  change ∀ x : Space 1, x 0 ≤ 0 → V x = 0 at hz
  change weightedTailNorm s V < ⊤ at htailB
  change harmonic {x | 0 < inner ℝ x ν} V at hformB
  rw [hplane] at hformB
  change uW = c • V at heq
  have hVC : V ∘ e = B := funext hV
  refine ⟨B, c, hVC ▸ hcont.comp he.continuous, ?_, ?_, ?_, ?_, ?_, hformB, ?_⟩
  · exact (hV 1).symm.trans hnorm
  · intro t
    exact (hnn (e t)).trans_eq (hV t)
  · intro t ht
    exact (hV t).symm.trans (hz (e t) (by rw [hecord]; exact ht))
  · rw [one_dimensional_weightedTailNorm_eq_scalar] at htailB
    simpa only [V, PiLp.single_eq_same] using htailB
  · intro R hR
    have h := (one_dimensional_memLocalEnergy_iff_scalar s R V).mp (hlocalB R hR)
    simpa only [V, PiLp.single_eq_same] using h
  · filter_upwards [hvW] with t hvt
    have h := congrFun heq (e t)
    change W (e t 0) = c * V (e t) at h
    rw [hecord, hV] at h
    exact hvt.trans h

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
