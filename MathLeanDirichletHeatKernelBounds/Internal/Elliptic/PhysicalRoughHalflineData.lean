/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RawForcedHalflineTests
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OneDimensionalSourceCoordinates
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RoughStationaryDilation
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HalflineSourceInterval
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NaturalStationaryDilation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCompactness
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scaling by `3R/2` gives unit-scale data for Corollary 6.3. Tests are supported in `(0, 3R/2)`,
while the equation integrates over the full cap `(0, 2R)`. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

/-- The actual raw half-line data for buffered tests, dilated to the unit scale
used by the near-boundary and interior consumers. The MemLocalEnergy carrier
is the literal buffer B(4/3). -/
theorem raw_forced_halfline_physical_to_unit_data_of_buffered_tests
    {s lower upper R : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (k : ℝ → ℝ≥0∞) (hk : Measurable k) (heven : ∀ t, k (-t) = k t)
    (hkBounds : ∀ t : ℝ, t ≠ 0 →
      ENNReal.ofReal (lower / |t| ^ (1 + 2 * s)) ≤ k t ∧
      k t ≤ ENNReal.ofReal (upper / |t| ^ (1 + 2 * s)))
    (v g : ℝ → ℝ) (hv : AEMeasurable v (volume : Measure ℝ))
    (hvL2 : MemLp v 2 (volume.restrict (Ioo (-(2 * R)) (2 * R))))
    (hvEnergy : (∫⁻ z in Ioo (-(2 * R)) (2 * R) ×ˢ Ioo (-(2 * R)) (2 * R),
      ENNReal.ofReal ((v z.1 - v z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤)
    (hvTail : (∫⁻ t : ℝ,
      ENNReal.ofReal (|v t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤)
    (hvZero : v =ᵐ[volume.restrict (Iic 0)] 0)
    (hg : MemLp g ⊤ (volume.restrict (Ioo 0 (2 * R))))
    (hweak :
      let I := Ioo (0 : ℝ) (2 * R)
      ∀ φ : ℝ → ℝ, MemLp φ 2 volume →
      (∫⁻ z : ℝ × ℝ, ENNReal.ofReal
        ((φ z.1 - φ z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ →
      (∀ x, 0 ≤ φ x) → (∀ x ∉ Ioo (0 : ℝ) ((3 / 2 : ℝ) * R), φ x = 0) →
      IntegrableOn (fun z : ℝ × ℝ =>
        (v z.1 - v z.2) * (φ z.1 - φ z.2) * (k (z.1 - z.2)).toReal)
        (Iᶜ ×ˢ Iᶜ)ᶜ volume →
      IntegrableOn (fun x => g x * φ x) I volume →
      (∫ z : ℝ × ℝ in (Iᶜ ×ˢ Iᶜ)ᶜ,
        (v z.1 - v z.2) * (φ z.1 - φ z.2) * (k (z.1 - z.2)).toReal) =
        ∫ x in I, g x * φ x) :
    let a : ℝ := (3 / 2 : ℝ) * R
    let K (x y : Space 1) := ENNReal.ofReal (a ^ (1 + 2 * s)) * k (a * x 0 - a * y 0)
    let U (x : Space 1) := v (a * x 0)
    let G (x : Space 1) := a ^ (2 * s) * ((2 : ℝ)⁻¹ * g (a * x 0))
    let D := {x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1
    IsEllipticKernel s lower upper (fun _ : ℝ => K) ∧
      (∀ x y z, K (x + z) (y + z) = K x y) ∧ AEMeasurable U volume ∧
      MemLocalEnergy s (ball (0 : Space 1) (4 / 3)) (ball 0 (4 / 3)) U ∧
      U =ᵐ[volume.restrict {x : Space 1 | x 0 ≤ 0}] 0 ∧ MemLp G ⊤ (volume.restrict D) ∧
      (eLpNorm G ⊤ (volume.restrict D)).toReal ≤ a ^ (2 * s) *
        (eLpNorm g ⊤ (volume.restrict (Ioo 0 (2 * R)))).toReal ∧
      ∀ q : HsZero 1 s D,
        let w : Space 1 → ℝ := Hs.toL2 s (q : Hs 1 s)
        energyForm (fun _ : ℝ => K) 0 U w = ∫ x in D, G x * w x := by
  intro a K U G D
  have ha : 0 < a := by dsimp [a]; positivity
  have ha_lt : a < 2 * R := by dsimp [a]; linarith
  let H : Set (Space 1) := {x | 0 < x 0}
  let B (r : ℝ) : Set (Space 1) := ball 0 r
  let O : Space 1 ≃ₗᵢ[ℝ] Space 1 := LinearIsometryEquiv.refl ℝ (Space 1)
  let S := spatialAffine (0 : Space 1) a ha O
  let Dphys : Set (Space 1) := H ∩ B a
  let K₀ : Space 1 → Space 1 → ℝ≥0∞ := fun x y => k (x 0 - y 0)
  let u₀ : Space 1 → ℝ := fun x => v (x 0)
  let f₀ : Space 1 → ℝ := fun x => (2 : ℝ)⁻¹ * g (x 0)
  have hscale43 : a * (4 / 3 : ℝ) = 2 * R := by dsimp [a]; ring
  have hSzero : S (0 : Space 1) = 0 := by
    simp [S, spatialAffine_apply]
  have hScoord (x : Space 1) : (S x) 0 = a * x 0 := by
    simp [S, spatialAffine_apply, O]
  have hpreBall (r : ℝ) : S ⁻¹' B (a * r) = B r := by
    have h := spatialAffine_preimage_ball (0 : Space 1) a ha O
      (0 : Space 1) r
    change S ⁻¹' ball (S 0) (a * r) = ball 0 r at h
    rw [hSzero] at h
    exact h
  have hpreH : S ⁻¹' H = H := by
    ext x
    simp only [Set.mem_preimage, H, Set.mem_ofPred_eq]
    rw [hScoord x, mul_pos_iff_of_pos_left ha]
  have hpreHc : S ⁻¹' Hᶜ = Hᶜ := by
    rw [preimage_compl, hpreH]
  have hpreD : S ⁻¹' Dphys = D := by
    change S ⁻¹' (H ∩ B a) = H ∩ B 1
    rw [preimage_inter, hpreH, show S ⁻¹' B a = B 1 by simpa only [mul_one] using hpreBall 1]
  have hpreBuffer : S ⁻¹' B (2 * R) = B (4 / 3 : ℝ) := by
    rw [← hscale43]
    exact hpreBall (4 / 3 : ℝ)
  have hHopen : IsOpen H :=
    isOpen_lt continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0)
  have hDphysOpen : IsOpen Dphys := by
    dsimp [Dphys, B]
    exact hHopen.inter isOpen_ball
  have hDphysBounded : Bornology.IsBounded Dphys :=
    isBounded_ball.subset inter_subset_right
  have hBufferOpen : IsOpen (B (2 * R)) := isOpen_ball
  have hclosure : closure Dphys ⊆ B (2 * R) :=
    (closure_mono (inter_subset_right : Dphys ⊆ B a)).trans
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball ha_lt))
  have hDphysMeas : MeasurableSet Dphys := hDphysOpen.measurableSet
  have hK₀ : IsEllipticKernel s lower upper (fun _ : ℝ => K₀) := by
    simpa [K₀] using
      (one_dimensional_displacement_kernel k hk heven hkBounds).1
  have hu₀Meas : AEMeasurable u₀ (volume : Measure (Space 1)) :=
    hv.comp_quasiMeasurePreserving
      one_dimensional_coordinate_measurePreserving.1.quasiMeasurePreserving
  have hBig : MemLocalEnergy s (B (2 * R)) (B (2 * R)) u₀ := by
    apply (one_dimensional_memLocalEnergy_iff_scalar s (2 * R) u₀).2
    simpa [u₀, PiLp.single_eq_same] using And.intro hvL2 hvEnergy
  have huLocal : MemLocalEnergy s Dphys (B (2 * R)) u₀ := by
    apply hBig.mono
    · exact inter_subset_right.trans (ball_subset_ball ha_lt.le)
    · exact Subset.rfl
  have huTail : weightedTailNorm s u₀ < ⊤ := by
    rw [one_dimensional_weightedTailNorm_eq_scalar s u₀]
    simpa [u₀, PiLp.single_eq_same] using hvTail
  have hraw := raw_forced_halfline_nonnegative_tests_to_signed_energyForm hs hlower hupper
    ha ha_lt k hk heven hkBounds v g hv hvL2 hvEnergy hvTail hg (by
      intro I φ hφ hE hpos hsup hpair hsource
      exact hweak φ hφ hE hpos hsup hpair hsource)
  have hEqPhysical (p : HsZero 1 s Dphys) :
      energyForm (fun _ : ℝ => K₀) 0 u₀ (Hs.toL2 s (p : Hs 1 s)) =
        ∫ x in Dphys, f₀ x * (Hs.toL2 s (p : Hs 1 s)) x := (hraw p).2
  have hIsubset : Ioo (0 : ℝ) a ⊆ Ioo 0 (2 * R) :=
    Ioo_subset_Ioo le_rfl ha_lt.le
  have hgA : MemLp g ⊤ (volume.restrict (Ioo (0 : ℝ) a)) :=
    hg.mono_measure (Measure.restrict_mono_set volume hIsubset)
  have hfA : MemLp (fun t : ℝ => (2 : ℝ)⁻¹ * g t) ⊤
      (volume.restrict (Ioo (0 : ℝ) a)) :=
    hgA.const_mul (2 : ℝ)⁻¹
  have hfD : MemLp f₀ ⊤ ((volume : Measure (Space 1)).restrict Dphys) := by
    apply (halfline_cap_source_norm a ⊤ f₀).1.mpr
    simpa [f₀, PiLp.single_eq_same] using hfA
  have hsource := natural_stationary_dilation_source_memLp_top s a ha Dphys hDphysMeas f₀ hfD
  have hU (x : Space 1) : u₀ (S x) = U x := congrArg v (hScoord x)
  have hG (x : Space 1) : a ^ (2 * s) * f₀ (S x) = G x := by
    change _ * (_ * g ((S x) 0)) = _
    rw [hScoord]
  have hsource' : MemLp G ⊤ (volume.restrict D) ∧
      (eLpNorm G ⊤ (volume.restrict D)).toReal = a ^ (2 * s) *
        (eLpNorm f₀ ⊤ (volume.restrict Dphys)).toReal := by
    change MemLp (fun x => a ^ (2 * s) * f₀ (S x)) ⊤ (volume.restrict (S ⁻¹' Dphys)) ∧
      (eLpNorm (fun x => a ^ (2 * s) * f₀ (S x)) ⊤ (volume.restrict (S ⁻¹' Dphys))).toReal =
        _ at hsource
    simpa only [hG, hpreD] using hsource
  have hSourceNormLe : (eLpNorm f₀ ⊤ (volume.restrict Dphys)).toReal ≤
      (eLpNorm g ⊤ (volume.restrict (Ioo 0 (2 * R)))).toReal := by
    rw [(halfline_cap_source_norm a ⊤ f₀).2]
    simp only [f₀, PiLp.single_eq_same]
    change (eLpNorm ((2 : ℝ)⁻¹ • g) ⊤ (volume.restrict (Ioo 0 a))).toReal ≤ _
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    have h := ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_measure g
      (Measure.restrict_mono_set volume hIsubset))
    linarith [ENNReal.toReal_nonneg (a := eLpNorm g ⊤ (volume.restrict (Ioo 0 a)))]
  let KR (x y : Space 1) := ENNReal.ofReal (a ^ (((1 : ℕ) : ℝ) + 2 * s)) * K₀ (S x) (S y)
  have hKR : KR = K := by
    funext x y
    simp only [KR, K₀, K, Nat.cast_one]
    rw [hScoord, hScoord]
  have hKunit : IsEllipticKernel s lower upper (fun _ : ℝ => KR) := by
    change IsEllipticKernel s lower upper (rescaleKernel (fun _ : ℝ => K₀) s 0 0 a ha O)
    exact IsEllipticKernel.rescale hK₀ 0 0 a ha O
  have ht := natural_stationary_dilation_kernel_translation_invariant s K₀
    (one_dimensional_displacement_kernel k hk heven hkBounds).2 a ha
  change ∀ x y z : Space 1, KR (x + z) (y + z) = KR x y at ht
  rw [hKR] at hKunit ht
  have hcoord := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ha.ne').comp
    one_dimensional_coordinate_measurePreserving.1.quasiMeasurePreserving
  have hUzero : U =ᵐ[volume.restrict {x : Space 1 | x 0 ≤ 0}] 0 := by
    have hz := hcoord.ae ((ae_restrict_iff' measurableSet_Iic).mp hvZero)
    apply (ae_restrict_iff' (measurableSet_le
      (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).measurable measurable_const)).mpr
    filter_upwards [hz] with x hx hxn
    exact hx (mul_nonpos_of_nonneg_of_nonpos ha.le hxn)
  have henergy := MemLocalEnergy.comp_spatialAffine s 1
    (B (2 * R)) (B (2 * R)) measurableSet_ball measurableSet_ball u₀ hBig 0 a ha O
  change MemLocalEnergy s (S ⁻¹' B (2 * R)) (S ⁻¹' B (2 * R))
    (fun x => 1 * u₀ (S x)) at henergy
  rw [hpreBuffer] at henergy
  refine ⟨hKunit, ht, hv.comp_quasiMeasurePreserving hcoord, ?_, hUzero, hsource'.1,
    hsource'.2.le.trans (mul_le_mul_of_nonneg_left hSourceNormLe (Real.rpow_nonneg ha.le _)), ?_⟩
  · simpa only [one_mul, hU] using henergy
  · have hscaled := rough_natural_stationary_dilation_forced_equation Nat.zero_lt_one hs
      hlower hupper K₀ hK₀ Dphys (B (2 * R)) hDphysOpen hDphysBounded isOpen_ball hclosure
      u₀ hu₀Meas huLocal huTail a ha f₀ hfD hEqPhysical
    change ∀ q : HsZero 1 s (S ⁻¹' Dphys),
      let w : Space 1 → ℝ := Hs.toL2 s (q : Hs 1 s)
      IntegrableOn (fun x => (a ^ (2 * s) * f₀ (S x)) * w x) (S ⁻¹' Dphys) ∧
        energyForm (fun _ : ℝ => KR) 0 (fun x => u₀ (S x)) w =
          ∫ x in S ⁻¹' Dphys, (a ^ (2 * s) * f₀ (S x)) * w x at hscaled
    rw [hpreD] at hscaled
    intro q
    simpa only [hKR, hU, hG] using (hscaled q).2

/-- The original full-cap weak identity implies the buffered identities used by
the physical-to-unit proof. Tests reaching the outer radius are not needed. -/
theorem raw_forced_halfline_physical_to_unit_data
    {s lower upper R : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (k : ℝ → ℝ≥0∞) (hk : Measurable k) (heven : ∀ t, k (-t) = k t)
    (hkBounds : ∀ t : ℝ, t ≠ 0 →
      ENNReal.ofReal (lower / |t| ^ (1 + 2 * s)) ≤ k t ∧
      k t ≤ ENNReal.ofReal (upper / |t| ^ (1 + 2 * s)))
    (v g : ℝ → ℝ) (hv : AEMeasurable v (volume : Measure ℝ))
    (hvL2 : MemLp v 2 (volume.restrict (Ioo (-(2 * R)) (2 * R))))
    (hvEnergy : (∫⁻ z in Ioo (-(2 * R)) (2 * R) ×ˢ Ioo (-(2 * R)) (2 * R),
      ENNReal.ofReal ((v z.1 - v z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤)
    (hvTail : (∫⁻ t : ℝ,
      ENNReal.ofReal (|v t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤)
    (hvZero : v =ᵐ[volume.restrict (Iic 0)] 0)
    (hg : MemLp g ⊤ (volume.restrict (Ioo 0 (2 * R))))
    (hweak :
      let I := Ioo (0 : ℝ) (2 * R)
      ∀ φ : ℝ → ℝ, MemLp φ 2 volume →
      (∫⁻ z : ℝ × ℝ, ENNReal.ofReal
        ((φ z.1 - φ z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ →
      (∀ x, 0 ≤ φ x) → (∀ x ∉ I, φ x = 0) →
      (∫ z : ℝ × ℝ in (Iᶜ ×ˢ Iᶜ)ᶜ,
        (v z.1 - v z.2) * (φ z.1 - φ z.2) * (k (z.1 - z.2)).toReal) =
        ∫ x in I, g x * φ x) :
    let a : ℝ := (3 / 2 : ℝ) * R
    let K (x y : Space 1) := ENNReal.ofReal (a ^ (1 + 2 * s)) * k (a * x 0 - a * y 0)
    let U (x : Space 1) := v (a * x 0)
    let G (x : Space 1) := a ^ (2 * s) * ((2 : ℝ)⁻¹ * g (a * x 0))
    let D := {x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1
    IsEllipticKernel s lower upper (fun _ : ℝ => K) ∧
      (∀ x y z, K (x + z) (y + z) = K x y) ∧ AEMeasurable U volume ∧
      MemLocalEnergy s (ball (0 : Space 1) (4 / 3)) (ball 0 (4 / 3)) U ∧
      U =ᵐ[volume.restrict {x : Space 1 | x 0 ≤ 0}] 0 ∧ MemLp G ⊤ (volume.restrict D) ∧
      (eLpNorm G ⊤ (volume.restrict D)).toReal ≤ a ^ (2 * s) *
        (eLpNorm g ⊤ (volume.restrict (Ioo 0 (2 * R)))).toReal ∧
      ∀ q : HsZero 1 s D,
        let w : Space 1 → ℝ := Hs.toL2 s (q : Hs 1 s)
        energyForm (fun _ : ℝ => K) 0 U w = ∫ x in D, G x * w x := by
  have hsubset : Ioo (0 : ℝ) ((3 / 2 : ℝ) * R) ⊆ Ioo 0 (2 * R) := by
    apply Ioo_subset_Ioo le_rfl
    nlinarith [hR]
  exact raw_forced_halfline_physical_to_unit_data_of_buffered_tests hs hR hlower hupper
    k hk heven hkBounds v g hv hvL2 hvEnergy hvTail hvZero hg (by
      intro I φ hφ hE hpos hsup hpair hsource
      exact hweak φ hφ hE hpos (fun x hxI => hsup x (fun hxJ => hxI (hsubset hxJ))))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
