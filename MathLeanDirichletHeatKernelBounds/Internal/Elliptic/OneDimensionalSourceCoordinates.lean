/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum

/-! Exact scalar Lebesgue coordinates for the one-dimensional citation. -/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal

private noncomputable def spaceOneCoordinate : Space 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private theorem spaceOneCoordinate_preserving : MeasurePreserving spaceOneCoordinate :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

private theorem spaceOneCoordinate_apply (x : Space 1) : spaceOneCoordinate x = x 0 := rfl

private theorem spaceOneCoordinate_symm_apply (t : ℝ) :
    spaceOneCoordinate.symm t = PiLp.single 2 (0 : Fin 1) t := by
  ext i
  have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
  subst i
  rw [PiLp.single_eq_same, ← spaceOneCoordinate_apply]
  exact spaceOneCoordinate.apply_symm_apply t

/-- The spatial norm on the one-dimensional carrier is the absolute value of its coordinate. -/
theorem one_dimensional_norm_eq_abs_coordinate (x : Space 1) : ‖x‖ = |x 0| := by
  have hx : PiLp.single 2 (0 : Fin 1) (x 0) = x := by
    ext i
    obtain rfl := Subsingleton.elim i (0 : Fin 1)
    simp
  calc
    ‖x‖ = ‖(PiLp.single 2 (0 : Fin 1) (x 0) : Space 1)‖ := congrArg norm hx.symm
    _ = |x 0| := by rw [PiLp.norm_single, Real.norm_eq_abs]

/-- The literal scalar coordinate and its inverse carry the project's volume
to real Lebesgue measure without any change of scale. -/
theorem one_dimensional_coordinate_measurePreserving :
    MeasurePreserving (fun x : Space 1 => x 0) ∧
      MeasurePreserving (fun t : ℝ => (PiLp.single 2 (0 : Fin 1) t : Space 1)) := by
  constructor
  · simpa only [← spaceOneCoordinate_apply] using spaceOneCoordinate_preserving
  · have hMap : (fun t : ℝ => spaceOneCoordinate.symm t) =
          (fun t : ℝ => (PiLp.single 2 (0 : Fin 1) t : Space 1)) := by
        funext t
        exact spaceOneCoordinate_symm_apply t
    rw [← hMap]
    exact spaceOneCoordinate_preserving.symm

private theorem spaceOneCoordinate_symm_ball (t R : ℝ) :
    spaceOneCoordinate.symm t ∈ ball (0 : Space 1) R ↔ t ∈ Ioo (-R) R := by
  rw [mem_ball, dist_zero_right, spaceOneCoordinate_symm_apply, PiLp.norm_single,
    Real.norm_eq_abs, abs_lt, mem_Ioo]

/-- The actual weighted tail in dimension one has the cited scalar weight. -/
theorem one_dimensional_weightedTailNorm_eq_scalar (s : ℝ) (u : Space 1 → ℝ) :
    weightedTailNorm s u =
      ∫⁻ t : ℝ, ENNReal.ofReal
        (|u (PiLp.single 2 (0 : Fin 1) t)| / (1 + |t|) ^ (1 + 2 * s)) := by
  unfold weightedTailNorm
  rw [← spaceOneCoordinate_preserving.symm.lintegral_comp_emb
    spaceOneCoordinate.symm.measurableEmbedding]
  apply lintegral_congr
  intro t
  simp only [spaceOneCoordinate_symm_apply, PiLp.norm_single, Real.norm_eq_abs, Nat.cast_one]

/-- The original energy pairing, including its factor of one half, transports
to the scalar coordinates with the actual pulled-back kernel. -/
theorem one_dimensional_energyForm_eq_scalar
    (K : Kernel 1) (t : ℝ) (u v : Space 1 → ℝ) :
    energyForm K t u v =
      (1 / 2) * ∫ x : ℝ, ∫ y : ℝ,
        let X : Space 1 := PiLp.single 2 (0 : Fin 1) x
        let Y : Space 1 := PiLp.single 2 (0 : Fin 1) y
        (u X - u Y) * (v X - v Y) * (K t X Y).toReal := by
  let f (x y : Space 1) := (u x - u y) * (v x - v y) * (K t x y).toReal
  change (1 / 2 : ℝ) * (∫ x, ∫ y, f x y) =
    (1 / 2 : ℝ) * (∫ x : ℝ, ∫ y : ℝ,
      f (PiLp.single 2 (0 : Fin 1) x) (PiLp.single 2 (0 : Fin 1) y))
  congr 1
  calc
    (∫ x, ∫ y, f x y) = ∫ x : ℝ, ∫ y, f (spaceOneCoordinate.symm x) y :=
      (spaceOneCoordinate_preserving.symm.integral_comp' (fun x => ∫ y, f x y)).symm
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      change (∫ y, f (spaceOneCoordinate.symm x) y) =
        ∫ y : ℝ, f (PiLp.single 2 (0 : Fin 1) x) (PiLp.single 2 (0 : Fin 1) y)
      rw [← spaceOneCoordinate_preserving.symm.integral_comp' (f (spaceOneCoordinate.symm x))]
      simp only [spaceOneCoordinate_symm_apply]

/-- The same volume and the same coordinate norm give the scalar regional
fractional energy on the interval corresponding to the centered ball. -/
theorem one_dimensional_regional_fractionalEnergy_eq_scalar
    (s R : ℝ) (u : Space 1 → ℝ) :
    fractionalEnergy s (ball (0 : Space 1) R) (ball 0 R) u =
      ∫⁻ z in Ioo (-R) R ×ˢ Ioo (-R) R,
        let X : Space 1 := PiLp.single 2 (0 : Fin 1) z.1
        let Y : Space 1 := PiLp.single 2 (0 : Fin 1) z.2
        ENNReal.ofReal ((u X - u Y) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s)) := by
  let B := ball (0 : Space 1) R
  let J := Ioo (-R) R
  let F (z : Space 1 × Space 1) :=
    ENNReal.ofReal ((u z.1 - u z.2) ^ 2 / ‖z.1 - z.2‖ ^ ((1 : ℝ) + 2 * s))
  let G (z : ℝ × ℝ) :=
    ENNReal.ofReal ((u (PiLp.single 2 (0 : Fin 1) z.1) -
      u (PiLp.single 2 (0 : Fin 1) z.2)) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))
  simp only [fractionalEnergy, Nat.cast_one]
  change (∫⁻ z in (B ×ˢ B) \ (Bᶜ ×ˢ Bᶜ), F z) = ∫⁻ z in J ×ˢ J, G z
  have hRegion : (B ×ˢ B) \ (Bᶜ ×ˢ Bᶜ) = B ×ˢ B := by
    ext z
    constructor
    · exact And.left
    · intro hz
      exact ⟨hz, fun h => h.1 hz.1⟩
  let e := spaceOneCoordinate.symm.prodCongr spaceOneCoordinate.symm
  have he : MeasurePreserving e :=
    spaceOneCoordinate_preserving.symm.prod spaceOneCoordinate_preserving.symm
  have hB : MeasurableSet B := measurableSet_ball
  have hJ : MeasurableSet J := measurableSet_Ioo
  rw [hRegion, ← lintegral_indicator (hB.prod hB), ← lintegral_indicator (hJ.prod hJ)]
  rw [← he.lintegral_comp_emb e.measurableEmbedding]
  apply lintegral_congr
  intro z
  have hMem : e z ∈ B ×ˢ B ↔ z ∈ J ×ˢ J :=
    and_congr (spaceOneCoordinate_symm_ball z.1 R) (spaceOneCoordinate_symm_ball z.2 R)
  by_cases hz : z ∈ J ×ˢ J
  · rw [Set.indicator_of_mem (hMem.mpr hz), Set.indicator_of_mem hz]
    change F (spaceOneCoordinate.symm z.1, spaceOneCoordinate.symm z.2) = G z
    simp only [F, G, spaceOneCoordinate_symm_apply, ← PiLp.single_sub, PiLp.norm_single,
      Real.norm_eq_abs]
  · rw [Set.indicator_of_notMem (fun h => hz (hMem.mp h)), Set.indicator_of_notMem hz]

/-- The natural local energy carrier in dimension one is the finite scalar
regional energy and the scalar (L²) condition on the corresponding interval. -/
theorem one_dimensional_memLocalEnergy_iff_scalar
    (s R : ℝ) (u : Space 1 → ℝ) :
    MemLocalEnergy s (ball (0 : Space 1) R) (ball 0 R) u ↔
      MemLp (fun t : ℝ => u (PiLp.single 2 (0 : Fin 1) t)) 2
        (volume.restrict (Ioo (-R) R)) ∧
      (∫⁻ z in Ioo (-R) R ×ˢ Ioo (-R) R,
        let X : Space 1 := PiLp.single 2 (0 : Fin 1) z.1
        let Y : Space 1 := PiLp.single 2 (0 : Fin 1) z.2
        ENNReal.ofReal ((u X - u Y) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ := by
  let B := ball (0 : Space 1) R
  let J := Ioo (-R) R
  have hPre : spaceOneCoordinate ⁻¹' J = B := by
    ext x
    change spaceOneCoordinate x ∈ Ioo (-R) R ↔ x ∈ ball (0 : Space 1) R
    exact ((spaceOneCoordinate_symm_ball (spaceOneCoordinate x) R).symm.trans
      (by rw [spaceOneCoordinate.symm_apply_apply]))
  have hInvPre : spaceOneCoordinate.symm ⁻¹' B = J := by
    ext t
    exact spaceOneCoordinate_symm_ball t R
  have hMP : MeasurePreserving spaceOneCoordinate (volume.restrict B) (volume.restrict J) := by
    rw [← hPre]
    exact spaceOneCoordinate_preserving.restrict_preimage_emb
      spaceOneCoordinate.measurableEmbedding J
  have hMPInv : MeasurePreserving spaceOneCoordinate.symm (volume.restrict J) (volume.restrict
    B) := by
    rw [← hInvPre]
    exact spaceOneCoordinate_preserving.symm.restrict_preimage_emb
      spaceOneCoordinate.symm.measurableEmbedding B
  have hLp : MemLp u 2 (volume.restrict B) ↔
      MemLp (fun t : ℝ => u (PiLp.single 2 (0 : Fin 1) t)) 2 (volume.restrict J) := by
    constructor
    · intro hu
      have hComp := hu.comp_measurePreserving hMPInv
      change MemLp (fun t : ℝ => u (spaceOneCoordinate.symm t)) 2 (volume.restrict J) at hComp
      simpa only [spaceOneCoordinate_symm_apply] using hComp
    · intro hu
      have hu' : MemLp (fun t : ℝ => u (spaceOneCoordinate.symm t)) 2 (volume.restrict J) := by
        simpa only [spaceOneCoordinate_symm_apply] using hu
      have hComp := hu'.comp_measurePreserving hMP
      change MemLp (fun x : Space 1 => u (spaceOneCoordinate.symm (spaceOneCoordinate x))) 2
        (volume.restrict B) at hComp
      simpa only [spaceOneCoordinate.symm_apply_apply] using hComp
  rw [MemLocalEnergy, one_dimensional_regional_fractionalEnergy_eq_scalar]
  constructor
  · intro h
    exact ⟨hLp.mp h.2.1, h.2.2⟩
  · rintro ⟨hv, hEnergy⟩
    have hvB := hLp.mpr hv
    exact ⟨hvB.aestronglyMeasurable.aemeasurable, hvB, hEnergy⟩


private theorem spaceOneCoordinate_prod_apply (z : ℝ × ℝ) :
    (spaceOneCoordinate.symm.prodCongr spaceOneCoordinate.symm) z =
      (spaceOneCoordinate.symm z.1, spaceOneCoordinate.symm z.2) := rfl

/-- Global scalar Sobolev membership uses ordinary Lebesgue measure in both
variables and the same one-dimensional Gagliardo difference quotient. -/
theorem one_dimensional_memHs_iff_scalar (s : ℝ) (u : Space 1 → ℝ) :
    MemHs s u ↔
      MemLp (fun t : ℝ => u (PiLp.single 2 (0 : Fin 1) t)) 2 volume ∧
        (∫⁻ z : ℝ × ℝ, ENNReal.ofReal
          ((u (PiLp.single 2 (0 : Fin 1) z.1) - u (PiLp.single 2 (0 : Fin 1) z.2)) ^ 2 /
            |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ := by
  let e := spaceOneCoordinate.symm
  have hLp : MemLp u 2 volume ↔ MemLp (u ∘ e) 2 volume := by
    calc
      _ ↔ MemLp u 2 (volume.map e) := by rw [spaceOneCoordinate_preserving.symm.map_eq]
      _ ↔ _ := e.measurableEmbedding.memLp_map_measure_iff
  let E := e.prodCongr e
  have hE : MeasurePreserving E := spaceOneCoordinate_preserving.symm.prod
    spaceOneCoordinate_preserving.symm
  let F (z : Space 1 × Space 1) :=
    ENNReal.ofReal ((u z.1 - u z.2) ^ 2 / ‖z.1 - z.2‖ ^ (1 + 2 * s))
  have henergy : fractionalEnergy s univ univ u = ∫⁻ z : ℝ × ℝ, F (E z) := by
    calc
      _ = ∫⁻ z, F z := by simp [fractionalEnergy, F]
      _ = _ := (hE.lintegral_comp_emb E.measurableEmbedding F).symm
  rw [MemHs, hLp, henergy]
  simp only [E, e, F, spaceOneCoordinate_prod_apply, Function.comp_def,
    spaceOneCoordinate_symm_apply, ← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs]

/-- The scalar displacement kernel gives a translation-invariant elliptic spatial
kernel on the project's one-dimensional Euclidean carrier. -/
theorem one_dimensional_displacement_kernel {s lower upper : ℝ} (k : ℝ → ℝ≥0∞)
    (hk : Measurable k) (heven : ∀ t, k (-t) = k t)
    (hb : ∀ t : ℝ, t ≠ 0 →
      ENNReal.ofReal (lower / |t| ^ (1 + 2 * s)) ≤ k t ∧
      k t ≤ ENNReal.ofReal (upper / |t| ^ (1 + 2 * s))) :
    let K₀ (x y : Space 1) := k (x 0 - y 0)
    IsEllipticKernel s lower upper (fun _ : ℝ => K₀) ∧
      ∀ x y a : Space 1, K₀ (x + a) (y + a) = K₀ x y := by
  intro K₀
  have hc : Measurable (fun x : Space 1 => x 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).measurable
  refine ⟨⟨hk.comp ((hc.comp (measurable_fst.comp measurable_snd)).sub
    (hc.comp (measurable_snd.comp measurable_snd))), ?_, ?_⟩, ?_⟩
  · intro _ x y
    change k (x 0 - y 0) = k (y 0 - x 0)
    rw [← neg_sub (y 0) (x 0), heven]
  · intro _ x y hxy
    have hinj : x 0 ≠ y 0 := fun h => hxy (spaceOneCoordinate.injective h)
    have heq (z : Space 1) : PiLp.single 2 (0 : Fin 1) (z 0) = z := by
      rw [← spaceOneCoordinate_symm_apply, ← spaceOneCoordinate_apply]
      exact spaceOneCoordinate.symm_apply_apply z
    have hn : ‖x - y‖ = |x 0 - y 0| := by
      calc
        ‖x - y‖ = ‖(PiLp.single 2 (0 : Fin 1) (x 0 - y 0) : Space 1)‖ := by
          rw [PiLp.single_sub, heq, heq]
        _ = _ := by rw [PiLp.norm_single, Real.norm_eq_abs]
    simpa only [K₀, hn, Nat.cast_one] using hb (x 0 - y 0) (sub_ne_zero.mpr hinj)
  · intro x y a
    change k ((x 0 + a 0) - (y 0 + a 0)) = k (x 0 - y 0)
    rw [add_sub_add_right_eq_sub]

/-- The scalar pairing over the interaction region uses whole-space Sobolev representatives and
the full double integral, without a factor of one half. -/
theorem one_dimensional_supported_energyForm_eq_scalar {s lower upper : ℝ}
    (K : Kernel 1) (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (t : ℝ)
    (u w : Space 1 → ℝ) (hu : MemHs s u) (hw : MemHs s w)
    (D : Set ℝ) (hD : MeasurableSet D)
    (hz : ∀ x ∉ D, w (PiLp.single 2 (0 : Fin 1) x) = 0) :
    2 * energyForm K t u w = ∫ z : ℝ × ℝ in (Dᶜ ×ˢ Dᶜ)ᶜ,
      let X : Space 1 := PiLp.single 2 (0 : Fin 1) z.1
      let Y : Space 1 := PiLp.single 2 (0 : Fin 1) z.2
      (u X - u Y) * (w X - w Y) * (K t X Y).toReal := by
  let E := spaceOneCoordinate.symm.prodCongr spaceOneCoordinate.symm
  have hE : MeasurePreserving E := spaceOneCoordinate_preserving.symm.prod
    spaceOneCoordinate_preserving.symm
  let F (z : ℝ × ℝ) := energyIntegrand K t u w (E z)
  have hcomp : (∫ z : Space 1 × Space 1, energyIntegrand K t u w z) = ∫ z, F z :=
    (hE.integral_comp E.measurableEmbedding (energyIntegrand K t u w)).symm
  rw [energyForm_eq_productIntegral (by decide) hK hlower hupper t u w hu hw,
    ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, hcomp]
  have hcut : (Dᶜ ×ˢ Dᶜ)ᶜ.indicator F = F := by
    funext z
    by_cases h : z ∈ Dᶜ ×ˢ Dᶜ
    · rw [indicator_of_notMem (by simpa only [mem_compl_iff, not_not] using h)]
      simp only [F, E, spaceOneCoordinate_prod_apply, energyIntegrand,
        spaceOneCoordinate_symm_apply, hz _ h.1, hz _ h.2, sub_self, mul_zero, zero_mul]
    · exact indicator_of_mem h _
  calc
    _ = ∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, F z := by
      rw [← integral_indicator (hD.compl.prod hD.compl).compl, hcut]
    _ = _ := by simp only [F, E, spaceOneCoordinate_prod_apply, energyIntegrand,
      spaceOneCoordinate_symm_apply]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
