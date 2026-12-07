/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.TangentKernelFiberPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DistanceIntegrals
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainClosing
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Conditional weak normal-profile reduction. Actual ambient pair
integrability is transported and then used to derive actual one-dimensional
pair integrability. No PDE or local-energy-to-integrability adapter is included. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace

private def normalPairing_scalarLine : ℝ ≃ₗᵢ[ℝ] Space 1 := by
  classical
  let e : Space 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  refine { toLinearEquiv := e.symm.toLinearEquiv, norm_map' := ?_ }
  intro t
  have heval : (e.symm t) 0 = t := e.apply_symm_apply t
  have hsingle : e.symm t = PiLp.single 2 (0 : Fin 1) t := by
    ext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    simpa only [PiLp.single_eq_same] using heval
  change ‖e.symm t‖ = ‖t‖
  rw [hsingle, PiLp.norm_single]

private theorem normalPairing_scalarLine_apply (t : ℝ) :
    normalPairing_scalarLine t = PiLp.single 2 (0 : Fin 1) t := by
  classical
  ext i
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  rw [PiLp.single_eq_same]
  exact (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).apply_symm_apply t

private theorem normalPairing_scalarLine_coord (t : ℝ) :
    (normalPairing_scalarLine t) 0 = t := by
  rw [normalPairing_scalarLine_apply, PiLp.single_eq_same]

/-- The literal coordinate permutation ((t,u),(z,w)) ↦ ((z,t),(w,u)). -/
private def normalPairing_fiberShuffle (T : Type*) [MeasurableSpace T] :
    (ℝ × ℝ) × (T × T) ≃ᵐ (T × ℝ) × (T × ℝ) :=
  let e1 : (ℝ × ℝ) × (T × T) ≃ᵐ ℝ × (ℝ × (T × T)) := MeasurableEquiv.prodAssoc
  let e2 : ℝ × (ℝ × (T × T)) ≃ᵐ ℝ × ((ℝ × T) × T) :=
    (MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodAssoc.symm
  let e3 : ℝ × ((ℝ × T) × T) ≃ᵐ ℝ × ((T × ℝ) × T) :=
    (MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl T))
  let e4 : ℝ × ((T × ℝ) × T) ≃ᵐ ℝ × (T × (ℝ × T)) :=
    (MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodAssoc
  let e5 : ℝ × (T × (ℝ × T)) ≃ᵐ (ℝ × T) × (ℝ × T) := MeasurableEquiv.prodAssoc.symm
  let e6 : (ℝ × T) × (ℝ × T) ≃ᵐ (T × ℝ) × (T × ℝ) :=
    MeasurableEquiv.prodComm.prodCongr MeasurableEquiv.prodComm
  e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))

private theorem normalPairing_fiberShuffle_apply (T : Type*) [MeasurableSpace T]
    (q : (ℝ × ℝ) × (T × T)) :
    normalPairing_fiberShuffle T q = ((q.2.1, q.1.1), (q.2.2, q.1.2)) := rfl

private theorem normalPairing_fiberShuffle_measurePreserving {d : ℕ} (ν : Space d) :
    MeasurePreserving (normalPairing_fiberShuffle (TangentPlane ν))
      (((volume : Measure ℝ).prod volume).prod
        ((volume : Measure (TangentPlane ν)).prod volume))
      (((volume : Measure (TangentPlane ν)).prod (volume : Measure ℝ)).prod
        ((volume : Measure (TangentPlane ν)).prod (volume : Measure ℝ))) := by
  let μ : Measure (TangentPlane ν) := volume
  let ρ : Measure ℝ := volume
  have h1 := measurePreserving_prodAssoc ρ ρ (μ.prod μ)
  have h2 := (MeasurePreserving.id ρ).prod
    (MeasurePreserving.symm
      (MeasurableEquiv.prodAssoc : (ℝ × TangentPlane ν) × TangentPlane ν ≃ᵐ
        ℝ × (TangentPlane ν × TangentPlane ν))
      (measurePreserving_prodAssoc ρ μ μ))
  have h3 := (MeasurePreserving.id ρ).prod
    ((Measure.measurePreserving_swap (μ := ρ) (ν := μ)).prod (MeasurePreserving.id μ))
  have h4 := (MeasurePreserving.id ρ).prod (measurePreserving_prodAssoc μ ρ μ)
  have h5 := MeasurePreserving.symm
    (MeasurableEquiv.prodAssoc : (ℝ × TangentPlane ν) × (ℝ × TangentPlane ν) ≃ᵐ
      ℝ × (TangentPlane ν × (ℝ × TangentPlane ν)))
    (measurePreserving_prodAssoc ρ μ (ρ.prod μ))
  have h6 := (Measure.measurePreserving_swap (μ := ρ) (ν := μ)).prod
    (Measure.measurePreserving_swap (μ := ρ) (ν := μ))
  convert h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1)))) using 1
  funext q
  rw [normalPairing_fiberShuffle_apply]
  rfl

/-- An actual integrable ambient pairing for a literal normal profile reduces
to the actual integrable one-dimensional pairing for the signed marginal.
The equality is between the project's forms, each with its own factor 1/2. -/
theorem normal_profile_energy_pairing_reduction_of_integrable
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (ν : Space d) (hν : ‖ν‖ = 1)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (htrans : ∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y)
    (b : Space 1 → ℝ) (φ : Space d → ℝ)
    (hφ : Continuous φ) (hcompact : HasCompactSupport φ) :
    let B : Space d → ℝ := fun x => b (PiLp.single 2 (0 : Fin 1) (inner ℝ x ν))
    let Phi : Space 1 → ℝ := fun x =>
      ∫ z : TangentPlane ν, φ ((z : Space d) + (x 0) • ν)
    let K1 : Space 1 → Space 1 → ℝ≥0∞ := fun x y =>
      ∫⁻ z : TangentPlane ν, K0 0 ((z : Space d) + (y 0 - x 0) • ν)
    Integrable (energyIntegrand (fun _ : ℝ => K0) 0 B φ)
        (volume : Measure (Space d × Space d)) →
      Integrable (energyIntegrand (fun _ : ℝ => K1) 0 b Phi)
          (volume : Measure (Space 1 × Space 1)) ∧
        energyForm (fun _ : ℝ => K0) 0 B φ = energyForm (fun _ : ℝ => K1) 0 b Phi := by
  classical
  dsimp only
  let B : Space d → ℝ := fun x => b (PiLp.single 2 (0 : Fin 1) (inner ℝ x ν))
  let Phi : Space 1 → ℝ := fun x =>
    ∫ z : TangentPlane ν, φ ((z : Space d) + (x 0) • ν)
  let K1 : Space 1 → Space 1 → ℝ≥0∞ := fun x y =>
    ∫⁻ z : TangentPlane ν, K0 0 ((z : Space d) + (y 0 - x 0) • ν)
  let F : Space d × Space d → ℝ := energyIntegrand (fun _ : ℝ => K0) 0 B φ
  let F1 : Space 1 × Space 1 → ℝ := energyIntegrand (fun _ : ℝ => K1) 0 b Phi
  intro hF
  change Integrable F1 (volume : Measure (Space 1 × Space 1)) ∧
    energyForm (fun _ : ℝ => K0) 0 B φ = energyForm (fun _ : ℝ => K1) 0 b Phi
  let T : Type := TangentPlane ν
  let P : Type := T × ℝ
  let Q : Type := (ℝ × ℝ) × (T × T)
  let μ : Measure T := volume
  let ρ : Measure ℝ := volume
  let μP : Measure P := μ.prod ρ
  let e : P ≃ᵐ Space d := (MeasurableEquiv.toLp 2 P).trans
    (tangentNormalIsometry ν hν).toMeasurableEquiv
  have he (p : P) : e p = tangentNormalMap ν p := tangentNormalIsometry_apply ν hν p
  have heMP : MeasurePreserving e μP (volume : Measure (Space d)) := by
    have h := (tangentNormalIsometry ν hν).measurePreserving.comp
      (WithLp.volume_preserving_toLp T ℝ)
    simpa only [e, MeasurableEquiv.coe_trans, LinearIsometryEquiv.coe_toMeasurableEquiv,
      MeasurableEquiv.coe_toLp, Function.comp_def, μP, μ, ρ, Measure.volume_eq_prod] using h
  let epair : P × P ≃ᵐ Space d × Space d := e.prodCongr e
  have hepairMP : MeasurePreserving epair (μP.prod μP) (volume : Measure (Space d × Space d)) := by
    rw [space_pair_volume_eq_prod]
    exact heMP.prod heMP
  let J : P × P → ℝ := F ∘ epair
  have hJ : Integrable J (μP.prod μP) := hepairMP.integrable_comp_of_integrable hF
  let S : Q ≃ᵐ P × P := normalPairing_fiberShuffle T
  have hSMP : MeasurePreserving S ((ρ.prod ρ).prod (μ.prod μ)) (μP.prod μP) :=
    normalPairing_fiberShuffle_measurePreserving ν
  let G : Q → ℝ := J ∘ S
  have hG : Integrable G ((ρ.prod ρ).prod (μ.prod μ)) := hSMP.integrable_comp_of_integrable hJ
  let g : ℝ → Space 1 := normalPairing_scalarLine
  have hgcoord (t : ℝ) : (g t) 0 = t := normalPairing_scalarLine_coord t
  have hBcoord (p : P) : B (e p) = b (g p.2) := by
    rw [he p]
    change b (PiLp.single 2 (0 : Fin 1) (inner ℝ (tangentNormalMap ν p) ν)) = b (g p.2)
    rw [tangentNormalMap_inner_normal ν hν p]
    exact congrArg b (normalPairing_scalarLine_apply p.2).symm
  have hGfiber (t u : ℝ) (p : T × T) : G ((t, u), p) =
      (b (g t) - b (g u)) *
        ((φ ((p.1 : Space d) + t • ν) - φ ((p.2 : Space d) + u • ν)) *
          (K0 ((p.1 : Space d) + t • ν) ((p.2 : Space d) + u • ν)).toReal) := by
    change (B (e (p.1, t)) - B (e (p.2, u))) *
      (φ (e (p.1, t)) - φ (e (p.2, u))) * (K0 (e (p.1, t)) (e (p.2, u))).toReal = _
    rw [hBcoord (p.1, t), hBcoord (p.2, u), he (p.1, t), he (p.2, u)]
    simp only [tangentNormalMap_apply]
    exact mul_assoc _ _ _
  have hfiber (t u : ℝ) :
      Integrable (fun p : T × T => G ((t, u), p)) (μ.prod μ) ∧
        (∫ p : T × T, G ((t, u), p) ∂(μ.prod μ)) = F1 (g t, g u) := by
    by_cases htu : t = u
    · subst u
      have hzero (p : T × T) : G ((t, t), p) = 0 := by
        rw [hGfiber]
        simp only [sub_self, zero_mul]
      constructor
      · simp only [hzero, Integrable]
        exact ⟨aestronglyMeasurable_const, by simp [hasFiniteIntegral_iff_eNorm]⟩
      · simp only [hzero, integral_zero, F1, energyIntegrand, sub_self, zero_mul]
    · have h := tangent_kernel_fiber_pairing hd hs hlower hupper K0 hK htrans ν hν φ hφ hcompact t
        u htu
      have hrawInt : Integrable (fun p : T × T =>
          (φ ((p.1 : Space d) + t • ν) - φ ((p.2 : Space d) + u • ν)) *
            (K0 ((p.1 : Space d) + t • ν) ((p.2 : Space d) + u • ν)).toReal) (μ.prod μ) := by
        have h' := h.1
        rw [Measure.volume_eq_prod] at h'
        exact h'
      have hrawIntegral : (∫ p : T × T,
          (φ ((p.1 : Space d) + t • ν) - φ ((p.2 : Space d) + u • ν)) *
            (K0 ((p.1 : Space d) + t • ν) ((p.2 : Space d) + u • ν)).toReal ∂(μ.prod μ)) =
          ((∫ z : T, φ ((z : Space d) + t • ν)) -
            (∫ z : T, φ ((z : Space d) + u • ν))) *
              (∫⁻ z : T, K0 0 ((z : Space d) + (u - t) • ν)).toReal := by
        have h' := h.2
        rw [Measure.volume_eq_prod] at h'
        exact h'
      constructor
      · simpa only [hGfiber] using hrawInt.const_mul (b (g t) - b (g u))
      · calc
          _ = (b (g t) - b (g u)) * (∫ p : T × T,
              (φ ((p.1 : Space d) + t • ν) - φ ((p.2 : Space d) + u • ν)) *
                (K0 ((p.1 : Space d) + t • ν) ((p.2 : Space d) + u • ν)).toReal ∂(μ.prod μ)) := by
            simp_rw [hGfiber]
            exact integral_const_mul _ _
          _ = F1 (g t, g u) := by
            rw [hrawIntegral]
            simp only [F1, energyIntegrand, Phi, K1, hgcoord]
            exact (mul_assoc _ _ _).symm
  have hnormalInt : Integrable (fun q : ℝ × ℝ => F1 (g q.1, g q.2)) (ρ.prod ρ) :=
    hG.integral_prod_left.congr (Eventually.of_forall fun q => (hfiber q.1 q.2).2)
  have hnormalIntegral : (∫ q : Q, G q ∂((ρ.prod ρ).prod (μ.prod μ))) =
      ∫ q : ℝ × ℝ, F1 (g q.1, g q.2) ∂(ρ.prod ρ) := by
    rw [integral_prod G hG]
    exact integral_congr_ae (Eventually.of_forall fun q => (hfiber q.1 q.2).2)
  let ge : ℝ ≃ᵐ Space 1 := normalPairing_scalarLine.toMeasurableEquiv
  let gp : ℝ × ℝ ≃ᵐ Space 1 × Space 1 := ge.prodCongr ge
  have hgMP : MeasurePreserving ge ρ (volume : Measure (Space 1)) :=
    normalPairing_scalarLine.measurePreserving
  have hgpMP : MeasurePreserving gp (ρ.prod ρ) (volume : Measure (Space 1 × Space 1)) := by
    rw [space_pair_volume_eq_prod]
    exact hgMP.prod hgMP
  have hF1 : Integrable F1 (volume : Measure (Space 1 × Space 1)) :=
    (hgpMP.integrable_comp_emb gp.measurableEmbedding).mp hnormalInt
  have hpairIntegral : (∫ q : Space d × Space d, F q) = ∫ q : Space 1 × Space 1, F1 q := by
    calc
      _ = ∫ q : P × P, J q ∂(μP.prod μP) := (hepairMP.integral_comp' F).symm
      _ = ∫ q : Q, G q ∂((ρ.prod ρ).prod (μ.prod μ)) := (hSMP.integral_comp' J).symm
      _ = ∫ q : ℝ × ℝ, F1 (g q.1, g q.2) ∂(ρ.prod ρ) := hnormalIntegral
      _ = ∫ q : Space 1 × Space 1, F1 q := hgpMP.integral_comp' F1
  have hformAmbient : energyForm (fun _ : ℝ => K0) 0 B φ =
      (1 / 2 : ℝ) * ∫ q : Space d × Space d, F q := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated F hF]
    rfl
  have hformLine : energyForm (fun _ : ℝ => K1) 0 b Phi =
      (1 / 2 : ℝ) * ∫ q : Space 1 × Space 1, F1 q := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated F1 hF1]
    rfl
  refine ⟨hF1, ?_⟩
  rw [hformAmbient, hformLine, hpairIntegral]

end MathLeanDirichletHeatKernelBounds.Internal
