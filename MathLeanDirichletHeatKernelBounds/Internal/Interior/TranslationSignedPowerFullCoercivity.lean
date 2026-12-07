/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.TranslationSignedPowerGlobalEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.TranslationSignedPowerExteriorPairing
import MathLeanDirichletHeatKernelBounds.Internal.Interior.SignedPowerCommutatorMass
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Full-space spatial coercivity of the translated signed-power test, combining the regional
estimate with the exterior pairing and cutoff commutator. See Step 2 in `Byun2023-main.tex`, lines
1312–1340. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology

private theorem full_coercivity_cutoff_zero_of_not_mem_N {d : ℕ}
    (x : Space d) (hx : x ∉ ball (0 : Space d) (1 / 2)) :
    ballCutoff 0 (1 / 4) (by norm_num) x = 0 := by
  by_contra hne
  have hsupp : x ∈ Function.support (ballCutoff 0 (1 / 4) (by norm_num)) := hne
  rw [ballCutoff_support] at hsupp
  exact hx (ball_subset_ball (by norm_num : 3 * ((1 : ℝ) / 4) / 4 ≤ 1 / 2) hsupp)

private theorem signed_power_cutoff_value_sq (p a : ℝ) (hp : 2 ≤ p) :
    (|a| ^ ((p - 1) / 2) * a) ^ 2 = |a| ^ (p + 1) := by
  have hexp : (p - 1) / 2 * (2 : ℝ) = p - 1 := by ring
  have hpow : (|a| ^ ((p - 1) / 2)) ^ 2 = |a| ^ (p - 1) := by
    simpa only [Nat.cast_ofNat, hexp] using
      (Real.rpow_mul_natCast (abs_nonneg a) ((p - 1) / 2) 2).symm
  calc
    (|a| ^ ((p - 1) / 2) * a) ^ 2 =
        (|a| ^ ((p - 1) / 2)) ^ 2 * a ^ 2 := by ring
    _ = |a| ^ (p - 1) * |a| ^ 2 := by rw [hpow, ← sq_abs a]
    _ = |a| ^ (p - 1) * |a| ^ (2 : ℝ) := by rw [Real.rpow_two]
    _ = |a| ^ ((p - 1) + 2) :=
      (Real.rpow_add' (abs_nonneg a) (by linarith : (p - 1) + 2 ≠ 0)).symm
    _ = |a| ^ (p + 1) := by congr 1; ring

private theorem signed_power_succ_le_two_mul (p a : ℝ) (hp : 2 ≤ p)
    (ha : |a| ≤ 2) : |a| ^ (p + 1) ≤ 2 * |a| ^ p := by
  calc
    |a| ^ (p + 1) = |a| ^ p * |a| ^ (1 : ℝ) :=
      Real.rpow_add' (abs_nonneg a) (by linarith : p + 1 ≠ 0)
    _ = |a| ^ p * |a| := by rw [Real.rpow_one]
    _ ≤ |a| ^ p * 2 :=
      mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg (abs_nonneg a) _)
    _ = 2 * |a| ^ p := mul_comm _ _

private theorem signed_power_full_coercivity_real_algebra
    (p lambda Cmass Ctail radial tail mass energy regional pairing
      form commutator exteriorMass : ℝ)
    (hp : 2 ≤ p) (hlambda : 0 < lambda)
    (hCmass : 0 ≤ Cmass) (hCtail : 0 < Ctail)
    (hradial : 0 ≤ radial) (htail : 0 ≤ tail) (hmass : 0 ≤ mass)
    (hglobal : energy ≤ lambda⁻¹ * regional + 4 * radial * mass)
    (hcoerc : (1 / (4 * (p + 1))) * regional ≤ pairing + 16 * commutator)
    (hext : (1 / 2 : ℝ) * pairing - Ctail * tail * exteriorMass ≤ form)
    (hcomm : commutator ≤ Cmass * mass) (hextMass : exteriorMass ≤ mass) :
    lambda / (8 * (p + 1)) * energy -
      (1 + 2 * lambda * radial + 8 * Cmass + Ctail) * (1 + tail) * mass ≤ form := by
  let c : ℝ := 1 / (4 * (p + 1))
  let C : ℝ := 1 + 2 * lambda * radial + 8 * Cmass + Ctail
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by
    dsimp [c]
    apply (div_le_one (by positivity : 0 < 4 * (p + 1))).2
    linarith only [hp]
  have hcoerc' : c * regional ≤ pairing + 16 * commutator := hcoerc
  have hcoeff : lambda / (8 * (p + 1)) = c * lambda / 2 := by
    dsimp [c]
    field_simp [show p + 1 ≠ 0 by linarith only [hp]]; ring
  clear_value c
  have hscaled : lambda * energy ≤ regional + 4 * lambda * radial * mass := by
    have hh := mul_le_mul_of_nonneg_left hglobal hlambda.le
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hlambda.ne', one_mul] at hh
    nlinarith only [hh]
  have hscaledc := mul_le_mul_of_nonneg_left hscaled hc0
  have hscaledHalf := mul_le_mul_of_nonneg_left hscaledc (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hhalf := mul_le_mul_of_nonneg_left hcoerc' (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hraw : c * lambda / 2 * energy - 2 * c * lambda * radial * mass -
      8 * commutator - Ctail * tail * exteriorMass ≤ form := by
    nlinarith only [hscaledHalf, hhalf, hext]
  have hradialCost : 2 * c * lambda * radial * mass ≤ 2 * lambda * radial * mass := by
    have hh := mul_le_mul_of_nonneg_right hc1
      (show 0 ≤ 2 * lambda * radial * mass by positivity)
    nlinarith only [hh]
  have hcommCost : 8 * commutator ≤ 8 * Cmass * mass := by
    nlinarith only [mul_le_mul_of_nonneg_left hcomm (by norm_num : (0 : ℝ) ≤ 8)]
  have htailCost : Ctail * tail * exteriorMass ≤ Ctail * tail * mass :=
    mul_le_mul_of_nonneg_left hextMass (mul_nonneg hCtail.le htail)
  have hbaseConstant : 2 * lambda * radial + 8 * Cmass ≤ C := by
    dsimp [C]
    linarith only [hCtail]
  have htailConstant : Ctail ≤ C := by
    dsimp [C]
    nlinarith only [mul_nonneg hlambda.le hradial, hCmass]
  have hbaseCost : 2 * lambda * radial * mass + 8 * Cmass * mass ≤ C * mass := by
    nlinarith only [mul_le_mul_of_nonneg_right hbaseConstant hmass]
  have htailCost' : Ctail * tail * mass ≤ C * tail * mass := by
    nlinarith only [mul_le_mul_of_nonneg_right htailConstant (mul_nonneg htail hmass)]
  have hcost : 2 * c * lambda * radial * mass + 8 * commutator +
      Ctail * tail * exteriorMass ≤ C * (1 + tail) * mass := by
    nlinarith only [hradialCost, hcommCost, htailCost, hbaseCost, htailCost']
  rw [hcoeff]
  change c * lambda / 2 * energy - C * (1 + tail) * mass ≤ form
  nlinarith only [hraw, hcost]

private theorem signed_power_cutoff_square_mass_bound
    {d : ℕ} {p : ℝ} (hp : 2 ≤ p) (N : Set (Space d)) (hN : MeasurableSet N)
    (eta v : Space d → ℝ) (V : ℝ → ℝ)
    (heta : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hbN : ∀ᵐ x ∂volume.restrict N, |v x| ≤ 2)
    (hVsquare : ∀ x, V (v x) ^ 2 = |v x| ^ (p + 1))
    (hMass : IntegrableOn (fun x => |v x| ^ p) N volume)
    (hF2 : Integrable (fun x => (eta x * V (v x)) ^ 2) volume)
    (hFzero : ∀ x ∉ N, eta x * V (v x) = 0) :
    (∫ x, (eta x * V (v x)) ^ 2) ≤ 2 * (∫ x in N, |v x| ^ p) := by
  let f : Space d → ℝ := fun x => eta x * V (v x)
  have hFpoint : ∀ᵐ x ∂(volume : Measure (Space d)).restrict N,
      f x ^ 2 ≤ 2 * |v x| ^ p := by
    filter_upwards [hbN] with x hx
    have hηsq : eta x ^ 2 ≤ 1 := by
      have hx := heta x
      simpa only [pow_two, one_mul] using mul_self_le_mul_self hx.1 hx.2
    have hpow := signed_power_succ_le_two_mul p (v x) hp hx
    dsimp [f]
    rw [mul_pow, hVsquare]
    calc
      eta x ^ 2 * |v x| ^ (p + 1) ≤ eta x ^ 2 * (2 * |v x| ^ p) :=
        mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
      _ ≤ 1 * (2 * |v x| ^ p) := mul_le_mul_of_nonneg_right hηsq
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _))
      _ = 2 * |v x| ^ p := one_mul _
  have hFMass : (∫ x, f x ^ 2) ≤ 2 * (∫ x in N, |v x| ^ p) := by
    have hEq : (fun x => f x ^ 2) = N.indicator (fun x => f x ^ 2) := by
      funext x
      by_cases hx : x ∈ N
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, f, hFzero x hx]
    rw [hEq, integral_indicator hN]
    have hlocalF := integral_mono_ae hF2.restrict (hMass.const_mul 2) hFpoint
    simpa only [integral_const_mul] using hlocalF
  exact hFMass

/-- Full spatial signed-power coercivity, with one data constant before all
kernels, solutions, exponents and shifts. -/
theorem publicWeak_translation_signed_power_full_coercivity
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlambda : 0 < lambda)
    (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
    ∀ {u : SpaceTime d → ℝ},
      IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 2) u 0 →
      (∀ (t : ℝ) (x y a : Space d), K t (x + a) (y + a) = K t x y) →
      tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u < ∞ →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1) →
      ∀ (p : ℝ), 2 ≤ p → ∀ (h : Space d), ‖h‖ ≤ (1 : ℝ) / 8 →
      let I : Set ℝ := Ioo (-1 : ℝ) 0
      let w : SpaceTime d → ℝ := fun z => u (z.1, z.2 + h) - u z
      let eta : Space d → ℝ := ballCutoff 0 (1 / 4) (by norm_num)
      let N : Set (Space d) := ball 0 (1 / 2)
      let _D : Set (Space d) := ball 0 (1 / 4)
      let V : ℝ → ℝ := fun a => |a| ^ ((p - 1) / 2) * a
      let G : ℝ → ℝ := fun a => |a| ^ (p - 1) * a
      ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        MemHs s (fun x => eta x * V (w (t, x))) ∧
        fractionalEnergy s univ univ (fun x => eta x * V (w (t, x))) < ∞ ∧
        Integrable (fun x => |w (t, x)| ^ p) (volume.restrict N) ∧
        Integrable (energyIntegrand K t (fun x => w (t, x))
          (fun x => eta x ^ 2 * G (w (t, x)))) volume ∧
        energyForm K t (fun x => w (t, x))
          (fun x => eta x ^ 2 * G (w (t, x))) ≥
          lambda / (8 * (p + 1)) *
            (fractionalEnergy s univ univ
              (fun x => eta x * V (w (t, x)))).toReal -
            C * (1 + (weightedTailNorm s (fun x => w (t, x))).toReal) *
              (∫ x in N, |w (t, x)| ^ p) := by
  obtain ⟨Ctail, hCtail, hExterior⟩ :=
    publicWeak_translation_signed_power_exterior_pairing_exists
      hd hs0 hs1 hlambda hLambda
  obtain ⟨Cmass, hCmass, hComm⟩ :=
    publicWeak_translation_signed_power_commutator_mass hd hs0 hs1 hlambda hLambda
  let radial : ℝ :=
    ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
      ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)) * (1 / 4 : ℝ) ^ (-2 * s)
  let C : ℝ := 1 + 2 * lambda * radial + 8 * Cmass + Ctail
  have hLambda0 : 0 ≤ Lambda := le_trans hlambda.le hLambda
  have hBall : 0 < (volume : Measure (Space d)).real (ball (0 : Space d) 1) :=
    unit_ball_volume_real_pos hd
  have hRadial : 0 ≤ radial := by
    dsimp [radial]
    have hden₁ : 0 < 2 - 2 * s := by linarith
    have hden₂ : 0 < 2 * s := by positivity
    have hpow : 0 < (1 / 4 : ℝ) ^ (-2 * s) :=
      Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro K hK u hu htrans htail hlocal p hp h hh I w eta N D V G
  obtain ⟨hw, _, hwbound⟩ := publicWeak_translation_difference_tail
    hd hs0 hs1 hu htrans htail hlocal h hh
  obtain ⟨_, hglobalAE⟩ := publicWeak_translation_signed_power_global_spatial_energy
    hd hs0 hs1 hlambda hLambda p hp hK hu htrans htail hlocal h hh
  have hcommAE := hComm p hp hK hu htrans htail hlocal h hh
  have hExt := hExterior hK hu htrans htail hlocal p hp h hh
  have hwm := hw.2.2.2.1.aemeasurable
  let W : SpaceTime d → ℝ := hwm.mk w
  have hW : Measurable W := hwm.measurable_mk
  have hsections : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (fun x => w (t, x)) =ᵐ[volume] (fun x => W (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      (ae_slices_of_ae_spacetime_restrict (D := univ) hwm.ae_eq_mk)
  let Q : Set (Space d × Space d) := N ×ˢ N
  have hQ : Q = ball (0 : Space d) (1 / 2) ×ˢ ball 0 (1 / 2) := rfl
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict N) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hRadialReal : 0 ≤ radial := hRadial
  filter_upwards [hglobalAE, hcommAE, hExt.2.2, hwbound, hsections]
    with t hglobal hcomm hExtTime hb hsection
  obtain ⟨hHs, hE, hRglobal, hPregional, hJ, hJidentity, hGlobalLower,
    hRegionalCoercivity⟩ := hglobal
  obtain ⟨hRcomm, hCommEstimate⟩ := hcomm
  obtain ⟨hTailFinite, hPfull, hPQ, hPcross, hMassD, hExteriorLower⟩ := hExtTime
  let v : Space d → ℝ := fun x => w (t, x)
  let f : Space d → ℝ := fun x => eta x * V (v x)
  let P : Space d × Space d → ℝ := energyIntegrand K t v
    (fun x => eta x ^ 2 * G (v x))
  let R : Space d × Space d → ℝ := fun z =>
    (eta z.1 - eta z.2) ^ 2 *
      (|v z.1| ^ (p + 1) + |v z.2| ^ (p + 1)) * (K t z.1 z.2).toReal
  have hvmeas : AEMeasurable v volume :=
    ((hW.comp (measurable_const.prodMk measurable_id)).aemeasurable).congr
      hsection.symm
  have hbN : ∀ᵐ x ∂(volume : Measure (Space d)).restrict N, |v x| ≤ 2 :=
    ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (by norm_num : (1 : ℝ) / 2 ≤ 1)) hb
  have hpowerCont : Continuous (fun a : ℝ => |a| ^ p) :=
    continuous_abs.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ p))
  have hpowMeas : AEStronglyMeasurable (fun x => |v x| ^ p)
      (volume.restrict N) :=
    (hpowerCont.measurable.comp_aemeasurable
      (hvmeas.mono_measure Measure.restrict_le_self)).aestronglyMeasurable
  have hMassLp : MemLp (fun x => |v x| ^ p) 1 (volume.restrict N) := by
    apply MemLp.of_bound hpowMeas ((2 : ℝ) ^ p)
    filter_upwards [hbN] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) hx (by linarith)
  have hMass : Integrable (fun x => |v x| ^ p) (volume.restrict N) :=
    memLp_one_iff_integrable.mp hMassLp
  have hMassNonneg : ∀ x, 0 ≤ |v x| ^ p := fun x =>
    Real.rpow_nonneg (abs_nonneg _) _
  have hF2 : Integrable (fun x => f x ^ 2) volume := by
    simpa only [f, Real.norm_eq_abs, sq_abs] using
      hHs.1.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hFzero : ∀ x ∉ N, f x = 0 := by
    intro x hx
    dsimp only [f, eta]
    rw [full_coercivity_cutoff_zero_of_not_mem_N x hx, zero_mul]
  have hVsquare (x : Space d) : V (v x) ^ 2 = |v x| ^ (p + 1) := by
    dsimp [V]
    exact signed_power_cutoff_value_sq p (v x) hp
  have hFMass := signed_power_cutoff_square_mass_bound hp N measurableSet_ball eta v V
    (ballCutoff_mem_Icc (0 : Space d) (1 / 4) (by norm_num))
    hbN hVsquare hMass hF2 hFzero
  have hDsubset : D ⊆ N := ball_subset_ball (by norm_num)
  have hDmassLe : (∫ x in D, eta x ^ 2 * |v x| ^ p) ≤
      (∫ x in N, |v x| ^ p) := by
    have hDpoint : ∀ᵐ x ∂(volume : Measure (Space d)).restrict D,
        eta x ^ 2 * |v x| ^ p ≤ |v x| ^ p := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hη := ballCutoff_mem_Icc (0 : Space d) (1 / 4) (by norm_num) x
      have hηsq : eta x ^ 2 ≤ 1 := by
        simpa only [pow_two, one_mul] using mul_self_le_mul_self hη.1 hη.2
      exact mul_le_of_le_one_left (hMassNonneg x) hηsq
    have hPowD := hMass.mono_measure (Measure.restrict_mono hDsubset le_rfl)
    have hfirst := integral_mono_ae hMassD hPowD hDpoint
    have hsecond := integral_mono_measure (Measure.restrict_mono hDsubset le_rfl)
      (Eventually.of_forall hMassNonneg) hMass
    exact hfirst.trans hsecond
  have hR : Integrable R (volume.restrict Q) := hRcomm
  have hRbound : (∫ z in Q, R z) ≤ Cmass * (∫ x in N, |v x| ^ p) := by
    simpa only [R, v, Q] using hCommEstimate
  have hPfull' : Integrable P volume := by
    simpa only [P, G, energyIntegrand] using hPfull
  have hPpair : Integrable P (volume.restrict Q) := by
    simpa only [P, G, energyIntegrand] using hPfull'.restrict
  have hglobalLower :
      (fractionalEnergy s univ univ f).toReal ≤
        lambda⁻¹ * (∫ z in Q,
          (f z.1 - f z.2) ^ 2 * (K t z.1 z.2).toReal) +
            2 * (∫ x, f x ^ 2) * radial := by
    have hh := hGlobalLower
    rw [hJidentity] at hh
    simpa only [f, V, Q, hQ, radial] using hh
  have hregionalCoercion' :
      (1 / (4 * (p + 1))) *
          (∫ z in Q,
            (f z.1 - f z.2) ^ 2 * (K t z.1 z.2).toReal) ≤
        (∫ z in Q, P z) + 16 * (∫ z in Q, R z) := by
    simpa only [f, V, G, P, R, energyIntegrand, Q, hQ] using hRegionalCoercivity
  have hTailNonneg : 0 ≤ (weightedTailNorm s v).toReal := ENNReal.toReal_nonneg
  have hEnergyIneq := hExteriorLower
  have hGlobalIntegral :
      (fractionalEnergy s univ univ f).toReal ≤
        lambda⁻¹ * (∫ z in Q,
          (f z.1 - f z.2) ^ 2 * (K t z.1 z.2).toReal) +
            4 * radial * (∫ x in N, |v x| ^ p) := by
    have hh := mul_le_mul_of_nonneg_right hFMass
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hRadial)
    nlinarith only [hglobalLower, hh]
  have hRegionalMass :
      (∫ z in Q, R z) ≤ Cmass * (∫ x in N, |v x| ^ p) := by
    exact hRbound
  have hFullLower :
      (1 / 2 : ℝ) * (∫ z in Q, P z) -
        Ctail * (weightedTailNorm s v).toReal *
          (∫ x in D, eta x ^ 2 * |v x| ^ p) ≤
        energyForm K t v (fun x => eta x ^ 2 * G (v x)) := by
    simpa only [P, G, energyIntegrand, D, eta] using hExteriorLower
  have hEnergyFinite : fractionalEnergy s univ univ f < ∞ := hHs.2
  have hGoal := signed_power_full_coercivity_real_algebra p lambda Cmass Ctail
    radial (weightedTailNorm s v).toReal (∫ x in N, |v x| ^ p)
    (fractionalEnergy s univ univ f).toReal
    (∫ z in Q, (f z.1 - f z.2) ^ 2 * (K t z.1 z.2).toReal)
    (∫ z in Q, P z) (energyForm K t v (fun x => eta x ^ 2 * G (v x)))
    (∫ z in Q, R z) (∫ x in D, eta x ^ 2 * |v x| ^ p)
    hp hlambda hCmass hCtail hRadial hTailNonneg
    (integral_nonneg hMassNonneg) hGlobalIntegral hregionalCoercion'
    hFullLower hRegionalMass hDmassLe
  have hPairIntegrable : Integrable P volume := hPfull'
  have hGoalForm :
      energyForm K t v (fun x => eta x ^ 2 * G (v x)) ≥
        lambda / (8 * (p + 1)) *
          (fractionalEnergy s univ univ f).toReal -
            C * (1 + (weightedTailNorm s v).toReal) *
              (∫ x in N, |v x| ^ p) := by
    linarith only [hGoal]
  exact ⟨hHs, hEnergyFinite, hMass, hPairIntegrable, hGoalForm⟩


end MathLeanDirichletHeatKernelBounds.Internal.Interior

end
