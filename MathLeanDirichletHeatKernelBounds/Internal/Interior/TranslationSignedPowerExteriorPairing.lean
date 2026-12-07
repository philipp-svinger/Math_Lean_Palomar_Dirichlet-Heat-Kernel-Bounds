/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.TranslationSignedPowerBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exterior correction term for the signed-power pairing of a normalized homogeneous weak
solution. See Step 2 in `Byun2023-main.tex`, lines 1312–1340. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology

private theorem exterior_pairing_abs_signed_power (p a : ℝ) (hp : 2 ≤ p) :
    |(|a| ^ (p - 1) * a)| = |a| ^ p := by
  calc
    |(|a| ^ (p - 1) * a)| = |a| ^ (p - 1) * |a| := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _)]
    _ = |a| ^ ((p - 1) + 1) := by
      rw [Real.rpow_add' (abs_nonneg a) (by linarith : (p - 1) + 1 ≠ 0),
        Real.rpow_one]
    _ = |a| ^ p := by congr 1; ring

private theorem exterior_pairing_cutoff_zero {d : ℕ} (x : Space d)
    (hx : x ∉ ball (0 : Space d) (1 / 4)) :
    ballCutoff 0 (1 / 4) (by norm_num) x = 0 := by
  by_contra hne
  have hsupp : x ∈ Function.support (ballCutoff 0 (1 / 4) (by norm_num)) := hne
  rw [ballCutoff_support] at hsupp
  exact hx (ball_subset_ball (by norm_num : 3 * ((1 : ℝ) / 4) / 4 ≤ 1 / 4) hsupp)

private theorem exterior_pairing_separation {d : ℕ}
    (x : Space d) (hx : x ∈ ball (0 : Space d) (1 / 4))
    (y : Space d) (hy : y ∈ (ball (0 : Space d) (1 / 2))ᶜ) :
    (1 : ℝ) / 4 ≤ ‖x - y‖ := by
  have hx' : ‖x‖ < (1 : ℝ) / 4 := by
    simpa only [mem_ball, dist_zero_right] using hx
  have hy' : (1 : ℝ) / 2 ≤ ‖y‖ := by
    simpa only [mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hy
  have hnorm : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
    simpa only [norm_sub_rev] using norm_sub_norm_le y x
  linarith only [hx', hy', hnorm]

/-- Only the exterior value can give a negative signed-power interaction.
No sign hypothesis on either value is used. -/
private theorem exterior_pairing_scalar_lower (p a b e k : ℝ)
    (he : 0 ≤ e) (hk : 0 ≤ k) :
    -( |e * (|a| ^ (p - 1) * a)| * |b| * k) ≤
      (a - b) * (e * (|a| ^ (p - 1) * a)) * k := by
  let T : ℝ := e * (|a| ^ (p - 1) * a)
  have hpositive : 0 ≤ a * T := by
    have hr : 0 ≤ |a| ^ (p - 1) := Real.rpow_nonneg (abs_nonneg a) _
    have hh := mul_nonneg (mul_nonneg he hr) (sq_nonneg a)
    dsimp only [T]
    nlinarith only [hh]
  have hnegative : b * T ≤ |T| * |b| := by
    calc
      b * T ≤ |b * T| := le_abs_self _
      _ = |T| * |b| := by rw [abs_mul, mul_comm]
  have hbase : -(|T| * |b|) ≤ (a - b) * T := by
    nlinarith only [hpositive, hnegative]
  have hh := mul_le_mul_of_nonneg_right hbase hk
  simpa only [T, neg_mul] using hh

/-- Data-only exterior correction from the original PDE. The same constant
works for every exponent `p ≥ 2`, kernel, solution and admissible shift.
All signed spatial integrals below are absolutely integrable before the
ordinary integral inequality is asserted. The difference tail is produced
internally even though the correction uses the weak class's weighted tail.
No time endpoints or representative-dependent point values occur. -/
theorem publicWeak_translation_signed_power_exterior_pairing_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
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
    let D : Set (Space d) := ball 0 (1 / 4)
    let N : Set (Space d) := ball 0 (1 / 2)
    let G : ℝ → ℝ := fun a => |a| ^ (p - 1) * a
    tailTimeNorm ∞ I s (2 / 7) 0 w < ∞ ∧
    Integrable (fun t => energyForm K t (fun x => w (t, x))
      (fun x => eta x ^ 2 * G (w (t, x)))) (volume.restrict I) ∧
    ∀ᵐ t ∂volume.restrict I,
      let P := energyIntegrand K t (fun x => w (t, x))
        (fun x => eta x ^ 2 * G (w (t, x)))
      weightedTailNorm s (fun x => w (t, x)) < ∞ ∧
      Integrable P volume ∧
      Integrable P (volume.restrict (N ×ˢ N)) ∧
      Integrable P (volume.restrict (D ×ˢ Nᶜ)) ∧
      Integrable (fun x => eta x ^ 2 * |w (t, x)| ^ p) (volume.restrict D) ∧
      (1 / 2 : ℝ) * (∫ z in N ×ˢ N, P z) -
        C * (weightedTailNorm s (fun x => w (t, x))).toReal *
          (∫ x in D, eta x ^ 2 * |w (t, x)| ^ p) ≤
        energyForm K t (fun x => w (t, x))
          (fun x => eta x ^ 2 * G (w (t, x))) := by
  let D : Set (Space d) := ball 0 (1 / 4)
  let N : Set (Space d) := ball 0 (1 / 2)
  have hD : MeasurableSet D := measurableSet_ball
  have hN : MeasurableSet N := measurableSet_ball
  have hDb : Bornology.IsBounded D := isBounded_ball
  have hDN : D ⊆ N := ball_subset_ball (by norm_num)
  have hsep : ∀ x ∈ D, ∀ y ∈ Nᶜ, (1 : ℝ) / 4 ≤ ‖x - y‖ :=
    exterior_pairing_separation
  obtain ⟨Ctail, hCtail, htailProduct⟩ :=
    separated_exterior_tail_product_integral_le hd s hs0 D N hDb hD hN
      (1 / 4) (by norm_num) hsep
  have hΛ : 0 < Lambda := lt_of_lt_of_le hlambda hLambda
  refine ⟨Lambda * Ctail, mul_pos hΛ hCtail, ?_⟩
  intro K hK u hu htrans htail hlocal p hp h hh I w eta D' N' G
  obtain ⟨hw, hwtail, hwbound⟩ := publicWeak_translation_difference_tail
    hd hs0 hs1 hu htrans htail hlocal h hh
  obtain ⟨H, hHcont, hHrep, hHbound, hHinner, htests⟩ :=
    publicWeak_translation_signed_power_balance hd hs0 hs1 hlambda hLambda
      hK hu htrans htail hlocal h hh
  obtain ⟨Φ, g, L, B, hformula, hprimitive, hL, hB, hderiv, hLip,
    hgbound, hzero, hrange, htesteq, htime, hspatial, hrest⟩ := htests p hp
  refine ⟨hwtail, htime, ?_⟩
  have hwm := hw.2.2.2.1.aemeasurable
  let W : SpaceTime d → ℝ := hwm.mk w
  have hW : Measurable W := hwm.measurable_mk
  have hsections : ∀ᵐ t ∂volume.restrict I,
      (fun x => w (t, x)) =ᵐ[volume] (fun x => W (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      (ae_slices_of_ae_spacetime_restrict (D := univ) hwm.ae_eq_mk)
  have htailMeas : AEMeasurable
      (fun t => weightedTailNorm s (fun x => w (t, x))) (volume.restrict I) := by
    apply (measurable_weightedTailNorm_time s hW).aemeasurable.restrict.congr
    filter_upwards [hsections] with t ht
    exact (weightedTailNorm_congr_ae s ht).symm
  have hweighted : (∫⁻ t in I, weightedTailNorm s (fun x => w (t, x))) < ∞ :=
    hw.2.2.2.2.2.2.2.2.1
  have htailFinite : ∀ᵐ t ∂volume.restrict I,
      weightedTailNorm s (fun x => w (t, x)) < ∞ :=
    ae_lt_top' htailMeas hweighted.ne
  have heta : Measurable eta := (ballCutoff_contDiff (0 : Space d) (1 / 4)
    (by norm_num)).continuous.measurable
  have hGcont : Continuous G :=
    (continuous_abs.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ p - 1))).mul
      continuous_id
  filter_upwards [hsections, hspatial, hwbound, htailFinite] with t ht hfull hb hfinite
  let v : Space d → ℝ := fun x => w (t, x)
  let ψ : Space d → ℝ := fun x => eta x ^ 2 * G (v x)
  let P := energyIntegrand K t v ψ
  let F : Space d × Space d → ℝ := fun z =>
    |ψ z.1| * (|v z.2| / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s))
  have hvm : AEMeasurable v volume :=
    ((hW.comp (measurable_const.prodMk measurable_id)).aemeasurable).congr ht.symm
  have hψm : AEStronglyMeasurable ψ (volume.restrict D) :=
    ((heta.aemeasurable.pow_const 2).mul
      (hGcont.measurable.comp_aemeasurable
        (hvm.mono_measure Measure.restrict_le_self))).aestronglyMeasurable
  have hψabs (x : Space d) : |ψ x| = eta x ^ 2 * |v x| ^ p := by
    dsimp only [ψ, G]
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), exterior_pairing_abs_signed_power p (v x) hp]
  have hbD : ∀ᵐ x ∂volume.restrict D, |v x| ≤ 2 :=
    ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (by norm_num : (1 : ℝ) / 4 ≤ 1)) hb
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    (isFiniteMeasure_restrict).2 hDb.measure_lt_top.ne
  have hψLp : MemLp ψ 1 (volume.restrict D) := by
    apply MemLp.of_bound hψm ((2 : ℝ) ^ p)
    filter_upwards [hbD] with x hx
    rw [Real.norm_eq_abs, hψabs]
    have hη := ballCutoff_mem_Icc (0 : Space d) (1 / 4) (by norm_num) x
    have hηsq : eta x ^ 2 ≤ 1 := by
      change (ballCutoff 0 (1 / 4) (by norm_num) x) ^ 2 ≤ 1
      simpa only [sq, one_mul] using mul_self_le_mul_self hη.1 hη.2
    calc
      eta x ^ 2 * |v x| ^ p ≤ 1 * |v x| ^ p :=
        mul_le_mul_of_nonneg_right hηsq (Real.rpow_nonneg (abs_nonneg _) _)
      _ ≤ (2 : ℝ) ^ p := by
        rw [one_mul]
        exact Real.rpow_le_rpow (abs_nonneg _) hx (by linarith)
  have hψ : IntegrableOn ψ D volume := memLp_one_iff_integrable.mp hψLp
  have hmass : Integrable (fun x => eta x ^ 2 * |v x| ^ p) (volume.restrict D) := by
    convert hψ.abs using 1
    funext x
    exact (hψabs x).symm
  have hF : IntegrableOn F (D ×ˢ Nᶜ) volume :=
    separated_exterior_tail_product_integrable hd s hs0 D N hDb hD hN
      (1 / 4) (by norm_num) hsep v ψ
      (hvm.mono_measure Measure.restrict_le_self) hfinite hψ
  have hFbound : (∫ z in D ×ˢ Nᶜ, F z) ≤
      Ctail * (weightedTailNorm s v).toReal * (∫ x in D, eta x ^ 2 * |v x| ^ p) := by
    simpa only [F, hψabs] using htailProduct v ψ
      (hvm.mono_measure Measure.restrict_le_self) hfinite hψ
  have hψzero (x : Space d) (hx : x ∉ D) : ψ x = 0 := by
    have hxη : eta x = 0 := exterior_pairing_cutoff_zero x hx
    dsimp only [ψ]
    rw [hxη, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul]
  have hcross : ∀ᵐ z ∂volume.restrict (D ×ˢ Nᶜ), -Lambda * F z ≤ P z := by
    filter_upwards [ae_restrict_mem (hD.prod hN.compl)] with z hz
    have hxy : z.1 ≠ z.2 := by
      intro heq
      exact hz.2 (heq ▸ hDN hz.1)
    have hψy : ψ z.2 = 0 := hψzero z.2 (fun hy => hz.2 (hDN hy))
    have hk := (kernel_toReal_bounds hK hlambda hLambda t hxy).2
    have hmajor : |ψ z.1| * |v z.2| * (K t z.1 z.2).toReal ≤ Lambda * F z := by
      calc
        _ ≤ (|ψ z.1| * |v z.2|) *
            (Lambda / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) :=
          mul_le_mul_of_nonneg_left hk (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = Lambda * F z := by dsimp only [F]; ring
    calc
      -Lambda * F z = -(Lambda * F z) := by ring
      _ ≤ -(|ψ z.1| * |v z.2| * (K t z.1 z.2).toReal) := neg_le_neg hmajor
      _ ≤ (v z.1 - v z.2) * ψ z.1 * (K t z.1 z.2).toReal :=
        exterior_pairing_scalar_lower p (v z.1) (v z.2) (eta z.1 ^ 2)
          (K t z.1 z.2).toReal (sq_nonneg _) ENNReal.toReal_nonneg
      _ = P z := by simp only [P, energyIntegrand, hψy, sub_zero]
  have hP : Integrable P volume := hfull
  have hPc : Integrable P (volume.restrict (D ×ˢ Nᶜ)) := hP.restrict
  have hPn : Integrable P (volume.restrict (N ×ˢ N)) := hP.restrict
  have hcrossIntegral : -Lambda * (∫ z in D ×ˢ Nᶜ, F z) ≤
      ∫ z in D ×ˢ Nᶜ, P z := by
    simpa only [integral_const_mul] using
      integral_mono_ae (hF.const_mul (-Lambda)) hPc hcross
  have hcrossLower : -(Lambda * Ctail) * (weightedTailNorm s v).toReal *
      (∫ x in D, eta x ^ 2 * |v x| ^ p) ≤ ∫ z in D ×ˢ Nᶜ, P z := by
    have hh' := mul_le_mul_of_nonpos_left hFbound (neg_nonpos.mpr hΛ.le)
    have hh'' := hh'.trans hcrossIntegral
    simpa only [mul_assoc, neg_mul] using hh''
  have hzeroAE : ∀ᵐ x ∂volume.restrict Dᶜ, ψ x = 0 := by
    filter_upwards [ae_restrict_mem hD.compl] with x hx
    exact hψzero x hx
  have hdecomp := localEnergy_full_integral_decomposition hK t D N hN hDN v ψ hzeroAE hP
  have hform : energyForm K t v ψ = (1 / 2 : ℝ) * ∫ z, P z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated P hP]
    rfl
  refine ⟨hfinite, hP, hPn, hPc, hmass, ?_⟩
  change (1 / 2 : ℝ) * (∫ z in N ×ˢ N, P z) -
    (Lambda * Ctail) * (weightedTailNorm s v).toReal *
      (∫ x in D, eta x ^ 2 * |v x| ^ p) ≤ energyForm K t v ψ
  rw [hform, hdecomp]
  linarith only [hcrossLower]

end MathLeanDirichletHeatKernelBounds.Internal.Interior

end
