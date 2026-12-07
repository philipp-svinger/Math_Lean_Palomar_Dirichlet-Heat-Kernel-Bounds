/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalHigherParabolicHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ExteriorPowerTail
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BoundedSourceCorrection

/-! Approximation by a homogeneous solution on the unit cylinder with bounded forcing. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter MeasureTheory Metric Set
open scoped ENNReal

private theorem unitTail_of_ae_abs_le_add_abs {d : ℕ} (s : ℝ)
    (u v : SpaceTime d → ℝ) (t : ℝ)
    (hBound : ∀ᵐ x ∂(volume : Measure (Space d)), |v (t, x)| ≤ 1 + |u (t, x)|) :
    tail s 1 0 v t ≤ tail s 1 0 u t + tail s 1 (0 : Space d) (fun _ => 1) t := by
  have hTail : tail s 1 0 v t ≤ tail s 1 0 (fun z => 1 + |u z|) t := by
    unfold tail
    apply mul_le_mul_of_nonneg_left _ (zero_le : 0 ≤ ENNReal.ofReal (1 ^ (2 * s)))
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae hBound] with x hx
    have hNonneg : 0 ≤ (1 : ℝ) + |u (t, x)| := add_nonneg zero_le_one (abs_nonneg _)
    change ENNReal.ofReal (|v (t, x)| / ‖x - 0‖ ^ ((d : ℝ) + 2 * s)) ≤
      ENNReal.ofReal (|(1 + |u (t, x)|)| / ‖x - 0‖ ^ ((d : ℝ) + 2 * s))
    rw [abs_of_nonneg hNonneg]
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right hx (Real.rpow_nonneg (norm_nonneg _) _))
  have hAbs : tail s 1 0 (fun z => |u z|) t = tail s 1 0 u t := by
    simp only [tail, abs_abs]
  exact hTail.trans (by
    have hAdd := tail_add_le s 1 (0 : Space d) (u := fun _ => 1)
      (v := fun z => |u z|) t measurable_const
    rwa [hAbs, add_comm] at hAdd)

private theorem unitTail_bound_of_ae {d : ℕ} (s : ℝ) (I : Set ℝ)
    (v : SpaceTime d → ℝ) (A : ℝ≥0∞)
    (hv : AEStronglyMeasurable v ((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)))
    (hBound : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, tail s 1 0 v t ≤ A) :
    tailTimeNorm ⊤ I s 1 0 v ≤ A := by
  let w := hv.mk v
  have hEq : (fun t => tail s 1 0 v t) =ᵐ[volume.restrict I] fun t => tail s 1 0 w t := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict hv.ae_eq_mk] with t ht
    apply tail_congr_ae
    change ∀ᵐ x ∂(volume : Measure (Space d)), v (t, x) = w (t, x)
    simpa only [Measure.restrict_univ, w] using ht
  have hMeas : AEStronglyMeasurable (fun t => tail s 1 0 v t) (volume.restrict I) :=
    (measurable_tail_time s 1 0 hv.measurable_mk).aestronglyMeasurable.congr hEq.symm
  change eLpNorm (fun t => tail s 1 0 v t) ⊤ (volume.restrict I) ≤ A
  rw [eLpNorm_exponent_top hMeas]
  exact eLpNormEssSup_le_of_ae_eNorm_bound
    (hBound.mono fun t ht => by simpa only [eNorm_eq_self] using ht)

/-- On a fixed smaller cylinder, an actual normalized solution differs
from one constant by the forcing error and a higher Hölder modulus.
The constant is bounded independently of the data and the forcing size. -/
theorem exists_bounded_source_unit_approximation
    {d : ℕ} {s lower upper γ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hγ : 0 < γ) (hγmax : γ < min (2 * s) 1) :
    ∃ τ R H C : ℝ, 0 < τ ∧ τ ≤ 1 / 4 ∧ 0 < R ∧ R ≤ 1 / 4 ∧ 0 < H ∧ 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (u f : SpaceTime d → ℝ) (E : ℝ), 0 ≤ E → E ≤ 1 →
        IsWeakSolution s (fun _ => K₀) (Ioo (-1) 0) (ball 0 2) u f →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (Ioo (-1) 0 ×ˢ ball 0 2),
          |u z| ≤ 1) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-1) 0), tail s 1 0 u t ≤ 1) →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (Ioo (-1) 0 ×ˢ ball 0 2),
          |f z| ≤ E) →
        ∃ c : ℝ, |c| ≤ C ∧
          ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (Ioo (-τ) 0 ×ˢ ball 0 R),
            |u z - c| ≤ E + H * (‖z.2‖ ^ γ + |z.1| ^ (γ / (2 * s))) := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  obtain ⟨A, hA, hPower⟩ := tail_le_of_exterior_power_exists hd (κ := 0)
    (show 0 < 2 * s by positivity)
  obtain ⟨τ, R, B, hτ, hτsmall, hR, hRsmall, hB, hHolder⟩ :=
    publicWeak_physical_higher_parabolic_holder_closedTop_exists hd hs hs₁ hlower hupper γ hγ hγmax
  let H := B * (3 + A)
  have hH : 0 < H := mul_pos hB (by linarith only [hA])
  refine ⟨τ, R, H, 2 + 2 * H, hτ, hτsmall, hR, hRsmall, hH, by positivity, ?_⟩
  intro K₀ hK hTrans u f E hE hEsmall hu hLocal hTail hSource
  let I : Set ℝ := Ioo (-1) 0
  let D : Set (Space d) := ball 0 2
  let P : Set (Space d) := ball 0 R
  let Q : Set (SpaceTime d) := Ioo (-τ) 0 ×ˢ P
  let Qtop : Set (SpaceTime d) := Ioc (-τ) 0 ×ˢ P
  obtain ⟨v, hv, _, hErr⟩ := Variational.exists_parabolic_bounded_source_homogeneous_replacement
    hs hs₁ hds (by norm_num : (-1 : ℝ) < 0) hlower hupper hE D isOpen_ball isBounded_ball
    K₀ hK u f hu hSource
  have hErr' : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ univ), |u z - v z| ≤ E := by
    filter_upwards [hErr, ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz hzI
    exact hz.trans (mul_le_of_le_one_right hE (by linarith only [hzI.1.2]))
  have hVlocal : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ D), |v z| ≤ 2 := by
    filter_upwards [hLocal, ae_restrict_of_ae_restrict_of_subset
      (show I ×ˢ D ⊆ I ×ˢ univ from prod_mono_right (subset_univ D)) hErr'] with z hz he
    calc
      |v z| = |u z - (u z - v z)| := by rw [sub_sub_cancel]
      _ ≤ |u z| + |u z - v z| := abs_sub _ _
      _ ≤ 2 := by linarith only [hz, he, hEsmall]
  have hOneTail (t : ℝ) : tail s 1 (0 : Space d) (fun _ => 1) t ≤ ENNReal.ofReal A := by
    have h := hPower (fun _ => 1) 0 1 1 zero_lt_one zero_le_one (by simp)
    simpa only [Real.one_rpow, mul_one, tail] using h
  have hVtailSlices : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      tail s 1 (0 : Space d) v t ≤ 1 + ENNReal.ofReal A := by
    filter_upwards [hTail, ae_slices_of_ae_spacetime_restrict hErr'] with t ht hClose
    rw [Measure.restrict_univ] at hClose
    have hTriangle : ∀ᵐ x ∂(volume : Measure (Space d)), |v (t, x)| ≤ 1 + |u (t, x)| := by
      filter_upwards [hClose] with x hx
      calc
        |v (t, x)| = |u (t, x) - (u (t, x) - v (t, x))| := by rw [sub_sub_cancel]
        _ ≤ |u (t, x)| + |u (t, x) - v (t, x)| := abs_sub _ _
        _ ≤ 1 + |u (t, x)| := by linarith only [hx, hEsmall]
    exact (unitTail_of_ae_abs_le_add_abs s u v t hTriangle).trans (add_le_add ht (hOneTail t))
  have hVtail := unitTail_bound_of_ae s I v (1 + ENNReal.ofReal A) hv.2.2.2.1 hVtailSlices
  have hVfinite : tailTimeNorm ⊤ I s 1 0 v < ⊤ :=
    hVtail.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)
  have hVreal : (tailTimeNorm ⊤ I s 1 0 v).toReal ≤ 1 + A := by
    have h := ENNReal.toReal_mono (ne_of_lt (show 1 + ENNReal.ofReal A < ⊤ from
      ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)) hVtail
    rwa [ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_ofReal hA.le] at h
  have hvZero : IsWeakSolution s (fun _ => K₀) I D v 0 := hv
  have hV := hHolder 0 (0 : Space d) 1 zero_lt_one (fun _ => K₀) hK v (by
      simpa only [Real.one_rpow, zero_sub, mul_one, I, D] using hvZero)
    (fun _ => hTrans) 2 (by norm_num) (by
      simpa only [Real.one_rpow, zero_sub, mul_one, I, D] using hVlocal) (by
      simpa only [Real.one_rpow, zero_sub, I] using hVfinite)
  rw [show Ioc (0 - τ * (1 : ℝ) ^ (2 * s)) 0 ×ˢ ball (0 : Space d) (R * 1) = Qtop by
    simp only [Qtop, P, Real.one_rpow, mul_one, zero_sub]] at hV
  simp only [Real.one_rpow, zero_sub, div_one] at hV
  obtain ⟨vTop, _, hRepSubtype, hPair⟩ := hV
  have hQtop : MeasurableSet Qtop := measurableSet_Ioc.prod measurableSet_ball
  have hQSub : Q ⊆ I ×ˢ D := by
    apply Set.prod_mono
    · exact Ioo_subset_Ioo (by linarith only [hτsmall]) le_rfl
    · exact ball_subset_ball (by linarith only [hRsmall])
  let z₀ : {z : SpaceTime d // z ∈ Qtop} :=
    ⟨(0, 0), ⟨⟨neg_lt_zero.mpr hτ, le_rfl⟩, mem_ball_self hR⟩⟩
  let c := vTop z₀
  have hNear : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Q,
      |v z - c| ≤ H * (‖z.2‖ ^ γ + |z.1| ^ (γ / (2 * s))) := by
    have hSub : ∀ᵐ z : {z : SpaceTime d // z ∈ Qtop}
        ∂(volume : Measure (SpaceTime d)).comap Subtype.val,
        |v z.val - c| ≤ H * (‖z.val.2‖ ^ γ + |z.val.1| ^ (γ / (2 * s))) := by
      filter_upwards [hRepSubtype] with z hz
      have hP := hPair z z₀
      change |vTop z - c| ≤ B * (2 + (tailTimeNorm ⊤ I s 1 0 v).toReal) *
          (‖z.val.2 - 0‖ ^ γ + |z.val.1 - 0| ^ (γ / (2 * s))) at hP
      rw [← hz, sub_zero, sub_zero] at hP
      exact hP.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith only [hVreal]) hB.le) (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg (abs_nonneg _) _)))
    exact ae_restrict_of_ae_restrict_of_subset
      (prod_mono_left Ioo_subset_Ioc_self) ((ae_restrict_iff_subtype hQtop).mpr hSub)
  have hQC : (ae ((volume : Measure (SpaceTime d)).restrict Q)).NeBot :=
    ae_restrict_neBot.mpr ((isOpen_Ioo.prod isOpen_ball).measure_pos volume
      ⟨(-τ / 2, 0), ⟨⟨by linarith only [hτ], by linarith only [hτ]⟩, mem_ball_self hR⟩⟩).ne'
  have hLocalQ := ae_restrict_of_ae_restrict_of_subset hQSub hVlocal
  obtain ⟨z, hz, hzLoc, hzNear⟩ :=
    (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)).and
      (hLocalQ.and hNear) |>.exists
  have hx : ‖z.2‖ ≤ 1 := by
    have hp : ‖z.2‖ < R := mem_ball_zero_iff.mp hz.2
    linarith only [hp, hRsmall]
  have ht : |z.1| ≤ 1 := by
    rw [abs_of_neg hz.1.2]
    linarith only [hz.1.1, hτsmall]
  have hgap : ‖z.2‖ ^ γ + |z.1| ^ (γ / (2 * s)) ≤ 2 := by
    exact (add_le_add (Real.rpow_le_one (norm_nonneg _) hx hγ.le)
      (Real.rpow_le_one (abs_nonneg _) ht (by positivity))).trans_eq (by norm_num)
  have hc : |c| ≤ 2 + 2 * H := by
    calc
      |c| = |v z - (v z - c)| := by rw [sub_sub_cancel]
      _ ≤ |v z| + |v z - c| := abs_sub _ _
      _ ≤ 2 + 2 * H := by
        have h := mul_le_mul_of_nonneg_left hgap hH.le
        linarith only [hzLoc, hzNear, h]
  refine ⟨c, hc, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (hQSub.trans (prod_mono_right (subset_univ D))) hErr', hNear] with z hdiff hnear
  calc
    |u z - c| = |(u z - v z) + (v z - c)| := by congr 1; ring
    _ ≤ |u z - v z| + |v z - c| := abs_add_le _ _
    _ ≤ _ := add_le_add hdiff hnear

end MathLeanDirichletHeatKernelBounds.Internal.Interior
