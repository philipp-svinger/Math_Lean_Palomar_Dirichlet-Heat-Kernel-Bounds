/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source: DirichletHeatKernelBounds.tex 1122–1179;
Byun2023-main.tex 1750–1830.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.NaturalFrozenComparisonHigherHolder
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NaturalForcedRegionalEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.LocalCenteredModifiedTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A local bound on the original unit cylinder and its original extended
infinity-tail yield a scale-small budget for the actual frozen correction.
The same correction has a continuous closed-top higher Hölder comparison.
The strict mixed-exponent gap and `2*s < d` remain explicit. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Interior
open scoped Topology ENNReal

private theorem naturalFrozen_mixed_mono
    {d : ℕ} (q r : ℝ≥0∞) {I J : Set ℝ} {A B : Set (Space d)}
    (hIJ : I ⊆ J) (hAB : A ⊆ B) (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (J ×ˢ B))) :
    mixedLpNorm q r I A f ≤ mixedLpNorm q r J B f := by
  let g := hf.mk f
  have heq := hf.ae_eq_mk
  have heq' : f =ᵐ[volume.restrict (I ×ˢ A)] g :=
    ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hIJ hAB) heq
  calc
    mixedLpNorm q r I A f = mixedLpNorm q r I A g :=
      mixedLpNorm_congr_ae q r I A heq'
    _ ≤ mixedLpNorm q r J A g := mixedLpNorm_mono_time q r hIJ A g
    _ ≤ mixedLpNorm q r J B g :=
      mixedLpNorm_mono_space q r J hAB g hf.measurable_mk
    _ = mixedLpNorm q r J B f := (mixedLpNorm_congr_ae q r J B heq).symm

private theorem naturalFrozen_budget
    (d s alpha beta R Cf Ce Ct M N E T L : ℝ)
    (hR : 0 < R) (hR1 : R ≤ 1) (ha : 0 ≤ alpha) (ha2 : alpha < 2 * s)
    (hCf : 0 < Cf) (hCe : 0 < Ce) (hN : 0 ≤ N) (hL : 0 ≤ L) (hLN : L ≤ N)
    (hE : E ≤ Ce * (R ^ d * M ^ 2 + R ^ beta * N ^ 2))
    (hT : T ≤ R ^ (2 * s) * (Ct * M) ^ 2) :
    Cf * (R ^ (2 * alpha) * E + R ^ (d - 2 * s + 2 * alpha) * T +
      R ^ (d + 4 * s) * M ^ 2 + R ^ beta * L ^ 2) ≤
    (Cf * (Ce + Ct ^ 2 + 2)) *
      (R ^ (d + 2 * alpha) * M ^ 2 + R ^ beta * N ^ 2) := by
  have hA : R ^ (2 * alpha) ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hR hR1 (by linarith : 0 ≤ 2 * alpha)
  have hAP : R ^ (2 * alpha) * R ^ d = R ^ (d + 2 * alpha) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  have hQT : R ^ (d - 2 * s + 2 * alpha) * R ^ (2 * s) =
      R ^ (d + 2 * alpha) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  have hF : R ^ (d + 4 * s) ≤ R ^ (d + 2 * alpha) :=
    Real.rpow_le_rpow_of_exponent_ge hR hR1 (by linarith)
  have hEN : R ^ (2 * alpha) * (R ^ beta * N ^ 2) ≤ R ^ beta * N ^ 2 :=
    mul_le_of_le_one_left (by positivity) hA
  have hE' : R ^ (2 * alpha) * E ≤
      Ce * (R ^ (d + 2 * alpha) * M ^ 2 + R ^ beta * N ^ 2) := by
    calc
      _ ≤ R ^ (2 * alpha) * (Ce * (R ^ d * M ^ 2 + R ^ beta * N ^ 2)) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      _ = Ce * ((R ^ (2 * alpha) * R ^ d) * M ^ 2 +
          R ^ (2 * alpha) * (R ^ beta * N ^ 2)) := by ring
      _ ≤ _ := by rw [hAP]; exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hEN) hCe.le
  have hT' : R ^ (d - 2 * s + 2 * alpha) * T ≤
      Ct ^ 2 * (R ^ (d + 2 * alpha) * M ^ 2) := by
    calc
      _ ≤ R ^ (d - 2 * s + 2 * alpha) * (R ^ (2 * s) * (Ct * M) ^ 2) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
      _ = (R ^ (d - 2 * s + 2 * alpha) * R ^ (2 * s)) * Ct ^ 2 * M ^ 2 := by ring
      _ = _ := by rw [hQT]; ring
  have hF' := mul_le_mul_of_nonneg_right hF (sq_nonneg M)
  have hL' := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hL hN).2 hLN)
    (Real.rpow_nonneg hR.le beta)
  calc
    _ ≤ Cf * (Ce * (R ^ (d + 2 * alpha) * M ^ 2 + R ^ beta * N ^ 2) +
        Ct ^ 2 * (R ^ (d + 2 * alpha) * M ^ 2) +
        R ^ (d + 2 * alpha) * M ^ 2 + R ^ beta * N ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hE' hT') hF') hL') hCf.le
    _ ≤ _ := by
      have hx : 0 ≤ R ^ (d + 2 * alpha) * M ^ 2 := by positivity
      have hy : 0 ≤ R ^ beta * N ^ 2 := by positivity
      have hcy := mul_nonneg (sq_nonneg Ct) hy
      nlinarith only [mul_nonneg hCf.le hx, mul_nonneg hCf.le hy,
        mul_nonneg hCf.le hcy]

private theorem naturalFrozen_root_of_budget
    {R d p beta C H N B : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1) (hC : 0 ≤ C) (hH : 0 ≤ H) (hN : 0 ≤ N) (hB0 : 0 ≤ B)
    (hp : d ≤ p) (hbeta : d ≤ beta)
    (hB : B ≤ C * (R ^ p * H ^ 2 + R ^ beta * N ^ 2)) :
    R ^ (-d / 2) * Real.sqrt B ≤ Real.sqrt C * (H + N) := by
  have hSmall : R ^ p * H ^ 2 + R ^ beta * N ^ 2 ≤
      R ^ d * (H + N) ^ 2 := by
    have hRp := Real.rpow_le_rpow_of_exponent_ge hR hR1 hp
    have hb := Real.rpow_le_rpow_of_exponent_ge hR hR1 hbeta
    calc
      _ ≤ R ^ d * H ^ 2 + R ^ d * N ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hRp (sq_nonneg H))
          (mul_le_mul_of_nonneg_right hb (sq_nonneg N))
      _ ≤ _ := by nlinarith only [mul_nonneg (Real.rpow_nonneg hR.le d) (mul_nonneg hH hN)]
  have hBlarge : B ≤ C * (R ^ d * (H + N) ^ 2) :=
    hB.trans (mul_le_mul_of_nonneg_left hSmall hC)
  have hCancel : (R ^ (-d / 2)) ^ 2 * R ^ d = 1 := by
    rw [← Real.rpow_mul_natCast hR.le, ← Real.rpow_add hR]
    have heq : -d / 2 * (2 : ℝ) + d = 0 := by ring
    simp only [Nat.cast_ofNat]
    rw [heq, Real.rpow_zero]
  have hRootSq : (R ^ (-d / 2) * Real.sqrt B) ^ 2 ≤
      (Real.sqrt C * (H + N)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hB0]
    calc
      _ ≤ (R ^ (-d / 2)) ^ 2 * (C * (R ^ d * (H + N) ^ 2)) :=
        mul_le_mul_of_nonneg_left hBlarge (sq_nonneg _)
      _ = C * (H + N) ^ 2 := by
        calc
          _ = ((R ^ (-d / 2)) ^ 2 * R ^ d) * C * (H + N) ^ 2 := by ring
          _ = _ := by rw [hCancel]; ring
      _ = _ := by rw [mul_pow, Real.sq_sqrt hC]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hRootSq

/-- Original locally bounded unit-cylinder forced PDE data and finite original
extended infinity-tail yield one actual correction
with a scale-small full-energy budget and one continuous closed-top higher Hölder
representative of its frozen homogeneous replacement. All constants precede the
kernel, geometry, functions and bound. No regularity of the original forced
solution beyond the stated weak class is asserted. -/
theorem publicWeak_natural_frozen_comparison_higher_holder_exists
    {d : ℕ} (hd : 0 < d) {s alpha lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (halpha : 0 ≤ alpha) (halpha2s : alpha < 2 * s)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (gamma : ℝ) (hgamma : 0 < gamma) (hgammaMax : gamma < min (2 * s) 1) :
    ∃ Cerr TAU RHO CH : ℝ,
      0 < Cerr ∧ 0 < TAU ∧ TAU ≤ (1 / 4 : ℝ) ∧
      0 < RHO ∧ RHO ≤ (1 / 4 : ℝ) ∧ 0 < CH ∧
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s alpha Lambda (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ),
        t₀ ∈ Ioo (-(1 / 2 : ℝ)) 0 → x₀ ∈ ball (0 : Space d) (1 / 4) →
        0 < R → R ≤ 1 / 8 → (4 * R) ^ (2 * s) ≤ 1 / 2 →
      ∀ (u f : SpaceTime d → ℝ),
        IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) u f →
        mixedLpNorm q r (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) f < ∞ →
      ∀ M : ℝ, 0 ≤ M →
        (∀ᵐ z ∂volume.restrict
          (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
        tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u < ∞ →
      let I := Ioo (t₀ - R ^ (2 * s)) t₀
      let Sunit := tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u
      let H := M + Sunit.toReal
      let N := (mixedLpNorm q r (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) f).toReal
      let beta := (d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r - 4 * s * invExponent q
      let D := Ioc (t₀ - (TAU * (1 / 4 : ℝ) ^ (2 * s)) * (R / 2) ^ (2 * s)) t₀ ×ˢ
        ball x₀ ((RHO * (1 / 4 : ℝ)) * (R / 2))
      ∃ w : SpaceTime d → ℝ,
        IsWeakSolution s (frozenKernel K t₀ x₀) I (ball x₀ R)
          (fun z => u z - w z) 0 ∧
        (∀ t x, x ∉ ball x₀ R → w (t, x) = 0) ∧
        (∀ A : Set (Space d), A ⊆ ball x₀ R →
          Tendsto (fun t => eLpNorm (fun x => w (t, x) - (0 : ℝ)) 2
            (volume.restrict A)) (𝓝[>] (t₀ - R ^ (2 * s))) (𝓝 0)) ∧
        (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
        ((⨆ t : ℝ, ⨆ (_ht : t ∈ I),
            (eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R))) ^ 2) +
          ∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) ≤
            ENNReal.ofReal (Cerr * (R ^ ((d : ℝ) + 2 * alpha) * H ^ 2 + R ^ beta * N ^ 2)) ∧
        ∃ v : {z : SpaceTime d // z ∈ D} → ℝ,
          Continuous v ∧
          (∀ᵐ z : {z : SpaceTime d // z ∈ D} ∂
            (volume : Measure (SpaceTime d)).comap
              (Subtype.val : {z : SpaceTime d // z ∈ D} → SpaceTime d),
            u z.val - w z.val = v z) ∧
          ∀ z p : {z : SpaceTime d // z ∈ D},
            |v z - v p| ≤ CH * (H + N) *
              ((‖z.val.2 - p.val.2‖ / R) ^ gamma +
                (|z.val.1 - p.val.1| / R ^ (2 * s)) ^ (gamma / (2 * s))) := by
  obtain ⟨Cf, TAU, RHO, Ch, hCf, hTAU, hTAU1, hRHO, hRHO1, hCh, hFrozen⟩ :=
    frozenReplacement_higher_parabolic_holder_closedTop_exists_of_tail hd hs0 hs1 hds
      halpha halpha2s hlambda hLambda q r hq hr hgap gamma hgamma hgammaMax
  obtain ⟨Ce, hCe, hRegional⟩ := publicWeak_actual_natural_forced_regional_energy
    hd hs0 hs1 hds hlambda hLambda q r hq hr hgap
  obtain ⟨Ct, hCt, hTail⟩ :=
    local_centeredModifiedTail_time_memLp_two hd hs0 halpha halpha2s
  let Cerr := Cf * (Ce + Ct ^ 2 + 2)
  have hCerr : 0 < Cerr := by dsimp [Cerr]; positivity
  let CH := Ch * (1 + Real.sqrt Cerr)
  have hCH : 0 < CH := by dsimp [CH]; positivity
  refine ⟨Cerr, TAU, RHO, CH, hCerr, hTAU, hTAU1, hRHO, hRHO1, hCH, ?_⟩
  intro K hK hHolder t₀ x₀ R ht₀ hx₀ hR hRsmall hparent u f hu hf M hM hbound huTail
    I Sunit H N beta D
  have hR1 : R ≤ 1 := by linarith only [hRsmall]
  have hRp : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hRparent : R ^ (2 * s) ≤ (4 * R) ^ (2 * s) :=
    Real.rpow_le_rpow hR.le (by linarith only [hR]) (by positivity)
  have hIsub : I ⊆ Ioo (-1 : ℝ) 0 := by
    intro t ht
    exact ⟨by have hh : t₀ - R ^ (2 * s) < t := ht.1; linarith only [hh, ht₀.1, hRparent, hparent],
      ht.2.trans ht₀.2⟩
  have hBsub : ball x₀ (4 * R) ⊆ ball (0 : Space d) 1 := by
    intro x hx
    have hx' : dist x x₀ < 4 * R := hx
    have hx₀' : dist x₀ (0 : Space d) < 1 / 4 := hx₀
    change dist x (0 : Space d) < 1
    calc
      dist x 0 ≤ dist x x₀ + dist x₀ 0 := dist_triangle _ _ _
      _ < 4 * R + 1 / 4 := add_lt_add hx' hx₀'
      _ < 1 := by linarith only [hRsmall]
  have hBRsub : ball x₀ R ⊆ ball (0 : Space d) 1 :=
    (ball_subset_ball (by linarith only [hR] : R ≤ 4 * R)).trans hBsub
  have huLocal := IsWeakSolution.restrict s K (Ioo (-1 : ℝ) 0) I
    (ball (0 : Space d) 1) (ball x₀ (4 * R)) u f hu isOpen_Ioo hIsub isOpen_ball hBsub
  have hfMeas : AEStronglyMeasurable f
      (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1)) := hu.2.2.2.2.1
  have hN4 := naturalFrozen_mixed_mono q r hIsub hBsub f hfMeas
  have hNL := naturalFrozen_mixed_mono q r hIsub hBRsub f hfMeas
  have hfLocal := lt_of_le_of_lt hN4 hf
  have _hfR := lt_of_le_of_lt hNL hf
  have hNLreal : (mixedLpNorm q r I (ball x₀ R) f).toReal ≤ N :=
    ENNReal.toReal_mono hf.ne hNL
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hGlobalSub : I ×ˢ (Set.univ : Set (Space d)) ⊆
      Ioo (-1 : ℝ) 0 ×ˢ (Set.univ : Set (Space d)) :=
    Set.prod_mono hIsub (Set.subset_univ _)
  have huBoundLocal := ae_restrict_of_ae_restrict_of_subset
    (Set.prod_mono hIsub (Set.Subset.refl (ball (0 : Space d) 1))) hbound
  have hSle : tailTimeNorm ∞ I s 1 (0 : Space d) u ≤ Sunit := by
    change eLpNorm (fun t => tail s 1 (0 : Space d) u t) ∞ (volume.restrict I) ≤
      eLpNorm (fun t => tail s 1 (0 : Space d) u t) ∞
        (volume.restrict (Ioo (-1 : ℝ) 0))
    exact eLpNorm_mono_measure (fun t => tail s 1 (0 : Space d) u t)
      (Measure.restrict_mono_set _ hIsub)
  have hSfinite : tailTimeNorm ∞ I s 1 (0 : Space d) u < ∞ :=
    lt_of_le_of_lt hSle huTail
  have hSreal : (tailTimeNorm ∞ I s 1 (0 : Space d) u).toReal ≤ Sunit.toReal :=
    ENNReal.toReal_mono huTail.ne hSle
  have hMH : M + (tailTimeNorm ∞ I s 1 (0 : Space d) u).toReal ≤ H :=
    add_le_add le_rfl hSreal
  have hMleH : M ≤ H := le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hH : 0 ≤ H := hM.trans hMleH
  have huMeas : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ (Set.univ : Set (Space d)))) :=
    hu.2.2.2.1.mono_measure (Measure.restrict_mono_set _ hGlobalSub)
  have ht₀' : t₀ ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith only [ht₀.1], ht₀.2⟩
  have hx₀' : x₀ ∈ ball (0 : Space d) (1 / 2) :=
    ball_subset_ball (by norm_num) hx₀
  obtain ⟨w, hwWeak, hwZero, hwTrace, hwEnergy, hwBudget, v, hvCont, hvEq, hvHolder⟩ :=
    hFrozen K hK hHolder t₀ x₀ R M ht₀' hx₀' hR hRsmall hM u f
      huLocal hfLocal huBoundLocal hSfinite
  let E := (∫⁻ t in I, fractionalEnergy s (ball x₀ (2 * R))
    (ball x₀ (2 * R)) (fun x => u (t, x)))
  have hE := hRegional t₀ x₀ R ht₀ hx₀ hR hRsmall hparent K hK u f hu hf M hM hbound huTail
  change E ≤ ENNReal.ofReal (Ce * (R ^ (d : ℝ) * H ^ 2 + R ^ beta * N ^ 2)) at hE
  have hEfinite : E < ∞ := lt_of_le_of_lt hE ENNReal.ofReal_lt_top
  have hEreal : E.toReal ≤ Ce * (R ^ (d : ℝ) * H ^ 2 + R ^ beta * N ^ 2) :=
    (ENNReal.le_ofReal_iff_toReal_le hEfinite.ne (by positivity)).mp hE
  let T : ℝ → ℝ≥0∞ := fun t => modifiedTail s alpha (ball (0 : Space d) 1) R x₀
    (fun z => u z - (⨍ y in ball x₀ R, u (t, y) ∂volume)) t
  obtain ⟨hTb, hTf, hTLp⟩ := hTail (t₀ - R ^ (2 * s)) t₀
    (by linarith only [hRp]) x₀ R M hR hM hBRsub u huMeas huBoundLocal
  have hTreal : ∀ᵐ t ∂volume.restrict I, (T t).toReal ≤ Ct * H := by
    filter_upwards [hTf, hTb] with t hfinite hb
    exact ((ENNReal.le_ofReal_iff_toReal_le hfinite.ne
      (mul_nonneg hCt.le hM)).mp hb).trans (mul_le_mul_of_nonneg_left hMleH hCt.le)
  have hTsq : Integrable (fun t => (T t).toReal ^ 2) (volume.restrict I) := by
    simpa only [Real.norm_eq_abs, sq_abs, T] using hTLp.integrable_sq
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hIreal : (volume.restrict I).real univ = R ^ (2 * s) := by
    rw [measureReal_restrict_apply_univ, Measure.real_def]
    change ((volume : Measure ℝ) (Ioo (t₀ - R ^ (2 * s)) t₀)).toReal = _
    rw [Real.volume_Ioo]
    have heq : t₀ - (t₀ - R ^ (2 * s)) = R ^ (2 * s) := by ring
    rw [heq, ENNReal.toReal_ofReal hRp.le]
  have hTint : (∫ t in I, (T t).toReal ^ 2) ≤ R ^ (2 * s) * (Ct * H) ^ 2 := by
    have hh := integral_mono_ae hTsq (integrable_const ((Ct * H) ^ 2))
      (hTreal.mono fun t ht => (sq_le_sq₀ ENNReal.toReal_nonneg (mul_nonneg hCt.le hH)).2 ht)
    simpa only [integral_const, smul_eq_mul, hIreal] using hh
  let Bactual := Cf * (R ^ (2 * alpha) * E.toReal +
    R ^ ((d : ℝ) - 2 * s + 2 * alpha) * (∫ t in I, (T t).toReal ^ 2) +
    R ^ ((d : ℝ) + 4 * s) *
      (M + (tailTimeNorm ∞ I s 1 (0 : Space d) u).toReal) ^ 2 +
    R ^ beta * (mixedLpNorm q r I (ball x₀ R) f).toReal ^ 2)
  change _ ≤ ENNReal.ofReal Bactual at hwBudget
  have hBnonneg : 0 ≤ Bactual := by
    have hi : 0 ≤ ∫ t in I, (T t).toReal ^ 2 := integral_nonneg fun _ => sq_nonneg _
    dsimp [Bactual]; positivity
  let Bupper := Cf * (R ^ (2 * alpha) * E.toReal +
    R ^ ((d : ℝ) - 2 * s + 2 * alpha) * (∫ t in I, (T t).toReal ^ 2) +
    R ^ ((d : ℝ) + 4 * s) * H ^ 2 +
    R ^ beta * (mixedLpNorm q r I (ball x₀ R) f).toReal ^ 2)
  have hBupper : Bactual ≤ Bupper := by
    have hsq := (sq_le_sq₀ (add_nonneg hM ENNReal.toReal_nonneg) hH).2 hMH
    exact mul_le_mul_of_nonneg_left
      (add_le_add
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq
          (Real.rpow_nonneg hR.le _))) le_rfl) hCf.le
  have hB : Bactual ≤ Cerr *
      (R ^ ((d : ℝ) + 2 * alpha) * H ^ 2 + R ^ beta * N ^ 2) :=
    hBupper.trans (naturalFrozen_budget (d : ℝ) s alpha beta R Cf Ce Ct H N E.toReal
      (∫ t in I, (T t).toReal ^ 2) (mixedLpNorm q r I (ball x₀ R) f).toReal
      hR hR1 halpha halpha2s hCf hCe hN ENNReal.toReal_nonneg hNLreal hEreal hTint)
  have hbeta : (d : ℝ) ≤ beta := by dsimp [beta]; linarith only [hgap]
  have hRoot := naturalFrozen_root_of_budget hR hR1 hCerr.le hH hN hBnonneg
    (by linarith only [halpha] : (d : ℝ) ≤ (d : ℝ) + 2 * alpha) hbeta hB
  have hCoefficient : Ch * (M + (tailTimeNorm ∞ I s 1 (0 : Space d) u).toReal +
      R ^ (-(d : ℝ) / 2) * Real.sqrt Bactual) ≤ CH * (H + N) := by
    dsimp [CH]
    calc
      _ ≤ Ch * (H + Real.sqrt Cerr * (H + N)) :=
        mul_le_mul_of_nonneg_left (add_le_add hMH hRoot) hCh.le
      _ ≤ _ := by nlinarith only [mul_nonneg hCh.le hN]
  refine ⟨w, hwWeak, hwZero, hwTrace, hwEnergy, ?_, v, hvCont, hvEq, ?_⟩
  · exact hwBudget.trans (ENNReal.ofReal_le_ofReal hB)
  · intro z p
    have hv := hvHolder z p
    change |v z - v p| ≤ Ch * (M + (tailTimeNorm ∞ I s 1 (0 : Space d) u).toReal +
      R ^ (-(d : ℝ) / 2) * Real.sqrt Bactual) * _ at hv
    exact hv.trans (mul_le_mul_of_nonneg_right hCoefficient (by positivity))

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
