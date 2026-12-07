/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.ConvexIdentity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePotentialOrder
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.LevelPotential
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TruncationContinuity

/-! Markov positivity for the actual continuous trace of a homogeneous
whole-space kernel evolution. No positivity follows merely from contraction. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal Interval InnerProductSpace

private theorem homogeneous_potential_nonincrease
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    {a b : ℝ} (hab : a < b)
    (P : V → V) (hP : Continuous P) (hbound : ∀ v, ‖P v‖ ≤ ‖v‖)
    (PH : H → H) (hPH : LipschitzWith 1 PH) (hPH0 : PH 0 = 0)
    (J : H → ℝ) (hJcont : Continuous J)
    (hJ : ∀ x, HasFDerivAt J (innerSL ℝ (PH x)) x)
    (hcompat : ∀ v, T.inclusion (P v) = PH (T.inclusion v))
    (hsign : ∀ t v, 0 ≤ A.form t v (P v))
    {h₀ : H} {U : Lp V 2 (timeAverageMeasure a b)}
    {G : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)} {h : ℝ → H}
    (hs : IsParabolicSolution T A a b 0 h₀ U G h) :
    ∀ t ∈ Icc a b, J (h t) ≤ J h₀ := by
  -- The measure is normalized on a universally quantified raw statement,
  -- before any supplied energy path is substituted into that statement.
  have hopen : ∀ (u : Lp V 2 (timeAverageMeasure a b))
      (g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (q : ℝ → H),
      (∀ (η : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) η → HasCompactSupport η →
        tsupport η ⊆ Ioo a b → ∀ v : V,
        -(∫ t, deriv η t * T.pivot (T.inclusion (u t)) v ∂timeAverageMeasure a b) =
          ∫ t, η t * g t v ∂timeAverageMeasure a b) →
      g = 0 - A.timeAction (timeAverageMeasure a b) u →
      ContinuousOn q (Icc a b) →
      q =ᵐ[timeAverageMeasure a b] (fun t => T.inclusion (u t)) → q a = h₀ →
      ∀ t ∈ Icc a b, J (q t) ≤ J h₀ := by
    rw [timeAverageMeasure_eq_open a b]
    intro u g q hd he hh hae hi t ht
    have hmix : IsParabolicSolutionL1H T A a b 0 (fun _ => 0) h₀ u g q := by
      refine ⟨integrable_zero _ _ _, ?_, ?_, hh, hae, hi⟩
      · intro η hη hc hsupport v
        simpa only [_root_.add_apply, HilbertTriple.pivot_apply,
          inner_zero_left, add_zero] using
          hd η hη hc hsupport v
      · rw [he]
        simp only [zero_sub, neg_add_cancel]
    have hb := hmix.potential_balance hab P hP hbound PH hPH hPH0 J hJcont hJ
      hcompat a t ⟨le_rfl, hab.le⟩ ht ht.1
    have hz : (∫ τ in a..t,
        (0 : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) τ (P (u τ))) = 0 := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      apply integral_eq_zero_of_ae
      have hsub : Ioo a t ⊆ Ioo a b := fun _ hx => ⟨hx.1, hx.2.trans_le ht.2⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
        (Lp.coeFn_zero (E := V →L[ℝ] ℝ) (p := 2)
          (μ := volume.restrict (Ioo a b)))] with τ hτ
      exact congrArg (fun L : V →L[ℝ] ℝ => L (P (u τ))) hτ
    have hn : 0 ≤ ∫ τ in a..t, A.formOperator τ (u τ) (P (u τ)) :=
      intervalIntegral.integral_nonneg ht.1 (fun τ _ => hsign τ (u τ))
    simp only [hi, hz, inner_zero_left, intervalIntegral.integral_zero, add_zero] at hb
    linarith only [hb, hn]
  exact hopen U G h hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2

/-- Kernel Markov testing preserves nonpositive initial data for the same
continuous global trace. The physical form identity is the only additional
form input; no elliptic lower bound is used by this sign argument. -/
theorem wholeSpace_kernel_solution_nonpositive
    {d : ℕ} (hd : 0 < d) {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b)
    (A : MeasurableEnergyForm (wholeSpaceEnergyTriple hd s hs0 hs1))
    (K : Kernel d)
    (hA : ∀ t v w, A.form t v w = energyForm K t (Hs.toL2 s v) (Hs.toL2 s w))
    {h₀ : Lp ℝ 2 (volume : Measure (Space d))}
    {U : Lp (Hs d s) 2 (timeAverageMeasure a b)}
    {G : Lp (Hs d s →L[ℝ] ℝ) 2 (timeAverageMeasure a b)}
    {h : ℝ → Lp ℝ 2 (volume : Measure (Space d))}
    (hs : IsParabolicSolution (wholeSpaceEnergyTriple hd s hs0 hs1) A a b 0 h₀ U G h)
    (hinit : (h₀ : Space d → ℝ) ≤ᵐ[volume] 0) :
    ∀ t ∈ Icc a b, (h t : Space d → ℝ) ≤ᵐ[volume] 0 := by
  let P : Hs d s → Hs d s := fun v => Hs.ofMemHs s
    (positivePart ∘ Hs.toL2 s v) ((Hs.memHs_rep s v).positivePart s)
  have hP : Continuous P := positivePart_hs_continuous s
  have hbound : ∀ v, ‖P v‖ ≤ ‖v‖ := fun v =>
    hs_comp_lipschitz_norm_le s positivePart_lipschitz (by simp [positivePart]) v
  have hPH0 : positivePartL2 (0 : Lp ℝ 2 (volume : Measure (Space d))) = 0 := by
    exact Lp.ext (by
      filter_upwards [positivePartL2_ae (0 : Lp ℝ 2 (volume : Measure (Space d))),
        Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure (Space d)))] with x hx hz
      simpa only [hz, Pi.zero_apply, max_self] using hx)
  have hcompat : ∀ v, (wholeSpaceEnergyTriple hd s hs0 hs1).inclusion (P v) =
      positivePartL2 ((wholeSpaceEnergyTriple hd s hs0 hs1).inclusion v) := by
    intro v
    apply Lp.ext
    exact (Hs.ofMemHs_ae s _ ((Hs.memHs_rep s v).positivePart s)).trans
      (positivePartL2_ae (Hs.toL2 s v)).symm
  have hsign : ∀ t v, 0 ≤ A.form t v (P v) := by
    intro t v
    rw [hA]
    have hp : (Hs.toL2 s (P v) : Space d → ℝ) =ᵐ[volume]
        (fun x => positivePart ((Hs.toL2 s v) x)) := Hs.ofMemHs_ae s _ _
    exact (energyForm_positivePart_nonneg K t (Hs.toL2 s v)).trans_eq
      (energyForm_congr_ae K t EventuallyEq.rfl hp.symm)
  have hmono := homogeneous_potential_nonincrease
    (wholeSpaceEnergyTriple hd s hs0 hs1) A hab P hP hbound
    positivePartL2 positivePartL2_lipschitz hPH0 positivePartPotential
    contDiff_positivePartPotential.continuous hasFDerivAt_positivePartPotential
    hcompat hsign hs
  have hzero := (positivePartPotential_eq_zero_iff h₀).mpr hinit
  intro t ht
  apply (positivePartPotential_le_zero_iff (h t)).mp
  exact (hmono t ht).trans_eq hzero

/-- Nonnegative initial data stay nonnegative in the actual continuous trace,
by applying the kernel positive-part argument to the reflected homogeneous
solution. This applies to the unshifted full and jump-truncated forms. -/
theorem wholeSpace_kernel_solution_nonnegative
    {d : ℕ} (hd : 0 < d) {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b)
    (A : MeasurableEnergyForm (wholeSpaceEnergyTriple hd s hs0 hs1))
    (K : Kernel d)
    (hA : ∀ t v w, A.form t v w = energyForm K t (Hs.toL2 s v) (Hs.toL2 s w))
    {h₀ : Lp ℝ 2 (volume : Measure (Space d))}
    {U : Lp (Hs d s) 2 (timeAverageMeasure a b)}
    {G : Lp (Hs d s →L[ℝ] ℝ) 2 (timeAverageMeasure a b)}
    {h : ℝ → Lp ℝ 2 (volume : Measure (Space d))}
    (hs : IsParabolicSolution (wholeSpaceEnergyTriple hd s hs0 hs1) A a b 0 h₀ U G h)
    (hinit : 0 ≤ᵐ[volume] (h₀ : Space d → ℝ)) :
    ∀ t ∈ Icc a b, 0 ≤ᵐ[volume] (h t : Space d → ℝ) := by
  have hneg : IsParabolicSolution (wholeSpaceEnergyTriple hd s hs0 hs1) A a b
      0 (-h₀) (-U) (-G) (fun t => -h t) := by
    simpa only [smul_zero, neg_one_smul] using hs.smul (-1 : ℝ)
  have hini : ((-h₀ : Lp ℝ 2 (volume : Measure (Space d))) : Space d → ℝ)
      ≤ᵐ[volume] 0 := by
    filter_upwards [hinit, Lp.coeFn_neg h₀] with x hx hn
    change (-h₀ : Lp ℝ 2 (volume : Measure (Space d))) x ≤ 0
    rw [hn]
    exact neg_nonpos.mpr hx
  have hn := wholeSpace_kernel_solution_nonpositive hd hs0 hs1 hab A K hA hneg hini
  intro t ht
  filter_upwards [hn t ht, Lp.coeFn_neg (h t)] with x hx he
  rw [he] at hx
  exact neg_nonpos.mp hx

/-- The actual continuous whole-space trace stays below a nonnegative constant
when its initial datum does. This uses only nonnegativity of the literal
kernel, through the monotone level truncation in the potential balance. -/
theorem wholeSpace_kernel_solution_le_const
    {d : ℕ} (hd : 0 < d) {s a b k : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) (hk : 0 ≤ k)
    (A : MeasurableEnergyForm (wholeSpaceEnergyTriple hd s hs0 hs1))
    (K : Kernel d)
    (hA : ∀ t v w, A.form t v w = energyForm K t (Hs.toL2 s v) (Hs.toL2 s w))
    {h₀ : Lp ℝ 2 (volume : Measure (Space d))}
    {U : Lp (Hs d s) 2 (timeAverageMeasure a b)}
    {G : Lp (Hs d s →L[ℝ] ℝ) 2 (timeAverageMeasure a b)}
    {h : ℝ → Lp ℝ 2 (volume : Measure (Space d))}
    (hs : IsParabolicSolution (wholeSpaceEnergyTriple hd s hs0 hs1) A a b 0 h₀ U G h)
    (hinit : (h₀ : Space d → ℝ) ≤ᵐ[volume] (fun _ => k)) :
    ∀ t ∈ Icc a b, ((h t : Space d → ℝ) ≤ᵐ[volume] (fun _ => k)) := by
  let P : Hs d s → Hs d s := fun v => Hs.ofMemHs s
    (levelPositivePart k ∘ Hs.toL2 s v)
    ((Hs.memHs_rep s v).levelPositivePart s hk)
  have hP : Continuous P := levelPositivePart_hs_continuous s k hk
  have hbound : ∀ v, ‖P v‖ ≤ ‖v‖ := fun v =>
    hs_comp_lipschitz_norm_le s (levelPositivePart_lipschitz k)
      (levelPositivePart_zero hk) v
  have hPH0 : levelPositivePartL2 hk
      (0 : Lp ℝ 2 (volume : Measure (Space d))) = 0 := by
    apply Lp.ext
    filter_upwards [levelPositivePartL2_ae hk
      (0 : Lp ℝ 2 (volume : Measure (Space d))),
      Lp.coeFn_zero (E := ℝ) (p := 2)
        (μ := (volume : Measure (Space d)))] with x hx hz
    calc
      _ = levelPositivePart k ((0 : Lp ℝ 2 (volume : Measure (Space d))) x) := hx
      _ = 0 := by rw [hz]; exact levelPositivePart_zero hk
      _ = _ := hz.symm
  have hcompat : ∀ v, (wholeSpaceEnergyTriple hd s hs0 hs1).inclusion (P v) =
      levelPositivePartL2 hk ((wholeSpaceEnergyTriple hd s hs0 hs1).inclusion v) := by
    intro v
    apply Lp.ext
    exact (Hs.ofMemHs_ae s _ ((Hs.memHs_rep s v).levelPositivePart s hk)).trans
      (levelPositivePartL2_ae hk (Hs.toL2 s v)).symm
  have hsign : ∀ t v, 0 ≤ A.form t v (P v) := by
    intro t v
    rw [hA]
    have hpart : (Hs.toL2 s (P v) : Space d → ℝ) =ᵐ[volume]
        (fun x => levelPositivePart k ((Hs.toL2 s v) x)) :=
      Hs.ofMemHs_ae s _ ((Hs.memHs_rep s v).levelPositivePart s hk)
    have hnonneg : 0 ≤ energyForm K t (Hs.toL2 s v)
        (fun x => levelPositivePart k ((Hs.toL2 s v) x)) := by
      unfold energyForm
      apply mul_nonneg (by norm_num)
      apply integral_nonneg
      intro x
      apply integral_nonneg
      intro y
      have hinc := levelPositivePart_increment k
        ((Hs.toL2 s v) x) ((Hs.toL2 s v) y)
      exact mul_nonneg
        ((sq_nonneg _).trans hinc) ENNReal.toReal_nonneg
    exact hnonneg.trans_eq
      (energyForm_congr_ae K t Filter.EventuallyEq.rfl hpart.symm)
  have hmono := homogeneous_potential_nonincrease
    (wholeSpaceEnergyTriple hd s hs0 hs1) A hab P hP hbound
    (levelPositivePartL2 hk) (levelPositivePartL2_lipschitz hk) hPH0
    (levelPositivePartPotential hk)
    (contDiff_levelPositivePartPotential hk).continuous
    (hasFDerivAt_levelPositivePartPotential hk) hcompat hsign hs
  have hzeroL2 : levelPositivePartL2 hk h₀ = 0 := by
    apply Lp.ext
    filter_upwards [levelPositivePartL2_ae hk h₀, hinit,
      Lp.coeFn_zero (E := ℝ) (p := 2)
        (μ := (volume : Measure (Space d)))] with x hx hinitx hz
    have hkx : h₀ x ≤ k := by simpa using hinitx
    have hval : levelPositivePart k (h₀ x) = 0 := by
      unfold levelPositivePart
      exact max_eq_right (sub_nonpos.mpr hkx)
    exact hx.trans (hval.trans hz.symm)
  have hzero : levelPositivePartPotential hk h₀ = 0 := by
    simp [levelPositivePartPotential, hzeroL2]
  intro t ht
  have hpotential_le : levelPositivePartPotential hk (h t) ≤ 0 := by
    exact (hmono t ht).trans_eq hzero
  have hpotential_nonneg : 0 ≤ levelPositivePartPotential hk (h t) :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have hpotential_zero : levelPositivePartPotential hk (h t) = 0 :=
    le_antisymm hpotential_le hpotential_nonneg
  have hzero_t : levelPositivePartL2 hk (h t) = 0 := by
    have hnorm_sq : ‖levelPositivePartL2 hk (h t)‖ ^ 2 = 0 := by
      have hp := hpotential_zero
      change (1 / 2 : ℝ) * ‖levelPositivePartL2 hk (h t)‖ ^ 2 = 0 at hp
      exact (mul_eq_zero.mp hp).resolve_left (by norm_num)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
  filter_upwards [levelPositivePartL2_ae hk (h t),
    Lp.eq_zero_iff_ae_eq_zero.mp hzero_t] with x hx hz
  have hpart : levelPositivePart k (h t x) = 0 := hx.symm.trans hz
  have hdiff : h t x - k ≤ 0 := by
    have hle := le_max_left (h t x - k) (0 : ℝ)
    change h t x - k ≤ levelPositivePart k (h t x) at hle
    rw [hpart] at hle
    exact hle
  change h t x ≤ k
  linarith

end MathLeanDirichletHeatKernelBounds.Internal.Variational
