/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SymmetricKernelCutoffSource
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BufferedSymmetricKernelEnergyForm
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ZeroExteriorDensity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.UpperKernelPairing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms

/-! Comparison of a stationary subsolution with smoothness only on the
open comparison region. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ContDiff ENNReal

/-- A positive level of the difference furnishes a buffered nonnegative
energy test even when the subsolution is only smooth in the comparison
region. The actual comparison uses the original uncut difference. -/
theorem stationary_subsolution_le_of_buffered_level_tests
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (hTrans : ∀ x y a, K₀ (x + a) (y + a) = K₀ x y)
    (D U : Set (Space d)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hU : IsOpen U) (hUD : U ⊆ D)
    (u W : Space d → ℝ) (hu : MemHs s u) (huC : Continuous u)
    (hW : Continuous W) (hSmooth : ContDiffOn ℝ ∞ W U)
    (M : ℝ) (hM : 0 ≤ M) (hBound : ∀ x, 0 ≤ W x ∧ W x ≤ M)
    (hForm : ∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0)
    (hPoint : ∀ x ∈ U, symmetricKernelOperator (fun _ => K₀) 0 W x ≤ 0)
    (hExt : ∀ x ∉ U, W x ≤ u x) : ∀ x, W x ≤ u x := by
  let K : Kernel d := fun _ => K₀
  have hDiff : Continuous (fun x => W x - u x) := hW.sub huC
  have hWAbs : ∀ x, |W x| ≤ M := fun x => (abs_of_nonneg (hBound x).1).symm ▸ (hBound x).2
  have hLevels (ε : ℝ) (hε : 0 < ε) : ∀ x, W x - u x ≤ ε := by
    let S := {x | ε < W x - u x}
    have hS : IsOpen S := isOpen_lt continuous_const hDiff
    have hSU : closure S ⊆ U := by
      intro x hx
      have hFit : ε ≤ W x - u x := closure_minimal
        (s := S) (t := {x | ε ≤ W x - u x}) (fun y hy => (show ε < W y - u y from hy).le)
        (isClosed_le continuous_const hDiff) hx
      by_contra hn
      linarith only [hExt x hn, hFit, hε]
    have hSD : S ⊆ D := (subset_closure.trans hSU).trans hUD
    have hSb : Bornology.IsBounded S := hDb.subset hSD
    obtain ⟨r, V, η, -, _, hSV, _, _, hη, hηOne, hP, hPcomp, _, _⟩ :=
      exists_buffered_smooth_spatial_data hd hs hs₁ S U hS.measurableSet hSb hU hSU
        W hW hSmooth M hM hWAbs
    let P (x : Space d) := η x * W x
    have hPExact (x : Space d) (hx : x ∈ S) : P x = W x := by
      simp only [P, hηOne x (hSV (subset_closure hx)), one_mul]
    have hPLe (x : Space d) : P x ≤ W x := mul_le_of_le_one_left (hBound x).1 (hη x).2
    let p (x : Space d) := levelPositivePart ε (P x - u x)
    have hp : MemHs s p :=
      ((memHs_of_contDiff_compact hd hs hs₁ P hP hPcomp).sub s hu).levelPositivePart s hε.le
    have hpExact (x : Space d) : p x = levelPositivePart ε (W x - u x) := by
      by_cases hx : x ∈ S
      · change levelPositivePart ε (P x - u x) = _
        rw [hPExact x hx]
      · have hLe : W x - u x ≤ ε := le_of_not_gt hx
        change max (P x - u x - ε) 0 = max (W x - u x - ε) 0
        rw [max_eq_right (by linarith only [hLe, hPLe x]), max_eq_right (by linarith only [hLe])]
    have hpZero (x : Space d) (hx : x ∉ S) : p x = 0 := by
      rw [hpExact, levelPositivePart, max_eq_right (by
        have h : W x - u x ≤ ε := le_of_not_gt hx
        linarith only [h])]
    have hpZeroAE : p =ᵐ[volume.restrict Sᶜ] 0 :=
      ae_restrict_of_forall_mem hS.measurableSet.compl hpZero
    have hSupp : Function.support p ⊆ D := by
      intro x hx
      by_contra hn
      exact hx (hpZero x (fun hh => hn (hSD hh)))
    let q := HsZero.ofMemHs_support s D hD.measurableSet p hp hSupp
    have hq : (Hs.toL2 s (q : Hs d s) : Space d → ℝ) =ᵐ[volume] p :=
      Hs.ofMemHs_ae s p hp
    have huForm : energyForm K 0 u p = 0 :=
      (energyForm_congr_ae K 0 EventuallyEq.rfl hq).symm.trans (hForm q)
    obtain ⟨hWLoc, _, hPair⟩ := buffered_energyForm_eq_symmetricKernelOperator_pairing
      hd hs hs₁ hlower hupper K₀ hK hTrans S U hS.measurableSet hSb hU hSU
      W hW hSmooth M hM hWAbs
    obtain ⟨_, hId⟩ := hPair p hp hpZeroAE
    have hWF : energyForm K 0 W p ≤ 0 := by
      have hInt : (∫ x in S, p x * symmetricKernelOperator K 0 W x) ≤ 0 :=
        integral_nonpos_of_ae (by
          filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
          exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
            (hPoint x (hSU (subset_closure hx))))
      linarith only [hInt, hId]
    have hWInt := localEnergy_supported_pair_integrable_upper (K := K) (s := s) S hS.measurableSet
      (hlower.le.trans hupper) 0 (kernel_measurable_fixedTime hK 0)
      (fun x y hxy => (hK.2.2 0 x y hxy).2) W p hWLoc hp hpZeroAE
    have hU := energyIntegrand_integrable hd hK hlower hupper 0 u p hu hp
    have hpp := energyIntegrand_integrable hd hK hlower hupper 0 p p hp hp
    have hMono : (∫ z, energyIntegrand K 0 p p z) ≤
        ∫ z, energyIntegrand K 0 W p z - energyIntegrand K 0 u p z := by
      apply integral_mono hpp (hWInt.sub hU)
      intro z
      have hi := levelPositivePart_increment ε (W z.1 - u z.1) (W z.2 - u z.2)
      simp only [Pi.sub_apply, energyIntegrand]
      rw [hpExact z.1, hpExact z.2]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hi)
        (ENNReal.toReal_nonneg : 0 ≤ (K 0 z.1 z.2).toReal)]
    have hRepr (v : Space d → ℝ) (hv : Integrable (energyIntegrand K 0 v p)) :
        energyForm K 0 v p = (1 / 2 : ℝ) * ∫ z, energyIntegrand K 0 v p z := by
      unfold energyForm
      rw [integral_space_pair_eq_iterated _ hv]
      rfl
    rw [integral_sub hWInt hU] at hMono
    have hNonpos : energyForm K 0 p p ≤ 0 := by
      linarith only [hMono, hRepr W hWInt, hRepr u hU, hRepr p hpp, huForm, hWF]
    obtain ⟨c, hc, hCoercive⟩ := kernel_uniform_coercivity hd hs D hD hDb hK hlower hupper
    have hC := hCoercive 0 q
    rw [kernelBilin_apply] at hC
    change c * ‖q‖ ^ 2 ≤ energyForm K 0 (Hs.toL2 s (q : Hs d s))
      (Hs.toL2 s (q : Hs d s)) at hC
    rw [energyForm_congr_ae K 0 hq hq] at hC
    have hQZero : q = 0 := by
      apply norm_eq_zero.mp
      by_contra hn
      have hPos := mul_pos hc (sq_pos_of_ne_zero hn)
      linarith only [hC, hPos, hNonpos]
    have hpAE : p =ᵐ[volume] 0 := by
      have h := hq.symm
      rw [hQZero] at h
      exact h.trans (show ((0 : Lp ℝ 2 (volume : Measure (Space d))) : Space d → ℝ)
        =ᵐ[volume] 0 from Lp.coeFn_zero ℝ 2 volume)
    have hpC : Continuous p := (levelPositivePart_lipschitz ε).continuous.comp
      (hP.continuous.sub huC)
    have hpAll : p = 0 := Measure.eq_of_ae_eq hpAE hpC continuous_const
    intro x
    have hZ := congrFun hpAll x
    rw [hpExact] at hZ
    have hh := le_max_left (W x - u x - ε) 0
    change max (W x - u x - ε) 0 = 0 at hZ
    linarith only [hZ, hh]
  intro x
  by_contra! h
  have hε : 0 < (W x - u x) / 2 := by linarith only [h]
  linarith only [hLevels _ hε x, h]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
