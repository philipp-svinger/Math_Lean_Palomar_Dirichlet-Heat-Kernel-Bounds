/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.EvolutionFormDifference
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.LongJumpGain
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceEvolutionL1

/-! The endpoint bilinear gain bound for the full and short-jump
whole-space evolutions. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Variational
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

private theorem wholeSpace_hs_path_function_eq
    {d : ℕ} {s : ℝ}
    (T : HilbertTriple (Hs d s) (Lp ℝ 2 (volume : Measure (Space d))))
    (hT : T.inclusion = Hs.toL2CLM s)
    (u : Hs d s) (v : Lp ℝ 2 (volume : Measure (Space d)))
    (h : T.inclusion u = v) :
    (Hs.toL2 s u : Space d → ℝ) = (v : Space d → ℝ) := by
  have hLp : (Hs.toL2 s u : Lp ℝ 2 (volume : Measure (Space d))) = v := by
    calc
      _ = Hs.toL2CLM s u := (Hs.toL2CLM_apply s u).symm
      _ = T.inclusion u := by rw [← hT]
      _ = v := h
  exact congrArg (fun z : Lp ℝ 2 (volume : Measure (Space d)) =>
    (z : Space d → ℝ)) hLp

-- The form and reflected paths use explicit graph-to-pivot transports.
/-- The full whole-space evolution differs from the actual short-jump
evolution by at most the long-jump kernel bound times the two initial
masses and the elapsed time. -/
theorem wholeSpace_meyer_pairing_gain_bound
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {ρ : ℝ} (hρ : 0 < ρ) {a b : ℝ} (hab : a < b)
    (f g : Lp ℝ 2 (volume : Measure (Space d)))
    (hf : Integrable (f : Space d → ℝ) volume)
    (hg : Integrable (g : Space d → ℝ) volume)
    (hf0 : 0 ≤ᵐ[volume] (f : Space d → ℝ))
    (hg0 : 0 ≤ᵐ[volume] (g : Space d → ℝ)) :
    ⟪evolution (H := Lp ℝ 2 (volume : Measure (Space d)))
        (wholeSpaceEnergyTriple hd s hs0 hs1)
        (wholeSpaceKernelForm hd hs0 hs1 hK hlambda hLambda) a b hab.le f, g⟫_ℝ -
      ⟪evolution (H := Lp ℝ 2 (volume : Measure (Space d)))
        (wholeSpaceEnergyTriple hd s hs0 hs1)
        (jumpTruncatedForm hd hs0 hs1 hK hlambda hLambda hρ) a b hab.le f, g⟫_ℝ ≤
      (b - a) * (Lambda / ρ ^ ((d : ℝ) + 2 * s)) *
        (∫ x : Space d, (f : Space d → ℝ) x) *
        (∫ x : Space d, (g : Space d → ℝ) x) := by
  let T := wholeSpaceEnergyTriple hd s hs0 hs1
  let A := wholeSpaceKernelForm hd hs0 hs1 hK hlambda hLambda
  let Ashort := jumpTruncatedForm hd hs0 hs1 hK hlambda hLambda hρ
  let hKrev : IsEllipticKernel s lambda Lambda (reverseKernel a b K) :=
    IsEllipticKernel.reverse hK a b
  let Arev := wholeSpaceKernelForm hd hs0 hs1 hKrev hlambda hLambda
  have hT : T.inclusion = Hs.toL2CLM s := rfl
  have hA (t : ℝ) (v w : Hs d s) :
      A.form t v w = energyForm K t (Hs.toL2 s v) (Hs.toL2 s w) := by
    change hsKernelBilin hd hK hlambda hLambda t v w = _
    exact hsKernelBilin_apply hd hK hlambda hLambda t v w
  have hAshort (t : ℝ) (v w : Hs d s) :
      Ashort.form t v w =
        energyForm (jumpTruncatedKernel K ρ) t (Hs.toL2 s v) (Hs.toL2 s w) := by
    exact jumpTruncatedForm_apply hd hs0 hs1 hK hlambda hLambda hρ t v w
  have hArev (t : ℝ) (v w : Hs d s) :
      Arev.form t v w =
        energyForm (reverseKernel a b K) t (Hs.toL2 s v) (Hs.toL2 s w) := by
    change hsKernelBilin hd hKrev hlambda hLambda t v w = _
    exact hsKernelBilin_apply hd hKrev hlambda hLambda t v w
  have hReverse : ∀ t, reverseKernel a b K (a + b - t) = K t := by
    intro t
    funext x y
    change K (a + b - (a + b - t)) x y = K t x y
    rw [show a + b - (a + b - t) = t by ring]
  have hForm : ∀ t v w, Arev.form (a + b - t) v w = A.form t w v := by
    intro t v w
    calc
      Arev.form (a + b - t) v w =
          energyForm (reverseKernel a b K) (a + b - t)
            (Hs.toL2 s v) (Hs.toL2 s w) := hArev (a + b - t) v w
      _ = energyForm K t (Hs.toL2 s v) (Hs.toL2 s w) := by
        unfold energyForm
        rw [hReverse t]
      _ = energyForm K t (Hs.toL2 s w) (Hs.toL2 s v) :=
        energyForm_symm K t _ _
      _ = A.form t w v := (hA t w v).symm
  obtain ⟨p, q, hSections, hIntegrable, hEndpoint⟩ :=
    homogeneous_evolution_form_difference_pairing T A Ashort Arev hab hForm f g
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo a b)
  let mf : ℝ := ∫ x : Space d, (f : Space d → ℝ) x
  let mg : ℝ := ∫ x : Space d, (g : Space d → ℝ) x
  let κ : ℝ := Lambda / ρ ^ ((d : ℝ) + 2 * s)
  let C : ℝ := κ * mf * mg
  have hκ : 0 ≤ κ := by
    dsimp only [κ]
    exact div_nonneg (le_trans hlambda.le hLambda) (Real.rpow_nonneg hρ.le _)
  have hmf0 : 0 ≤ mf := by
    dsimp only [mf]
    exact integral_nonneg_of_ae hf0
  have hmg0 : 0 ≤ mg := by
    dsimp only [mg]
    exact integral_nonneg_of_ae hg0
  have hBound : ∀ᵐ t ∂μ,
      Ashort.form t (p t) (q t) - A.form t (p t) (q t) ≤ C := by
    filter_upwards [hSections] with t ht
    obtain ⟨ht, hpEq, hqEq⟩ := ht
    have hpFun : (Hs.toL2 s (p t) : Space d → ℝ) =
        (evolution (H := Lp ℝ 2 (volume : Measure (Space d))) T Ashort a t
          ht.1.le f : Space d → ℝ) :=
      wholeSpace_hs_path_function_eq T hT (p t)
        (evolution (H := Lp ℝ 2 (volume : Measure (Space d))) T Ashort a t
          ht.1.le f) hpEq
    have hqFun : (Hs.toL2 s (q t) : Space d → ℝ) =
        (evolution (H := Lp ℝ 2 (volume : Measure (Space d))) T Arev a (a + b - t)
          (by linarith only [ht.2]) g : Space d → ℝ) :=
      wholeSpace_hs_path_function_eq T hT (q t)
        (evolution (H := Lp ℝ 2 (volume : Measure (Space d))) T Arev a (a + b - t)
          (by linarith only [ht.2]) g) hqEq
    have hpContract := wholeSpace_jumpTruncated_evolution_l1_contraction
      hd hs0 hs1 hK hlambda hLambda hρ ht.1.le f hf hf0
    have hqContract := wholeSpace_full_evolution_l1_contraction (a := a) (b := a + b - t)
      hd hs0 hs1 hKrev hlambda hLambda (by linarith only [ht.2]) g hg hg0
    have hpFunAE :
        (evolution (H := Lp ℝ 2 (volume : Measure (Space d))) T Ashort a t
          ht.1.le f : Space d → ℝ) =ᵐ[volume]
        (Hs.toL2 s (p t) : Space d → ℝ) := by
      filter_upwards [] with x
      exact congrFun hpFun.symm x
    have hqFunAE :
        (evolution (H := Lp ℝ 2 (volume : Measure (Space d))) T Arev a (a + b - t)
          (by linarith only [ht.2]) g : Space d → ℝ) =ᵐ[volume]
        (Hs.toL2 s (q t) : Space d → ℝ) := by
      filter_upwards [] with x
      exact congrFun hqFun.symm x
    have hpInt : Integrable (Hs.toL2 s (p t) : Space d → ℝ) volume :=
      hpContract.2.1.congr hpFunAE
    have hqInt : Integrable (Hs.toL2 s (q t) : Space d → ℝ) volume :=
      hqContract.2.1.congr hqFunAE
    have hp0 : 0 ≤ᵐ[volume] (Hs.toL2 s (p t) : Space d → ℝ) := by
      filter_upwards [hpContract.1] with x hx
      rw [congrFun hpFun x]
      exact hx
    have hq0 : 0 ≤ᵐ[volume] (Hs.toL2 s (q t) : Space d → ℝ) := by
      filter_upwards [hqContract.1] with x hx
      rw [congrFun hqFun x]
      exact hx
    have hpMass :
        (∫ x : Space d, (Hs.toL2 s (p t) : Space d → ℝ) x) ≤ mf := by
      calc
        _ = ∫ x : Space d,
            (evolution (H := Lp ℝ 2 (volume : Measure (Space d))) T Ashort a t
              ht.1.le f : Space d → ℝ) x := by
          apply integral_congr_ae
          filter_upwards [] with x
          exact congrFun hpFun x
        _ ≤ ∫ x : Space d, (f : Space d → ℝ) x := hpContract.2.2
        _ = mf := rfl
    have hqMass :
        (∫ x : Space d, (Hs.toL2 s (q t) : Space d → ℝ) x) ≤ mg := by
      calc
        _ = ∫ x : Space d,
            (evolution (H := Lp ℝ 2 (volume : Measure (Space d))) T Arev a (a + b - t)
              (by linarith only [ht.2]) g : Space d → ℝ) x := by
          apply integral_congr_ae
          filter_upwards [] with x
          exact congrFun hqFun x
        _ ≤ ∫ x : Space d, (g : Space d → ℝ) x := hqContract.2.2
        _ = mg := rfl
    let mp : ℝ := ∫ x : Space d, (Hs.toL2 s (p t) : Space d → ℝ) x
    let mq : ℝ := ∫ x : Space d, (Hs.toL2 s (q t) : Space d → ℝ) x
    have hmq0 : 0 ≤ mq := by
      dsimp only [mq]
      exact integral_nonneg_of_ae hq0
    have hGain := jumpTruncated_sub_energyForm_le_mass_product
      hd hs0 hs1 hK hlambda hLambda hρ t (p t) (q t) hpInt hqInt hp0 hq0
    have hProduct : κ * mp * mq ≤ κ * mf * mg := by
      calc
        κ * mp * mq ≤ κ * mf * mq := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpMass hκ) hmq0
        _ ≤ κ * mf * mg :=
          mul_le_mul_of_nonneg_left hqMass (mul_nonneg hκ hmf0)
    calc
      Ashort.form t (p t) (q t) - A.form t (p t) (q t) =
          energyForm (jumpTruncatedKernel K ρ) t
            (Hs.toL2 s (p t)) (Hs.toL2 s (q t)) -
          energyForm K t (Hs.toL2 s (p t)) (Hs.toL2 s (q t)) :=
        congrArg₂ (· - ·) (hAshort t (p t) (q t)) (hA t (p t) (q t))
      _ ≤ κ * mp * mq := hGain
      _ ≤ κ * mf * mg := hProduct
      _ = C := rfl
  have hCIntegrable : Integrable (fun _ : ℝ => C) μ :=
    integrableOn_const
      (measure_Ioo_lt_top.ne : (volume : Measure ℝ) (Ioo a b) ≠ ∞)
  have hIntegralBound :
      (∫ t, Ashort.form t (p t) (q t) - A.form t (p t) (q t) ∂μ) ≤
        ∫ _t, C ∂μ :=
    integral_mono_ae hIntegrable hCIntegrable hBound
  have hRealIntegralBound :
      (∫ t in Ioo a b, Ashort.form t (p t) (q t) - A.form t (p t) (q t)) ≤
        (b - a) * C := by
    simpa only [μ, integral_const, smul_eq_mul, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] using hIntegralBound
  calc
    _ = ∫ t in Ioo a b, Ashort.form t (p t) (q t) - A.form t (p t) (q t) := by
      simpa only [T, A, Ashort] using hEndpoint
    _ ≤ (b - a) * C := hRealIntegralBound
    _ = (b - a) * (Lambda / ρ ^ ((d : ℝ) + 2 * s)) *
        (∫ x : Space d, (f : Space d → ℝ) x) *
        (∫ x : Space d, (g : Space d → ℝ) x) := by
      dsimp only [C, κ, mf, mg]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
