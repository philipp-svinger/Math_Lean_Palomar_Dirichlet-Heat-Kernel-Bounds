/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.EvolutionCutoffTransport
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpacePublicBridge
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedDualL1Testing
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEnergyEvolution
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedLevelData
import MathLeanDirichletHeatKernelBounds.Internal.Interior.GivenCutoffLevelTrace

/-! Positive-level testing of the actual whole-space evolution after a spatial cutoff. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational Interior
open scoped ENNReal NNReal InnerProductSpace

private theorem intervalIntegral_eq_neg_of_ae_on_larger_interval
    {a b r t : ℝ} (har : a ≤ r) (hrt : r ≤ t) (htb : t ≤ b) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] fun z => -g z) :
    (∫ z in r..t, f z) = -(∫ z in r..t, g z) := by
  simp only [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
  rw [← integral_neg]
  exact integral_congr_ae
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo har htb) h)

/-- The actual whole-space evolution has the closed positive-level balance
for every supported smooth Lipschitz cutoff. The time argument requires
only the kernel upper bound and the actual evolution form. It therefore
applies to the finite-range truncation. -/
theorem wholeSpace_evolution_cutoff_level_balances_exist
    {d : ℕ} (hd : 0 < d) {s upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b)
    (K : Kernel d) (hUpper : 0 ≤ upper)
    (hKm : Measurable (fun z : ℝ × Space d × Space d => K z.1 z.2.1 z.2.2))
    (hKU : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (upper / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (A : MeasurableEnergyForm (wholeSpaceEnergyTriple hd s hs hs₁))
    (hA : ∀ t v w, A.form t v w = energyForm K t (Hs.toL2 s v) (Hs.toL2 s w))
    (f : Lp ℝ 2 (volume : Measure (Space d))) :
    let T := wholeSpaceEnergyTriple hd s hs hs₁
    let I := Ioo a b
    ∃ (u : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 (volume : Measure (Space d))),
      (∀ D : Set (Space d), IsOpen D → Bornology.IsBounded D →
        IsWeakSolution s K I D u 0) ∧
      ContinuousOn h (Icc a b) ∧
      (∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 volume,
        hm.toLp (fun x => u (t, x)) = h t) ∧
      (∀ t, ∀ ht : t ∈ Icc a b, h t = evolution T A a t ht.1 f) ∧
      (∀ᵐ t ∂volume.restrict I, MemHs s (fun x => u (t, x))) ∧
      ∀ (x₀ : Space d) (r₀ r₁ R : ℝ), 0 < r₀ → r₀ < r₁ → r₁ < R →
        ∀ (ξ : Space d → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) ξ →
        (∀ x, ξ x ∈ Icc (0 : ℝ) 1) → tsupport ξ ⊆ ball x₀ r₀ →
        ∀ (L : ℝ≥0), LipschitzWith L ξ → ∀ k : ℝ, 0 ≤ k →
        let E := ball x₀ r₁
        let w (z : SpaceTime d) := ξ z.2 * levelPositivePart k (u z)
        let F (t : ℝ) := energyForm K t (fun x => u (t, x))
          (fun x => ξ x ^ 2 * levelPositivePart k (u (t, x)))
        ∃ (H : ℝ → Lp ℝ 2 (volume.restrict E)) (P : ParabolicEnergy d s E I),
          ContinuousOn H (Icc a b) ∧
          (∀ᵐ t ∂volume.restrict I, (H t : Space d → ℝ) =ᵐ[volume.restrict E]
            fun x => ξ x * (u (t, x) - k)) ∧
          (∀ᵐ t ∂volume.restrict I, (positivePartL2 (H t) : Space d → ℝ)
            =ᵐ[volume.restrict E] fun x => w (t, x)) ∧
          ParabolicEnergy.Represents P w ∧
          Integrable F (volume.restrict I) ∧
          ∀ c e : ℝ, a ≤ c → c ≤ e → e ≤ b →
            positivePartPotential (H e) - positivePartPotential (H c) +
              (∫ t in c..e, F t) = 0 := by
  intro T I
  obtain ⟨p, h, hEq, hH, hTrace, _, hEvolution⟩ :=
    parabolicSolve_open_homogeneous_path T A hab f
  let U := p.val.1
  let G := p.val.2
  have hTime : HasEnergyTimeDerivative T I U G := p.property
  have hInc : h =ᵐ[volume.restrict I] (fun t => Hs.toL2 s (U t)) := hTrace
  have hEquation : ∀ᵐ t ∂volume.restrict I, ∀ v : Hs d s,
      G t v + energyForm K t (Hs.toL2 s (U t)) (Hs.toL2 s v) = 0 := by
    filter_upwards [hEq, Lp.coeFn_zero (Hs d s →L[ℝ] ℝ) 2 (volume.restrict I)]
      with t ht hZero
    intro v
    calc
      _ = G t v + A.form t (U t) v := congrArg (G t v + ·) (hA t (U t) v).symm
      _ = 0 := (ht v).trans (congrArg (fun g : Hs d s →L[ℝ] ℝ => g v) hZero)
  obtain ⟨u, huMeas, huSec, _, huWeak, _⟩ :=
    wholeSpace_energyPath_with_public_pieces hd hs hs₁ hab K hUpper hKm hKU U G h hH hInc
      (fun η hη hηc hηI v => hTime η hη hηc hηI v) hEquation
  have hRep : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s (U t) : Space d → ℝ) =ᵐ[volume] fun x => u (t, x) := by
    filter_upwards [hInc] with t ht
    obtain ⟨hm, he⟩ := huSec t
    exact (he.trans ht) ▸ hm.coeFn_toLp
  have hMemHs : ∀ᵐ t ∂volume.restrict I, MemHs s (fun x => u (t, x)) := by
    filter_upwards [hRep] with t ht
    have hU := (memHs_iff_memLp_gagliardo s _).mp (Hs.memHs_rep s (U t))
    exact (memHs_iff_memLp_gagliardo s _).mpr
      ⟨hU.1.ae_eq ht, hU.2.ae_eq (gagliardoDifference_congr_ae s ht)⟩
  refine ⟨u, h, huWeak, hH, huSec, hEvolution, hMemHs, ?_⟩
  intro x₀ r₀ r₁ R hr₀ h01 h1R ξ hξ hξrange hξsupp L hξlip k hk E w F
  let N := ball x₀ R
  have hN : IsOpen N := isOpen_ball
  have hE : IsOpen E := isOpen_ball
  have hξZero (x : Space d) (hx : x ∉ E) : ξ x = 0 := by
    apply Function.notMem_support.mp
    intro hx'
    exact hx (ball_subset_ball h01.le (hξsupp (subset_tsupport ξ hx')))
  have hξBound (x : Space d) : |ξ x| ≤ 1 := by
    rw [abs_of_nonneg (hξrange x).1]
    exact (hξrange x).2
  have hZeroN : u =ᵐ[volume.restrict (I ×ˢ (N \ N))] 0 := by
    simp only [sdiff_self, prod_empty, Measure.restrict_empty, ae_zero]
    exact Filter.eventually_bot
  have hReg := publicWeak_localZero_regionalData hd hs a b K N N u (fun _ => 0)
    (huWeak N hN isBounded_ball) hN.measurableSet hZeroN
  have hZero : u =ᵐ[volume.restrict (I ×ˢ (N \ univ))] 0 := by
    simp only [sdiff_univ, prod_empty, Measure.restrict_empty, ae_zero]
    exact Filter.eventually_bot
  obtain ⟨_, _, hPhys, hL2, hEnergy, hTail, hExterior, hPositive⟩ :=
    nestedCutoff_level_physicalData hd hs hs₁ a b univ MeasurableSet.univ x₀ r₀ r₁ R
      hr₀ h01 h1R ξ hξ hξrange hξsupp L hξlip u huMeas hReg.1 hReg.2.1 hZero k hk
  let S := energyTriple hd s hs hs₁ E hE
  let Rmap := LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 E
  let M := Rmap.comp (boundedLipschitzMulL2CLM ξ 1 hξBound hξlip)
  let C := (boundedLipschitzMulHsCLM hd hs hs₁ ξ 1 hξBound hξlip).comp (HsZero d s E).subtypeL
  obtain ⟨_, hPivot⟩ :=
    boundedLipschitz_cutoff_energy_maps hd hs hs₁ E hE ξ 1 hξBound hξlip hξZero
  let DM : (Hs d s →L[ℝ] ℝ) →L[ℝ] (HsZero d s E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (HsZero d s E) (Hs d s) ℝ).flip C
  let g := DM.compLp G
  let hbase : ℝ → Lp ℝ 2 (volume.restrict E) := fun t => M (h t)
  have hBaseCont : ContinuousOn hbase (Icc a b) := M.continuous.comp_continuousOn hH
  have hBaseRep : ∀ᵐ t ∂volume.restrict I,
      (hbase t : Space d → ℝ) =ᵐ[volume.restrict E] fun x => ξ x * u (t, x) := by
    have hM (t : ℝ) : (hbase t : Space d → ℝ) =ᵐ[volume.restrict E]
        fun x => ξ x * h t x :=
      (LpToLpRestrictCLM_coeFn ℝ E (boundedLipschitzMulL2CLM ξ 1 hξBound hξlip (h t))).trans
        (boundedLipschitzMulL2CLM_ae ξ 1 hξBound hξlip (h t)).restrict
    exact ae_of_all _ fun t => by
      obtain ⟨hm, he⟩ := huSec t
      have ht : (h t : Space d → ℝ) =ᵐ[volume] fun x => u (t, x) := he ▸ hm.coeFn_toLp
      exact (hM t).trans (ht.restrict.mono fun x hx => congrArg (ξ x * ·) hx)
  obtain ⟨_, H, _, _, hHCont, hHRep, hHPos, hHShift⟩ :=
    givenCutoff_level_trace hd hs hs₁ a b hab E hE isBounded_ball ξ
      hξ.continuous.measurable hξrange k u hbase hBaseCont hBaseRep
  have hWeak (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η) (hηc : HasCompactSupport η)
      (hηI : tsupport η ⊆ I) (v : HsZero d s E) :
      -(∫ t in I, deriv η t * S.pivot (H t) v) =
        (∫ t in I, η t * g t v) + (∫ t in I, η t *
          ⟪(0 : Lp ℝ 2 (volume.restrict E)), HsZero.toL2Domain s E v⟫_ℝ) := by
    have hShift : -(∫ t in I, deriv η t * S.pivot (H t) v) =
        -(∫ t in I, deriv η t * S.pivot (hbase t) v) := hHShift η hη hηI v
    have hLeft : (∫ t in I, deriv η t * S.pivot (hbase t) v) =
        ∫ t in I, deriv η t * T.pivot (T.inclusion (U t)) (C v) := by
      apply integral_congr_ae
      filter_upwards [hTrace] with t ht
      have hLocal : S.pivot (hbase t) v = T.pivot (h t) (C v) := hPivot (h t) v
      exact congrArg (deriv η t * ·)
        (hLocal.trans (congrArg
          (fun z : Lp ℝ 2 (volume : Measure (Space d)) => T.pivot z (C v)) ht))
    have hRight : (∫ t in I, η t * G t (C v)) = ∫ t in I, η t * g t v := by
      apply integral_congr_ae
      filter_upwards [ContinuousLinearMap.coeFn_compLp DM G] with t ht
      exact congrArg (fun D : HsZero d s E →L[ℝ] ℝ => η t * D v) ht.symm
    refine hShift.trans ((congrArg Neg.neg hLeft).trans
      ((hTime η hη hηc hηI (C v)).trans (hRight.trans ?_)))
    simp only [inner_zero_left, mul_zero, integral_zero, add_zero]
  have hL2E := hL2.mono_measure
    (Measure.restrict_mono_set _ (prod_mono_right (subset_univ E)))
  have hEnergyE := (lintegral_mono fun t => fractionalEnergy_mono s
    (fun x => ξ x * (u (t, x) - k)) (subset_univ E) Subset.rfl).trans_lt hEnergy
  have hExterior' : (fun z : SpaceTime d => ξ z.2 * (u z - k))
      ≤ᵐ[volume.restrict (I ×ˢ Eᶜ)] 0 := by
    simpa only [univ_inter] using hExterior
  obtain ⟨P, hP, _, hDualInt, _, hBalance⟩ :=
    orderedTimeMollify_positivePart_dualL1_balance_all_endpoints hd s a b hs hs₁ hab E hE
      (fun z => ξ z.2 * (u z - k)) hPhys hL2E hEnergyE hTail hExterior'
      H hHCont hHRep g (fun _ => 0) (integrable_zero _ _ _) hWeak
  have hPRep : ParabolicEnergy.Represents P w :=
    ⟨hP.1.congr (Eventually.of_forall hPositive),
      hP.2.mono (fun t ht => ht.trans (Eventually.of_forall fun x => hPositive (t, x)))⟩
  have hPair : ∀ᵐ t ∂volume.restrict I, g t (P.val.1 t) = -F t := by
    filter_upwards [ContinuousLinearMap.coeFn_compLp DM G, hEquation, hRep, hPRep.2]
      with t hgt hEqt hUt hPt
    let v := P.val.1 t
    have hTest : (Hs.toL2 s (C v) : Space d → ℝ) =ᵐ[volume]
        fun x => ξ x ^ 2 * levelPositivePart k (u (t, x)) := by
      have hm := boundedLipschitzMulHsCLM_ae hd hs hs₁ ξ 1 hξBound hξlip (v : Hs d s)
      change (Hs.toL2 s (v : Hs d s) : Space d → ℝ) =ᵐ[volume] (fun x => w (t, x)) at hPt
      filter_upwards [hm, hPt] with x hx hv
      rw [show Hs.toL2 s (C v) x = ξ x * Hs.toL2 s (v : Hs d s) x from hx, hv]
      dsimp only [w]
      ring
    have hEqv : G t (C v) + F t = 0 :=
      (congrArg (G t (C v) + ·) (energyForm_congr_ae K t hUt hTest)).symm.trans
        (hEqt (C v))
    have hGt : g t v = G t (C v) :=
      congrArg (fun L : HsZero d s E →L[ℝ] ℝ => L v) hgt
    exact hGt.trans (by linarith only [hEqv])
  have hFint : Integrable F (volume.restrict I) :=
    hDualInt.neg.congr (hPair.mono fun t ht => (congrArg Neg.neg ht).trans (neg_neg _))
  refine ⟨H, P, hHCont, hHRep, hHPos, hPRep, hFint, ?_⟩
  intro c e hac hce heb
  have h0 := hBalance c e hac hce heb
  simp only [inner_zero_left, intervalIntegral.integral_zero, add_zero] at h0
  have hIntEq := intervalIntegral_eq_neg_of_ae_on_larger_interval hac hce heb hPair
  linarith only [h0.trans hIntEq]

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
