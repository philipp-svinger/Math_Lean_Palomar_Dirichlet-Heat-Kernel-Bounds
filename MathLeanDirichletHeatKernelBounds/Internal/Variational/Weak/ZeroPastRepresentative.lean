/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives

/-! Literal zero-past normalization of an already constructed public path. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Topology

/-- Replace the values of a path at and before `a` by literal zero. -/
def zeroPastRepresentative {d : ℕ} (a : ℝ)
    (w : SpaceTime d → ℝ) : SpaceTime d → ℝ :=
  fun z => if z.1 ≤ a then 0 else w z

/-- Normalize a given zero-exterior public solution to be literally zero in
the past. The same continuous `L²` path remains its representative on the
closed interval; the public equation and full integrated interaction energy
are unchanged because the normalized path agrees pointwise on the open time
interval. -/
theorem publicSolution_zeroPastRepresentative
    {d : ℕ} {s a b : ℝ} (hab : a < b) {D : Set (Space d)} {K : Kernel d}
    {f w : SpaceTime d → ℝ}
    {h : ℝ → Lp ℝ 2 (volume.restrict D)}
    (hsol : IsWeakSolution s K (Ioo a b) D w f)
    (hwzero : ∀ t x, x ∉ D → w (t, x) = 0)
    (hcont : ContinuousOn h (Icc a b))
    (hinit : h a = 0)
    (hsections : ∀ t ∈ Icc a b,
      ∃ hm : MemLp (fun x => w (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => w (t, x)) = h t) :
    IsWeakSolution s K (Ioo a b) D (zeroPastRepresentative a w) f ∧
      (∀ t x, x ∉ D → zeroPastRepresentative a w (t, x) = 0) ∧
      ContinuousOn h (Icc a b) ∧ h a = 0 ∧
      (∀ t ∈ Icc a b,
        ∃ hm : MemLp (fun x => zeroPastRepresentative a w (t, x))
          2 (volume.restrict D),
          hm.toLp (fun x => zeroPastRepresentative a w (t, x)) = h t) ∧
      (∀ A : Set (Space d), A ⊆ D →
        Tendsto
          (fun t => eLpNorm
            (fun x => zeroPastRepresentative a w (t, x) - (0 : ℝ))
            2 (volume.restrict A))
          (nhdsWithin a (Ioi a)) (𝓝 0)) ∧
      (∫⁻ t in Ioo a b,
        fractionalEnergy s univ univ
          (fun x => zeroPastRepresentative a w (t, x))) =
        (∫⁻ t in Ioo a b, fractionalEnergy s univ univ
          (fun x => w (t, x))) ∧
      (∀ t x, t ≤ a → zeroPastRepresentative a w (t, x) = 0) ∧
      (∀ t x, a < t → zeroPastRepresentative a w (t, x) = w (t, x)) ∧
      (∀ J : Set ℝ, J ⊆ Iio b →
        ∀ z : SpaceTime d,
          z ∈ (J ×ˢ (Set.univ : Set (Space d))) \
            ((Ioo a b) ×ˢ D) →
          zeroPastRepresentative a w z = 0) := by
  let wPast := zeroPastRepresentative a w
  have hInterior : w =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ (Set.univ : Set (Space d)))] wPast := by
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
    rcases hz with ⟨ht, _⟩
    simp [wPast, zeroPastRepresentative, not_le_of_gt ht.1]
  have hsolPast : IsWeakSolution s K (Ioo a b) D wPast f :=
    IsWeakSolution.congr_ae s K (Ioo a b) D w wPast f f hsol hInterior
      Filter.EventuallyEq.rfl
  have hsectionsPast : ∀ t ∈ Icc a b,
      ∃ hm : MemLp (fun x => wPast (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => wPast (t, x)) = h t := by
    intro t ht
    by_cases hta : t = a
    · subst t
      let g : Space d → ℝ := fun _ => 0
      have hg : MemLp g 2 (volume.restrict D) := MemLp.zero
      have hzeroEq : g =ᵐ[volume.restrict D] (fun x => wPast (a, x)) := by
        filter_upwards [] with x
        simp [g, wPast, zeroPastRepresentative]
      have hm : MemLp (fun x => wPast (a, x)) 2 (volume.restrict D) :=
        hg.ae_eq hzeroEq
      have htoLp : hm.toLp (fun x => wPast (a, x)) = hg.toLp g := by
        apply Lp.ext
        filter_upwards [hm.coeFn_toLp, hg.coeFn_toLp, hzeroEq]
          with x hhm hhg hzero
        exact hhm.trans (hzero.symm.trans hhg.symm)
      refine ⟨hm, ?_⟩
      calc
        hm.toLp (fun x => wPast (a, x)) = hg.toLp g := htoLp
        _ = 0 := hg.toLp_zero
        _ = h a := hinit.symm
    · have hat : a < t := lt_of_le_of_ne ht.1 (Ne.symm hta)
      obtain ⟨hm, hmt⟩ := hsections t ht
      have hEq : (fun x => w (t, x)) =ᵐ[volume.restrict D]
          (fun x => wPast (t, x)) := by
        filter_upwards [] with x
        simp [wPast, zeroPastRepresentative, not_le_of_gt hat]
      have hmPast : MemLp (fun x => wPast (t, x)) 2
          (volume.restrict D) := hm.ae_eq hEq
      have htoLp : hmPast.toLp (fun x => wPast (t, x)) =
          hm.toLp (fun x => w (t, x)) := by
        apply Lp.ext
        filter_upwards [hmPast.coeFn_toLp, hm.coeFn_toLp, hEq]
          with x hnew hold heq
        exact hnew.trans (heq.symm.trans hold.symm)
      exact ⟨hmPast, htoLp.trans hmt⟩
  have hzero : MemLp (fun _ : Space d => (0 : ℝ)) 2
      (volume.restrict D) := MemLp.zero
  have hzeroInitial : hzero.toLp (fun _ : Space d => (0 : ℝ)) = h a :=
    hzero.toLp_zero.trans hinit.symm
  have htracePast : ∀ A : Set (Space d), A ⊆ D →
      Tendsto
        (fun t => eLpNorm (fun x => wPast (t, x) - (0 : ℝ)) 2
          (volume.restrict A))
        (nhdsWithin a (Ioi a)) (𝓝 0) := by
    intro A hAD
    exact energyRepresentative_shiftedInitialTrace D hab wPast h hcont
      hsectionsPast (fun _ => 0) hzero hzeroInitial A hAD
  have henergyTime : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      fractionalEnergy s univ univ (fun x => wPast (t, x)) =
        fractionalEnergy s univ univ (fun x => w (t, x)) := by
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioo : MeasurableSet (Ioo a b))] with t ht
    apply fractionalEnergy_congr_ae s univ univ
    filter_upwards [] with x
    simp [wPast, zeroPastRepresentative, not_le_of_gt ht.1]
  have henergy : (∫⁻ t in Ioo a b,
      fractionalEnergy s univ univ (fun x => wPast (t, x))) =
      (∫⁻ t in Ioo a b,
        fractionalEnergy s univ univ (fun x => w (t, x))) :=
    lintegral_congr_ae henergyTime
  have hwzeroPast : ∀ t x, x ∉ D → wPast (t, x) = 0 := by
    intro t x hx
    by_cases ht : t ≤ a
    · simp [wPast, zeroPastRepresentative, ht]
    · rw [show wPast (t, x) = w (t, x) from by
          simp [wPast, zeroPastRepresentative, not_le_of_gt (lt_of_not_ge ht)]]
      exact hwzero t x hx
  have hpast : ∀ t x, t ≤ a → wPast (t, x) = 0 := by
    intro t x ht
    simp [wPast, zeroPastRepresentative, ht]
  have hfuture : ∀ t x, a < t → wPast (t, x) = w (t, x) := by
    intro t x ht
    simp [wPast, zeroPastRepresentative, not_le_of_gt ht]
  have hparabolicExterior : ∀ J : Set ℝ, J ⊆ Iio b →
      ∀ z : SpaceTime d,
        z ∈ (J ×ˢ (Set.univ : Set (Space d))) \
          ((Ioo a b) ×ˢ D) → wPast z = 0 := by
    intro J hJ z hz
    rcases z with ⟨t, x⟩
    rcases hz with ⟨hzJ, hnot⟩
    rcases hzJ with ⟨htJ, _⟩
    have htb : t < b := hJ htJ
    by_cases hta : t ≤ a
    · exact hpast t x hta
    · have hat : a < t := lt_of_not_ge hta
      have hx : x ∉ D := by
        intro hx
        apply hnot
        exact ⟨⟨hat, htb⟩, hx⟩
      rw [hfuture t x hat]
      exact hwzero t x hx
  exact ⟨hsolPast, hwzeroPast, hcont, hinit, hsectionsPast, htracePast,
    henergy, hpast, hfuture, hparabolicExterior⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak
