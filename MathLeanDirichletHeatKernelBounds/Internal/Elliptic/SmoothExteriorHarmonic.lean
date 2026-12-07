/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundedHarmonicContinuousRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ZeroExteriorDensity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.OrderedEllipticApplications
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail

/-! The harmonic exterior problem for smooth compact data, with a global
finite-energy carrier and an interior continuous representative. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Variational
open scoped ENNReal

private theorem memHs_congr_exterior_profile {d : ℕ} (s : ℝ) {u v : Space d → ℝ}
    (hu : MemHs s u) (he : u =ᵐ[volume] v) : MemHs s v := by
  refine ⟨(memLp_congr_ae he).mp hu.1, ?_⟩
  rw [← fractionalEnergy_congr_ae s univ univ he]
  exact hu.2

/-- For a given bounded open domain, smooth compact exterior data between
zero and one admit an affine energy harmonic solution. The chosen
representative is continuous inside the domain and agrees pointwise with
the exterior data. The weak equation determines its global AE class. -/
theorem smooth_compact_exterior_harmonic_exists_unique_ae
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (g : Space d → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (hgc : HasCompactSupport g)
    (hRange : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    ∃ u : Space d → ℝ, MemHs s u ∧ ContinuousOn u D ∧
      (∀ x ∉ D, u x = g x) ∧ (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
      (∃ q : HsZero d s D, u =ᵐ[volume] (fun x => g x + Hs.toL2 s (q : Hs d s) x)) ∧
      (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0) ∧
      ∀ v : Space d → ℝ, MemHs s v → v =ᵐ[volume.restrict Dᶜ] g →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₀) 0 v (Hs.toL2 s (p : Hs d s)) = 0) →
        v =ᵐ[volume] u := by
  classical
  let K : Kernel d := fun _ => K₀
  let F : (HsZero d s D) →L[ℝ] ℝ := 0
  have hgHs : MemHs s g := memHs_of_contDiff_compact hd hs hs₁ g hg hgc
  obtain ⟨C, _, hTail⟩ := weightedTailNorm_le_of_memLp_two hd hs
  have hgTail : weightedTailNorm s g < ⊤ := (hTail g hgHs.1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgHs.1.eLpNorm_lt_top)
  have hgLocal : MemLocalEnergy s D univ g := by
    refine ⟨?_, hgHs.1.mono_measure Measure.restrict_le_self, ?_⟩
    · simpa only [Measure.restrict_univ] using hgHs.1.aemeasurable
    · exact (fractionalEnergy_mono s g (subset_univ D) (Subset.rfl)).trans_lt hgHs.2
  let G : InteractionLift d s D := ⟨g, hgLocal, hgTail⟩
  let q := elliptic_exterior_correction hd hs hs₁ D hD hb hK hlower hupper 0 F G
  let p₀ := elliptic_exterior_solution_lift hd hs hs₁ D hD hb hK hlower hupper 0 F G
  let w : Space d → ℝ := p₀
  have hwEq : w = (fun x => g x + Hs.toL2 s (q : Hs d s) x) := rfl
  have hwHs : MemHs s w := by
    rw [hwEq]
    exact hgHs.add s (Hs.memHs_rep s (q : Hs d s))
  have hwExterior : w =ᵐ[volume.restrict Dᶜ] g :=
    elliptic_exterior_solution_exterior_ae hd hs hs₁ D hD hb hK hlower hupper 0 F G
  have hwForm (p : HsZero d s D) : energyForm K 0 w (Hs.toL2 s (p : Hs d s)) = 0 := by
    have he : w = elliptic_exterior_solution hd hs hs₁ D hD hb hK hlower hupper 0 F G :=
      elliptic_exterior_solution_lift_toFun hd hs hs₁ D hD hb hK hlower hupper 0 F G
    rw [he]
    exact (elliptic_exterior_solution_equation hd hs hs₁ D hD hb hK hlower hupper 0 F G p).trans rfl
  obtain ⟨hwLo, hwHi⟩ := elliptic_exterior_solution_zero_one_bound hd hs hs₁ D hD hb hK
    hlower hupper 0 G (ae_of_all _ fun x => (hRange x).1) (ae_of_all _ fun x => (hRange x).2)
  have hwBound : ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ p₀ x ∧ p₀ x ≤ 1 := by
    filter_upwards [hwLo, hwHi] with x hLo hHi
    exact ⟨hLo, hHi⟩
  obtain ⟨v, hvw, hvCont, hvBound, _, _⟩ :=
    exists_bounded_harmonic_continuous_interactionLift hd hs hs₁ hlower hupper
      K₀ hK htrans D hD p₀ hwBound hwForm
  let u : Space d → ℝ := D.piecewise (v : Space d → ℝ) g
  have huEq : u =ᵐ[volume] w := by
    apply ae_of_ae_restrict_of_ae_restrict_compl D
    · filter_upwards [ae_restrict_mem hD.measurableSet, ae_restrict_of_ae hvw] with x hx he
      simpa only [u, piecewise_eq_of_mem _ _ _ hx] using he
    · filter_upwards [ae_restrict_mem hD.measurableSet.compl, hwExterior] with x hx he
      simpa only [u, piecewise_eq_of_notMem _ _ _ hx] using he.symm
  have huCont : ContinuousOn u D :=
    hvCont.congr (fun x hx => by simp only [u, piecewise_eq_of_mem _ _ _ hx])
  have huExt (x : Space d) (hx : x ∉ D) : u x = g x := piecewise_eq_of_notMem _ _ _ hx
  have huBound (x : Space d) : 0 ≤ u x ∧ u x ≤ 1 := by
    by_cases hx : x ∈ D
    · simpa only [u, piecewise_eq_of_mem _ _ _ hx] using hvBound x hx
    · simpa only [huExt x hx] using hRange x
  refine ⟨u, memHs_congr_exterior_profile s hwHs huEq.symm, huCont, huExt, huBound, ?_, ?_, ?_⟩
  · exact ⟨q, hwEq ▸ huEq⟩
  · intro p
    exact (energyForm_congr_ae K 0 huEq Filter.EventuallyEq.rfl).trans (hwForm p)
  · intro z hz hzExt hzForm
    have hzg : MemHs s (fun x => z x - g x) := hz.sub s hgHs
    have hzgZero : (fun x => z x - g x) =ᵐ[volume.restrict Dᶜ] 0 := by
      filter_upwards [hzExt] with x h
      simp only [h, sub_self, Pi.zero_apply]
    let qz := HsZero.ofMemHs s D (fun x => z x - g x) hzg hzgZero
    have hqz : (Hs.toL2 s (qz : Hs d s) : Space d → ℝ) =ᵐ[volume] (fun x => z x - g x) :=
      Hs.ofMemHs_ae s _ hzg
    have hzAff : z =ᵐ[volume] (fun x => G x + Hs.toL2 s (qz : Hs d s) x) := by
      filter_upwards [hqz] with x hx
      change z x = g x + Hs.toL2 s (qz : Hs d s) x
      rw [hx, add_sub_cancel]
    have hzAffForm (p : HsZero d s D) :
        energyForm K 0 (fun x => G x + Hs.toL2 s (qz : Hs d s) x) (Hs.toL2 s (p : Hs d s)) = F p :=
      (energyForm_congr_ae K 0 hzAff.symm Filter.EventuallyEq.rfl).trans (hzForm p)
    have hq := elliptic_exterior_unique_fixed_lift hd hs hs₁ D hD hb hK hlower hupper 0 F G
      qz hzAffForm
    change qz = q at hq
    rw [hq] at hzAff
    exact hzAff.trans huEq.symm

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
