/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionActiveEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionCompactness
import Mathlib.Tactic.Linarith

/-! Harmonic replacement and the zero-set energy gap for finite interaction energy, allowing
non-L² exterior data. See Ros-Oton–Weidner, lines 535–608. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open Variational
open scoped ENNReal

private theorem harmonicReplacement_zero_enlarge
    {d : ℕ} {s : ℝ} {B D : Set (Space d)} (hBD : B ⊆ D)
    (w : HsZero d s B) : (w : Hs d s) ∈ HsZero d s D := by
  apply Lp.ext
  have hz : (Hs.toL2 s (w : Hs d s) : Space d → ℝ)
      =ᵐ[volume.restrict Dᶜ] 0 :=
    ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr hBD)
      (HsZero.exterior_ae_zero s B w)
  exact (LpToLpRestrictCLM_coeFn ℝ Dᶜ (Hs.toL2 s (w : Hs d s))).trans
    (hz.trans (Lp.coeFn_zero (E := ℝ) (p := 2)
      (μ := (volume : Measure (Space d)).restrict Dᶜ)).symm)

private theorem harmonicReplacement_active_congr
    {d : ℕ} (K : Kernel d) (t : ℝ) (D : Set (Space d))
    {f g : Space d → ℝ} (h : f =ᵐ[volume] g) :
    (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t f f z) =
      ∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t g g z := by
  have hp := ae_pair_of_ae h h
  rw [← space_pair_volume_eq_prod] at hp
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hp] with z hz
  simp only [energyIntegrand, hz.1, hz.2]

/-- The conditional orthogonality identity. The harmonic replacement producer
below supplies both the actual displacement and the vanishing cross term. -/
theorem interactionLift_activeEnergy_gap_of_orthogonal
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (t : ℝ) (D : Set (Space d))
    (hD : MeasurableSet D) (u v : InteractionLift d s D)
    (w : HsZero d s D)
    (hrep : (u : Space d → ℝ) =ᵐ[volume]
      (fun x => v x + Hs.toL2 s (w : Hs d s) x))
    (horth : energyForm K t v (Hs.toL2 s (w : Hs d s)) = 0) :
    (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) -
        (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z) =
      2 * hsEnergyForm K t (w : Hs d s) (w : Hs d s) := by
  have haff := interactionLift_activeEnergy_affine hd hK hlower hupper t D hD v w
  have hcongr := harmonicReplacement_active_congr K t D hrep
  rw [horth] at haff
  linarith only [haff, hcongr]

/-- Isolate the actual backend witness before enlarging the domain or taking
energy differences. The existential hides the solver's reducible construction. -/
private theorem harmonicReplacement_backend
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s) (hs1 : s < 1)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (t : ℝ)
    (B : Set (Space d)) (hB : IsOpen B) (hbB : Bornology.IsBounded B)
    (u : InteractionLift d s B) :
    ∃ c : HsZero d s B, ∃ v : InteractionLift d s B,
      (v : Space d → ℝ) = (fun x => u x + Hs.toL2 s (c : Hs d s) x) ∧
      (v : Space d → ℝ) =ᵐ[volume.restrict Bᶜ] (u : Space d → ℝ) ∧
      (∀ p : HsZero d s B,
        energyForm K t v (Hs.toL2 s (p : Hs d s)) = 0) := by
  let F : (HsZero d s B) →L[ℝ] ℝ := 0
  let c : HsZero d s B :=
    elliptic_exterior_correction hd hs hs1 B hB hbB hK hlower hupper t F u
  let v : InteractionLift d s B :=
    elliptic_exterior_solution_lift hd hs hs1 B hB hbB hK hlower hupper t F u
  refine ⟨c, v, rfl, ?_, ?_⟩
  · change (elliptic_exterior_solution_lift hd hs hs1 B hB hbB
      hK hlower hupper t F u : Space d → ℝ) =ᵐ[volume.restrict Bᶜ] _
    rw [elliptic_exterior_solution_lift_toFun]
    exact elliptic_exterior_solution_exterior_ae hd hs hs1 B hB hbB
      hK hlower hupper t F u
  · intro p
    change energyForm K t
      (elliptic_exterior_solution_lift hd hs hs1 B hB hbB
        hK hlower hupper t F u : Space d → ℝ) _ = 0
    rw [elliptic_exterior_solution_lift_toFun]
    exact elliptic_exterior_solution_equation hd hs hs1 B hB hbB
      hK hlower hupper t F u p

private theorem harmonicReplacement_neg_toL2
    {d : ℕ} {s : ℝ} {B : Set (Space d)} (c : HsZero d s B) :
    (Hs.toL2 s ((-c : HsZero d s B) : Hs d s) : Space d → ℝ) =ᵐ[volume]
      (fun x => -(Hs.toL2 s (c : Hs d s) : Space d → ℝ) x) := by
  change (Hs.toL2 s (-(c : Hs d s)) : Space d → ℝ) =ᵐ[volume] _
  change (↑(-Hs.toL2 s (c : Hs d s)) : Space d → ℝ) =ᵐ[volume] _
  exact Lp.coeFn_neg _

/-- Enlarge an arbitrary zero-exterior correction, independently of how the
elliptic backend constructed it. Only the correction is globally Hs. -/
private theorem harmonicReplacement_displacement
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (D B : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (hBD : B ⊆ D) (u : InteractionLift d s D) (c : HsZero d s B) :
    ∃ v : InteractionLift d s D, ∃ w : HsZero d s B,
      (v : Space d → ℝ) = (fun x => u x + Hs.toL2 s (c : Hs d s) x) ∧
      (Hs.toL2 s (w : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => u x - v x) ∧
      (w : Hs d s) ∈ HsZero d s D := by
  let cD : HsZero d s D := ⟨(c : Hs d s), harmonicReplacement_zero_enlarge hBD c⟩
  let v : InteractionLift d s D := interactionLift_add u
    (hsZero_interactionLift hd hs D hD.measurableSet hbD cD)
  refine ⟨v, -c, rfl, ?_, harmonicReplacement_zero_enlarge hBD (-c)⟩
  filter_upwards [harmonicReplacement_neg_toL2 c] with x hx
  change Hs.toL2 s ((-c : HsZero d s B) : Hs d s) x = u x -
    (u x + Hs.toL2 s (c : Hs d s) x)
  linarith only [hx]

private theorem harmonicReplacement_affine_of_difference
    {d : ℕ} {s : ℝ} {B : Set (Space d)}
    (u v : Space d → ℝ) (w : HsZero d s B)
    (hdiff : (Hs.toL2 s (w : Hs d s) : Space d → ℝ) =ᵐ[volume]
      (fun x => u x - v x)) :
    u =ᵐ[volume] (fun x => v x + Hs.toL2 s (w : Hs d s) x) := by
  filter_upwards [hdiff] with x hx
  linarith only [hx]

/-- Actual harmonic replacement on a bounded open subdomain. The displacement
is `u-v`, belongs to both zero-exterior spaces, and satisfies both source energy
identities with the double-integral/half-form factor of two.

No replacement, existence response, or orthogonality is assumed. -/
theorem exists_interactionLift_harmonicReplacement
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s) (hs1 : s < 1)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (t : ℝ)
    (D B : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (hB : IsOpen B) (hbB : Bornology.IsBounded B) (hBD : B ⊆ D)
    (u : InteractionLift d s D) :
    ∃ v : InteractionLift d s D, ∃ w : HsZero d s B,
      (v : Space d → ℝ) =ᵐ[volume.restrict Bᶜ] (u : Space d → ℝ) ∧
      (Hs.toL2 s (w : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => u x - v x) ∧
      (w : Hs d s) ∈ HsZero d s D ∧
      (∀ p : HsZero d s B,
        energyForm K t v (Hs.toL2 s (p : Hs d s)) = 0) ∧
      ((∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) -
          (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z) =
        2 * hsEnergyForm K t (w : Hs d s) (w : Hs d s)) ∧
      ((∫ z in (Bᶜ ×ˢ Bᶜ)ᶜ, energyIntegrand K t u u z) -
          (∫ z in (Bᶜ ×ˢ Bᶜ)ᶜ, energyIntegrand K t v v z) =
        2 * hsEnergyForm K t (w : Hs d s) (w : Hs d s)) := by
  let uB : InteractionLift d s B :=
    ⟨u, u.localEnergy.mono hBD (Subset.refl _), u.tail⟩
  obtain ⟨c, vB, hform, hextB, heqB⟩ :=
    harmonicReplacement_backend hd hs hs1 hK hlower hupper t B hB hbB uB
  obtain ⟨v, w, hv, hdiff, hwD⟩ :=
    harmonicReplacement_displacement hd hs D B hD hbD hBD u c
  have hvB : (v : Space d → ℝ) = (vB : Space d → ℝ) := hv.trans hform.symm
  have hext : (v : Space d → ℝ) =ᵐ[volume.restrict Bᶜ] (u : Space d → ℝ) := by
    rw [hvB]
    exact hextB
  have heq (p : HsZero d s B) :
      energyForm K t v (Hs.toL2 s (p : Hs d s)) = 0 := by
    rw [hvB]
    exact heqB p
  have hrep := harmonicReplacement_affine_of_difference u v w hdiff
  let wD : HsZero d s D := ⟨(w : Hs d s), hwD⟩
  have hgapD := interactionLift_activeEnergy_gap_of_orthogonal hd hK hlower hupper
    t D hD.measurableSet u v wD hrep (heq w)
  have hrepB : (uB : Space d → ℝ) =ᵐ[volume]
      (fun x => vB x + Hs.toL2 s (w : Hs d s) x) := by
    rw [← hvB]
    exact hrep
  have hgapB := interactionLift_activeEnergy_gap_of_orthogonal hd hK hlower hupper
    t B hB.measurableSet uB vB w hrepB (heqB w)
  refine ⟨v, w, hext, hdiff, hwD, heq, hgapD, ?_⟩
  rw [hvB]
  exact hgapB

private theorem harmonicReplacement_phase_gain
    {d : ℕ} (D B : Set (Space d)) (hB : MeasurableSet B)
    (hbD : Bornology.IsBounded D) (hbB : Bornology.IsBounded B)
    (u v : Space d → ℝ) (hu : ∀ᵐ x ∂volume, 0 ≤ u x)
    (hext : v =ᵐ[volume.restrict Bᶜ] u) :
    (volume (D ∩ {x | 0 < v x})).toReal ≤
      (volume (D ∩ {x | 0 < u x})).toReal +
        (volume (B ∩ {x | u x = 0})).toReal := by
  have hext' : ∀ᵐ x ∂volume, x ∈ Bᶜ → v x = u x :=
    (ae_restrict_iff' hB.compl).mp hext
  have hset : ∀ᵐ x ∂volume, x ∈ D ∩ {x | 0 < v x} →
      x ∈ (D ∩ {x | 0 < u x}) ∪ (B ∩ {x | u x = 0}) := by
    filter_upwards [hu, hext'] with x hx he
    intro hv
    by_cases hp : 0 < u x
    · exact Or.inl ⟨hv.1, hp⟩
    · have hz : u x = 0 := le_antisymm (le_of_not_gt hp) hx
      have hin : x ∈ B := by
        by_contra hn
        have hpos : 0 < u x := (he hn) ▸ hv.2
        exact hp hpos
      exact Or.inr ⟨hin, hz⟩
  have hmeasure : volume (D ∩ {x | 0 < v x}) ≤
      volume (D ∩ {x | 0 < u x}) + volume (B ∩ {x | u x = 0}) :=
    (measure_mono_ae hset).trans (measure_union_le _ _)
  have hpu : volume (D ∩ {x | 0 < u x}) ≠ ∞ :=
    ((measure_mono inter_subset_left).trans_lt hbD.measure_lt_top).ne
  have hz : volume (B ∩ {x | u x = 0}) ≠ ∞ :=
    ((measure_mono inter_subset_left).trans_lt hbB.measure_lt_top).ne
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hpu, hz⟩) hmeasure
  rw [ENNReal.toReal_add hpu hz] at hreal
  exact hreal

/-- A literal one-phase minimum has an actual harmonic replacement with the
sharp zero-set energy-gap bound. The competitor is constructed inside this
proof; no replacement or energy comparison premise is supplied by the caller. -/
theorem exists_interactionLift_harmonicReplacement_zeroSet_gap
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s) (hs1 : s < 1)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (t : ℝ)
    (D B : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (hB : IsOpen B) (hbB : Bornology.IsBounded B) (hBD : B ⊆ D)
    (M : ℝ) (hM : 0 ≤ M) (u : InteractionLift d s D)
    (hu : ∀ᵐ x ∂volume, 0 ≤ u x)
    (hminimum : ∀ v : InteractionLift d s D,
      (v : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
      (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) +
          M * (volume (D ∩ {x | 0 < u x})).toReal ≤
        (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z) +
          M * (volume (D ∩ {x | 0 < v x})).toReal) :
    ∃ v : InteractionLift d s D, ∃ w : HsZero d s B,
      (v : Space d → ℝ) =ᵐ[volume.restrict Bᶜ] (u : Space d → ℝ) ∧
      (Hs.toL2 s (w : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => u x - v x) ∧
      (w : Hs d s) ∈ HsZero d s D ∧
      (∀ p : HsZero d s B,
        energyForm K t v (Hs.toL2 s (p : Hs d s)) = 0) ∧
      ((∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) -
          (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z) =
        2 * hsEnergyForm K t (w : Hs d s) (w : Hs d s)) ∧
      ((∫ z in (Bᶜ ×ˢ Bᶜ)ᶜ, energyIntegrand K t u u z) -
          (∫ z in (Bᶜ ×ˢ Bᶜ)ᶜ, energyIntegrand K t v v z) =
        2 * hsEnergyForm K t (w : Hs d s) (w : Hs d s)) ∧
      2 * hsEnergyForm K t (w : Hs d s) (w : Hs d s) ≤
        M * (volume (B ∩ {x | u x = 0})).toReal := by
  obtain ⟨v, w, hext, hdiff, hwD, heq, hgapD, hgapB⟩ :=
    exists_interactionLift_harmonicReplacement hd hs hs1 hK hlower hupper t
      D B hD hbD hB hbB hBD u
  have hextD : (v : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr hBD) hext
  have hmin := hminimum v hextD
  have hphase := harmonicReplacement_phase_gain D B hB.measurableSet hbD hbB
    u v hu hext
  have hcost := mul_le_mul_of_nonneg_left hphase hM
  refine ⟨v, w, hext, hdiff, hwD, heq, hgapD, hgapB, ?_⟩
  rw [mul_add] at hcost
  linarith only [hmin, hcost, hgapD]

end MathLeanDirichletHeatKernelBounds.Internal
