/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpLocalAmbientPhysicalRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpBoundaryAffineData
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpCutoffBoundedData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderTools
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ClosedCylinderHolderAffine
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.OrdinaryTailAffineData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.SpacetimeLpAffine
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedOriginalDataWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Interior.QuantitativeTailRecenter
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData
import Mathlib.Tactic.Finiteness

/-! A quantitative fixed-scale sharp Hölder bound for the original ambient
representative on an interior donor cap. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

private theorem donor_original_data_bounds {d : ℕ} {s : ℝ} {p q r : ℝ≥0∞}
    (Ω : Set (Space d)) (u f : SpaceTime d → ℝ) :
    let J : Set ℝ := Ioo (-1 : ℝ) 0
    let D := Ω ∩ ball (0 : Space d) 1
    eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) +
        tailTimeNorm p J s (1 / 2) 0 u + mixedLpNorm q r J D f ≤ 1 →
    eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) ≤ 1 ∧
      tailTimeNorm p J s (1 / 2) 0 u ≤ 1 ∧ mixedLpNorm q r J D f ≤ 1 := by
  intro J D hData
  have hLdata : eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) ≤ 1 := by
    have hle : eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) ≤
        eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) +
          tailTimeNorm p J s (1 / 2) 0 u + mixedLpNorm q r J D f := by
      calc
        _ ≤ _ + tailTimeNorm p J s (1 / 2) 0 u := le_add_of_nonneg_right zero_le
        _ ≤ _ := le_add_of_nonneg_right zero_le
    exact hle.trans hData
  have hTdata : tailTimeNorm p J s (1 / 2) 0 u ≤ 1 := by
    have hle : tailTimeNorm p J s (1 / 2) 0 u ≤
        eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) +
          tailTimeNorm p J s (1 / 2) 0 u + mixedLpNorm q r J D f := by
      calc
        _ ≤ tailTimeNorm p J s (1 / 2) 0 u +
            eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) := le_add_of_nonneg_right zero_le
        _ = eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) +
            tailTimeNorm p J s (1 / 2) 0 u := add_comm _ _
        _ ≤ _ := le_add_of_nonneg_right zero_le
    exact hle.trans hData
  have hFdata : mixedLpNorm q r J D f ≤ 1 := by
    have hle : mixedLpNorm q r J D f ≤
        eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) +
          tailTimeNorm p J s (1 / 2) 0 u + mixedLpNorm q r J D f := by
      calc
        _ ≤ mixedLpNorm q r J D f + eLpNorm u 2
            (volume.restrict (cylinder s Ω 1)) := le_add_of_nonneg_right zero_le
        _ ≤ (mixedLpNorm q r J D f + eLpNorm u 2
            (volume.restrict (cylinder s Ω 1))) + tailTimeNorm p J s (1 / 2) 0 u :=
          le_add_of_nonneg_right zero_le
        _ = _ := by ac_rfl
    exact hle.trans hData
  exact ⟨hLdata, hTdata, hFdata⟩

private theorem donor_physical_representative_bound {d : ℕ}
    {s t₀ R M : ℝ} {x₀ : Space d}
    (hs : 0 < s) (hR : 0 < R) (hR₁ : R ≤ 1)
    (u U V : SpaceTime d → ℝ)
    (hIJ : backwardInterval s t₀ R ⊆ Ioo (-1 : ℝ) 0)
    (hB₁ : ball x₀ R ⊆ ball (0 : Space d) 1)
    (hRep : IsContinuousRepresentativeOn (cylinder s univ 1) u U)
    (hV : IsContinuousRepresentativeOn (cylinder s univ (1 / 2))
      (fun z => u (spacetimeAffine t₀ x₀ R s hR
        (LinearIsometryEquiv.refl ℝ (Space d)) z)) V)
    (hVClosed : ContinuousOn V (closure (cylinder s univ (1 / 2))))
    (hVNorm' : parabolicHolderNorm s s (closure (cylinder s univ (1 / 2))) V ≤
      ENNReal.ofReal M) :
    parabolicHolderNorm s s
      (closure (centeredCylinder s univ t₀ x₀ (R * (1 / 2))) ∩
        cylinder s univ 1) U ≤ ENNReal.ofReal (R ^ (-s) * M) := by
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let P := spacetimeAffine t₀ x₀ R s hR O
  let C := R ^ (-s) * M
  obtain ⟨hPhysicalRep, hPhysicalClosed, hPhysicalNorm⟩ :=
    closed_cylinder_holder_affine_pushforward hs hs.le (univ : Set (Space d))
      t₀ x₀ hR hR₁ O (ρ := 1 / 2) (by norm_num) u V
      (M) hV hVClosed hVNorm'
  let A := centeredCylinder s univ t₀ x₀ (R * (1 / 2))
  let Q := cylinder s (univ : Set (Space d)) 1
  let S := closure A
  let E := S ∩ Q
  let v (z : SpaceTime d) := V (P.symm z)
  have hAopen : IsOpen A := isOpen_Ioo.prod (isOpen_univ.inter isOpen_ball)
  have hAR : A ⊆ centeredCylinder s univ t₀ x₀ R :=
    centeredCylinder_mono hs (by positivity) (by linarith only [hR])
  have hRambient : centeredCylinder s univ t₀ x₀ R ⊆ Q := by
    simpa only [Q, cylinder, centeredCylinder, Real.one_rpow, univ_inter] using
      (Set.prod_mono hIJ hB₁)
  have hAQ : A ⊆ Q := hAR.trans hRambient
  have hEqOpen : EqOn v U A :=
    continuousRepresentative_unique hAopen hPhysicalRep
      (continuousRepresentative_restrict hAQ hRep)
  have hEqClosed : EqOn v U E :=
    hEqOpen.of_subset_closure (hPhysicalClosed.mono inter_subset_left)
      (hRep.1.mono inter_subset_right)
      (subset_inter subset_closure hAQ) inter_subset_left
  have hNormEq : parabolicHolderNorm s s E v = parabolicHolderNorm s s E U := by
    unfold parabolicHolderNorm
    congr 1
    · exact iSup_congr (fun z : E => by rw [hEqClosed z.property])
    · exact iSup_congr (fun z : E => iSup_congr
        (fun w : E => by rw [hEqClosed z.property, hEqClosed w.property]))
  change parabolicHolderNorm s s E U ≤ ENNReal.ofReal C
  rw [← hNormEq]
  have hRestrict := parabolicHolderNorm_restrict s s
    (show E ⊆ S from inter_subset_left) v
  have hPhysicalNorm' : parabolicHolderNorm s s S v ≤ ENNReal.ofReal C := by
    simpa only [A, S, v, C, P, O] using hPhysicalNorm
  exact hRestrict.trans hPhysicalNorm'


private theorem donor_affine_mass_bound {d : ℕ} {s t₀ R : ℝ} {x₀ : Space d}
    (hR : 0 < R) (u : SpaceTime d → ℝ) (K₁ : Kernel d) (G₁ : SpaceTime d → ℝ)
    (hIJ : backwardInterval s t₀ R ⊆ Ioo (-1 : ℝ) 0)
    (hB₁ : ball x₀ R ⊆ ball (0 : Space d) 1) :
    let J : Set ℝ := Ioo (-1 : ℝ) 0
    let B₁ := ball (0 : Space d) 1
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    let P := spacetimeAffine t₀ x₀ R s hR O
    let U₁ (z : SpaceTime d) := u (P z)
    IsWeakSolution s K₁ J (univ ∩ B₁) U₁ G₁ →
    U₁ =ᵐ[volume.restrict (J ×ˢ (B₁ \ univ))] 0 →
    eLpNorm u 2 (volume.restrict (J ×ˢ B₁)) ≤ 1 →
    eLpNorm U₁ 2 (volume.restrict (cylinder s univ 1)) ≤
      ENNReal.ofReal ((R ^ ((d : ℝ) + 2 * s))⁻¹) ^ invExponent (2 : ℝ≥0∞) := by
  intro J B₁ O P U₁ hWeakNormed hZeroNormed hFullMassBound
  let J₁ := J
  let I := backwardInterval s t₀ R
  let B := ball x₀ R
  let n : ℝ := (d : ℝ) + 2 * s
  let Lbound := ENNReal.ofReal ((R ^ n)⁻¹) ^ invExponent (2 : ℝ≥0∞)
  change _ ≤ Lbound
  have hMassNormed := unit_weak_l2_norm_eq_and_finite
    (univ : Set (Space d)) isOpen_univ K₁ U₁ G₁ hWeakNormed hZeroNormed
  have hNormedMassMem : MemLp U₁ 2 (volume.restrict (J₁ ×ˢ B₁)) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)]
    exact hMassNormed.1.trans_lt hMassNormed.2
  have hNormedMassMem' : MemLp U₁ 2 (volume.restrict (cylinder s univ 1)) := by
    simpa only [cylinder, Real.one_rpow, univ_inter] using hNormedMassMem
  have hAmeas : MeasurableSet (centeredCylinder s univ t₀ x₀ R) := by
    exact measurableSet_Ioo.prod (MeasurableSet.inter MeasurableSet.univ measurableSet_ball)
  have hPre : P ⁻¹' centeredCylinder s univ t₀ x₀ R = cylinder s univ 1 := by
    have h := spacetimeAffine_preimage_centeredCylinder_mul s t₀ x₀ hR O
      (univ : Set (Space d)) (ρ := 1) (by norm_num)
    simpa only [mul_one, preimage_univ] using h
  have hNormAffine := spacetime_eLpNorm_affine_of_memLp t₀ x₀ R s hR O
    (centeredCylinder s univ t₀ x₀ R) hAmeas u (2 : ℝ≥0∞) (by
      rw [hPre]
      simpa only [U₁] using hNormedMassMem')
  have hCapInAmbient : centeredCylinder s univ t₀ x₀ R ⊆ J ×ˢ B₁ := by
    change I ×ˢ (univ ∩ B) ⊆ J ×ˢ B₁
    exact Set.prod_mono hIJ (inter_subset_right.trans hB₁)
  have hLocalMassBound : eLpNorm u 2
      (volume.restrict (centeredCylinder s univ t₀ x₀ R)) ≤
        eLpNorm u 2 (volume.restrict (J ×ˢ B₁)) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono hCapInAmbient le_rfl)
  have hEq : eLpNorm U₁ 2 (volume.restrict (cylinder s univ 1)) =
      ENNReal.ofReal ((R ^ n)⁻¹) ^ invExponent (2 : ℝ≥0∞) *
        eLpNorm u 2 (volume.restrict (centeredCylinder s univ t₀ x₀ R)) := by
    have h := hNormAffine.2
    rw [hPre] at h
    simpa only [U₁, n] using h
  rw [hEq]
  dsimp only [Lbound]
  calc
    _ ≤ ENNReal.ofReal ((R ^ n)⁻¹) ^ invExponent (2 : ℝ≥0∞) *
        eLpNorm u 2 (volume.restrict (J ×ˢ B₁)) :=
      mul_le_mul' le_rfl hLocalMassBound
    _ ≤ ENNReal.ofReal ((R ^ n)⁻¹) ^ invExponent (2 : ℝ≥0∞) * 1 :=
      mul_le_mul' le_rfl hFullMassBound
    _ = _ := by rw [mul_one]


private theorem donor_affine_source_bound {R β : ℝ} {scaled localNorm globalNorm : ℝ≥0∞}
    (hR : 0 < R) (hR₁ : R ≤ 1) (hβ : 0 ≤ β)
    (hFLocal : localNorm ≤ globalNorm) (hFdata : globalNorm ≤ 1)
    (hScale' : scaled = ENNReal.ofReal (R ^ β) * localNorm) : scaled ≤ 1 := by
  rw [hScale']
  have hfactor : ENNReal.ofReal
      (R ^ β) ≤ 1 := by
    exact ENNReal.ofReal_le_one.mpr (Real.rpow_le_one hR.le hR₁ hβ)
  exact (mul_le_mul' hfactor hFLocal).trans
    (by rw [one_mul]; exact hFdata)

private theorem donor_recentered_tail_bound {d : ℕ} {s t₀ R τ : ℝ} {x₀ : Space d}
    {p A Wbound : ℝ≥0∞} (hd : 0 < d) (hs : 0 < s)
    (hR : 0 < R) (hR₁ : R ≤ 1) (hx₀ : x₀ ∈ ball (0 : Space d) 1)
    (u : SpaceTime d → ℝ)
    (hIτ : backwardInterval s t₀ R ⊆ backwardInterval s 0 τ)
    (hSumFull : A ≤ 1)
    (hWeighted : eLpNorm (fun t => weightedTailNorm s (fun x => u (t, x))) p
      (volume.restrict (backwardInterval s 0 τ)) ≤ Wbound * A) :
    let I := backwardInterval s t₀ R
    AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
    tailTimeNorm p I s (R * (1 / 2)) x₀ u ≤
      ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) + 2 * s) * (R * (1 / 2)) ^ (-(d : ℝ))) *
        Wbound := by
  intro I hMeasGlobal
  have hWeightedBound : eLpNorm (fun t => weightedTailNorm s (fun x => u (t, x))) p
      (volume.restrict (backwardInterval s 0 τ)) ≤ Wbound := by
    calc
      _ ≤ Wbound * A := hWeighted
      _ ≤ Wbound * 1 := mul_le_mul' le_rfl hSumFull
      _ = Wbound := by rw [mul_one]
  have hWeightedLocal : eLpNorm (fun t => weightedTailNorm s (fun x => u (t, x))) p
      (volume.restrict I) ≤ Wbound := by
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono hIτ le_rfl)).trans
      hWeightedBound
  have hTailRecenter := Interior.tailTimeNorm_le_uniform_weightedTailTimeNorm
    hd hs (r := R * (1 / 2)) (by positivity) (by linarith only [hR₁]) x₀
    (show ‖x₀‖ ≤ 1 from (by simpa only [mem_ball, dist_zero_right] using hx₀ : ‖x₀‖ < 1).le)
    p I u hMeasGlobal
  exact hTailRecenter.trans (mul_le_mul' le_rfl hWeightedLocal)

/-- The normalized original data give a fixed-scale sharp Hölder estimate on
every physical interior donor cap. The constant is chosen after the radius
and buffered time window, before the center, terminal time, kernel, solution,
forcing, or ambient representative. -/
theorem quantitative_hopf_donor_regularity_exists
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {p q r : ℝ≥0∞} (hp : 2 < p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s) :
    ∀ (R τ : ℝ), 0 < R → R ≤ 1 → 1 / 2 ≤ τ → τ < 1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (Ω : Set (Space d)), IsC1AlphaDomain α Ω →
        ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ ball (0 : Space d) 1 →
          ball x₀ R ⊆ Ω ∩ ball (0 : Space d) 1 →
          backwardInterval s t₀ R ⊆ backwardInterval s 0 τ →
          ∀ K : Kernel d, IsEllipticKernel s lower upper K →
            IsHolderKernelOn s σ upper
              (centeredCylinder s univ t₀ x₀ R) K →
            ∀ (u f U : SpaceTime d → ℝ),
              IsWeakSolution s K (Ioo (-1 : ℝ) 0)
                (Ω ∩ ball (0 : Space d) 1) u f →
              u =ᵐ[volume.restrict
                (Ioo (-1 : ℝ) 0 ×ˢ (ball (0 : Space d) 1 \ Ω))] 0 →
              eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) +
                  tailTimeNorm p (Ioo (-1 : ℝ) 0) s (1 / 2) 0 u +
                  mixedLpNorm q r (Ioo (-1 : ℝ) 0)
                    (Ω ∩ ball (0 : Space d) 1) f ≤ 1 →
              IsContinuousRepresentativeOn (cylinder s univ 1) u U →
              parabolicHolderNorm s s
                (closure (centeredCylinder s univ t₀ x₀ (R * (1 / 2))) ∩
                  cylinder s univ 1) U ≤ ENNReal.ofReal C := by
  have hs₂ : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hs₂.trans hds
  have hGap' : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s := by
    linarith only [hGap, hs]
  have hUniv : IsC1AlphaDomain α (univ : Set (Space d)) := by
    refine ⟨isOpen_univ, isConnected_univ, ?_⟩
    intro x hx
    simp at hx
  obtain ⟨Csharp, hCsharp, hSharp⟩ :=
    sharp_boundary_holder_on_closed_half_of_local_kernel_with_trace_exists
      hs hs₁ hds hα hαs hσ hσs hlower hupper hp hq hr hGap
      (univ : Set (Space d)) hUniv
  obtain ⟨Ctail, _, hTail⟩ :=
    Interior.publicWeak_buffered_weightedTail_original_L2_bound
      hd hs hs₁ hds q r hq hr hGap' lower upper hlower hupper
  intro R τ hR hR₁ hτ hτ₁
  let n : ℝ := (d : ℝ) + 2 * s
  let k : ℝ := (d : ℝ) + s + 1
  let Lbound : ℝ≥0∞ :=
    ENNReal.ofReal ((R ^ n)⁻¹) ^ invExponent (2 : ℝ≥0∞)
  let Tbound : ℝ≥0∞ :=
    ENNReal.ofReal (R ^ (-(2 * s) * invExponent p)) *
      ENNReal.ofReal ((3 : ℝ) ^ n * (R * (1 / 2)) ^ (-(d : ℝ))) *
      ENNReal.ofReal (Ctail * (2 / (1 - τ)) ^ k)
  let Nbound : ℝ≥0∞ := Lbound + Tbound + 1
  let C : ℝ := R ^ (-s) * (Csharp * Nbound.toReal)
  have hLboundFinite : Lbound < ∞ := by
    dsimp only [Lbound]
    finiteness
  have hTboundFinite : Tbound < ∞ := by
    dsimp only [Tbound]
    finiteness
  have hNboundFinite : Nbound < ∞ := by
    dsimp only [Nbound]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨hLboundFinite, hTboundFinite⟩, ENNReal.one_lt_top⟩
  have hNboundPos : Nbound ≠ 0 := by
    have hOne : (1 : ℝ≥0∞) ≤ Nbound := by
      dsimp only [Nbound]
      calc
        1 ≤ 1 + Lbound := le_add_of_nonneg_right zero_le
        _ ≤ (1 + Lbound) + Tbound := le_add_of_nonneg_right zero_le
        _ = Lbound + Tbound + 1 := by ac_rfl
    exact ne_of_gt ((show (0 : ℝ≥0∞) < 1 from zero_lt_one).trans_le hOne)
  have hC : 0 < C := by
    dsimp only [C]
    exact mul_pos (Real.rpow_pos_of_pos hR _) (mul_pos hCsharp
      (ENNReal.toReal_pos hNboundPos hNboundFinite.ne))
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ t₀ x₀ hx₀ hBall hIτ K hK hKH u f U hWeak hZero hData hRep
  let J : Set ℝ := Ioo (-1 : ℝ) 0
  let D : Set (Space d) := Ω ∩ ball (0 : Space d) 1
  let I : Set ℝ := backwardInterval s t₀ R
  let B : Set (Space d) := ball x₀ R
  let J₁ : Set ℝ := Ioo (-1 : ℝ) 0
  let B₁ : Set (Space d) := ball (0 : Space d) 1
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let P := spacetimeAffine t₀ x₀ R s hR O
  let X := spatialAffine x₀ R hR O
  let K₁ := rescaleKernel K s t₀ x₀ R hR O
  let U₁ (z : SpaceTime d) := u (P z)
  let G₁ (z : SpaceTime d) := R ^ (2 * s) * f (P z)
  have hB₁ : B ⊆ B₁ := (show ball x₀ R ⊆ Ω ∩ ball 0 1 from hBall).trans
    inter_subset_right
  have hτpos : 0 < τ := by linarith
  have hτpow : τ ^ (2 * s) < 1 := Real.rpow_lt_one hτpos.le hτ₁ hs₂
  have hτJ : backwardInterval s 0 τ ⊆ J := by
    exact Ioo_subset_Ioo (by linarith only [hτpow]) le_rfl
  have hIJ : I ⊆ J := hIτ.trans hτJ
  have hWeakLocal : IsWeakSolution s K I B u f := by
    have h := IsWeakSolution.restrict s K J I D B u f hWeak
      isOpen_Ioo hIJ isOpen_ball (by simpa only [D] using hBall)
    exact h
  have hZeroLocal : u =ᵐ[volume.restrict (I ×ˢ (B \ (univ : Set (Space d))))] 0 := by
    simp [B, Filter.EventuallyEq]
  have hOriginalMass := unit_weak_l2_norm_eq_and_finite Ω hΩ.1 K u f hWeak hZero
  obtain ⟨hLdata, hTdata, hFdata⟩ :=
    donor_original_data_bounds Ω u f hData
  have hSumFinite :
      eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) +
          tailTimeNorm p J s (1 / 2) 0 u + mixedLpNorm q r J D f < ∞ :=
    lt_of_le_of_lt hData ENNReal.one_lt_top
  rcases ENNReal.add_lt_top.mp hSumFinite with ⟨hLTfinite, hFfinite⟩
  rcases ENNReal.add_lt_top.mp hLTfinite with ⟨_, hTfinite⟩
  have hSumFull :
      eLpNorm u 2 (volume.restrict (J ×ˢ B₁)) +
          tailTimeNorm p J s (1 / 2) 0 u + mixedLpNorm q r J D f ≤ 1 := by
    rw [hOriginalMass.1]
    exact hData
  have hWeighted := hTail τ hτ hτ₁ p hp.le Ω hΩ.1 K hK u f hWeak hZero
    hFfinite hTfinite
  let Wbound : ℝ≥0∞ := ENNReal.ofReal (Ctail * (2 / (1 - τ)) ^ k)
  have hMeasGlobal : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) :=
    hWeak.2.2.2.1.mono_measure
      (Measure.restrict_mono (Set.prod_mono hIJ (subset_univ _)) le_rfl)
  have hTailLocal : tailTimeNorm p I s (R * (1 / 2)) x₀ u ≤
      ENNReal.ofReal ((3 : ℝ) ^ n * (R * (1 / 2)) ^ (-(d : ℝ))) * Wbound :=
    donor_recentered_tail_bound hd hs hR hR₁ hx₀ u hIτ hSumFull hWeighted hMeasGlobal
  have hAffineData := sharp_boundary_equation_affine_data
    hd hs (univ : Set (Space d)) isOpen_univ K t₀ x₀ R hR O q r u f
    (by simpa only [univ_inter] using hWeakLocal) hZeroLocal
  rcases hAffineData with ⟨hWeak₁, hZero₁, hFScale⟩
  have hWeakNormed : IsWeakSolution s K₁ J₁ (univ ∩ B₁) U₁ G₁ := by
    simpa only [preimage_univ] using hWeak₁
  have hZeroNormed : U₁ =ᵐ[volume.restrict (J₁ ×ˢ (B₁ \ univ))] 0 := by
    simpa only [preimage_univ] using hZero₁
  have hK₁ : IsEllipticKernel s lower upper K₁ :=
    IsEllipticKernel.rescale hK t₀ x₀ R hR O
  have hKH₁ : IsHolderKernelOn s σ upper (cylinder s univ 1) K₁ := by
    have h := IsHolderKernelOn.rescale hKH hs hσ (hlower.le.trans hupper)
      t₀ x₀ R hR hR₁ O
    rw [spacetimeAffine_preimage_cylinder] at h
    simpa only [cylinder, univ_inter, Real.one_rpow] using h
  have hFullMassBound : eLpNorm u 2 (volume.restrict (J ×ˢ B₁)) ≤ 1 := by
    rw [hOriginalMass.1]
    exact hLdata
  have hL2Normed : eLpNorm U₁ 2 (volume.restrict (cylinder s univ 1)) ≤ Lbound :=
    donor_affine_mass_bound hR u K₁ G₁ hIJ hB₁ hWeakNormed hZeroNormed hFullMassBound
  have hβ : 0 < 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q) := by
    linarith only [hGap, hs]
  let β : ℝ := 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q)
  have hFLocal : mixedLpNorm q r I B f ≤ mixedLpNorm q r J D f :=
    Variational.Applications.frozen_mixed_source_norm_mono q r hIJ hBall
      hWeak.2.2.2.2.1
  have hFNormed : mixedLpNorm q r J₁ B₁ G₁ ≤ 1 := by
    have hScale' : mixedLpNorm q r J₁ B₁ G₁ =
        ENNReal.ofReal (R ^ β) * mixedLpNorm q r I B f := by
      simpa only [J₁, B₁, B, I, G₁, P, β, preimage_univ, univ_inter] using hFScale
    exact donor_affine_source_bound hR hR₁ hβ.le hFLocal hFdata hScale'
  have hTNormed : tailTimeNorm p J₁ s (1 / 2) 0 U₁ ≤ Tbound := by
    have hAffine := ordinary_tail_time_norm_affine hd hs p t₀ x₀ hR O
      (ρ := 1 / 2) (by norm_num) u hMeasGlobal
    have hAffine' : tailTimeNorm p J₁ s (1 / 2) 0 U₁ =
        ENNReal.ofReal (R ^ (-(2 * s) * invExponent p)) *
          tailTimeNorm p I s (R * (1 / 2)) x₀ u := by
      simpa only [J₁, U₁] using hAffine
    rw [hAffine']
    dsimp only [Tbound, Wbound]
    calc
      _ ≤ ENNReal.ofReal (R ^ (-(2 * s) * invExponent p)) *
          (ENNReal.ofReal ((3 : ℝ) ^ n * (R * (1 / 2)) ^ (-(d : ℝ))) *
            ENNReal.ofReal (Ctail * (2 / (1 - τ)) ^ k)) :=
        mul_le_mul' le_rfl hTailLocal
      _ = _ := by ac_rfl
  have hNormalizedData :
      eLpNorm U₁ 2 (volume.restrict (cylinder s univ 1)) +
        tailTimeNorm p J₁ s (1 / 2) 0 U₁ + mixedLpNorm q r J₁ B₁ G₁ ≤ Nbound := by
    dsimp only [Nbound]
    exact add_le_add (add_le_add hL2Normed hTNormed) hFNormed
  have hNormalizedTailFinite : tailTimeNorm p J₁ s (1 / 2) 0 U₁ < ∞ :=
    hTNormed.trans_lt hTboundFinite
  have hNormalizedSourceFinite : mixedLpNorm q r J₁ B₁ G₁ < ∞ :=
    lt_of_le_of_lt hFNormed ENNReal.one_lt_top
  have hNormalizedSourceFinite' : mixedLpNorm q r J₁ (univ ∩ B₁) G₁ < ∞ := by
    simpa only [univ_inter] using hNormalizedSourceFinite
  have hNormalizedData' :
      eLpNorm U₁ 2 (volume.restrict (cylinder s univ 1)) +
        tailTimeNorm p J₁ s (1 / 2) 0 U₁ +
        mixedLpNorm q r J₁ (univ ∩ B₁) G₁ ≤ Nbound := by
    simpa only [univ_inter] using hNormalizedData
  obtain ⟨V, hV, hVClosed, hVNorm, _⟩ := hSharp K₁ hK₁ hKH₁ U₁ G₁
    hWeakNormed hZeroNormed hNormalizedTailFinite hNormalizedSourceFinite'
  have hVNorm' : parabolicHolderNorm s s (closure (cylinder s univ (1 / 2))) V ≤
      ENNReal.ofReal (Csharp * Nbound.toReal) := by
    calc
      _ ≤ ENNReal.ofReal Csharp * Nbound := by
        exact hVNorm.trans (mul_le_mul' le_rfl hNormalizedData')
      _ = ENNReal.ofReal (Csharp * Nbound.toReal) := by
        rw [ENNReal.ofReal_mul hCsharp.le, ENNReal.ofReal_toReal hNboundFinite.ne]
  exact donor_physical_representative_bound hs hR hR₁ u U V hIJ hB₁ hRep
    hV hVClosed hVNorm'

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
