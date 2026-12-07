/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalFiniteLpOriginalL2Bound
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedOriginalDataWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Interior.QuantitativeTailRecenter
import MathLeanDirichletHeatKernelBounds.Internal.Interior.FiniteCylinderCoverTimeBuffer
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.FiniteCoverLpTop
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedMixedForcing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Quantitative original-data bounds on every fixed inner cylinder.
The physical sixth-cylinder estimate and buffered weighted-tail estimate give
a common bound on a finite cover. The constant precedes the temporal tail
exponent and all solution data. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

/-- Original spacetime L2, finite-p ordinary tail and mixed forcing control the
supremum on every fixed smaller unit cylinder, uniformly in `p ≥ 2`. -/
theorem publicWeak_finiteLp_tail_unit_inner_L2_bound
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) (q r qprime rprime : ℝ≥0∞)
    [ENNReal.HolderConjugate q qprime] [ENNReal.HolderConjugate r rprime]
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℝ≥0∞), 2 ≤ p →
        ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (K : Kernel d),
          IsEllipticKernel s lambda Lambda K → ∀ (u f : SpaceTime d → ℝ),
            IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ Metric.ball 0 (1 : ℝ)) u f →
            u =ᵐ[volume.restrict
              (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
            mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ Metric.ball 0 (1 : ℝ)) f < ∞ →
            tailTimeNorm p (Ioo (-1) 0) s (1 / 2 : ℝ) 0 u < ∞ →
            eLpNorm u ∞ (volume.restrict
              (centeredCylinder s (univ : Set (Space d)) 0 0 θ)) ≤
              ENNReal.ofReal C *
                (eLpNorm u 2 (volume.restrict
                    (Ioo (-1) 0 ×ˢ Metric.ball (0 : Space d) 1)) +
                  tailTimeNorm p (Ioo (-1) 0) s (1 / 2 : ℝ) 0 u +
                  mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ Metric.ball 0 (1 : ℝ)) f) := by
  obtain ⟨Cp, hCp, hphysical⟩ := publicWeak_physical_finiteLp_tail_sixth_L2_bound
    hd hs0 hs1 hds q r qprime rprime hq hr hgap lambda Lambda hlambda hLambda
  obtain ⟨Cw, hCw, hweighted⟩ := publicWeak_buffered_weightedTail_original_L2_bound
    hd hs0 hs1 hds q r hq hr hgap lambda Lambda hlambda hLambda
  let τ : ℝ := (θ + 1) / 2
  have hτhalf : (1 : ℝ) / 2 ≤ τ := by dsimp [τ]; linarith only [hθ]
  have hτpos : 0 < τ := lt_of_lt_of_le (by norm_num) hτhalf
  have hθτ : θ < τ := by dsimp [τ]; linarith only [hθ1]
  have hτ1 : τ < 1 := by dsimp [τ]; linarith only [hθ1]
  have htimeGap : 0 < τ ^ (2 * s) - θ ^ (2 * s) :=
    sub_pos.mpr (Real.rpow_lt_rpow hθ.le hθτ (by positivity))
  obtain ⟨R, hR, hRspace, hRtime⟩ := admissibleRadius_exists
    (2 * s) 1 (τ ^ (2 * s) - θ ^ (2 * s)) (1 - θ)
    (by positivity) (by norm_num) htimeGap (sub_pos.mpr hθ1)
  simp only [one_mul] at hRspace hRtime
  have hR1 : R ≤ 1 := by linarith only [hRspace, hθ]
  obtain ⟨centers, htime, hspace, hcover⟩ :=
    finite_cylinder_cover_of_time_buffer_radius (d := d) s θ τ (1 / 6) (by norm_num)
      hs0 hθ hθ1 hθτ R hR hRspace hRtime
  let Acoef : ℝ := R ^ (-(d : ℝ) / 2 - s)
  let Tcoef : ℝ := R ^ (-s)
  let Rcoef : ℝ := (3 : ℝ) ^ ((d : ℝ) + 2 * s) * (R / 2) ^ (-(d : ℝ))
  let Wcoef : ℝ := Cw * (2 / (1 - τ)) ^ ((d : ℝ) + s + 1)
  let C : ℝ := Cp * (Acoef + Tcoef * (Rcoef * Wcoef) + 1)
  have hAcoef : 0 < Acoef := Real.rpow_pos_of_pos hR _
  have hTcoef : 0 < Tcoef := Real.rpow_pos_of_pos hR _
  have hRcoef : 0 < Rcoef := by dsimp [Rcoef]; positivity
  have hWcoef : 0 < Wcoef := by dsimp [Wcoef]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro p hp Ω hΩ K hK u f hweak hzero hsource htail
  let I : Set ℝ := Ioo (-1) 0
  let B : Set (Space d) := Metric.ball 0 (1 : ℝ)
  let D : Set (Space d) := Ω ∩ B
  let Itau : Set ℝ := backwardInterval s 0 τ
  let Qθ : Set (SpaceTime d) := centeredCylinder s (univ : Set (Space d)) 0 0 θ
  let A : ℝ≥0∞ := eLpNorm u 2 (volume.restrict (I ×ˢ B))
  let T : ℝ≥0∞ := tailTimeNorm p I s (1 / 2 : ℝ) 0 u
  let F : ℝ≥0∞ := mixedLpNorm q r I D f
  let Data : ℝ≥0∞ := A + T + F
  change eLpNorm u ∞ (volume.restrict Qθ) ≤ ENNReal.ofReal C * Data
  by_cases hAtop : A = ∞
  · have hDtop : Data = ∞ := by simp only [Data, hAtop, top_add]
    rw [hDtop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hC)]
    exact le_top
  have hDataFinite : Data < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hAtop, htail⟩, hsource⟩
  have hAle : A ≤ Data := (le_add_right le_rfl).trans (le_add_right le_rfl)
  have hFle : F ≤ Data := le_add_left le_rfl
  have hτpow : τ ^ (2 * s) < 1 := Real.rpow_lt_one hτpos.le hτ1 (by positivity)
  have hItau : Itau ⊆ I := by
    intro t ht
    change 0 - τ ^ (2 * s) < t ∧ t < 0 at ht
    simp only [zero_sub] at ht
    exact ⟨(neg_lt_neg hτpow).trans ht.1, ht.2⟩
  have humeas : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ (univ : Set (Space d)))) := hweak.2.2.2.1
  have huTau : AEStronglyMeasurable u
      (volume.restrict (Itau ×ˢ (univ : Set (Space d)))) :=
    humeas.mono_measure (Measure.restrict_mono (Set.prod_mono hItau (Subset.rfl)) le_rfl)
  let W : ℝ≥0∞ := eLpNorm (fun t => weightedTailNorm s (fun x => u (t, x))) p
    (volume.restrict Itau)
  have hW : W ≤ ENNReal.ofReal Wcoef * Data :=
    hweighted τ hτhalf hτ1 p hp Ω hΩ K hK u f hweak hzero hsource htail
  have hWfinite : W < ∞ := hW.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDataFinite)
  have hinvP : invExponent p ≤ (1 / 2 : ℝ) := by
    have hInv := ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ∞)
      (ENNReal.inv_le_inv.mpr hp)
    simpa [invExponent] using hInv
  have htailFactor : R ^ (-2 * s * invExponent p) ≤ Tcoef := by
    apply Real.rpow_le_rpow_of_exponent_ge hR hR1
    have hmul := mul_le_mul_of_nonneg_left hinvP (by positivity : 0 ≤ 2 * s)
    linarith only [hmul]
  have hsourceFactor : R ^
      (2 * s - 2 * s * invExponent q - (d : ℝ) * invExponent r) ≤ 1 :=
    Real.rpow_le_one hR.le hR1 (by linarith only [hgap])
  let child : (ℝ × Space d) → Set (SpaceTime d) := fun c =>
    centeredCylinder s (univ : Set (Space d)) c.1 c.2 (R / 6)
  have hchildMeas (c : ℝ × Space d) : MeasurableSet (child c) := by
    exact measurableSet_Ioo.prod
      (MeasurableSet.univ.inter Metric.isOpen_ball.measurableSet)
  have hlocal (c : ℝ × Space d) (hc : c ∈ centers) :
      eLpNorm u ∞ (volume.restrict (child c)) ≤ ENNReal.ofReal C * Data := by
    let J : Set ℝ := backwardInterval s c.1 R
    let Bc : Set (Space d) := Metric.ball c.2 R
    let E : Set (Space d) := Ω ∩ Bc
    have hJtau : J ⊆ Itau := by simpa only [J, Itau, backwardInterval, zero_sub] using htime c hc
    have hJI : J ⊆ I := hJtau.trans hItau
    have hBc : Bc ⊆ B := hspace c hc
    have hED : E ⊆ D := Set.inter_subset_inter_right _ hBc
    have htimeWeak : IsWeakSolution s K J D u f :=
      IsWeakSolution.restrict_time s K I J D u f hweak isOpen_Ioo hJI
    have hEopen : IsOpen E := hΩ.inter Metric.isOpen_ball
    have hchildWeak : IsWeakSolution s K J E u f :=
      IsWeakSolution.restrict_space s K J D E u f htimeWeak hEopen hED
    have hzeroChild : u =ᵐ[volume.restrict (J ×ˢ (Bc \ Ω))] 0 :=
      ae_restrict_of_ae_restrict_of_subset
        (Set.prod_mono hJI (Set.sdiff_subset_sdiff_left hBc)) hzero
    have hsourceChild : mixedLpNorm q r J E f ≤ F := by
      have hsp := mixedLpNorm_spatial_mul_restrict_le q r J hEopen.measurableSet hED
        (fun _ : Space d => (1 : ℝ)) measurable_const (fun _ _ => by norm_num) f
        htimeWeak.2.2.2.2.1
      have hspBound : mixedLpNorm q r J E f ≤ mixedLpNorm q r J D f := by
        simpa only [one_mul] using hsp.2
      exact hspBound.trans (mixedLpNorm_mono_time q r hJI D f)
    have hsourceFinite : mixedLpNorm q r J E f < ∞ := hsourceChild.trans_lt hsource
    have hmass : eLpNorm u 2 (volume.restrict (J ×ˢ Bc)) ≤ A :=
      eLpNorm_mono_measure _ (Measure.restrict_mono (Set.prod_mono hJI hBc) le_rfl)
    have hcenter : ‖c.2‖ ≤ 1 := by
      have hmem := hBc (Metric.mem_ball_self hR)
      exact (by simpa only [B, Metric.mem_ball, dist_zero_right] using hmem : ‖c.2‖ < 1).le
    have htailTau : tailTimeNorm p Itau s (R / 2) c.2 u ≤ ENNReal.ofReal Rcoef * W :=
      tailTimeNorm_le_uniform_weightedTailTimeNorm hd hs0 (by positivity)
        (by linarith only [hR1]) c.2 hcenter p Itau u huTau
    have htailChild : tailTimeNorm p J s (R / 2) c.2 u ≤
        ENNReal.ofReal (Rcoef * Wcoef) * Data := by
      calc
        tailTimeNorm p J s (R / 2) c.2 u ≤ tailTimeNorm p Itau s (R / 2) c.2 u :=
          eLpNorm_mono_measure _ (Measure.restrict_mono hJtau le_rfl)
        _ ≤ ENNReal.ofReal Rcoef * W := htailTau
        _ ≤ ENNReal.ofReal Rcoef * (ENNReal.ofReal Wcoef * Data) := mul_le_mul_right hW _
        _ = _ := by rw [ENNReal.ofReal_mul hRcoef.le, mul_assoc]
    have htailFinite : tailTimeNorm p J s (R / 2) c.2 u < ∞ :=
      htailChild.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDataFinite)
    have hphys := hphysical p hp Ω hΩ K hK c.1 c.2 R hR u f
      hchildWeak hzeroChild hsourceFinite htailFinite
    have htermA : ENNReal.ofReal Acoef * eLpNorm u 2 (volume.restrict (J ×ˢ Bc)) ≤
        ENNReal.ofReal Acoef * Data := mul_le_mul_right (hmass.trans hAle) _
    have htermT : ENNReal.ofReal (R ^ (-2 * s * invExponent p)) *
        tailTimeNorm p J s (R / 2) c.2 u ≤
          ENNReal.ofReal (Tcoef * (Rcoef * Wcoef)) * Data := by
      calc
        _ ≤ ENNReal.ofReal Tcoef * (ENNReal.ofReal (Rcoef * Wcoef) * Data) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal htailFactor) htailChild
        _ = _ := by
          rw [ENNReal.ofReal_mul hTcoef.le]
          simp only [mul_assoc]
    have htermF : ENNReal.ofReal
        (R ^ (2 * s - 2 * s * invExponent q - (d : ℝ) * invExponent r)) *
        mixedLpNorm q r J E f ≤ Data := by
      have hcoef : ENNReal.ofReal
          (R ^ (2 * s - 2 * s * invExponent q - (d : ℝ) * invExponent r)) ≤ 1 := by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hsourceFactor
      exact (mul_le_mul' hcoef hsourceChild).trans (by simpa only [one_mul] using hFle)
    calc
      _ ≤ ENNReal.ofReal Cp *
          (ENNReal.ofReal Acoef * eLpNorm u 2 (volume.restrict (J ×ˢ Bc)) +
            ENNReal.ofReal (R ^ (-2 * s * invExponent p)) * tailTimeNorm p J s (R / 2) c.2 u +
            ENNReal.ofReal
              (R ^ (2 * s - 2 * s * invExponent q - (d : ℝ) * invExponent r)) *
              mixedLpNorm q r J E f) := hphys
      _ ≤ ENNReal.ofReal Cp *
          (ENNReal.ofReal Acoef * Data +
            ENNReal.ofReal (Tcoef * (Rcoef * Wcoef)) * Data + Data) :=
        mul_le_mul_right (add_le_add (add_le_add htermA htermT) htermF) _
      _ = ENNReal.ofReal C * Data := by
        dsimp [C]
        rw [ENNReal.ofReal_mul hCp.le,
          ENNReal.ofReal_add (by positivity : 0 ≤ Acoef + Tcoef * (Rcoef * Wcoef))
            (by norm_num : 0 ≤ (1 : ℝ)),
          ENNReal.ofReal_add hAcoef.le (by positivity), ENNReal.ofReal_one]
        ring
  have hQmeas : MeasurableSet Qθ := measurableSet_Ioo.prod
    (MeasurableSet.univ.inter Metric.isOpen_ball.measurableSet)
  have hQsub : Qθ ⊆ I ×ˢ (univ : Set (Space d)) := by
    intro z hz
    have hθpow : θ ^ (2 * s) < 1 := Real.rpow_lt_one hθ.le hθ1 (by positivity)
    have hleft : -(θ ^ (2 * s)) < z.1 := by
      simpa only [zero_sub] using hz.1.1
    exact ⟨⟨(neg_lt_neg hθpow).trans hleft, hz.1.2⟩, Set.mem_univ _⟩
  apply eLpNorm_top_le_of_finite_cover volume u Qθ hQmeas centers child
    (fun c _ => hchildMeas c) _
    (humeas.mono_measure (Measure.restrict_mono hQsub le_rfl)) (ENNReal.ofReal C * Data) hlocal
  simpa only [child, Qθ, div_eq_mul_inv, one_mul] using hcover

end MathLeanDirichletHeatKernelBounds.Internal.Interior
