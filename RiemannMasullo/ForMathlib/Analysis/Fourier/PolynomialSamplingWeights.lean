module

public import RiemannMasullo.ForMathlib.Analysis.Distribution.TestFunction.Schwartz
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import RiemannMasullo.ForMathlib.Analysis.Distribution.SchwartzSpace.Complete
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Polynomial growth of weights of bounded Fourier samples

Uniform boundedness on the Fréchet space of smooth functions supported on a fixed
compact set gives control by finitely many derivative seminorms. Modulating a
single test of nonzero integral bounds the sample weights polynomially in the
frequencies.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions SchwartzMap Topology NNReal Uniformity

namespace RiemannMasullo

private theorem pointwise_bounded_fourier_compacts {ι : Type*} (K : Compacts ℝ) (t : ι → ℝ) (w : ι → ℂ)
    (h : ∀ k : 𝓓_{K}(ℝ, ℂ), BddAbove (range fun i ↦
      ‖w i * ∫ r : ℝ, k r * Complex.exp (↑(t i * r) * Complex.I)‖)) :
    ∃ s : Finset ℕ, ∃ C : ℝ≥0, ∀ i : ι, ∀ k : 𝓓_{K}(ℝ, ℂ),
      ‖w i * ∫ r : ℝ, k r * Complex.exp (↑(t i * r) * Complex.I)‖ ≤
        C * s.sup (ContDiffMapSupportedIn.seminorm ℂ ℝ ℂ ⊤ K) k := by
  let D := 𝓓_{K}(ℝ, ℂ)
  have : CompleteSpace 𝓢(ℝ, ℂ) := completeSpace_schwartzMap
  have he := isClosedEmbedding_supportedToSchwartzCLM K
  have : CompleteSpace D := (completeSpace_iff_isComplete_range
    (AddMonoidHom.isUniformInducing_of_isInducing he.isInducing)).mpr he.isClosed_range.isComplete
  have : FirstCountableTopology D := (ContDiffMapSupportedIn.withSeminorms ℂ ℝ ℂ ⊤ K).firstCountableTopology
  have : IsCountablyGenerated (𝓤 D) := IsUniformAddGroup.uniformity_countably_generated
  let A (i : ι) : D →L[ℂ] ℂ := w i • ContDiffMapSupportedIn.integralAgainstBilinCLM
    (ContinuousLinearMap.mul ℂ ℂ) volume (fun r : ℝ ↦ Complex.exp (↑(t i * r) * Complex.I))
  have hA (i : ι) (k : D) : A i k = w i * ∫ r : ℝ, k r * Complex.exp (↑(t i * r) * Complex.I) := by
    have hc : Continuous (fun r : ℝ ↦ Complex.exp (↑(t i * r) * Complex.I)) := by fun_prop
    simp only [A, smul_apply,
      ContDiffMapSupportedIn.integralAgainstBilinCLM_eq_integral (hc.continuousOn.integrableOn_compact K.isCompact),
      ContinuousLinearMap.mul_apply', smul_eq_mul]
  let p (i : ι) := (normSeminorm ℂ ℂ).comp (A i).toLinearMap
  have hb : BddAbove (range p) := Seminorm.bddAbove_range_iff.mpr fun k ↦ by
    simpa only [p, Seminorm.comp_apply, coe_normSeminorm, ContinuousLinearMap.coe_coe, hA] using h k
  have hq : Continuous ((⨆ i, p i) : Seminorm ℂ D) := by
    rw [Seminorm.coe_iSup_eq hb]
    exact Seminorm.continuous_iSup p (fun i ↦ (A i).continuous.norm) hb
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℂ ℝ ℂ ⊤ K) (⨆ i, p i) hq
  refine ⟨s, C, fun i k ↦ ?_⟩
  rw [← hA]
  exact ((le_ciSup hb i) k).trans (hC k)

private def fourierPhase (t r : ℝ) : ℂ := Complex.exp (↑(t * r) * Complex.I)

private theorem fourierPhase_smooth (t : ℝ) : ContDiff ℝ (∞) (fourierPhase t) :=
  Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)

private theorem fourierPhase_deriv (t : ℝ) (n : ℕ) :
    iteratedDeriv n (fourierPhase t) = fun r ↦ ((t : ℂ) * Complex.I) ^ n * fourierPhase t r := by
  have hd (r : ℝ) : HasDerivAt (fourierPhase t) (fourierPhase t r * ((t : ℂ) * Complex.I)) r := by
    have h := (((hasDerivAt_id r).const_mul t).ofReal_comp.mul_const Complex.I).cexp
    rw [show fourierPhase t = (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) from
      funext fun x ↦ by simp [fourierPhase]]
    simpa using h
  induction n with
  | zero => simp
  | succ n ih =>
    ext r
    rw [iteratedDeriv_succ, ih]
    change deriv (fun y ↦ ((t : ℂ) * Complex.I) ^ n * fourierPhase t y) r = _
    rw [((hd r).const_mul _).deriv, pow_succ]
    ring

private theorem fourierPhase_norm_deriv (t : ℝ) (n : ℕ) (r : ℝ) :
    ‖iteratedDeriv n (fourierPhase t) r‖ = |t| ^ n := by
  rw [fourierPhase_deriv]
  simp [fourierPhase, Complex.norm_exp]

/-- Multiplying a fixed compact test by a phase of frequency t grows at most
like the nth power of `1 + |t|` in the nth derivative seminorm. -/
private theorem fourierPhase_seminorm {K : Compacts ℝ} (φ : 𝓓_{K}(ℝ, ℂ)) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ,
      (ContDiffMapSupportedIn.seminorm ℂ ℝ ℂ ⊤ K n)
        (ContDiffMapSupportedIn.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (fourierPhase_smooth t) φ) ≤
        B * (1 + |t|) ^ n := by
  let P := ContDiffMapSupportedIn.seminorm ℂ ℝ ℂ ⊤ K
  let B := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * P i φ
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (apply_nonneg _ _)
  refine ⟨B, hB, fun t ↦ (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ (by positivity) _ _).mpr fun r hr ↦ ?_⟩
  change ‖iteratedFDeriv ℝ n (fun u ↦ φ u * fourierPhase t u) r‖ ≤ _
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_fun_mul (φ.contDiff.of_le (by simp)).contDiffAt
    ((fourierPhase_smooth t).of_le (by simp)).contDiffAt]
  apply (norm_sum_le ..).trans
  dsimp only [B]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [norm_mul, norm_mul, fourierPhase_norm_deriv]
  simp only [Complex.norm_natCast]
  have hder : ‖iteratedDeriv i (φ : ℝ → ℂ) r‖ ≤ P i φ := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ
  have hpow : |t| ^ (n - i) ≤ (1 + |t|) ^ n :=
    (pow_le_pow_left₀ (abs_nonneg t) (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg t]) (Nat.sub_le _ _))
  gcongr

/-- A pointwise bounded family of weighted Fourier evaluations on a fixed
compact test space has weights of polynomial growth in the frequency, provided
the space contains a test of nonzero integral. -/
theorem polynomial_weight_of_pointwise_bounded_fourier {ι : Type*} (K : Compacts ℝ)
    (φ : 𝓓_{K}(ℝ, ℂ)) (hφ : (∫ r : ℝ, φ r) ≠ 0) (t : ι → ℝ) (w : ι → ℂ)
    (h : ∀ k : 𝓓_{K}(ℝ, ℂ), BddAbove (range fun i ↦
      ‖w i * ∫ r : ℝ, k r * Complex.exp (↑(t i * r) * Complex.I)‖)) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ i, ‖w i‖ ≤ C * (1 + |t i|) ^ N := by
  classical
  obtain ⟨s, C, hC⟩ := pointwise_bounded_fourier_compacts K t w h
  choose B hB hP using fourierPhase_seminorm φ
  let b := ∑ j ∈ s, B j
  let N := s.sup id
  have hb : 0 ≤ b := Finset.sum_nonneg fun j _ ↦ hB j
  have hp : 0 < ‖∫ r : ℝ, φ r‖ := norm_pos_iff.mpr hφ
  refine ⟨((C : ℝ) * b + 1) / ‖∫ r : ℝ, φ r‖, by positivity, N, fun i ↦ ?_⟩
  let k := ContDiffMapSupportedIn.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (fourierPhase_smooth (-(t i))) φ
  have hcancel : (∫ r : ℝ, k r * Complex.exp (↑(t i * r) * Complex.I)) = ∫ r : ℝ, φ r := by
    apply integral_congr_ae
    filter_upwards with r
    change φ r * Complex.exp (↑(-(t i) * r) * Complex.I) * Complex.exp (↑(t i * r) * Complex.I) = _
    rw [mul_assoc, ← Complex.exp_add, neg_mul, Complex.ofReal_neg, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
  have hsup : s.sup (ContDiffMapSupportedIn.seminorm ℂ ℝ ℂ ⊤ K) k ≤ b * (1 + |t i|) ^ N := by
    refine Seminorm.finset_sup_apply_le (by positivity) fun j hj ↦ ?_
    have hB' : B j ≤ b := Finset.single_le_sum (fun l _ ↦ hB l) hj
    have hjN : j ≤ N := Finset.le_sup (f := id) hj
    have hp' := hP j (-t i)
    rw [abs_neg] at hp'
    exact hp'.trans (mul_le_mul hB' (pow_le_pow_right₀ (by linarith [abs_nonneg (t i)]) hjN)
      (by positivity) hb)
  have hh := hC i k
  rw [hcancel, norm_mul] at hh
  have hn : 0 ≤ (1 + |t i|) ^ N := by positivity
  calc ‖w i‖ ≤ ((C : ℝ) * b * (1 + |t i|) ^ N) / ‖∫ r : ℝ, φ r‖ :=
        (le_div_iff₀ hp).mpr (hh.trans ((mul_le_mul_of_nonneg_left hsup C.coe_nonneg).trans_eq (mul_assoc _ _ _).symm))
       _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        gcongr
        linarith

end RiemannMasullo
