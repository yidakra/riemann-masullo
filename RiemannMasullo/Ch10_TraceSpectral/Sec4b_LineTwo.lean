module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b
public import RiemannMasullo.Ch10_TraceSpectral.Sec3_LineGaps
public import RiemannMasullo.ForMathlib.Analysis.Fourier.HatEnergy
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import RiemannMasullo.Ch10_TraceSpectral.Sec2_Basepoint
import RiemannMasullo.Ch10_TraceSpectral.Sec3_TraceClass
import RiemannMasullo.Ch11_ShellStructure.Sec2a
import RiemannMasullo.ForMathlib.Topology.Algebra.InfiniteSum.PolynomialCount
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # The geometric part of Theorem 10.4.3.5(2) at width zero and Sobolev order two

This file proves the two hypotheses `henergy` and `hscalar` of the reduction
`Isolated.spectralStripGeometricKernel_blocks_bddAbove_of_lineEnergy` (#7481). With them,
`Sec4b_Isolated` proves the case `α = 0`, `s = 2` of the open statement
`Isolated.spectralStripGeometricKernel_blocks_bddAbove` (#7406). This file does not import
`Sec4b_Isolated`.

At width zero and order two every zero keeps one jet, the Sobolev space is
`L²(μ𝔽 · (1 + L²))` with `L` the logarithm of the norm, and `logNorm` sends `μ𝔽` to
`c • volume` (`lineTwoScalar`). The isometric lift of the basis vector at a zero `z` of the
component `ω`, ordinate `γ`, is `conj (χ ω)` times a profile of `L` built from the Riesz
vectors at `γ` and at the two neighbouring zeros of the same component
(`lineTwo_section_profile_core`); its angular Fourier transform is the hat function divided by
`c` (`fourier_hatProfile`). Convolution by the test multiplies that transform by the Mellin
transform of the test on the line (`outputProfile_fourier`). The energy inequality `henergy`
then follows from the one-dimensional estimate `lineHatEnergy` with nothing lost in the
constants.

For `hscalar` (`lineTwo_summable_sqrt_lineEnergy`), the Mellin transform of the test decays on
vertical strips faster than any power of the height and of the size `κ` of
`exists_spectralLevel`, uniformly in the character, once the character is trivial on the image
of a norm section; the Cauchy estimate gives the same decay for its derivative on the line. The
zeros of one angular type in a window of length one number at most a constant times
`1 + κ + |k|` (Jensen), and the angular types that see the test are counted polynomially in `κ`.
An arbitrary basepoint choice is compared with one trivial on a norm section by a translation of
the heights of each angular type. The argument uses the weight `½ e^{-2|t - γ|}` only through
its nonnegativity and its polynomial moments, so it is stated for any such weight
(`line_summable_sqrt_weightedEnergy`).
-/

@[expose] public noncomputable section

open Filter MeasureTheory NumberField Set
open scoped NNReal ENNReal NumberField.AdeleRing Topology InnerProductSpace

namespace RiemannMasullo

set_option quotPrecheck false

/-! ## The hat on the line -/

/-- The hat profile is continuous. -/
theorem hatProfile_continuous (c γ tm tp : ℝ) : Continuous (hatProfile c γ tm tp) := by
  unfold hatProfile
  refine Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp ?_)
  exact (continuous_const.add (continuous_pow 2) : Continuous fun τ : ℝ ↦ (1 : ℝ) + τ ^ 2).inv₀
    fun τ ↦ (by positivity : (1 : ℝ) + τ ^ 2 ≠ 0)

/-- The hat profile is bounded by a multiple of `(1 + τ²)⁻¹`. -/
theorem hatProfile_bound (c γ tm tp : ℝ) :
    ∃ K, ∀ τ, ‖hatProfile c γ tm tp τ‖ ≤ K * (1 + τ ^ 2)⁻¹ := by
  refine ⟨‖(((c * Real.pi)⁻¹ : ℝ) : ℂ)‖ *
    (‖(((1 + gapWeight (γ - tm) + gapWeight (tp - γ)) : ℝ) : ℂ)‖ +
      ‖((gapWeight (γ - tm) * Real.exp (γ - tm) : ℝ) : ℂ)‖ +
      ‖((gapWeight (tp - γ) * Real.exp (tp - γ) : ℝ) : ℂ)‖), fun τ ↦ ?_⟩
  unfold hatProfile
  have hr : (0 : ℝ) ≤ (1 + τ ^ 2)⁻¹ := by positivity
  rw [norm_mul, norm_mul, Complex.norm_real ((1 + τ ^ 2)⁻¹), Real.norm_of_nonneg hr]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hr
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- To the right of the right neighbour the hat vanishes. -/
theorem hatFn_eq_zero_of_ge {γ tm tp ξ : ℝ} (hm : tm ≤ γ) (hp : γ < tp) (hξ : tp ≤ ξ) :
    hatFn γ tm tp ξ = 0 := by
  unfold hatFn gapWeight
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ ξ - γ), abs_of_nonneg (by linarith : (0 : ℝ) ≤ ξ - tm),
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ ξ - tp)]
  have he : Real.exp (2 * (tp - γ)) - 1 ≠ 0 := by
    have := Real.one_lt_exp_iff.mpr (by linarith : (0 : ℝ) < 2 * (tp - γ)); linarith
  have e1 : Real.exp (γ - tm) * Real.exp (-(ξ - tm)) = Real.exp (-(ξ - γ)) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (tp - γ) * Real.exp (-(ξ - tp)) =
      Real.exp (2 * (tp - γ)) * Real.exp (-(ξ - γ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [mul_assoc (1 / (Real.exp (2 * (γ - tm)) - 1)), e1, mul_assoc (1 / (Real.exp (2 * (tp - γ)) - 1)), e2]
  calc _ = Real.exp (-(ξ - γ)) * (1 - 1 / (Real.exp (2 * (tp - γ)) - 1) *
        (Real.exp (2 * (tp - γ)) - 1)) := by ring
    _ = 0 := by rw [one_div, inv_mul_cancel₀ he]; ring

/-- To the left of the left neighbour the hat vanishes. -/
theorem hatFn_eq_zero_of_le {γ tm tp ξ : ℝ} (hm : tm < γ) (hp : γ ≤ tp) (hξ : ξ ≤ tm) :
    hatFn γ tm tp ξ = 0 := by
  unfold hatFn gapWeight
  rw [abs_of_nonpos (by linarith : ξ - γ ≤ 0), abs_of_nonpos (by linarith : ξ - tm ≤ 0),
    abs_of_nonpos (by linarith : ξ - tp ≤ 0)]
  have he : Real.exp (2 * (γ - tm)) - 1 ≠ 0 := by
    have := Real.one_lt_exp_iff.mpr (by linarith : (0 : ℝ) < 2 * (γ - tm)); linarith
  have e1 : Real.exp (γ - tm) * Real.exp (-(-(ξ - tm))) =
      Real.exp (2 * (γ - tm)) * Real.exp (-(-(ξ - γ))) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have e2 : Real.exp (tp - γ) * Real.exp (-(-(ξ - tp))) = Real.exp (-(-(ξ - γ))) := by
    rw [← Real.exp_add]; ring_nf
  rw [mul_assoc (1 / (Real.exp (2 * (γ - tm)) - 1)), e1, mul_assoc (1 / (Real.exp (2 * (tp - γ)) - 1)), e2]
  calc _ = Real.exp (-(-(ξ - γ))) * (1 - 1 / (Real.exp (2 * (γ - tm)) - 1) *
        (Real.exp (2 * (γ - tm)) - 1)) := by ring
    _ = 0 := by rw [one_div, inv_mul_cancel₀ he]; ring

/-! ## The adelic pieces at width zero and order two -/

section Adelic

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "ν𝔽" => canonicalModulatedHaar (G := IdeleClassGroup (𝓞 F) F)
  (continuousIdeleClassNorm F) ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
local notation "L" => logIdeleClassNorm F
local notation "W₂" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 2

local instance lineTwoCanonicalHaar : (ν𝔽).IsHaarMeasure :=
  (existsUnique_canonicalModulatedHaar (G := IdeleClassGroup (𝓞 F) F) (continuousIdeleClassNorm F)
    ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩).exists.choose_spec.1

/-- The scalar of the log-norm pushforward: `logNorm` sends `μ𝔽` to `c • volume`.
It is the same `haarScalarFactor` as in `spectralLineTwoWave_inner`. -/
noncomputable def lineTwoScalar (F : Type*) [Field F] [NumberField F] : ℝ≥0 :=
  Measure.haarScalarFactor (ideleClassTamagawaMeasure F)
    (canonicalModulatedHaar (G := IdeleClassGroup (𝓞 F) F) (continuousIdeleClassNorm F)
      ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩)

/-- The scalar of the log-norm pushforward is positive. -/
theorem lineTwoScalar_pos : (0 : ℝ) < lineTwoScalar F := by
  exact_mod_cast Measure.haarScalarFactor_pos_of_isHaarMeasure μ𝔽 ν𝔽

/-- `logNorm` sends `μ𝔽` to `c • volume` (a copy of the private `lineGram_log_preserving` of
`Sec3_LineGram`). -/
private theorem lineTwo_log_preserving :
    MeasurePreserving (logIdeleClassNorm F) μ𝔽 (lineTwoScalar F • volume) := by
  conv_lhs => rw [Measure.isMulLeftInvariant_eq_smul μ𝔽 ν𝔽]
  exact (orbitalJet_logNorm_measurePreserving (F := F)).smul_measure _

/-- At width zero and order two the Sobolev density is `1 + x²`. -/
theorem lineTwo_density (x : ℝ) : intervalSobolevDensity (-0) 0 2 x = 1 + x ^ 2 := by
  simp [intervalSobolevDensity]

/-- An integral of a function of the log norm, through the pushforward. -/
theorem lineTwo_integral_comp_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ → E) (hG : AEStronglyMeasurable G volume) :
    ∫ y, G (L y) ∂μ𝔽 = (lineTwoScalar F : ℝ) • ∫ τ, G τ := by
  have h := lineTwo_log_preserving (F := F)
  rw [← integral_map h.measurable.aemeasurable (h.map_eq ▸ hG.smul_measure _), h.map_eq,
    integral_smul_nnreal_measure, NNReal.smul_def]

/-- The squared norm in `W` of a vector that is a unimodular function times a profile
of the log norm is `c ∫ |W|² (1 + τ²)`. -/
theorem lineTwo_norm_sq (w : W₂) (u : C𝔽 → ℂ) (hu : ∀ y, ‖u y‖ = 1) (W : ℝ → ℂ)
    (hW : Measurable W) (hw : (w : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ u y * W (L y)) :
    ‖w‖ ^ 2 = (lineTwoScalar F : ℝ) * ∫ τ, ‖W τ‖ ^ 2 * (1 + τ ^ 2) := by
  have hLm : Measurable (logIdeleClassNorm F) := (lineTwo_log_preserving (F := F)).measurable
  let ρ : C𝔽 → ℝ := fun y ↦ if (false : Bool) = true
    then (intervalSobolevDensity (-0) 0 2 (L y))⁻¹ else intervalSobolevDensity (-0) 0 2 (L y)
  have hρ : Measurable ρ := by
    simp only [ρ, Bool.false_eq_true, ite_false, lineTwo_density]
    fun_prop
  have hρpos (y : C𝔽) : 0 < ρ y := by
    simp only [ρ, Bool.false_eq_true, ite_false, lineTwo_density]
    positivity
  have h1 := weightedL2_norm_sq_eq μ𝔽 hρ hρpos w
  rw [h1]
  calc
    _ = ∫ y, ‖W (L y)‖ ^ 2 * (1 + L y ^ 2) ∂μ𝔽 := by
      refine integral_congr_ae (hw.mono fun y hy ↦ ?_)
      simp only [ρ, Bool.false_eq_true, ite_false, lineTwo_density, hy, norm_mul, hu, one_mul]
    _ = _ := by
      rw [lineTwo_integral_comp_log (fun τ ↦ ‖W τ‖ ^ 2 * (1 + τ ^ 2)) (by fun_prop), smul_eq_mul]

/-- The order-zero jet at real frequency `t` as a phase. -/
theorem lineTwo_jet_eq (η : PontryaginDual C𝔽) (t : ℝ) (g : C𝔽) :
    spectralZeroJet η 0 t 0 g = (η g : ℂ) * Complex.exp (↑(t * L g) * Complex.I) := by
  have hp : (0 : ℝ) < ((ideleClassNorm F g).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  change ((η g : ℂ) * (((ideleClassNorm F g).val : ℝ) : ℂ) ^
    ((0 : ℂ) + (t : ℂ) * Complex.I)) * _ ^ 0 = _
  rw [zero_add, pow_zero, mul_one, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
    ← Complex.ofReal_log hp.le]
  congr 2
  change (logIdeleClassNorm F g : ℂ) * (t * Complex.I) = _
  push_cast
  ring

/-- Pairing a profile vector `conj η · (U ∘ L)` with the
order-zero jet of `η` at `t` gives `c` times the angular Fourier transform of `U` at `t`. -/
theorem lineTwo_jet_pairing (η : PontryaginDual C𝔽) (t : ℝ) (v : C𝔽 → ℂ) (U : ℝ → ℂ)
    (hU : Measurable U) (hv : v =ᵐ[μ𝔽] fun y ↦ star (η y : ℂ) * U (L y)) :
    ∫ y, v y * spectralZeroJet η 0 t 0 y ∂μ𝔽 =
      (lineTwoScalar F : ℂ) * ∫ τ, U τ * Complex.exp (↑(t * τ) * Complex.I) := by
  have hone (y : C𝔽) : star (η y : ℂ) * (η y : ℂ) = 1 := by
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel,
      Circle.coe_one]
  calc
    _ = ∫ y, U (L y) * Complex.exp (↑(t * L y) * Complex.I) ∂μ𝔽 := by
      refine integral_congr_ae (hv.mono fun y hy ↦ ?_)
      dsimp only at hy ⊢
      rw [hy, lineTwo_jet_eq]
      linear_combination (U (L y) * Complex.exp (↑(t * L y) * Complex.I)) * hone y
    _ = _ := by
      rw [lineTwo_integral_comp_log (fun τ ↦ U τ * Complex.exp (↑(t * τ) * Complex.I))
        (by fun_prop), Complex.real_smul]

/-- At width zero and order two, the functional of a retained jet, pulled back to `W`,
has squared norm at most `c π`. -/
theorem lineTwo_functional_norm_sq_le (a : ℝ) (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ 2) (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (j : SpectralStripJetIndex χ a 0 2)
    (Λ : StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hΛ : spectralSobolevDualEmbedding F a hI hs Λ =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2)) :
    ‖Λ.comp (globalThetaSobolev F a hI hs).mkQL‖ ^ 2 ≤ (lineTwoScalar F : ℝ) * Real.pi := by
  let N := globalThetaSobolev F a hI hs
  have hcomp : ‖Λ.comp N.mkQL‖ ≤ ‖Λ‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Λ) fun y ↦
      (Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le N y)
        (norm_nonneg _))
  have hiso := (spectralSobolevDualEmbedding_isometry_range (F := F) a hI hs).1
  have hnorm : ‖spectralSobolevDualEmbedding F a hI hs Λ‖ = ‖Λ‖ :=
    (AddMonoidHomClass.isometry_iff_norm _).mp hiso Λ
  have hwave := Isolated.spectralStripJet_eq_wave_line_two χ j
  have hD : spectralSobolevDualEmbedding F a hI hs Λ = Isolated.spectralLineTwoWave (χ j.val.1) j.val.2.2.1 :=
    hΛ.trans hwave
  have hw : ‖Isolated.spectralLineTwoWave (χ j.val.1) j.val.2.2.1‖ ^ 2 = (lineTwoScalar F : ℝ) * Real.pi := by
    have hi := Isolated.spectralLineTwoWave_inner (χ j.val.1) j.val.2.2.1 j.val.2.2.1
    rw [@norm_sq_eq_re_inner ℂ, hi]
    simp [lineTwoScalar]
  calc ‖Λ.comp N.mkQL‖ ^ 2 ≤ ‖Λ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcomp 2
    _ = _ := by rw [← hnorm, hD, hw]

/-- `logNorm` is measurable. -/
theorem lineTwo_measurable_logNorm : Measurable (logIdeleClassNorm F) :=
  (lineTwo_log_preserving (F := F)).measurable

/-- `logNorm` is continuous. -/
theorem lineTwo_continuous_logNorm : Continuous (logIdeleClassNorm F) :=
  (NNReal.continuous_coe.comp (Units.continuous_val.comp
    (continuousIdeleClassNorm F).continuous)).log fun _g ↦ (NNReal.coe_pos.mpr (Units.zero_lt _)).ne'

/-- The compact-interval density is positive (a copy of the private
`intervalSobolevDensity_pos` of `Ch09_HardySobolev/Sec2`). -/
private theorem lineTwo_intervalSobolevDensity_pos (α s t : ℝ) : 0 < intervalSobolevDensity (-α) α s t := by
  unfold intervalSobolevDensity
  exact mul_pos (lt_max_of_lt_left (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) _)

/-- The density of the symmetric interval, read through `logNorm`, is measurable. -/
theorem lineTwo_measurable_density (α s : ℝ) :
    Measurable fun g : C𝔽 ↦ intervalSobolevDensity (-α) α s (L g) := by
  have h : Measurable (intervalSobolevDensity (-α) α s) := by
    unfold intervalSobolevDensity; fun_prop
  exact h.comp lineTwo_measurable_logNorm

/-- The class measure is absolutely continuous with respect to the weighted measure. -/
theorem lineTwo_ac (α s : ℝ) :
    μ𝔽 ≪ intervalSobolevMeasure μ𝔽 (logIdeleClassNorm F) (-α) α s false := by
  simp only [intervalSobolevMeasure, Bool.false_eq_true, ite_false]
  exact withDensity_absolutelyContinuous' (lineTwo_measurable_density α s).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun g ↦ (ENNReal.ofReal_pos.mpr (lineTwo_intervalSobolevDensity_pos α s _)).ne')

/-- The class measure is absolutely continuous with respect to the reciprocal-weight measure. -/
theorem lineTwo_dual_ac (α s : ℝ) :
    μ𝔽 ≪ (μ𝔽).withDensity fun g ↦ ENNReal.ofReal (intervalSobolevDensity (-α) α s (L g))⁻¹ :=
  withDensity_absolutelyContinuous' (lineTwo_measurable_density α s).inv.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _g ↦
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (lineTwo_intervalSobolevDensity_pos α s _))).ne')

/-- `logNorm` turns quotients into differences. -/
theorem lineTwo_logNorm_div (x y : C𝔽) : L (x / y) = L x - L y := by
  have hx : (0 : ℝ) < ((ideleClassNorm F x).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hy : (0 : ℝ) < ((ideleClassNorm F y).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  change Real.log ((ideleClassNorm F (x / y)).val : ℝ) =
    Real.log ((ideleClassNorm F x).val : ℝ) - Real.log ((ideleClassNorm F y).val : ℝ)
  rw [map_div, Units.val_div_eq_div_val, NNReal.coe_div, Real.log_div hx.ne' hy.ne']

/-- `logNorm` is invariant under the norm-one classes. -/
theorem lineTwo_logNorm_mul_ker (k : (ideleClassNorm F).ker) (y : C𝔽) : L (k.val * y) = L y := by
  change Real.log ((ideleClassNorm F (k.val * y)).val : ℝ) = Real.log ((ideleClassNorm F y).val : ℝ)
  rw [map_mul, show ideleClassNorm F k.val = 1 from k.property, one_mul]

/-- The conjugate of `e^{iθ}` is `e^{-iθ}`. -/
theorem lineTwo_star_exp (θ : ℝ) :
    star (Complex.exp (↑θ * Complex.I)) = Complex.exp (↑(-θ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

/-- The conjugate of a character at a quotient. -/
theorem lineTwo_star_char_div (η : PontryaginDual C𝔽) (x y : C𝔽) :
    star ((η (x / y) : Circle) : ℂ) = star (η x : ℂ) * (η y : ℂ) := by
  rw [map_div, Circle.coe_div, star_div₀, div_eq_mul_inv]
  congr 1
  rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_inv]

/-- The norm twist on the line `Re = 0`. -/
theorem lineTwo_twist_line (ψ : PontryaginDual C𝔽) (u : ℝ) (g : C𝔽) :
    ideleClassNormTwist ψ ((u : ℂ) * Complex.I) g =
      (ψ g : ℂ) * Complex.exp (↑(u * L g) * Complex.I) := by
  have hp : (0 : ℝ) < ((ideleClassNorm F g).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  change (ψ g : ℂ) * (((ideleClassNorm F g).val : ℝ) : ℂ) ^ ((u : ℂ) * Complex.I) = _
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'), ← Complex.ofReal_log hp.le]
  congr 2
  change (logIdeleClassNorm F g : ℂ) * ((u : ℂ) * Complex.I) = _
  push_cast
  ring

/-- Orthogonality of the angular components (a re-proof of the private
`spectralStripConvolution_summable_clusterTraceNorms_of_scalarKernels_orthogonal` of
`Sec3_Clusters`, for two characters that differ at one norm-one class). -/
private theorem lineTwo_integral_orthogonal {η θ : PontryaginDual C𝔽} (k : (ideleClassNorm F).ker)
    (hk : (η k.val : ℂ) ≠ (θ k.val : ℂ)) (H : ℝ → ℂ) :
    ∫ y, star (η y : ℂ) * H (L y) * (θ y : ℂ) ∂μ𝔽 = 0 := by
  let Fn (y : C𝔽) : ℂ := star (η y : ℂ) * H (L y) * (θ y : ℂ)
  let w : ℂ := star (η k.val : ℂ) * (θ k.val : ℂ)
  have hw : w ≠ 1 := by
    intro h
    apply hk
    have h1 : star (η k.val : ℂ) * (η k.val : ℂ) = 1 := by
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel,
        Circle.coe_one]
    have hne : star (η k.val : ℂ) ≠ 0 := by
      rw [star_ne_zero]; exact Circle.coe_ne_zero _
    exact (mul_left_cancel₀ hne (h1.trans h.symm))
  have he (y : C𝔽) : Fn (k.val * y) = w * Fn y := by
    simp only [Fn, w, lineTwo_logNorm_mul_ker, map_mul, Circle.coe_mul, star_mul']
    ring
  have hI := integral_mul_left_eq_self (μ := μ𝔽) Fn k.val
  rw [funext he, integral_const_mul] at hI
  change ∫ y, Fn y ∂μ𝔽 = 0
  have h0 : (1 - w) * ∫ y, Fn y ∂μ𝔽 = 0 := by rw [sub_mul, one_mul, hI, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hw.symm)

/-- The Riesz profile of an order-zero line jet lies in `W`. -/
theorem lineTwoRiesz_memLp (η : PontryaginDual C𝔽) (t : ℝ) :
    MemLp (fun y : C𝔽 ↦ star (spectralZeroJet η 0 t 0 y) * (((1 + L y ^ 2)⁻¹ : ℝ) : ℂ)) 2
      (intervalSobolevMeasure μ𝔽 (logIdeleClassNorm F) (-0) 0 2 false) := by
  have hcont : Continuous (fun y : C𝔽 ↦
      star (spectralZeroJet η 0 t 0 y) * (((1 + L y ^ 2)⁻¹ : ℝ) : ℂ)) := by
    simp_rw [lineTwo_jet_eq]
    have hL := lineTwo_continuous_logNorm (F := F)
    refine Continuous.mul (continuous_star.comp ((continuous_subtype_val.comp η.continuous).mul
      (by fun_prop))) (Complex.continuous_ofReal.comp ?_)
    exact (continuous_const.add (hL.pow 2) : Continuous fun y : C𝔽 ↦ (1 : ℝ) + L y ^ 2).inv₀
      fun y ↦ (by positivity : (1 : ℝ) + L y ^ 2 ≠ 0)
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2 ?_
  simp only [intervalSobolevMeasure, Bool.false_eq_true, ite_false, lineTwo_density]
  rw [integrable_withDensity_iff (((lineTwo_measurable_logNorm (F := F)).pow_const 2).const_add
    1).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hi := (lineTwo_log_preserving (F := F)).integrable_comp_of_integrable
    (integrable_inv_one_add_sq.smul_measure_nnreal (c := lineTwoScalar F))
  refine hi.congr (ae_of_all _ fun y ↦ ?_)
  simp only [Function.comp_apply, lineTwo_jet_eq, norm_mul, norm_star, Circle.norm_coe,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + L y ^ 2)⁻¹),
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 + L y ^ 2)]
  field_simp

/-- The Riesz vector of the order-zero line jet of `η` at `t`. -/
noncomputable def lineTwoRiesz (η : PontryaginDual C𝔽) (t : ℝ) : W₂ :=
  (lineTwoRiesz_memLp η t).toLp _

/-- The Riesz vector is represented by its profile. -/
theorem lineTwoRiesz_ae (η : PontryaginDual C𝔽) (t : ℝ) :
    (lineTwoRiesz η t : C𝔽 → ℂ) =ᵐ[μ𝔽]
      fun y ↦ star (spectralZeroJet η 0 t 0 y) * (((1 + L y ^ 2)⁻¹ : ℝ) : ℂ) :=
  (lineTwo_ac 0 2).ae_le (lineTwoRiesz_memLp η t).coeFn_toLp

/-- The Riesz identity: the inner product with the Riesz vector is the pairing with the jet. -/
theorem lineTwoRiesz_inner (η : PontryaginDual C𝔽) (t : ℝ) (y : W₂) :
    ⟪lineTwoRiesz η t, y⟫_ℂ = ∫ g, y g * spectralZeroJet η 0 t 0 g ∂μ𝔽 := by
  have hd := lineTwo_measurable_density (F := F) 0 2
  have hρ : Measurable fun g : C𝔽 ↦ ENNReal.ofReal (if (false : Bool) = true then
      (intervalSobolevDensity (-0) 0 2 (L g))⁻¹ else intervalSobolevDensity (-0) 0 2 (L g)) := by
    simp only [Bool.false_eq_true, ite_false]; exact hd.ennreal_ofReal
  rw [L2.inner_def]
  change ∫ g, ⟪(lineTwoRiesz η t : C𝔽 → ℂ) g, (y : C𝔽 → ℂ) g⟫_ℂ ∂((μ𝔽).withDensity fun g ↦
    ENNReal.ofReal (if (false : Bool) = true then (intervalSobolevDensity (-0) 0 2 (L g))⁻¹
      else intervalSobolevDensity (-0) 0 2 (L g))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hρ (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((lineTwoRiesz_ae η t).mono fun g hg ↦ ?_)
  simp only [Bool.false_eq_true, ite_false, lineTwo_density, hg, RCLike.inner_apply,
    Complex.star_def, map_mul, Complex.conj_conj, Complex.conj_ofReal,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 + L g ^ 2), Complex.real_smul]
  have h1 : (1 + L g ^ 2 : ℝ) ≠ 0 := by positivity
  push_cast
  have h1' : (1 + (L g : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1
  field_simp

/-- The candidate for the isometric lift: the three Riesz vectors with the coefficients of
the inverse exponential Gram column, normalised by `κ = (c π)⁻¹`. -/
noncomputable def lineTwoCandidate (η : PontryaginDual C𝔽) (c γ tm tp : ℝ) : W₂ :=
  ((((c * Real.pi)⁻¹ : ℝ) : ℂ) * (((1 + gapWeight (γ - tm) + gapWeight (tp - γ)) : ℝ) : ℂ)) •
      lineTwoRiesz η γ -
    ((((c * Real.pi)⁻¹ : ℝ) : ℂ) * ((gapWeight (γ - tm) * Real.exp (γ - tm) : ℝ) : ℂ)) •
      lineTwoRiesz η tm -
    ((((c * Real.pi)⁻¹ : ℝ) : ℂ) * ((gapWeight (tp - γ) * Real.exp (tp - γ) : ℝ) : ℂ)) •
      lineTwoRiesz η tp

/-- The candidate is `conj η` times the hat profile of the log norm. -/
theorem lineTwoCandidate_ae (η : PontryaginDual C𝔽) (c γ tm tp : ℝ) :
    (lineTwoCandidate η c γ tm tp : C𝔽 → ℂ) =ᵐ[μ𝔽]
      fun y ↦ star (η y : ℂ) * hatProfile c γ tm tp (L y) := by
  have hac := lineTwo_ac (F := F) 0 2
  unfold lineTwoCandidate
  set k1 : ℂ := (((c * Real.pi)⁻¹ : ℝ) : ℂ) * (((1 + gapWeight (γ - tm) + gapWeight (tp - γ)) : ℝ) : ℂ)
    with hk1
  set k2 : ℂ := (((c * Real.pi)⁻¹ : ℝ) : ℂ) * ((gapWeight (γ - tm) * Real.exp (γ - tm) : ℝ) : ℂ)
    with hk2
  set k3 : ℂ := (((c * Real.pi)⁻¹ : ℝ) : ℂ) * ((gapWeight (tp - γ) * Real.exp (tp - γ) : ℝ) : ℂ)
    with hk3
  filter_upwards [hac.ae_le (Lp.coeFn_sub (k1 • lineTwoRiesz η γ - k2 • lineTwoRiesz η tm)
      (k3 • lineTwoRiesz η tp)),
    hac.ae_le (Lp.coeFn_sub (k1 • lineTwoRiesz η γ) (k2 • lineTwoRiesz η tm)),
    hac.ae_le (Lp.coeFn_smul k1 (lineTwoRiesz η γ)), hac.ae_le (Lp.coeFn_smul k2 (lineTwoRiesz η tm)),
    hac.ae_le (Lp.coeFn_smul k3 (lineTwoRiesz η tp)), lineTwoRiesz_ae η γ, lineTwoRiesz_ae η tm,
    lineTwoRiesz_ae η tp] with y h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4, h5, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    h6, h7, h8]
  simp only [hk1, hk2, hk3, lineTwo_jet_eq, star_mul', lineTwo_star_exp, smul_eq_mul, hatProfile,
    neg_mul]
  ring

/-- The pairing of a vector of `W` with an order-zero jet is its coordinate, at width zero and
order two (`hb` and the duality of `Sec2`). -/
theorem lineTwo_functional_apply (a : ℝ) (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0) (hs : (0 : ℝ) ≤ 2)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (l : SpectralStripJetIndex χ a 0 2) (Λ : StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hΛ : spectralSobolevDualEmbedding F a hI hs Λ =
      (spectralStripJet_memLp χ hα hs l).toLp
        (spectralZeroJet (χ l.val.1) l.val.2.1 l.val.2.2.1 l.val.2.2.2)) (y : W₂) :
    Λ ((globalThetaSobolev F a hI hs).mkQ y) =
      ∫ g, y g * spectralZeroJet (χ l.val.1) 0 l.val.2.2.1 0 g ∂μ𝔽 := by
  have h1 : Λ ((globalThetaSobolev F a hI hs).mkQ y) =
      spectralSobolevPairing y (spectralSobolevDualEmbedding F a hI hs Λ) :=
    (spectralSobolevPairing_dual hI hs (Λ.comp (globalThetaSobolev F a hI hs).mkQL) y).2
  obtain ⟨hl0, hl0', -⟩ := Isolated.spectralStripJet_data_line_two χ l
  rw [h1, hΛ, spectralSobolevPairing]
  have hrep : ((spectralStripJet_memLp χ hα hs l).toLp _ : C𝔽 → ℂ) =ᵐ[μ𝔽]
      spectralZeroJet (χ l.val.1) l.val.2.1 l.val.2.2.1 l.val.2.2.2 :=
    (lineTwo_dual_ac (F := F) 0 2).ae_le (spectralStripJet_memLp χ hα hs l).coeFn_toLp
  refine integral_congr_ae (hrep.mono fun g hg ↦ ?_)
  dsimp only
  rw [hg, hl0, hl0']

/-- The order-zero jet index at an ordinate of the positive divisor on one component (a
re-proof of the private `lineJetOfSite` of `Sec3_LineGaps`). -/
private def lineTwoJetOfSite (a : ℝ) (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (ω : PontryaginDual (ideleClassNorm F).ker) (p : Isolated.spectralLineZeroOrdinates (χ ω) a) :
    SpectralStripJetIndex χ a 0 2 :=
  ⟨(ω, 0, p.val, 0), by
    change 0 < spectralStripMultiplicity 0 2 0 ((meromorphicOrderAt (continuedCompletedHeckeL (χ ω))
      (((a + 0 : ℝ) : ℂ) + ((p.val : ℝ) : ℂ) * Complex.I)).untop₀.toNat)
    rw [add_zero, spectralStripMultiplicity_boundary le_rfl (Or.inr rfl)]
    exact (lt_spectralBoundaryMultiplicity _ _ _).mpr ⟨p.property, by norm_num⟩⟩

/-- A Markushevich basis separates the points of the quotient (a re-proof of the private
`spectralStripGeometricKernel_eq_of_coords` of `Sec4b_Isolated`). -/
private theorem lineTwo_eq_of_coords {J Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (basis : J → Q) (coords : J → StrongDual ℂ Q) (h : IsSpectralMarkushevichBasis basis coords)
    {v w : Q} (heq : ∀ j, coords j v = coords j w) : v = w := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  have hall : ContinuousLinearMap.apply ℂ ℂ v = ContinuousLinearMap.apply ℂ ℂ w := by
    apply ContinuousLinearMap.ext_on h.2.2.2
    rintro _ ⟨j, rfl⟩
    exact heq j
  exact fun ℓ ↦ DFunLike.congr_fun hall ℓ

/-- At width zero and order two, stated for an arbitrary strip: the isometric lift of the
basis vector of a jet is `conj (χ ω)` times the three-term profile. The neighbours
are the predecessor and successor of the ordinate among the zeros of the same component. -/
theorem lineTwo_section_profile_core (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α) (hs : 0 ≤ s)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a α s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a α s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (j : SpectralStripJetIndex χ a α s) (hα0 : α = 0) (hs2 : s = 2) :
    ∃ tm tp : ℝ, tm ≤ j.val.2.2.1 ∧ j.val.2.2.1 ≤ tp ∧
      (((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val : C𝔽 → ℂ) =ᵐ[μ𝔽]
        fun y ↦ star ((χ j.val.1) y : ℂ) * hatProfile (lineTwoScalar F) j.val.2.2.1 tm tp (L y) := by
  subst hα0
  subst hs2
  classical
  obtain ⟨hj0, hj0', hjz⟩ := Isolated.spectralStripJet_data_line_two χ j
  let ω := j.val.1
  let p : Isolated.spectralLineZeroOrdinates (χ ω) a := ⟨j.val.2.2.1, hjz⟩
  refine ⟨(Order.pred p).val, (Order.succ p).val, Order.pred_le p, Order.le_succ p, ?_⟩
  have hc : (lineTwoScalar F : ℝ) ≠ 0 := lineTwoScalar_pos.ne'
  let N := globalThetaSobolev F a hI hs
  have hv := lineTwoCandidate_ae (χ ω) (lineTwoScalar F) j.val.2.2.1 (Order.pred p).val
    (Order.succ p).val
  set v := lineTwoCandidate (χ ω) (lineTwoScalar F) j.val.2.2.1 (Order.pred p).val
    (Order.succ p).val with hvdef
  -- The Riesz vectors at zeros of the component are orthogonal to the theta subspace.
  have hR (q : Isolated.spectralLineZeroOrdinates (χ ω) a) : lineTwoRiesz (χ ω) q.val ∈ Nᗮ := by
    rw [Submodule.mem_orthogonal']
    intro θ hθ
    have h1 := lineTwo_functional_apply a hα hI hs χ (lineTwoJetOfSite a χ ω q) _
      (hb.2 (lineTwoJetOfSite a χ ω q)) θ
    have hθ0 : (globalThetaSobolev F a hI hs).mkQ θ = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hθ
    rw [hθ0, map_zero] at h1
    rw [lineTwoRiesz_inner]
    exact h1.symm
  have hvN : v ∈ Nᗮ :=
    Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (hR p))
      (Submodule.smul_mem _ _ (hR (Order.pred p)))) (Submodule.smul_mem _ _ (hR (Order.succ p)))
  -- Its coordinates are those of the basis vector.
  have hcoord : ∀ l, f l (N.mkQ v) = f l (x j) := by
    intro l
    rw [lineTwo_functional_apply a hα hI hs χ l (f l) (hb.2 l) v]
    obtain ⟨hl0, hl0', hlz⟩ := Isolated.spectralStripJet_data_line_two χ l
    by_cases hω : l.val.1 = ω
    · have hpair : ∫ g, v g * spectralZeroJet (χ l.val.1) 0 l.val.2.2.1 0 g ∂μ𝔽 =
          ((hatFn j.val.2.2.1 (Order.pred p).val (Order.succ p).val l.val.2.2.1 : ℝ) : ℂ) := by
        rw [hω, lineTwo_jet_pairing (χ ω) _ v _
          (hatProfile_continuous _ _ _ _).measurable hv, fourier_hatProfile hc]
        have hc' : ((lineTwoScalar F : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc
        push_cast
        field_simp
      rw [hpair]
      let q : Isolated.spectralLineZeroOrdinates (χ ω) a := ⟨l.val.2.2.1, hω ▸ hlz⟩
      rcases lt_trichotomy l.val.2.2.1 j.val.2.2.1 with hlt | heq | hgt
      · have hqp : q < p := hlt
        have h2 : Order.pred p < p := Order.pred_lt_of_not_isMin hqp.not_isMin
        rw [hatFn_eq_zero_of_le h2 (Order.le_succ p) (Order.le_pred_of_lt hqp)]
        have hne : j ≠ l := fun h ↦ hlt.ne (by rw [h])
        rw [hb.1.2.1 j l hne]
        simp
      · have hlj : l = j := Subtype.ext (Prod.ext hω (Prod.ext (hl0.trans hj0.symm)
          (Prod.ext heq (hl0'.trans hj0'.symm))))
        rw [heq, hatFn_self (Order.pred_le p) (Order.le_succ p), hlj, hb.1.1]
        simp
      · have hpq : p < q := hgt
        have h2 : p < Order.succ p := Order.lt_succ_of_not_isMax hpq.not_isMax
        rw [hatFn_eq_zero_of_ge (Order.pred_le p) h2 (Order.succ_le_of_lt hpq)]
        have hne : j ≠ l := fun h ↦ hgt.ne' (by rw [h])
        rw [hb.1.2.1 j l hne]
        simp
    · have hne : j ≠ l := fun h ↦ hω (by subst h; rfl)
      rw [hb.1.2.1 j l hne]
      obtain ⟨k, hk⟩ : ∃ k : (ideleClassNorm F).ker, ω k ≠ l.val.1 k := by
        by_contra! h
        exact hω (ContinuousMonoidHom.ext fun k ↦ (h k).symm)
      have hk' : ((χ ω) k.val : ℂ) ≠ ((χ l.val.1) k.val : ℂ) := by
        rw [show (χ ω) k.val = ω k from DFunLike.congr_fun (hχ ω) k,
          show (χ l.val.1) k.val = l.val.1 k from DFunLike.congr_fun (hχ l.val.1) k]
        exact fun h ↦ hk (Circle.ext h)
      calc ∫ g, v g * spectralZeroJet (χ l.val.1) 0 l.val.2.2.1 0 g ∂μ𝔽 =
            ∫ g, star ((χ ω) g : ℂ) * (fun τ ↦ hatProfile (lineTwoScalar F) j.val.2.2.1
              (Order.pred p).val (Order.succ p).val τ * Complex.exp (↑(l.val.2.2.1 * τ) * Complex.I))
              (L g) * ((χ l.val.1) g : ℂ) ∂μ𝔽 := by
            refine integral_congr_ae (hv.mono fun g hg ↦ ?_)
            dsimp only
            rw [hg, lineTwo_jet_eq]
            ring
        _ = 0 := lineTwo_integral_orthogonal k hk' (fun τ ↦ hatProfile (lineTwoScalar F)
              j.val.2.2.1 (Order.pred p).val (Order.succ p).val τ *
                Complex.exp (↑(l.val.2.2.1 * τ) * Complex.I))
  have hq : N.mkQ v = x j := lineTwo_eq_of_coords x f hb.1 hcoord
  have hS : (N.quotientEquivOrthogonal (x j)).val = v := by
    rw [← hq]
    change (N.quotientEquivOrthogonal (Submodule.Quotient.mk v)).val = v
    rw [← N.quotientEquivOrthogonal_symm_eq_mk v hvN, LinearIsometryEquiv.apply_symm_apply]
  rw [hS]
  exact hv

/-- `lineTwo_norm_sq` stated for an arbitrary strip, with `α = 0` and `s = 2`. -/
theorem lineTwo_norm_sq' {α s : ℝ} (hα0 : α = 0) (hs2 : s = 2)
    (w : CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-α) α s) (u : C𝔽 → ℂ)
    (hu : ∀ y, ‖u y‖ = 1) (W : ℝ → ℂ) (hW : Measurable W)
    (hw : (w : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ u y * W (L y)) :
    ‖w‖ ^ 2 = (lineTwoScalar F : ℝ) * ∫ τ, ‖W τ‖ ^ 2 * (1 + τ ^ 2) := by
  subst hα0
  subst hs2
  exact lineTwo_norm_sq w u hu W hW hw

/-- `lineTwo_functional_norm_sq_le` stated for an arbitrary strip, with `α = 0` and `s = 2`. -/
theorem lineTwo_functional_norm_sq_le' (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α)
    (hs : 0 ≤ s) (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (j : SpectralStripJetIndex χ a α s)
    (Λ : StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hΛ : spectralSobolevDualEmbedding F a hI hs Λ =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (hα0 : α = 0) (hs2 : s = 2) :
    ‖Λ.comp (globalThetaSobolev F a hI hs).mkQL‖ ^ 2 ≤ (lineTwoScalar F : ℝ) * Real.pi := by
  subst hα0
  subst hs2
  exact lineTwo_functional_norm_sq_le a hα hI hs χ j Λ hΛ

end Adelic

/-! ## The Mellin transform on the line and the output profile -/

section Output

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F

/-- The Mellin transform of the test on the line, as a function of the ordinate. It is the
function whose derivative appears in `lineEnergy` of `Sec4b_Isolated`. -/
noncomputable def lineMellin (ψ : PontryaginDual (IdeleClassGroup (𝓞 F) F))
    (φ : BruhatCompactSupport (IdeleClassGroup (𝓞 F) F)) (u : ℝ) : ℂ :=
  ∫ g : IdeleClassGroup (𝓞 F) F, φ.val g * ideleClassNormTwist ψ ((u : ℂ) * Complex.I) g
    ∂ideleClassTamagawaMeasure F

/-- The log-line profile of `A(φ) v − M_z v` for `v = conj ψ · (U ∘ L)`. -/
noncomputable def outputProfile (ψ : PontryaginDual (IdeleClassGroup (𝓞 F) F))
    (φ : BruhatCompactSupport (IdeleClassGroup (𝓞 F) F)) (Mz : ℂ) (U : ℝ → ℂ) (τ : ℝ) : ℂ :=
  (∫ y : IdeleClassGroup (𝓞 F) F, φ.val y * (ψ y : ℂ) * U (τ - logIdeleClassNorm F y)
    ∂ideleClassTamagawaMeasure F) - Mz * U τ

/-- The Mellin transform of the test on the line is differentiable, with a continuous
bounded derivative. It is the restriction of an entire function
(`spectralStripTest_mellin_iteratedDeriv`), and the derivative is bounded by the first
logarithmic moment of `|φ|`. -/
theorem lineMellin_C1 (ψ : PontryaginDual (IdeleClassGroup (𝓞 F) F))
    (φ : BruhatCompactSupport (IdeleClassGroup (𝓞 F) F)) :
    Differentiable ℝ (lineMellin ψ φ) ∧ Continuous (deriv (lineMellin ψ φ)) ∧
      ∃ B, ∀ ξ, ‖deriv (lineMellin ψ φ) ξ‖ ≤ B := by
  obtain ⟨hd, hq⟩ := spectralStripTest_mellin_iteratedDeriv ψ φ
  let 𝓜 : ℂ → ℂ := fun w ↦ ∫ g : C𝔽, φ.val g * ideleClassNormTwist ψ w g ∂μ𝔽
  have hD (u : ℝ) : HasDerivAt (lineMellin ψ φ) (deriv 𝓜 ((u : ℂ) * Complex.I) * Complex.I) u := by
    have h1 : HasDerivAt (fun w : ℂ ↦ 𝓜 (w * Complex.I))
        (deriv 𝓜 ((u : ℂ) * Complex.I) * Complex.I) (u : ℂ) := by
      have h2 : HasDerivAt (fun w : ℂ ↦ w * Complex.I) Complex.I (u : ℂ) := by
        simpa using (hasDerivAt_id (u : ℂ)).mul_const Complex.I
      exact (hd ((u : ℂ) * Complex.I)).hasDerivAt.comp (u : ℂ) h2
    exact h1.comp_ofReal
  have hderiv : deriv (lineMellin ψ φ) = fun u : ℝ ↦ deriv 𝓜 ((u : ℂ) * Complex.I) * Complex.I :=
    funext fun u ↦ (hD u).deriv
  refine ⟨fun u ↦ (hD u).differentiableAt, ?_, ?_⟩
  · rw [hderiv]
    have hc : Continuous (deriv 𝓜) := (hd.contDiff (n := 1)).continuous_deriv le_rfl
    exact (hc.comp (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const
  · refine ⟨∫ g : C𝔽, ‖φ.val g‖ * |L g| ∂μ𝔽, fun u ↦ ?_⟩
    rw [hderiv]
    dsimp only
    rw [norm_mul, Complex.norm_I, mul_one, ← iteratedDeriv_one, hq 1]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
      (ae_of_all _ fun g ↦ ?_)))
    simp only [norm_mul, lineTwo_twist_line, Circle.norm_coe, Complex.norm_exp_ofReal_mul_I,
      pow_one, Complex.norm_real, Real.norm_eq_abs, mul_one]

/-- The Fourier identity of `outputProfile_fourier`, for any continuous, integrable and
bounded profile. -/
theorem outputProfile_fourier_of_integrable (ψ : PontryaginDual (IdeleClassGroup (𝓞 F) F))
    (φ : BruhatCompactSupport (IdeleClassGroup (𝓞 F) F)) (Mz : ℂ) {U : ℝ → ℂ}
    (hUc : Continuous U) (hUi : Integrable U) {K : ℝ} (hUbd : ∀ τ, ‖U τ‖ ≤ K) :
    Measurable (outputProfile ψ φ Mz U) ∧ Continuous (outputProfile ψ φ Mz U) ∧
      Integrable (outputProfile ψ φ Mz U) ∧
      ∀ ξ : ℝ, ∫ τ, outputProfile ψ φ Mz U τ * Complex.exp (↑(ξ * τ) * Complex.I) =
        (lineMellin ψ φ ξ - Mz) * ∫ τ, U τ * Complex.exp (↑(ξ * τ) * Complex.I) := by
  have hφc : Continuous φ.val :=
    continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).mp φ.property.1)
  have hφi : Integrable φ.val μ𝔽 := hφc.integrable_of_hasCompactSupport φ.property.2
  have hψc : Continuous fun y : C𝔽 ↦ (ψ y : ℂ) := continuous_subtype_val.comp ψ.continuous
  have hLc := lineTwo_continuous_logNorm (F := F)
  let G : ℝ × C𝔽 → ℂ := fun p ↦ φ.val p.2 * (ψ p.2 : ℂ) * U (p.1 - L p.2)
  let T : ℝ → ℂ := fun τ ↦ ∫ y : C𝔽, φ.val y * (ψ y : ℂ) * U (τ - L y) ∂μ𝔽
  have hTG (τ : ℝ) : T τ = ∫ y, G (τ, y) ∂μ𝔽 := rfl
  have hGc : Continuous G :=
    ((hφc.comp continuous_snd).mul (hψc.comp continuous_snd)).mul
      (hUc.comp (continuous_fst.sub (hLc.comp continuous_snd)))
  have hGnorm (τ : ℝ) (y : C𝔽) : ‖G (τ, y)‖ = ‖φ.val y‖ * ‖U (τ - L y)‖ := by
    simp only [G, norm_mul, Circle.norm_coe, mul_one]
  have hGi : Integrable G ((volume : Measure ℝ).prod μ𝔽) := by
    refine (integrable_prod_iff' hGc.aestronglyMeasurable).mpr ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
    · exact (hUi.comp_sub_right (L y)).const_mul (φ.val y * (ψ y : ℂ))
    · have h : (fun y ↦ ∫ τ, ‖G (τ, y)‖) = fun y ↦ ‖φ.val y‖ * ∫ τ, ‖U τ‖ := by
        funext y
        simp_rw [hGnorm]
        rw [integral_const_mul, integral_sub_right_eq_self (fun τ ↦ ‖U τ‖) (L y)]
      rw [h]
      exact hφi.norm.mul_const _
  have hTi : Integrable T := hGi.integral_prod_left
  have hTc : Continuous T := by
    refine continuous_of_dominated (F := fun τ y ↦ G (τ, y)) (bound := fun y ↦ ‖φ.val y‖ * K)
      (fun τ ↦ (hGc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun τ ↦ ae_of_all _ fun y ↦ ?_) (hφi.norm.mul_const _)
      (ae_of_all _ fun y ↦ hGc.comp (continuous_id.prodMk continuous_const))
    rw [hGnorm]
    exact mul_le_mul_of_nonneg_left (hUbd _) (norm_nonneg _)
  have hout : outputProfile ψ φ Mz U = fun τ ↦ T τ - Mz * U τ := rfl
  refine ⟨hout ▸ (hTc.sub (continuous_const.mul hUc)).measurable,
    hout ▸ hTc.sub (continuous_const.mul hUc), hout ▸ hTi.sub (hUi.const_mul Mz), fun ξ ↦ ?_⟩
  have hE (τ : ℝ) : ‖Complex.exp (↑(ξ * τ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hec : Continuous fun τ : ℝ ↦ Complex.exp (↑(ξ * τ) * Complex.I) := by fun_prop
  have hint1 : Integrable fun τ ↦ T τ * Complex.exp (↑(ξ * τ) * Complex.I) :=
    hTi.norm.mono' (hTc.mul hec).aestronglyMeasurable
      (ae_of_all _ fun τ ↦ by rw [norm_mul, hE, mul_one])
  have hUe : Integrable fun τ ↦ U τ * Complex.exp (↑(ξ * τ) * Complex.I) :=
    hUi.norm.mono' (hUc.mul hec).aestronglyMeasurable
      (ae_of_all _ fun τ ↦ by rw [norm_mul, hE, mul_one])
  have hint2 : Integrable fun τ ↦ Mz * (U τ * Complex.exp (↑(ξ * τ) * Complex.I)) :=
    hUe.const_mul Mz
  have hGe : Integrable (Function.uncurry fun τ y ↦ G (τ, y) * Complex.exp (↑(ξ * τ) * Complex.I))
      ((volume : Measure ℝ).prod μ𝔽) :=
    hGi.norm.mono' (hGc.mul (hec.comp continuous_fst)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        change ‖G p * Complex.exp (↑(ξ * p.1) * Complex.I)‖ ≤ ‖G p‖
        rw [norm_mul, hE, mul_one])
  have hinner (y : C𝔽) : ∫ τ, G (τ, y) * Complex.exp (↑(ξ * τ) * Complex.I) =
      φ.val y * (ψ y : ℂ) * Complex.exp (↑(ξ * L y) * Complex.I) *
        ∫ σ, U σ * Complex.exp (↑(ξ * σ) * Complex.I) := by
    have h1 : ∫ τ, G (τ, y) * Complex.exp (↑(ξ * τ) * Complex.I) =
        φ.val y * (ψ y : ℂ) * ∫ τ, U (τ - L y) * Complex.exp (↑(ξ * τ) * Complex.I) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
      simp only [G]
      ring
    have h2 : ∫ τ, U (τ - L y) * Complex.exp (↑(ξ * τ) * Complex.I) =
        ∫ σ, U σ * Complex.exp (↑(ξ * (σ + L y)) * Complex.I) := by
      have := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
        (fun σ ↦ U σ * Complex.exp (↑(ξ * (σ + L y)) * Complex.I)) (L y)
      simpa only [sub_add_cancel] using this
    have he2 (σ : ℝ) : Complex.exp (↑(ξ * (σ + L y)) * Complex.I) =
        Complex.exp (↑(ξ * σ) * Complex.I) * Complex.exp (↑(ξ * L y) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1, h2]
    simp_rw [he2, ← mul_assoc]
    rw [integral_mul_const]
    ring
  calc ∫ τ, outputProfile ψ φ Mz U τ * Complex.exp (↑(ξ * τ) * Complex.I)
      = (∫ τ, T τ * Complex.exp (↑(ξ * τ) * Complex.I)) -
          ∫ τ, Mz * (U τ * Complex.exp (↑(ξ * τ) * Complex.I)) := by
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
        dsimp only
        rw [hout]
        ring
    _ = (∫ y, ∫ τ, G (τ, y) * Complex.exp (↑(ξ * τ) * Complex.I) ∂volume ∂μ𝔽) -
          Mz * ∫ τ, U τ * Complex.exp (↑(ξ * τ) * Complex.I) := by
        rw [integral_const_mul, ← integral_integral_swap hGe]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
        dsimp only
        rw [hTG, integral_mul_const]
    _ = _ := by
        simp_rw [hinner]
        rw [integral_mul_const]
        have hM : lineMellin ψ φ ξ = ∫ y, φ.val y * (ψ y : ℂ) * Complex.exp (↑(ξ * L y) * Complex.I) ∂μ𝔽 := by
          unfold lineMellin
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          rw [lineTwo_twist_line]
          ring
        rw [hM]
        ring

/-- The Fourier identity of `outputProfile_fourier`, for any continuous profile with a
Cauchy-type bound. -/
theorem outputProfile_fourier_of (ψ : PontryaginDual (IdeleClassGroup (𝓞 F) F))
    (φ : BruhatCompactSupport (IdeleClassGroup (𝓞 F) F)) (Mz : ℂ) {U : ℝ → ℂ}
    (hUc : Continuous U) {K : ℝ} (hUb : ∀ τ, ‖U τ‖ ≤ K * (1 + τ ^ 2)⁻¹) :
    Measurable (outputProfile ψ φ Mz U) ∧ Continuous (outputProfile ψ φ Mz U) ∧
      Integrable (outputProfile ψ φ Mz U) ∧
      ∀ ξ : ℝ, ∫ τ, outputProfile ψ φ Mz U τ * Complex.exp (↑(ξ * τ) * Complex.I) =
        (lineMellin ψ φ ξ - Mz) * ∫ τ, U τ * Complex.exp (↑(ξ * τ) * Complex.I) := by
  have hUi : Integrable U := (integrable_inv_one_add_sq.const_mul K).mono' hUc.aestronglyMeasurable
    (ae_of_all _ fun τ ↦ hUb τ)
  have hUbd (τ : ℝ) : ‖U τ‖ ≤ |K| := by
    have h1 : (1 + τ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg τ])
    have h0 : (0 : ℝ) ≤ (1 + τ ^ 2)⁻¹ := by positivity
    calc ‖U τ‖ ≤ K * (1 + τ ^ 2)⁻¹ := hUb τ
      _ ≤ |K| * (1 + τ ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self K) h0
      _ ≤ |K| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg K)
      _ = |K| := mul_one _
  exact outputProfile_fourier_of_integrable ψ φ Mz hUc hUi hUbd

/-- The angular Fourier transform of the output profile of the candidate lift is the
Mellin transform minus its value at the zero, times the transform of the profile (Fubini). No
normalising constant enters. -/
theorem outputProfile_fourier (ψ : PontryaginDual (IdeleClassGroup (𝓞 F) F))
    (φ : BruhatCompactSupport (IdeleClassGroup (𝓞 F) F)) (Mz : ℂ) (c γ tm tp : ℝ) :
    Measurable (outputProfile ψ φ Mz (hatProfile c γ tm tp)) ∧
      Continuous (outputProfile ψ φ Mz (hatProfile c γ tm tp)) ∧
      Integrable (outputProfile ψ φ Mz (hatProfile c γ tm tp)) ∧
      ∀ ξ : ℝ, ∫ τ, outputProfile ψ φ Mz (hatProfile c γ tm tp) τ *
          Complex.exp (↑(ξ * τ) * Complex.I) =
        (lineMellin ψ φ ξ - Mz) *
          ∫ τ, hatProfile c γ tm tp τ * Complex.exp (↑(ξ * τ) * Complex.I) := by
  obtain ⟨K, hK⟩ := hatProfile_bound c γ tm tp
  exact outputProfile_fourier_of ψ φ Mz (hatProfile_continuous c γ tm tp) hK

/-- The arithmetic of the constants: `c π · c⁻¹ (2π)⁻¹ N = N / 2`, with nothing lost. -/
theorem lineTwo_constants_arith {A B c I N : ℝ} (hA : A ^ 2 ≤ c * Real.pi) (hB : B ^ 2 = c * I)
    (hN : c ^ 2 * I ≤ (2 * Real.pi)⁻¹ * N) : (A * B) ^ 2 ≤ (1 / 2 : ℝ) * N := by
  calc (A * B) ^ 2 = A ^ 2 * B ^ 2 := by ring
    _ ≤ (c * Real.pi) * B ^ 2 := mul_le_mul_of_nonneg_right hA (sq_nonneg _)
    _ = Real.pi * (c ^ 2 * I) := by rw [hB]; ring
    _ ≤ Real.pi * ((2 * Real.pi)⁻¹ * N) := mul_le_mul_of_nonneg_left hN Real.pi_pos.le
    _ = (1 / 2 : ℝ) * N := by field_simp

end Output

/-! ## Summability of the square roots of the line energies -/

section Scalar

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1
attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

section WindowSum

/-- A nonnegative family on a set `Z` that is cut into windows by a type `key z` and an integer
part `⌊ht z⌋` is summable when the windows of the types in `S` hold at most `B (1 + h ω + |k|)`
elements, the terms decay like `(1 + h ω + |ht z|) ^ -(d + 4)`, the terms of the other types
vanish, and the types of `S` with `h ω ≤ T` number at most `C (T + 1) ^ d`. -/
private theorem lineTwo_summable_of_windowCount {Z Ω : Type*} (key : Z → Ω) (ht : Z → ℝ)
    (f : Z → ℝ) (hf : 0 ≤ f) (S : Set Ω) (h : Ω → ℝ) (hh : ∀ ω ∈ S, 0 ≤ h ω) (C d : ℕ)
    (hcount : ∀ T : ℕ, {ω ∈ S | h ω ≤ (T : ℝ)}.encard ≤ ((C * (T + 1) ^ d : ℕ) : ℕ∞))
    (B D : ℝ) (hD : 0 ≤ D)
    (hcard : ∀ ω ∈ S, ∀ k : ℤ, ∀ u : Finset Z, (∀ z ∈ u, key z = ω ∧ ⌊ht z⌋ = k) →
      (u.card : ℝ) ≤ B * (1 + h ω + |(k : ℝ)|))
    (hdecay : ∀ z, key z ∈ S → f z ≤ D / (1 + h (key z) + |ht z|) ^ (d + 4))
    (hzero : ∀ z, key z ∉ S → f z = 0) : Summable f := by
  classical
  let s : Ω × ℤ → Set Z := fun p ↦ {z | key z = p.1 ∧ ⌊ht z⌋ = p.2}
  have hs : ∀ z, ∃! p, z ∈ s p := fun z ↦
    ⟨(key z, ⌊ht z⌋), ⟨rfl, rfl⟩, fun p hp ↦ Prod.ext hp.1.symm hp.2.symm⟩
  let G : Ω × ℤ → ℝ := fun p ↦
    if p.1 ∈ S then B * D * 2 ^ (d + 4) / (1 + h p.1 + |(p.2 : ℝ)|) ^ (d + 3) else 0
  have hfib : ∀ (p : Ω × ℤ) (u : Finset (s p)), ∑ i ∈ u, f i ≤ G p := by
    rintro ⟨ω, k⟩ u
    by_cases hS : ω ∈ S
    · have hk0 : 0 ≤ h ω := hh ω hS
      have hL : 0 < 1 + h ω + |(k : ℝ)| := by positivity
      have hterm : ∀ i ∈ u, f i ≤ D * 2 ^ (d + 4) / (1 + h ω + |(k : ℝ)|) ^ (d + 4) := by
        intro i _
        have hi1 : key i = ω := i.property.1
        have hi2 : ⌊ht i⌋ = k := i.property.2
        have hfi := hdecay i (by rw [hi1]; exact hS)
        rw [hi1] at hfi
        have hk1 : (k : ℝ) ≤ ht i := by
          have := Int.floor_le (ht i)
          rwa [hi2] at this
        have hk2 : ht i < k + 1 := by
          have := Int.lt_floor_add_one (ht i)
          rwa [hi2] at this
        have habs : |(k : ℝ)| ≤ |ht i| + 1 := by
          rw [abs_le]
          constructor
          · linarith [neg_abs_le (ht i)]
          · linarith [le_abs_self (ht i)]
        have hM : 0 < 1 + h ω + |ht i| := by positivity
        have h2 : 1 + h ω + |(k : ℝ)| ≤ 2 * (1 + h ω + |ht i|) := by
          linarith [abs_nonneg (ht i)]
        refine hfi.trans ?_
        rw [div_le_div_iff₀ (pow_pos hM _) (pow_pos hL _)]
        calc D * (1 + h ω + |(k : ℝ)|) ^ (d + 4) ≤ D * (2 * (1 + h ω + |ht i|)) ^ (d + 4) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le h2 _) hD
          _ = D * 2 ^ (d + 4) * (1 + h ω + |ht i|) ^ (d + 4) := by rw [mul_pow]; ring
      have hcu : (u.card : ℝ) ≤ B * (1 + h ω + |(k : ℝ)|) := by
        have := hcard ω hS k (u.map (Function.Embedding.subtype _)) (fun z hz ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
          exact i.property)
        rwa [Finset.card_map] at this
      calc ∑ i ∈ u, f i ≤ ∑ _i ∈ u, D * 2 ^ (d + 4) / (1 + h ω + |(k : ℝ)|) ^ (d + 4) :=
            Finset.sum_le_sum hterm
        _ = (u.card : ℝ) * (D * 2 ^ (d + 4) / (1 + h ω + |(k : ℝ)|) ^ (d + 4)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ B * (1 + h ω + |(k : ℝ)|) * (D * 2 ^ (d + 4) / (1 + h ω + |(k : ℝ)|) ^ (d + 4)) :=
            mul_le_mul_of_nonneg_right hcu (by positivity)
        _ = G (ω, k) := by
            simp only [G, hS, ↓reduceIte]
            field_simp
            ring
    · have h0 : ∀ i ∈ u, f i = 0 := fun i _ ↦ hzero i (by rw [i.property.1]; exact hS)
      rw [Finset.sum_eq_zero h0]
      simp only [G, hS, ↓reduceIte, le_refl]
  rw [summable_partition hf hs]
  refine ⟨fun p ↦ summable_of_sum_le (fun i ↦ hf i) (hfib p), ?_⟩
  refine summable_prod_int_of_encard_le_of_norm_le S h hh C d (B * D * 2 ^ (d + 4)) hcount _
    (fun ω hS k ↦ ?_) (fun ω hS k ↦ ?_)
  · change ‖∑' i : s (ω, k), f i‖ ≤ _
    rw [Real.norm_of_nonneg (tsum_nonneg fun i : s (ω, k) ↦ hf i)]
    have := Real.tsum_le_of_sum_le (f := fun i : s (ω, k) ↦ f i) (fun i ↦ hf i) (hfib (ω, k))
    simpa only [G, hS, ↓reduceIte] using this
  · change ∑' i : s (ω, k), f i = 0
    exact (tsum_congr fun i : s (ω, k) ↦ hzero i.val (by rw [i.property.1]; exact hS)).trans
      tsum_zero

end WindowSum

section LineDecay

/-- The Cauchy estimate on the circles of radius one centred on the imaginary axis: decay of an
entire function on the strip `|Re w| ≤ 1` gives the same decay, up to `2 ^ N`, for the
derivative of its restriction to the imaginary axis. -/
private theorem lineTwo_norm_deriv_line_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {κ K : ℝ}
    {N : ℕ} (hκ : 0 ≤ κ) (hK : ∀ w : ℂ, |w.re| ≤ 1 → (1 + ‖w‖ + κ) ^ N * ‖f w‖ ≤ K) (t : ℝ) :
    ‖deriv (fun u : ℝ ↦ f ((u : ℂ) * Complex.I)) t‖ ≤ 2 ^ N * K / (1 + κ + |t|) ^ N := by
  have hd : HasDerivAt (fun u : ℝ ↦ f ((u : ℂ) * Complex.I))
      (deriv f ((t : ℂ) * Complex.I) * Complex.I) t :=
    ((hf ((t : ℂ) * Complex.I)).hasDerivAt.comp (t : ℂ)
      (hasDerivAt_mul_const Complex.I)).comp_ofReal
  rw [hd.deriv, norm_mul, Complex.norm_I, mul_one]
  have hpos : 0 < 1 + κ + |t| := by positivity
  have hC : ∀ w ∈ Metric.sphere ((t : ℂ) * Complex.I) 1,
      ‖f w‖ ≤ 2 ^ N * K / (1 + κ + |t|) ^ N := by
    intro w hw
    rw [mem_sphere_iff_norm] at hw
    have hre : |w.re| ≤ 1 := by
      have : w.re = (w - (t : ℂ) * Complex.I).re := by simp
      rw [this]
      exact (Complex.abs_re_le_norm _).trans hw.le
    have hnorm : |t| ≤ ‖w‖ + 1 := by
      have h1 : ‖(t : ℂ) * Complex.I‖ = |t| := by simp
      have := norm_sub_norm_le ((t : ℂ) * Complex.I) w
      rw [h1, norm_sub_rev, hw] at this
      linarith
    have h2 : 1 + κ + |t| ≤ 2 * (1 + ‖w‖ + κ) := by linarith [norm_nonneg w]
    rw [le_div_iff₀ (pow_pos hpos N)]
    calc ‖f w‖ * (1 + κ + |t|) ^ N ≤ ‖f w‖ * (2 * (1 + ‖w‖ + κ)) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le h2 N) (norm_nonneg _)
      _ = 2 ^ N * ((1 + ‖w‖ + κ) ^ N * ‖f w‖) := by rw [mul_pow]; ring
      _ ≤ 2 ^ N * K := mul_le_mul_of_nonneg_left (hK w hre) (by positivity)
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hf.diffContOnCl hC
  rwa [div_one] at this

/-- The weight `(1 + |σ|) ^ (2 N) e^{-2|σ|}` is integrable on the line: it is at most
`(2 N + 2)! e (1 + |σ|) ^ (-2)`. -/
private theorem lineTwo_integrable_pow_mul_exp_neg_abs (N : ℕ) :
    Integrable (fun σ : ℝ ↦ (1 + |σ|) ^ (2 * N) * Real.exp (-2 * |σ|)) := by
  have hint : Integrable (fun σ : ℝ ↦
      (((2 * N + 2).factorial : ℝ) * Real.exp 1) * (1 + ‖σ‖) ^ (-(2 : ℝ))) :=
    (integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)).const_mul _
  refine hint.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun σ ↦ ?_)
  have hx : 0 ≤ |σ| := abs_nonneg σ
  have h1 : (1 + |σ|) ^ (2 * N + 2) ≤ ((2 * N + 2).factorial : ℝ) * Real.exp (1 + |σ|) := by
    have := Real.pow_div_factorial_le_exp _ (by linarith : (0 : ℝ) ≤ 1 + |σ|) (2 * N + 2)
    rw [div_le_iff₀ (by positivity)] at this
    exact this.trans_eq (mul_comm _ _)
  have h2 : Real.exp (1 + |σ|) * Real.exp (-2 * |σ|) ≤ Real.exp 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, Real.rpow_neg (by positivity),
    Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc (1 + |σ|) ^ (2 * N) * Real.exp (-2 * |σ|) * (1 + |σ|) ^ 2 =
        (1 + |σ|) ^ (2 * N + 2) * Real.exp (-2 * |σ|) := by ring
    _ ≤ (((2 * N + 2).factorial : ℝ) * Real.exp (1 + |σ|)) * Real.exp (-2 * |σ|) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = ((2 * N + 2).factorial : ℝ) * (Real.exp (1 + |σ|) * Real.exp (-2 * |σ|)) := by ring
    _ ≤ ((2 * N + 2).factorial : ℝ) * Real.exp 1 := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- If `‖G t‖ ≤ B / (1 + κ + |t + c|) ^ N`, then the square root of the energy of `G`
against a nonnegative weight `w (t - γ)` is at most `B √I / (1 + κ + |γ + c|) ^ N`, where `I` is
the integral of `(1 + |σ|) ^ (2 N) w σ`. The proof uses Peetre's inequality
`1 + κ + |γ + c| ≤ (1 + κ + |t + c|) (1 + |t - γ|)`. -/
private theorem line_sqrt_energy_le_of_decay (N : ℕ) {w : ℝ → ℝ} (hw0 : ∀ σ, 0 ≤ w σ)
    (hwi : Integrable fun σ : ℝ ↦ (1 + |σ|) ^ (2 * N) * w σ) {G : ℝ → ℂ} {B κ c γ : ℝ}
    (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hG : ∀ t, ‖G t‖ ≤ B / (1 + κ + |t + c|) ^ N) :
    Real.sqrt (∫ t : ℝ, ‖G t‖ ^ 2 * w (t - γ)) ≤
      B * Real.sqrt (∫ σ : ℝ, (1 + |σ|) ^ (2 * N) * w σ) / (1 + κ + |γ + c|) ^ N := by
  have hY : 0 < 1 + κ + |γ + c| := by positivity
  have hq : Integrable (fun t : ℝ ↦ (1 + |t - γ|) ^ (2 * N) * w (t - γ)) :=
    hwi.comp_sub_right γ
  have hqI : ∫ t : ℝ, (1 + |t - γ|) ^ (2 * N) * w (t - γ) =
      ∫ σ : ℝ, (1 + |σ|) ^ (2 * N) * w σ :=
    integral_sub_right_eq_self (fun σ : ℝ ↦ (1 + |σ|) ^ (2 * N) * w σ) γ
  have hle : ∀ t : ℝ, ‖G t‖ ^ 2 * w (t - γ) ≤
      (B / (1 + κ + |γ + c|) ^ N) ^ 2 * ((1 + |t - γ|) ^ (2 * N) * w (t - γ)) := by
    intro t
    have hX : 0 < 1 + κ + |t + c| := by positivity
    have hpeetre : 1 + κ + |γ + c| ≤ (1 + κ + |t + c|) * (1 + |t - γ|) := by
      have h1 : |γ + c| ≤ |t + c| + |t - γ| := by
        calc |γ + c| = |(t + c) - (t - γ)| := by ring_nf
          _ ≤ |t + c| + |t - γ| := abs_sub _ _
      nlinarith [abs_nonneg (t - γ), abs_nonneg (t + c)]
    have hXY : B / (1 + κ + |t + c|) ^ N ≤
        B / (1 + κ + |γ + c|) ^ N * (1 + |t - γ|) ^ N := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hX _) (pow_pos hY _)]
      calc B * (1 + κ + |γ + c|) ^ N ≤ B * ((1 + κ + |t + c|) * (1 + |t - γ|)) ^ N :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY.le hpeetre _) hB
        _ = B * (1 + |t - γ|) ^ N * (1 + κ + |t + c|) ^ N := by rw [mul_pow]; ring
    have hG2 : ‖G t‖ ^ 2 ≤ (B / (1 + κ + |γ + c|) ^ N * (1 + |t - γ|) ^ N) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((hG t).trans hXY) 2
    calc ‖G t‖ ^ 2 * w (t - γ) ≤
          (B / (1 + κ + |γ + c|) ^ N * (1 + |t - γ|) ^ N) ^ 2 * w (t - γ) :=
          mul_le_mul_of_nonneg_right hG2 (hw0 _)
      _ = _ := by ring
  have hint : ∫ t : ℝ, ‖G t‖ ^ 2 * w (t - γ) ≤
      (B / (1 + κ + |γ + c|) ^ N) ^ 2 * ∫ σ : ℝ, (1 + |σ|) ^ (2 * N) * w σ := by
    rw [← hqI, ← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun t ↦ mul_nonneg (sq_nonneg _) (hw0 _))
      (hq.const_mul _) (ae_of_all _ hle)
  refine (Real.sqrt_le_sqrt hint).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hB (pow_pos hY N).le),
    div_mul_eq_mul_div]

end LineDecay

section Transport

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F

/-- The completed `L`-function of a unitary character has finite order at every point.
A copy of the private
`spectralStripConvolution_summable_clusterTraceNorms_of_basepointChoice_ne_top` of
`Sec3_BasepointChoice`. -/
private theorem lineTwo_order_ne_top (ψ : PontryaginDual C𝔽) (z : ℂ) :
    meromorphicOrderAt (continuedCompletedHeckeL (F := F) ψ) z ≠ ⊤ := by
  obtain ⟨hΛ, hval⟩ := continuedCompletedHeckeL_spec ψ
  have h2 : meromorphicOrderAt (continuedCompletedHeckeL (F := F) ψ) (2 : ℂ) ≠ ⊤ := fun htop ↦ by
    have hbad := completedHeckeL_continuation_zeros ψ _ hΛ hval (by norm_num : 0 < (2 : ℂ).re)
      (by rw [htop]; exact WithTop.coe_lt_top 0)
    norm_num at hbad
  exact hΛ.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (mem_univ _) (mem_univ z) h2

/-- Two choices of the unitary extension of a norm-one character differ by an imaginary power
of the norm: their norm twists are translates of each other along the imaginary axis.
A copy of the private
`spectralStripConvolution_summable_clusterTraceNorms_of_basepointChoice_twist` of
`Sec3_BasepointChoice`. -/
private theorem lineTwo_basepointChoice_twist
    (χ χ' : PontryaginDual C₁ → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice (F := F) (fun ω ↦ χ ω))
    (hχ' : IsSpectralBasepointChoice (F := F) (fun ω ↦ χ' ω)) (ω : PontryaginDual C₁) :
    ∃ τ : ℝ, ∀ z : ℂ, ideleClassNormTwist (F := F) (χ' ω) z =
      ideleClassNormTwist (χ ω) ((τ : ℂ) * Complex.I + z) := by
  have hnorm (ψ : PontryaginDual C𝔽) (z : ℂ) (g : C𝔽) :
      ‖ideleClassNormTwist (F := F) ψ z g‖ = ((ideleClassNorm F g).val : ℝ) ^ z.re := by
    have hpos : 0 < ((ideleClassNorm F g).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
    change ‖((ψ g : Circle) : ℂ) * ((((ideleClassNorm F g).val : ℝ) : ℂ) ^ z)‖ = _
    rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  have hc : ∀ g : C₁, ideleClassNormTwist (F := F) (χ' ω) 0 g.val = (ω g : ℂ) := by
    intro g
    have hres : χ' ω (g : C𝔽) = ω g := DFunLike.congr_fun (hχ' ω) g
    change ((χ' ω g.val : Circle) : ℂ) * ((((ideleClassNorm F g.val).val : ℝ) : ℂ) ^ (0 : ℂ)) = _
    rw [Complex.cpow_zero, mul_one, hres]
  obtain ⟨c, hcz, -⟩ := hχ.existsUnique_normTwist ω _ hc
  obtain ⟨g, hg⟩ := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.2.2.2.2.1
    (Units.mk0 (2 : ℝ≥0) (by norm_num))
  have hre : c.re = 0 := by
    have h1 := hnorm (χ' ω) 0 g
    have h2 := hnorm (χ ω) c g
    rw [hcz, h2, hg] at h1
    have h3 : (2 : ℝ) ^ c.re = 1 := by simpa using h1
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at h3
    have h4 : Real.log 2 * c.re = 0 := (Real.exp_eq_one_iff _).mp h3
    exact (mul_eq_zero.mp h4).resolve_left (Real.log_pos (by norm_num)).ne'
  refine ⟨c.im, fun z ↦ ?_⟩
  have hci : ((c.im : ℝ) : ℂ) * Complex.I = c := by
    apply Complex.ext <;> simp [hre]
  have h := ideleClassNormTwist_add_of_eq hcz z
  rwa [zero_add, ← hci] at h

/-- A zero of the completed `L`-function of `ψ'` gives a zero of that of `ψ` at the translated
point, when the norm twists of `ψ'` are those of `ψ` translated by `c`: both positive parts of
the orders are the least vanishing order of the polar-free theta Mellin transforms along the
same quasi-characters. The positivity half of the private
`spectralStripConvolution_summable_clusterTraceNorms_of_basepointChoice_order` of
`Sec3_BasepointChoice`, with the same proof. -/
private theorem lineTwo_order_pos_of_twist {ψ ψ' : PontryaginDual C𝔽} {c : ℂ}
    (h : ∀ z : ℂ, ideleClassNormTwist (F := F) ψ' z = ideleClassNormTwist ψ (c + z)) (w : ℂ)
    (hw : 0 < meromorphicOrderAt (continuedCompletedHeckeL (F := F) ψ') w) :
    0 < meromorphicOrderAt (continuedCompletedHeckeL (F := F) ψ) (c + w) := by
  have hset : (Set.range fun f : adelePolarSubspace F ↦ meromorphicOrderAt
        (fun z ↦ globalThetaMellinIntegral f.val (ideleClassNormTwist ψ' z)) w) =
      Set.range fun f : adelePolarSubspace F ↦ meromorphicOrderAt
        (fun z ↦ globalThetaMellinIntegral f.val (ideleClassNormTwist ψ z)) (c + w) := by
    congr 1
    funext f
    have hfun : (fun z ↦ globalThetaMellinIntegral f.val (ideleClassNormTwist ψ' z)) =
        (fun z ↦ globalThetaMellinIntegral f.val (ideleClassNormTwist ψ z)) ∘
          fun z : ℂ ↦ c + z := funext fun z ↦ by rw [h z]; rfl
    rw [hfun]
    exact meromorphicOrderAt_comp_of_deriv_ne_zero
      ((differentiable_id.const_add c).analyticAt w)
      (show deriv (fun z : ℂ ↦ c + z) w ≠ 0 by simp)
  have h1 := isLeast_globalThetaMellinIntegral_orders (F := F) ψ' w
  have h2 := isLeast_globalThetaMellinIntegral_orders (F := F) ψ (c + w)
  rw [hset] at h1
  have hmax : max 0 (meromorphicOrderAt (continuedCompletedHeckeL (F := F) ψ') w) =
      max 0 (meromorphicOrderAt (continuedCompletedHeckeL (F := F) ψ) (c + w)) :=
    h1.unique h2
  have hlt : 0 < max 0 (meromorphicOrderAt (continuedCompletedHeckeL (F := F) ψ') w) :=
    lt_max_of_lt_right hw
  rw [hmax] at hlt
  exact (lt_max_iff.mp hlt).resolve_left (lt_irrefl 0)

/-- Translating the norm twists translates the derivative of the line Mellin transform. -/
private theorem lineTwo_deriv_lineMellin_shift (φ : BruhatCompactSupport C𝔽)
    {ψ ψ' : PontryaginDual C𝔽} {c : ℝ}
    (h : ∀ z : ℂ, ideleClassNormTwist (F := F) ψ' z =
      ideleClassNormTwist ψ ((c : ℂ) * Complex.I + z)) (t : ℝ) :
    deriv (fun u : ℝ ↦ ∫ g : C𝔽, φ.val g * ideleClassNormTwist ψ' ((u : ℂ) * Complex.I) g
      ∂μ𝔽) t =
      deriv (fun u : ℝ ↦ ∫ g : C𝔽, φ.val g * ideleClassNormTwist ψ ((u : ℂ) * Complex.I) g
        ∂μ𝔽) (t + c) := by
  have hfun : (fun u : ℝ ↦ ∫ g : C𝔽, φ.val g * ideleClassNormTwist ψ' ((u : ℂ) * Complex.I) g
      ∂μ𝔽) = fun u : ℝ ↦ (fun v : ℝ ↦ ∫ g : C𝔽,
        φ.val g * ideleClassNormTwist ψ ((v : ℂ) * Complex.I) g ∂μ𝔽) (u + c) := by
    funext u
    have hu : (c : ℂ) * Complex.I + (u : ℂ) * Complex.I = ((u + c : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, hu]
  rw [hfun]
  exact deriv_comp_add_const (fun v : ℝ ↦ ∫ g : C𝔽,
    φ.val g * ideleClassNormTwist ψ ((v : ℂ) * Complex.I) g ∂μ𝔽) c t

/-- For a nonnegative weight `w` with finite moments `∫ (1 + |σ|) ^ (2 N) w σ` of every order,
the square roots of the energies `∫ ‖M_z′ t‖² w (t − γ_z) dt` of the zeros of the strip of
half-width `α`, for an arbitrary basepoint choice, form a summable family. Here `M_z` is the
Mellin transform of the test on the line, twisted by the angular type of `z`, and `γ_z` is the
ordinate of `z`. Only the moments of `w` enter, not its shape. -/
theorem line_summable_sqrt_weightedEnergy (a α : ℝ) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (w : ℝ → ℝ) (hw0 : ∀ σ, 0 ≤ w σ)
    (hwi : ∀ N : ℕ, Integrable fun σ : ℝ ↦ (1 + |σ|) ^ (2 * N) * w σ) :
    Summable (fun z : {z : PontryaginDual C₁ × ℝ × ℝ // z.2.1 ∈ Icc (-α) α ∧
        0 < meromorphicOrderAt (continuedCompletedHeckeL (χ z.1))
          (((a + z.2.1 : ℝ) : ℂ) + (z.2.2 : ℂ) * Complex.I)} ↦
      Real.sqrt (∫ t : ℝ, ‖deriv (fun u : ℝ ↦ ∫ g : C𝔽,
        φ.val g * ideleClassNormTwist (χ z.val.1) ((u : ℂ) * Complex.I) g ∂μ𝔽) t‖ ^ 2 *
          w (t - z.val.2.2))) := by
  classical
  -- A norm section and a basepoint choice trivial on its image.
  let q : IdeleGroup (𝓞 F) F →ₜ* C𝔽 := ⟨QuotientGroup.mk' _, continuous_quotient_mk'⟩
  let σ : ℝ≥0ˣ →ₜ* C𝔽 := q.comp
    ⟨canonicalIdeleNormSection F, canonicalIdeleNormSection_continuous F⟩
  have hσ : Function.RightInverse σ (ideleClassNorm F) := canonicalIdeleNormSection_rightInverse F
  obtain ⟨χ₀, hχ₀, hχσ, hχ1⟩ := exists_spectralBasepointChoice_of_normSection σ hσ
  -- The translations of the heights between the two choices.
  choose sh hsh using fun ω ↦ lineTwo_basepointChoice_twist χ₀ χ hχ₀ hχ ω
  -- The uniform constants.
  obtain ⟨κ, hκ0, hκblock, ⟨Cc, d, hκcount⟩, hκdecay⟩ := exists_spectralLevel σ hσ φ
  obtain ⟨A₀, hA₀⟩ := bruhatCompactSupport_mellin_logConductor_le φ
  have hρ : 0 < |a - 2| + |α| + 1 := by positivity
  obtain ⟨CJ, hCJ0, hCJ⟩ := continuedCompletedHeckeL_closedBall_zeros_le_log_uniform F hρ A₀
  obtain ⟨CJ1, hCJ10, hCJ1⟩ := continuedCompletedHeckeL_one_closedBall_zeros_le_log F hρ
  let CJ' : ℝ := max CJ CJ1
  have hCJ' : 0 ≤ CJ' := hCJ0.trans (le_max_left _ _)
  obtain ⟨K, hK⟩ := hκdecay 1 (d + 4)
  have hK0 : 0 ≤ K :=
    (mul_nonneg (pow_nonneg (by positivity [hκ0 (χ₀ 1)]) _) (norm_nonneg _)).trans
      (hK (χ₀ 1) (hχσ 1) 0 (by simp))
  let M (ω : PontryaginDual C₁) (w : ℂ) : ℂ :=
    ∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ₀ ω) w g ∂μ𝔽
  let S : Set (PontryaginDual C₁) := {ω | ∃ w : ℂ, M ω w ≠ 0}
  have hinjχ : Function.Injective χ₀ := fun ω ω' h ↦ by rw [← hχ₀ ω, ← hχ₀ ω', h]
  have hnontriv (ω : PontryaginDual C₁) (hω : ω ≠ 1) :
      (χ₀ ω).toMonoidHom.comp (ideleClassNorm F).ker.subtype ≠ 1 := by
    intro h
    apply hω
    rw [← hχ₀ ω]
    ext x : 1
    exact DFunLike.congr_fun h x
  refine lineTwo_summable_of_windowCount (fun z ↦ z.val.1) (fun z ↦ z.val.2.2 + sh z.val.1) _
    (fun z ↦ Real.sqrt_nonneg _) S (fun ω ↦ κ (χ₀ ω)) (fun ω _ ↦ hκ0 _) Cc d ?_ (4 * CJ')
    (2 ^ (d + 4) * K * Real.sqrt (∫ s : ℝ, (1 + |s|) ^ (2 * (d + 4)) * w s))
    (mul_nonneg (mul_nonneg (by positivity) hK0) (Real.sqrt_nonneg _)) ?_ ?_ ?_
  · -- The angular types that see the test, counted by their size.
    intro T
    refine le_trans ?_ (hκcount T)
    rw [← hinjχ.injOn.encard_image]
    refine Set.encard_mono ?_
    rintro _ ⟨ω, ⟨hS, hk⟩, rfl⟩
    exact ⟨hχσ ω, hS, hk⟩
  · -- The zeros of one angular type in one window (Jensen).
    intro ω hS k u hu
    obtain ⟨w₀, hw₀⟩ := hS
    let pt : _ → ℂ := fun z : {z : PontryaginDual C₁ × ℝ × ℝ // z.2.1 ∈ Icc (-α) α ∧
        0 < meromorphicOrderAt (continuedCompletedHeckeL (χ z.1))
          (((a + z.2.1 : ℝ) : ℂ) + (z.2.2 : ℂ) * Complex.I)} ↦
      ((sh ω : ℝ) : ℂ) * Complex.I + (((a + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I)
    have hinj : Set.InjOn pt u := by
      intro z hz z' hz' h
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp only [pt, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre him
      exact Subtype.ext (Prod.ext ((hu z hz).1.trans (hu z' hz').1.symm)
        (Prod.ext (by linarith) (by linarith)))
    have hmult : ∀ z ∈ u, (1 : ℝ) ≤
        (((meromorphicOrderAt (continuedCompletedHeckeL (χ₀ ω)) (pt z)).untop₀.toNat : ℕ) : ℝ) := by
      intro z hz
      have h1 : 0 < meromorphicOrderAt (continuedCompletedHeckeL (χ z.val.1))
          (((a + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I) := z.property.2
      rw [(hu z hz).1] at h1
      have hp := lineTwo_order_pos_of_twist (hsh ω) _ h1
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (lineTwo_order_ne_top (χ₀ ω) (pt z))
      change 0 < meromorphicOrderAt (continuedCompletedHeckeL (χ₀ ω)) (pt z) at hp
      rw [← hn] at hp ⊢
      have hn0 : 0 < n := by exact_mod_cast hp
      rw [WithTop.untop₀_coe]
      exact_mod_cast (by omega : 1 ≤ n.toNat)
    have hball : ∀ z ∈ u,
        pt z ∈ Metric.closedBall (⟨2, (k : ℝ) + 1 / 2⟩ : ℂ) (|a - 2| + |α| + 1) := by
      intro z hz
      have hb : z.val.2.1 ∈ Icc (-α) α := z.property.1
      have hk : ⌊z.val.2.2 + sh z.val.1⌋ = k := (hu z hz).2
      rw [(hu z hz).1] at hk
      have hk1 : (k : ℝ) ≤ z.val.2.2 + sh ω := by rw [← hk]; exact Int.floor_le _
      have hk2 : z.val.2.2 + sh ω < k + 1 := by rw [← hk]; exact Int.lt_floor_add_one _
      rw [Metric.mem_closedBall, dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have hre : (pt z - ⟨2, (k : ℝ) + 1 / 2⟩).re = a + z.val.2.1 - 2 := by
        simp [pt]
      have him : (pt z - ⟨2, (k : ℝ) + 1 / 2⟩).im = sh ω + z.val.2.2 - ((k : ℝ) + 1 / 2) := by
        simp [pt]
      rw [hre, him]
      have h1 : |a + z.val.2.1 - 2| ≤ |a - 2| + |α| := by
        have hzα : |z.val.2.1| ≤ |α| := (abs_le.mpr ⟨hb.1, hb.2⟩).trans (le_abs_self α)
        calc |a + z.val.2.1 - 2| = |(a - 2) + z.val.2.1| := by ring_nf
          _ ≤ |a - 2| + |z.val.2.1| := abs_add_le _ _
          _ ≤ _ := by linarith
      have h2 : |sh ω + z.val.2.2 - ((k : ℝ) + 1 / 2)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      linarith
    have hS' : ∀ w ∈ u.image pt,
        w ∈ Metric.closedBall (⟨2, (k : ℝ) + 1 / 2⟩ : ℂ) (|a - 2| + |α| + 1) := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      exact hball z hz
    have hY1 : 1 ≤ 1 + κ (χ₀ ω) := by linarith [hκ0 (χ₀ ω)]
    have hlog0 : 0 ≤ Real.log ((1 + κ (χ₀ ω)) + |(k : ℝ) + 1 / 2| + 2) :=
      Real.log_nonneg (by linarith [abs_nonneg ((k : ℝ) + 1 / 2)])
    have hjensen : ∑ w ∈ u.image pt,
        (((meromorphicOrderAt (continuedCompletedHeckeL (χ₀ ω)) w).untop₀.toNat : ℕ) : ℝ) ≤
          CJ' * Real.log ((1 + κ (χ₀ ω)) + |(k : ℝ) + 1 / 2| + 2) := by
      by_cases h1 : ω = 1
      · have hχω : χ₀ ω = 1 := by rw [h1]; exact hχ1
        rw [hχω]
        rw [hχω] at hlog0 hY1
        refine (hCJ1 _ _ hS').trans ?_
        exact mul_le_mul (le_max_right _ _)
          (Real.log_le_log (by positivity) (by linarith))
          (Real.log_nonneg (by linarith [abs_nonneg ((k : ℝ) + 1 / 2)])) hCJ'
      · exact (hCJ (χ₀ ω) (hnontriv ω h1) (hA₀ (χ₀ ω) w₀ hw₀) (1 + κ (χ₀ ω)) hY1
          (hκblock (χ₀ ω) (hχσ ω)) _ _ hS').trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog0)
    have hcard_le : ((u.image pt).card : ℝ) ≤ ∑ w ∈ u.image pt,
        (((meromorphicOrderAt (continuedCompletedHeckeL (χ₀ ω)) w).untop₀.toNat : ℕ) : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      refine Finset.sum_le_sum fun w hw ↦ ?_
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      exact hmult z hz
    have hpos : 0 < (1 + κ (χ₀ ω)) + |(k : ℝ) + 1 / 2| + 2 := by positivity
    have hlog := Real.log_le_sub_one_of_pos hpos
    have habs : |(k : ℝ) + 1 / 2| ≤ |(k : ℝ)| + 1 / 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [← Finset.card_image_of_injOn hinj]
    calc ((u.image pt).card : ℝ) ≤ CJ' * Real.log ((1 + κ (χ₀ ω)) + |(k : ℝ) + 1 / 2| + 2) :=
          hcard_le.trans hjensen
      _ ≤ CJ' * (4 * (1 + κ (χ₀ ω) + |(k : ℝ)|)) := by
          refine mul_le_mul_of_nonneg_left ?_ hCJ'
          linarith [hκ0 (χ₀ ω), abs_nonneg (k : ℝ)]
      _ = 4 * CJ' * (1 + κ (χ₀ ω) + |(k : ℝ)|) := by ring
  · -- The decay of one term.
    intro z _
    have hd : Differentiable ℂ (M z.val.1) :=
      (spectralStripTest_mellin_iteratedDeriv (χ₀ z.val.1) φ).1
    refine line_sqrt_energy_le_of_decay (d + 4) hw0 (hwi (d + 4))
      (G := fun t ↦ deriv (fun u : ℝ ↦ ∫ g : C𝔽,
        φ.val g * ideleClassNormTwist (χ z.val.1) ((u : ℂ) * Complex.I) g ∂μ𝔽) t)
      (mul_nonneg (by positivity) hK0) (hκ0 (χ₀ z.val.1)) (c := sh z.val.1)
      (γ := z.val.2.2) (fun t ↦ ?_)
    rw [lineTwo_deriv_lineMellin_shift φ (hsh z.val.1) t]
    exact lineTwo_norm_deriv_line_le hd (hκ0 _)
      (fun w hw ↦ hK (χ₀ z.val.1) (hχσ z.val.1) w hw) (t + sh z.val.1)
  · -- The angular types that do not see the test carry no energy.
    intro z hz
    have hM : ∀ w, M z.val.1 w = 0 := fun w ↦ by
      by_contra h
      exact hz ⟨w, h⟩
    have hfun : (fun u : ℝ ↦ ∫ g : C𝔽,
        φ.val g * ideleClassNormTwist (χ z.val.1) ((u : ℂ) * Complex.I) g ∂μ𝔽) = fun _ ↦ 0 := by
      funext u
      rw [hsh]
      exact hM _
    change Real.sqrt (∫ t : ℝ, ‖deriv (fun u : ℝ ↦ ∫ g : C𝔽,
        φ.val g * ideleClassNormTwist (χ z.val.1) ((u : ℂ) * Complex.I) g ∂μ𝔽) t‖ ^ 2 *
          w (t - z.val.2.2)) = 0
    rw [hfun]
    simp

/-- The square roots of the line energies of the zeros of the strip of half-width `α`, for an
arbitrary basepoint choice, form a summable family. This is the hypothesis `hscalar` of
`Isolated.spectralStripGeometricKernel_blocks_bddAbove_of_lineEnergy`: the case
`w = ½ e^{-2|·|}` of `line_summable_sqrt_weightedEnergy`. -/
theorem lineTwo_summable_sqrt_lineEnergy (a α : ℝ) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ) :
    Summable (fun z : {z : PontryaginDual C₁ × ℝ × ℝ // z.2.1 ∈ Icc (-α) α ∧
        0 < meromorphicOrderAt (continuedCompletedHeckeL (χ z.1))
          (((a + z.2.1 : ℝ) : ℂ) + (z.2.2 : ℂ) * Complex.I)} ↦
      Real.sqrt ((1 / 2 : ℝ) * ∫ t : ℝ, ‖deriv (fun u : ℝ ↦ ∫ g : C𝔽,
        φ.val g * ideleClassNormTwist (χ z.val.1) ((u : ℂ) * Complex.I) g ∂μ𝔽) t‖ ^ 2 *
          Real.exp (-2 * |t - z.val.2.2|))) := by
  refine (line_summable_sqrt_weightedEnergy a α φ χ hχ (fun σ ↦ (1 / 2 : ℝ) * Real.exp (-2 * |σ|))
    (fun σ ↦ by positivity) fun N ↦ ?_).congr fun z ↦ ?_
  · refine ((lineTwo_integrable_pow_mul_exp_neg_abs N).const_mul (1 / 2 : ℝ)).congr
      (ae_of_all _ fun σ ↦ ?_)
    dsimp only
    ring
  · rw [← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    ring

end Transport

end Scalar

end RiemannMasullo
