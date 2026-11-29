module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineTwo
public import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselKernel
import RiemannMasullo.Ch11_ShellStructure.Sec2a
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # The adelic side of Theorem 10.4.3.5(2) at width zero and Sobolev order `1 < s < 2`

At width zero and every order `1 < s ≤ 3` each zero of the strip keeps exactly one jet, of
order zero (`spectralStripJet_data_line`), and the Sobolev space is `L²(μ𝔽 · (1 + L²)^{s/2})`
with `L` the logarithm of the norm (`lineSob_density`). The Riesz vector of the order-zero jet
of a character `η` at the ordinate `t` is `conj (η · |·|^{it}) · (1 + L²)^{-s/2}`
(`lineSobRiesz`). Two Riesz vectors of one character have inner product `c k_σ (u - t)`, with
`c = lineTwoScalar F`, `σ = s / 2` and `k_σ` the Bessel kernel (`lineSobRiesz_inner_self`), and
Riesz vectors of characters that differ on the norm-one classes are orthogonal
(`lineSobRiesz_inner_of_ne`).

For a zero `z` of type `ω` and ordinate `γ`, the isometric lift `S_a x_z` of its basis vector
is the limit, along the finite sets `S` of zeros of type `ω`, of its orthogonal projections onto
the spans of the Riesz vectors at `S ∪ {γ}` (`lineSob_section_approx`). Each projection is
`conj (χ ω)` times the explicit profile `lineSobProfile` of the log norm, whose coefficients
solve the Gram system `∑_t c_t · c k_σ(u - t) = δ_{uγ}` on the nodes, and whose angular Fourier
transform is `∑_t c_t k_σ(· - t)` (`lineSobProfile_fourier`). At order two this replaces the
explicit three-term profile of `lineTwo_section_profile_core`, which has no analogue for
`s < 2` because the Sobolev form is not local there.

The profiles are continuous, integrable and bounded, and the functional of a retained jet,
pulled back to `W`, has squared norm at most `c k_σ(0)` (`lineSob_functional_norm_sq_le`).

This file does not import `Sec4b_Isolated`.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

open Filter MeasureTheory NumberField Set
open scoped NNReal ENNReal NumberField.AdeleRing Topology InnerProductSpace

namespace RiemannMasullo

set_option quotPrecheck false

/-! ## One order-zero jet per zero at width zero, `1 < s ≤ 3` -/

section JetData

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]
variable (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual (IdeleClassGroup (𝓞 F) F))
  {a s : ℝ}

/-- At width zero and order `s ≤ 3` a retained index has zero offset, jet order zero and
positive Hecke multiplicity (`Isolated.spectralStripJet_data_line_two` at every such order). -/
theorem spectralStripJet_data_line (hs3 : s ≤ 3) (i : SpectralStripJetIndex (F := F) χ a 0 s) :
    i.val.2.1 = 0 ∧ i.val.2.2.2 = 0 ∧
      0 < (meromorphicOrderAt (continuedCompletedHeckeL (χ i.val.1))
        (((a : ℝ) : ℂ) + ((i.val.2.2.1 : ℝ) : ℂ) * Complex.I)).untop₀.toNat := by
  have hb : i.val.2.1 = 0 := by simpa using (i.mem_strip_order_pos (le_refl (0 : ℝ))).1
  have hi := i.property
  rw [spectralStripMultiplicity_boundary le_rfl (Or.inr hb)] at hi
  obtain ⟨hm, hk⟩ := (lt_spectralBoundaryMultiplicity _ _ _).mp hi
  have ho : i.val.2.2.2 = 0 := by
    by_contra hn
    have h₁ : (1 : ℝ) ≤ i.val.2.2.2 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    linarith
  refine ⟨hb, ho, ?_⟩
  simpa only [hb, ho, add_zero] using hm

/-- The order-zero jet index at an ordinate of the positive divisor on one component, at width
zero and any order `s > 1` (the private `lineJetOfSite` of `Sec3_LineGaps` at every such
order). -/
def lineJetOfSite (hs : 1 < s) (ω : PontryaginDual (ideleClassNorm F).ker)
    (p : Isolated.spectralLineZeroOrdinates (χ ω) a) : SpectralStripJetIndex (F := F) χ a 0 s :=
  ⟨(ω, 0, p.val, 0), by
    change 0 < spectralStripMultiplicity 0 s 0 ((meromorphicOrderAt (continuedCompletedHeckeL (χ ω))
      (((a + 0 : ℝ) : ℂ) + ((p.val : ℝ) : ℂ) * Complex.I)).untop₀.toNat)
    rw [add_zero, spectralStripMultiplicity_boundary le_rfl (Or.inr rfl)]
    exact (lt_spectralBoundaryMultiplicity _ _ _).mpr ⟨p.property, by linarith⟩⟩

end JetData

/-! ## The Riesz profile on the line -/

section Profile

/-- The weight `(1 + τ²)^{-s/2}` is integrable for `s > 1`. -/
theorem lineSob_integrable_weight {s : ℝ} (hs : 1 < s) :
    Integrable fun τ : ℝ ↦ ((1 + τ ^ 2) ^ (s / 2))⁻¹ := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := s)
    (by simpa using hs)
  refine h.congr (ae_of_all _ fun τ ↦ ?_)
  simp only [Real.norm_eq_abs, sq_abs]
  rw [neg_div, Real.rpow_neg (by positivity)]

/-- The weight times a phase is integrable for `s > 1`. -/
theorem lineSob_integrable_weight_mul_exp {s : ℝ} (hs : 1 < s) (x : ℝ) :
    Integrable fun τ : ℝ ↦
      ((((1 + τ ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ) * Complex.exp (↑(x * τ) * Complex.I) := by
  refine (lineSob_integrable_weight hs).mono' (by fun_prop) (ae_of_all _ fun τ ↦ ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- The log-line profile of the finite combination `∑_{t ∈ T} c_t R_t` of Riesz vectors at
order `s`: `τ ↦ ∑_t c_t e^{-itτ} (1 + τ²)^{-s/2}`. -/
noncomputable def lineSobProfile (s : ℝ) (T : Finset ℝ) (c : ℝ → ℂ) (τ : ℝ) : ℂ :=
  ∑ t ∈ T, c t * Complex.exp (↑(-t * τ) * Complex.I) * ((((1 + τ ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ)

/-- The angular Fourier transform of the profile is the Bessel-kernel combination
`ξ ↦ ∑_t c_t k_{s/2}(ξ - t)`. -/
theorem lineSobProfile_fourier {s : ℝ} (hs : 1 < s) (T : Finset ℝ) (c : ℝ → ℂ) (ξ : ℝ) :
    ∫ τ, lineSobProfile s T c τ * Complex.exp (↑(ξ * τ) * Complex.I) =
      ∑ t ∈ T, c t * (besselKernel (s / 2) (ξ - t) : ℂ) := by
  have hσ : 1 / 2 < s / 2 := by linarith
  have h1 : (fun τ ↦ lineSobProfile s T c τ * Complex.exp (↑(ξ * τ) * Complex.I)) =
      fun τ ↦ ∑ t ∈ T, c t * (((((1 + τ ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ) *
        Complex.exp (↑((ξ - t) * τ) * Complex.I)) := by
    funext τ
    simp only [lineSobProfile, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have he : Complex.exp (↑((ξ - t) * τ) * Complex.I) =
        Complex.exp (↑(-t * τ) * Complex.I) * Complex.exp (↑(ξ * τ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [he]
    ring
  rw [h1, integral_finsetSum _ fun t _ ↦ (lineSob_integrable_weight_mul_exp hs _).const_mul (c t)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_const_mul, besselKernel_fourier hσ]

end Profile

/-! ## The adelic pieces at width zero and order `s` -/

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
local notation "W(" s ")" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 s

local instance lineSobCanonicalHaar : (ν𝔽).IsHaarMeasure :=
  (existsUnique_canonicalModulatedHaar (G := IdeleClassGroup (𝓞 F) F) (continuousIdeleClassNorm F)
    ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩).exists.choose_spec.1

/-- `logNorm` sends `μ𝔽` to `c • volume` (a copy of the private `lineTwo_log_preserving` of
`Sec4b_LineTwo`). -/
private theorem lineSob_log_preserving :
    MeasurePreserving (logIdeleClassNorm F) μ𝔽 (lineTwoScalar F • volume) := by
  conv_lhs => rw [Measure.isMulLeftInvariant_eq_smul μ𝔽 ν𝔽]
  exact (orbitalJet_logNorm_measurePreserving (F := F)).smul_measure _

/-- Orthogonality of the angular components (a copy of the private
`lineTwo_integral_orthogonal` of `Sec4b_LineTwo`). -/
private theorem lineSob_integral_orthogonal {η θ : PontryaginDual C𝔽} (k : (ideleClassNorm F).ker)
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

/-- A Markushevich basis separates the points of the quotient (a copy of the private
`lineTwo_eq_of_coords` of `Sec4b_LineTwo`). -/
private theorem lineSob_eq_of_coords {J Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (basis : J → Q) (coords : J → StrongDual ℂ Q) (h : IsSpectralMarkushevichBasis basis coords)
    {v w : Q} (heq : ∀ j, coords j v = coords j w) : v = w := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  have hall : ContinuousLinearMap.apply ℂ ℂ v = ContinuousLinearMap.apply ℂ ℂ w := by
    apply ContinuousLinearMap.ext_on h.2.2.2
    rintro _ ⟨j, rfl⟩
    exact heq j
  exact fun ℓ ↦ DFunLike.congr_fun hall ℓ

/-- At width zero the Sobolev density is `(1 + x²)^{s/2}`. -/
theorem lineSob_density (s x : ℝ) : intervalSobolevDensity (-0) 0 s x = (1 + x ^ 2) ^ (s / 2) := by
  change max (Real.exp (2 * -0 * x)) (Real.exp (2 * 0 * x)) * (1 + x ^ 2) ^ (s / 2) = _
  simp

/-- The squared norm in `W` of a vector that is a unimodular function times a profile
of the log norm is `c ∫ |U|² (1 + τ²)^{s/2}`. -/
theorem lineSob_norm_sq (s : ℝ) (w : W(s)) (u : C𝔽 → ℂ) (hu : ∀ y, ‖u y‖ = 1) (U : ℝ → ℂ)
    (hU : Measurable U) (hw : (w : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ u y * U (L y)) :
    ‖w‖ ^ 2 = (lineTwoScalar F : ℝ) * ∫ τ, ‖U τ‖ ^ 2 * (1 + τ ^ 2) ^ (s / 2) := by
  let ρ : C𝔽 → ℝ := fun y ↦ if (false : Bool) = true
    then (intervalSobolevDensity (-0) 0 s (L y))⁻¹ else intervalSobolevDensity (-0) 0 s (L y)
  have hρ : Measurable ρ := by
    simp only [ρ, Bool.false_eq_true, ite_false]
    exact lineTwo_measurable_density 0 s
  have hρpos (y : C𝔽) : 0 < ρ y := by
    simp only [ρ, Bool.false_eq_true, ite_false, lineSob_density]
    positivity
  have h1 := weightedL2_norm_sq_eq μ𝔽 hρ hρpos w
  rw [h1]
  calc
    _ = ∫ y, ‖U (L y)‖ ^ 2 * (1 + L y ^ 2) ^ (s / 2) ∂μ𝔽 := by
      refine integral_congr_ae (hw.mono fun y hy ↦ ?_)
      simp only [ρ, Bool.false_eq_true, ite_false, lineSob_density, hy, norm_mul, hu, one_mul]
    _ = _ := by
      rw [lineTwo_integral_comp_log (fun τ ↦ ‖U τ‖ ^ 2 * (1 + τ ^ 2) ^ (s / 2)) (by fun_prop),
        smul_eq_mul]

/-- `lineSob_norm_sq` stated for an arbitrary strip, with `α = 0`. -/
theorem lineSob_norm_sq' {α s : ℝ} (hα0 : α = 0)
    (w : CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-α) α s) (u : C𝔽 → ℂ)
    (hu : ∀ y, ‖u y‖ = 1) (U : ℝ → ℂ) (hU : Measurable U)
    (hw : (w : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ u y * U (L y)) :
    ‖w‖ ^ 2 = (lineTwoScalar F : ℝ) * ∫ τ, ‖U τ‖ ^ 2 * (1 + τ ^ 2) ^ (s / 2) := by
  subst hα0
  exact lineSob_norm_sq s w u hu U hU hw

/-- The Riesz profile of an order-zero line jet lies in `W` for `s > 1`. -/
theorem lineSobRiesz_memLp {s : ℝ} (hs : 1 < s) (η : PontryaginDual C𝔽) (t : ℝ) :
    MemLp (fun y : C𝔽 ↦ star (spectralZeroJet η 0 t 0 y) * ((((1 + L y ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ))
      2 (intervalSobolevMeasure μ𝔽 (logIdeleClassNorm F) (-0) 0 s false) := by
  have hL := lineTwo_continuous_logNorm (F := F)
  have hw : Continuous fun y : C𝔽 ↦ ((1 + L y ^ 2) ^ (s / 2))⁻¹ :=
    ((continuous_const.add (hL.pow 2)).rpow_const fun y ↦
      Or.inl (show (1 : ℝ) + L y ^ 2 ≠ 0 by positivity)).inv₀
      fun y ↦ (show ((1 : ℝ) + L y ^ 2) ^ (s / 2) ≠ 0 by positivity)
  have hcont : Continuous (fun y : C𝔽 ↦
      star (spectralZeroJet η 0 t 0 y) * ((((1 + L y ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ)) := by
    simp_rw [lineTwo_jet_eq]
    exact Continuous.mul (continuous_star.comp ((continuous_subtype_val.comp η.continuous).mul
      (by fun_prop))) (Complex.continuous_ofReal.comp hw)
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2 ?_
  simp only [intervalSobolevMeasure, Bool.false_eq_true, ite_false, lineSob_density]
  rw [integrable_withDensity_iff (((((lineTwo_measurable_logNorm (F := F)).pow_const 2).const_add
    1).pow_const (s / 2))).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hi := (lineSob_log_preserving (F := F)).integrable_comp_of_integrable
    ((lineSob_integrable_weight hs).smul_measure_nnreal (c := lineTwoScalar F))
  refine hi.congr (ae_of_all _ fun y ↦ ?_)
  have hp : (0 : ℝ) < (1 + L y ^ 2) ^ (s / 2) := by positivity
  simp only [Function.comp_apply, lineTwo_jet_eq, norm_mul, norm_star, Circle.norm_coe,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hp.le), ENNReal.toReal_ofReal hp.le]
  field_simp

/-- The Riesz vector of the order-zero line jet of `η` at `t`, at order `s > 1`. -/
noncomputable def lineSobRiesz {s : ℝ} (hs : 1 < s) (η : PontryaginDual C𝔽) (t : ℝ) : W(s) :=
  (lineSobRiesz_memLp hs η t).toLp _

/-- The Riesz vector is represented by its profile. -/
theorem lineSobRiesz_ae {s : ℝ} (hs : 1 < s) (η : PontryaginDual C𝔽) (t : ℝ) :
    (lineSobRiesz hs η t : C𝔽 → ℂ) =ᵐ[μ𝔽]
      fun y ↦ star (spectralZeroJet η 0 t 0 y) * ((((1 + L y ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ) :=
  (lineTwo_ac 0 s).ae_le (lineSobRiesz_memLp hs η t).coeFn_toLp

/-- The Riesz identity: the inner product with the Riesz vector is the pairing with the jet. -/
theorem lineSobRiesz_inner {s : ℝ} (hs : 1 < s) (η : PontryaginDual C𝔽) (t : ℝ) (y : W(s)) :
    ⟪lineSobRiesz hs η t, y⟫_ℂ = ∫ g, y g * spectralZeroJet η 0 t 0 g ∂μ𝔽 := by
  have hd := lineTwo_measurable_density (F := F) 0 s
  have hρ : Measurable fun g : C𝔽 ↦ ENNReal.ofReal (if (false : Bool) = true then
      (intervalSobolevDensity (-0) 0 s (L g))⁻¹ else intervalSobolevDensity (-0) 0 s (L g)) := by
    simp only [Bool.false_eq_true, ite_false]; exact hd.ennreal_ofReal
  rw [L2.inner_def]
  change ∫ g, ⟪(lineSobRiesz hs η t : C𝔽 → ℂ) g, (y : C𝔽 → ℂ) g⟫_ℂ ∂((μ𝔽).withDensity fun g ↦
    ENNReal.ofReal (if (false : Bool) = true then (intervalSobolevDensity (-0) 0 s (L g))⁻¹
      else intervalSobolevDensity (-0) 0 s (L g))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hρ (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((lineSobRiesz_ae hs η t).mono fun g hg ↦ ?_)
  have hp : (0 : ℝ) < (1 + L g ^ 2) ^ (s / 2) := by positivity
  simp only [Bool.false_eq_true, ite_false, lineSob_density, hg, RCLike.inner_apply,
    Complex.star_def, map_mul, Complex.conj_conj, Complex.conj_ofReal,
    ENNReal.toReal_ofReal hp.le, Complex.real_smul]
  generalize (1 + L g ^ 2) ^ (s / 2) = r at hp ⊢
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp

/-- The Riesz vector at `t` is `conj η` times the profile `e^{-itτ} (1 + τ²)^{-s/2}`. -/
theorem lineSobRiesz_ae_profile {s : ℝ} (hs : 1 < s) (η : PontryaginDual C𝔽) (t : ℝ) :
    (lineSobRiesz hs η t : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ star (η y : ℂ) *
      (Complex.exp (↑(-t * L y) * Complex.I) * ((((1 + L y ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ)) := by
  refine (lineSobRiesz_ae hs η t).mono fun y hy ↦ ?_
  dsimp only at hy ⊢
  rw [hy, lineTwo_jet_eq, star_mul', lineTwo_star_exp, neg_mul, mul_assoc]

/-- The Gram matrix of the Riesz vectors of one character: `⟨R_u, R_t⟩ = c k_σ (u - t)`, written
with the integral that defines the Bessel kernel. -/
theorem lineSobRiesz_inner_self {s : ℝ} (hs : 1 < s) (η : PontryaginDual C𝔽) (u t : ℝ) :
    ⟪lineSobRiesz hs η u, lineSobRiesz hs η t⟫_ℂ =
      (lineTwoScalar F : ℂ) * ∫ τ : ℝ, ((((1 + τ ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ) *
        Complex.exp (↑((u - t) * τ) * Complex.I) := by
  rw [lineSobRiesz_inner, lineTwo_jet_pairing η u _ (fun τ ↦ Complex.exp (↑(-t * τ) * Complex.I) *
    ((((1 + τ ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ)) (by fun_prop) (lineSobRiesz_ae_profile hs η t)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
  dsimp only
  have he : Complex.exp (↑((u - t) * τ) * Complex.I) =
      Complex.exp (↑(-t * τ) * Complex.I) * Complex.exp (↑(u * τ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  ring

/-- Riesz vectors of two characters that differ at a norm-one class are orthogonal. -/
theorem lineSobRiesz_inner_of_ne {s : ℝ} (hs : 1 < s) {η θ : PontryaginDual C𝔽}
    (k : (ideleClassNorm F).ker) (hk : (η k.val : ℂ) ≠ (θ k.val : ℂ)) (u t : ℝ) :
    ⟪lineSobRiesz hs η u, lineSobRiesz hs θ t⟫_ℂ = 0 := by
  rw [lineSobRiesz_inner]
  calc ∫ g, (lineSobRiesz hs θ t : C𝔽 → ℂ) g * spectralZeroJet η 0 u 0 g ∂μ𝔽 =
        ∫ g, star (θ g : ℂ) * (fun τ ↦ Complex.exp (↑(-t * τ) * Complex.I) *
          ((((1 + τ ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ) * Complex.exp (↑(u * τ) * Complex.I)) (L g) *
          (η g : ℂ) ∂μ𝔽 := by
        refine integral_congr_ae ((lineSobRiesz_ae_profile hs θ t).mono fun g hg ↦ ?_)
        dsimp only
        rw [hg, lineTwo_jet_eq]
        ring
    _ = 0 := lineSob_integral_orthogonal k hk.symm (fun τ ↦ Complex.exp (↑(-t * τ) * Complex.I) *
          ((((1 + τ ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ) * Complex.exp (↑(u * τ) * Complex.I))

/-- A finite combination of Riesz vectors of one character is `conj η` times the combination of
their profiles. -/
theorem lineSobRiesz_sum_ae {s : ℝ} (hs : 1 < s) (η : PontryaginDual C𝔽) (T : Finset ℝ)
    (c : ℝ → ℂ) :
    ((∑ t ∈ T, c t • lineSobRiesz hs η t : W(s)) : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ star (η y : ℂ) *
      ∑ t ∈ T, c t * Complex.exp (↑(-t * L y) * Complex.I) *
        ((((1 + L y ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ) := by
  classical
  have hac := lineTwo_ac (F := F) 0 s
  induction T using Finset.induction_on with
  | empty =>
    filter_upwards [hac.ae_le (Lp.coeFn_zero ℂ 2 (intervalSobolevMeasure μ𝔽 L (-0) 0 s))]
      with y hy
    rw [Finset.sum_empty, hy, Finset.sum_empty, mul_zero]
    rfl
  | insert b T hb ih =>
    rw [Finset.sum_insert hb]
    filter_upwards [hac.ae_le (Lp.coeFn_add (c b • lineSobRiesz hs η b)
        (∑ t ∈ T, c t • lineSobRiesz hs η t)),
      hac.ae_le (Lp.coeFn_smul (c b) (lineSobRiesz hs η b)), lineSobRiesz_ae_profile hs η b, ih]
      with y h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Finset.sum_insert hb, smul_eq_mul]
    ring

/-- The pairing of a vector of `W` with an order-zero jet is its coordinate, at width zero and
order `s ≤ 3` (`lineTwo_functional_apply` at every such order). -/
theorem lineSob_functional_apply (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ s) (hs3 : s ≤ 3)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (l : SpectralStripJetIndex χ a 0 s) (Λ : StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hΛ : spectralSobolevDualEmbedding F a hI hs Λ =
      (spectralStripJet_memLp χ hα hs l).toLp
        (spectralZeroJet (χ l.val.1) l.val.2.1 l.val.2.2.1 l.val.2.2.2)) (y : W(s)) :
    Λ ((globalThetaSobolev F a hI hs).mkQ y) =
      ∫ g, y g * spectralZeroJet (χ l.val.1) 0 l.val.2.2.1 0 g ∂μ𝔽 := by
  have h1 : Λ ((globalThetaSobolev F a hI hs).mkQ y) =
      spectralSobolevPairing y (spectralSobolevDualEmbedding F a hI hs Λ) :=
    (spectralSobolevPairing_dual hI hs (Λ.comp (globalThetaSobolev F a hI hs).mkQL) y).2
  obtain ⟨hl0, hl0', -⟩ := spectralStripJet_data_line χ hs3 l
  rw [h1, hΛ, spectralSobolevPairing]
  have hrep : ((spectralStripJet_memLp χ hα hs l).toLp _ : C𝔽 → ℂ) =ᵐ[μ𝔽]
      spectralZeroJet (χ l.val.1) l.val.2.1 l.val.2.2.1 l.val.2.2.2 :=
    (lineTwo_dual_ac (F := F) 0 s).ae_le (spectralStripJet_memLp χ hα hs l).coeFn_toLp
  refine integral_congr_ae (hrep.mono fun g hg ↦ ?_)
  dsimp only
  rw [hg, hl0, hl0']

end Adelic

/-! ## The isometric lift as a limit of finite Riesz projections -/

section Projection

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "W(" s ")" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 s

/-- The Riesz vectors at the zeros of a component are orthogonal to the theta subspace. -/
theorem lineSobRiesz_mem_orthogonal (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ s) (hs1 : 1 < s) (hs3 : s ≤ 3)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (f : SpectralStripJetIndex χ a 0 s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hf : ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (ω : PontryaginDual (ideleClassNorm F).ker) (q : Isolated.spectralLineZeroOrdinates (χ ω) a) :
    lineSobRiesz hs1 (χ ω) q.val ∈ (globalThetaSobolev F a hI hs)ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro θ hθ
  have h1 := lineSob_functional_apply a hα hI hs hs3 χ (lineJetOfSite χ hs1 ω q) _
    (hf (lineJetOfSite χ hs1 ω q)) θ
  have hθ0 : (globalThetaSobolev F a hI hs).mkQ θ = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hθ
  rw [hθ0, map_zero] at h1
  rw [lineSobRiesz_inner]
  exact h1.symm

/-- The quotient map sends the isometric lift back to the basis vector. -/
private theorem lineSob_mkQ_lift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (N : Submodule ℂ E) [N.HasOrthogonalProjection] (v : E ⧸ N) :
    N.mkQ (N.quotientEquivOrthogonal v).val = v := by
  rw [Submodule.mkQ_apply, ← N.quotientEquivOrthogonal_symm_eq_mk _
    (N.quotientEquivOrthogonal v).property]
  exact N.quotientEquivOrthogonal.symm_apply_apply v

/-- The isometric lift `y = S_a x_j` is fixed by the projection onto any closed subspace `K`
of `Θ₀ᗮ` that contains the Riesz vectors at the zeros of the component of `j` and is orthogonal
to the Riesz vectors of the other components: the projection has the coordinates of `y`. -/
theorem lineSob_starProjection_lift (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ s) (hs1 : 1 < s) (hs3 : s ≤ 3)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (x : SpectralStripJetIndex χ a 0 s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (j : SpectralStripJetIndex χ a 0 s) (K : Submodule ℂ W(s)) [K.HasOrthogonalProjection]
    (hKN : K ≤ (globalThetaSobolev F a hI hs)ᗮ)
    (hmem : ∀ q : Isolated.spectralLineZeroOrdinates (χ j.val.1) a,
      lineSobRiesz hs1 (χ j.val.1) q.val ∈ K)
    (horth : ∀ l : SpectralStripJetIndex χ a 0 s, l.val.1 ≠ j.val.1 →
      ∀ v ∈ K, ⟪lineSobRiesz hs1 (χ l.val.1) l.val.2.2.1, v⟫_ℂ = 0) :
    K.starProjection ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val =
      ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val := by
  set N := globalThetaSobolev F a hI hs
  set y := (N.quotientEquivOrthogonal (x j)).val with hy
  set v := K.starProjection y with hv
  have hvK : v ∈ K := K.starProjection_apply_mem y
  have hvN : v ∈ Nᗮ := hKN hvK
  have hmk : N.mkQ y = x j := lineSob_mkQ_lift N (x j)
  have hcoord : ∀ l, f l (N.mkQ v) = f l (x j) := by
    intro l
    rw [lineSob_functional_apply a hα hI hs hs3 χ l (f l) (hb.2 l) v, ← lineSobRiesz_inner hs1]
    by_cases hω : l.val.1 = j.val.1
    · have hz := (spectralStripJet_data_line χ hs3 l).2.2
      rw [hω] at hz
      have hRK : lineSobRiesz hs1 (χ l.val.1) l.val.2.2.1 ∈ K := by
        rw [hω]
        exact hmem ⟨l.val.2.2.1, hz⟩
      rw [hv, ← Submodule.inner_starProjection_left_eq_right,
        (Submodule.starProjection_eq_self_iff).mpr hRK, lineSobRiesz_inner,
        ← lineSob_functional_apply a hα hI hs hs3 χ l (f l) (hb.2 l) y, hmk]
    · have hne : j ≠ l := fun h ↦ hω (by rw [h])
      rw [hb.1.2.1 j l hne]
      exact horth l hω v hvK
  have hq : N.mkQ v = x j := lineSob_eq_of_coords x f hb.1 hcoord
  rw [hy, ← hq, Submodule.mkQ_apply, N.quotientEquivOrthogonal_mk v hvN]

/-- A vector of the span of the Riesz vectors at the nodes `T` is a finite combination of them
with coefficients indexed by the nodes. -/
theorem lineSob_exists_coeffs {s : ℝ} (hs1 : 1 < s) (η : PontryaginDual C𝔽) (T : Finset ℝ)
    {v : W(s)} (hv : v ∈ Submodule.span ℂ (lineSobRiesz hs1 η '' ↑T)) :
    ∃ c : ℝ → ℂ, v = ∑ t ∈ T, c t • lineSobRiesz hs1 η t := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp hv
  exact ⟨l, Finsupp.linearCombination_apply_of_mem_supported ℂ hl⟩

/-- The Gram system of a finite Riesz projection: if the projection of the isometric lift onto
a subspace containing the Riesz vectors at the zeros `T` of the component of `j` is
`∑_{t ∈ T} c_t R_t`, then `∑_t c_t · c k_{s/2}(u - t) = δ_{u γ}` for `u ∈ T`. -/
theorem lineSob_gram_system (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ s) (hs1 : 1 < s) (hs3 : s ≤ 3)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (x : SpectralStripJetIndex χ a 0 s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (j : SpectralStripJetIndex χ a 0 s) (K : Submodule ℂ W(s)) [K.HasOrthogonalProjection]
    (T : Finset ℝ) (hT : ∀ u ∈ T, u ∈ Isolated.spectralLineZeroOrdinates (χ j.val.1) a)
    (hTK : ∀ u ∈ T, lineSobRiesz hs1 (χ j.val.1) u ∈ K) (c : ℝ → ℂ)
    (hc : K.starProjection ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val =
      ∑ t ∈ T, c t • lineSobRiesz hs1 (χ j.val.1) t) :
    ∀ u ∈ T, ∑ t ∈ T, c t * ((lineTwoScalar F : ℂ) * (besselKernel (s / 2) (u - t) : ℂ)) =
      if u = j.val.2.2.1 then 1 else 0 := by
  intro u hu
  set N := globalThetaSobolev F a hI hs
  set y := (N.quotientEquivOrthogonal (x j)).val with hy
  have hσ : 1 / 2 < s / 2 := by linarith
  obtain ⟨hj0, hj0', -⟩ := spectralStripJet_data_line χ hs3 j
  let l := lineJetOfSite χ hs1 j.val.1 ⟨u, hT u hu⟩
  have h1 : ⟪lineSobRiesz hs1 (χ j.val.1) u, K.starProjection y⟫_ℂ = f l (x j) := by
    rw [← Submodule.inner_starProjection_left_eq_right,
      (Submodule.starProjection_eq_self_iff).mpr (hTK u hu), lineSobRiesz_inner,
      ← lineSob_mkQ_lift N (x j)]
    exact (lineSob_functional_apply a hα hI hs hs3 χ l (f l) (hb.2 l) y).symm
  have h2 : ⟪lineSobRiesz hs1 (χ j.val.1) u, K.starProjection y⟫_ℂ =
      ∑ t ∈ T, c t * ((lineTwoScalar F : ℂ) * (besselKernel (s / 2) (u - t) : ℂ)) := by
    rw [hc, inner_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [inner_smul_right, lineSobRiesz_inner_self, besselKernel_fourier hσ]
  rw [← h2, h1]
  split_ifs with hγ
  · have hlj : l = j := Subtype.ext (Prod.ext rfl (Prod.ext hj0.symm (Prod.ext hγ hj0'.symm)))
    rw [hlj, hb.1.1]
  · have hne : j ≠ l := fun h ↦ hγ (by rw [h]; rfl)
    exact hb.1.2.1 j l hne

/-- The isometric lift of the basis vector at a zero `z` of the component `ω`, ordinate `γ`, at
width zero and order `1 < s < 2`, is the limit along the finite sets `S` of zeros of `ω` of the
orthogonal projections onto the spans of the Riesz vectors at `S ∪ {γ}`. Each projection is
`conj (χ ω)` times the profile `lineSobProfile s T c` of the log norm, for nodes `T ∋ γ` and
coefficients `c` that solve the Gram system `∑_t c_t · c k_{s/2}(u - t) = δ_{uγ}` on `T`.
Reconstruction: This replaces `lineTwo_section_profile_core`, whose explicit three-term profile
relies on the locality of the order-two form. Stated for an arbitrary strip, with `α = 0`. -/
theorem lineSob_section_approx (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α) (hs : 0 ≤ s)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a α s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a α s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (j : SpectralStripJetIndex χ a α s) (hα0 : α = 0) (hs1 : 1 < s) (hs2 : s < 2) :
    ∃ v : Finset (Isolated.spectralLineZeroOrdinates (χ j.val.1) a) →
        CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-α) α s,
      Tendsto v atTop (𝓝 ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val) ∧
      ∀ S, ∃ T : Finset ℝ, j.val.2.2.1 ∈ T ∧ ∃ c : ℝ → ℂ,
        (∀ u ∈ T, ∑ t ∈ T, c t * ((lineTwoScalar F : ℂ) * (besselKernel (s / 2) (u - t) : ℂ)) =
          if u = j.val.2.2.1 then 1 else 0) ∧
        (v S : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ star ((χ j.val.1) y : ℂ) * lineSobProfile s T c (L y) := by
  subst hα0
  classical
  have hs3 : s ≤ 3 := by linarith
  obtain ⟨hj0, hj0', hjz⟩ := spectralStripJet_data_line χ hs3 j
  let Z := Isolated.spectralLineZeroOrdinates (χ j.val.1) a
  let p : Z := ⟨j.val.2.2.1, hjz⟩
  let R : ℝ → W(s) := lineSobRiesz hs1 (χ j.val.1)
  let nodes : Finset Z → Finset ℝ := fun S ↦ (insert p S).map (Function.Embedding.subtype _)
  have hnodes (S : Finset Z) {u : ℝ} (hu : u ∈ nodes S) : ∃ q : Z, q.val = u := by
    obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp hu
    exact ⟨q, rfl⟩
  let V : Finset Z → Submodule ℂ W(s) := fun S ↦ Submodule.span ℂ (R '' ↑(nodes S))
  have (S : Finset Z) : FiniteDimensional ℂ (V S) :=
    Module.Finite.span_of_finite ℂ ((nodes S).finite_toSet.image _)
  have (S : Finset Z) : CompleteSpace (V S) := FiniteDimensional.completeSpace ℂ (V S)
  let N := globalThetaSobolev F a hI hs
  let y := (N.quotientEquivOrthogonal (x j)).val
  have hmono : Monotone V := by
    intro S S' h
    refine Submodule.span_mono (Set.image_mono ?_)
    intro u hu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hu
    exact Finset.mem_map.mpr ⟨q, Finset.insert_subset_insert p h hq, rfl⟩
  have hRN (u : ℝ) (hu : ∃ q : Z, q.val = u) : R u ∈ Nᗮ := by
    obtain ⟨q, rfl⟩ := hu
    exact lineSobRiesz_mem_orthogonal a hα hI hs hs1 hs3 χ f hb.2 j.val.1 q
  refine ⟨fun S ↦ (V S).starProjection y, ?_, fun S ↦ ?_⟩
  · have ht := Submodule.starProjection_tendsto_closure_iSup V hmono y
    let K := (⨆ S, V S).topologicalClosure
    have hKN : K ≤ Nᗮ := Submodule.topologicalClosure_minimal _
      (iSup_le fun S ↦ Submodule.span_le.mpr (by
        rintro _ ⟨u, hu, rfl⟩
        exact hRN u (hnodes S hu))) (Submodule.isClosed_orthogonal N)
    have hmem (q : Z) : R q.val ∈ K := by
      refine (⨆ S, V S).le_topologicalClosure (le_iSup V {q} (Submodule.subset_span ?_))
      exact ⟨q.val, Finset.mem_map.mpr ⟨q, Finset.mem_insert_of_mem (Finset.mem_singleton_self q),
        rfl⟩, rfl⟩
    have horth (l : SpectralStripJetIndex χ a 0 s) (hω : l.val.1 ≠ j.val.1) (v : W(s))
        (hv : v ∈ K) : ⟪lineSobRiesz hs1 (χ l.val.1) l.val.2.2.1, v⟫_ℂ = 0 := by
      obtain ⟨k, hk⟩ : ∃ k : (ideleClassNorm F).ker, l.val.1 k ≠ j.val.1 k := by
        by_contra! h
        exact hω (ContinuousMonoidHom.ext fun k ↦ h k)
      have hk' : ((χ l.val.1) k.val : ℂ) ≠ ((χ j.val.1) k.val : ℂ) := by
        rw [show (χ l.val.1) k.val = l.val.1 k from DFunLike.congr_fun (hχ l.val.1) k,
          show (χ j.val.1) k.val = j.val.1 k from DFunLike.congr_fun (hχ j.val.1) k]
        exact fun h ↦ hk (Circle.ext h)
      have hle : K ≤ (ℂ ∙ lineSobRiesz hs1 (χ l.val.1) l.val.2.2.1)ᗮ :=
        Submodule.topologicalClosure_minimal _ (iSup_le fun S ↦ Submodule.span_le.mpr (by
          rintro _ ⟨u, -, rfl⟩
          exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
            (lineSobRiesz_inner_of_ne hs1 k hk' _ _))) (Submodule.isClosed_orthogonal _)
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hv)
    have hfix := lineSob_starProjection_lift a hα hI hs hs1 hs3 χ x f hb j K hKN hmem horth
    rwa [hfix] at ht
  · have hγ : j.val.2.2.1 ∈ nodes S := Finset.mem_map.mpr ⟨p, Finset.mem_insert_self p S, rfl⟩
    obtain ⟨c, hc⟩ := lineSob_exists_coeffs hs1 (χ j.val.1) (nodes S)
      ((V S).starProjection_apply_mem y)
    refine ⟨nodes S, hγ, c, ?_, ?_⟩
    · refine lineSob_gram_system a hα hI hs hs1 hs3 χ x f hb j (V S) (nodes S)
        (fun u hu ↦ ?_) (fun u hu ↦ Submodule.subset_span ⟨u, hu, rfl⟩) c hc
      obtain ⟨q, rfl⟩ := hnodes S hu
      exact q.property
    · change ((V S).starProjection y : C𝔽 → ℂ) =ᵐ[μ𝔽] _
      rw [hc]
      exact lineSobRiesz_sum_ae hs1 (χ j.val.1) (nodes S) c

end Projection

/-! ## Bounds on the profiles and on the row factor -/

section RowFactor

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F

/-- The Mellin transform of the test on the line is bounded by the integral of `|φ|`. -/
theorem lineMellin_norm_le (ψ : PontryaginDual C𝔽) (φ : BruhatCompactSupport C𝔽) (u : ℝ) :
    ‖lineMellin ψ φ u‖ ≤ ∫ g, ‖φ.val g‖ ∂μ𝔽 := by
  unfold lineMellin
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
    (ae_of_all _ fun g ↦ ?_)))
  simp only [norm_mul, lineTwo_twist_line, Circle.norm_coe, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The Bessel kernel at the origin is nonnegative: it is the integral of `(1 + τ²)^{-σ}`. -/
theorem besselKernel_zero_nonneg (σ : ℝ) : 0 ≤ besselKernel σ 0 := by
  unfold besselKernel
  refine integral_nonneg fun τ ↦ ?_
  simp only [zero_mul, Real.cos_zero, mul_one]
  positivity

/-- The weight of the profile, `(1 + τ²)^{-s/2}`, lies in `(0, 1]` for `0 ≤ s`. -/
private theorem lineSob_weight_le_one {s : ℝ} (hs : 0 ≤ s) (τ : ℝ) :
    ((1 + τ ^ 2) ^ (s / 2))⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_rpow (by nlinarith [sq_nonneg τ]) (by linarith))

/-- The profile weight is continuous. -/
private theorem lineSob_weight_continuous (s : ℝ) :
    Continuous fun τ : ℝ ↦ ((1 + τ ^ 2) ^ (s / 2))⁻¹ := by
  have h : Continuous fun τ : ℝ ↦ (1 + τ ^ 2) ^ (s / 2) :=
    (continuous_const.add (continuous_pow 2)).rpow_const fun τ ↦
      Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg τ)).ne'
  exact h.inv₀ fun τ ↦ (Real.rpow_pos_of_pos (by positivity) _).ne'

/-- The profile of a finite combination of Riesz vectors is continuous. -/
theorem lineSobProfile_continuous (s : ℝ) (T : Finset ℝ) (c : ℝ → ℂ) :
    Continuous (lineSobProfile s T c) := by
  have hw := Complex.continuous_ofReal.comp (lineSob_weight_continuous s)
  unfold lineSobProfile
  refine continuous_finsetSum _ fun t _ ↦ ?_
  exact (continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))).mul hw

/-- Each term of the profile is bounded by `‖c_t‖ (1 + τ²)^{-s/2}`. -/
private theorem lineSob_term_norm (s t τ : ℝ) (c : ℂ) :
    ‖c * Complex.exp (↑(-t * τ) * Complex.I) * ((((1 + τ ^ 2) ^ (s / 2))⁻¹ : ℝ) : ℂ)‖ =
      ‖c‖ * ((1 + τ ^ 2) ^ (s / 2))⁻¹ := by
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- The profile of a finite combination of Riesz vectors is integrable for `1 < s`. -/
theorem lineSobProfile_integrable {s : ℝ} (hs : 1 < s) (T : Finset ℝ) (c : ℝ → ℂ) :
    Integrable (lineSobProfile s T c) := by
  have hw := Complex.continuous_ofReal.comp (lineSob_weight_continuous s)
  unfold lineSobProfile
  refine integrable_finsetSum T fun t _ ↦ ?_
  refine ((lineSob_integrable_weight hs).const_mul ‖c t‖).mono'
    ((continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))).mul hw).aestronglyMeasurable
    (ae_of_all _ fun τ ↦ (lineSob_term_norm s t τ (c t)).le)

/-- The profile of a finite combination of Riesz vectors is bounded by `∑ ‖c_t‖`. -/
theorem lineSobProfile_norm_le {s : ℝ} (hs : 0 ≤ s) (T : Finset ℝ) (c : ℝ → ℂ) (τ : ℝ) :
    ‖lineSobProfile s T c τ‖ ≤ ∑ t ∈ T, ‖c t‖ := by
  unfold lineSobProfile
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  rw [lineSob_term_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) (lineSob_weight_le_one hs τ)

/-- At width zero and order `1 < s ≤ 3`, the functional of a retained jet, pulled back to `W`,
has squared norm at most `c k_{s/2}(0)`: it is the inner product with a Riesz vector, whose
squared norm is the diagonal of the Gram matrix. -/
theorem lineSob_functional_norm_sq_le (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ s) (hs1 : 1 < s) (hs3 : s ≤ 3)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (j : SpectralStripJetIndex χ a 0 s) (Λ : StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hΛ : spectralSobolevDualEmbedding F a hI hs Λ =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2)) :
    ‖Λ.comp (globalThetaSobolev F a hI hs).mkQL‖ ^ 2 ≤
      (lineTwoScalar F : ℝ) * besselKernel (s / 2) 0 := by
  set R := lineSobRiesz hs1 (χ j.val.1) j.val.2.2.1
  have hle : ‖Λ.comp (globalThetaSobolev F a hI hs).mkQL‖ ≤ ‖R‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    change ‖Λ ((globalThetaSobolev F a hI hs).mkQ y)‖ ≤ ‖R‖ * ‖y‖
    rw [lineSob_functional_apply a hα hI hs hs3 χ j Λ hΛ y, ← lineSobRiesz_inner hs1]
    exact norm_inner_le_norm R y
  have hR : ‖R‖ ^ 2 = (lineTwoScalar F : ℝ) * besselKernel (s / 2) 0 := by
    rw [@norm_sq_eq_re_inner ℂ, lineSobRiesz_inner_self,
      besselKernel_fourier (by linarith) (j.val.2.2.1 - j.val.2.2.1), sub_self]
    simp
  calc ‖Λ.comp (globalThetaSobolev F a hI hs).mkQL‖ ^ 2 ≤ ‖R‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = _ := hR

/-- `lineSob_functional_norm_sq_le` stated for an arbitrary strip, with `α = 0`. -/
theorem lineSob_functional_norm_sq_le' (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α)
    (hs : 0 ≤ s) (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (j : SpectralStripJetIndex χ a α s)
    (Λ : StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hΛ : spectralSobolevDualEmbedding F a hI hs Λ =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (hα0 : α = 0) (hs1 : 1 < s) (hs3 : s ≤ 3) :
    ‖Λ.comp (globalThetaSobolev F a hI hs).mkQL‖ ^ 2 ≤
      (lineTwoScalar F : ℝ) * besselKernel (s / 2) 0 := by
  subst hα0
  exact lineSob_functional_norm_sq_le a hα hI hs hs1 hs3 χ j Λ hΛ

end RowFactor

end RiemannMasullo
