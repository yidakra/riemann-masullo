module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.AbelLimit
public import RiemannMasullo.ForMathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# A sharp energy bound for hat multipliers on the line

The hat with centre `γ` and nodes `tm ≤ γ ≤ tp` is the combination of three two-sided
exponentials `e^{-|ξ - t|}` that equals `1` at `γ`, `sinh (tp - ξ) / sinh (tp - γ)` between `γ`
and `tp`, and `0` beyond `tp`, with the mirror image on the left; a node equal to `γ` means
that there is no neighbour on that side, and the hat is then `e^{-|ξ - γ|}` on that side.

The main result `lineHatEnergy` says: if the angular Fourier transform of `V` is
`(M ξ - M γ) · hat ξ`, then `∫ |V|² (1 + τ²) ≤ (2π)⁻¹ ∫ |M'|² e^{-2|ξ - γ|}`, with the sharp
constant. On each side of `γ` the energy `∫ |F|² + |F'|²` of `F = ψ h` with `h'' = h` is
`∫ |ψ'|² h²` plus the boundary term `[|ψ|² h h']`, and `0 ≤ h ≤ e^{-|ξ - γ|}`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology FourierTransform ENNReal

namespace RiemannMasullo

/-! ## Plancherel in the angular convention -/

/-- In weighted `L²`, the squared norm is the integral of the squared modulus against
the density. -/
theorem weightedL2_norm_sq_eq {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {ρ : X → ℝ} (hρ : Measurable ρ) (hpos : ∀ x, 0 < ρ x)
    (f : Lp ℂ 2 (ν.withDensity fun x ↦ ENNReal.ofReal (ρ x))) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 * ρ x ∂ν := by
  have hdens : Measurable (fun x ↦ ENNReal.ofReal (ρ x)) := hρ.ennreal_ofReal
  have hflt : ∀ᵐ x ∂ν, ENNReal.ofReal (ρ x) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hsq : ‖f‖ = Real.sqrt (∫ x, ‖f x‖ ^ 2 * ρ x ∂ν) := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (x := f)]
    refine congrArg Real.sqrt ?_
    rw [L2.inner_def (f := f) (g := f), ← integral_re (L2.integrable_inner f f)]
    simp_rw [inner_self_eq_norm_sq]
    rw [integral_withDensity_eq_integral_toReal_smul hdens hflt]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hpos x).le, mul_comm]
  rw [hsq, Real.sq_sqrt (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hpos x).le)]

/-- For a square-integrable function the integral of the squared norm is the square of the
real `L²` seminorm. -/
theorem integral_norm_sq_eq_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ∫ a, ‖f a‖ ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  have hnn : 0 ≤ ∫ a, ‖f a‖ ^ ((2 : ENNReal).toReal) ∂μ := integral_nonneg fun _ ↦ by positivity
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast,
    ← Real.rpow_mul hnn]
  simp only [ENNReal.toReal_ofNat, Nat.cast_ofNat]
  rw [inv_mul_cancel₀ two_ne_zero, Real.rpow_one]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  simp only
  exact_mod_cast Real.rpow_natCast ‖f a‖ 2

/-- Plancherel in the angular convention `ĝ ξ = ∫ g τ e^{iξτ} dτ`: `∫ |ĝ|² = 2π ∫ |g|²`,
converted from Mathlib's `𝓕` (`e^{-2πi x w}`) and `memLp_two_fourier_and_eLpNorm_eq`. -/
theorem plancherel_angular {g : ℝ → ℂ} (hg₁ : Integrable g) (hg₂ : MemLp g 2) :
    MemLp (fun ξ : ℝ ↦ ∫ τ, g τ * Complex.exp (↑(ξ * τ) * Complex.I)) 2 ∧
    ∫ ξ : ℝ, ‖∫ τ, g τ * Complex.exp (↑(ξ * τ) * Complex.I)‖ ^ 2 =
      2 * Real.pi * ∫ τ, ‖g τ‖ ^ 2 := by
  obtain ⟨hF, hFn⟩ := memLp_two_fourier_and_eLpNorm_eq hg₁ hg₂
  let k : ℝ := -(2 * Real.pi)⁻¹
  have hk : k ≠ 0 := by simp [k, Real.pi_ne_zero]
  have hpt (ξ : ℝ) : ∫ τ, g τ * Complex.exp (↑(ξ * τ) * Complex.I) = 𝓕 g (k * ξ) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]
    congr 3
    simp only [k]
    field_simp
  simp_rw [hpt]
  have hmp : MeasurePreserving (fun ξ : ℝ ↦ k * ξ) (ENNReal.ofReal |k| • volume) volume := by
    refine ⟨measurable_const_mul k, ?_⟩
    rw [Measure.map_smul, Real.map_volume_mul_left hk, smul_smul,
      ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr hk),
      ENNReal.ofReal_one, one_smul]
    exact (measurable_const_mul k).aemeasurable
  refine ⟨?_, ?_⟩
  · have h := (hF.comp_measurePreserving hmp).smul_measure (c := (ENNReal.ofReal |k|)⁻¹)
      (ENNReal.inv_ne_top.mpr (by simpa using hk))
    rwa [smul_smul, ENNReal.inv_mul_cancel (by simpa using hk) ENNReal.ofReal_ne_top,
      one_smul] at h
  · have hc : ∫ ξ : ℝ, ‖𝓕 g (k * ξ)‖ ^ 2 = |k⁻¹| * ∫ x, ‖𝓕 g x‖ ^ 2 := by
      have := Measure.integral_comp_mul_left (fun x ↦ ‖𝓕 g x‖ ^ 2) k
      simpa [smul_eq_mul] using this
    rw [hc, integral_norm_sq_eq_eLpNorm hF, hFn, ← integral_norm_sq_eq_eLpNorm hg₂]
    congr 1
    simp only [k, inv_neg, abs_neg, inv_inv]
    rw [abs_of_pos (by positivity)]

/-- Fourier inversion in the angular convention: `∫ ĝ ξ e^{-iξτ} dξ = 2π g τ`. -/
theorem fourierInv_angular {g : ℝ → ℂ} (hg : Integrable g) (hgc : Continuous g)
    (hĝ : Integrable (fun ξ : ℝ ↦ ∫ τ, g τ * Complex.exp (↑(ξ * τ) * Complex.I))) (τ : ℝ) :
    ∫ ξ : ℝ, (∫ σ, g σ * Complex.exp (↑(ξ * σ) * Complex.I)) *
      Complex.exp (↑(-(ξ * τ)) * Complex.I) = 2 * Real.pi * g τ := by
  let k : ℝ := -(2 * Real.pi)⁻¹
  have hk : k ≠ 0 := by simp [k, Real.pi_ne_zero]
  have hpt (ξ : ℝ) : ∫ σ, g σ * Complex.exp (↑(ξ * σ) * Complex.I) = 𝓕 g (k * ξ) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]
    congr 3
    simp only [k]
    field_simp
  simp_rw [hpt] at hĝ ⊢
  have hF : Integrable (𝓕 g) := by
    have h := (integrable_comp_mul_left_iff (fun x ↦ 𝓕 g x) hk).mp hĝ
    exact h
  have hinv := hg.fourierInv_fourier_eq hF hgc.continuousAt (v := τ)
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  have hc := Measure.integral_comp_mul_left
    (fun x ↦ 𝓕 g x * Complex.exp (↑(-((x / k) * τ)) * Complex.I)) k
  have hsimp : (fun ξ : ℝ ↦ 𝓕 g (k * ξ) * Complex.exp (↑(-((k * ξ / k) * τ)) * Complex.I)) =
      fun ξ ↦ 𝓕 g (k * ξ) * Complex.exp (↑(-(ξ * τ)) * Complex.I) := by
    funext ξ
    rw [mul_div_cancel_left₀ _ hk]
  rw [hsimp] at hc
  rw [hc, ← hinv]
  have habs : |k⁻¹| = 2 * Real.pi := by
    simp only [k, inv_neg, abs_neg, inv_inv]
    exact abs_of_pos (by positivity)
  have hint : ∫ y, 𝓕 g y * Complex.exp (↑(-((y / k) * τ)) * Complex.I) =
      ∫ v, Complex.exp (↑(-2 * Real.pi * v * -τ) * Complex.I) • 𝓕 g v := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hx : (-((x / k) * τ) : ℝ) = -2 * Real.pi * x * -τ := by
      simp only [k]
      field_simp
    simp only [smul_eq_mul]
    rw [hx, mul_comm]
  rw [habs, hint, Complex.real_smul]
  push_cast
  ring

/-- Plancherel for the reversed transform `f ↦ ∫ f ξ e^{-iξτ} dξ`. -/
theorem plancherel_angular_neg {g : ℝ → ℂ} (hg₁ : Integrable g) (hg₂ : MemLp g 2) :
    MemLp (fun τ : ℝ ↦ ∫ ξ, g ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I)) 2 ∧
    ∫ τ : ℝ, ‖∫ ξ, g ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I)‖ ^ 2 =
      2 * Real.pi * ∫ ξ, ‖g ξ‖ ^ 2 := by
  have hrefl (τ : ℝ) : ∫ ξ, g ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I) =
      ∫ ξ, g (-ξ) * Complex.exp (↑(τ * ξ) * Complex.I) := by
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    congr 3
    ring_nf
  have h := plancherel_angular (g := fun ξ ↦ g (-ξ)) hg₁.comp_neg
    (hg₂.comp_measurePreserving (Measure.measurePreserving_neg volume))
  simp_rw [hrefl]
  refine ⟨h.1, h.2.trans ?_⟩
  congr 1
  exact integral_neg_eq_self (fun ξ ↦ ‖g ξ‖ ^ 2) volume

/-- The weighted Plancherel identity in the angular convention. If `G₁` is the derivative of
`Ŵ` in the sense that `∫ G₁ ξ e^{-iξτ} dξ = iτ ∫ Ŵ ξ e^{-iξτ} dξ`, then
`∫ |W|² (1 + τ²) = (2π)⁻¹ (∫ |Ŵ|² + ∫ |G₁|²)`. -/
theorem weighted_plancherel {W G₁ : ℝ → ℂ} (hWc : Continuous W) (hWi : Integrable W)
    (hGi : Integrable (fun ξ : ℝ ↦ ∫ τ, W τ * Complex.exp (↑(ξ * τ) * Complex.I)))
    (hG2 : MemLp (fun ξ : ℝ ↦ ∫ τ, W τ * Complex.exp (↑(ξ * τ) * Complex.I)) 2)
    (hG₁i : Integrable G₁) (hG₁2 : MemLp G₁ 2)
    (hibp : ∀ τ : ℝ, ∫ ξ, G₁ ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I) =
      ((τ : ℂ) * Complex.I) * ∫ ξ, (∫ σ, W σ * Complex.exp (↑(ξ * σ) * Complex.I)) *
        Complex.exp (↑(-(ξ * τ)) * Complex.I)) :
    Integrable (fun τ : ℝ ↦ ‖W τ‖ ^ 2 * (1 + τ ^ 2)) ∧
    ∫ τ : ℝ, ‖W τ‖ ^ 2 * (1 + τ ^ 2) = (2 * Real.pi)⁻¹ *
      ((∫ ξ : ℝ, ‖∫ τ, W τ * Complex.exp (↑(ξ * τ) * Complex.I)‖ ^ 2) + ∫ ξ, ‖G₁ ξ‖ ^ 2) := by
  set G := fun ξ : ℝ ↦ ∫ τ, W τ * Complex.exp (↑(ξ * τ) * Complex.I) with hGdef
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hinv := fourierInv_angular hWi hWc hGi
  obtain ⟨hR0m, hR0⟩ := plancherel_angular_neg hGi hG2
  obtain ⟨hR1m, hR1⟩ := plancherel_angular_neg hG₁i hG₁2
  have hW (τ : ℝ) : ‖W τ‖ ^ 2 = (2 * Real.pi)⁻¹ ^ 2 *
      ‖∫ ξ, G ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I)‖ ^ 2 := by
    rw [hinv τ, norm_mul, mul_pow, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    field_simp
  have hτW (τ : ℝ) : ‖W τ‖ ^ 2 * τ ^ 2 = (2 * Real.pi)⁻¹ ^ 2 *
      ‖∫ ξ, G₁ ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I)‖ ^ 2 := by
    rw [hibp τ, hinv τ, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
    field_simp
    rw [sq_abs]
  have hi0 : Integrable (fun τ : ℝ ↦ ‖W τ‖ ^ 2) := by
    simp_rw [hW]
    exact (hR0m.integrable_norm_pow two_ne_zero).const_mul _
  have hi1 : Integrable (fun τ : ℝ ↦ ‖W τ‖ ^ 2 * τ ^ 2) := by
    simp_rw [hτW]
    exact (hR1m.integrable_norm_pow two_ne_zero).const_mul _
  have hsplit : (fun τ : ℝ ↦ ‖W τ‖ ^ 2 * (1 + τ ^ 2)) =
      fun τ ↦ ‖W τ‖ ^ 2 + ‖W τ‖ ^ 2 * τ ^ 2 := by
    funext τ
    ring
  refine ⟨hsplit ▸ hi0.add hi1, ?_⟩
  rw [hsplit, integral_add hi0 hi1]
  simp_rw [hτW]
  simp_rw [hW]
  rw [integral_const_mul, integral_const_mul, hR0, hR1]
  field_simp
  rfl

/-! ## The hat -/

/-- Weight of one gap in the inverse exponential Gram column. A missing neighbour has gap `0`
and weight `1 / 0 = 0`. -/
def gapWeight (d : ℝ) : ℝ := 1 / (Real.exp (2 * d) - 1)

/-- The hat: the three-term exponential combination with nodes `tm ≤ γ ≤ tp`. -/
def hatFn (γ tm tp ξ : ℝ) : ℝ :=
  (1 + gapWeight (γ - tm) + gapWeight (tp - γ)) * Real.exp (-|ξ - γ|)
    - gapWeight (γ - tm) * Real.exp (γ - tm) * Real.exp (-|ξ - tm|)
    - gapWeight (tp - γ) * Real.exp (tp - γ) * Real.exp (-|ξ - tp|)

/-- The hat is `1` at its centre. -/
theorem hatFn_self {γ tm tp : ℝ} (hm : tm ≤ γ) (hp : γ ≤ tp) : hatFn γ tm tp γ = 1 := by
  unfold hatFn
  have h1 : |γ - tm| = γ - tm := abs_of_nonneg (sub_nonneg.mpr hm)
  have h2 : |γ - tp| = tp - γ := by rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr hp)
  have e1 : Real.exp (γ - tm) * Real.exp (-(γ - tm)) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp (tp - γ) * Real.exp (-(tp - γ)) = 1 := by rw [← Real.exp_add]; simp
  rw [sub_self, abs_zero, neg_zero, Real.exp_zero, h1, h2, mul_assoc (gapWeight (γ - tm)), e1,
    mul_assoc (gapWeight (tp - γ)), e2]
  ring

/-- The log-line profile whose angular Fourier transform is the hat divided by `c`: `κ` times
three Riesz profiles `e^{-itτ} / (1 + τ²)`, with `κ = (c π)⁻¹`. -/
def hatProfile (c γ tm tp τ : ℝ) : ℂ :=
  (((c * Real.pi)⁻¹ : ℝ) : ℂ) *
    ((((1 + gapWeight (γ - tm) + gapWeight (tp - γ)) : ℝ) : ℂ) *
        Complex.exp (↑(-γ * τ) * Complex.I)
      - ((gapWeight (γ - tm) * Real.exp (γ - tm) : ℝ) : ℂ) * Complex.exp (↑(-tm * τ) * Complex.I)
      - ((gapWeight (tp - γ) * Real.exp (tp - γ) : ℝ) : ℂ) * Complex.exp (↑(-tp * τ) * Complex.I)) *
    (((1 + τ ^ 2)⁻¹ : ℝ) : ℂ)

/-- One Riesz profile against a character is integrable. -/
theorem integrable_term (t ξ : ℝ) : Integrable (fun τ : ℝ ↦ Complex.exp (↑(-t * τ) * Complex.I) *
    (((1 + τ ^ 2)⁻¹ : ℝ) : ℂ) * Complex.exp (↑(ξ * τ) * Complex.I)) := by
  refine (integrable_inv_one_add_sq).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun τ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp

/-- The angular Fourier transform of one Riesz profile is `π e^{-|ξ - t|}`. -/
theorem integral_term (t ξ : ℝ) : ∫ τ : ℝ, Complex.exp (↑(-t * τ) * Complex.I) *
    (((1 + τ ^ 2)⁻¹ : ℝ) : ℂ) * Complex.exp (↑(ξ * τ) * Complex.I) =
      ((Real.pi * Real.exp (-|ξ - t|) : ℝ) : ℂ) := by
  rw [← integral_cexp_mul_inv_one_add_sq (ξ - t)]
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
  dsimp only
  rw [mul_right_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The angular Fourier transform of the profile is the hat divided by `c`. -/
theorem fourier_hatProfile {c : ℝ} (_hc : c ≠ 0) (γ tm tp ξ : ℝ) :
    ∫ τ, hatProfile c γ tm tp τ * Complex.exp (↑(ξ * τ) * Complex.I) =
      ((hatFn γ tm tp ξ / c : ℝ) : ℂ) := by
  let T (t : ℝ) (τ : ℝ) : ℂ := Complex.exp (↑(-t * τ) * Complex.I) *
    (((1 + τ ^ 2)⁻¹ : ℝ) : ℂ) * Complex.exp (↑(ξ * τ) * Complex.I)
  set κ : ℂ := (((c * Real.pi)⁻¹ : ℝ) : ℂ)
  set A : ℂ := (((1 + gapWeight (γ - tm) + gapWeight (tp - γ)) : ℝ) : ℂ)
  set B : ℂ := ((gapWeight (γ - tm) * Real.exp (γ - tm) : ℝ) : ℂ)
  set C : ℂ := ((gapWeight (tp - γ) * Real.exp (tp - γ) : ℝ) : ℂ)
  have hfun : (fun τ ↦ hatProfile c γ tm tp τ * Complex.exp (↑(ξ * τ) * Complex.I)) =
      fun τ ↦ (κ * A) * T γ τ - (κ * B) * T tm τ - (κ * C) * T tp τ := by
    funext τ
    simp only [hatProfile, T, κ, A, B, C]
    ring
  have hT (t : ℝ) : Integrable (T t) := integrable_term t ξ
  have hTv (t : ℝ) : ∫ τ, T t τ = ((Real.pi * Real.exp (-|ξ - t|) : ℝ) : ℂ) := integral_term t ξ
  have e1 : ∫ τ, κ * A * T γ τ - κ * B * T tm τ - κ * C * T tp τ =
      (∫ τ, κ * A * T γ τ - κ * B * T tm τ) - ∫ τ, κ * C * T tp τ :=
    integral_sub (by exact ((hT γ).const_mul _).sub ((hT tm).const_mul _)) ((hT tp).const_mul _)
  have e2 : ∫ τ, κ * A * T γ τ - κ * B * T tm τ =
      (∫ τ, κ * A * T γ τ) - ∫ τ, κ * B * T tm τ :=
    integral_sub ((hT γ).const_mul _) ((hT tm).const_mul _)
  rw [hfun, e1, e2, integral_const_mul, integral_const_mul, integral_const_mul, hTv, hTv, hTv]
  simp only [κ, A, B, C, hatFn]
  push_cast
  field_simp

/-! ## The two sides of the hat -/

private theorem gapWeight_zero : gapWeight 0 = 0 := by simp [gapWeight]

private theorem gapWeight_nonneg {d : ℝ} (hd : 0 ≤ d) : 0 ≤ gapWeight d := by
  unfold gapWeight
  have : 1 ≤ Real.exp (2 * d) := Real.one_le_exp (by linarith)
  exact div_nonneg zero_le_one (by linarith)

private theorem gapWeight_mul {d : ℝ} (hd : 0 < d) :
    gapWeight d * (Real.exp (2 * d) - 1) = 1 := by
  unfold gapWeight
  have : 1 < Real.exp (2 * d) := Real.one_lt_exp_iff.mpr (by linarith)
  exact one_div_mul_cancel (sub_pos.mpr this).ne'

/-- One side of the hat in the distance `x ≥ 0` to the centre, for a gap `d` (`d = 0`: no
neighbour). -/
private def sideHat (d x : ℝ) : ℝ :=
  (1 + gapWeight d) * Real.exp (-x) - gapWeight d * Real.exp d * Real.exp (-|x - d|)

/-- The derivative of `sideHat d` away from `d`. -/
private def sideHatDeriv (d x : ℝ) : ℝ :=
  -(1 + gapWeight d) * Real.exp (-x) +
    gapWeight d * Real.exp d * (SignType.sign (x - d) : ℝ) * Real.exp (-|x - d|)

/-- The smooth function `h` with `h'' = h` that `sideHat` equals on `[0, d]`. -/
private def sideCore (g x : ℝ) : ℝ := (1 + g) * Real.exp (-x) - g * Real.exp x

private def sideCoreDeriv (g x : ℝ) : ℝ := -(1 + g) * Real.exp (-x) - g * Real.exp x

private theorem hasDerivAt_sideCore (g x : ℝ) :
    HasDerivAt (sideCore g) (sideCoreDeriv g x) x := by
  have h1 := ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_mul (1 + g)
  have h2 := (Real.hasDerivAt_exp x).const_mul g
  convert h1.sub h2 using 1
  · funext y
    simp [sideCore, Function.comp]
  · simp only [sideCoreDeriv]
    ring

private theorem hasDerivAt_sideCoreDeriv (g x : ℝ) :
    HasDerivAt (sideCoreDeriv g) (sideCore g x) x := by
  have h1 := ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_mul (-(1 + g))
  have h2 := (Real.hasDerivAt_exp x).const_mul g
  convert h1.sub h2 using 1
  · funext y
    simp [sideCoreDeriv, Function.comp]
  · simp only [sideCore]
    ring

private theorem sideHat_eq {d x : ℝ} (h : x ≤ d ∨ d = 0) :
    sideHat d x = sideCore (gapWeight d) x := by
  rcases h with h | rfl
  · have e : Real.exp d * Real.exp (-(d - x)) = Real.exp x := by
      rw [← Real.exp_add]; congr 1; ring
    unfold sideHat sideCore
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    linear_combination (-gapWeight d) * e
  · simp [sideHat, sideCore, gapWeight_zero]

private theorem sideHat_eq_zero {d x : ℝ} (hd : 0 < d) (hx : d ≤ x) : sideHat d x = 0 := by
  have e : Real.exp d * Real.exp (-(x - d)) = Real.exp (2 * d) * Real.exp (-x) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hg := gapWeight_mul hd
  unfold sideHat
  rw [abs_of_nonneg (sub_nonneg.mpr hx)]
  linear_combination (-gapWeight d) * e - Real.exp (-x) * hg

private theorem sideHatDeriv_eq {d x : ℝ} (h : x < d ∨ d = 0) :
    sideHatDeriv d x = sideCoreDeriv (gapWeight d) x := by
  rcases h with h | rfl
  · have e : Real.exp d * Real.exp (-(d - x)) = Real.exp x := by
      rw [← Real.exp_add]; congr 1; ring
    unfold sideHatDeriv sideCoreDeriv
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h.le), sign_neg (sub_neg.mpr h)]
    simp only [SignType.coe_neg_one]
    linear_combination (-gapWeight d) * e
  · simp [sideHatDeriv, sideCoreDeriv, gapWeight_zero]

private theorem sideHatDeriv_eq_zero {d x : ℝ} (hd : 0 < d) (hx : d < x) :
    sideHatDeriv d x = 0 := by
  have e : Real.exp d * Real.exp (-(x - d)) = Real.exp (2 * d) * Real.exp (-x) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hg := gapWeight_mul hd
  unfold sideHatDeriv
  rw [abs_of_nonneg (sub_nonneg.mpr hx.le), sign_pos (sub_pos.mpr hx)]
  simp only [SignType.coe_one, mul_one]
  linear_combination (gapWeight d) * e + Real.exp (-x) * hg

private theorem sideCore_nonneg {d x : ℝ} (hd : 0 ≤ d) (h : x ≤ d ∨ d = 0) :
    0 ≤ sideCore (gapWeight d) x := by
  rcases hd.eq_or_lt with hd0 | hdpos
  · subst hd0
    simp [sideCore, gapWeight_zero, (Real.exp_pos _).le]
  · have hxd : x ≤ d := h.resolve_right hdpos.ne'
    have hg0 := gapWeight_nonneg hd
    have hgm := gapWeight_mul hdpos
    have h1 : Real.exp x ≤ Real.exp (2 * d) * Real.exp (-x) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have h2 : 1 + gapWeight d = gapWeight d * Real.exp (2 * d) := by linear_combination -hgm
    have : 0 ≤ gapWeight d * (Real.exp (2 * d) * Real.exp (-x) - Real.exp x) :=
      mul_nonneg hg0 (by linarith)
    calc (0 : ℝ) ≤ _ := this
      _ = sideCore (gapWeight d) x := by unfold sideCore; rw [h2]; ring

private theorem sideCore_le {d x : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) :
    sideCore (gapWeight d) x ≤ Real.exp (-x) := by
  have hg0 := gapWeight_nonneg hd
  have h1 : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  have := mul_le_mul_of_nonneg_left h1 hg0
  unfold sideCore
  linarith

private theorem sideCoreDeriv_nonpos {d : ℝ} (hd : 0 ≤ d) (x : ℝ) :
    sideCoreDeriv (gapWeight d) x ≤ 0 := by
  have hg0 := gapWeight_nonneg hd
  have h1 := mul_nonneg hg0 (Real.exp_pos x).le
  have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + gapWeight d) (Real.exp_pos (-x)).le
  unfold sideCoreDeriv
  linarith

/-! ## The energy identity -/

/-- For `F = ψ h` with `h'' = h`, `∫ₐᵇ |F|² + |F'|² = ∫ₐᵇ |ψ'|² h² + [|ψ|² h h']ₐᵇ`. -/
private theorem energy_identity {ψ ψ' : ℝ → ℂ} {h h' : ℝ → ℝ}
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hψ'c : Continuous ψ')
    (hh : ∀ x, HasDerivAt h (h' x) x) (hh' : ∀ x, HasDerivAt h' (h x) x) (a b : ℝ) :
    ∫ x in a..b, (‖ψ x * (h x : ℂ)‖ ^ 2 + ‖ψ' x * (h x : ℂ) + ψ x * (h' x : ℂ)‖ ^ 2) =
      (∫ x in a..b, ‖ψ' x‖ ^ 2 * h x ^ 2) +
        (‖ψ b‖ ^ 2 * h b * h' b - ‖ψ a‖ ^ 2 * h a * h' a) := by
  have hψc : Continuous ψ := continuous_iff_continuousAt.mpr fun x ↦ (hψ x).continuousAt
  have hhc : Continuous h := continuous_iff_continuousAt.mpr fun x ↦ (hh x).continuousAt
  have hh'c : Continuous h' := continuous_iff_continuousAt.mpr fun x ↦ (hh' x).continuousAt
  let D : ℝ → ℝ := fun x ↦
    2 * ((ψ x).re * (ψ' x).re + (ψ x).im * (ψ' x).im) * h x * h' x +
      ‖ψ x‖ ^ 2 * (h' x * h' x + h x * h x)
  have hDd (x : ℝ) : HasDerivAt (fun x ↦ ‖ψ x‖ ^ 2 * h x * h' x) (D x) x := by
    have h1 := ((hψ x).norm_sq.mul (hh x)).mul (hh' x)
    convert h1 using 1
    simp only [D, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, Pi.mul_apply]
    ring
  have hDc : Continuous D := by
    have h1 : Continuous fun x ↦ (ψ x).re := Complex.continuous_re.comp hψc
    have h2 : Continuous fun x ↦ (ψ x).im := Complex.continuous_im.comp hψc
    have h3 : Continuous fun x ↦ (ψ' x).re := Complex.continuous_re.comp hψ'c
    have h4 : Continuous fun x ↦ (ψ' x).im := Complex.continuous_im.comp hψ'c
    fun_prop
  have hpt (x : ℝ) : ‖ψ x * (h x : ℂ)‖ ^ 2 + ‖ψ' x * (h x : ℂ) + ψ x * (h' x : ℂ)‖ ^ 2 =
      ‖ψ' x‖ ^ 2 * h x ^ 2 + D x := by
    simp only [D, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (hDc.intervalIntegrable _ _), intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hDd x) (hDc.intervalIntegrable _ _)]

/-- **One side of the hat.** For `ψ` with `ψ 0 = 0` and `F = ψ · sideHat d`,
`∫₀ᵇ |F|² + |F'|² ≤ ∫₀ᵇ |ψ'|² e^{-2|x|}`. -/
private theorem oneSide_le {d : ℝ} (hd : 0 ≤ d) {ψ ψ' : ℝ → ℂ}
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hψ'c : Continuous ψ') (hψ0 : ψ 0 = 0)
    {b : ℝ} (hb : 0 ≤ b) :
    ∫ x in (0 : ℝ)..b, (‖ψ x * (sideHat d x : ℂ)‖ ^ 2 +
        ‖ψ' x * (sideHat d x : ℂ) + ψ x * (sideHatDeriv d x : ℂ)‖ ^ 2) ≤
      ∫ x in (0 : ℝ)..b, ‖ψ' x‖ ^ 2 * Real.exp (-2 * |x|) := by
  have hEc : Continuous fun x ↦ ‖ψ' x‖ ^ 2 * Real.exp (-2 * |x|) := by fun_prop
  have hcore : ∀ c, 0 ≤ c → (c ≤ d ∨ d = 0) →
      ∫ x in (0 : ℝ)..c, (‖ψ x * (sideHat d x : ℂ)‖ ^ 2 +
        ‖ψ' x * (sideHat d x : ℂ) + ψ x * (sideHatDeriv d x : ℂ)‖ ^ 2) ≤
      ∫ x in (0 : ℝ)..c, ‖ψ' x‖ ^ 2 * Real.exp (-2 * |x|) := by
    intro c hc hcd
    set g := gapWeight d
    have hcont : Continuous (sideCore g) := by unfold sideCore; fun_prop
    rw [intervalIntegral.integral_congr_Ioo_of_le hc (g := fun x ↦
        ‖ψ x * (sideCore g x : ℂ)‖ ^ 2 + ‖ψ' x * (sideCore g x : ℂ) +
          ψ x * (sideCoreDeriv g x : ℂ)‖ ^ 2) (fun x hx ↦ by
        have h1 : x ≤ d ∨ d = 0 := hcd.imp (fun h ↦ hx.2.le.trans h) id
        have h2 : x < d ∨ d = 0 := hcd.imp (fun h ↦ hx.2.trans_le h) id
        simp only [sideHat_eq h1, sideHatDeriv_eq h2, g]),
      energy_identity hψ hψ'c (hasDerivAt_sideCore g) (hasDerivAt_sideCoreDeriv g)]
    have hbd : ‖ψ c‖ ^ 2 * sideCore g c * sideCoreDeriv g c -
        ‖ψ 0‖ ^ 2 * sideCore g 0 * sideCoreDeriv g 0 ≤ 0 := by
      rw [hψ0, norm_zero]
      have := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (sq_nonneg ‖ψ c‖) (sideCore_nonneg hd hcd)) (sideCoreDeriv_nonpos hd c)
      simpa using this
    have hmono : ∫ x in (0 : ℝ)..c, ‖ψ' x‖ ^ 2 * sideCore g x ^ 2 ≤
        ∫ x in (0 : ℝ)..c, ‖ψ' x‖ ^ 2 * Real.exp (-2 * |x|) := by
      refine intervalIntegral.integral_mono_on hc
        (by apply Continuous.intervalIntegrable; fun_prop) (hEc.intervalIntegrable _ _)
        fun x hx ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h0 := sideCore_nonneg hd (hcd.imp (fun h ↦ hx.2.trans h) id)
      have h1 := sideCore_le hd hx.1
      calc sideCore g x ^ 2 ≤ Real.exp (-x) ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ = Real.exp (-2 * |x|) := by
          rw [sq, ← Real.exp_add, abs_of_nonneg hx.1]; congr 1; ring
    linarith
  rcases hd.eq_or_lt with hd0 | hdpos
  · exact hcore b hb (Or.inr hd0.symm)
  rcases le_or_gt b d with hbd | hdb
  · exact hcore b hb (Or.inl hbd)
  -- Beyond the neighbour the integrand vanishes.
  have hcut : ∫ x in (0 : ℝ)..b, (‖ψ x * (sideHat d x : ℂ)‖ ^ 2 +
        ‖ψ' x * (sideHat d x : ℂ) + ψ x * (sideHatDeriv d x : ℂ)‖ ^ 2) =
      ∫ x in (0 : ℝ)..d, (‖ψ x * (sideHat d x : ℂ)‖ ^ 2 +
        ‖ψ' x * (sideHat d x : ℂ) + ψ x * (sideHatDeriv d x : ℂ)‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hd,
      ← Set.inter_eq_right.mpr (Ioc_subset_Ioc_right hdb.le : Ioc 0 d ⊆ Ioc 0 b),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    by_cases hxd : x ≤ d
    · rw [Set.indicator_of_mem (show x ∈ Ioc 0 d from ⟨hx.1, hxd⟩)]
    · push Not at hxd
      rw [Set.indicator_of_notMem (show x ∉ Ioc 0 d from fun h ↦ (not_le.mpr hxd) h.2),
        sideHat_eq_zero hdpos hxd.le,
        sideHatDeriv_eq_zero hdpos hxd]
      simp
  rw [hcut, ← intervalIntegral.integral_add_adjacent_intervals (hEc.intervalIntegrable 0 d)
    (hEc.intervalIntegrable d b)]
  have hnn : 0 ≤ ∫ x in d..b, ‖ψ' x‖ ^ 2 * Real.exp (-2 * |x|) :=
    intervalIntegral.integral_nonneg hdb.le fun x _ ↦ by positivity
  linarith [hcore d hd (Or.inl le_rfl)]

/-! ## The hat in local coordinates -/

/-- The derivative of the hat away from its three nodes. -/
private def hatDeriv (γ tm tp ξ : ℝ) : ℝ :=
  -(1 + gapWeight (γ - tm) + gapWeight (tp - γ)) * (SignType.sign (ξ - γ) : ℝ) *
      Real.exp (-|ξ - γ|)
    + gapWeight (γ - tm) * Real.exp (γ - tm) * (SignType.sign (ξ - tm) : ℝ) *
      Real.exp (-|ξ - tm|)
    + gapWeight (tp - γ) * Real.exp (tp - γ) * (SignType.sign (ξ - tp) : ℝ) *
      Real.exp (-|ξ - tp|)

private theorem hatFn_add {γ tm tp x : ℝ} (hm : tm ≤ γ) (hx : 0 ≤ x) :
    hatFn γ tm tp (γ + x) = sideHat (tp - γ) x := by
  have e1 : |γ + x - γ| = x := by rw [add_sub_cancel_left, abs_of_nonneg hx]
  have e2 : |γ + x - tm| = x + (γ - tm) := by
    rw [show γ + x - tm = x + (γ - tm) by ring]; exact abs_of_nonneg (by linarith)
  have e3 : γ + x - tp = x - (tp - γ) := by ring
  have e4 : Real.exp (γ - tm) * Real.exp (-(x + (γ - tm))) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold hatFn sideHat
  rw [e1, e2, e3]
  linear_combination (-gapWeight (γ - tm)) * e4

private theorem hatFn_sub {γ tm tp x : ℝ} (hp : γ ≤ tp) (hx : 0 ≤ x) :
    hatFn γ tm tp (γ - x) = sideHat (γ - tm) x := by
  have e1 : |γ - x - γ| = x := by
    rw [show γ - x - γ = -x by ring, abs_neg, abs_of_nonneg hx]
  have e2 : |γ - x - tm| = |x - (γ - tm)| := by
    rw [show γ - x - tm = -(x - (γ - tm)) by ring, abs_neg]
  have e3 : |γ - x - tp| = x + (tp - γ) := by
    rw [show γ - x - tp = -(x + (tp - γ)) by ring, abs_neg]; exact abs_of_nonneg (by linarith)
  have e4 : Real.exp (tp - γ) * Real.exp (-(x + (tp - γ))) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold hatFn sideHat
  rw [e1, e2, e3]
  linear_combination (-gapWeight (tp - γ)) * e4

private theorem hatDeriv_add {γ tm tp x : ℝ} (hm : tm ≤ γ) (hx : 0 < x) :
    hatDeriv γ tm tp (γ + x) = sideHatDeriv (tp - γ) x := by
  have s1 : (SignType.sign (γ + x - γ) : ℝ) = 1 := by
    rw [add_sub_cancel_left, sign_pos hx]; simp
  have s2 : (SignType.sign (γ + x - tm) : ℝ) = 1 := by
    rw [sign_pos (by linarith)]; simp
  have e1 : |γ + x - γ| = x := by rw [add_sub_cancel_left, abs_of_nonneg hx.le]
  have e2 : |γ + x - tm| = x + (γ - tm) := by
    rw [show γ + x - tm = x + (γ - tm) by ring]; exact abs_of_nonneg (by linarith)
  have e3 : γ + x - tp = x - (tp - γ) := by ring
  have e4 : Real.exp (γ - tm) * Real.exp (-(x + (γ - tm))) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold hatDeriv sideHatDeriv
  rw [s1, s2, e1, e2, e3]
  linear_combination (gapWeight (γ - tm)) * e4

private theorem hatDeriv_sub {γ tm tp x : ℝ} (hp : γ ≤ tp) (hx : 0 < x) :
    hatDeriv γ tm tp (γ - x) = -sideHatDeriv (γ - tm) x := by
  have s1 : (SignType.sign (γ - x - γ) : ℝ) = -1 := by
    rw [sign_neg (by linarith)]; simp
  have s2 : (SignType.sign (γ - x - tm) : ℝ) = -(SignType.sign (x - (γ - tm)) : ℝ) := by
    rw [show γ - x - tm = -(x - (γ - tm)) by ring, Left.sign_neg]; simp
  have s3 : (SignType.sign (γ - x - tp) : ℝ) = -1 := by
    rw [sign_neg (by linarith)]; simp
  have e1 : |γ - x - γ| = x := by
    rw [show γ - x - γ = -x by ring, abs_neg, abs_of_nonneg hx.le]
  have e2 : |γ - x - tm| = |x - (γ - tm)| := by
    rw [show γ - x - tm = -(x - (γ - tm)) by ring, abs_neg]
  have e3 : |γ - x - tp| = x + (tp - γ) := by
    rw [show γ - x - tp = -(x + (tp - γ)) by ring, abs_neg]; exact abs_of_nonneg (by linarith)
  have e4 : Real.exp (tp - γ) * Real.exp (-(x + (tp - γ))) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold hatDeriv sideHatDeriv
  rw [s1, s2, s3, e1, e2, e3]
  linear_combination (-gapWeight (tp - γ)) * e4

private theorem hasDerivAt_exp_neg_abs_sub {t ξ : ℝ} (h : ξ ≠ t) :
    HasDerivAt (fun ξ ↦ Real.exp (-|ξ - t|))
      (Real.exp (-|ξ - t|) * -(SignType.sign (ξ - t) : ℝ)) ξ :=
  ((hasDerivAt_abs (sub_ne_zero.mpr h)).comp_sub_const ξ t).neg.exp

private theorem hasDerivAt_hatFn {γ tm tp ξ : ℝ} (h1 : ξ ≠ γ) (h2 : ξ ≠ tm) (h3 : ξ ≠ tp) :
    HasDerivAt (hatFn γ tm tp) (hatDeriv γ tm tp ξ) ξ := by
  have := (((hasDerivAt_exp_neg_abs_sub h1).const_mul
      (1 + gapWeight (γ - tm) + gapWeight (tp - γ))).sub
    ((hasDerivAt_exp_neg_abs_sub h2).const_mul (gapWeight (γ - tm) * Real.exp (γ - tm)))).sub
    ((hasDerivAt_exp_neg_abs_sub h3).const_mul (gapWeight (tp - γ) * Real.exp (tp - γ)))
  convert this using 1
  · funext y
    simp only [hatFn, Pi.sub_apply]
  · unfold hatDeriv
    ring

private theorem continuous_hatFn (γ tm tp : ℝ) : Continuous (hatFn γ tm tp) := by
  unfold hatFn; fun_prop

private theorem measurable_sign_real : Measurable fun x : ℝ ↦ (SignType.sign x : ℝ) := by
  have : (fun x : ℝ ↦ (SignType.sign x : ℝ)) =
      fun x ↦ if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0 := by
    funext x
    rw [sign_apply]
    split_ifs <;> simp
  rw [this]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private theorem measurable_hatDeriv (γ tm tp : ℝ) : Measurable (hatDeriv γ tm tp) := by
  have hs (t : ℝ) : Measurable fun ξ : ℝ ↦ (SignType.sign (ξ - t) : ℝ) :=
    measurable_sign_real.comp (measurable_id.sub_const t)
  have he (t : ℝ) : Measurable fun ξ : ℝ ↦ Real.exp (-|ξ - t|) := by fun_prop
  unfold hatDeriv
  exact (((measurable_const.mul (hs γ)).mul (he γ)).add
    ((measurable_const.mul (hs tm)).mul (he tm))).add ((measurable_const.mul (hs tp)).mul (he tp))

/-! ## Bounds -/

private theorem exp_neg_abs_sub_le (ξ γ t : ℝ) :
    Real.exp (-|ξ - t|) ≤ Real.exp |γ - t| * Real.exp (-|ξ - γ|) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have := abs_sub_le ξ t γ
  rw [abs_sub_comm t γ] at this
  linarith

private theorem abs_sign_le (x : ℝ) : |(SignType.sign x : ℝ)| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [sign_neg h]
  · simp
  · simp [sign_pos h]

private theorem abs_three_le {a b c s₁ s₂ s₃ : ℝ} (γ tm tp ξ : ℝ) (h₁ : |s₁| ≤ 1)
    (h₂ : |s₂| ≤ 1) (h₃ : |s₃| ≤ 1) :
    |a * s₁ * Real.exp (-|ξ - γ|) + b * s₂ * Real.exp (-|ξ - tm|) +
        c * s₃ * Real.exp (-|ξ - tp|)| ≤
      (|a| + |b| * Real.exp |γ - tm| + |c| * Real.exp |γ - tp|) * Real.exp (-|ξ - γ|) := by
  have e (r s t : ℝ) (hs : |s| ≤ 1) :
      |r * s * Real.exp (-|ξ - t|)| ≤ |r| * Real.exp |γ - t| * Real.exp (-|ξ - γ|) := by
    calc |r * s * Real.exp (-|ξ - t|)| = |r| * |s| * Real.exp (-|ξ - t|) := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ |r| * 1 * (Real.exp |γ - t| * Real.exp (-|ξ - γ|)) := by
          gcongr
          exact exp_neg_abs_sub_le ξ γ t
      _ = _ := by ring
  calc _ ≤ |a * s₁ * Real.exp (-|ξ - γ|)| + |b * s₂ * Real.exp (-|ξ - tm|)| +
        |c * s₃ * Real.exp (-|ξ - tp|)| := abs_add_three _ _ _
    _ ≤ |a| * Real.exp |γ - γ| * Real.exp (-|ξ - γ|) +
        |b| * Real.exp |γ - tm| * Real.exp (-|ξ - γ|) +
        |c| * Real.exp |γ - tp| * Real.exp (-|ξ - γ|) :=
      add_le_add (add_le_add (e _ _ _ h₁) (e _ _ _ h₂)) (e _ _ _ h₃)
    _ = _ := by rw [sub_self, abs_zero, Real.exp_zero]; ring

/-- A constant bounding the hat and its derivative by `e^{-|ξ - γ|}`. -/
private def hatConst (γ tm tp : ℝ) : ℝ :=
  |1 + gapWeight (γ - tm) + gapWeight (tp - γ)| +
    |gapWeight (γ - tm) * Real.exp (γ - tm)| * Real.exp |γ - tm| +
    |gapWeight (tp - γ) * Real.exp (tp - γ)| * Real.exp |γ - tp|

private theorem hatConst_nonneg (γ tm tp : ℝ) : 0 ≤ hatConst γ tm tp := by
  unfold hatConst; positivity

private theorem abs_hatFn_le (γ tm tp ξ : ℝ) :
    |hatFn γ tm tp ξ| ≤ hatConst γ tm tp * Real.exp (-|ξ - γ|) := by
  have h := abs_three_le (a := 1 + gapWeight (γ - tm) + gapWeight (tp - γ))
    (b := -(gapWeight (γ - tm) * Real.exp (γ - tm)))
    (c := -(gapWeight (tp - γ) * Real.exp (tp - γ))) (s₁ := 1) (s₂ := 1) (s₃ := 1) γ tm tp ξ
    (by simp) (by simp) (by simp)
  have heq : hatFn γ tm tp ξ = (1 + gapWeight (γ - tm) + gapWeight (tp - γ)) * 1 *
      Real.exp (-|ξ - γ|) + -(gapWeight (γ - tm) * Real.exp (γ - tm)) * 1 *
      Real.exp (-|ξ - tm|) + -(gapWeight (tp - γ) * Real.exp (tp - γ)) * 1 *
      Real.exp (-|ξ - tp|) := by
    unfold hatFn; ring
  rw [heq]
  refine h.trans_eq ?_
  simp only [hatConst, abs_neg]

private theorem abs_hatDeriv_le (γ tm tp ξ : ℝ) :
    |hatDeriv γ tm tp ξ| ≤ hatConst γ tm tp * Real.exp (-|ξ - γ|) := by
  have h := abs_three_le (a := -(1 + gapWeight (γ - tm) + gapWeight (tp - γ)))
    (b := gapWeight (γ - tm) * Real.exp (γ - tm))
    (c := gapWeight (tp - γ) * Real.exp (tp - γ)) (s₁ := (SignType.sign (ξ - γ) : ℝ))
    (s₂ := (SignType.sign (ξ - tm) : ℝ)) (s₃ := (SignType.sign (ξ - tp) : ℝ)) γ tm tp ξ
    (abs_sign_le _) (abs_sign_le _) (abs_sign_le _)
  unfold hatDeriv
  refine h.trans_eq ?_
  simp only [hatConst, abs_neg]

private theorem abs_mul_exp_neg_abs_le (y : ℝ) :
    |y| * Real.exp (-|y|) ≤ 2 * Real.exp (-(1 / 2 * |y|)) := by
  have h := Real.add_one_le_exp (1 / 2 * |y|)
  have h' : |y| ≤ 2 * Real.exp (1 / 2 * |y|) := by linarith
  calc |y| * Real.exp (-|y|) ≤ 2 * Real.exp (1 / 2 * |y|) * Real.exp (-|y|) :=
        mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le
    _ = 2 * Real.exp (-(1 / 2 * |y|)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem exp_neg_mul_abs_le {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Real.exp (-(c * |x|)) ≤ (1 + 2 / c ^ 2) * (1 + x ^ 2)⁻¹ := by
  have hq := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ c * |x|)
  have e : (1 + 2 / c ^ 2) * (1 + c * |x| + (c * |x|) ^ 2 / 2) =
      1 + x ^ 2 + (c ^ 2 * x ^ 2 / 2 + c * |x| + 2 / c ^ 2 * (c * |x|) + 2 / c ^ 2) := by
    rw [mul_pow, sq_abs]; field_simp; ring
  have key : 1 + x ^ 2 ≤ (1 + 2 / c ^ 2) * Real.exp (c * |x|) := by
    calc 1 + x ^ 2 ≤ (1 + 2 / c ^ 2) * (1 + c * |x| + (c * |x|) ^ 2 / 2) := by
          rw [e]
          have : 0 ≤ c ^ 2 * x ^ 2 / 2 + c * |x| + 2 / c ^ 2 * (c * |x|) + 2 / c ^ 2 := by
            positivity
          linarith
      _ ≤ _ := by gcongr
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

private theorem integrable_exp_neg_mul_abs_sub {c : ℝ} (hc : 0 < c) (γ : ℝ) :
    Integrable fun ξ : ℝ ↦ Real.exp (-(c * |ξ - γ|)) := by
  have h : Integrable fun x : ℝ ↦ Real.exp (-(c * |x|)) := by
    refine (integrable_inv_one_add_sq.const_mul (1 + 2 / c ^ 2)).mono'
      (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(c * |x|))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact exp_neg_mul_abs_le hc x
  exact h.comp_sub_right γ

private theorem integrable_and_memLp_two {g : ℝ → ℂ} (hg : AEStronglyMeasurable g) {C γ : ℝ}
    (hb : ∀ ξ, ‖g ξ‖ ≤ C * Real.exp (-(1 / 2 * |ξ - γ|))) : Integrable g ∧ MemLp g 2 := by
  refine ⟨((integrable_exp_neg_mul_abs_sub (by norm_num) γ).const_mul C).mono' hg
    (ae_of_all _ hb), (memLp_two_iff_integrable_sq_norm hg).mpr ?_⟩
  refine ((integrable_exp_neg_mul_abs_sub one_pos γ).const_mul (C ^ 2)).mono'
    (hg.norm.pow 2) (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hsq : Real.exp (-(1 / 2 * |ξ - γ|)) ^ 2 = Real.exp (-(1 * |ξ - γ|)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  calc ‖g ξ‖ ^ 2 ≤ (C * Real.exp (-(1 / 2 * |ξ - γ|))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hb ξ) 2
    _ = C ^ 2 * Real.exp (-(1 * |ξ - γ|)) := by rw [mul_pow, hsq]

/-! ## Integration by parts on the whole line -/

/-- If `f` is continuous, differentiable off a finite set, and `f` and `f'` are integrable,
then `∫ f' = 0`. -/
private theorem integral_eq_zero_of_hasDerivAt_off_finite {f f' : ℝ → ℂ} {s : Set ℝ}
    (hs : s.Finite) (hc : Continuous f) (hd : ∀ x ∉ s, HasDerivAt f (f' x) x)
    (hf : Integrable f) (hf' : Integrable f') : ∫ x, f' x = 0 := by
  obtain ⟨A, hA⟩ := hs.bddAbove
  obtain ⟨A', hA'⟩ := hs.bddBelow
  have htop : Tendsto f atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := A)
      (fun x hx ↦ hd x fun hxs ↦ (not_le.mpr (mem_Ioi.mp hx)) (hA hxs))
      hf'.integrableOn hf.integrableOn
  have hbot : Tendsto f atBot (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := A' - 1)
      (fun x hx ↦ hd x fun hxs ↦ by have := hA' hxs; have := mem_Iic.mp hx; linarith)
      hf'.integrableOn hf.integrableOn
  have hlim := intervalIntegral_tendsto_integral hf' tendsto_neg_atTop_atBot tendsto_id
  have heq : ∀ᶠ n : ℝ in atTop, ∫ x in -n..id n, f' x = f n - f (-n) := by
    filter_upwards [eventually_ge_atTop 0] with n hn
    exact integral_eq_of_hasDerivAt_off_countable_of_le f f' (by simp only [id]; linarith)
      hs.countable hc.continuousOn (fun x hx ↦ hd x hx.2) hf'.intervalIntegrable
  have h2 : Tendsto (fun n : ℝ ↦ f n - f (-n)) atTop (𝓝 0) := by
    simpa using htop.sub (hbot.comp tendsto_neg_atTop_atBot)
  exact tendsto_nhds_unique (hlim.congr' heq) h2

private theorem integrable_mul_cexp {g : ℝ → ℂ} (hg : Integrable g) {c : ℝ → ℝ}
    (hc : Continuous c) : Integrable fun ξ ↦ g ξ * Complex.exp (↑(c ξ) * Complex.I) :=
  hg.norm.mono' (hg.1.mul (by fun_prop : Continuous fun ξ ↦
      Complex.exp (↑(c ξ) * Complex.I)).aestronglyMeasurable)
    (ae_of_all _ fun ξ ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])

/-! ## Assembly -/

/-- An integral over the line is the limit of integrals over `[γ - b, γ + b]`, each split at
`γ`. -/
private theorem integral_le_of_halves {F E : ℝ → ℝ} (hF : Integrable F) (hE : Integrable E)
    (γ : ℝ) (hR : ∀ b, 0 ≤ b → ∫ x in (0 : ℝ)..b, F (γ + x) ≤ ∫ x in (0 : ℝ)..b, E (γ + x))
    (hL : ∀ b, 0 ≤ b → ∫ x in (0 : ℝ)..b, F (γ - x) ≤ ∫ x in (0 : ℝ)..b, E (γ - x)) :
    ∫ x, F x ≤ ∫ x, E x := by
  have ha : Tendsto (fun b : ℝ ↦ γ - b) atTop atBot := by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left atTop γ tendsto_neg_atTop_atBot
  have hb : Tendsto (fun b : ℝ ↦ γ + b) atTop atTop :=
    tendsto_atTop_add_const_left atTop γ tendsto_id
  refine le_of_tendsto_of_tendsto (intervalIntegral_tendsto_integral hF ha hb)
    (intervalIntegral_tendsto_integral hE ha hb) ?_
  filter_upwards [eventually_ge_atTop 0] with b hb0
  have split (f : ℝ → ℝ) (hf : Integrable f) : ∫ x in γ - b..γ + b, f x =
      (∫ x in (0 : ℝ)..b, f (γ - x)) + ∫ x in (0 : ℝ)..b, f (γ + x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := γ) hf.intervalIntegrable
      hf.intervalIntegrable, intervalIntegral.integral_comp_sub_left,
      intervalIntegral.integral_comp_add_left]
    simp
  rw [split F hF, split E hE]
  exact add_le_add (hL b hb0) (hR b hb0)

/-- **The sharp hat energy bound.** Let `M` be `C¹` with bounded derivative, `tm ≤ γ ≤ tp`, and
let `V` be continuous and integrable with angular Fourier transform
`∫ V τ e^{iξτ} dτ = (M ξ - M γ) · hatFn γ tm tp ξ`. Then
`∫ |V|² (1 + τ²) ≤ (2π)⁻¹ ∫ |M'|² e^{-2|ξ - γ|}`. A node equal to `γ` stands for a missing
neighbour. -/
theorem lineHatEnergy {M : ℝ → ℂ} (hM : Differentiable ℝ M) (hM' : Continuous (deriv M))
    (hMb : ∃ B, ∀ ξ, ‖deriv M ξ‖ ≤ B) {γ tm tp : ℝ} (hm : tm ≤ γ) (hp : γ ≤ tp)
    {V : ℝ → ℂ} (hVc : Continuous V) (hVi : Integrable V)
    (hV : ∀ ξ : ℝ, ∫ τ, V τ * Complex.exp (↑(ξ * τ) * Complex.I) =
      (M ξ - M γ) * (hatFn γ tm tp ξ : ℂ)) :
    ∫ τ, ‖V τ‖ ^ 2 * (1 + τ ^ 2) ≤
      (2 * Real.pi)⁻¹ * ∫ ξ, ‖deriv M ξ‖ ^ 2 * Real.exp (-2 * |ξ - γ|) := by
  obtain ⟨B, hB⟩ := hMb
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hK0 := hatConst_nonneg γ tm tp
  set K := hatConst γ tm tp
  set G : ℝ → ℂ := fun ξ ↦ (M ξ - M γ) * (hatFn γ tm tp ξ : ℂ) with hG
  set G₁ : ℝ → ℂ := fun ξ ↦
    deriv M ξ * (hatFn γ tm tp ξ : ℂ) + (M ξ - M γ) * (hatDeriv γ tm tp ξ : ℂ) with hG₁
  have hGc : Continuous G :=
    (hM.continuous.sub continuous_const).mul
      (Complex.continuous_ofReal.comp (continuous_hatFn γ tm tp))
  have hG₁m : Measurable G₁ :=
    (hM'.measurable.mul (Complex.measurable_ofReal.comp (continuous_hatFn γ tm tp).measurable)).add
      ((hM.continuous.measurable.sub_const _).mul
        (Complex.measurable_ofReal.comp (measurable_hatDeriv γ tm tp)))
  have hlip (ξ : ℝ) : ‖M ξ - M γ‖ ≤ B * |ξ - γ| := by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := M) (s := univ) (fun x _ ↦ hM x)
      (fun x _ ↦ hB x) convex_univ (mem_univ γ) (mem_univ ξ)
    rwa [Real.norm_eq_abs] at this
  have hGb (ξ : ℝ) : ‖G ξ‖ ≤ 2 * B * K * Real.exp (-(1 / 2 * |ξ - γ|)) := by
    calc ‖G ξ‖ = ‖M ξ - M γ‖ * |hatFn γ tm tp ξ| := by
          rw [hG, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (B * |ξ - γ|) * (K * Real.exp (-|ξ - γ|)) :=
          mul_le_mul (hlip ξ) (abs_hatFn_le γ tm tp ξ) (abs_nonneg _)
            (mul_nonneg hB0 (abs_nonneg _))
      _ = B * K * (|ξ - γ| * Real.exp (-|ξ - γ|)) := by ring
      _ ≤ B * K * (2 * Real.exp (-(1 / 2 * |ξ - γ|))) :=
          mul_le_mul_of_nonneg_left (abs_mul_exp_neg_abs_le _) (mul_nonneg hB0 hK0)
      _ = 2 * B * K * Real.exp (-(1 / 2 * |ξ - γ|)) := by ring
  have hG₁b (ξ : ℝ) : ‖G₁ ξ‖ ≤ 3 * B * K * Real.exp (-(1 / 2 * |ξ - γ|)) := by
    have h4 : Real.exp (-|ξ - γ|) ≤ Real.exp (-(1 / 2 * |ξ - γ|)) :=
      Real.exp_le_exp.mpr (by have := abs_nonneg (ξ - γ); linarith)
    calc ‖G₁ ξ‖ ≤ ‖deriv M ξ‖ * |hatFn γ tm tp ξ| + ‖M ξ - M γ‖ * |hatDeriv γ tm tp ξ| := by
          rw [hG₁]
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs]
      _ ≤ B * (K * Real.exp (-|ξ - γ|)) + (B * |ξ - γ|) * (K * Real.exp (-|ξ - γ|)) :=
          add_le_add (mul_le_mul (hB ξ) (abs_hatFn_le γ tm tp ξ) (abs_nonneg _) hB0)
            (mul_le_mul (hlip ξ) (abs_hatDeriv_le γ tm tp ξ) (abs_nonneg _)
              (mul_nonneg hB0 (abs_nonneg _)))
      _ = B * K * Real.exp (-|ξ - γ|) + B * K * (|ξ - γ| * Real.exp (-|ξ - γ|)) := by ring
      _ ≤ B * K * Real.exp (-(1 / 2 * |ξ - γ|)) +
            B * K * (2 * Real.exp (-(1 / 2 * |ξ - γ|))) :=
          add_le_add (mul_le_mul_of_nonneg_left h4 (mul_nonneg hB0 hK0))
            (mul_le_mul_of_nonneg_left (abs_mul_exp_neg_abs_le _) (mul_nonneg hB0 hK0))
      _ = 3 * B * K * Real.exp (-(1 / 2 * |ξ - γ|)) := by ring
  obtain ⟨hGi, hG2⟩ := integrable_and_memLp_two hGc.aestronglyMeasurable hGb
  obtain ⟨hG₁i, hG₁2⟩ := integrable_and_memLp_two hG₁m.aestronglyMeasurable hG₁b
  have hGd (ξ : ℝ) (hξ : ξ ∉ ({γ, tm, tp} : Set ℝ)) : HasDerivAt G (G₁ ξ) ξ := by
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hξ
    exact ((hM ξ).hasDerivAt.sub_const (M γ)).mul
      (hasDerivAt_hatFn hξ.1 hξ.2.1 hξ.2.2).ofReal_comp
  -- Integration by parts in the frequency variable.
  have hibp (τ : ℝ) : ∫ ξ, G₁ ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I) =
      ((τ : ℂ) * Complex.I) * ∫ ξ, (∫ σ, V σ * Complex.exp (↑(ξ * σ) * Complex.I)) *
        Complex.exp (↑(-(ξ * τ)) * Complex.I) := by
    simp_rw [hV]
    change _ = _ * ∫ ξ, G ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I)
    have he (ξ : ℝ) : HasDerivAt (fun ξ : ℝ ↦ Complex.exp (↑(-(ξ * τ)) * Complex.I))
        (Complex.exp (↑(-(ξ * τ)) * Complex.I) * (((-τ : ℝ) : ℂ) * Complex.I)) ξ := by
      have h1 : HasDerivAt (fun ξ : ℝ ↦ ((-(ξ * τ) : ℝ) : ℂ)) ((-τ : ℝ) : ℂ) ξ := by
        have := ((hasDerivAt_id ξ).mul_const τ).neg.ofReal_comp
        simpa using this
      exact (h1.mul_const Complex.I).cexp
    have hc : Continuous fun ξ : ℝ ↦ -(ξ * τ) := by fun_prop
    have i1 := integrable_mul_cexp hG₁i hc
    have i2 := (integrable_mul_cexp hGi hc).mul_const (((-τ : ℝ) : ℂ) * Complex.I)
    have hz := integral_eq_zero_of_hasDerivAt_off_finite (s := {γ, tm, tp})
      (f := fun ξ ↦ G ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I))
      (f' := fun ξ ↦ G₁ ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I) +
        G ξ * Complex.exp (↑(-(ξ * τ)) * Complex.I) * (((-τ : ℝ) : ℂ) * Complex.I))
      (by simp) (hGc.mul (by fun_prop))
      (fun ξ hξ ↦ ((hGd ξ hξ).mul (he ξ)).congr_deriv (by ring))
      (integrable_mul_cexp hGi hc) (i1.add i2)
    rw [integral_add i1 i2, integral_mul_const, Complex.ofReal_neg] at hz
    linear_combination hz
  obtain ⟨-, heq⟩ := weighted_plancherel hVc hVi (by simp_rw [hV]; exact hGi)
    (by simp_rw [hV]; exact hG2) hG₁i hG₁2 hibp
  rw [heq]
  simp_rw [hV]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
  change (∫ ξ, ‖G ξ‖ ^ 2) + ∫ ξ, ‖G₁ ξ‖ ^ 2 ≤ _
  have hF : Integrable fun ξ ↦ ‖G ξ‖ ^ 2 + ‖G₁ ξ‖ ^ 2 :=
    (hG2.integrable_norm_pow two_ne_zero).add (hG₁2.integrable_norm_pow two_ne_zero)
  have hE : Integrable fun ξ ↦ ‖deriv M ξ‖ ^ 2 * Real.exp (-2 * |ξ - γ|) := by
    refine ((integrable_exp_neg_mul_abs_sub two_pos γ).const_mul (B ^ 2)).mono'
      (by fun_prop : Continuous fun ξ ↦ ‖deriv M ξ‖ ^ 2 *
        Real.exp (-2 * |ξ - γ|)).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), neg_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB ξ) 2)
      (Real.exp_pos _).le
  rw [← integral_add (hG2.integrable_norm_pow two_ne_zero)
    (hG₁2.integrable_norm_pow two_ne_zero)]
  refine integral_le_of_halves hF hE γ (fun b hb ↦ ?_) (fun b hb ↦ ?_)
  · -- The right side, with gap `tp - γ`.
    have hψ (x : ℝ) : HasDerivAt (fun x ↦ M (γ + x) - M γ) (deriv M (γ + x)) x :=
      ((hM (γ + x)).hasDerivAt.comp_const_add γ x).sub_const (M γ)
    have h1 := oneSide_le (sub_nonneg.mpr hp) hψ (hM'.comp (continuous_const.add continuous_id'))
      (by simp) hb
    refine le_of_eq_of_le (intervalIntegral.integral_congr_Ioo_of_le hb fun x hx ↦ ?_)
      (h1.trans_eq (intervalIntegral.integral_congr fun x _ ↦ ?_))
    · simp only [hG, hG₁, hatFn_add hm hx.1.le, hatDeriv_add hm hx.1]
    · simp only [add_sub_cancel_left]
  · -- The left side, with gap `γ - tm`.
    have hψ (x : ℝ) : HasDerivAt (fun x ↦ M (γ - x) - M γ) (-deriv M (γ - x)) x :=
      ((hM (γ - x)).hasDerivAt.comp_const_sub γ x).sub_const (M γ)
    have h1 := oneSide_le (sub_nonneg.mpr hm) hψ
      ((hM'.comp (continuous_const.sub continuous_id')).neg) (by simp) hb
    refine le_of_eq_of_le (intervalIntegral.integral_congr_Ioo_of_le hb fun x hx ↦ ?_)
      (h1.trans_eq (intervalIntegral.integral_congr fun x _ ↦ ?_))
    · simp only [hG, hG₁, hatFn_sub hp hx.1.le, hatDeriv_sub hp hx.1]
      congr 2
      rw [← norm_neg]
      congr 1
      push_cast
      ring
    · simp only [norm_neg, show γ - x - γ = -x by ring, abs_neg]

end RiemannMasullo
