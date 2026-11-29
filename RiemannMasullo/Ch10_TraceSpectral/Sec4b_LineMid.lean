module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineSobolev
public import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselCutoff
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_StripSpacing
import RiemannMasullo.Ch11_ShellStructure.Sec2a
import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselKernelBounds
import RiemannMasullo.ForMathlib.Analysis.Fourier.SecondOrderPlancherel

set_option maxSynthPendingDepth 3

/-! # The adelic side of Theorem 10.4.3.5(2) at width zero and Sobolev order `2 < s < 3`

At width zero and order `2 < s < 3` every zero of the strip keeps one jet, of order zero, and the
Riesz vectors `R_t` of one angular type `ω` have Gram matrix `⟨R_u, R_t⟩ = c k(u - t)`, with
`k = besselKernel (s / 2)` and `c = lineTwoScalar F`. This file proves `lineMid_flat_core`, the
configuration-uniform near-constancy of the Mellin transform `M` of the test next to a close pair
of zeros, and `lineMid_spacing_core`, the bound `|M'(γ)| ≤ C |γ' - γ|^{(s-2)/s}` that follows.
`Sec4b_Isolated` derives from them that the open statement at `α = 0`, `2 < s < 3` implies
these bounds. This file does not import `Sec4b_Isolated`.

Let `j, j'` be jets of type `ω` at ordinates `γ` and `γ' = γ + h`, `0 < |h| ≤ δ/4`, with every
other jet of type `ω` at distance at least `δ` from `γ`, and let `u = S_a x_j` be the lift.
- The competitor (`lineMid_lift`). The vector `g = (R_γ - R_{γ'}) / J + c₊ (R_γ + R_{γ'})`, with
  `J = ‖R_γ - R_{γ'}‖²` and `c₊ = ‖R_γ + R_{γ'}‖⁻²`, has transform `t ↦ ⟨R_t, g⟩` equal to
  `lineMidDipole`, which is `1` at `γ` and `0` at `γ'`. Its tail `ψ` outside the cutoff
  `χ(· - γ - h/2)` is the transform of a vector `e = conj(χ ω) · (E ∘ L)`, with
  `E = c⁻¹ · angularInvFourier ψ` (`weighted_plancherel_two`), orthogonal to the other types and
  of norm `O(h/J + 1)` (`lineMidTail_bounds`). So `ũ = g - e` has the coordinates of `x_j`, and
  by Pythagoras for the minimal lift, `‖u - ũ‖² ≤ c₊ + ‖e‖²`.
- Growth (`lineMid_growth`). For `t` outside the pair at distance `a` from it, the transform
  `F(t) = ⟨R_t, u⟩` is `⟨R_t, ũ⟩ + ⟨R_t - R_γ, u - ũ⟩`. The first term is at least
  `(k(a) - k(a + |h|)) / (2(k(0) - k(h))) - 1 ≥ c₁ |h| a^{s-2} / (2 C₂ |h|^{s-1}) - 1`
  (`besselKernel_sub_shift_ge`, `besselKernel_zero_sub_le`), and the second at most
  `(2c(k(0) - k(a)))^{1/2} ‖u - ũ‖ = O(a^{(s-1)/2} |h| / J + 1)`. Since `(s-1)/2 > s - 2` for
  `s < 3`, this gives `|F(t)| ≥ c_G (a/|h|)^{s-2}` for `A₁ |h| ≤ a ≤ a₀`.
- Near-constancy (`lineMid_flat_core`). The transform of `A(φ) u - M(γ) u` is
  `(M(t) - M(γ)) F(t)`, bounded by the row (`lineMid_output_le`).
- The scalar step (`lineMid_scalar`): take `a = |h|^{(s-2)/s}` and Taylor.
-/

@[expose] public noncomputable section

open Filter MeasureTheory NumberField Set
open scoped NNReal ENNReal NumberField.AdeleRing Topology InnerProductSpace

namespace RiemannMasullo

set_option quotPrecheck false

/-! ## Real-variable steps -/

section Real

/-- A signed second-order Taylor bound from a Lipschitz derivative:
`|M(γ + d) - M(γ) - d M'(γ)| ≤ B₂ d²`. -/
theorem lineMid_taylor {M : ℝ → ℂ} {B₂ : ℝ} (hMd : Differentiable ℝ M)
    (hM2 : ∀ a b, ‖deriv M a - deriv M b‖ ≤ B₂ * |a - b|) (γ d : ℝ) :
    ‖M (γ + d) - M γ - (d : ℂ) * deriv M γ‖ ≤ B₂ * d ^ 2 := by
  have hB : 0 ≤ B₂ := by
    have h1 := hM2 0 1
    have h0 : (0 : ℝ) ≤ ‖deriv M 0 - deriv M 1‖ := norm_nonneg _
    norm_num at h1
    linarith
  let g : ℝ → ℂ := fun t ↦ M (γ + t) - (t : ℂ) * deriv M γ
  have hg (t : ℝ) : HasDerivAt g (deriv M (γ + t) - deriv M γ) t := by
    have h1 := (hMd (γ + t)).hasDerivAt.comp_const_add γ t
    have h2 := ((hasDerivAt_id t).ofReal_comp).mul_const (deriv M γ)
    have h3 := h1.sub h2
    convert h3 using 1
    · funext x
      simp [g]
    · simp
  have hbound : ∀ t ∈ uIcc 0 d, ‖deriv M (γ + t) - deriv M γ‖ ≤ B₂ * |d| := by
    intro t ht
    refine (hM2 _ _).trans (mul_le_mul_of_nonneg_left ?_ hB)
    rw [show γ + t - γ = t by ring]
    rcases mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
    · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
  have h := (convex_uIcc (0 : ℝ) d).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hg t).hasDerivWithinAt) hbound left_mem_uIcc right_mem_uIcc
  simp only [g, add_zero, Complex.ofReal_zero, zero_mul, sub_zero, Real.norm_eq_abs] at h
  calc ‖M (γ + d) - M γ - (d : ℂ) * deriv M γ‖ = ‖M (γ + d) - (d : ℂ) * deriv M γ - M γ‖ := by
        ring_nf
    _ ≤ B₂ * |d| * |d| := h
    _ = B₂ * d ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- The scalar step (Corollary 5.1 of the proof on #7406). If `M` has `|M'| ≤ B₁` and `M'` is
Lipschitz with constant `B₂`, and `|M(t) - M(γ)| ≤ K (|h|/|t - γ|)^{s-2}` for every `t` on the side
of `γ` away from `γ + h` with `A₁ |h| ≤ |t - γ| ≤ a₀`, then `|M'(γ)| ≤ C' |h|^{(s-2)/s}`, with `C'`
depending on `s, K, B₁, B₂, A₁, a₀` only. Take `|t - γ| = |h|^{(s-2)/s}` and Taylor; for large `|h|`
use `B₁`. -/
theorem lineMid_scalar {s K B₁ B₂ A₁ a₀ : ℝ} (hs2 : 2 < s) (hK : 0 ≤ K) (hB₁ : 0 ≤ B₁)
    (hB₂ : 0 ≤ B₂) (hA₁ : 0 < A₁) (ha₀ : 0 < a₀) :
    ∃ C' : ℝ, ∀ (M : ℝ → ℂ) (γ h : ℝ), h ≠ 0 → Differentiable ℝ M → (∀ ξ, ‖deriv M ξ‖ ≤ B₁) →
      (∀ a b, ‖deriv M a - deriv M b‖ ≤ B₂ * |a - b|) →
      (∀ t : ℝ, (t - γ) * h ≤ 0 → A₁ * |h| ≤ |t - γ| → |t - γ| ≤ a₀ →
        ‖M t - M γ‖ ≤ K * (|h| / |t - γ|) ^ (s - 2)) →
      ‖deriv M γ‖ ≤ C' * |h| ^ ((s - 2) / s) := by
  set θ := (s - 2) / s with hθ
  have hs0 : 0 < s := by linarith
  have hθ0 : 0 < θ := div_pos (by linarith) hs0
  set hs := min (A₁ ^ (-(s / 2))) (a₀ ^ (s / (s - 2))) with hhs
  have hhs0 : 0 < hs := lt_min (Real.rpow_pos_of_pos hA₁ _) (Real.rpow_pos_of_pos ha₀ _)
  refine ⟨K + B₂ + B₁ * hs ^ (-θ), fun M γ h hh hMd hM1 hM2 hflat ↦ ?_⟩
  have hη : 0 < |h| := abs_pos.mpr hh
  have hpow0 : 0 ≤ |h| ^ θ := Real.rpow_nonneg hη.le _
  by_cases hsmall : |h| ≤ hs
  · set d := |h| ^ θ with hd
    have hd0 : 0 < d := Real.rpow_pos_of_pos hη _
    -- `A₁ |h| ≤ d` and `d ≤ a₀`.
    have hA : A₁ * |h| ≤ d := by
      have h1 : |h| ^ (2 / s) ≤ A₁⁻¹ := by
        have := Real.rpow_le_rpow hη.le (hsmall.trans (min_le_left _ _)) (by positivity : 0 ≤ 2 / s)
        rwa [← Real.rpow_mul hA₁.le, show -(s / 2) * (2 / s) = -1 by field_simp,
          Real.rpow_neg_one] at this
      have h2 : |h| = |h| ^ (2 / s) * d := by
        rw [hd, ← Real.rpow_add hη, show 2 / s + θ = 1 by rw [hθ]; field_simp; ring,
          Real.rpow_one]
      calc A₁ * |h| = A₁ * |h| ^ (2 / s) * d := by rw [mul_assoc, ← h2]
        _ ≤ A₁ * A₁⁻¹ * d := by gcongr
        _ = d := by rw [mul_inv_cancel₀ hA₁.ne', one_mul]
    have ha : d ≤ a₀ := by
      have := Real.rpow_le_rpow hη.le (hsmall.trans (min_le_right _ _)) hθ0.le
      rwa [← Real.rpow_mul ha₀.le, show s / (s - 2) * θ = 1 by
        rw [hθ]; field_simp, Real.rpow_one] at this
    -- `(|h| / d)^{s-2} = d²`.
    have hratio : (|h| / d) ^ (s - 2) = d ^ 2 := by
      rw [hd, ← Real.rpow_natCast, ← Real.rpow_mul hη.le,
        show |h| / |h| ^ θ = |h| ^ (1 - θ) by rw [Real.rpow_sub hη, Real.rpow_one],
        ← Real.rpow_mul hη.le]
      congr 1
      rw [hθ]
      field_simp
      ring
    -- The point `t = γ - sign(h) d` on the far side.
    obtain ⟨e, he, hte⟩ : ∃ e : ℝ, |e| = d ∧ e * h ≤ 0 := by
      rcases lt_or_gt_of_ne hh with hneg | hpos
      · exact ⟨d, abs_of_pos hd0, mul_nonpos_of_nonneg_of_nonpos hd0.le hneg.le⟩
      · exact ⟨-d, by rw [abs_neg, abs_of_pos hd0], by nlinarith⟩
    have hfl := hflat (γ + e) (by rw [add_sub_cancel_left]; exact hte)
      (by rw [add_sub_cancel_left, he]; exact hA) (by rw [add_sub_cancel_left, he]; exact ha)
    rw [add_sub_cancel_left, he, hratio] at hfl
    have htay := lineMid_taylor hMd hM2 γ e
    rw [← sq_abs e, he] at htay
    have hsum : d * ‖deriv M γ‖ ≤ K * d ^ 2 + B₂ * d ^ 2 := by
      calc d * ‖deriv M γ‖ = ‖(e : ℂ) * deriv M γ‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, he]
        _ = ‖(M (γ + e) - M γ) - (M (γ + e) - M γ - (e : ℂ) * deriv M γ)‖ := by
            congr 1; ring
        _ ≤ ‖M (γ + e) - M γ‖ + ‖M (γ + e) - M γ - (e : ℂ) * deriv M γ‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add hfl htay
    have h1 : ‖deriv M γ‖ ≤ (K + B₂) * d := by
      have h2 : d * ‖deriv M γ‖ ≤ d * ((K + B₂) * d) := by nlinarith
      exact le_of_mul_le_mul_left h2 hd0
    calc ‖deriv M γ‖ ≤ (K + B₂) * d := h1
      _ ≤ (K + B₂ + B₁ * hs ^ (-θ)) * d := by
          have : 0 ≤ B₁ * hs ^ (-θ) := mul_nonneg hB₁ (Real.rpow_nonneg hhs0.le _)
          nlinarith
  · push Not at hsmall
    have h1 : 1 ≤ hs ^ (-θ) * |h| ^ θ := by
      rw [Real.rpow_neg hhs0.le, ← div_eq_inv_mul, ← Real.div_rpow hη.le hhs0.le]
      exact Real.one_le_rpow ((one_le_div hhs0).mpr hsmall.le) hθ0.le
    calc ‖deriv M γ‖ ≤ B₁ := hM1 γ
      _ ≤ B₁ * (hs ^ (-θ) * |h| ^ θ) := le_mul_of_one_le_right hB₁ h1
      _ = (B₁ * hs ^ (-θ)) * |h| ^ θ := by ring
      _ ≤ (K + B₂ + B₁ * hs ^ (-θ)) * |h| ^ θ := by
          apply mul_le_mul_of_nonneg_right _ hpow0
          linarith

/-- The arithmetic of the growth lemma (Lemma 3.2 of the proof on #7406). Let `2 < s < 3`. There are
`A₁ ≥ 1` and `a₁ > 0` with the following property. If `0 < D ≤ C₂ η^{s-1}`, `A₁ η ≤ a ≤ a₁`, the
leading term `G ≥ c₁ η a^{s-2} / (2D)` and the error `X ≤ K + Q a^{(s-1)/2} η / (2D)`, then `G - X ≥
(c₁ / (4 C₂)) (a/η)^{s-2}`. The exponent `(s-1)/2` of the error beats the exponent `s - 2` of the
signal for small `a` exactly because `s < 3`. -/
theorem lineMid_growth_arith {s c₁ C₂ K Q : ℝ} (hs2 : 2 < s) (hs3 : s < 3) (hc₁ : 0 < c₁)
    (hC₂ : 0 < C₂) (hK : 0 ≤ K) (hQ : 0 ≤ Q) :
    ∃ A₁ a₁ : ℝ, 1 ≤ A₁ ∧ 0 < a₁ ∧ ∀ η a D G X : ℝ, 0 < η → 0 < D → D ≤ C₂ * η ^ (s - 1) →
      A₁ * η ≤ a → a ≤ a₁ → c₁ * η * a ^ (s - 2) / (2 * D) ≤ G →
      X ≤ K + Q * a ^ ((s - 1) / 2) * η / (2 * D) →
      c₁ / (4 * C₂) * (a / η) ^ (s - 2) ≤ G - X := by
  have hs20 : 0 < s - 2 := by linarith
  have h3s : 0 < (3 - s) / 2 := by linarith
  set A₁ := max 1 ((8 * C₂ * K / c₁) ^ (1 / (s - 2))) with hA₁
  set a₁ := (c₁ / (4 * Q + 1)) ^ (2 / (3 - s)) with ha₁
  have hq : 0 < c₁ / (4 * Q + 1) := div_pos hc₁ (by linarith)
  refine ⟨A₁, a₁, le_max_left _ _, Real.rpow_pos_of_pos hq _,
    fun η a D G X hη hD hDle hAa ha hG hX ↦ ?_⟩
  have ha0 : 0 < a :=
    lt_of_lt_of_le (by nlinarith [le_max_left 1 ((8 * C₂ * K / c₁) ^ (1 / (s - 2)))]) hAa
  set Λ := c₁ * η * a ^ (s - 2) / (2 * D) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  -- (1) the `a`-dependent error is at most `Λ / 4`.
  have h1 : Q * a ^ ((s - 1) / 2) * η / (2 * D) ≤ Λ / 4 := by
    have hsplit : a ^ ((s - 1) / 2) = a ^ (s - 2) * a ^ ((3 - s) / 2) := by
      rw [← Real.rpow_add ha0]; congr 1; ring
    have hpow : a ^ ((3 - s) / 2) ≤ c₁ / (4 * Q + 1) := by
      have := Real.rpow_le_rpow ha0.le ha h3s.le
      rwa [ha₁, ← Real.rpow_mul hq.le, show 2 / (3 - s) * ((3 - s) / 2) = 1 by
        field_simp, Real.rpow_one] at this
    have hQ' : Q * (c₁ / (4 * Q + 1)) ≤ c₁ / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    have h2 : Q * a ^ ((s - 1) / 2) ≤ c₁ / 4 * a ^ (s - 2) := by
      rw [hsplit]
      have hap : 0 ≤ a ^ (s - 2) := Real.rpow_nonneg ha0.le _
      calc Q * (a ^ (s - 2) * a ^ ((3 - s) / 2)) = a ^ (s - 2) * (Q * a ^ ((3 - s) / 2)) := by ring
        _ ≤ a ^ (s - 2) * (Q * (c₁ / (4 * Q + 1))) := by gcongr
        _ ≤ a ^ (s - 2) * (c₁ / 4) := by gcongr
        _ = c₁ / 4 * a ^ (s - 2) := by ring
    rw [hΛ, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ η * (2 * D * 4))
    nlinarith
  -- (2) the signal is at least `(c₁ / (2 C₂)) (a/η)^{s-2}`.
  have h2 : c₁ / (2 * C₂) * (a / η) ^ (s - 2) ≤ Λ := by
    have hηs : η ^ (s - 1) = η * η ^ (s - 2) := by
      rw [show s - 1 = 1 + (s - 2) by ring, Real.rpow_add hη, Real.rpow_one]
    rw [Real.div_rpow ha0.le hη.le, hΛ]
    have hηp : 0 < η ^ (s - 2) := Real.rpow_pos_of_pos hη _
    have hap : 0 ≤ a ^ (s - 2) := Real.rpow_nonneg ha0.le _
    rw [le_div_iff₀ (by positivity)]
    calc c₁ / (2 * C₂) * (a ^ (s - 2) / η ^ (s - 2)) * (2 * D) =
          c₁ * a ^ (s - 2) * D / (C₂ * η ^ (s - 2)) := by field_simp
      _ ≤ c₁ * a ^ (s - 2) * (C₂ * η ^ (s - 1)) / (C₂ * η ^ (s - 2)) := by gcongr
      _ = c₁ * η * a ^ (s - 2) := by rw [hηs]; field_simp
  -- (3) the constant error is at most `Λ / 4`.
  have h3 : K ≤ Λ / 4 := by
    have hA0 : 0 ≤ (8 * C₂ * K / c₁) := by positivity
    have hr : A₁ ≤ a / η := by rw [le_div_iff₀ hη]; exact hAa
    have hpow : 8 * C₂ * K / c₁ ≤ (a / η) ^ (s - 2) := by
      calc 8 * C₂ * K / c₁ = ((8 * C₂ * K / c₁) ^ (1 / (s - 2))) ^ (s - 2) := by
            rw [← Real.rpow_mul hA0, show 1 / (s - 2) * (s - 2) = 1 by field_simp, Real.rpow_one]
        _ ≤ A₁ ^ (s - 2) := Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) (le_max_right _ _) hs20.le
        _ ≤ (a / η) ^ (s - 2) := Real.rpow_le_rpow (by positivity) hr hs20.le
    have : 4 * K ≤ c₁ / (2 * C₂) * (a / η) ^ (s - 2) := by
      calc 4 * K = c₁ / (2 * C₂) * (8 * C₂ * K / c₁) := by field_simp; ring
        _ ≤ _ := by gcongr
    linarith
  -- (4) combine.
  have h4 : c₁ / (4 * C₂) * (a / η) ^ (s - 2) = (c₁ / (2 * C₂) * (a / η) ^ (s - 2)) / 2 := by
    field_simp; ring
  rw [h4]
  have hΛG : Λ ≤ G := hG
  linarith

end Real

/-! ## The adelic side -/

section Adelic

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "W(" s ")" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 s

/-- Orthogonality of the angular components (a copy of the private
`lineSob_integral_orthogonal` of `Sec4b_LineSobolev`). -/
private theorem lineMid_integral_orthogonal {η θ : PontryaginDual C𝔽} (k : (ideleClassNorm F).ker)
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
`lineSob_eq_of_coords` of `Sec4b_LineSobolev`). -/
private theorem lineMid_eq_of_coords {J Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (basis : J → Q) (coords : J → StrongDual ℂ Q) (h : IsSpectralMarkushevichBasis basis coords)
    {v w : Q} (heq : ∀ j, coords j v = coords j w) : v = w := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  have hall : ContinuousLinearMap.apply ℂ ℂ v = ContinuousLinearMap.apply ℂ ℂ w := by
    apply ContinuousLinearMap.ext_on h.2.2.2
    rintro _ ⟨j, rfl⟩
    exact heq j
  exact fun ℓ ↦ DFunLike.congr_fun hall ℓ

/-- For a basepoint choice, the lifts of two different norm-one characters differ at a norm-one
class. -/
theorem lineMid_exists_ne (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ) {ω ω' : PontryaginDual (ideleClassNorm F).ker}
    (hω : ω' ≠ ω) : ∃ k : (ideleClassNorm F).ker, ((χ ω') k.val : ℂ) ≠ ((χ ω) k.val : ℂ) := by
  obtain ⟨k, hk⟩ : ∃ k : (ideleClassNorm F).ker, ω' k ≠ ω k := by
    by_contra! h
    exact hω (ContinuousMonoidHom.ext fun k ↦ h k)
  refine ⟨k, ?_⟩
  rw [show (χ ω') k.val = ω' k from DFunLike.congr_fun (hχ ω') k,
    show (χ ω) k.val = ω k from DFunLike.congr_fun (hχ ω) k]
  exact fun h ↦ hk (Circle.ext h)

/-- `|x + y| = |x| + |y|` when `x` and `y` have the same sign. -/
theorem lineMid_abs_add_of_mul_nonneg {x y : ℝ} (h : 0 ≤ x * y) : |x + y| = |x| + |y| := by
  refine (abs_add_eq_add_abs_iff x y).mpr ?_
  rcases le_total 0 x with hx | hx
  · rcases hx.lt_or_eq with hx | hx
    · exact Or.inl ⟨hx.le, nonneg_of_mul_nonneg_right (by linarith [h]) hx⟩
    · rcases le_total 0 y with hy | hy
      · exact Or.inl ⟨hx.symm ▸ le_rfl, hy⟩
      · exact Or.inr ⟨hx ▸ le_rfl, hy⟩
  · rcases hx.lt_or_eq with hx | hx
    · refine Or.inr ⟨hx.le, ?_⟩
      by_contra hy
      push Not at hy
      nlinarith
    · rcases le_total 0 y with hy | hy
      · exact Or.inl ⟨hx ▸ le_rfl, hy⟩
      · exact Or.inr ⟨hx ▸ le_rfl, hy⟩

/-- The Bessel kernel depends on `|x|` only. -/
theorem lineMid_besselKernel_abs (σ x : ℝ) : besselKernel σ |x| = besselKernel σ x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, besselKernel_neg]

/-- The Gram matrix of the Riesz vectors of one character, as a real number:
`⟨R_u, R_t⟩ = c k_{s/2}(u - t)`. -/
theorem lineMid_riesz_inner {s : ℝ} (hs1 : 1 < s) (η : PontryaginDual C𝔽) (u t : ℝ) :
    ⟪lineSobRiesz hs1 η u, lineSobRiesz hs1 η t⟫_ℂ =
      (((lineTwoScalar F : ℝ) * besselKernel (s / 2) (u - t) : ℝ) : ℂ) := by
  rw [lineSobRiesz_inner_self, besselKernel_fourier (by linarith)]
  push_cast
  ring

/-- The distance of two Riesz vectors of one character: `‖R_u - R_t‖² = 2c (k(0) - k(u - t))`. -/
theorem lineMid_riesz_sub_norm_sq {s : ℝ} (hs1 : 1 < s) (η : PontryaginDual C𝔽) (u t : ℝ) :
    ‖lineSobRiesz hs1 η u - lineSobRiesz hs1 η t‖ ^ 2 =
      2 * (lineTwoScalar F : ℝ) * (besselKernel (s / 2) 0 - besselKernel (s / 2) (u - t)) := by
  rw [@norm_sq_eq_re_inner ℂ, inner_sub_left, inner_sub_right, inner_sub_right,
    lineMid_riesz_inner, lineMid_riesz_inner, lineMid_riesz_inner, lineMid_riesz_inner,
    sub_self, show t - u = -(u - t) by ring, besselKernel_neg]
  simp only [RCLike.re_to_complex, Complex.sub_re, Complex.ofReal_re]
  ring_nf

/-- The inner product with a Riesz vector is the transform `∫ v η e^{(ti) L}`. -/
theorem lineMid_riesz_eq_integral {s : ℝ} (hs1 : 1 < s) (η : PontryaginDual C𝔽) (t : ℝ)
    (v : W(s)) :
    ⟪lineSobRiesz hs1 η t, v⟫_ℂ =
      ∫ g, v g * ((η g : ℂ) * Complex.exp (((t : ℂ) * Complex.I) * (L g : ℂ))) ∂μ𝔽 := by
  rw [lineSobRiesz_inner]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  dsimp only
  rw [lineTwo_jet_eq]
  congr 3
  push_cast
  ring

/-- The inner product of a real combination `a (x - y) + b (x + y)` with a vector. -/
theorem lineMid_inner_comb_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a b : ℝ) (x y w : E) :
    ⟪((a : ℝ) : ℂ) • (x - y) + ((b : ℝ) : ℂ) • (x + y), w⟫_ℂ =
      (a : ℂ) * (⟪x, w⟫_ℂ - ⟪y, w⟫_ℂ) + (b : ℂ) * (⟪x, w⟫_ℂ + ⟪y, w⟫_ℂ) := by
  rw [inner_add_left, inner_smul_left, inner_smul_left, inner_sub_left, inner_add_left,
    Complex.conj_ofReal, Complex.conj_ofReal]

/-- The transform `t ↦ ⟨R_t, g⟩` of the dipole competitor
`g = (R_γ - R_{γ+h}) / J + c₊ (R_γ + R_{γ+h})`:
`t ↦ (k(t-γ) - k(t-γ-h)) / (2(k(0) - k(h))) + (k(t-γ) + k(t-γ-h)) / (2(k(0) + k(h)))`,
which is `1` at `γ` and `0` at `γ + h` (`lineMidDipole_self`, `lineMidDipole_shift`). -/
def lineMidDipole (σ h γ t : ℝ) : ℝ :=
  (2 * (besselKernel σ 0 - besselKernel σ h))⁻¹ *
      (besselKernel σ (t - γ) - besselKernel σ (t - γ - h)) +
    (2 * (besselKernel σ 0 + besselKernel σ h))⁻¹ *
      (besselKernel σ (t - γ) + besselKernel σ (t - γ - h))

set_option maxHeartbeats 800000 in
/-- The competitor (Lemma 2.1 of the proof on #7406). At width zero and order `1 < s ≤ 3`, there are
`Ce, Cs ≥ 0`, depending on `s` and `δ` only, with the following property. Let `j, j'` be jets of
one type at ordinates `γ ≠ γ' = γ + h` with `|h| ≤ δ/4`, every other jet of that type at distance
at least `δ` from `γ`. Then `k(0) > k(h)`, and there is a vector `v` whose transform is the cut-off
dipole `χ(t - γ - h/2) · lineMidDipole` and whose distance to the lift `u = S_a x_j` satisfies
`‖u - v‖² ≤ (2 c k(0))⁻¹ + (2π c)⁻¹ (Ce |h| / (2(k(0) - k(h))) + Cs / (2 k(0)))²`. -/
theorem lineMid_lift (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0) (hs : 0 ≤ s)
    (hs1 : 1 < s) (hs3 : s ≤ 3)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a 0 s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Ce Cs : ℝ, 0 ≤ Ce ∧ 0 ≤ Cs ∧ ∀ j j' : SpectralStripJetIndex χ a 0 s,
      j'.val.1 = j.val.1 → j'.val.2.2.1 ≠ j.val.2.2.1 →
      |j'.val.2.2.1 - j.val.2.2.1| ≤ δ / 4 →
      (∀ l : SpectralStripJetIndex χ a 0 s, l.val.1 = j.val.1 → l.val.2.2.1 ≠ j.val.2.2.1 →
        l.val.2.2.1 ≠ j'.val.2.2.1 → δ ≤ |l.val.2.2.1 - j.val.2.2.1|) →
      0 < besselKernel (s / 2) 0 - besselKernel (s / 2) (j'.val.2.2.1 - j.val.2.2.1) ∧
      ∃ v : W(s),
        (∀ t : ℝ, ⟪lineSobRiesz hs1 (χ j.val.1) t, v⟫_ℂ =
          ((lineMidBump hδ (t - j.val.2.2.1 - (j'.val.2.2.1 - j.val.2.2.1) / 2) *
            lineMidDipole (s / 2) (j'.val.2.2.1 - j.val.2.2.1) j.val.2.2.1 t : ℝ) : ℂ)) ∧
        ⟪lineSobRiesz hs1 (χ j.val.1) j.val.2.2.1,
          ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val - v⟫_ℂ = 0 ∧
        ⟪lineSobRiesz hs1 (χ j.val.1) j'.val.2.2.1,
          ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val - v⟫_ℂ = 0 ∧
        ‖((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val - v‖ ^ 2 ≤
          (2 * (lineTwoScalar F : ℝ) * besselKernel (s / 2) 0)⁻¹ +
            (2 * Real.pi * (lineTwoScalar F : ℝ))⁻¹ *
              (Ce * |j'.val.2.2.1 - j.val.2.2.1| *
                  (2 * (besselKernel (s / 2) 0 -
                    besselKernel (s / 2) (j'.val.2.2.1 - j.val.2.2.1)))⁻¹ +
                Cs * (2 * besselKernel (s / 2) 0)⁻¹) ^ 2 := by
  have hσ : 1 / 2 < s / 2 := by linarith
  obtain ⟨Ce, Cs, hCe, hCs, hC⟩ := lineMidTail_bounds hσ hδ
  refine ⟨Ce, Cs, hCe, hCs, fun j j' hsame hne hclose hiso ↦ ?_⟩
  -- Notation.
  set γ := j.val.2.2.1 with hγ
  set γ' := j'.val.2.2.1 with hγ'
  set h := γ' - γ with hh
  set ω := j.val.1 with hω
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (lineTwoScalar F : ℝ) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = besselKernel (s / 2) := ⟨_, rfl⟩
  rw [← hcdef, ← hk]
  have hc : 0 < c := hcdef ▸ lineTwoScalar_pos
  have hk0 : 0 < k 0 := hk ▸ besselKernel_pos hσ 0
  have hkh : 0 < k h := hk ▸ besselKernel_pos hσ h
  have hh0 : 0 < |h| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨R, hR⟩ : ∃ R : ℝ → W(s), R = lineSobRiesz hs1 (χ ω) := ⟨_, rfl⟩
  set N := globalThetaSobolev F a hI hs with hN
  obtain ⟨u, hu⟩ : ∃ u : W(s), u = (N.quotientEquivOrthogonal (x j)).val := ⟨_, rfl⟩
  have huN : u ∈ Nᗮ := hu ▸ (N.quotientEquivOrthogonal (x j)).property
  have hsec : N.mkQ u = x j := by
    rw [hu]
    exact (N.quotientEquivOrthogonal_symm_eq_mk _
      (N.quotientEquivOrthogonal (x j)).property).symm.trans
      (N.quotientEquivOrthogonal.symm_apply_apply (x j))
  rw [← hu]
  have hcoord (l : SpectralStripJetIndex χ a 0 s) (v : W(s)) :
      f l (N.mkQ v) = ⟪lineSobRiesz hs1 (χ l.val.1) l.val.2.2.1, v⟫_ℂ := by
    rw [lineSob_functional_apply a hα hI hs hs3 χ l (f l) (hb.2 l) v, ← lineSobRiesz_inner hs1]
  have hident (l l' : SpectralStripJetIndex χ a 0 s) (h1 : l.val.1 = l'.val.1)
      (h2 : l.val.2.2.1 = l'.val.2.2.1) : l = l' := by
    obtain ⟨hl0, hlo, -⟩ := spectralStripJet_data_line χ hs3 l
    obtain ⟨hl0', hlo', -⟩ := spectralStripJet_data_line χ hs3 l'
    exact Subtype.ext (Prod.ext h1 (Prod.ext (hl0.trans hl0'.symm)
      (Prod.ext h2 (hlo.trans hlo'.symm))))
  have hjj' : j ≠ j' := by
    intro hj
    apply hne
    rw [hγ', hγ, hj]
  have hF1 : ⟪R γ, u⟫_ℂ = 1 := by
    rw [hR, ← hcoord j u, hsec, hb.1.1 j]
  have hF0 : ⟪R γ', u⟫_ℂ = 0 := by
    have h1 := hcoord j' u
    rw [hsec, hb.1.2.1 j j' hjj', hsame] at h1
    rw [hR]
    exact h1.symm
  have hG (p q : ℝ) : ⟪R p, R q⟫_ℂ = ((c * k (p - q) : ℝ) : ℂ) := by
    rw [hcdef, hk, hR]; exact lineMid_riesz_inner hs1 _ p q
  -- `k(0) > k(h)`: the pairing of `R_γ - R_{γ'}` with `u` is one.
  have hone : (1 : ℝ) ≤ ‖R γ - R γ'‖ * ‖u‖ := by
    have h1 := norm_inner_le_norm (𝕜 := ℂ) (R γ - R γ') u
    rwa [inner_sub_left, hF1, hF0, sub_zero, norm_one] at h1
  have hRR : ‖R γ - R γ'‖ ^ 2 = 2 * c * (k 0 - k h) := by
    rw [hcdef, hk, hR, lineMid_riesz_sub_norm_sq, show γ - γ' = -h by rw [hh]; ring,
      besselKernel_neg]
  have hD : 0 < k 0 - k h := by
    have h1 : 0 < ‖R γ - R γ'‖ := by
      by_contra h0
      push Not at h0
      have : ‖R γ - R γ'‖ * ‖u‖ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h0 (norm_nonneg _) |>.trans le_rfl
      linarith
    have h2 : 0 < 2 * c * (k 0 - k h) := by rw [← hRR]; positivity
    have : 0 < 2 * c := by positivity
    exact pos_of_mul_pos_right h2 this.le
  refine ⟨hD, ?_⟩
  have hS : 0 < k 0 + k h := by linarith
  set A : ℝ := (2 * (k 0 - k h))⁻¹ with hA
  set Bc : ℝ := (2 * (k 0 + k h))⁻¹ with hBc
  have hA0 : 0 < A := by positivity
  have hBc0 : 0 < Bc := by positivity
  set dip : ℝ → ℝ := lineMidDipole (s / 2) h γ with hdip
  have hdipγ : dip γ = 1 := by
    simp only [hdip, lineMidDipole, sub_self, zero_sub, besselKernel_neg]
    rw [← hk]
    field_simp
    ring
  have hdipγ' : dip γ' = 0 := by
    simp only [hdip, lineMidDipole, show γ' - γ = h from rfl, sub_self]
    rw [← hk]
    field_simp
    ring
  -- The cutoff is one at `γ` and `γ'`.
  have hβγ : lineMidBump hδ (γ - γ - h / 2) = 1 := by
    rw [sub_self]
    exact lineMidBump_eq_one hδ hclose (by
      rw [zero_sub, abs_neg, abs_div, abs_two]; linarith)
  have hβγ' : lineMidBump hδ (γ' - γ - h / 2) = 1 := by
    rw [show γ' - γ = h from rfl]
    exact lineMidBump_eq_one hδ hclose (by
      rw [show h - h / 2 = h / 2 by ring, abs_div, abs_two]; linarith)
  -- The tail and its inverse transform.
  set ψ := lineMidTail (s / 2) hδ h A Bc γ with hψ
  have hψt (t : ℝ) : ψ t = (((1 - lineMidBump hδ (t - γ - h / 2)) * dip t : ℝ) : ℂ) := by
    subst hk; rfl
  obtain ⟨hψc, hψi, hψ2, hψQ⟩ := hC h A Bc γ hh0 hclose
  obtain ⟨hUi, hUinv, hUwi, hUw⟩ := weighted_plancherel_two hψc hψi hψ2
  set U := angularInvFourier ψ with hU
  set E : ℝ → ℂ := fun τ ↦ ((c⁻¹ : ℝ) : ℂ) * U τ with hE
  have hEm : Measurable E :=
    measurable_const.mul (measurable_angularInvFourier hψc.continuous.measurable)
  have hwle (τ : ℝ) : intervalSobolevDensity (-0) 0 s τ ≤ (1 + τ ^ 2) ^ 2 := by
    rw [lineSob_density]
    calc (1 + τ ^ 2) ^ (s / 2) ≤ (1 + τ ^ 2) ^ ((2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg τ]) (by push_cast; linarith)
      _ = (1 + τ ^ 2) ^ 2 := Real.rpow_natCast _ 2
  have hEpt (τ : ℝ) : ‖E τ‖ ^ 2 * intervalSobolevDensity (-0) 0 s τ ≤
      (c⁻¹) ^ 2 * (‖U τ‖ ^ 2 * (1 + τ ^ 2) ^ 2) := by
    have hn : ‖E τ‖ = c⁻¹ * ‖U τ‖ := by
      rw [hE, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    rw [hn, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hwle τ) (sq_nonneg _))
      (sq_nonneg _)
  have hEi : Integrable (fun τ ↦ ‖E τ‖ ^ 2 * intervalSobolevDensity (-0) 0 s τ) := by
    refine (hUwi.const_mul ((c⁻¹) ^ 2)).mono'
      ((hEm.norm.pow_const 2).mul (stripSpacing_density_measurable 0 s)).aestronglyMeasurable
      (ae_of_all _ fun τ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
      (le_of_lt (by rw [lineSob_density]; positivity)))]
    exact hEpt τ
  obtain ⟨e, he⟩ : ∃ e : W(s), e = stripVec (α := 0) (χ ω) E hEm hEi := ⟨_, rfl⟩
  have hae : (e : C𝔽 → ℂ) =ᵐ[μ𝔽] fun y ↦ star ((χ ω) y : ℂ) * E (L y) := by
    rw [he]; exact stripVec_ae (χ ω) E hEm hEi
  have he_pair (t : ℝ) : ⟪R t, e⟫_ℂ = ψ t := by
    rw [hR, lineSobRiesz_inner, lineTwo_jet_pairing (χ ω) t e E hEm hae]
    have h1 : ∫ τ, E τ * Complex.exp (↑(t * τ) * Complex.I) =
        ((c⁻¹ : ℝ) : ℂ) * ∫ τ, U τ * Complex.exp (↑(t * τ) * Complex.I) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
      simp only [hE]
      ring
    rw [h1, hU, hUinv t, ← mul_assoc, ← hcdef]
    have : (c : ℂ) * ((c⁻¹ : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne')]
    rw [this, one_mul]
  have he_other (l : PontryaginDual (ideleClassNorm F).ker) (hl : l ≠ ω) (t : ℝ) :
      ⟪lineSobRiesz hs1 (χ l) t, e⟫_ℂ = 0 := by
    obtain ⟨κ, hκ⟩ := lineMid_exists_ne χ hχ hl
    rw [lineSobRiesz_inner]
    calc ∫ g, e g * spectralZeroJet (χ l) 0 t 0 g ∂μ𝔽 =
          ∫ g, star ((χ ω) g : ℂ) * (fun τ ↦ E τ * Complex.exp (↑(t * τ) * Complex.I)) (L g) *
            ((χ l) g : ℂ) ∂μ𝔽 := by
          refine integral_congr_ae (hae.mono fun g hg ↦ ?_)
          dsimp only at hg ⊢
          rw [hg, lineTwo_jet_eq]
          ring
      _ = 0 := lineMid_integral_orthogonal κ (Ne.symm hκ)
          (fun τ ↦ E τ * Complex.exp (↑(t * τ) * Complex.I))
  -- The dipole.
  obtain ⟨g, hg⟩ : ∃ g : W(s),
      g = ((A / c : ℝ) : ℂ) • (R γ - R γ') + ((Bc / c : ℝ) : ℂ) • (R γ + R γ') := ⟨_, rfl⟩
  have hg_pair (t : ℝ) : ⟪R t, g⟫_ℂ = (dip t : ℂ) := by
    rw [hg, inner_add_right, inner_smul_right, inner_smul_right, inner_sub_right, inner_add_right]
    simp only [hG]
    simp only [hdip, lineMidDipole, ← hk, ← hA, ← hBc, show t - γ - h = t - γ' by rw [hh]; ring]
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    push_cast
    field_simp
  have hg_other (l : PontryaginDual (ideleClassNorm F).ker) (hl : l ≠ ω) (t : ℝ) :
      ⟪lineSobRiesz hs1 (χ l) t, g⟫_ℂ = 0 := by
    obtain ⟨κ, hκ⟩ := lineMid_exists_ne χ hχ hl
    rw [hg, inner_add_right, inner_smul_right, inner_smul_right, inner_sub_right, inner_add_right,
      hR, lineSobRiesz_inner_of_ne hs1 κ hκ, lineSobRiesz_inner_of_ne hs1 κ hκ]
    simp
  -- The competitor.
  obtain ⟨v, hv⟩ : ∃ v : W(s), v = g - e := ⟨_, rfl⟩
  have hv_pair (t : ℝ) : ⟪R t, v⟫_ℂ =
      ((lineMidBump hδ (t - γ - h / 2) * dip t : ℝ) : ℂ) := by
    rw [hv, inner_sub_right, hg_pair, he_pair, hψt]
    push_cast
    ring
  refine ⟨v, by rw [← hR]; exact hv_pair, ?_, ?_, ?_⟩
  · rw [← hR, inner_sub_right, hF1, hv_pair, hβγ, hdipγ]
    simp
  · rw [← hR, inner_sub_right, hF0, hv_pair, hβγ', hdipγ']
    simp
  -- Its coordinates are those of `x j`.
  have hq : N.mkQ v = x j := by
    refine lineMid_eq_of_coords x f hb.1 fun l ↦ ?_
    rw [hcoord l v]
    by_cases hl : l.val.1 = ω
    · have hRl : lineSobRiesz hs1 (χ l.val.1) l.val.2.2.1 = R l.val.2.2.1 := by rw [hR, hl]
      rw [hRl, hv_pair]
      by_cases h1 : l.val.2.2.1 = γ
      · rw [hident l j hl h1, hb.1.1 j, ← hγ, hβγ, hdipγ]
        simp
      · by_cases h2 : l.val.2.2.1 = γ'
        · have hlj' : l = j' := hident l j' (hl.trans hsame.symm) h2
          rw [hlj', hb.1.2.1 j j' hjj', ← hγ', hβγ', hdipγ']
          simp
        · have hfar := hiso l hl h1 h2
          rw [show lineMidBump hδ (l.val.2.2.1 - γ - h / 2) = 0 from
              lineMidBump_eq_zero hδ hclose hfar,
            hb.1.2.1 j l (fun h ↦ h1 (by rw [← h]))]
          simp
    · rw [hv, inner_sub_right, hg_other _ hl, he_other _ hl, sub_zero,
        hb.1.2.1 j l (fun h ↦ hl (by rw [← h]))]
  -- Pythagoras for the minimal lift.
  have hmem : v - u ∈ N := by
    rw [← Submodule.Quotient.eq N]
    exact hq.trans hsec.symm
  have horth : ⟪u, v - u⟫_ℂ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hmem huN
  have hpyth : ‖v‖ ^ 2 = ‖u‖ ^ 2 + ‖v - u‖ ^ 2 := by
    have h1 := @norm_add_sq ℂ _ _ _ _ u (v - u)
    rwa [add_sub_cancel, horth, map_zero, mul_zero, add_zero] at h1
  -- `‖v‖² = ‖g‖² + ‖e‖²`, `‖g‖² = (A + Bc)/c`.
  have hψγ : ψ γ = 0 := by rw [hψt, hβγ]; simp
  have hψγ' : ψ γ' = 0 := by rw [hψt, hβγ']; simp
  have hge : ⟪g, e⟫_ℂ = 0 := by
    rw [hg, inner_add_left, inner_smul_left, inner_smul_left, inner_sub_left, inner_add_left,
      he_pair, he_pair, hψγ, hψγ']
    simp
  have hgg : ‖g‖ ^ 2 = A / c + Bc / c := by
    have h1 : ⟪g, g⟫_ℂ = (((A / c) + (Bc / c) : ℝ) : ℂ) := by
      have h2 := lineMid_inner_comb_left (A / c) (Bc / c) (R γ) (R γ') g
      rw [← hg, hg_pair γ, hg_pair γ', hdipγ, hdipγ'] at h2
      rw [h2]
      push_cast
      ring
    rw [@norm_sq_eq_re_inner ℂ, h1, RCLike.re_to_complex, Complex.ofReal_re]
  have hvv : ‖v‖ ^ 2 = A / c + Bc / c + ‖e‖ ^ 2 := by
    rw [hv, @norm_sub_sq ℂ, hge, map_zero, mul_zero, sub_zero, hgg]
  -- `‖u‖² ≥ A / c`.
  have huu : A / c ≤ ‖u‖ ^ 2 := by
    have h1 : (1 : ℝ) ≤ ‖R γ - R γ'‖ ^ 2 * ‖u‖ ^ 2 := by
      have := pow_le_pow_left₀ zero_le_one hone 2
      rwa [one_pow, mul_pow] at this
    rw [hRR] at h1
    generalize ‖u‖ ^ 2 = U at h1 ⊢
    rw [hA, div_le_iff₀ hc]
    have hD2 : 0 < 2 * (k 0 - k h) := mul_pos two_pos hD
    rw [inv_le_iff_one_le_mul₀ hD2]
    linarith only [h1]
  -- `‖e‖² ≤ (2π c)⁻¹ (A Ce |h| + Bc Cs)²`.
  have hee : ‖e‖ ^ 2 ≤ (2 * Real.pi * c)⁻¹ * (Ce * |h| * A + Cs * (2 * k 0)⁻¹) ^ 2 := by
    rw [he, stripVec_norm_sq, ← hcdef]
    have h1 : ∫ τ, ‖E τ‖ ^ 2 * intervalSobolevDensity (-0) 0 s τ ≤
        (c⁻¹) ^ 2 * ∫ τ, ‖U τ‖ ^ 2 * (1 + τ ^ 2) ^ 2 := by
      rw [← integral_const_mul]
      exact integral_mono hEi (hUwi.const_mul _) hEpt
    rw [hU, hUw] at h1
    have hQ := hψQ
    rw [abs_of_pos hA0, abs_of_pos hBc0] at hQ
    have hBle : Bc ≤ (2 * k 0)⁻¹ := by
      rw [hBc]; exact inv_anti₀ (mul_pos two_pos hk0) (by linarith only [hkh])
    have hQ' : (∫ t, ‖ψ t‖ ^ 2) + 2 * (∫ t, ‖deriv ψ t‖ ^ 2) +
        (∫ t, ‖iteratedDeriv 2 ψ t‖ ^ 2) ≤ (Ce * |h| * A + Cs * (2 * k 0)⁻¹) ^ 2 := by
      refine hQ.trans (pow_le_pow_left₀ (add_nonneg (mul_nonneg (mul_nonneg hA0.le hCe)
        (abs_nonneg _)) (mul_nonneg hBc0.le hCs)) ?_ 2)
      have : Bc * Cs ≤ Cs * (2 * k 0)⁻¹ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hBle hCs
      linarith only [this]
    calc c * ∫ τ, ‖E τ‖ ^ 2 * intervalSobolevDensity (-0) 0 s τ ≤
          c * ((c⁻¹) ^ 2 * ((2 * Real.pi)⁻¹ * ((∫ ξ, ‖ψ ξ‖ ^ 2) +
            2 * (∫ ξ, ‖deriv ψ ξ‖ ^ 2) + ∫ ξ, ‖iteratedDeriv 2 ψ ξ‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left h1 hc.le
      _ ≤ c * ((c⁻¹) ^ 2 * ((2 * Real.pi)⁻¹ * (Ce * |h| * A + Cs * (2 * k 0)⁻¹) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ'
            (by positivity)) (sq_nonneg _)) hc.le
      _ = (2 * Real.pi * c)⁻¹ * (Ce * |h| * A + Cs * (2 * k 0)⁻¹) ^ 2 := by
          have hc0 : c ≠ 0 := hc.ne'
          field_simp
  -- Conclusion.
  have hBc' : Bc / c ≤ (2 * c * k 0)⁻¹ := by
    rw [hBc, div_eq_mul_inv, ← mul_inv, mul_comm (2 * (k 0 + k h)) c]
    exact inv_anti₀ (mul_pos (mul_pos two_pos hc) hk0) (by nlinarith only [mul_pos hc hkh])
  rw [norm_sub_rev]
  have : ‖v - u‖ ^ 2 ≤ Bc / c + ‖e‖ ^ 2 := by linarith only [hpyth, hvv, huu]
  calc ‖v - u‖ ^ 2 ≤ Bc / c + ‖e‖ ^ 2 := this
    _ ≤ (2 * c * k 0)⁻¹ + (2 * Real.pi * c)⁻¹ * (Ce * |h| * A + Cs * (2 * k 0)⁻¹) ^ 2 :=
        add_le_add hBc' hee


/-- The dipole is one at `γ`. -/
theorem lineMidDipole_self {σ h : ℝ} (γ : ℝ) (hD : besselKernel σ 0 - besselKernel σ h ≠ 0)
    (hS : besselKernel σ 0 + besselKernel σ h ≠ 0) : lineMidDipole σ h γ γ = 1 := by
  simp only [lineMidDipole, sub_self, zero_sub, besselKernel_neg]
  field_simp
  ring

/-- The dipole vanishes at `γ + h`. -/
theorem lineMidDipole_shift {σ h : ℝ} (γ : ℝ) (hD : besselKernel σ 0 - besselKernel σ h ≠ 0)
    (hS : besselKernel σ 0 + besselKernel σ h ≠ 0) : lineMidDipole σ h γ (γ + h) = 0 := by
  simp only [lineMidDipole, add_sub_cancel_left, sub_self]
  field_simp
  ring

/-- Beyond `γ`, on the side away from `γ + h`, the dipole is at least
`(k(a) - k(a + |h|)) / (2(k(0) - k(h)))`, where `a = |t - γ|`. -/
theorem lineMidDipole_ge_far {σ h γ t : ℝ} (hσ : 1 / 2 < σ) (ht : (t - γ) * h ≤ 0) :
    (2 * (besselKernel σ 0 - besselKernel σ h))⁻¹ *
        (besselKernel σ |t - γ| - besselKernel σ (|t - γ| + |h|)) ≤ lineMidDipole σ h γ t := by
  have habs : |t - γ - h| = |t - γ| + |h| := by
    rw [sub_eq_add_neg (t - γ) h, lineMid_abs_add_of_mul_nonneg (by nlinarith), abs_neg]
  have h1 : besselKernel σ (t - γ) = besselKernel σ |t - γ| := (lineMid_besselKernel_abs σ _).symm
  have h2 : besselKernel σ (t - γ - h) = besselKernel σ (|t - γ| + |h|) := by
    rw [← habs, lineMid_besselKernel_abs]
  unfold lineMidDipole
  rw [h1, h2]
  have hp : 0 ≤ (2 * (besselKernel σ 0 + besselKernel σ h))⁻¹ *
      (besselKernel σ |t - γ| + besselKernel σ (|t - γ| + |h|)) :=
    mul_nonneg (inv_nonneg.mpr (by linarith [besselKernel_pos hσ 0, besselKernel_pos hσ h]))
      (add_nonneg (besselKernel_pos hσ _).le (besselKernel_pos hσ _).le)
  linarith

/-- Beyond `γ + h`, on the side away from `γ`, the dipole has modulus at least
`(k(a) - k(a + |h|)) / (2(k(0) - k(h))) - 1`, where `a = |t - γ - h|`. -/
theorem lineMidDipole_ge_near {σ h γ t : ℝ} (hσ : 1 / 2 < σ) (ht : 0 ≤ (t - γ - h) * h) :
    (2 * (besselKernel σ 0 - besselKernel σ h))⁻¹ *
        (besselKernel σ |t - γ - h| - besselKernel σ (|t - γ - h| + |h|)) - 1 ≤
      |lineMidDipole σ h γ t| := by
  have habs : |t - γ| = |t - γ - h| + |h| := by
    calc |t - γ| = |(t - γ - h) + h| := by congr 1; ring
      _ = _ := lineMid_abs_add_of_mul_nonneg ht
  have h1 : besselKernel σ (t - γ) = besselKernel σ (|t - γ - h| + |h|) := by
    rw [← habs, lineMid_besselKernel_abs]
  have h2 : besselKernel σ (t - γ - h) = besselKernel σ |t - γ - h| :=
    (lineMid_besselKernel_abs σ _).symm
  have hk0 := besselKernel_pos hσ 0
  have hkh := besselKernel_pos hσ h
  have hle1 := besselKernel_le_besselKernel_zero hσ |t - γ - h|
  have hle2 := besselKernel_le_besselKernel_zero hσ (|t - γ - h| + |h|)
  have hpos1 := besselKernel_pos hσ |t - γ - h|
  have hpos2 := besselKernel_pos hσ (|t - γ - h| + |h|)
  have hS : (2 * (besselKernel σ 0 + besselKernel σ h))⁻¹ *
      (besselKernel σ (|t - γ - h| + |h|) + besselKernel σ |t - γ - h|) ≤ 1 := by
    rw [inv_mul_le_iff₀ (by linarith)]
    linarith
  unfold lineMidDipole
  rw [h1, h2]
  refine le_trans ?_ (neg_le_abs _)
  linarith

/-- The Mellin transform on the line of the output `A(φ) u - M(γ) u` is `(M(t) - M(γ))` times
that of `u`, and it is bounded by the norm of the output times the norm of a Riesz vector. -/
theorem lineMid_output_le {s : ℝ} (hI : (-0 : ℝ) ≤ 0) (hs : 0 ≤ s) (hs1 : 1 < s)
    (φ : BruhatCompactSupport C𝔽) (ψ : PontryaginDual C𝔽) (γ t : ℝ) (u : W(s)) :
    ‖(lineMellin ψ φ t - lineMellin ψ φ γ) *
        ∫ g, u g * ((ψ g : ℂ) * Complex.exp (((t : ℂ) * Complex.I) * (L g : ℂ))) ∂μ𝔽‖ ≤
      Real.sqrt ((lineTwoScalar F : ℝ) * ∫ τ, (intervalSobolevDensity (-0) 0 s τ)⁻¹) *
        ‖hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 s hI hs φ u -
          lineMellin ψ φ γ • u‖ := by
  have hre : ((t : ℂ) * Complex.I).re = 0 := by simp
  have hw : Integrable (fun τ : ℝ ↦ Real.exp (2 * ((t : ℂ) * Complex.I).re * τ) *
      (intervalSobolevDensity (-0) 0 s τ)⁻¹) := by
    simp only [hre, mul_zero, zero_mul, Real.exp_zero, one_mul]
    exact stripSpacing_line_integrable hs1
  obtain ⟨r, hrn, hr⟩ := stripSpacing_riesz_exp_of_integrable (F := F) (α := 0) (s := s) ψ hw
  simp only [hre, mul_zero, zero_mul, Real.exp_zero, one_mul] at hrn
  obtain ⟨Au, hAu⟩ : ∃ Au : W(s),
      Au = hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-0) 0 s hI hs φ u := ⟨_, rfl⟩
  have hconv : ∫ g, Au g * ((ψ g : ℂ) * Complex.exp (((t : ℂ) * Complex.I) * (L g : ℂ))) ∂μ𝔽 =
      lineMellin ψ φ t *
        ∫ g, u g * ((ψ g : ℂ) * Complex.exp (((t : ℂ) * Complex.I) * (L g : ℂ))) ∂μ𝔽 := by
    rw [hAu]; exact stripSpacing_conv_of_integrable hI hs φ ψ hw u
  have hY : ⟪r, Au - lineMellin ψ φ γ • u⟫_ℂ = (lineMellin ψ φ t - lineMellin ψ φ γ) *
      ∫ g, u g * ((ψ g : ℂ) * Complex.exp (((t : ℂ) * Complex.I) * (L g : ℂ))) ∂μ𝔽 := by
    rw [inner_sub_right, inner_smul_right, (hr Au).2, (hr u).2, hconv]
    ring
  rw [← hY, ← hAu, ← hrn]
  exact norm_inner_le_norm _ _

/-- At width zero and order `1 < s ≤ 3`, the functional of a jet, pulled back to `W`, has norm at
least `(c ∫ (1 + τ²)^{-s/2})^{1/2}`, the norm of its Riesz vector. -/
theorem lineMid_jet_norm_ge (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0) (hs : 0 ≤ s)
    (hs1 : 1 < s) (hs3 : s ≤ 3)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (f : SpectralStripJetIndex χ a 0 s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hf : ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (j : SpectralStripJetIndex χ a 0 s) :
    Real.sqrt ((lineTwoScalar F : ℝ) * ∫ τ, (intervalSobolevDensity (-0) 0 s τ)⁻¹) ≤
      ‖(f j).comp (globalThetaSobolev F a hI hs).mkQL‖ := by
  obtain ⟨hj0, hjo, -⟩ := spectralStripJet_data_line χ hs3 j
  have hint : Integrable (fun τ : ℝ ↦ Real.exp (2 * j.val.2.1 * τ) *
      (intervalSobolevDensity (-0) 0 s τ)⁻¹) := by
    rw [hj0]
    simp only [mul_zero, zero_mul, Real.exp_zero, one_mul]
    exact stripSpacing_line_integrable hs1
  have h := stripSpacing_jet_norm_ge_of_integrable a hα hI hs χ f hf j hjo hint
  rw [hj0] at h
  simpa only [mul_zero, zero_mul, Real.exp_zero, one_mul] using h


set_option maxHeartbeats 800000 in
/-- Growth of the transform of the lift outside a close pair (Lemmas 3.1 and 3.2 of the proof on
#7406). At width zero and order `2 < s < 3` there are `c_G, A₁, a₀ > 0`, depending on `s` and `δ`
only, with the following property. Let `j, j'` be jets of one type at ordinates `γ ≠ γ'` with `|γ' -
γ| ≤ δ/4`, and every other jet of that type at distance at least `δ` from `γ`. Then the transform
`F(t) = ∫ S_a x_j · χ_ω e^{(ti) L}` satisfies `|F(t)| ≥ c_G (a / |γ' - γ|)^{s-2}` at every `t` at
distance `a ∈ [A₁ |γ' - γ|, a₀]` beyond `γ` (on the side away from `γ'`), and likewise beyond `γ'`.
-/
theorem lineMid_growth (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0) (hs : 0 ≤ s)
    (hs2 : 2 < s) (hs3 : s < 3)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a 0 s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ cG A₁ a₀ : ℝ, 0 < cG ∧ 0 < A₁ ∧ 0 < a₀ ∧ ∀ j j' : SpectralStripJetIndex χ a 0 s,
      j'.val.1 = j.val.1 → j'.val.2.2.1 ≠ j.val.2.2.1 →
      |j'.val.2.2.1 - j.val.2.2.1| ≤ δ / 4 →
      (∀ l : SpectralStripJetIndex χ a 0 s, l.val.1 = j.val.1 → l.val.2.2.1 ≠ j.val.2.2.1 →
        l.val.2.2.1 ≠ j'.val.2.2.1 → δ ≤ |l.val.2.2.1 - j.val.2.2.1|) →
      (∀ t : ℝ, (t - j.val.2.2.1) * (j'.val.2.2.1 - j.val.2.2.1) ≤ 0 →
        A₁ * |j'.val.2.2.1 - j.val.2.2.1| ≤ |t - j.val.2.2.1| → |t - j.val.2.2.1| ≤ a₀ →
        cG * (|t - j.val.2.2.1| / |j'.val.2.2.1 - j.val.2.2.1|) ^ (s - 2) ≤
          ‖∫ g, ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val g *
            (((χ j.val.1) g : ℂ) * Complex.exp (((t : ℂ) * Complex.I) * (L g : ℂ))) ∂μ𝔽‖) ∧
      (∀ t : ℝ, 0 ≤ (t - j'.val.2.2.1) * (j'.val.2.2.1 - j.val.2.2.1) →
        A₁ * |j'.val.2.2.1 - j.val.2.2.1| ≤ |t - j'.val.2.2.1| → |t - j'.val.2.2.1| ≤ a₀ →
        cG * (|t - j'.val.2.2.1| / |j'.val.2.2.1 - j.val.2.2.1|) ^ (s - 2) ≤
          ‖∫ g, ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val g *
            (((χ j.val.1) g : ℂ) * Complex.exp (((t : ℂ) * Complex.I) * (L g : ℂ))) ∂μ𝔽‖) := by
  have hs1 : 1 < s := by linarith
  have hσ : 1 / 2 < s / 2 := by linarith
  obtain ⟨C₂, hC₂, hK2⟩ := besselKernel_zero_sub_le hσ (by linarith : s / 2 < 3 / 2)
  obtain ⟨c₁, hc₁, hK1⟩ := besselKernel_sub_shift_ge hσ (by linarith : s / 2 ≤ 3 / 2)
  obtain ⟨Ce, Cs, hCe, hCs, hlift⟩ := lineMid_lift a hα hI hs hs1 hs3.le χ hχ x f hb hδ
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = besselKernel (s / 2) := ⟨_, rfl⟩
  have hk0 : 0 < k 0 := hk ▸ besselKernel_pos hσ 0
  have hpe : 2 * (s / 2) - 1 = s - 1 := by ring
  have hpe' : 2 * (s / 2) - 2 = s - 2 := by ring
  set K := 1 + Real.sqrt C₂ * ((Real.sqrt (k 0))⁻¹ + (Real.sqrt Real.pi)⁻¹ * (Cs * (2 * k 0)⁻¹))
    with hKdef
  set Q := Real.sqrt C₂ * (Real.sqrt Real.pi)⁻¹ * Ce with hQdef
  have hK : 0 ≤ K := by positivity
  have hQ : 0 ≤ Q := by positivity
  obtain ⟨A₁, a₁, hA₁, ha₁, harith⟩ := lineMid_growth_arith hs2 hs3 hc₁ hC₂ hK hQ
  set a₀ := min (min (1 / 2) (δ / 8)) a₁ with ha₀
  have ha₀0 : 0 < a₀ := lt_min (lt_min (by norm_num) (by positivity)) ha₁
  refine ⟨c₁ / (4 * C₂), A₁, a₀, by positivity, by linarith, ha₀0,
    fun j j' hsame hne hclose hiso ↦ ?_⟩
  obtain ⟨hD, v, hv_pair, hvγ, hvγ', hdist⟩ := hlift j j' hsame hne hclose hiso
  rw [← hk] at hD hdist
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (lineTwoScalar F : ℝ) := ⟨_, rfl⟩
  rw [← hcdef] at hdist
  have hc : 0 < c := hcdef ▸ lineTwoScalar_pos
  set γ := j.val.2.2.1 with hγ
  set γ' := j'.val.2.2.1 with hγ'
  set h := γ' - γ with hh
  obtain ⟨R, hR⟩ : ∃ R : ℝ → W(s), R = lineSobRiesz hs1 (χ j.val.1) := ⟨_, rfl⟩
  rw [← hR] at hv_pair hvγ hvγ'
  obtain ⟨u, hu⟩ : ∃ u : W(s), u = ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal
      (x j)).val := ⟨_, rfl⟩
  rw [← hu] at hvγ hvγ' hdist
  rw [← hu]
  have hF (t : ℝ) : ∫ g, u g * (((χ j.val.1) g : ℂ) * Complex.exp (((t : ℂ) * Complex.I) *
      (L g : ℂ))) ∂μ𝔽 = ⟪R t, u⟫_ℂ := by
    rw [hR, lineMid_riesz_eq_integral]
  simp only [hF]
  have hη : 0 < |h| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set D := k 0 - k h with hDdef
  have hDle : D ≤ C₂ * |h| ^ (s - 1) := by
    have := hK2 h
    rw [← hk, hpe] at this
    exact this
  set W := Ce * |h| * (2 * D)⁻¹ + Cs * (2 * k 0)⁻¹ with hW
  have hW0 : 0 ≤ W := by positivity
  -- The error term.
  have herr (p t : ℝ) (hap : |t - p| ≤ 1) : ‖⟪R t - R p, u - v⟫_ℂ‖ ≤
      (K - 1) + Q * |t - p| ^ ((s - 1) / 2) * |h| / (2 * D) := by
    set ad := |t - p| with had
    have hRR : ‖R t - R p‖ ^ 2 = 2 * c * (k 0 - k (t - p)) := by
      rw [hR, hcdef, hk, lineMid_riesz_sub_norm_sq]
    have hka : k 0 - k (t - p) ≤ C₂ * ad ^ (s - 1) := by
      have := hK2 (t - p)
      rw [← hk, hpe] at this
      exact this
    have hka0 : 0 ≤ k 0 - k (t - p) := by
      rw [hk]; linarith [besselKernel_le_besselKernel_zero hσ (t - p)]
    have hap0 : 0 ≤ ad := abs_nonneg _
    have he : 0 ≤ (s - 1) / 2 := by linarith
    have hapow : ad ^ ((s - 1) / 2) ≤ 1 := Real.rpow_le_one hap0 hap he
    have hapow0 : 0 ≤ ad ^ ((s - 1) / 2) := Real.rpow_nonneg hap0 _
    have hsq : (ad ^ ((s - 1) / 2)) ^ 2 = ad ^ (s - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hap0]; congr 1; push_cast; ring
    -- `‖R t - R p‖ ‖u - v‖ ≤ √C₂ a^{(s-1)/2} (k(0)^{-1/2} + π^{-1/2} W)`.
    set β₀ := (Real.sqrt (k 0))⁻¹ with hβ₀
    set β₁ := (Real.sqrt Real.pi)⁻¹ with hβ₁
    have hβ₀sq : β₀ ^ 2 = (k 0)⁻¹ := by rw [hβ₀, inv_pow, Real.sq_sqrt hk0.le]
    have hβ₁sq : β₁ ^ 2 = Real.pi⁻¹ := by rw [hβ₁, inv_pow, Real.sq_sqrt Real.pi_pos.le]
    have hβ₀0 : 0 ≤ β₀ := by positivity
    have hβ₁0 : 0 ≤ β₁ := by positivity
    have hX : ‖R t - R p‖ * ‖u - v‖ ≤ Real.sqrt C₂ * ad ^ ((s - 1) / 2) * (β₀ + β₁ * W) := by
      have hr0 : 0 ≤ Real.sqrt C₂ * ad ^ ((s - 1) / 2) * (β₀ + β₁ * W) := by positivity
      refine (pow_le_pow_iff_left₀ (by positivity) hr0 two_ne_zero).mp ?_
      calc (‖R t - R p‖ * ‖u - v‖) ^ 2 = (2 * c * (k 0 - k (t - p))) * ‖u - v‖ ^ 2 := by
            rw [mul_pow, hRR]
        _ ≤ (2 * c * (C₂ * ad ^ (s - 1))) *
              ((2 * c * k 0)⁻¹ + (2 * Real.pi * c)⁻¹ * W ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hka (by positivity)) hdist (sq_nonneg _)
              (by positivity)
        _ = C₂ * ad ^ (s - 1) * ((k 0)⁻¹ + Real.pi⁻¹ * W ^ 2) := by
            field_simp
        _ ≤ C₂ * ad ^ (s - 1) * (β₀ + β₁ * W) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : (β₀ + β₁ * W) ^ 2 = β₀ ^ 2 + 2 * β₀ * β₁ * W + β₁ ^ 2 * W ^ 2 := by ring
            rw [this, hβ₀sq, hβ₁sq]
            have : 0 ≤ 2 * β₀ * β₁ * W := by positivity
            linarith only [this]
        _ = (Real.sqrt C₂ * ad ^ ((s - 1) / 2) * (β₀ + β₁ * W)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hC₂.le, hsq]
    have hinner := norm_inner_le_norm (𝕜 := ℂ) (R t - R p) (u - v)
    have hsplit : Real.sqrt C₂ * ad ^ ((s - 1) / 2) * (β₀ + β₁ * W) =
        ad ^ ((s - 1) / 2) * (Real.sqrt C₂ * (β₀ + β₁ * (Cs * (2 * k 0)⁻¹))) +
          Q * ad ^ ((s - 1) / 2) * |h| / (2 * D) := by
      rw [hW, hQdef, hβ₁]
      field_simp
      ring
    have hP0 : 0 ≤ Real.sqrt C₂ * (β₀ + β₁ * (Cs * (2 * k 0)⁻¹)) := by positivity
    have hKP : K - 1 = Real.sqrt C₂ * (β₀ + β₁ * (Cs * (2 * k 0)⁻¹)) := by
      rw [hKdef, hβ₀, hβ₁]; ring
    have hle : ad ^ ((s - 1) / 2) * (Real.sqrt C₂ * (β₀ + β₁ * (Cs * (2 * k 0)⁻¹))) ≤ K - 1 := by
      rw [hKP]; exact mul_le_of_le_one_left hP0 hapow
    linarith only [hinner, hX, hsplit, hle]
  -- The growth at one point.
  have key (p t : ℝ) (hp : ⟪R p, u - v⟫_ℂ = 0) (hβ : lineMidBump hδ (t - γ - h / 2) = 1)
      (hA : A₁ * |h| ≤ |t - p|) (ha : |t - p| ≤ a₀)
      (hdip : (2 * D)⁻¹ * (k |t - p| - k (|t - p| + |h|)) - 1 ≤
        |lineMidDipole (s / 2) h γ t|) :
      c₁ / (4 * C₂) * (|t - p| / |h|) ^ (s - 2) ≤ ‖⟪R t, u⟫_ℂ‖ := by
    set ad := |t - p| with had
    have ha1 : ad ≤ 1 / 2 := ha.trans ((min_le_left _ _).trans (min_le_left _ _))
    have haa : ad ≤ a₁ := ha.trans (min_le_right _ _)
    have hηa : |h| ≤ ad := (le_mul_of_one_le_left hη.le hA₁).trans hA
    have hsplit : ⟪R t, u⟫_ℂ = ⟪R t, v⟫_ℂ + ⟪R t - R p, u - v⟫_ℂ := by
      rw [inner_sub_left, hp, sub_zero, inner_sub_right]
      ring
    have hv : ‖⟪R t, v⟫_ℂ‖ = |lineMidDipole (s / 2) h γ t| := by
      rw [hv_pair, hβ, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hG : c₁ * |h| * ad ^ (s - 2) / (2 * D) ≤ (2 * D)⁻¹ * (k ad - k (ad + |h|)) := by
      have h1 := hK1 ad |h| hη hηa ha1
      rw [← hk, hpe'] at h1
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have herr' := herr p t (ha1.trans (by norm_num))
    have hmain := harith |h| ad D ((2 * D)⁻¹ * (k ad - k (ad + |h|)))
      (1 + ‖⟪R t - R p, u - v⟫_ℂ‖) hη hD hDle hA haa hG (by linarith only [herr'])
    have htri : ‖⟪R t, v⟫_ℂ‖ ≤ ‖⟪R t, u⟫_ℂ‖ + ‖⟪R t - R p, u - v⟫_ℂ‖ := by
      have h1 := norm_sub_le (⟪R t, u⟫_ℂ) (⟪R t - R p, u - v⟫_ℂ)
      have h2 : ⟪R t, u⟫_ℂ - ⟪R t - R p, u - v⟫_ℂ = ⟪R t, v⟫_ℂ := by
        rw [hsplit, add_sub_cancel_right]
      rwa [h2] at h1
    linarith only [hmain, htri, hv, hdip]
  have hβ_far (t : ℝ) (ht : (t - γ) * h ≤ 0) (ha : |t - γ| ≤ a₀) :
      lineMidBump hδ (t - γ - h / 2) = 1 := by
    refine lineMidBump_eq_one hδ hclose ?_
    rw [sub_eq_add_neg (t - γ), lineMid_abs_add_of_mul_nonneg (by nlinarith), abs_neg, abs_div,
      abs_two]
    have : a₀ ≤ δ / 8 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hβ_near (t : ℝ) (ht : 0 ≤ (t - γ') * h) (ha : |t - γ'| ≤ a₀) :
      lineMidBump hδ (t - γ - h / 2) = 1 := by
    refine lineMidBump_eq_one hδ hclose ?_
    rw [show t - γ - h / 2 = (t - γ') + h / 2 by rw [hh]; ring,
      lineMid_abs_add_of_mul_nonneg (by nlinarith), abs_div, abs_two]
    have : a₀ ≤ δ / 8 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  refine ⟨fun t ht hA ha ↦ ?_, fun t ht hA ha ↦ ?_⟩
  · refine key γ t hvγ (hβ_far t ht ha) hA ha ?_
    have h1 := lineMidDipole_ge_far (h := h) (γ := γ) hσ ht
    rw [← hk] at h1
    exact (sub_le_self _ zero_le_one).trans (h1.trans (le_abs_self _))
  · refine key γ' t hvγ' (hβ_near t ht ha) hA ha ?_
    have ht' : 0 ≤ (t - γ - h) * h := by rw [show t - γ - h = t - γ' by rw [hh]; ring]; exact ht
    have h1 := lineMidDipole_ge_near (h := h) (γ := γ) hσ ht'
    rw [← hk, show t - γ - h = t - γ' by rw [hh]; ring] at h1
    exact h1


/-- The derivative of the Mellin transform of the test on the line is bounded and Lipschitz,
with constants that do not depend on the character (a copy of `lineFour_mellin_bounds` of
`Sec4b_LineFour`, #7890). -/
theorem lineMid_mellin_bounds (φ : BruhatCompactSupport C𝔽) :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ ∀ ψ : PontryaginDual C𝔽,
      Differentiable ℝ (lineMellin ψ φ) ∧ (∀ ξ, ‖deriv (lineMellin ψ φ) ξ‖ ≤ B₁) ∧
      ∀ a b, ‖deriv (lineMellin ψ φ) a - deriv (lineMellin ψ φ) b‖ ≤ B₂ * |a - b| := by
  refine ⟨∫ g, ‖φ.val g‖ * |L g| ∂μ𝔽, ∫ g, ‖φ.val g‖ * L g ^ 2 ∂μ𝔽,
    integral_nonneg fun _ ↦ by positivity, integral_nonneg fun _ ↦ by positivity, fun ψ ↦ ?_⟩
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
  have hd2 : Differentiable ℂ (deriv 𝓜) := (hd.contDiff (n := 2)).differentiable_deriv_two
  have hD2 (u : ℝ) : HasDerivAt (deriv (lineMellin ψ φ))
      (deriv (deriv 𝓜) ((u : ℂ) * Complex.I) * Complex.I * Complex.I) u := by
    rw [hderiv]
    have h1 : HasDerivAt (fun w : ℂ ↦ deriv 𝓜 (w * Complex.I))
        (deriv (deriv 𝓜) ((u : ℂ) * Complex.I) * Complex.I) (u : ℂ) := by
      have h2 : HasDerivAt (fun w : ℂ ↦ w * Complex.I) Complex.I (u : ℂ) := by
        simpa using (hasDerivAt_id (u : ℂ)).mul_const Complex.I
      exact (hd2 ((u : ℂ) * Complex.I)).hasDerivAt.comp (u : ℂ) h2
    exact h1.comp_ofReal.mul_const Complex.I
  have hnorm (q : ℕ) (u : ℝ) :
      ‖iteratedDeriv q 𝓜 ((u : ℂ) * Complex.I)‖ ≤ ∫ g, ‖φ.val g‖ * |L g| ^ q ∂μ𝔽 := by
    rw [hq q]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
      (ae_of_all _ fun g ↦ ?_)))
    simp only [norm_mul, lineTwo_twist_line, Circle.norm_coe, Complex.norm_exp_ofReal_mul_I,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_one]
  refine ⟨fun u ↦ (hD u).differentiableAt, fun ξ ↦ ?_, fun a b ↦ ?_⟩
  · rw [hderiv]
    dsimp only
    rw [norm_mul, Complex.norm_I, mul_one, ← iteratedDeriv_one]
    simpa using hnorm 1 ξ
  · have hb (u : ℝ) : ‖deriv (deriv (lineMellin ψ φ)) u‖ ≤ ∫ g, ‖φ.val g‖ * L g ^ 2 ∂μ𝔽 := by
      rw [(hD2 u).deriv, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_one]
      have h2 : deriv (deriv 𝓜) = iteratedDeriv 2 𝓜 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [h2]
      simpa [sq_abs] using hnorm 2 u
    have := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun u _ ↦ (hD2 u).differentiableAt) (fun u _ ↦ hb u) (mem_univ b) (mem_univ a)
    rwa [Real.norm_eq_abs] at this

/-- From `‖x y‖ ≤ B`, `c_G d ≤ ‖y‖` and `d > 0`, `‖x‖ ≤ c_G⁻¹ B d⁻¹`. -/
theorem lineMid_norm_le_of_mul {x y : ℂ} {B cG d : ℝ} (hcG : 0 < cG) (hd : 0 < d)
    (hxy : ‖x * y‖ ≤ B) (hy : cG * d ≤ ‖y‖) : ‖x‖ ≤ 1 / cG * B * d⁻¹ := by
  have hy0 : 0 < ‖y‖ := lt_of_lt_of_le (mul_pos hcG hd) hy
  rw [norm_mul] at hxy
  have h1 : ‖x‖ ≤ B / ‖y‖ := by rw [le_div_iff₀ hy0]; exact hxy
  have hB : 0 ≤ B := (mul_nonneg (norm_nonneg x) hy0.le).trans hxy
  calc ‖x‖ ≤ B / ‖y‖ := h1
    _ ≤ B / (cG * d) := div_le_div_of_nonneg_left hB (mul_pos hcG hd) hy
    _ = 1 / cG * B * d⁻¹ := by field_simp

/-- Theorem 1 of the proof on #7406, the near-constancy of the Mellin transform at a close pair,
with constants uniform in the configuration. At width zero and order `2 < s < 3` there are `C`, `A₁`
and `a₀ > 0`, chosen before the bound `B` and the jets (in the proof they depend on `s` and `δ`
only), with the following property. Let `j, j'` be jets of one angular type at ordinates `γ ≠ γ'`
with `|γ' - γ| ≤ δ/4`, and let every other jet of that type be at distance at least `δ` from `γ`. If
the row of `j` is at most `B`, then for `t` beyond `γ` (on the side away from `γ'`) and for `t`
beyond `γ'` (on the side away from `γ`), at distance between `A₁ |γ' - γ|` and `a₀` from the nearer
of the two, `|M(t) - M(γ)| ≤ C B (|γ' - γ| / dist)^{s-2}`, where `M = lineMellin (χ ω) φ`.
Reconstruction: Theorem 1 of the proof on #7406 at `2 < s < 3`, transferred to `W(0, s)` as in its
§7. The paper gives no estimate for the geometric component (p. 472). The growth of the transform of
the lift is `lineMid_growth`, and the transform of `A(φ) u - M(γ) u` is `(M(t) - M(γ)) F(t)`,
bounded by the row (`lineMid_output_le`, `lineMid_jet_norm_ge`). -/
theorem lineMid_flat_core (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α) (hs : 0 ≤ s)
    (hα0 : α = 0) (hs2 : 2 < s) (hs3 : s < 3) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a α s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a α s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C A₁ a₀ : ℝ, 0 ≤ C ∧ 0 < A₁ ∧ 0 < a₀ ∧ ∀ (B : ℝ) (j j' : SpectralStripJetIndex χ a α s),
      j'.val.1 = j.val.1 → j'.val.2.2.1 ≠ j.val.2.2.1 →
      |j'.val.2.2.1 - j.val.2.2.1| ≤ δ / 4 →
      (∀ l : SpectralStripJetIndex χ a α s, l.val.1 = j.val.1 → l.val.2.2.1 ≠ j.val.2.2.1 →
        l.val.2.2.1 ≠ j'.val.2.2.1 → δ ≤ |l.val.2.2.1 - j.val.2.2.1|) →
      ‖(f j).comp (globalThetaSobolev F a hI hs).mkQL‖ *
        ‖hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-α) α s hI hs φ
            ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val -
          lineMellin (χ j.val.1) φ j.val.2.2.1 •
            ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val‖ ≤ B →
      (∀ t : ℝ, (t - j.val.2.2.1) * (j'.val.2.2.1 - j.val.2.2.1) ≤ 0 →
        A₁ * |j'.val.2.2.1 - j.val.2.2.1| ≤ |t - j.val.2.2.1| → |t - j.val.2.2.1| ≤ a₀ →
        ‖lineMellin (χ j.val.1) φ t - lineMellin (χ j.val.1) φ j.val.2.2.1‖ ≤
          C * B * (|j'.val.2.2.1 - j.val.2.2.1| / |t - j.val.2.2.1|) ^ (s - 2)) ∧
      (∀ t : ℝ, 0 ≤ (t - j'.val.2.2.1) * (j'.val.2.2.1 - j.val.2.2.1) →
        A₁ * |j'.val.2.2.1 - j.val.2.2.1| ≤ |t - j'.val.2.2.1| → |t - j'.val.2.2.1| ≤ a₀ →
        ‖lineMellin (χ j.val.1) φ t - lineMellin (χ j.val.1) φ j.val.2.2.1‖ ≤
          C * B * (|j'.val.2.2.1 - j.val.2.2.1| / |t - j'.val.2.2.1|) ^ (s - 2)) := by
  subst hα0
  have hs1 : 1 < s := by linarith
  obtain ⟨cG, A₁, a₀, hcG, hA₁, ha₀, hgrowth⟩ :=
    lineMid_growth a hα hI hs hs2 hs3 χ hχ x f hb hδ
  refine ⟨1 / cG, A₁, a₀, by positivity, hA₁, ha₀, fun B j j' hsame hne hclose hiso hrow ↦ ?_⟩
  obtain ⟨hg1, hg2⟩ := hgrowth j j' hsame hne hclose hiso
  have hlow := lineMid_jet_norm_ge a hα hI hs hs1 hs3.le χ f hb.2 j
  have hY (t : ℝ) := (lineMid_output_le hI hs hs1 φ (χ j.val.1) j.val.2.2.1 t
    ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val).trans
    ((mul_le_mul_of_nonneg_right hlow (norm_nonneg _)).trans hrow)
  have hη : 0 < |j'.val.2.2.1 - j.val.2.2.1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hpow (d : ℝ) (hd : 0 < d) :
      ((d / |j'.val.2.2.1 - j.val.2.2.1|) ^ (s - 2))⁻¹ =
        (|j'.val.2.2.1 - j.val.2.2.1| / d) ^ (s - 2) := by
    rw [← Real.inv_rpow (div_pos hd hη).le, inv_div]
  have hdpos (d : ℝ) (hA : A₁ * |j'.val.2.2.1 - j.val.2.2.1| ≤ d) : 0 < d :=
    lt_of_lt_of_le (mul_pos hA₁ hη) hA
  refine ⟨fun t ht hA ha ↦ ?_, fun t ht hA ha ↦ ?_⟩
  · have hd := hdpos _ hA
    rw [← hpow _ hd]
    exact lineMid_norm_le_of_mul hcG (Real.rpow_pos_of_pos (div_pos hd hη) _) (hY t)
      (hg1 t ht hA ha)
  · have hd := hdpos _ hA
    rw [← hpow _ hd]
    exact lineMid_norm_le_of_mul hcG (Real.rpow_pos_of_pos (div_pos hd hη) _) (hY t)
      (hg2 t ht hA ha)

/-- Corollary 5.1 of the proof on #7406 on the adelic side: under the hypotheses of
`lineMid_flat_core`, `|M'(γ)| ≤ C |γ' - γ|^{(s-2)/s}`, with `C` depending on `s`, `δ`, `B` and the
test only.
Reconstruction: the scalar step `lineMid_scalar` applied to the near-constancy `lineMid_flat_core`,
with the bounds on `M'` and its Lipschitz constant of `lineMid_mellin_bounds`. -/
theorem lineMid_spacing_core (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α) (hs : 0 ≤ s)
    (hα0 : α = 0) (hs2 : 2 < s) (hs3 : s < 3) (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a α s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a α s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    {δ : ℝ} (hδ : 0 < δ) (B : ℝ) :
    ∃ C : ℝ, ∀ j j' : SpectralStripJetIndex χ a α s,
      j'.val.1 = j.val.1 → j'.val.2.2.1 ≠ j.val.2.2.1 →
      |j'.val.2.2.1 - j.val.2.2.1| ≤ δ / 4 →
      (∀ l : SpectralStripJetIndex χ a α s, l.val.1 = j.val.1 → l.val.2.2.1 ≠ j.val.2.2.1 →
        l.val.2.2.1 ≠ j'.val.2.2.1 → δ ≤ |l.val.2.2.1 - j.val.2.2.1|) →
      ‖(f j).comp (globalThetaSobolev F a hI hs).mkQL‖ *
        ‖hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) (-α) α s hI hs φ
            ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val -
          lineMellin (χ j.val.1) φ j.val.2.2.1 •
            ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val‖ ≤ B →
      ‖deriv (lineMellin (χ j.val.1) φ) j.val.2.2.1‖ ≤
        C * |j'.val.2.2.1 - j.val.2.2.1| ^ ((s - 2) / s) := by
  obtain ⟨C, A₁, a₀, hC, hA₁, ha₀, hflat⟩ :=
    lineMid_flat_core a hα hI hs hα0 hs2 hs3 φ χ hχ x f hb hδ
  obtain ⟨B₁, B₂, hB₁, hB₂, hM⟩ := lineMid_mellin_bounds (F := F) φ
  obtain ⟨C', hC'⟩ := lineMid_scalar hs2 (mul_nonneg hC (le_max_right B 0)) hB₁ hB₂ hA₁ ha₀
  refine ⟨C', fun j j' hsame hne hclose hiso hrow ↦ ?_⟩
  have h1 := (hflat B j j' hsame hne hclose hiso hrow).1
  refine hC' (lineMellin (χ j.val.1) φ) j.val.2.2.1 (j'.val.2.2.1 - j.val.2.2.1)
    (sub_ne_zero.mpr hne) (hM _).1 (hM _).2.1 (hM _).2.2 fun t ht hA ha ↦ ?_
  refine (h1 t ht hA ha).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (div_nonneg
    (abs_nonneg _) (abs_nonneg _)) _))
  exact mul_le_mul_of_nonneg_left (le_max_left B 0) hC

end Adelic

end RiemannMasullo
