module

public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineMid
import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselKernelEndpoint

/-! # The geometric block spacing obstruction at order three

For an isolated pair at gap `h`, sample its interpolant on the outer side at
distance `|h|^(1/3)`. At this scale the endpoint Bessel shift gains a full
logarithm and the Riesz increment gains only its square root.
-/

@[expose] public noncomputable section
open Filter MeasureTheory NumberField Set
open scoped NNReal ENNReal NumberField.AdeleRing Topology InnerProductSpace
namespace RiemannMasullo
set_option quotPrecheck false

/-- At the endpoint the error loses a square root of the logarithm against the
dipole. Sampling at the cube root of the gap absorbs both the error and a fixed
additive constant. -/
private theorem lineThree_growth_arith {c C K Q : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hK : 0 ≤ K) (hQ : 0 ≤ Q) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ a h D G E : ℝ, 0 < a → a ≤ d → h = a ^ 3 →
      0 < D → D ≤ C * h ^ 2 * (1 - Real.log h) → c * h * a * (-Real.log a) / (2 * D) ≤ G →
      E ≤ K + Q * h * a * Real.sqrt (1 - Real.log a) / (2 * D) →
      c / (32 * C) * (a / h) ≤ G - E := by
  let L₀ := max 1 (8 * Q ^ 2 / c ^ 2)
  let d := min (Real.exp (-L₀)) (Real.sqrt (c / (32 * C * (K + 1))))
  have hL₀ : 1 ≤ L₀ := le_max_left _ _
  have hd : 0 < d := lt_min (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))
  refine ⟨d, hd, (min_le_left _ _).trans (Real.exp_le_one_iff.mpr (by linarith)), ?_⟩
  intro a h D G E ha had hh hD hDle hG hE
  let L := -Real.log a
  have hL : L₀ ≤ L := by
    have := Real.log_le_log ha (had.trans (min_le_left _ _))
    rw [Real.log_exp] at this
    dsimp [L]; linarith
  have hL1 := hL₀.trans hL
  have hLQ : 8 * Q ^ 2 ≤ L * c ^ 2 := by
    have hb : 8 * Q ^ 2 / c ^ 2 ≤ L := (le_max_right _ _).trans hL
    exact (div_le_iff₀ (by positivity)).mp hb
  have hX : Q * Real.sqrt (1 + L) ≤ c * L / 2 := by
    have hs := Real.sq_sqrt (by linarith : 0 ≤ 1 + L)
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp
    rw [mul_pow, hs]
    nlinarith only [mul_le_mul_of_nonneg_left hLQ (by linarith : 0 ≤ L),
      mul_nonneg (sq_nonneg Q) (by linarith : 0 ≤ L - 1)]
  have hhpos : 0 < h := hh ▸ pow_pos ha _
  have habs : K ≤ c / (32 * C) * (a / h) := by
    have hk := had.trans (min_le_right _ _)
    rw [Real.le_sqrt ha.le (by positivity)] at hk
    have hk' := (le_div_iff₀ (by positivity : 0 < 32 * C * (K + 1))).mp hk
    rw [hh]; field_simp
    nlinarith [mul_nonneg ha.le (by nlinarith : 0 ≤ c - 32 * C * K * a ^ 2),
      mul_nonneg ha.le (by positivity : 0 ≤ 32 * C * a ^ 2)]
  have hlog : 1 - Real.log h = 1 + 3 * L := by rw [hh, Real.log_pow]; dsimp [L]; ring
  have hmajor : D ≤ 4 * C * h ^ 2 * L := (hDle.trans_eq (by rw [hlog])).trans (by
    nlinarith [mul_nonneg (by positivity : 0 ≤ C * h ^ 2) (by linarith : 0 ≤ L - 1)])
  have hsignal : c / (16 * C) * (a / h) ≤ c * h * a * L / (4 * D) := by
    field_simp
    linarith only [hmajor]
  have herr : E ≤ K + c * h * a * L / (4 * D) := by
    rw [show 1 - Real.log a = 1 + L by dsimp [L]; ring] at hE
    refine hE.trans (add_le_add le_rfl ?_)
    have h := mul_le_mul_of_nonneg_right hX (show 0 ≤ h * a / (2 * D) by positivity)
    convert h using 1 <;> ring
  have hs2 : c * h * a * (-Real.log a) / (2 * D) = 2 * (c * h * a * L / (4 * D)) := by dsimp [L]; ring
  rw [hs2] at hG
  have he : c / (16 * C) * (a / h) = 2 * (c / (32 * C) * (a / h)) := by ring
  rw [he] at hsignal
  linarith only [habs, hsignal, herr, hG]

/-- At the cubic sampling scale, one-sided flatness and a Lipschitz derivative
give the cube-root spacing estimate. -/
private theorem lineThree_scalar {K B₁ B₂ d₀ : ℝ} (hB₁ : 0 ≤ B₁) (hd₀ : 0 < d₀) :
    ∃ C : ℝ, ∀ (M : ℝ → ℂ) (γ h : ℝ), h ≠ 0 → Differentiable ℝ M → (∀ ξ, ‖deriv M ξ‖ ≤ B₁) →
      (∀ a b, ‖deriv M a - deriv M b‖ ≤ B₂ * |a - b|) →
      (∀ t : ℝ, (t - γ) * h ≤ 0 → |h| = |t - γ| ^ 3 → |t - γ| ≤ d₀ →
        ‖M t - M γ‖ ≤ K * (|h| / |t - γ|)) →
      ‖deriv M γ‖ ≤ C * |h| ^ (1 / 3 : ℝ) := by
  refine ⟨max (K + B₂) (B₁ / d₀), fun M γ h hh hMd hM1 hM2 hflat ↦ ?_⟩
  let d := |h| ^ (1 / 3 : ℝ)
  have hd : 0 < d := Real.rpow_pos_of_pos (abs_pos.mpr hh) _
  have hc : d ^ 3 = |h| := by
    dsimp [d]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  by_cases hsmall : d ≤ d₀
  · obtain ⟨e, he, hte⟩ : ∃ e : ℝ, |e| = d ∧ e * h ≤ 0 := by
      rcases le_or_gt h 0 with hneg | hpos
      · exact ⟨d, abs_of_pos hd, mul_nonpos_of_nonneg_of_nonpos hd.le hneg⟩
      · exact ⟨-d, by simp [abs_of_pos hd], mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le⟩
    have hfl := hflat (γ + e) (by simpa only [add_sub_cancel_left] using hte)
      (by rw [add_sub_cancel_left, he, hc]) (by simpa only [add_sub_cancel_left, he] using hsmall)
    rw [add_sub_cancel_left, he, ← hc, show d ^ 3 / d = d ^ 2 by field_simp] at hfl
    have htay := lineMid_taylor hMd hM2 γ e
    rw [← sq_abs e, he] at htay
    have hsum : d * ‖deriv M γ‖ ≤ K * d ^ 2 + B₂ * d ^ 2 := by
      calc d * ‖deriv M γ‖ = ‖(e : ℂ) * deriv M γ‖ := by
             rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, he]
        _ = ‖(M (γ + e) - M γ) - (M (γ + e) - M γ - (e : ℂ) * deriv M γ)‖ := by congr 1; ring
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hfl htay)
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le)
    exact le_of_mul_le_mul_left (by nlinarith only [hsum] : d * ‖deriv M γ‖ ≤ d * ((K + B₂) * d)) hd
  · apply (hM1 γ).trans
    calc B₁ = (B₁ / d₀) * d₀ := by field_simp
      _ ≤ (B₁ / d₀) * d := mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le

section Adelic

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "L" => logIdeleClassNorm F
local notation "W(" s ")" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 s

set_option maxHeartbeats 800000 in
/-- The minimal lift grows at the cube root of the gap, uniformly over the
configuration away from the isolated pair. -/
private theorem lineThree_growth (a : ℝ) {s : ℝ} (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0) (hs : 0 ≤ s)
    (hs3 : s = 3)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a 0 s → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 s → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f ∧ ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ cG d₀ : ℝ, 0 < cG ∧ 0 < d₀ ∧ ∀ j j' : SpectralStripJetIndex χ a 0 s,
      j'.val.1 = j.val.1 → j'.val.2.2.1 ≠ j.val.2.2.1 →
      |j'.val.2.2.1 - j.val.2.2.1| ≤ δ / 4 →
      (∀ l : SpectralStripJetIndex χ a 0 s, l.val.1 = j.val.1 → l.val.2.2.1 ≠ j.val.2.2.1 →
        l.val.2.2.1 ≠ j'.val.2.2.1 → δ ≤ |l.val.2.2.1 - j.val.2.2.1|) →
      ∀ t : ℝ, (t - j.val.2.2.1) * (j'.val.2.2.1 - j.val.2.2.1) ≤ 0 →
        |j'.val.2.2.1 - j.val.2.2.1| = |t - j.val.2.2.1| ^ 3 → |t - j.val.2.2.1| ≤ d₀ →
        cG * (|t - j.val.2.2.1| / |j'.val.2.2.1 - j.val.2.2.1|) ≤
          ‖∫ g, ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val g *
            (((χ j.val.1) g : ℂ) * Complex.exp (((t : ℂ) * Complex.I) * (L g : ℂ))) ∂μ𝔽‖ := by
  subst s
  obtain ⟨C₂, hC₂, hK2⟩ := besselKernel_three_halves_zero_sub_le
  obtain ⟨c₁, hc₁, hK1⟩ := besselKernel_three_halves_sub_shift_ge
  have hs1 : (1 : ℝ) < 3 := by norm_num
  have hσ : (1 / 2 : ℝ) < 3 / 2 := by norm_num
  obtain ⟨Ce, Cs, hCe, hCs, hlift⟩ := lineMid_lift a hα hI hs hs1 le_rfl χ hχ x f hb hδ
  let k := besselKernel (3 / 2)
  let c := (lineTwoScalar F : ℝ)
  have hc : 0 < c := lineTwoScalar_pos
  have hk : 0 < k 0 := besselKernel_pos hσ _
  let P := Real.sqrt (2 * c * k 0)⁻¹ + Real.sqrt (2 * Real.pi * c)⁻¹ * (Cs * (2 * k 0)⁻¹)
  let Q := Real.sqrt (2 * Real.pi * c)⁻¹ * Ce
  let K := 1 + Real.sqrt (2 * c * k 0) * P
  let Q₁ := Real.sqrt (2 * c * C₂) * Q
  have hP : 0 ≤ P := by positivity
  have hQ : 0 ≤ Q := by positivity
  obtain ⟨d, hd, hd₁, hbound⟩ := lineThree_growth_arith hc₁ hC₂ (K := K) (Q := Q₁) (by positivity) (by positivity)
  refine ⟨c₁ / (32 * C₂), min d (δ / 8), by positivity, lt_min hd (by positivity),
    fun j j' hsame hne hclose hiso t ht hh₃ hsmall ↦ ?_⟩
  obtain ⟨hD, v, hv_pair, hvγ, _, hdist⟩ := hlift j j' hsame hne hclose hiso
  let R := lineSobRiesz hs1 (χ j.val.1)
  let u := ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val
  let γ := j.val.2.2.1
  let h := j'.val.2.2.1 - γ
  let A := |t - γ|
  let D := k 0 - k h
  have hη : 0 < |h| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hA3 : |h| = A ^ 3 := hh₃
  have hA : 0 < A := by
    have h3 : 0 < A ^ 3 := hA3 ▸ hη
    exact (Odd.pow_pos_iff (by decide : Odd 3)).mp h3
  have hAd : A ≤ d := hsmall.trans (min_le_left _ _)
  have hA₁ := hAd.trans hd₁
  have hηA : |h| ≤ A := by
    rw [hA3]
    nlinarith [mul_nonneg (by positivity : 0 ≤ A * A) (sub_nonneg.mpr hA₁),
      mul_nonneg hA.le (sub_nonneg.mpr hA₁)]
  change 0 < D at hD
  have hka : k 0 - k (t - γ) ≤ C₂ * A ^ 2 * (1 - Real.log A) := by
    simpa only [k, A, lineMid_besselKernel_abs] using hK2 A hA hA₁
  have hDh : D ≤ C₂ * |h| ^ 2 * (1 - Real.log |h|) := by
    simpa only [D, k, lineMid_besselKernel_abs] using hK2 |h| hη (hηA.trans hA₁)
  have hW := show ‖u - v‖ ^ 2 ≤ (2 * c * k 0)⁻¹ + (2 * Real.pi * c)⁻¹ *
      (Ce * |h| * (2 * D)⁻¹ + Cs * (2 * k 0)⁻¹) ^ 2 from hdist
  have hnorm : ‖u - v‖ ≤ P + Q * (|h| / (2 * D)) := by
    let W := Ce * |h| * (2 * D)⁻¹ + Cs * (2 * k 0)⁻¹
    have hW₀ : 0 ≤ W := by positivity
    have hsqr : (Real.sqrt (2 * c * k 0)⁻¹) ^ 2 = (2 * c * k 0)⁻¹ := Real.sq_sqrt (by positivity)
    have hsqr' : (Real.sqrt (2 * Real.pi * c)⁻¹) ^ 2 = (2 * Real.pi * c)⁻¹ := Real.sq_sqrt (by positivity)
    have ht : ‖u - v‖ ≤ Real.sqrt (2 * c * k 0)⁻¹ + Real.sqrt (2 * Real.pi * c)⁻¹ * W := by
      apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
      calc ‖u - v‖ ^ 2 ≤ _ := hW
        _ = (Real.sqrt (2 * c * k 0)⁻¹) ^ 2 + (Real.sqrt (2 * Real.pi * c)⁻¹ * W) ^ 2 := by
           rw [mul_pow, hsqr, hsqr']
        _ ≤ _ := by nlinarith only [mul_nonneg (Real.sqrt_nonneg (2 * c * k 0)⁻¹)
                            (mul_nonneg (Real.sqrt_nonneg (2 * Real.pi * c)⁻¹) hW₀)]
    convert ht using 1
    dsimp [P, Q, W]
    ring
  have hRR : ‖R t - R γ‖ ^ 2 = 2 * c * (k 0 - k (t - γ)) := lineMid_riesz_sub_norm_sq hs1 _ _ _
  have hRR₀ : ‖R t - R γ‖ ≤ Real.sqrt (2 * c * k 0) := by
    rw [Real.le_sqrt (norm_nonneg _) (by positivity), hRR]
    nlinarith only [mul_nonneg hc.le (besselKernel_pos hσ (t - γ)).le]
  have hlog : 0 ≤ 1 - Real.log A := by linarith [Real.log_nonpos hA.le hA₁]
  have hRR₁ : ‖R t - R γ‖ ≤ Real.sqrt (2 * c * C₂) * A * Real.sqrt (1 - Real.log A) := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
    rw [hRR, mul_pow, mul_pow, Real.sq_sqrt hlog, Real.sq_sqrt (by positivity : 0 ≤ 2 * c * C₂)]
    calc _ ≤ 2 * c * (C₂ * A ^ 2 * (1 - Real.log A)) := mul_le_mul_of_nonneg_left hka (by positivity)
      _ = _ := by ring
  let E := 1 + ‖⟪R t - R γ, u - v⟫_ℂ‖
  have hE : E ≤ K + Q₁ * |h| * A * Real.sqrt (1 - Real.log A) / (2 * D) := by
    calc E ≤ 1 + ‖R t - R γ‖ * (P + Q * (|h| / (2 * D))) :=
            add_le_add le_rfl ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)))
      _ = 1 + (‖R t - R γ‖ * P + ‖R t - R γ‖ * (Q * (|h| / (2 * D)))) := by ring
      _ ≤ 1 + (Real.sqrt (2 * c * k 0) * P +
             (Real.sqrt (2 * c * C₂) * A * Real.sqrt (1 - Real.log A)) * (Q * (|h| / (2 * D)))) :=
          add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right hRR₀ hP)
            (mul_le_mul_of_nonneg_right hRR₁ (by positivity)))
      _ = _ := by dsimp [K, Q₁]; ring
  let G := (2 * D)⁻¹ * (k A - k (A + |h|))
  have hG : c₁ * |h| * A * (-Real.log A) / (2 * D) ≤ G := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hK1 A |h| hη hηA hA₁) (by positivity)
  have hGE := hbound A |h| D G E hA hAd hA3 hD hDh hG hE
  have hβ : lineMidBump hδ (t - γ - h / 2) = 1 := by
    apply lineMidBump_eq_one hδ hclose
    rw [sub_eq_add_neg (t - γ), lineMid_abs_add_of_mul_nonneg (by nlinarith), abs_neg, abs_div, abs_two]
    have := hsmall.trans (min_le_right _ _)
    linarith
  have hv : ‖⟪R t, v⟫_ℂ‖ = |lineMidDipole (3 / 2) h γ t| := by
    change ‖⟪lineSobRiesz hs1 (χ j.val.1) t, v⟫_ℂ‖ = _
    rw [hv_pair, hβ, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hmain : G ≤ ‖⟪R t, v⟫_ℂ‖ := by
    rw [hv]
    exact (lineMidDipole_ge_far hσ ht).trans (le_abs_self _)
  have hsplit : ⟪R t, u⟫_ℂ = ⟪R t, v⟫_ℂ + ⟪R t - R γ, u - v⟫_ℂ := by
    rw [inner_sub_left, show ⟪R γ, u - v⟫_ℂ = 0 from hvγ, sub_zero, inner_sub_right]
    ring
  have htri := norm_sub_le (⟪R t, u⟫_ℂ) (⟪R t - R γ, u - v⟫_ℂ)
  rw [show ⟪R t, u⟫_ℂ - ⟪R t - R γ, u - v⟫_ℂ = ⟪R t, v⟫_ℂ by rw [hsplit, add_sub_cancel_right]] at htri
  change c₁ / (32 * C₂) * (A / |h|) ≤ ‖∫ g, u g * _ ∂μ𝔽‖
  rw [← lineMid_riesz_eq_integral hs1 (χ j.val.1) t u]
  change c₁ / (32 * C₂) * (A / |h|) ≤ ‖⟪R t, u⟫_ℂ‖
  dsimp only [E] at hGE
  linarith only [hGE, hmain, htri]

/-- An order-three row bound forces the Mellin derivative to be at most a constant
times the cube root of every isolated same-type gap on the line. -/
theorem lineThree_spacing_core (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hI : -α ≤ α) (hs : 0 ≤ s)
    (hα0 : α = 0) (hs3 : s = 3) (φ : BruhatCompactSupport C𝔽)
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
        C * |j'.val.2.2.1 - j.val.2.2.1| ^ (1 / 3 : ℝ) := by
  subst hα0
  have hs1 : 1 < s := by linarith
  obtain ⟨cG, d₀, hcG, hd₀, hgrowth⟩ := lineThree_growth a hα hI hs hs3 χ hχ x f hb hδ
  obtain ⟨B₁, B₂, hB₁, _, hM⟩ := lineMid_mellin_bounds (F := F) φ
  obtain ⟨C, hC⟩ := lineThree_scalar (K := 1 / cG * max B 0) hB₁ hd₀
  refine ⟨C, fun j j' hsame hne hclose hiso hrow ↦ ?_⟩
  have hg := hgrowth j j' hsame hne hclose hiso
  have hlow := lineMid_jet_norm_ge a hα hI hs hs1 hs3.le χ f hb.2 j
  have hY (t : ℝ) := (lineMid_output_le hI hs hs1 φ (χ j.val.1) j.val.2.2.1 t
    ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val).trans
    ((mul_le_mul_of_nonneg_right hlow (norm_nonneg _)).trans hrow)
  refine hC (lineMellin (χ j.val.1) φ) j.val.2.2.1 (j'.val.2.2.1 - j.val.2.2.1)
    (sub_ne_zero.mpr hne) (hM _).1 (hM _).2.1 (hM _).2.2 fun t ht hh₃ hsmall ↦ ?_
  have hη := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hA : 0 < |t - j.val.2.2.1| := by
    by_contra! h
    have hz := le_antisymm h (abs_nonneg _)
    rw [hz] at hh₃
    linarith [show (0:ℝ) ^ 3 = 0 by norm_num]
  have hb := lineMid_norm_le_of_mul hcG (div_pos hA hη) (hY t) (hg t ht hh₃ hsmall)
  rw [inv_div] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_left B 0) (by positivity)) (div_nonneg hη.le hA.le))

end Adelic
end RiemannMasullo
