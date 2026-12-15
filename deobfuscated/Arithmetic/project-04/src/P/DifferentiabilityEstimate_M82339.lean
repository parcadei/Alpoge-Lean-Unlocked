import P.PrimeQuotientSubstitutionRelations_M50856

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
open Hyperbolic_1 (Space_1)

private lemma weighted_integral_mono {X : Type} {n : ℕ} (U : BoundaryClosedFlags X n) {g h : X → ℝ≥0∞} (hgh : ∀ x, g x ≤ h x) :
    U.paired_integrals_eq_diagonal g ≤ U.paired_integrals_eq_diagonal h :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => hgh x

private lemma lintegral_section_le_1 {X : Type} {n : ℕ} (U : BoundaryClosedFlags X n) {s : Set (Space_1 n)}
    (hs : MeasurableSet s) (σ : Space_1 n → X) (hσ : ∀ ξ ∈ s, σ ξ ∈ U.Ω ∧ U.p (σ ξ) = ξ) (g : X → ℝ≥0∞) :
    ∫⁻ ξ in s, g (σ ξ) ≤ U.paired_integrals_eq_diagonal g :=
  calc ∫⁻ ξ in s, g (σ ξ) ≤ ∫⁻ ξ in s, ∑' x : U.exists_nearby_value_with_bounded_finset ξ, g x :=
        setLIntegral_mono' hs fun ξ hξ =>
          ENNReal.le_tsum (f := fun x : U.exists_nearby_value_with_bounded_finset ξ => g x) ⟨σ ξ, (hσ ξ hξ).1, (hσ ξ hξ).2⟩
    _ ≤ U.paired_integrals_eq_diagonal g := setLIntegral_le_lintegral _ _

private lemma enorm_sq_eq_of_real (a : ℂ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (‖a‖ ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

private lemma exp_bounds_of_log_norm_error {l : ℂ} {φ K : ℝ} (hl : l ≠ 0) (h : |φ - Real.log (‖l‖ ^ 2)| ≤ K) :
    (‖l‖ ^ 2)⁻¹ ≤ Real.exp K * Real.exp (-φ) ∧ ‖l‖ ^ 2 ≤ Real.exp K * Real.exp φ := by
  have hpos : 0 < ‖l‖ ^ 2 := by positivity
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [← Real.exp_add, ← Real.exp_add]
  constructor
  · rw [← Real.exp_log hpos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (by linarith)

theorem differentiability_estimate_1 : continuous_derivative_condition_22 := by
  intro exists_bihomogeneous_coordinates mean n X _ U T φ hU hT hφ hl
  obtain ⟨l, h_diff_61, K, hK⟩ := hl
  refine ⟨Real.exp (2 * K), (Real.exp_pos _).le, ?_⟩
  intro X' _ π e f M h_loc_4676 ρ τ hπ hf hM hρ h_loc_21639 exists_mvpolynomial_of_bivariate hτ h_arg_4884
  obtain ⟨h_loc_2973, -, hι⟩ := hT
  have hVs : T.V.radial_contraction_condition := h_loc_2973.1
  have h_loc_3856 : T.V.DifferentiablePointGerm T.J := h_loc_2973.2.2.2.2.1.1
  have h_loc_4412 : ∀ x ∈ T.V.Ω, T.J x ≠ 0 := h_loc_2973.2.2.2.2.2.1
  have hVU : T.V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, h_mem_2487, -⟩ := h_loc_2973.2.2.1
    intro x hx
    rw [h_mem_2487] at hx
    exact hx.1
  obtain ⟨-, h_ne_zero_128, -, h_loc_18941, -⟩ := (exists_bihomogeneous_coordinates.change n X U T.V T.J hU h_loc_2973).2.2.2 X' π e hπ
  set S := {ζ ∈ map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ | MvPolynomial.eval ζ T.V.Δ ≠ 0}
  have hS : S = map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ ∩ T.prime_quotient_substitution_relations := by
    ext ζ
    exact ⟨fun h => ⟨h.1, exists_mvpolynomial_of_bivariate h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have h_loc_22687 : MeasurableSet S := hS ▸ hτ.1.measurableSet
  set F : Space_1 n → ℂ := fun ζ => f (τ ζ) / (T.J (T.ι ζ) * l ζ) with h_loc_13165
  have hden : ∀ ζ ∈ T.prime_quotient_substitution_relations, T.J (T.ι ζ) * l ζ ≠ 0 := fun ζ hζ =>
    mul_ne_zero (h_loc_4412 _ (hι.2.2 ζ hζ).1) (hK ζ hζ).1
  have h_diff_80 : DifferentiableOn ℂ F S := by
    rw [hS]
    have hfτ : DifferentiableOn ℂ (f ∘ τ) (map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ ∩ T.prime_quotient_substitution_relations) := h_ne_zero_128 f hf _ _ hτ
    have h_loc_5244 : DifferentiableOn ℂ (T.J ∘ T.ι) T.prime_quotient_substitution_relations := h_loc_3856 _ _ hι
    refine (hfτ.mul (((h_loc_5244.mono inter_subset_right).mul (h_diff_61.mono inter_subset_right)).inv
      fun ζ hζ => hden ζ hζ.2)).congr fun ζ _ => ?_
    simp [h_loc_13165, div_eq_mul_inv]
  have h_loc_11669 := mean n h_loc_4676 ρ T.V.Δ F hρ h_loc_21639.2 h_diff_80
  set g : X' → ℝ≥0∞ := fun z => ENNReal.ofReal (‖f z / T.J (π z)‖ ^ 2 * Real.exp (-φ (π z))) with h_arg_11927
  have h_loc_17325 : ∀ z ∈ π ⁻¹' T.V.Ω, ContinuousAt π z := fun z hz => hπ.1.continuousAt (hVU hz)
  have hfc : ContinuousOn f (π ⁻¹' U.Ω) :=
    (exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X' (U.pull π) (exists_bihomogeneous_coordinates.cover n X X' U π e hU.1 hπ).1).2.2.2.2.2.1 f hf
  have h_mem_999 : ContinuousOn T.J T.V.Ω := (exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X T.V hVs).2.2.2.2.2.1 T.J h_loc_3856
  have h_cont_35 : ContinuousOn (fun z => T.J (π z)) (π ⁻¹' T.V.Ω) := fun z hz =>
    (h_mem_999 (π z) hz).comp (h_loc_17325 z hz).continuousWithinAt fun _ hw => hw
  have h_loc_16448 : ContinuousOn (fun z => φ (π z)) (π ⁻¹' T.V.Ω) := fun z hz =>
    (hφ (π z) (hVU hz)).comp (h_loc_17325 z hz).continuousWithinAt fun _ hw => hVU hw
  have mem_bot_of_is_algebraic : ContinuousOn g (π ⁻¹' T.V.Ω) :=
    ENNReal.continuous_ofReal.comp_continuousOn
      ((((hfc.mono (preimage_mono hVU)).div h_cont_35 fun z hz => h_loc_4412 _ hz).norm.pow 2).mul h_loc_16448.neg.rexp)
  have hFg : ∀ ζ ∈ S, ‖F ζ‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.exp K) * g (τ ζ) := by
    intro ζ hζ
    have hζ' : ζ ∈ map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ ∩ T.prime_quotient_substitution_relations := hS ▸ hζ
    have h_ne_zero_618 := (hK ζ hζ'.2).1
    rw [enorm_sq_eq_of_real, h_arg_11927, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    simp only [h_loc_13165, h_arg_4884 ζ hζ']
    rw [← div_div, norm_div (f (τ ζ) / _), div_pow, div_eq_mul_inv]
    calc ‖f (τ ζ) / T.J (T.ι ζ)‖ ^ 2 * (‖l ζ‖ ^ 2)⁻¹
        ≤ ‖f (τ ζ) / T.J (T.ι ζ)‖ ^ 2 * (Real.exp K * Real.exp (-φ (T.ι ζ))) :=
          mul_le_mul_of_nonneg_left (exp_bounds_of_log_norm_error h_ne_zero_618 (hK ζ hζ'.2).2).1 (by positivity)
      _ = Real.exp K * (‖f (τ ζ) / T.J (T.ι ζ)‖ ^ 2 * Real.exp (-φ (T.ι ζ))) := by ring
  have h_le_8841 : (T.V.pull π).paired_integrals_eq_diagonal g ≤ M := by
    rw [h_loc_18941 g mem_bot_of_is_algebraic]
    refine le_trans (weighted_integral_mono _ fun z => ?_) hM
    rw [enorm_sq_eq_of_real, enorm_sq_eq_of_real, h_arg_11927, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    by_cases h_loc_16021 : T.J (π z) = 0
    · rw [h_loc_16021, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    · rw [← mul_assoc, norm_div, div_pow, mul_div_cancel₀ _ (by positivity)]
  have hint : ∫⁻ ζ in S, ‖F ζ‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.exp K * M) := by
    calc ∫⁻ ζ in S, ‖F ζ‖ₑ ^ 2 ≤ ∫⁻ ζ in S, ENNReal.ofReal (Real.exp K) * g (τ ζ) := setLIntegral_mono' h_loc_22687 hFg
      _ = ENNReal.ofReal (Real.exp K) * ∫⁻ ζ in S, g (τ ζ) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp K) * M := by
          gcongr
          exact (lintegral_section_le_1 (T.V.pull π) h_loc_22687 τ (hS ▸ hτ.2.2) g).trans h_le_8841
      _ = ENNReal.ofReal (Real.exp K * M) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_coe_nnreal]
  have hA : ‖F h_loc_4676‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ Real.exp K * M :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h_loc_11669.trans hint)
  have exc_100 := (exp_bounds_of_log_norm_error (hK h_loc_4676 h_loc_21639).1 (hK h_loc_4676 h_loc_21639).2).2
  have hfeq : ‖f (τ h_loc_4676)‖ ^ 2 = ‖F h_loc_4676‖ ^ 2 * (‖T.J (T.ι h_loc_4676)‖ ^ 2 * ‖l h_loc_4676‖ ^ 2) := by
    have : f (τ h_loc_4676) = F h_loc_4676 * (T.J (T.ι h_loc_4676) * l h_loc_4676) := (div_mul_cancel₀ _ (hden h_loc_4676 h_loc_21639)).symm
    rw [this, norm_mul, norm_mul, mul_pow, mul_pow]
  calc ‖f (τ h_loc_4676)‖ ^ 2 * ∏ i, ρ i ^ 2 = (‖F h_loc_4676‖ ^ 2 * ∏ i, ρ i ^ 2) * (‖T.J (T.ι h_loc_4676)‖ ^ 2 * ‖l h_loc_4676‖ ^ 2) := by
        rw [hfeq]; ring
    _ ≤ (Real.exp K * M) * (‖T.J (T.ι h_loc_4676)‖ ^ 2 * (Real.exp K * Real.exp (φ (T.ι h_loc_4676)))) :=
        mul_le_mul hA (mul_le_mul_of_nonneg_left exc_100 (by positivity)) (by positivity) (by positivity)
    _ = Real.exp (2 * K) * M * Real.exp (φ (T.ι h_loc_4676)) * ‖T.J (T.ι h_loc_4676)‖ ^ 2 := by
        rw [show 2 * K = K + K by ring, Real.exp_add]; ring

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
