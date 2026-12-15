import P.ValuativeRankOneBounds_M26280
import P.NumberFieldLogarithmicEstimate_M79088
import P.LogarithmicBoundHolds_M68046
import P.UniformBoundOfParameterBounds_M80167
import P.LieWordHeightNonneg_M81922
import P.NumberFieldLogConditionHolds_M38573
import P.DegreeBoundMonotone_M66327
import P.DegreeBoundMonotone_M24150
import P.DiscriminantFactorialBounds_M66782
import P.EffectiveFormBoundMono_M47010
import P.SeparatedBasisOfNonvanishing_M67798

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error w_arith.RelativeForm_1
open AbcStatement_1 (ht logarithmicRadical_1)

namespace number_field_height_bound_condition

theorem lie_word_height_nonneg {k γ : Type} [Field k] [NumberField k] [Fintype γ] (c : γ → k) : 0 ≤ height_1 c := by
  have h : ∀ i, 0 ≤ ht (c i) := fun i => div_nonneg (Height.zero_le_logHeight₁ (c i)) (Nat.cast_nonneg _)
  unfold height_1
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h i
  linarith

theorem one_le_double_pow_degree (hG : recursive_degree_number_field_log_condition) (d n : ℕ) : ∀ s L, 1 ≤ recursive_height_bound d n s L
  | 0, L => Nat.one_le_two_pow.trans (hG d _)
  | s + 1, L => by
    rw [recursive_height_bound]
    have h₁ : 1 ≤ 2 ^ 2 ^ recursive_bound_with_fourfold_iterate d n L := Nat.one_le_two_pow
    have h₂ : 1 ≤ (log_height_bound_2 d L + 1) ^ (d + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc 1 = 1 * 1 * 1 := rfl
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) (one_le_double_pow_degree hG d n s (L + log_height_bound_1 d))

theorem residue_derivation_bounds_of_trace_congruence (hS : number_field_extension_condition_5) (hG : recursive_degree_number_field_log_condition) (hO : logarithmic_height_condition) (int_109 : ∀ d, uniform_estimate d (hom_congruence_of_trace_nondegenerate d 3))
    (hC : generator_and_evaluation_height_bounds) : height_threshold_contradiction := by
  intro k F _ _ _ _ _ d n s
  induction s with
  | zero =>
    intro L x₀ 𝓛 c hd _ _ hs log_height_le_of_size_bound hst _ _ blo_104
    have z := int_109 d k d (2 ^ 2 ^ L) 𝓛 c (projective_coefficient_polynomial k d x₀) le_rfl log_height_le_of_size_bound hst hs
    have ch := (hC k F d x₀ hd).1
    have sl := ((hS k).2 (iterated_height_bound d n 0 L)).1
    have hc0 := lie_word_height_nonneg c
    have : (hom_congruence_of_trace_nondegenerate d 3 (2 ^ 2 ^ L) : ℝ) * height_1 c ≤
        (recursive_height_bound d n 0 L : ℝ) * (height_1 c + number_field_bound (iterated_height_bound d n 0 L) k) := by
      rw [recursive_height_bound]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  | succ s ih =>
    intro L x₀ 𝓛 c hd h0 h1 hs log_height_le_of_size_bound hst hL hX blo_104
    have h_loc_14166 := ((hS k).2 (iterated_height_bound d n (s + 1) L)).1
    have m₁ : number_field_bound (2 ^ recursive_bound_with_fourfold_iterate d n L) k ≤ number_field_bound (iterated_height_bound d n (s + 1) L) k :=
      ((hS k).2 _).2.2 _ (by rw [iterated_height_bound]; exact le_max_left _ _)
    have m₂ : number_field_bound (iterated_height_bound d n s (L + log_height_bound_1 d)) k ≤ number_field_bound (iterated_height_bound d n (s + 1) L) k :=
      ((hS k).2 _).2.2 _ (by rw [iterated_height_bound]; exact le_max_right _ _)
    have hc0 := lie_word_height_nonneg c
    have A1 : (1 : ℝ) ≤ ((2 ^ 2 ^ recursive_bound_with_fourfold_iterate d n L : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have vector_submodule_of_matrix : (1 : ℝ) ≤ (((log_height_bound_2 d L + 1) ^ (d + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
    have constraint_indicator_product : (1 : ℝ) ≤ (recursive_height_bound d n s (L + log_height_bound_1 d) : ℝ) := by
      exact_mod_cast one_le_double_pow_degree hG d n s (L + log_height_bound_1 d)
    rw [recursive_height_bound, Nat.cast_mul, Nat.cast_mul] at blo_104
    set A : ℝ := ((2 ^ 2 ^ recursive_bound_with_fourfold_iterate d n L : ℕ) : ℝ)
    set B : ℝ := (((log_height_bound_2 d L + 1) ^ (d + 1) : ℕ) : ℝ)
    set Fs : ℝ := (recursive_height_bound d n s (L + log_height_bound_1 d) : ℝ)
    set X : ℝ := height_1 c + number_field_bound (iterated_height_bound d n (s + 1) L) k
    have first_variable_not_mem_ideal : 0 ≤ X := by linarith
    have automorphic_norm_condition : 1 ≤ B * Fs := by nlinarith
    have step : A * (height_1 c + number_field_bound (2 ^ recursive_bound_with_fourfold_iterate d n L) k) ≤ ht x₀ :=
      calc A * (height_1 c + number_field_bound (2 ^ recursive_bound_with_fourfold_iterate d n L) k) ≤ A * X :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ A * X * (B * Fs) := le_mul_of_one_le_right (mul_nonneg (by linarith) first_variable_not_mem_ideal) automorphic_norm_condition
        _ = A * B * Fs * X := by ring
        _ ≤ ht x₀ := blo_104
    obtain ⟨h_loc_4366, c', hs', hsz', hst', hh'⟩ := hO k F d n L s x₀ 𝓛 c hd h0 h1 hs log_height_le_of_size_bound hst hL hX step
    refine ih (L + log_height_bound_1 d) x₀ h_loc_4366 c' hd h0 h1 hs' hsz' hst' (by omega) hX ?_
    have hb : height_1 c' + number_field_bound (iterated_height_bound d n s (L + log_height_bound_1 d)) k ≤ B * X := by
      have e : B * X = B * height_1 c + B * number_field_bound (iterated_height_bound d n (s + 1) L) k := by ring
      have : number_field_bound (iterated_height_bound d n (s + 1) L) k ≤ B * number_field_bound (iterated_height_bound d n (s + 1) L) k :=
        le_mul_of_one_le_left (by linarith) vector_submodule_of_matrix
      linarith
    calc Fs * (height_1 c' + number_field_bound (iterated_height_bound d n s (L + log_height_bound_1 d)) k) ≤ Fs * (B * X) :=
          mul_le_mul_of_nonneg_left hb (by linarith)
      _ = 1 * (B * Fs * X) := by ring
      _ ≤ A * (B * Fs * X) := mul_le_mul_of_nonneg_right A1 (mul_nonneg (mul_nonneg (by linarith) (by linarith)) first_variable_not_mem_ideal)
      _ = A * B * Fs * X := by ring
      _ ≤ ht x₀ := blo_104

theorem log_bound_of_residue_derivation_bounds (hS : number_field_extension_condition_5) (exists_residue_derivation_bounds : height_threshold_contradiction) : logarithmic_height_condition_7 := by
  intro r n k F _ _ _ _ _ hd x h0 h1
  by_contra hlt
  rw [not_le] at hlt
  set D := recursive_height_bound r n r (r + n + 2)
  set E := iterated_height_bound r n r (r + n + 2)
  have exists_bounded_automorphy_factor_1 : 1 ≤ number_field_bound E k := ((hS k).2 E).1
  have hY : (0 : ℝ) ≤ ((2 * D : ℕ) : ℝ) * number_field_bound E k := by positivity
  obtain ⟨h_loc_16384, h_lt_234⟩ := number_field_log_condition_holds_1 F n x _ hY hlt
  obtain ⟨𝓛, c, hs, h_le_5831, hc, h_arg_9844⟩ := normalized_presentation_exists k r
  have hsize : 𝓛.Pol_100 (2 ^ 2 ^ (r + n + 2)) := log_bound_monotone _ 0 𝓛 0 _ (Nat.zero_le _) h_le_5831
  refine exists_residue_derivation_bounds k F r n r (r + n + 2) x 𝓛 c hd h0 h1 hs hsize (h_arg_9844 _) le_rfl h_loc_16384 ?_
  rw [hc]
  push_cast at h_lt_234 ⊢
  have padic_field_derivation : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  nlinarith

theorem degree_bound_monotone {d n L L' : ℕ} (h : L ≤ L') : recursive_bound_with_fourfold_iterate d n L ≤ recursive_bound_with_fourfold_iterate d n L' := by
  unfold recursive_bound_with_fourfold_iterate hei_104
  gcongr

theorem log_parameter_lower_bound (hF : logarithmic_comparison_condition) {r n : ℕ} (hr : 0 < r) :
    2 * recursive_height_bound r n r (r + n + 2) ≤ 2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) ∧
      iterated_height_bound r n r (r + n + 2) ≤ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) := by
  have hA := log_height_principle_holds r n hr
  set A := recursive_bound_with_fourfold_iterate r n (r + n + 2 + (r + 1) * log_height_bound_1 r)
  constructor
  · calc 2 * recursive_height_bound r n r (r + n + 2) ≤ 2 * 2 ^ 2 ^ (A + r + 2) := by gcongr; exact hF r n r (r + n + 2)
      _ = 2 ^ (2 ^ (A + r + 2) + 1) := by ring
      _ ≤ 2 ^ 2 ^ (A + r + 3) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) (by omega))
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hA)
  · calc iterated_height_bound r n r (r + n + 2) ≤ 2 ^ recursive_bound_with_fourfold_iterate r n (r + n + 2 + r * log_height_bound_1 r) := polynomial_family_degree _ _ _ _
      _ ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (degree_bound_monotone (by nlinarith))
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

end number_field_height_bound_condition

open number_field_height_bound_condition in
theorem polynomial_relation_of_witt_and_dedekind : number_field_height_bound_condition := by
  intro hS hF hN int_109 hC hD r n k F _ _ _ _ _ hd x h0 h1
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
    exact absurd hd (Module.finrank_pos).ne'
  have h_loc_16251 := number_field_logarithmic_estimate_1 hF
  have sizes := logarithmic_growth_condition_holds_1 hF
  have exists_residue_derivation_bounds := residue_derivation_bounds_of_trace_congruence hS h_loc_16251 (fixed_degree_log_reduction_1 hS hN hD h_loc_16251 sizes log_bound_monotone) int_109 hC
  obtain ⟨hC', hB'⟩ := log_parameter_lower_bound (logarithmic_height_estimate (logarithmic_bound_holds_1 hF) sizes) (n := n) hr
  have h := log_bound_of_residue_derivation_bounds hS exists_residue_derivation_bounds r n k F hd x h0 h1
  have l1 := ((hS k).2 (iterated_height_bound r n r (r + n + 2))).1
  have exists_square_decomposition_of_quartic := ((hS k).2 (iterated_height_bound r n r (r + n + 2))).2.2 _ hB'
  have c2 : ((2 * recursive_height_bound r n r (r + n + 2) : ℕ) : ℝ) ≤
      ((2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ) : ℝ) := by exact_mod_cast hC'
  have c0 : (0 : ℝ) ≤ ((2 * recursive_height_bound r n r (r + n + 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  have e : number_field_bound (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) k =
      Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) := by
    simp only [number_field_bound, log_discriminant]; ring
  refine h.trans ?_
  rw [← e]
  gcongr

end w_arith.FixedDegree_1
