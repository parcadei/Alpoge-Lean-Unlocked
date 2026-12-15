import P.ExistsUniformValuationBoundOfIsAlgebra_M95527
import P.VanishingOfOppositeLinearForms_M23309

section

namespace ExplicitBounds_1

open NumberField

theorem AbcStatement_1.EtaleSolution.mono {d : ℕ} {ε ε' A : ℝ} (hε : ε ≤ ε') (h : AbcStatement_1.EtaleSolution d ε A) :
    AbcStatement_1.EtaleSolution d ε' A := by
  intro F _ _ hF x h0 h1
  have := mul_le_mul_of_nonneg_right hε (w_arith.logarithmic_radical_nonneg x)
  linarith [h F hF x h0 h1]

theorem six_mul_rank_pow_le_weight {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    6 * r ^ 4 ≤ w_arith.translated_modular_norm.pow_mul_unit_identity d r s l m κ ∧ 50 * d ≤ w_arith.translated_modular_norm.pow_mul_unit_identity d r s l m κ ∧
      ∀ j < d + 1, w_arith.translated_modular_norm.bilinear_mem_span_of_mem_span d s l m κ j ≤ w_arith.translated_modular_norm.pow_mul_unit_identity d r s l m κ := by
  have h0 : 0 < r ^ 4 := by positivity
  have h1 : 0 < w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s + 1) + w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (d + 1) := by
    unfold w_arith.translated_modular_norm.cross_ratios_in_subfield; positivity
  have h2 : 100 * d * r ^ 4 ≤ w_arith.translated_modular_norm.pow_mul_unit_identity d r s l m κ := Nat.le_mul_of_pos_right _ h1
  have h3 : w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s + 1) + w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (d + 1) ≤
      w_arith.translated_modular_norm.pow_mul_unit_identity d r s l m κ := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨by nlinarith, by nlinarith, fun j hj => le_trans ?_ h3⟩
  cases j with
  | zero => exact le_add_right (Nat.mul_le_mul_left _ (by omega))
  | succ j => exact le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj.le))

theorem scaled_sum_le_configuration_bound_succ {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) :
    7 * d * ∑ i ∈ Finset.range j, w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (i + 1) ≤ w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (j + 1 + 1) = 8 * d * w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (j + 1) := by
      unfold w_arith.translated_modular_norm.configuration_permutation_subgroup; ring
    have := Nat.le_mul_of_pos_left (w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (j + 1)) hd
    rw [Finset.sum_range_succ, e]
    nlinarith

theorem configuration_bound_mono {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) :
    w_arith.translated_modular_norm.configuration_permutation_subgroup d κ i ≤ w_arith.translated_modular_norm.configuration_permutation_subgroup d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

theorem scaled_parameter_le_configuration_bound_succ {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) :
    8 * d * (κ + 1) ≤ w_arith.translated_modular_norm.configuration_permutation_subgroup d κ (j + 1) := by
  simpa [w_arith.translated_modular_norm.configuration_permutation_subgroup] using configuration_bound_mono hd κ (show 1 ≤ j + 1 by omega)

theorem integer_log_size_nonneg (x : ℤ) : 0 ≤ w_arith.derivation_finset_prod x :=
  Real.log_nonneg (le_max_left _ _)

theorem modular_norm_nonneg {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ w_arith.translated_modular_norm.lie_hom_of_commutator x :=
  Real.log_nonneg (le_max_left _ _)

theorem one_le_field_log_bound (F : Type) [Field F] [NumberField F] :
    1 ≤ w_arith.translated_modular_norm.number_field_log_bound F := by
  have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg this
  unfold w_arith.translated_modular_norm.number_field_log_bound
  linarith

theorem integer_weight_mul_le_2 (x y : ℤ) : w_arith.derivation_finset_prod (x * y) ≤ w_arith.derivation_finset_prod x + w_arith.derivation_finset_prod y := by
  unfold w_arith.derivation_finset_prod
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem abs_norm_le_house_pow_finrank {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← Algebra.coe_norm_int x]
    simp
  rw [h, Algebra.norm_eq_prod_embeddings ℚ ℂ, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ,
    ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem norm_height_le {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    w_arith.derivation_finset_prod (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * w_arith.translated_modular_norm.lie_hom_of_commutator x := by
  unfold w_arith.derivation_finset_prod w_arith.translated_modular_norm.lie_hom_of_commutator
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity)
    (max_le (one_le_pow₀ (le_max_left _ _)) ((abs_norm_le_house_pow_finrank x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

theorem norm_le_two_of_abs_le_three {F : Type} [Field F] [NumberField F] {c : ℤ} (hc : |c| ≤ 3) :
    w_arith.translated_modular_norm.lie_hom_of_commutator (c : 𝓞 F) ≤ 2 := by
  have h1 : house ((c : 𝓞 F) : F) ≤ 3 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun φ => ?_
    have : canonicalEmbedding F ((c : 𝓞 F) : F) φ = (c : ℂ) := by simp
    rw [this, Complex.norm_intCast]
    exact_mod_cast hc
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < max 1 (house ((c : 𝓞 F) : F)) by positivity)
  have h3 : max 1 (house ((c : 𝓞 F) : F)) ≤ 3 := max_le (by norm_num) h1
  unfold w_arith.translated_modular_norm.lie_hom_of_commutator
  linarith

end ExplicitBounds_1
