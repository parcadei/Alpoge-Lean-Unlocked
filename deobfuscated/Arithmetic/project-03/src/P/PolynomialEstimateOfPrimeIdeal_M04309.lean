module
public import P.LevelPolynomialData_M77217
public import P.PolynomialConditionOfLocalEstimates_M58536

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def bivariate_witt_lift (p : ℕ) [Fact p.Prime] (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    WittCoordinateLift p (level_polynomial_index R) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : level_polynomial_data R => n) :=
  fun j => aeval (exists_universal_support_polynomial p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (level_polynomial F R j)

def padic_polynomial_substitution_1 (p : ℕ) [Fact p.Prime] (n R : ℕ) :
    Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : level_polynomial_data R => n) :=
  rename fun v => (⟨(binary_variable_index R v.1.1, v.1.2), v.2⟩ : RelationTerm (fun _ : level_polynomial_data R => n))

def level_height (R : ℕ) : level_polynomial_data R → ℝ := fun l => if l = Sum.inl 2 then 1 else 0

def prime_pow_dvd_eval_one_zero_condition : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (l k : ℕ), F.IsHomogeneous d → IsCoprime x y → l.Prime →
    (l : ℤ) ^ k ∣ y → (l : ℤ) ^ k ∣ exists_partial_specialization_lift F x y → (l : ℤ) ^ k ∣ exists_partial_specialization_lift F 1 0

def polynomial_conversion_condition : Prop :=
  ∀ a₀ y m : ℤ, a₀ ≠ 0 → y ≠ 0 → m ≠ 0 →
    (∀ l k : ℕ, l.Prime → (l : ℤ) ^ k ∣ y → (l : ℤ) ^ k ∣ m → (l : ℤ) ^ k ∣ a₀) →
    distinguished_relation_term a₀ y m * integer_parameter_bound a₀ y m = y.natAbs ∧ integer_parameter_bound a₀ y m ∣ a₀.natAbs ∧ congruence_bound a₀ y m ∣ m.natAbs ∧
      m.natAbs / congruence_bound a₀ y m ∣ a₀.natAbs ∧ Nat.Coprime (congruence_bound a₀ y m) (distinguished_relation_term a₀ y m)

def iterate_weight_inequality_condition : Prop :=
  ∀ n r v : ℕ, 1 ≤ n → 2 ≤ r → n ≤ r → 1 ≤ v →
    valuation_exponent_quotient r v ≤ r ^ 2 ∧ iterate_weight_profile_1 r v * valuation_exponent_quotient r v ≤ v ∧
      (v : ℝ) - ((iterate_weight_profile_1 r v * (valuation_exponent_quotient r v - (n - 1)) : ℕ) : ℝ) ≤ ((min v (n - 1) : ℕ) : ℝ) + n * v / r

def polynomial_relation_property : Prop :=
  iterate_weight_inequality_condition → ∀ (r : ℕ) (a₀ y m : ℤ), 2 ≤ r → m ≠ 0 →
    (∀ e, integer_specialization_bound r e a₀ y m ^ e ∣ m.natAbs) ∧ (∀ e e', e ≠ e' → Nat.Coprime (integer_specialization_bound r e a₀ y m) (integer_specialization_bound r e' a₀ y m)) ∧
      ∀ e, Nat.Coprime (integer_specialization_bound r e a₀ y m) (distinguished_relation_term a₀ y m)

def log_congruence_bound_estimate : Prop :=
  iterate_weight_inequality_condition → ∀ (n r : ℕ) (a₀ y m : ℤ), 2 ≤ r → n ≤ r → 1 ≤ n → m ≠ 0 →
    Real.log (congruence_bound a₀ y m) - projective_height_1 (n - 1) m - n / r * Real.log |(m : ℝ)| ≤
      ∑ e ∈ Finset.range (r ^ 2 + 1), ((e - (n - 1) : ℕ) : ℝ) * Real.log (integer_specialization_bound r e a₀ y m)

def polynomial_elimination_condition_16 : Prop :=
  ∀ (d K e t₀ k : ℕ) (κ β η s L M root_system_element G : ℝ), 0 < K + e → s = 1 / ((K : ℝ) + e) → 0 ≤ η → η ≤ β / 2 →
    η ≤ s / 2 → 0 ≤ L → 0 ≤ M → M ≤ (1 + s) * d → 3 ≤ t₀ → 0 < k → (1 - η) * L ≤ root_system_element →
    (M - η - (d - κ) + β / 2) * L ≤ G → (e : ℝ) + 3 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 2) →
    (1 + s) * (K + e) * L - ((t₀ : ℝ) - 1) * ((1 + s) * d - M) * L + 4 * ((d : ℝ) + 2) * L / k ≤
      K * root_system_element + ((t₀ : ℝ) - 2) * G

def polynomial_specialization_condition_9 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (i i' : ι) (e j : ℕ)
    (hj : j < dep i), j ≤ e →
    ((exists_universal_support_polynomial p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) i) ^ e * exists_universal_support_polynomial p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) i').coeff j ∈
      Ideal.span {(X (⟨(i, 0), lt_of_le_of_lt (Nat.zero_le j) hj⟩ : RelationTerm dep) : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep) ^
        ((e - j) * p ^ j)}

def witt_substitution_filtered_reduction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k t R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n))
    (E lam s M : ℝ) (τ : level_polynomial_data R → ℝ), 1 ≤ n → 1 ≤ d → F.IsHomogeneous d →
    A ∈ weighted_polynomial_subspace p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 E →
    E ≤ k → A ∈ witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (eval_bivariate_int_polynomial_witt p n F) t → 0 ≤ lam → 0 ≤ s → 0 ≤ M →
    M ≤ d * (1 + s) → (∀ l, 0 ≤ τ l) → τ (Sum.inl 0) ≤ (1 + s) * lam → τ (Sum.inl 1) ≤ (1 + s) * lam →
    τ (Sum.inl 2) ≤ M * lam →
    ∃ P ∈ weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k ⊓
        weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) τ
          (lam * ((1 + s) * E - ((t : ℝ) - 1) * ((1 + s) * d - M))) ⊓
        weighted_polynomial_submodule_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (level_height R) ((t : ℝ) - 1),
      padic_polynomial_substitution_1 p n R A - P ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (bivariate_witt_lift p n R F) *
        weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k

def witt_power_mul_filtered_membership : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k R K : ℕ) (F : MvPolynomial (Fin 2) ℤ)
    (B : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : level_polynomial_data R => n), 1 ≤ n → K ≤ k →
    B ∈ weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((k - K : ℕ) : ℝ) →
    disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 1) : MvPolynomial (level_polynomial_data R) ℤ)) ^ K * B ∈
      (Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p)
          {disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 3) : MvPolynomial (level_polynomial_data R) ℤ)) ^ K} ⊔
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (bivariate_witt_lift p n R F)) * weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k

def witt_level_weight_filtered_membership : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (g : ℕ) (e : Fin R)
    (E : ℝ) (P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : level_polynomial_data R => n), 1 ≤ n → ((e : ℕ) + 1 : ℝ) * E ≤ k →
    P ∈ weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 E ⊓
      weighted_polynomial_submodule_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (level_height R) ((g : ℝ) + 1) →
    P ∈ (Submodule.span (PrimeLocalAnalysis.padic_matrix_set_transform p)
          {disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inr (e, 0)) : MvPolynomial (level_polynomial_data R) ℤ)) ^
            (((e : ℕ) - (n - 1)) * g)} ⊔
        associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (bivariate_witt_lift p n R F)) * weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k

def polynomial_reduction_condition_7 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n r H : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), 1 ≤ n → ¬ (p : ℤ) ∣ x * y →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : level_polynomial_data (r ^ 2 + 1) => n) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (bivariate_coefficient_vector r F x y))
      (disjoint_average_norm_dist_bounds p (fun _ : level_polynomial_data (r ^ 2 + 1) => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H)) ≠ 0

def polynomial_degree_condition_13 : Prop :=
  polynomial_degree_reduction → witt_pair_factorization_spec → polynomial_degree_property → polynomial_size_property → polynomial_degree_conclusion → polynomial_support_property → polynomial_specialization_condition_9 → witt_substitution_filtered_reduction → witt_power_mul_filtered_membership →
    witt_level_weight_filtered_membership → polynomial_reduction_condition_7 → ∀ (n d k r K h e t₀ ν : ℕ), 3 ≤ d → 3 ≤ t₀ → 1 ≤ r → auxiliary_index_condition n d k K h e t₀ ν →
      (r ^ 2 + 1) * (K + e) ≤ k → uniform_degree_bound_1 n d e ν → effective_polynomial_bound n d k r K h e t₀

def auxiliary_polynomial_degree_condition : Prop := ∀ (d : ℕ) (κ : ℝ), 1 ≤ d → ridout_condition 2 d κ → Real.sqrt (2 * d) ≤ κ

def auxiliary_polynomial_condition_2 : Prop :=
  binomial_majority_tail_scaling → ∀ n d t : ℕ, 3 ≤ n → 3 ≤ d → ∀ κ : ℝ, ridout_condition n d κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ K h e t₀ ν : ℕ,
      effective_polynomial_estimate_1 n d (level_elimination_degree_bound n d t) (level_degree_growth_bound n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      auxiliary_index_condition n d (level_elimination_degree_bound n d t) K h e t₀ ν ∧ 0 < e ∧ 2 * (ν + 2) ≤ e + 4 ∧
      (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * ridout_bound n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1

def polynomial_coefficient_condition_9 : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ κ : ℝ, Real.sqrt (2 * d) ≤ κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ K h e t₀ : ℕ,
      effective_polynomial_estimate_1 2 d (level_elimination_degree_bound 2 d t) (level_degree_growth_bound 2 d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      effective_polynomial_bound 2 d (level_elimination_degree_bound 2 d t) (level_degree_growth_bound 2 d t) K h e t₀

def auxiliary_polynomial_height_condition : Prop := ∀ (d : ℕ) (κ : ℝ), 1 ≤ d → degree_growth_condition_with_real_parameter 2 d κ → Real.sqrt (2 * d) ≤ κ

def auxiliary_polynomial_lifting : Prop :=
  ∀ n d t : ℕ, 3 ≤ n → 3 ≤ d → ∀ κ : ℝ, degree_growth_condition_with_real_parameter n d κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ (K h e t₀ ν : ℕ) (lam : ℝ),
      effective_polynomial_estimate_1 n d (level_elimination_degree_bound n d t) (level_degree_growth_bound n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      auxiliary_index_condition n d (level_elimination_degree_bound n d t) K h e t₀ ν ∧ 0 < e ∧ 0 ≤ lam ∧
      (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n)

def auxiliary_polynomial_bound_2 : Prop := prime_pow_dvd_eval_one_zero_condition → polynomial_conversion_condition → iterate_weight_inequality_condition → polynomial_relation_property → log_congruence_bound_estimate → polynomial_elimination_condition_16 → polynomial_approximation_criterion

theorem polynomial_estimate_of_prime_ideal (hC : binomial_majority_tail_scaling) (hP : auxiliary_polynomial_condition_2) (hP2 : polynomial_coefficient_condition_9) (hK : auxiliary_polynomial_degree_condition)
    (h5 : uniform_degree_bound_of_ridout_inequality) (hA : polynomial_degree_condition_13) (h1 : polynomial_degree_reduction) (h2 : witt_pair_factorization_spec) (h4 : polynomial_degree_property) (abv_100 : polynomial_size_property)
    (h7 : polynomial_degree_conclusion) (h_loc_9582 : polynomial_support_property) (hW : polynomial_specialization_condition_9) (h_loc_102 : witt_substitution_filtered_reduction) (hY : witt_power_mul_filtered_membership) (hE : witt_level_weight_filtered_membership)
    (hlo_156 : polynomial_reduction_condition_7) : polynomial_bound_condition_1 := by
  intro n d t hn hd κ hκ hβ
  rcases hκ with hκ | ⟨rfl, hκ⟩
  · rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · obtain rfl : n = 2 := by omega
      exact hP2 d t hd κ (hK d κ (by omega) hκ) hβ
    · obtain ⟨K, h, e, t₀, ν, hG, hA', he, hν, hc⟩ := hP hC n d t hn3 hd κ hκ hβ
      have ht := hG.2.1
      have h_loc_23653 := hG.2.2.2.2.2.2.2.2.2.1
      have hr : 1 ≤ level_degree_growth_bound n d t := le_trans (by norm_num) hG.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 abv_100 h7 h_loc_9582 hW h_loc_102 hY hE hlo_156 n d _ _ K h e t₀ ν hd ht hr hA' h_loc_23653
        (h5 n d e ν hA'.1 he hν hc)⟩
  · exact hP2 d t hd κ hκ hβ

theorem polynomial_estimate_of_weight_bounds (hP : auxiliary_polynomial_lifting) (hP2 : polynomial_coefficient_condition_9) (hK : auxiliary_polynomial_height_condition) (h5 : uniform_degree_bound_of_lambda_inequality)
    (hA : polynomial_degree_condition_13) (h1 : polynomial_degree_reduction) (h2 : witt_pair_factorization_spec) (h4 : polynomial_degree_property) (abv_100 : polynomial_size_property) (h7 : polynomial_degree_conclusion)
    (h_loc_9582 : polynomial_support_property) (hW : polynomial_specialization_condition_9) (h_loc_102 : witt_substitution_filtered_reduction) (hY : witt_power_mul_filtered_membership) (hE : witt_level_weight_filtered_membership) (hlo_156 : polynomial_reduction_condition_7) :
    admissible_degree_condition degree_dimension_condition := by
  intro n d t hn hd κ hκ hβ
  rcases hκ with hκ | ⟨rfl, hκ⟩
  · rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · obtain rfl : n = 2 := by omega
      exact hP2 d t hd κ (hK d κ (by omega) hκ) hβ
    · obtain ⟨K, h, e, t₀, ν, lam, hG, hA', he, hl, hc⟩ := hP n d t hn3 hd κ hκ hβ
      have ht := hG.2.1
      have h_loc_23653 := hG.2.2.2.2.2.2.2.2.2.1
      have hr : 1 ≤ level_degree_growth_bound n d t := le_trans (by norm_num) hG.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 abv_100 h7 h_loc_9582 hW h_loc_102 hY hE hlo_156 n d _ _ K h e t₀ ν hd ht hr hA' h_loc_23653
        (h5 n d e ν lam hA'.1 he hl hc)⟩
  · exact hP2 d t hd κ hκ hβ

theorem polynomial_estimate_of_core (hL : auxiliary_polynomial_bound_2) (h1 : prime_pow_dvd_eval_one_zero_condition) (h2 : polynomial_conversion_condition) (h3 : iterate_weight_inequality_condition) (h4 : polynomial_relation_property) (h5 : log_congruence_bound_estimate)
    (abv_100 : polynomial_elimination_condition_16) : polynomial_approximation_criterion := hL h1 h2 h3 h4 h5 abv_100

end w_arith.Roth_1
