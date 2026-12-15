import P.WeightedLogarithmicDegreeBound_M17409
import P.MapBinarySpecialization_M38393
import P.ExistsMonicSameDegree_M53745
import P.ArithmeticDegreeLowerBounds_M22479

noncomputable section

namespace ExplicitBounds_1.Curves_1

open NumberField Polynomial Module Ari_102 w_arith w_arith.D Ari_102.Pri_101.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

def combine_ternary_degree_bounds (cm cartier_operator_of_perfect_field : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cm a N d + cartier_operator_of_perfect_field a N d * (cm a N d + 1)

private theorem coeff_le_local_height {F : Type} [Field F] [NumberField F]
    (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F) :
    1 + Real.log |(discr F : ℝ)| ≤ local_polynomial_height G α β lam := by
  unfold local_polynomial_height
  linarith [bivariate_coefficient_height_nonneg G, ht_nonneg_of_number_field α, ht_nonneg_of_number_field β, polynomial_height_nonneg_3 lam]

theorem specialization_degree_lower_bounds :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F), Data_1 a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
      1 ≤ d ∧ 1 ≤ local_polynomial_height G α β lam ∧ 1 + Real.log |(discr F : ℝ)| ≤ local_polynomial_height G α β lam ∧
      (AbcStatement_1.ht t ≤ (combine_ternary_degree_bounds (derived_degree_bound auxiliary_degree_bound_2) arithmetic_degree_bound) a N d *
        local_polynomial_height G α β lam ∨
       ∃ (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_arg_5326 : MvPolynomial (Fin 2) (𝓞 F))
         (m0 : 𝓞 F)
         (z : Fin 5 → 𝓞 F),
        WeightedHomogeneousMonic a N rational_matrix_algebra_extension_condition ∧
        Data_1 a N (map_integral_polynomial rational_matrix_algebra_extension_condition) (α₁ : F) (β₁ : F) (h_arg_5326.map (algebraMap (𝓞 F) F)) ∧
        (∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ (combine_ternary_degree_bounds
          (derived_degree_bound auxiliary_degree_bound_2) arithmetic_degree_bound) a N d * local_polynomial_height G α β lam) ∧
        Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ (combine_ternary_degree_bounds (derived_degree_bound
          auxiliary_degree_bound_2) arithmetic_degree_bound) a N d * local_polynomial_height G α β lam ∧
        Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ (combine_ternary_degree_bounds (derived_degree_bound
          auxiliary_degree_bound_2) arithmetic_degree_bound) a N d * local_polynomial_height G α β lam ∧
        (∀ m, Real.log (max 1 (house ((h_arg_5326.coeff m : 𝓞 F) : F))) ≤ (combine_ternary_degree_bounds (derived_degree_bound
          auxiliary_degree_bound_2) arithmetic_degree_bound) a N d * local_polynomial_height G α β lam) ∧
        Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ (combine_ternary_degree_bounds (derived_degree_bound
          auxiliary_degree_bound_2) arithmetic_degree_bound) a N d * local_polynomial_height G α β lam ∧
        (∀ i, (auxiliary_polynomial_pair rational_matrix_algebra_extension_condition m0 i).totalDegree ≤ polynomial_size_bound_by_degree a N d ∧
          (∀ m, Real.log (max 1 (house (((auxiliary_polynomial_pair rational_matrix_algebra_extension_condition m0 i).coeff m : 𝓞 F) : F))) ≤
            (combine_ternary_degree_bounds (derived_degree_bound auxiliary_degree_bound_2) arithmetic_degree_bound) a N d *
              local_polynomial_height G α β lam) ∧
          MvPolynomial.eval z (auxiliary_polynomial_pair rational_matrix_algebra_extension_condition m0 i) = 0) ∧
        (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ weight_vector a l * (AbcStatement_1.ht t +
          (combine_ternary_degree_bounds (derived_degree_bound auxiliary_degree_bound_2) arithmetic_degree_bound) a N d * local_polynomial_height
            G α β lam)) ∧
        (d : ℝ) * (AbcStatement_1.ht t - (combine_ternary_degree_bounds (derived_degree_bound auxiliary_degree_bound_2)
          arithmetic_degree_bound) a N d * local_polynomial_height G α β lam) ≤ derivation_finset_prod (Algebra.norm ℤ (z 0)) ∧
        derivation_finset_prod (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (AbcStatement_1.ht t + (combine_ternary_degree_bounds (derived_degree_bound
          auxiliary_degree_bound_2) arithmetic_degree_bound) a N d * local_polynomial_height G α β lam) ∧
        m0 ≠ 0 ∧ z 0 ≠ 0 ∧
        MvPolynomial.eval ![0, 1] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 ∧
        MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative
          (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have hX := coeff_le_local_height G α β lam
  have hL := log_abs_number_field_discr_nonneg_1 F
  refine ⟨hd ▸ Module.finrank_pos, by linarith, hX, ?_⟩
  have commute_adjoin_of_commute_pow : (0 : ℝ) ≤ derived_degree_bound auxiliary_degree_bound_2 a N d := Nat.cast_nonneg _
  have h_loc_4405 : (0 : ℝ) ≤ arithmetic_degree_bound a N d := Nat.cast_nonneg _
  have hc : (combine_ternary_degree_bounds (derived_degree_bound auxiliary_degree_bound_2) arithmetic_degree_bound a N d : ℝ) =
      derived_degree_bound auxiliary_degree_bound_2 a N d +
        arithmetic_degree_bound a N d * (derived_degree_bound auxiliary_degree_bound_2 a N d + 1) := by
    push_cast [combine_ternary_degree_bounds]
    ring
  rw [hc]
  rcases exists_monic_same_degree a N d F hd G α β lam hD s t hst with h_loc_18716 |
    ⟨rational_matrix_algebra_extension_condition, α₁, β₁, h_arg_5326, s', t', hne_107, h_mem_428, combine_polynomial_atlases, h_loc_20484, h_loc_17461, nonvanishing_on_closed_ball_of_frequently, hei_103, h1t, scaled_root_bound, hlo, height_linear_forms_le, hw⟩
  · left
    have h1 : (0 : ℝ) ≤ derived_degree_bound auxiliary_degree_bound_2 a N d + 1 := by linarith
    nlinarith [mul_nonneg (mul_nonneg h_loc_4405 h1) (by linarith : (0 : ℝ) ≤ local_polynomial_height G α β lam)]
  right
  obtain ⟨m0, z, hlo_150, hm0, hz, h_loc_22453, h_loc_20714, h_le_2626, h_loc_8439, hxz⟩ :=
    weighted_monic_degree_estimate a N d F hd rational_matrix_algebra_extension_condition s' t' _ (mul_nonneg commute_adjoin_of_commute_pow (by linarith)) hD.a1 hD.N2
      hne_107 combine_polynomial_atlases hei_103 h1t scaled_root_bound hw
  generalize local_polynomial_height G α β lam = X at *
  generalize (derived_degree_bound auxiliary_degree_bound_2 a N d : ℝ) = cm at *
  generalize (arithmetic_degree_bound a N d : ℝ) = cartier_operator_of_perfect_field at *
  have h_loc_24386 : 0 ≤ X := by linarith
  have h_loc_22619 : cm * X ≤ (cm + cartier_operator_of_perfect_field * (cm + 1)) * X := by
    nlinarith [mul_nonneg (mul_nonneg h_loc_4405 (by linarith : 0 ≤ cm + 1)) h_loc_24386]
  have h_loc_11889 : cartier_operator_of_perfect_field * (1 + cm * X + Real.log |(discr F : ℝ)|) ≤ (cm + cartier_operator_of_perfect_field * (cm + 1)) * X := by
    nlinarith [mul_nonneg h_loc_4405 (sub_nonneg.2 hX), mul_nonneg commute_adjoin_of_commute_pow h_loc_24386]
  have hqm : cartier_operator_of_perfect_field * (1 + cm * X + Real.log |(discr F : ℝ)|) + cm * X ≤ (cm + cartier_operator_of_perfect_field * (cm + 1)) * X := by
    nlinarith [mul_nonneg h_loc_4405 (sub_nonneg.2 hX)]
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine ⟨rational_matrix_algebra_extension_condition, α₁, β₁, h_arg_5326, m0, z, hne_107, h_mem_428, fun i m => (combine_polynomial_atlases i m).trans h_loc_22619, h_loc_20484.trans h_loc_22619,
    h_loc_17461.trans h_loc_22619, fun m => (nonvanishing_on_closed_ball_of_frequently m).trans h_loc_22619, hm0.trans h_loc_11889,
    fun i => ⟨(hlo_150 i).1, fun m => ((hlo_150 i).2.1 m).trans h_loc_11889, (hlo_150 i).2.2⟩, fun l => ?_, ?_, ?_,
    h_le_2626, h_loc_8439, hei_103, hxz⟩
  · have hwt : 0 ≤ weight_vector a l := by fin_cases l <;> simp [weight_vector]
    exact (hz l).trans (mul_le_mul_of_nonneg_left (by linarith) hwt)
  · exact (mul_le_mul_of_nonneg_left (by linarith) has_matrix_derivative_at_ratio).trans h_loc_22453
  · exact h_loc_20714.trans (mul_le_mul_of_nonneg_left (by linarith) has_matrix_derivative_at_ratio)

def combined_polynomial_bound_1 (c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  (c1 a N d + 1) * (curve_point_vanishing_of_fiber_hypotheses a N d + curve_point_bound_of_auxiliary_bounds a N d + 1) * (4 * bidegree_bound a N + 4)

theorem combined_polynomial_bound_dominates (c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds : ℕ → ℕ → ℕ → ℕ) (a N d J₀ Q : ℕ) :
    J₀ + 1 ≤ combined_polynomial_bound_1 c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d * (J₀ + Q + 1) ∧
    Q ≤ combined_polynomial_bound_1 c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d * (J₀ + Q + 1) ∧
    c1 a N d * Q ≤ combined_polynomial_bound_1 c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d * (J₀ + Q + 1) ∧
    c1 a N d + 1 ≤ combined_polynomial_bound_1 c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d * (J₀ + Q + 1) ∧
    (curve_point_vanishing_of_fiber_hypotheses a N d + curve_point_bound_of_auxiliary_bounds a N d) * (c1 a N d + 1) ≤ combined_polynomial_bound_1 c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d * (J₀ + Q + 1) ∧
    2 * (2 * bidegree_bound a N + 1) * c1 a N d ≤ combined_polynomial_bound_1 c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d * (J₀ + Q + 1) := by
  unfold combined_polynomial_bound_1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc J₀ + 1 ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc Q ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d * Q ≤ (c1 a N d + 1) * 1 * 1 * (J₀ + Q + 1) := by
          rw [mul_one, mul_one]
          exact Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d + 1 = (c1 a N d + 1) * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc (curve_point_vanishing_of_fiber_hypotheses a N d + curve_point_bound_of_auxiliary_bounds a N d) * (c1 a N d + 1)
        ≤ (c1 a N d + 1) * (curve_point_vanishing_of_fiber_hypotheses a N d + curve_point_bound_of_auxiliary_bounds a N d + 1) * 1 * 1 := by
          rw [mul_one, mul_one, mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by gcongr <;> omega
  · calc 2 * (2 * bidegree_bound a N + 1) * c1 a N d ≤
          (c1 a N d + 1) * 1 * (4 * bidegree_bound a N + 4) * 1 := by
          nlinarith
      _ ≤ _ := by gcongr <;> omega

private theorem polynomial_size_bounds {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (hd : 1 ≤ d) :
    2 * (10 * max a d) ≤ d * polynomial_size_bound_by_degree a N d ∧
      1 + 4 * d * (a * N ^ 2 + 1) ≤ 10 * max a d * polynomial_size_bound_by_degree a N d := by
  unfold polynomial_size_bound_by_degree augmented_bidegree_bound
  have hu : a * N ^ 2 ≤ a ^ 2 * N ^ 4 :=
    Nat.mul_le_mul (Nat.le_self_pow two_ne_zero a) (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hau : a ≤ a * N ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hmax : max a d ≤ a + d := max_le (by omega) (by omega)
  have h_le_3456 : 1 ≤ max a d := le_trans ha (le_max_left a d)
  have hda : d ≤ a * d := Nat.le_mul_of_pos_left d ha
  constructor
  · calc 2 * (10 * max a d) ≤ 2 * (d + 1) * (100 * a + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (bidegree_bound a N + 100 * a ^ 2 * N ^         4 + 5) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ d * (2 * (d + 1) * (bidegree_bound a N + 100 * a ^ 2 *        N ^ 4 + 5)) :=
        Nat.le_mul_of_pos_left _ hd
  · calc 1 + 4 * d * (a * N ^ 2 + 1) ≤ 2 * (d + 1) * (100 * (a * N ^ 2) + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (bidegree_bound a N + 100 * a ^ 2 * N ^ 4 + 5) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ 10 * max a d * (2 * (d + 1) * (bidegree_bound a N + 100 * a ^ 2 * N ^ 4 +        5)) :=
          Nat.le_mul_of_pos_left _ (by omega)

theorem height_window_inequality (c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds : ℕ → ℕ → ℕ → ℕ) :
    ∀ (a N d J₀ Q : ℕ), 1 ≤ a → 2 ≤ N → 1 ≤ d → ∀ (X h lx lE : ℝ), 1 ≤ X →
      ((combined_polynomial_bound_1 c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d * (J₀ + Q + 1) : ℕ) : ℝ) * X < h →
      (d : ℝ) * (h - c1 a N d * X) ≤ lx → lx ≤ (d : ℝ) * (h + c1 a N d * X) →
      lE ≤ (curve_point_vanishing_of_fiber_hypotheses a N d : ℝ) * (1 + c1 a N d * X) + curve_point_bound_of_auxiliary_bounds a N d * (1 + c1 a N d * X) +
        2 * d * (a * N ^ 2 + 1) * (h + c1 a N d * X) →
      0 < (10 * max a d : ℕ) * h ∧ (J₀ : ℝ) ≤ (10 * max a d : ℕ) * h ∧ (Q : ℝ) * X ≤ (10 * max a d :
        ℕ) * h ∧
      (Q : ℝ) * (c1 a N d * X) ≤ (10 * max a d : ℕ) * h ∧
      0 ≤ (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * ((10 * max a d : ℕ) * h) = h + c1 a N d * X ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ≤ 1 / 5 ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * a ≤ 1 / 5 ∧
      lx ≤ (10 * max a d : ℕ) * h / 5 ∧
      (d * bidegree_bound a N * ((h + c1 a N d * X) / ((10 * max a d : ℕ) * h)) : ℝ) +
          1 / polynomial_size_bound_by_degree a N d ≤
        (bidegree_bound a N + 1 : ℕ) * (lx / ((10 * max a d : ℕ) * h)) ∧
      lE ≤ polynomial_size_bound_by_degree a N d * ((10 * max a d : ℕ) * h) := by
  intro a N d J₀ Q ha hN hd X h lx lE hX h_loc_15676 hlo height_linear_forms_le h_loc_1640
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, card_orthogonal_set_le⟩ := combined_polynomial_bound_dominates c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d J₀ Q
  obtain ⟨s1, s2⟩ := polynomial_size_bounds ha hN hd
  have h_loc_24386 : (0 : ℝ) ≤ X := by linarith
  have below : ∀ u : ℕ, u ≤ combined_polynomial_bound_1 c1 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds a N d * (J₀ + Q + 1) → (u : ℝ) * X < h :=
    fun u hu => lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) h_loc_24386) h_loc_15676
  have e1 := below _ shifted_commutator_sandwich_eq_zero
  have e2 := below _ mul_106
  have spe_100 := below _ ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have finite_prime_condition_of_max_valuation_diff := below _ scaled_product_le_scaled_sq
  have integral_polynomial_hypothesis_of_aux_conditions := below _ connected_invariant_open_comparison
  have eval_zero_combination_eq_sq := below _ card_orthogonal_set_le
  push_cast at e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions eval_zero_combination_eq_sq
  have r1 : (2 : ℝ) * ((10 * max a d : ℕ) : ℝ) ≤ d * polynomial_size_bound_by_degree a N d := by
    exact_mod_cast s1
  have r2 : (1 : ℝ) + 4 * d * (a * N ^ 2 + 1) ≤
      ((10 * max a d : ℕ) : ℝ) * polynomial_size_bound_by_degree a N d := by
    exact_mod_cast s2
  have h_loc_21610 : (10 : ℝ) * a ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_left a d
    exact_mod_cast (by omega : 10 * a ≤ 10 * max a d)
  have h_loc_11717 : (10 : ℝ) * d ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_right a d
    exact_mod_cast (by omega : 10 * d ≤ 10 * max a d)
  have bounded_relation_complexity_of_section_coordinate : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have pow_100 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have matrix_comparison_of_local_data : (0 : ℝ) < polynomial_size_bound_by_degree a N d := by
    have : 0 < polynomial_size_bound_by_degree a N d := by
      unfold polynomial_size_bound_by_degree augmented_bidegree_bound; positivity
    exact_mod_cast this
  rw [Nat.cast_add_one]
  set m : ℝ := ((10 * max a d : ℕ) : ℝ)
  set c : ℝ := (c1 a N d : ℝ)
  set k : ℝ := (polynomial_size_bound_by_degree a N d : ℝ)
  set n : ℝ := (bidegree_bound a N : ℝ)
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have form_nonneg_of_mem : 0 ≤ n := Nat.cast_nonneg _
  have h_le_199 : 0 ≤ c * X := mul_nonneg hc0 h_loc_24386
  have log_height_linear_family : 0 < h := by linarith
  have blo_104 : 0 < m * h := mul_pos (by linarith) log_height_linear_family
  have h_le_3312 : 10 * h ≤ m * h := mul_le_mul_of_nonneg_right (by linarith) log_height_linear_family.le
  have h2h : h + c * X ≤ 2 * h := by linarith
  refine ⟨blo_104, ?_, by linarith, by linarith, div_nonneg (by linarith) blo_104.le,
    div_mul_cancel₀ _ blo_104.ne', ?_, ?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
  · rw [div_le_iff₀ blo_104]
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ blo_104]
    linarith [mul_le_mul_of_nonneg_right h2h (by linarith : (0 : ℝ) ≤ a),
      mul_le_mul_of_nonneg_right h_loc_21610 log_height_linear_family.le]
  · linarith [mul_le_mul_of_nonneg_left h2h (by linarith : (0 : ℝ) ≤ d),
      mul_le_mul_of_nonneg_right h_loc_11717 log_height_linear_family.le]
  · have g1 : (n + 1) * (d * (h - c * X)) ≤ (n + 1) * lx :=
      mul_le_mul_of_nonneg_left hlo (by linarith)
    have g2 : (d : ℝ) * (2 * (2 * n + 1) * c * X) ≤ d * h :=
      mul_le_mul_of_nonneg_left eval_zero_combination_eq_sq.le (by linarith)
    have key : d * h / 2 ≤ (n + 1) * lx - d * n * (h + c * X) := by linarith
    have grading_compatibility_of_conjugation : 1 / k ≤ ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
      rw [div_le_div_iff₀ matrix_comparison_of_local_data blo_104]
      linarith [mul_le_mul_of_nonneg_right key matrix_comparison_of_local_data.le, mul_le_mul_of_nonneg_right r1 log_height_linear_family.le]
    calc (d : ℝ) * n * ((h + c * X) / (m * h)) + 1 / k
        ≤ d * n * ((h + c * X) / (m * h)) + ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
          linarith
      _ = (n + 1) * (lx / (m * h)) := by ring
  · have f1 : ((curve_point_vanishing_of_fiber_hypotheses a N d : ℝ) + curve_point_bound_of_auxiliary_bounds a N d) * (1 + c * X) ≤
        ((curve_point_vanishing_of_fiber_hypotheses a N d : ℝ) + curve_point_bound_of_auxiliary_bounds a N d) * ((c + 1) * X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have f2 : (2 * d * (a * N ^ 2 + 1) : ℝ) * (h + c * X) ≤
        (2 * d * (a * N ^ 2 + 1) : ℝ) * (2 * h) :=
      mul_le_mul_of_nonneg_left h2h (by positivity)
    linarith [mul_le_mul_of_nonneg_right r2 log_height_linear_family.le]

def perfect_field_bound_transform (cartier_operator_of_perfect_field : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  combined_polynomial_bound_1 (combine_ternary_degree_bounds (derived_degree_bound auxiliary_degree_bound_2) cartier_operator_of_perfect_field)
    (combined_degree_bound_3 (recursive_degree_estimate_1 auxiliary_degree_bound_2) logarithmic_degree_bound_parameter) (ternary_function_degree_bound auxiliary_degree_bound_2)

theorem arithmetic_degree_estimate_2 : number_field_bound_spec (perfect_field_bound_transform arithmetic_degree_bound) := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst h_loc_15676
  obtain ⟨exists_normalized_moment_derivative, hX1, hXD, eval2_smul_of_is_homogeneous⟩ := specialization_degree_lower_bounds a N d F hd G α β lam hD s t hst
  have hc1 := (combined_polynomial_bound_dominates (combine_ternary_degree_bounds (derived_degree_bound auxiliary_degree_bound_2)
    arithmetic_degree_bound) (combined_degree_bound_3 (recursive_degree_estimate_1 auxiliary_degree_bound_2) logarithmic_degree_bound_parameter)
    (ternary_function_degree_bound auxiliary_degree_bound_2) a N d J₀ Q).2.2.2.1
  have hcR : (combine_ternary_degree_bounds (derived_degree_bound auxiliary_degree_bound_2) arithmetic_degree_bound a N d : ℝ) *
      local_polynomial_height G α β lam < AbcStatement_1.ht t :=
    (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hc1) (by linarith)).trans h_loc_15676
  rcases eval2_smul_of_is_homogeneous with h_loc_18716 | ⟨rational_matrix_algebra_extension_condition, α₁, β₁, h_arg_5326, m0, z, hne_107, h_mem_428, combine_polynomial_atlases, h_loc_20484, h_loc_17461, nonvanishing_on_closed_ball_of_frequently, commute_adjoin_of_commute_pow, hlo_150, hz,
    hlo, height_linear_forms_le, hm0, h_loc_8439, hei_103, hxz⟩
  · linarith
  obtain ⟨E₃, specialize_rename_eq_aeval, h_arg_5632, h_arg_7680⟩ := weighted_monic_integral_estimate a N d F hd rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326 _
    (by positivity) hne_107 h_mem_428 hei_103 combine_polynomial_atlases h_loc_20484 h_loc_17461 nonvanishing_on_closed_ball_of_frequently
  set c1 := combine_ternary_degree_bounds (derived_degree_bound auxiliary_degree_bound_2) arithmetic_degree_bound
  have hΛ : 0 ≤ (c1 a N d : ℝ) * local_polynomial_height G α β lam := by positivity
  have h_loc_8973 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤
      AbcStatement_1.ht t + c1 a N d * local_polynomial_height G α β lam := by simpa [weight_vector] using hz 0
  have h_loc_9725 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
      AbcStatement_1.ht t + c1 a N d * local_polynomial_height G α β lam := by simpa [weight_vector] using hz 2
  obtain ⟨E, h_loc_1940, h_arg_3007, h_loc_1640, h_loc_16582⟩ := weighted_monic_height_estimate_1 a N d F hd rational_matrix_algebra_extension_condition m0 z E₃ _ _ hΛ
    (by linarith) specialize_rename_eq_aeval hne_107 combine_polynomial_atlases commute_adjoin_of_commute_pow h_loc_8973 h_loc_9725 hm0 h_loc_8439 hei_103 hxz fun q => (hlo_150 q).2.2
  obtain ⟨h_loc_7132, h_loc_16021, h_le_1874, one_sub_commutes_ad, h_le_4907, h_le_7537, h_loc_6533, h_loc_878, h_le_2154, h_loc_15008, h_arg_4865⟩ :=
    height_window_inequality c1 (combined_degree_bound_3 (recursive_degree_estimate_1 auxiliary_degree_bound_2) logarithmic_degree_bound_parameter)
      (ternary_function_degree_bound auxiliary_degree_bound_2) a N d J₀ Q hD.a1 hD.N2 exists_normalized_moment_derivative _ _ _ (derivation_finset_prod E) hX1 h_loc_15676 hlo height_linear_forms_le
      (by linarith)
  generalize ((10 * max a d : ℕ) : ℝ) * AbcStatement_1.ht t = J at *
  generalize (AbcStatement_1.ht t + c1 a N d * local_polynomial_height G α β lam) / J = τ at *
  refine ⟨J, rational_matrix_algebra_extension_condition, m0, z, τ, E, h_loc_16021, (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)).trans h_le_1874,
    h_le_4907, fun l => ⟨?_, ?_⟩, fun i => ⟨(hlo_150 i).1, fun m => ?_, (hlo_150 i).2.2⟩, h_le_2154, h_loc_15008, h_loc_1940, h_arg_4865,
    fun p _ σ h_loc_19534 hkp => ?_⟩
  · exact (hz l).trans_eq (by linear_combination (-(weight_vector a l)) * h_le_7537)
  · fin_cases l <;> simp [weight_vector] <;> linarith
  · exact (mul_le_mul_of_nonneg_left ((hlo_150 i).2.1 m) (Nat.cast_nonneg Q)).trans one_sub_commutes_ad
  · obtain ⟨h_loc_10291, h_ne_zero_1021, h_ne_zero_299, hx', hm', h_loc_22248⟩ := h_loc_16582 p σ h_loc_19534
    exact ⟨_, _, _, h_loc_10291, h_arg_7680 p σ (fun h => h_loc_19534 (h.trans h_arg_3007)) hkp, h_ne_zero_1021, h_ne_zero_299, hx', hm', h_loc_22248⟩

end ExplicitBounds_1.Curves_1
