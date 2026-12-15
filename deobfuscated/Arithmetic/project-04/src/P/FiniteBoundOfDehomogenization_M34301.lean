import P.ScaleDominates_M61470
import P.Cone_M63908

set_option autoImplicit false
namespace UniformPoints_1.FiniteFieldGenerators_1.C
open UniformPoints_1.C UniformBounds_1

theorem finite_bound_of_dehomogenization (compact_chart_density_gluing : UniformPoints_1.C.padic_complex_absolute_value_condition) (differential_span_of_derivation_stability : UniformPoints_1.C.absolute_value_bound_statement) (one : UniformPoints_1.C.number_field_mv_polynomial_condition) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) : UniformPoints_1.C.valuation_bound_principle := by
  rintro n b local_congruence_of_intertwining exi_122 ih k K _ _ _ _ fg σ _ _ z D exists_valuation_comparison_family _ μ l' coordinate_bound_of_growth exists_iterate_stable_prime_subset rfl mu_ne_zero group_action_of_lie_data lw'
  classical
  obtain ⟨l, lw, least⟩ : ∃ l, Lw D μ l ∧ ∀ m, Lw D μ m → l ≤ m := ⟨_, Nat.find_spec (⟨l', lw'⟩ : ∃ l, Lw D μ l), fun m => Nat.find_min' _⟩
  obtain ⟨β, s0, s1⟩ : ∃ β : ℕ → ℕ, β 0 = 1 ∧ ∀ d, β (d + 1) = b d := ⟨fun d => d.casesOn 1 b, rfl, fun _ => rfl⟩
  have bounded_rename_monomial_mul_var : Monotone β := monotone_nat_of_le_succ fun d => by
    cases d with
    | zero => rw [s0, s1]; exact exi_122
    | succ d => rw [s1, s1]; exact local_congruence_of_intertwining d.le_succ
  have h_ne_zero_720 : ∀ d, 0 < β d := fun d => (s0.ge.trans (bounded_rename_monomial_mul_var d.zero_le) : 1 ≤ β d)
  rw [show ∏ d ∈ Finset.range (Fintype.card σ), b d = ∏ d ∈ Finset.range (Fintype.card σ + 1), β d by simp only [Finset.prod_range_succ', s0, s1, mul_one]]
  refine ⟨l, (le_or_gt l (2 * (32 * (Fintype.card σ + 3) ^ 3 * β (Fintype.card σ)))).elim (le_exp_mul_prod h_ne_zero_720) fun exi_138 => ?_, lw⟩
  obtain ⟨weighted_polynomial_value, tb, polynomial_size_bound_5⟩ := con_100 fg exists_valuation_comparison_family.tb (exists_iterate_stable_prime_subset trivial)
  obtain ⟨E, even_coordinate_form, -⟩ := (exists_homogeneous_of_bounded_polynomial k (RatFunc K) weighted_polynomial_value (Option σ) _ tb).1
  obtain ⟨v1, J, complex_block_matrix, g1, lo⟩ := compact_chart_density_gluing k K (RatFunc K) σ z D RatFunc.X E exists_valuation_comparison_family RatFunc.adjoin_X even_coordinate_form μ l group_action_of_lie_data lw
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ c j, power_span D μ (RatFunc.X : RatFunc K) c ^ (j + 1) ≤ power_span D μ RatFunc.X ((j + 1) * c) := fun c j => by
    induction j with
    | zero => rw [zero_add, pow_one, one_mul]
    | succ j h => rw [pow_succ, add_one_mul (j + 1)]; exact (mul_le_mul' h le_rfl).trans (v1 _ _).2
  have h_lt_532 : ∀ d, (0 : ℝ) < (4 * (32 * (Fintype.card σ + 3) ^ 3 * β d) * J : ℕ) := fun d => Nat.cast_pos.2 (by have := h_ne_zero_720 d; positivity)
  refine count_1 h_ne_zero_720 complex_block_matrix lo (differential_span_of_derivation_stability k (RatFunc K) weighted_polynomial_value polynomial_size_bound_5 (Fintype.card σ + 1) (tb.cardinalMk_eq_trdeg.symm.trans (by simp)) (power_span D μ RatFunc.X (2 * l * J))
    (fun d => ((4 * (32 * (Fintype.card σ + 3) ^ 3 * β d) * J : ℕ) : ℝ)⁻¹) (v1 _ 0).1 (fun e => ?_) g1 (fun d => inv_pos.2 (h_lt_532 d))
    (fun d d' q => inv_anti₀ (h_lt_532 d) (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (bounded_rename_monomial_mul_var q)))))) fun F d j N pol_113 tr lt eventually_eq_of_equal_invariants uniform_arithmetic_bounds => ?_)
  · have := lo 1 one_pos
    rw [pow_one, e, finrank_bot, mul_zero, one_mul] at this
    exact (mul_pos lw.1 (pow_pos complex_block_matrix _)).not_ge this
  rw [inv_mul_le_iff₀' (h_lt_532 d), ← Nat.cast_mul, Nat.cast_le]
  rcases N.eq_zero_or_pos with rfl | is_compatible_lie_extension
  · exact Nat.zero_le _
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero eventually_eq_of_equal_invariants.ne'
  obtain ⟨ι, ist_101, ite_101, t, D', τ, ω, γ, a1, a2, s, ⟨r, u, c, a3, le_one_sub_inv_mul⟩, iterate_two_pow_le_ack⟩ := uniform_arithmetic_bounds
  obtain ⟨m, le, q⟩ := one k K (RatFunc K) σ z D RatFunc.X E exists_valuation_comparison_family RatFunc.adjoin_X even_coordinate_form μ l F coordinate_bound_of_growth (exists_iterate_stable_prime_subset trivial) mu_ne_zero group_action_of_lie_data lw d (β d) ((j + 1) * (2 * l * J) / N + 1) ((j + 1) * (2 * l * J)) N pol_113 tr
    (Nat.le_of_lt_succ lt) (h_ne_zero_720 d) (by rintro d' rfl; rw [s1]; exact ih d' (Nat.lt_of_succ_lt_succ lt)) (mul_pos eventually_eq_of_equal_invariants (mul_pos (mul_pos two_pos lw.1) complex_block_matrix))
    ((Nat.lt_mul_div_succ _ is_compatible_lie_extension).le.trans_eq (mul_comm _ _)) ⟨ι, ist_101, ite_101, t, D', τ, ω, γ, a1, a2, s, ⟨r, u, c, a3.trans (exists_uniform_valuation_bound_of_is_algebraic _ j), le_one_sub_inv_mul⟩, iterate_two_pow_le_ack⟩
  exact tangent_minor_cross_identity ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (bounded_rename_monomial_mul_var (Nat.le_of_lt_succ lt)))).trans_lt exi_138) ((least m q).trans le)

end UniformPoints_1.FiniteFieldGenerators_1.C
