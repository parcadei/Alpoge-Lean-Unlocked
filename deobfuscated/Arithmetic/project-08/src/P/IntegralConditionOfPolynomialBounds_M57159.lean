module
public import P.DimensionDegreeBound_M83363
public import P.ExtensionDegreeCondition_M36008
public import P.Jump_M35996

public section

namespace Corollaries_1.ArithmeticHeights_1

open Polynomial Corollaries_1.is_local_equation_pair Corollaries_1.Curves_1 Corollaries_1.DedekindExtensions_1 Corollaries_1.DifferentialMatrixModel w_arith.V.EffectiveForm_1

theorem quadratic_example_at_two_points :
    point_configuration_condition (X ^ 2 - C X : ℚ[X][X]) ![((1 : ℚ), (1 : ℚ)), (4, 2)] := by
  have exists_weighted_homogeneous_monic_relation : (X ^ 2 - C X : ℚ[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
  have h_loc_14836 : ∀ x : ℚ, x ≠ 0 → bivariate_polynomial_specialization_condition (X ^ 2 - C X : ℚ[X][X]) x := fun x hx => by
    have is_unit_of_matrix_base_change : (X ^ 2 - C X : ℚ[X][X]).map (evalRingHom x) = X ^ 2 - C x := by simp
    rw [bivariate_polynomial_specialization_condition, is_unit_of_matrix_base_change, exists_weighted_homogeneous_monic_relation]
    exact ⟨natDegree_X_pow_sub_C, separable_X_pow_sub_C x (by norm_num) hx⟩
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact ⟨by simp [evalEval_pow, evalEval_C], h_loc_14836 _ (by norm_num)⟩
    · exact ⟨by simp [evalEval_pow, evalEval_C]; norm_num, h_loc_14836 _ (by norm_num)⟩
  · fin_cases i <;> fin_cases j <;> simp_all [evalEval_pow, evalEval_C] <;> norm_num

theorem extension_degree_condition_1.mono {N N' : ℕ} (h : extension_degree_condition_1 N) (hN : N ≤ N') :
    extension_degree_condition_1 N' := fun S hS hlt =>
  h S hS (lt_of_le_of_lt (by exact_mod_cast hN) hlt)

theorem planar_general_position_card_bound.mono {N N' : ℕ} (h : planar_general_position_card_bound N) (hN : N ≤ N') :
    planar_general_position_card_bound N' := fun S hS h₃ h₄ =>
  (h S hS h₃ h₄).trans (by exact_mod_cast hN)

structure AlgebraicClosureTransfer : Prop where
  eventually_transfer_to_alg_closed_fields : ∀ B m t R C : ℕ, B < m ^ 2 → 10200 ≤ m → 136 * (2 * m ^ 2 + 10) ≤ t + 1 →
    dimension_bound_condition_1 (m ^ 2) 2 t R C → bounded_prime_ideal_condition B (m ^ 2) (2 * m) R (C + 10)
  arithmetic_polynomial_bound_19 : ∀ B M n R C : ℕ, bounded_prime_ideal_condition B M n R C → extension_iteration_condition B n (dedekind_size_bound M R C)
  of_cubic_parameter_bound : ∀ n d U : ℕ, uniform_valuation_bound_1 (4 * (4 * n + 1) ^ 3) d U →
    iterate_growth_condition_1 n d (valuation_size_bound_2 n U)
  cluster : ∀ B n N N' : ℕ, extension_iteration_condition B n N → iterate_growth_condition_1 n 2 N' →
    extension_growth_bound_1 B (N + 2 * n * (B + N') + 1)
  exists_solution_of_finitely_satisfiable : ∀ B : ℕ, squarefree_sextic_solution_card_bound B → number_field_polynomial_bound_11 (B + 2)
  energy_gap_le_perturbed_norm_sq : ∀ B N : ℕ, extension_growth_bound_1 B N → number_field_polynomial_bound_11 B → extension_degree_condition_1 (B + N + 1)
  projective_valuation_criterion : ∀ N : ℕ, extension_degree_condition_1 N → planar_general_position_card_bound (N + 7)

theorem AlgebraicClosureTransfer.extension_degree_condition_of_bounds (h : AlgebraicClosureTransfer) {R C : ℕ → ℕ → ℕ} {U : ℕ → ℕ} {B : ℕ}
    (hE : ∀ M t, 0 < M → dimension_bound_condition_1 M 2 t (R M t) (C M t))
    (hU : ∀ c, uniform_valuation_bound_1 c 2 (U c)) (hB : squarefree_sextic_solution_card_bound B) :
    extension_degree_condition_1 (uniform_real_bound R C U B) := by
  have hm : 10200 ≤ auxiliary_size_bound (B + 2) := Nat.le_add_left _ _
  have hlt : B + 2 < auxiliary_size_bound (B + 2) ^ 2 :=
    lt_of_lt_of_le (by simp [auxiliary_size_bound]) (Nat.le_self_pow two_ne_zero _)
  exact h.energy_gap_le_perturbed_norm_sq _ _ (h.cluster _ _ _ _ (h.arithmetic_polynomial_bound_19 _ _ _ _ _ (h.eventually_transfer_to_alg_closed_fields _ _ _ _ _ hlt hm
    (Nat.le_succ _) (hE _ _ (by omega)))) (h.of_cubic_parameter_bound _ _ _ (hU _))) (h.exists_solution_of_finitely_satisfiable B hB)

theorem exists_uniform_field_bound (h : sharp_mordell_count_condition_1) (c d : ℕ) : ∃ U, uniform_valuation_bound_1 c d U := by
  choose! U hU using fun g (hg : 2 ≤ g) => h g hg d
  refine ⟨∑ g ∈ Finset.range (c + 1), U g, fun F _ _ hF K _ _ hK h₂ hc => ?_⟩
  refine (hU _ h₂ F hF K hK rfl).trans ?_
  exact_mod_cast Finset.single_le_sum (f := U) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hc))

theorem AlgebraicClosureTransfer.integer_ring_of_bounds (h : AlgebraicClosureTransfer) (h_loc_17868 : dedekind_field_condition_42)
    (h_loc_17230 : ∀ M d t n C : ℕ, translated_family_height_sum_bound M ((4 * M + 3) * (t + 1)) d t n C →
      dimension_bound_condition_1 M d t (n + M) (4 * M ^ 2 + C)) : DedekindExtensions_1.integer_ring_condition := by
  intro hP hH hU
  choose n C twice_const_le using fun M t => h_loc_17868 hP M ((4 * M + 3) * (t + 1)) 2 t
  choose U hU using fun c => exists_uniform_field_bound hU c 2
  obtain ⟨B, hB⟩ := hH 6 (by norm_num) 1
  have key := h.extension_degree_condition_of_bounds (fun M t _ => h_loc_17230 M 2 t _ _ (twice_const_le M t)) hU
    fun f hf hsq => hB ℚ (Module.finrank_self ℚ) f hf hsq
  exact ⟨⟨_, key⟩, ⟨_, h.projective_valuation_criterion _ key⟩⟩

theorem constant_add_seven_le_iterate {G : ℕ → ℕ} (h : Num_100 G) : growth_cutoff G + 7 ≤ G^[90] 0 := by
  have num : ∀ {i n : ℕ}, n ≤ 10 ^ 9 → 3 ≤ i → n ≤ G^[i] 0 := fun hn hi =>
    h.up (hn.trans (h.third_iterate_lower_bound 0)) hi
  have hB : G 7 + 2 ≤ G^[5] 0 := h.lev_100 (h.apply_le_iterate_succ (num (by norm_num) le_rfl))
    (num (by norm_num) (by norm_num))
  have hm : auxiliary_size_bound (G 7 + 2) ≤ G^[6] 0 := h.lev_100 hB (num (by norm_num) (by norm_num))
  unfold growth_cutoff uniform_real_bound combined_extension_degree_bound dedekind_size_bound valuation_size_bound_2 sequence_bound
    dimension_degree_bound height_bound_constant_1
  beta_reduce
  generalize auxiliary_size_bound (G 7 + 2) = m at hm
  generalize G 7 + 2 = B at hB
  repeat' first
    | (with_reducible apply h.up hm; omega) | (with_reducible apply h.up hB; omega)
    | (apply num <;> omega)
    | with_reducible first | apply h.lev_100 | apply h.mat_101 | apply h.pow_le_span_bounded_monomials | apply h.apply_le_iterate_succ

theorem AlgebraicClosureTransfer.degree_condition_and_shifted_bound (h : AlgebraicClosureTransfer) (h_loc_17230 : real_height_condition)
    (h_arg_14686 : ∀ G : ℕ → ℕ, nat_function_growth_condition_2 G → squarefree_sextic_solution_card_bound (G 7)) {G : ℕ → ℕ}
    (hG : Monotone G) (hF : degree_bound_condition_1 G) (hD : unary_growth_condition_1 G)
    (hP : nat_function_growth_condition_2 G) :
    extension_degree_condition_1 (growth_cutoff G) ∧ planar_general_position_card_bound (growth_cutoff G + 7) := by
  have key : extension_degree_condition_1 (growth_cutoff G) :=
    h.extension_degree_condition_of_bounds (fun M t hM => h_loc_17230 G M t hM hF)
      (fun c F _ _ hF K _ _ hK h₂ hc => (hD F K hK h₂).trans
        (by exact_mod_cast hG (by omega))) (h_arg_14686 G hP)
  exact ⟨key, h.projective_valuation_criterion _ key⟩

theorem AlgebraicClosureTransfer.initial_extension_conditions (h : AlgebraicClosureTransfer) (h_loc_17230 : real_height_condition)
    (h_arg_14686 : ∀ G : ℕ → ℕ, nat_function_growth_condition_2 G → squarefree_sextic_solution_card_bound (G 7)) {G G' : ℕ → ℕ}
    (hL : Lift G G') (hF : degree_bound_condition_1 G) (hD : unary_growth_condition_1 G)
    (hP : nat_function_growth_condition_2 G) :
    DedekindExtensions_1.extension_degree_condition_1 (G' 0) ∧ DedekindExtensions_1.planar_general_position_card_bound (G' 0) := by
  obtain ⟨h₁, h₂⟩ := h.degree_condition_and_shifted_bound h_loc_17230 h_arg_14686 hL.1.1 hF hD hP
  have hle := (hL.1.up (constant_add_seven_le_iterate hL.1) (by norm_num)).trans (hL.2 0)
  exact ⟨h₁.mono (by omega), h₂.mono hle⟩

theorem AlgebraicClosureTransfer.integral_condition_of_polynomial_bounds (h : AlgebraicClosureTransfer) (h_loc_17230 : real_height_condition)
    (h_arg_14686 : ∀ G : ℕ → ℕ, nat_function_growth_condition_2 G → squarefree_sextic_solution_card_bound (G 7)) :
    DedekindExtensions_1.integral_height_condition_2 := fun _ _ blo_104 hF hD hP =>
  h.initial_extension_conditions h_loc_17230 h_arg_14686
    ⟨blo_104.1, fun b => (blo_104.1.iterate_le_jump_2 (blo_104.1.add_le_iterate_succ_of_le_iterate_2 99 b |>.trans' (by omega))).trans
      (blo_104.2 b)⟩ hF hD hP

end Corollaries_1.ArithmeticHeights_1
