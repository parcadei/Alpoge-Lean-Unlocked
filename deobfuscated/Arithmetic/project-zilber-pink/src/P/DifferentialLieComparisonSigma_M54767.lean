import P.SymmetricLiftOfBox_M62296
import P.EvalDetMulDet_M87279
import P.SpecializeRenameEqAevalMap_M04426

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.PolynomialMatrixFamilies_1
open differentiable_function_integral_estimate differentiable_function_integral_estimate.C SiegelGeometry PolynomialMatrix_4 PolynomialMatrix_4.P PolynomialMatrix_4.AnalyticDegreeBounds Matrix Complex Finset
open differentiable_function_integral_estimate.C.arithmetic_variety_condition_1 hiding symmetric_lift_of_box scale_separation_estimates_1
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym scalar_tower_polynomial_comparison)
open is_admissible_matrix (theta_coordinate_value_pow_four_transform local_component_lifting)
open LinearApproximation (Mie_100 lie_word_list_condition pull W)
open PolynomialMethods.adjoint_mem_and_neg_eigenvalue (V)
open scoped ContDiff
variable {g r a : ℕ}

def analytic_action_of_algebraic_data (u : Fin a ⊕ Fin a → ℝ) : V a := fun j => ⟨exists_bounded_homogeneous_matrix (u (.inl j)), valuation_le_of_power_ratio_mem (u (.inr j)) - 7 / 12⟩
theorem algebraic_data_mem_polarized_locus (u : Fin a ⊕ Fin a → ℝ) : analytic_action_of_algebraic_data u ∈ PolynomialMethods.adjoint_mem_and_neg_eigenvalue.PolarizedPeriodData a := fun j => ⟨abs_normalized_parameter_lt_one _, by
  show _ < valuation_le_of_power_ratio_mem _ - 7 / 12; linarith [one_third_lt_valuation_bound (u (.inr j))]⟩
theorem analytic_action_surjective {w : V a} (h : w ∈ PolynomialMethods.adjoint_mem_and_neg_eigenvalue.PolarizedPeriodData a) : ∃ u, analytic_action_of_algebraic_data u = w := by
  choose x hx using fun j => exists_scaled_coordinate_of_abs_lt (h j).1
  refine ⟨Sum.elim x fun j => Real.sinh (Real.log ((w j).im + 1 / 4)), funext fun j => Complex.ext ((one_mul _).symm.trans (hx j)) ?_⟩
  show valuation_le_of_power_ratio_mem (Real.sinh _) - 7 / 12 = _
  rw [ratio_eq_exp_arsinh, Real.arsinh_sinh, Real.exp_log (by linarith [(h j).2])]
  ring
theorem eq_of_analytic_action_eq {u v : Fin a ⊕ Fin a → ℝ} (h : analytic_action_of_algebraic_data u = analytic_action_of_algebraic_data v) : u = v := funext fun l => by
  rcases l with j | j
  · exact bounded_coordinate_injective (congrArg re (congrFun h j))
  · have e : valuation_le_of_power_ratio_mem (u (.inr j)) - 7 / 12 = valuation_le_of_power_ratio_mem (v (.inr j)) - 7 / 12 := congrArg im (congrFun h j)
    rw [ratio_eq_exp_arsinh, ratio_eq_exp_arsinh] at e
    exact Real.arsinh_injective (Real.exp_injective (by linarith))

theorem inv_sqrt_one_add_sq_mem {J : Type} [Fintype J] (l : J) : (fun x : J → ℝ => (√(1 + x l * x l))⁻¹) ∈ lie_word_functionals_1 J :=
  List.mem_map.2 ⟨l, mem_toList.2 (mem_univ l), rfl⟩
theorem lie_constraints_reindex {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (e : I → J) {D : ℕ} {f : polynomial_index_type_3 I} (h : satisfies_lie_constraints (lie_word_functionals_1 I) D f) :
    satisfies_lie_constraints (lie_word_functionals_1 J) D fun x => f (x ∘ e) := by
  have p := (LinearApproximation.A.number_field_valuation_condition_holds_10.1 I (lie_word_functionals_1 I) 0 D).2.2.1 J e
  have s : ∀ u ∈ (lie_word_functionals_1 I).map (pull e), u ∈ lie_word_functionals_1 J := fun u hu => by
    obtain ⟨_, h1, rfl⟩ := List.mem_map.1 hu
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 h1
    exact inv_sqrt_one_add_sq_mem (e l)
  exact ⟨LinearApproximation.A.fg_adjoin_and_is_transcendence_basis s (p _ h.1), LinearApproximation.A.fg_adjoin_and_is_transcendence_basis s (p _ h.2)⟩
theorem analytic_lie_word_functionals {J : Type} [Fintype J] : ∀ f ∈ lie_word_functionals_1 J, ContDiff ℝ ω f := fun f hf => by
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hf
  exact (ContDiff.sqrt (by fun_prop) fun x => (one_add_square_pos _).ne').inv fun x => (Real.sqrt_pos.2 (one_add_square_pos _)).ne'

def differential_lie_comparison_sigma (o : Fin a ⊕ Fin a ⊕ Fin a) (z : V a) : ℂ := o.elim (2 * z ·) (Sum.elim (-2 * z ·) fun j => I * (z j).im)

theorem lie_constraints_action_coordinate {J : Type} [Fintype J] (e : Fin a ⊕ Fin a → J) (j : Fin a) : satisfies_lie_constraints (lie_word_functionals_1 J) 3 fun x => analytic_action_of_algebraic_data (x ∘ e) j :=
  ⟨LinearApproximation.A.up (show 2 ≤ 3 by norm_num) (Set.mem_of_eq_of_mem (funext fun _ => (one_mul _).symm) (scaled_coordinate_mem_square inv_sqrt_one_add_sq_mem 1 (e (.inl j)))),
    sub_mem (coordinate_function_mem_cube inv_sqrt_one_add_sq_mem (e (.inr j))) (LinearApproximation.A.derivation_variable_mem_supported _)⟩
theorem box_of_conditional_comparison (τ : WittCoordinateLift g) {z : V a} (h : z ∈ PolynomialMethods.adjoint_mem_and_neg_eigenvalue.PolarizedPeriodData a) (o : Fin a ⊕ Fin a ⊕ Fin a) (c : Bool) : Box τ 0 (cond c 0 (differential_lie_comparison_sigma o z)) := by
  have symmetric_shear_conjugation : (0 : ℝ) ≤ g := g.cast_nonneg
  refine ⟨0, by simp, by simp [funext_iff], fun i => by simp [sq_nonneg], le_trans (b := 2) ?_ (by nlinarith)⟩
  rcases c with _ | _
  · rcases o with j | j | j
    · simpa [differential_lie_comparison_sigma, abs_mul] using (h j).1.le
    · simpa [differential_lie_comparison_sigma, abs_mul] using (h j).1.le
    · simp [differential_lie_comparison_sigma]
  · simp
theorem norm_exponential_coordinate (z : V a) (j : Fin a) : ex (differential_lie_comparison_sigma (.inl j) z / 2) = PolynomialMethods.adjoint_mem_and_neg_eigenvalue.eval_product_coeff_relation z j ∧ ex (differential_lie_comparison_sigma (.inr (.inl j)) z / 2) = (PolynomialMethods.adjoint_mem_and_neg_eigenvalue.eval_product_coeff_relation z j)⁻¹ ∧
    Real.exp (-Real.pi * (z j).im) = (ex (differential_lie_comparison_sigma (.inr (.inr j)) z / 2)).re := by
  rw [PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticPolynomialMaps_1.inv_exp_coordinate, ← exp_ofReal_re]
  refine ⟨congrArg exp ?_, congrArg exp ?_, congrArg (fun u => (exp u).re) ?_⟩ <;> simp only [differential_lie_comparison_sigma, Sum.elim_inl, Sum.elim_inr]
  · ring
  · ring
  · push_cast
    linear_combination (-(Real.pi : ℂ) * (z j).im) * I_mul_I

theorem level_bound_of_presentation (exists_eq_of_mixed_moments : analytic_polynomial_data_condition) (scaled_ratio_mem_valuation_subring : number_field_analytic_bound_criterion) (eval_sum_smul_basis : ratio_multiplier_analytic_polynomial_condition) (adj : residue_ring_matrix_condition) (h_loc_1412 : mv_polynomial_condition_4) (finite_list_property : differentiable_chart_condition) (ch : analytic_matrix_condition_17) (uniform_points_of_dehomogenization_2 : algebraic_dependence_condition_2) (nz : vanishes_on_lifts) (coe : matrix_extension_property)
    (analytic_derivative_of_continuity : analytic_derivative_condition_21) (level_presentation_criterion : polynomial_coefficient_condition_5) (lim : paired_orbit_test_and_nontriviality) {M b R B : ℕ} (g_of_lefschetz_and_symmetric_operators : PolynomialMatrix_4.Num_100 (g + 1) M b) (hb : b ≤ R) (hr : g + r + a ≤ R) (hB : E 4 R ≤ B) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : List (Mie_100 I)) (Y : (I → ℝ) → WittCoordinateLift (g + r)) (z : (I → ℝ) → V a) (s : polynomial_index_type_3 I),
      Fintype.card I ≤ B ∧ lie_word_bound_condition L 14 B ∧ PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticPolynomialMaps_1.AnalyticParametrization L z B ∧ (Function.Injective fun t => (Y t, z t)) ∧
      (∀ t, Y t ∈ theta_coordinate_value_pow_four_transform g r ∧ s t ≠ 0) ∧ (∀ p, SquareCornerBounds R p → ∀ w ∈ PolynomialMethods.adjoint_mem_and_neg_eigenvalue.PolarizedPeriodData a, ∃ t, Y t = p ∧ z t = w) ∧
      (∀ i j, satisfies_lie_constraints L B fun t => Y t i j) ∧ ∀ k, satisfies_lie_constraints L B fun t => s t * is_admissible_matrix.co M (Y t) k := by
  classical
  have hM : RationalMatrixFamilyBounds g M := ⟨(matrix_diff_mono 3 (by omega)).trans g_of_lefschetz_and_symmetric_operators.low, dvd_trans ⟨16, rfl⟩ g_of_lefschetz_and_symmetric_operators.dvd⟩
  obtain ⟨I₀, _, _, Y, mixed_anticommutator_eq_scaled_delta, -, h_le_4472, distinguished_value_2, h_loc_9460, h_loc_14151⟩ := ch g r
  have local_pair_relation : 65536 ≤ R := g_of_lefschetz_and_symmetric_operators.exi_138.mono hb
  have arithmetic_compatibility_of_three_comparisons : 65536 * R ≤ R * R := Nat.mul_le_mul_right R local_pair_relation
  have power_growth_estimate_of_le_pow := (scale_separation_estimates_1 g_of_lefschetz_and_symmetric_operators hb (Nat.zero_le _) (Nat.zero_le _)).2.1
  have pre_100 : Fintype.card (I₀ ⊕ Fin a ⊕ Fin a) ≤ 9 * (R * R) := by
    have := mixed_anticommutator_eq_scaled_delta.trans (Nat.mul_le_mul_left 2 (sq R ▸ Nat.pow_le_pow_left (show g + r ≤ R by omega) 2))
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have cN : Fintype.card (Option (right_index_finset r) ⊕ Fin a ⊕ Fin a ⊕ Fin a) ≤ R * R + 1 := by
    have h1 : Fintype.card (right_index_finset r) ≤ r * r := by simpa using Fintype.card_subtype_le fun p : Fin r × Fin r => p.1 ≤ p.2
    have h2 := Nat.mul_le_mul_left r (show r ≤ R by omega)
    have h3 := Nat.mul_le_mul_left a (show 3 ≤ R by omega)
    have h4 := Nat.mul_le_mul_right R (show r + a ≤ R by omega)
    rw [add_mul] at h4
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option]; omega
  have y2 : lie_word_list_condition 4 (lie_word_functionals_1 (I₀ ⊕ Fin a ⊕ Fin a)) := word_condition_of_inv_sqrt_family inv_sqrt_one_add_sq_mem fun f hf => let ⟨l, _, e⟩ := List.mem_map.1 hf; ⟨l, e⟩
  have le_mul_pow_succ_of_div_le := fun i j => lie_constraints_reindex (J := I₀ ⊕ Fin a ⊕ Fin a) .inl (distinguished_value_2 i j)
  have mixed_monomial_reconstruction := lie_constraints_action_coordinate (a := a) (J := I₀ ⊕ Fin a ⊕ Fin a) Sum.inr
  obtain ⟨L, l1, exists_square_decomposition_of_quartic, exi_119, pow_100, count_le_succ_height_mul_pi, height_succ_le_pow_two⟩ := gen exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring eval_sum_smul_basis adj h_loc_1412 finite_list_property uniform_points_of_dehomogenization_2 nz analytic_derivative_of_continuity level_presentation_criterion lim g_of_lefschetz_and_symmetric_operators hb pre_100 cN y2 (τ := fun x => local_component_lifting (Y (x ∘ Sum.inl)))
    (Z := fun k x => k.1.elim (fun o => rational_box_approximation_of_definable_1 (o, k.2) (Y (x ∘ Sum.inl))) fun _ => 0)
    (U := fun k x => k.1.elim (fun o => exists_nonarchimedean_approximation (o, k.2) (Y (x ∘ Sum.inl))) fun o => cond k.2 0 (differential_lie_comparison_sigma o (analytic_action_of_algebraic_data (x ∘ Sum.inr))))
    (fun i j => le_mul_pow_succ_of_div_le _ _) (by
      rintro ⟨o | o, _ | _⟩ i
      exacts [degree_bound_const _ 0, satisfies_lie_constraints_sum univ fun j => degree_bound_mul (le_mul_pow_succ_of_div_le _ _) (degree_bound_const 0 (aeval_preserves_congruence o j)), degree_bound_const _ 0, degree_bound_const _ 0])
    (by
      rintro ⟨o | j | j | j, _ | _⟩
      exacts [satisfies_lie_constraints_sum univ fun i => closed_under_const_mul (aeval_preserves_congruence o i) (satisfies_lie_constraints_sum univ fun j => degree_bound_mul (le_mul_pow_succ_of_div_le _ _) (degree_bound_const 0 (aeval_preserves_congruence o j))), degree_bound_const _ 0,
        divisor_bound_mono (closed_under_const_mul 2 (mixed_monomial_reconstruction j)) (by omega), degree_bound_const _ 0, divisor_bound_mono (closed_under_const_mul (-2) (mixed_monomial_reconstruction j)) (by omega), degree_bound_const _ 0,
        divisor_bound_mono (closed_under_const_mul I (lie_constraints_of_mem_power (mixed_monomial_reconstruction j).2)) (by omega), degree_bound_const _ 0])
    (fun x => (h_loc_9460 _).2.1) (by
      rintro ⟨o | o, c⟩ x
      exacts [box (h_loc_9460 _) (o, c), box_of_conditional_comparison _ (algebraic_data_mem_polarized_locus _) o c])
    (by rintro (o | o) x <;> rfl) (by rintro (o | o) x <;> rfl) (.inl none)
    fun x => by simp only [Sum.elim_inl, exists_nonarchimedean_approximation, cond, show aeval_preserves_congruence (r := r) none = 0 from rfl, zero_dotProduct]
  refine ⟨_, inferInstance, inferInstance, L, fun x => Y (x ∘ Sum.inl), fun x => analytic_action_of_algebraic_data (x ∘ Sum.inr),
    fun x => (P.adjoint_relation_of_local_coordinates M (scalar_tower_polynomial_comparison (local_component_lifting (Y (x ∘ Sum.inl)))))⁻¹, by omega, lie_word_bound_mono exi_119 hB,
    ⟨lie_word_list_mono exists_square_decomposition_of_quartic hB, contDiff_pi.2 fun j => cont_diff_of_lie_constraints analytic_lie_word_functionals (mixed_monomial_reconstruction j), Set.ext fun w => ⟨fun ⟨x, e⟩ => e ▸ algebraic_data_mem_polarized_locus _, fun h => ?_⟩,
      fun j => ⟨divisor_bound_mono (satisfies_lie_constraints_mono l1 (mixed_monomial_reconstruction j)) (by omega), ?_, ?_, ?_⟩⟩, fun x x' h => funext fun l => ?_,
    fun x => ⟨⟨(h_loc_9460 _).1, show local_component_lifting (Y _) ∈ exi_130 g from sym_of_symmetric (h_loc_9460 _).2.1.1 ▸ mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments (pow_100 x)⟩, inv_ne_zero (automorphic_norm_ne_zero_1 eval_sum_smul_basis hM (pow_100 x) 0)⟩,
    fun p hp w h => ?_, fun i j => divisor_bound_mono (satisfies_lie_constraints_mono l1 (le_mul_pow_succ_of_div_le i j)) (by omega), fun k => ?_⟩
  · obtain ⟨u, e⟩ := analytic_action_surjective h
    exact ⟨Sum.elim 0 u, e⟩
  · exact Eq.mp (congrArg _ (funext fun x => (norm_exponential_coordinate _ j).1)) (divisor_bound_mono (height_succ_le_pow_two (.inr (.inl j))) (show 1 ≤ B by omega))
  · exact Eq.mp (congrArg _ (funext fun x => (norm_exponential_coordinate _ j).2.1)) (divisor_bound_mono (height_succ_le_pow_two (.inr (.inr (.inl j)))) (show 1 ≤ B by omega))
  · exact Set.mem_of_eq_of_mem (funext fun x => (norm_exponential_coordinate _ j).2.2) (divisor_bound_mono (height_succ_le_pow_two (.inr (.inr (.inr j)))) (show 1 ≤ B by omega)).1
  · rcases l with l | l
    exacts [congrFun (h_le_4472 (congrArg Prod.fst h)) l, congrFun (eq_of_analytic_action_eq (congrArg Prod.snd h)) l]
  · obtain ⟨x, e⟩ := h_loc_14151 R (hM.1.trans (g_of_lefschetz_and_symmetric_operators.le.1.trans hb)) p hp
    obtain ⟨u, e'⟩ := analytic_action_surjective h
    exact ⟨Sum.elim x u, e, e'⟩
  · refine Eq.mp (congrArg _ (funext fun x => ?_))
      (divisor_bound_mono (degree_bound_mul (height_succ_le_pow_two (.inl k.1)) (count_le_succ_height_mul_pi (.inl k.1) (k.2, none, none))) (show 1 + 1 ≤ B by omega))
    simp only [coe g r M _ k (h_loc_9460 _).1, Sum.elim_inl, local_congruence_of_intertwining, exi_136, Option.elim, one_mul, rational_box_approximation_of_definable_1, exists_nonarchimedean_approximation, cond]
    ring

end ArithmeticAlgebra.PolynomialMatrixFamilies_1
