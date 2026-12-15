import P.ExistsRingMapsWithNilpotentImages_M58304
import P.ExistsColumnChoiceForDetProduct_M15701
import P.DivisorBoundMono_M58716

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PolynomialMatrix_4
namespace AnalyticDegreeBounds
open SiegelGeometry Finset Matrix LinearApproximation.A
open LinearApproximation (Mie_100 W lie_word_list_condition)
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym scalar_tower_polynomial_comparison)
open scoped ContDiff Real
variable {g : ℕ}

theorem upper_unipotent_entries_satisfy_predicate {X : Type} {P : (X → ℂ) → Prop} (hc : ∀ z, P fun _ => z) {S : X → WittCoordinateLift g} (hS : ∀ i j, P fun x => S x i j)
    (a a' : Fin g ⊕ Fin g) : P fun x => (fromBlocks 1 (S x) 0 1 : upper_half_plane_relation g ℂ) a a' := by
  rcases a with a | a <;> rcases a' with a' | a'
  exacts [hc _, hS _ _, hc _, hc _]

theorem property_sym_entries {X : Type} {P : (X → ℂ) → Prop} {w : X → invariant_forms_submodule g} (hw : ∀ p, P fun x => w x p) (i j : Fin g) :
    P fun x => sym (w x) i j := by
  obtain ⟨p, hp⟩ := exists_symmetric_entry_index i j
  simp only [hp]
  exact hw p

theorem exponential_coordinates_lie_word_bound {b : ℕ} (hg : g + 14 ≤ b) : lie_word_list_condition b (exponential_coordinate_list g) :=
  lie_word_list_mono ((LinearApproximation.A.number_field_valuation_condition_holds_10.1 _ _ _ 0).2.2.2.2.2.2.1 (exists_analytic_coordinate_list g).1).1 hg

variable {M b B : ℕ} {ν : Type} [Fintype ν] {φ : ν → invariant_forms_submodule g → ℂ} {ψ : invariant_forms_submodule g → invariant_forms_submodule g} {δ : right_index_finset g → invariant_forms_submodule g → invariant_forms_submodule g}
  {G : invariant_forms_submodule g → upper_half_plane_relation g ℂ} {s : invariant_forms_submodule g → ℂ} {T : (BoundedCoefficientFamily g → ℝ) → invariant_forms_submodule g} {L : List (Mie_100 (BoundedCoefficientFamily g))}

theorem coordinate_transform_comp (Adj_100 : ContDiff ℝ ω T) (converges_adically : ∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => exists_combined_theta_data t k) t ξ • δ k (T t))
    {f : invariant_forms_submodule g → ℂ} {t : BoundedCoefficientFamily g → ℝ} (hf : DifferentiableAt ℂ f (T t)) (j : BoundedCoefficientFamily g) :
    coordinate_polynomial_transform j (fun t => f (T t)) t = ∑ k, coordinate_polynomial_transform j (fun t => exists_combined_theta_data t k) t * fderiv ℂ f (T t) (δ k (T t)) := by
  rw [coordinate_polynomial_transform, (fderiv_complex_comp_real hf (Adj_100.differentiable (by simp) t) _).2, converges_adically, map_sum]
  simp only [map_smul, smul_eq_mul, coordinate_polynomial_transform]

omit [Fintype ν] in
theorem lie_constraints_comp (h_loc_1412 : mv_polynomial_condition_4) (monomial_parameter_count_condition : ∀ t, T t ∈ ReductionCompatible g) (hφ : ∀ a, satisfies_lie_constraints L 1 fun t => φ a (T t)) {f : invariant_forms_submodule g → ℂ} (hf : PadicComplexValuation φ b f) :
    satisfies_lie_constraints L b fun t => f (T t) := by
  obtain ⟨P, h1, h2⟩ := hf
  simp only [h2 _ (monomial_parameter_count_condition _)]
  exact divisor_bound_mono ((h_loc_1412 _ L 1 b 0 0).2.2.2.1 ν _ P hφ h1) (mul_one b).le

theorem rational_function_derivation_identity (dot_product_ad_eq : polynomial_method_hypothesis_2) (adj : residue_ring_matrix_condition) (h_loc_1412 : mv_polynomial_condition_4) (h : BoundedAnalyticFamily M b φ ψ δ G s) (hg : g + 14 ≤ b) (hB : 16 * (b * b) ≤ B)
    (Adj_100 : ContDiff ℝ ω T) (monomial_parameter_count_condition : ∀ t, T t ∈ ReductionCompatible g ∧ T t + ψ (T t) = exists_combined_theta_data t)
    (converges_adically : ∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => exists_combined_theta_data t k) t ξ • δ k (T t)) :
    ∃ L, (∀ u ∈ exponential_coordinate_list g, u ∈ L) ∧ (∀ a, satisfies_lie_constraints L 1 fun t => φ a (T t)) ∧ lie_word_list_condition (3 * b) L ∧ lie_word_bound_condition L 5 B := by
  obtain ⟨L, a1, a2, a3, le_one_sub_inv_mul⟩ := (h_loc_1412 _ (exponential_coordinate_list g) (3 * b) 0 0 0).2.2.2.2 ν fun a t => φ a (T t)
  have ana_103 : ∀ a, ContDiff ℝ ω fun t => φ a (T t) := fun a => cont_diff_comp_analytic (fun t => h.ana_103 a _ (monomial_parameter_count_condition t).1) Adj_100
  have evr_100 : 16 * b ≤ B := by nlinarith
  have q := fun a => show ∃ q : ℕ → polynomial_index_type_3 (BoundedCoefficientFamily g), (∀ k, satisfies_lie_constraints (exponential_coordinate_list g) B (q k)) ∧
      (∀ t, ∑ k ∈ range (B + 1), q k t * φ a (T t) ^ k = 0) ∧
      ∃ t, ∑ k ∈ range B, (k + 1) * q (k + 1) t * φ a (T t) ^ k ≠ 0 by
    obtain ⟨P, p0, p1, p2⟩ := h.alg a
    obtain ⟨R, r1, r2, ⟨k, add_le_mul_add_div⟩, mul_pow_add_sq_le⟩ := exists_nonzero_coeff_expansion p0 p1 (show b ≤ B by omega)
    refine coefficient_property_of_finite_expansion (fun c _ => closed_under_const_mul c) _ (show b ≤ B by omega)
      (q := fun k t => MvPolynomial.eval (fun p => Complex.exp (2 * π * Complex.I * exists_combined_theta_data t p)) (R k))
      (fun k => divisor_bound_mono ((h_loc_1412 _ (exponential_coordinate_list g) 7 b 0 0).2.2.2.1 _ _ (R k) indicator_theta_exponential (r1 k)) (by omega))
      (fun k l t => by rw [r2 k l, map_zero]) (fun t => ?_) ⟨k, not_forall.1 fun e => add_le_mul_add_div (exists_period_isogeny_data_1 e)⟩
    rw [mul_pow_add_sq_le, ← (monomial_parameter_count_condition t).2]
    exact p2 _ (monomial_parameter_count_condition t).1
  choose q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using q
  refine ⟨L, a2, a3, le_one_sub_inv_mul (exponential_coordinates_lie_word_bound (by omega)) fun a => ⟨fun _ => (ana_103 a).of_le le_top, fun j => ?_⟩,
    adj _ (exponential_coordinate_list g) L 4 B ν _ q (by omega) (dot_product_ad_eq _ _ B (by omega) ((length_exponential_coordinates_le g).trans (by nlinarith))
      (((LinearApproximation.A.number_field_valuation_condition_holds_10.1 _ _ _ 0).2.2.2.2.2.2.1 (exists_analytic_coordinate_list g).1).2.1 _ (by omega))) (fun u hu => (exponential_coordinates_lie_word_bound hg u hu).1)
      (h.card.trans (by omega)) (fun a _ => (ana_103 a).of_le le_top) bracket_quadratic_form_le definable_formula_exists_arrays (fun a => dense_aeval_ne_zero (ContDiff.sum fun k _ =>
        (contDiff_const.mul (cont_diff_of_lie_constraints (exists_analytic_coordinate_list g).2 (bracket_quadratic_form_le a _))).mul ((ana_103 a).pow k)) (eva_104 a)) a1⟩
  rw [show coordinate_polynomial_transform j (fun t => φ a (T t)) = _ from funext fun t => coordinate_transform_comp Adj_100 converges_adically (h.ana_103 a _ (monomial_parameter_count_condition t).1).differentiableAt j]
  exact satisfies_lie_constraints_sum _ fun k => divisor_bound_mono (degree_bound_mul (satisfies_lie_constraints_mono a2 ((valuation_bound_coordinate_transform h_loc_1412 (theta_lie_constraints k) (exponential_coordinates_lie_word_bound hg)).2 j))
    (lie_constraints_comp h_loc_1412 (fun t => (monomial_parameter_count_condition t).1) a3 (h.vanishing_of_monomial_relations a k))) (by omega)

def pro_100 (g : ℕ) : IndicatorDecomposition g ⊕ (Fin g × Fin g) ⊕ Fin g → Mie_100 (BoundedCoefficientFamily g) :=
  Sum.elim indexed_univariate_polynomial (Sum.elim (fun p => exists_fixed_tripotent_of_idempotent p.1 p.2) fun k => eval_product_coeff_relation (k + 1))

theorem generator_list_mem_and_bound (l : IndicatorDecomposition g ⊕ (Fin g × Fin g) ⊕ Fin g) : pro_100 g l ∈ W (exponential_coordinate_list g) ^ (g + 1) ∧ ∀ t, |pro_100 g l t| ≤ 4 ^ g := by
  have c : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  rcases l with p | p | k
  · exact ⟨LinearApproximation.A.up (by omega) (weight_pow_le (automorphic_term_mem_directional_data (.inl p))), fun t => (abs_intertwiner_lt_one _).le.trans c⟩
  · exact ⟨LinearApproximation.A.up (by omega) (weight_pow_le (coordinate_mem_first_power p.1 p.2)), fun t => ((exists_universal_support_polynomial t).le _ _).trans c⟩
  · exact ⟨LinearApproximation.A.up (by omega) (weight_pow_le (rational_phase_mem_field (k + 1))), fun t => (abs_of_pos (eval_product_coeff_pos _ t)).trans_le
      ((product_eval_le_pow_mul (Nat.zero_le _) k.2 t).trans_eq (mul_one _))⟩

theorem rat_func_derivation_identity (lin : intermediate_field_elimination_condition_1) (h_loc_1412 : mv_polynomial_condition_4) (h : BoundedAnalyticFamily M b φ ψ δ G s) (hg : g + 14 ≤ b) (hn : o153732 g ≤ b) (hB : 16 * (b * b) ≤ B)
    (hB' : b ^ 8 ≤ B) (Adj_100 : ContDiff ℝ ω T) (monomial_parameter_count_condition : ∀ t, T t ∈ ReductionCompatible g ∧ T t + ψ (T t) = exists_combined_theta_data t)
    (converges_adically : ∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => exists_combined_theta_data t k) t ξ • δ k (T t))
    (automorphy_factor_submodule : ∀ t ξ, nhds_within_eq_of_generation_bounds (T t) (fderiv ℝ T t ξ) ≤ (o153732 g : ℝ) ^ 7 * ∑ l, |fderiv ℝ (pro_100 g l) t ξ|)
    (l1 : ∀ u ∈ exponential_coordinate_list g, u ∈ L) (exists_square_decomposition_of_quartic : ∀ a, satisfies_lie_constraints L 1 fun t => φ a (T t)) (exi_119 : lie_word_list_condition (3 * b) L) (exists_affine_fourth_power_repr : lie_word_bound_condition L 5 B) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (∀ a a', satisfies_lie_constraints L' 4 fun t => G (T t) a a') ∧ lie_word_list_condition (4 * b) L' ∧ lie_word_bound_condition L' 9 B := by
  have evr_100 : 16 * b ≤ B := by nlinarith
  have add_le_of_power_bounds : (b : ℝ) ≤ B := Nat.cast_le.2 (by omega)
  obtain ⟨C, hC⟩ : ∃ C : invariant_forms_submodule g → upper_half_plane_relation g ℂ, C = fun v => G v * fromBlocks 1 (-sym (v + ψ v)) 0 1 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : (BoundedCoefficientFamily g → ℝ) → upper_half_plane_relation g ℂ, P = fun t => fromBlocks 1 (sym (exists_combined_theta_data t)) 0 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : (BoundedCoefficientFamily g → ℝ) → upper_half_plane_relation g ℂ, N = fun t => fromBlocks 1 (-sym (exists_combined_theta_data t)) 0 1 := ⟨_, rfl⟩
  have norm_sq_mul_pow_le_sum_of_squares : ∀ i j, IsTerm (fun _ => b) fun v => C v i j := hC ▸ h.norm_sq_mul_pow_le_sum_of_squares
  have e0 : G = fun v => C v * fromBlocks 1 (sym (v + ψ v)) 0 1 := funext fun v => by
    rw [hC, Matrix.mul_assoc, upper_shear_neg_mul_self, Matrix.mul_one]
  have e1 : ∀ t, G (T t) = C (T t) * P t := fun t => by simp only [hP, ← (monomial_parameter_count_condition t).2]; exact congrFun e0 _
  have e2 : ∀ t, C (T t) = G (T t) * N t := fun t => by simp only [hN, ← (monomial_parameter_count_condition t).2, hC]
  have TupleClosureAxioms : ∀ i j, satisfies_lie_constraints (exponential_coordinate_list g) 3 fun t => P t i j := hP ▸ upper_unipotent_entries_satisfy_predicate (degree_bound_const 3) (property_sym_entries theta_lie_constraints)
  have iterated_twisted_derivation : ∀ i j, satisfies_lie_constraints (exponential_coordinate_list g) 3 fun t => N t i j := hN ▸ upper_unipotent_entries_satisfy_predicate (degree_bound_const 3) fun i j => lie_constraints_neg (property_sym_entries theta_lie_constraints i j)
  have PairedRepresentationBounds : ∀ t i j, DifferentiableAt ℂ (fun v => G v i j) (T t) := fun t i j => by
    rw [e0]
    simp only [Matrix.mul_apply]
    exact .fun_sum fun k _ => (norm_sq_mul_pow_le_sum_of_squares i k _ (monomial_parameter_count_condition t).1).1.differentiableAt.fun_mul
      (upper_unipotent_entries_satisfy_predicate (P := fun f => DifferentiableAt ℂ f (T t)) differentiableAt_const
        (property_sym_entries (P := fun f => DifferentiableAt ℂ f (T t)) fun p => (differentiableAt_apply p _).fun_add (h.small p _ (monomial_parameter_count_condition t).1).1.differentiableAt) k j)
  have ana_103 : ∀ i j, admissible_polynomial_index fun t => C (T t) i j := fun i j _ => (cont_diff_comp_analytic (fun t => (norm_sq_mul_pow_le_sum_of_squares i j _ (monomial_parameter_count_condition t).1).1) Adj_100).of_le le_top
  choose Ω def_101 ist_100 using h.lin
  obtain ⟨O, hO⟩ : ∃ O : BoundedCoefficientFamily g → (BoundedCoefficientFamily g → ℝ) → upper_half_plane_relation g ℂ, O = fun j t => P t *
    ((∑ k, coordinate_polynomial_transform j (fun t => exists_combined_theta_data t k) t • Ω k (T t)) * N t + of fun a a' => coordinate_polynomial_transform j (fun t => N t a a') t) := ⟨_, rfl⟩
  have local_valuation_ring : ∀ j a a', satisfies_lie_constraints L (3 * b) fun t => O j t a a' := fun j a a' => by
    rw [hO]
    refine divisor_bound_mono (lie_constraints_mul (fun a a' => satisfies_lie_constraints_mono l1 (TupleClosureAxioms a a')) (D' := 3 + b + b + 3) (fun a a' => ?_) a a') (by omega)
    simp only [Matrix.add_apply, of_apply]
    refine lie_constraints_add (lie_constraints_mul (fun a a' => ?_) (fun a a' => satisfies_lie_constraints_mono l1 (iterated_twisted_derivation a a')) a a')
      (divisor_bound_mono (satisfies_lie_constraints_mono l1 ((valuation_bound_coordinate_transform h_loc_1412 (iterated_twisted_derivation a a') (exponential_coordinates_lie_word_bound hg)).2 j)) (by omega))
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact satisfies_lie_constraints_sum _ fun k => degree_bound_mul (satisfies_lie_constraints_mono l1 ((valuation_bound_coordinate_transform h_loc_1412 (theta_lie_constraints k) (exponential_coordinates_lie_word_bound hg)).2 j))
      (lie_constraints_comp h_loc_1412 (fun t => (monomial_parameter_count_condition t).1) exists_square_decomposition_of_quartic (def_101 k a a'))
  have compatible_derivation : ∀ j t a a', coordinate_polynomial_transform j (fun t => C (T t) a a') t = (C (T t) * O j t) a a' := fun j t a a' => by
    have k : (of fun a a' => fderiv ℝ (fun t => G (T t) a a') t (Pi.single j 1)) =
        G (T t) * ∑ k, coordinate_polynomial_transform j (fun t => exists_combined_theta_data t k) t • Ω k (T t) := Matrix.ext fun a a' => by
      refine (coordinate_transform_comp Adj_100 converges_adically (PairedRepresentationBounds t a a') j).trans ?_
      simp only [ist_100 _ _ (monomial_parameter_count_condition t).1, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hO, ← Matrix.mul_assoc, ← e1, Matrix.mul_add, ← Matrix.mul_assoc, ← k]
    simp only [e2]
    exact fderiv_matrix_mul_apply (fun a a' => (fderiv_complex_comp_real (PairedRepresentationBounds t a a') (Adj_100.differentiable (by simp) t) 0).1)
      (fun a a' => (cont_diff_of_lie_constraints (exists_analytic_coordinate_list g).2 (iterated_twisted_derivation a a')).differentiable (by simp) t) a a'
  choose C' c1 c2 using fun t => symplectic_block_bound (b := b) (Matrix.ext fun i j => sym_comm (T t + ψ (T t)) j i) (h.sp _ (monomial_parameter_count_condition t).1).1
    fun i j => (h.norm_sq_mul_pow_le_sum_of_squares i j _ (monomial_parameter_count_condition t).1).2.1
  obtain ⟨L', a1, a2, a3, le_one_sub_inv_mul⟩ := (h_loc_1412 _ L (4 * b) 0 0 0).2.2.2.2 _ fun (p : _ × _) t => C (T t) p.1 p.2
  have matrix_reduction_of_auxiliary_bounds := card_indicator_decomposition_le g
  have exi_122 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (by omega)
  have hlo_149 : (b : ℝ) ^ 8 ≤ B := by exact_mod_cast hB'
  refine ⟨L', a2, fun a a' => ?_, le_one_sub_inv_mul (lie_word_list_mono exi_119 (by omega)) fun p => ⟨ana_103 _ _, fun j => ?_⟩,
    lin _ L L' 5 B _ _ (fun t => C (T t)) C' O (pro_100 g) (by omega) (by omega) exists_affine_fourth_power_repr (lie_word_list_mono exi_119 (by omega))
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
      (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; nlinarith) ana_103
      (fun j a a' => divisor_bound_mono (local_valuation_ring j a a') (by omega)) compatible_derivation
      (fun t => ⟨hC ▸ c1 t, fun a a' => ⟨(norm_sq_mul_pow_le_sum_of_squares a a' _ (monomial_parameter_count_condition t).1).2.1.trans add_le_of_power_bounds, (c2 t a a').trans ?_⟩⟩)
      (fun l => ⟨LinearApproximation.A.up (by omega) (fg_adjoin_and_is_transcendence_basis l1 (generator_list_mem_and_bound l).1), fun t => ((generator_list_mem_and_bound l).2 t).trans ?_⟩) (fun t ξ a a' => ?_) a1⟩
  · simp only [e1]
    exact lie_constraints_mul (fun a a' => a3 (a, a')) (fun a a' => satisfies_lie_constraints_mono a2 (satisfies_lie_constraints_mono l1 (TupleClosureAxioms a a'))) a a'
  · rw [show coordinate_polynomial_transform j (fun t => C (T t) p.1 p.2) = _ from funext fun t => compatible_derivation j t _ _]
    exact divisor_bound_mono (lie_constraints_mul (fun a a' => a3 (a, a')) (fun a a' => satisfies_lie_constraints_mono a2 (local_valuation_ring j a a')) _ _) (by omega)
  · have k : 4 * g ^ 2 * b ≤ B := le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (show 4 ≤ b by omega)
      (Nat.pow_le_pow_left (show g ≤ b by omega) 2))) (((show _ = b ^ 4 by ring).trans_le
        (Nat.pow_le_pow_right (by omega) (by norm_num))).trans hB')
    exact_mod_cast k
  · nlinarith [(genus_bound_estimates g).2.2.1, (Nat.cast_le (α := ℝ)).2 hn, mul_nonneg (g.cast_nonneg (α := ℝ)) (pow_pos (four_pos (α := ℝ)) g).le,
      pow_pos (four_pos (α := ℝ)) g]
  · rw [(fderiv_complex_comp_real (norm_sq_mul_pow_le_sum_of_squares a a' _ (monomial_parameter_count_condition t).1).1.differentiableAt (Adj_100.differentiable (by simp) t) ξ).2]
    refine ((norm_sq_mul_pow_le_sum_of_squares a a' _ (monomial_parameter_count_condition t).1).2.2 _).trans ((mul_le_mul_of_nonneg_left (automorphy_factor_submodule t ξ) b.cast_nonneg).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.2 hn) 7) b.cast_nonneg).trans_eq (pow_succ' _ 7).symm).trans hlo_149) (sum_nonneg fun _ _ => abs_nonneg _)

theorem factorial_growth_estimate_1 (h : exists_ring_maps_with_nilpotent_images 3 (g + 8) ≤ b) : g + 14 ≤ b ∧ o153732 g ≤ b ∧ 16 * (b * b) ≤ E 1 b ∧ b ^ 8 ≤ E 1 b := by
  have h1 : g + 4 < 2 ^ (g + 4) := Nat.lt_two_pow_self
  have h2 : o153732 g ≤ b := le_trans (Nat.pow_le_pow_right two_pos ((Nat.pow_le_pow_left h1.le 2).trans
    ((pow_mul 2 _ 2).ge.trans (Nat.pow_le_pow_right two_pos
      (show (g + 4) * 2 ≤ 2 ^ (g + 4 + 4) by rw [pow_add 2 (g + 4)]; omega))))) h
  have h3 : ContainsSpecialLinear_1 b := le_trans (Nat.pow_le_pow_right two_pos (show 16 ≤ (g + 4) ^ 2 by nlinarith)) h2
  have h4 : (g + 4) ^ 2 < o153732 g := Nat.lt_two_pow_self
  have a : Le 0 b b := Le.measure_singleton_eq_zero le_rfl
  exact ⟨by nlinarith, h2, valuation_comparison_of_relations h3 (Le.mul Le.exists_exponential_counting_parameters (a.mul a)).mono, valuation_comparison_of_relations h3 (a.pow Le.exists_exponential_counting_parameters).mono⟩

end AnalyticDegreeBounds
open AnalyticDegreeBounds

theorem differentiability_of_polynomial_conditions (dot_product_ad_eq : polynomial_method_hypothesis_2) (adj : residue_ring_matrix_condition) (lin : intermediate_field_elimination_condition_1) (cls : polynomial_method_condition) (h_loc_1412 : mv_polynomial_condition_4) : aeval_congruence_differentiability_condition := by
  rintro g M b hb ⟨ν, _, φ, ψ, δ, G, s, h⟩
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := factorial_growth_estimate_1 hb
  generalize E 1 b = B at polynomial_bound_by_sixth_power eight_mul_sq_le_add_three_cube ⊢
  have evr_100 : 16 * b ≤ B := by nlinarith
  obtain ⟨T, Adj_100, monomial_parameter_count_condition, AnalyticAutomorphyFactor, converges_adically, automorphy_factor_submodule⟩ := exists_column_choice_for_det_product h.small h.dual
  obtain ⟨L₁, a1, a2, a3, le_one_sub_inv_mul⟩ := rational_function_derivation_identity dot_product_ad_eq adj h_loc_1412 h n1 polynomial_bound_by_sixth_power Adj_100 monomial_parameter_count_condition converges_adically
  obtain ⟨L₂, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := rat_func_derivation_identity lin h_loc_1412 h n1 power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power eight_mul_sq_le_add_three_cube Adj_100 monomial_parameter_count_condition converges_adically (fun t ξ =>
    have k := fun l => Finset.single_le_sum (f := fun l => |fderiv ℝ (pro_100 g l) t ξ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    automorphy_factor_submodule t ξ _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun p => k (.inl p)) (fun i j => k (.inr (.inl (i, j))))
      fun i => k (.inr (.inr i))) a1 a2 a3 le_one_sub_inv_mul
  have g2 : ∀ i j, satisfies_lie_constraints L₂ 4 fun t => (G (T t)).toBlocks₂₂ i j := fun i j => c2 _ _
  have sp := fun t => (h.sp _ (monomial_parameter_count_condition t).1).2
  obtain ⟨L₃, d1, d2, d3, analytic_complexity_bound⟩ := exists_extension_with_inverse_constraints adj h_loc_1412 (by omega) (show 4 * b ≤ B by omega)
    (divisor_bound_mono (lie_constraints_det g2) (by rw [Fintype.card_fin]; omega)) (fun t => (sp t).2) curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation
  obtain ⟨K, hK⟩ := cls _ L₃ 14 B (by omega) (by omega) (lie_word_list_mono d3 (by omega)) fun κ _ _ n e S H P u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero u4 h_loc_20248 =>
    (analytic_complexity_bound κ n e S H P u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero u4 h_loc_20248).trans ((LinearApproximation.A.number_field_valuation_condition_holds_10.2.2 _ 14 S S).2.1 (by omega) le_rfl)
  have matrix_reduction_of_auxiliary_bounds := card_indicator_decomposition_le g
  refine ⟨BoundedCoefficientFamily g, inferInstance, inferInstance, L₃, K, fun t => SiegelGeometry.holds_for_admissible_forms.sym (T t), fun t => if s (T t) = 0 then 1 else s (T t),
    by rw [Fintype.card_sum]; nlinarith, hK, continuous_matrix (property_sym_entries (P := Continuous) fun p =>
      (continuous_apply p).comp Adj_100.continuous), fun t t' e => ?_, fun t => ⟨⟨?_, pos_def_of_symmetric_positive_quadratic ?_ fun m hm => ?_⟩, ?_⟩, AnalyticAutomorphyFactor,
    fun i j => ?_, fun c => ?_⟩
  · have e1 : T t = T t' := funext fun p => (norm_sym_entry_le _ p.2).symm.trans ((congrFun₂ e _ _).trans (norm_sym_entry_le _ p.2))
    have e2 : exists_combined_theta_data t = exists_combined_theta_data t' := by rw [← (monomial_parameter_count_condition t).2, ← (monomial_parameter_count_condition t').2, e1]
    exact derivation_index_injective_1 (fun p => by rw [← real_part_theta_data, ← real_part_theta_data, e2]) fun i j l =>
      (theta_data_im t ⟨(i, j), l⟩).symm.trans (e2 ▸ theta_data_im t' ⟨(i, j), l⟩)
  · exact Matrix.ext fun i j => sym_comm _ j i
  · exact Matrix.ext fun i j => congrArg Complex.im (sym_comm _ j i)
  · have is_compatible_lie_extension : (0 : ℝ) < o153732 g := by linarith [(genus_bound_estimates g).2.2.2]
    exact (mul_pos_iff_of_pos_left is_compatible_lie_extension).1 ((Finset.sum_nonneg fun i _ => mul_nonneg
      ((mul_pos_iff_of_pos_left is_compatible_lie_extension).1    (one_pos.trans ((monomial_parameter_count_condition t).1.1 i))).le (sq_nonneg _)).trans_lt ((monomial_parameter_count_condition t).1.2.2.1 m hm))
  · beta_reduce
    split_ifs with e
    exacts [one_ne_zero, e]
  · have e : ∀ t, SiegelGeometry.holds_for_admissible_forms.sym (T t) i j = ((G (T t)).toBlocks₂₂.det)⁻¹ *
        ((G (T t)).toBlocks₁₂ * (G (T t)).toBlocks₂₂.adjugate) i j := fun t => by
      rw [(sp t).1, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
        inv_mul_cancel_left₀ (sp t).2]
    simp only [e]
    exact divisor_bound_mono (degree_bound_mul d2 (satisfies_lie_constraints_mono d1 (lie_constraints_mul (fun i j => c2 (.inl i) (.inr j)) (lie_constraints_adjugate g2) i j)))
      (by rw [Fintype.card_fin]; omega)
  · obtain ⟨a, k⟩ := h.number_field_evaluation_estimate c
    simp only [if_neg (k _ (monomial_parameter_count_condition _).1).1, ← (k _ (monomial_parameter_count_condition _).1).2]
    exact divisor_bound_mono (satisfies_lie_constraints_mono d1 (satisfies_lie_constraints_mono c1 (a2 a))) (by omega)

end PolynomialMatrix_4
