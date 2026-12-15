import P.ExistsMonicDivisionDegreeBound_M93332
import P.SumSmulPderivVariable_M17608
import P.CompatibleLevelOperators_M06135
import P.FgAdjoinAndIsTranscendenceBasis_M10022
import P.BinaryPolynomial_M45247

set_option autoImplicit false

noncomputable section
namespace differentiable_function_integral_estimate.G
open MvPolynomial NumberField SiegelGeometry PolynomialMatrix_4 PolynomialMatrix_4.G is_admissible_matrix.galois_equivariant_correspondence_growth.K
open w_arith.V.EffectiveForm_1 (Bounded_1)

theorem bounded_of_degree_and_coeffs (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) {σ : Type} [Fintype σ] {P : MvPolynomial σ ℤ} {D B Z s : ℕ} (h : scalar_extension_condition_1.ClosedProjectiveEmbedding P D B)
    (int_109 : Fintype.card σ ≤ Z) (h1 : D ≤ s) (h2 : (D + 1) ^ Z * B ≤ 2 ^ s) : Bounded_1 s P := by
  classical
  obtain ⟨d, c⟩ := p1 σ P D B h
  have k : P.support.card ≤ (Fintype.piFinset fun _ : σ => Finset.range (D + 1)).card :=
    Finset.card_le_card_of_injOn (fun m => ⇑m) (fun m hm => Fintype.mem_piFinset.2 fun i => Finset.mem_range.2
      (Nat.lt_succ_of_le (((monomial_le_degreeOf i hm).trans (degreeOf_le_totalDegree P i)).trans d)))
      fun _ _ _ _ e => DFunLike.coe_injective e
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ] at k
  refine ⟨d.trans h1, (Finset.sum_le_card_nsmul _ _ B fun m _ => ?_).trans ((Nat.mul_le_mul_right B
    (k.trans (Nat.pow_le_pow_right D.succ_pos int_109))).trans h2)⟩
  have : |P.coeff m| ≤ B := by exact_mod_cast c m
  rw [Int.abs_eq_natAbs] at this
  exact_mod_cast this

theorem degree_bound_of_factorial_le (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) {E₀ G : ℕ → ℕ} (h : w_arith.FieldPointFunctor.polynomial_log_height_bound E₀)
    (hG : ∀ Z, ContainsSpecialLinear_1 Z → E₀ (4 * Z) * (3 * (E₀ (4 * Z)).factorial) ≤ G Z) : H.absolute_value_growth_function_condition G := by
  intro σ ν _ _ _ _ ρ Z int_109 hc hρ F _ _ x v hT hI A B A1 vector_submodule_of_matrix
  classical
  have blm_100 := hG Z int_109
  have ScaledDerivationConditions : 65536 ≤ Z := int_109
  obtain ⟨g, hg⟩ : ∃ g, g = 4 * Z := ⟨_, rfl⟩
  rw [← hg] at blm_100
  have evr_100 : E₀ g ≤ G Z := (Nat.le_mul_of_pos_right _ (by positivity)).trans blm_100
  have cont_diff_at_smul_fderiv_apply : ∀ P : MvPolynomial (σ ⊕ ν) ℤ, scalar_extension_condition_1.ClosedProjectiveEmbedding P 1 (2 : ℕ) → Bounded_1 g P := fun P hP => bounded_of_degree_and_coeffs p1 hP hc (by omega) (by
    rw [← pow_succ]; exact Nat.pow_le_pow_right two_pos (by omega))
  have g2 : ∀ l, Bounded_1 g (X l : MvPolynomial (σ ⊕ ν) ℤ) := fun l => cont_diff_at_smul_fderiv_apply _ fun t r h1 h2 => by
    rw [aeval_X, pow_one]; push_cast; linarith [h2 l]
  have lift_compatibility_of_intertwining : ∀ l, Bounded_1 g (1 + X l : MvPolynomial (σ ⊕ ν) ℤ) := fun l => cont_diff_at_smul_fderiv_apply _ fun t r h1 h2 => by
    rw [map_add, map_one, aeval_X, pow_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]; push_cast; linarith [h2 l]
  have level_subgroup_of_matrix_and_polynomial : Bounded_1 g (1 : MvPolynomial (σ ⊕ ν) ℤ) := cont_diff_at_smul_fderiv_apply _ fun t r h1 h2 => by
    rw [map_one, norm_one, pow_one]; push_cast; linarith
  have symmetric_shear_conjugation : Z * Z + Z ≤ 2 ^ 2 ^ g := by
    have h1 := reduced_gram_coordinate_bound int_109
    have h2 := Z.lt_two_pow_self
    have h3 : 2 ^ (Z + 1) ≤ 2 ^ 2 ^ g := Nat.pow_le_pow_right two_pos (le_trans (by omega) g.lt_two_pow_self.le)
    rw [pow_succ] at h3
    omega
  have g1 : ∀ i, Bounded_1 (2 ^ 2 ^ g) (ρ i) := fun i => bounded_of_degree_and_coeffs p1 (D := Z) (B := 2 ^ Z) (by exact_mod_cast hρ i) hc
    ((Nat.le_add_left _ _).trans symmetric_shear_conjugation) ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Z.lt_two_pow_self Z)).trans (by
      rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos symmetric_shear_conjugation))
  have determinant_bounds_of_local_subgroups : (1 / (g + 1) : ℝ) * ∑ l, Height.logHeight₁ (x l) ≤ (∑ l, Height.logHeight₁ (x l)) / Z := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _)
      (Nat.cast_pos.2 (by omega)) (by exact_mod_cast (by omega : Z ≤ g + 1))
  refine (h g σ ν ((σ ⊕ ν) × Fin 3) ρ (fun k => ![X k.1, 1 + X k.1, if x k.1 = 0 then 1 else 1 + X k.1] k.2)
    (fun k => ![1, 1, if x k.1 = 0 then 1 else X k.1] k.2) (by rw [Fintype.card_prod, Fintype.card_fin]; omega)
    g1 ?_ F x v (fun k => transform_polynomial_pair (x k.1) k.2) (fun s k => v s k.1 * fderiv_block_component (x k.1) k.2) hT ?_ ?_).elim
    (fun ⟨H, a, b, c⟩ => (a (hI H ((N.closed_embedding_of_bounded_equations b).mono evr_100 (pow_le_pow_right₀ one_le_two evr_100)) c)).elim) fun a =>
      (a A B A1 vector_submodule_of_matrix).trans (add_le_add determinant_bounds_of_local_subgroups (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  · rintro ⟨l, i⟩
    fin_cases i
    · exact ⟨g2 l, level_subgroup_of_matrix_and_polynomial⟩
    · exact ⟨lift_compatibility_of_intertwining l, level_subgroup_of_matrix_and_polynomial⟩
    · change Bounded_1 g (if _ then _ else _) ∧ Bounded_1 g (if _ then _ else _)
      split_ifs
      exacts [⟨level_subgroup_of_matrix_and_polynomial, level_subgroup_of_matrix_and_polynomial⟩, ⟨lift_compatibility_of_intertwining l, g2 l⟩]
  · rintro ⟨l, i⟩
    fin_cases i
    · simp [transform_polynomial_pair]
    · simp [transform_polynomial_pair]
    · by_cases z : x l = 0
      · simp [transform_polynomial_pair, z]
      · simp [transform_polynomial_pair, z, mul_add, add_comm]
  · rintro s ⟨l, i⟩
    fin_cases i
    · simpa [fderiv_block_component, -pderiv_X] using (sum_smul_pderiv_variable x (v s) l 1).symm
    · simpa [fderiv_block_component, -pderiv_X] using (sum_smul_pderiv_variable x (v s) l 1).symm
    · by_cases z : x l = 0
      · simp [fderiv_block_component, z]
      · refine Eq.trans ?_ ((sum_smul_pderiv_variable x (v s) l (-(x l)⁻¹)).symm.trans (Finset.sum_congr rfl fun k _ => ?_))
        · simp [fderiv_block_component, z]; field_simp
        · simp [transform_polynomial_pair, z, -pderiv_X, mul_add]
  · have d1 : (1 : ℝ) ≤ Module.finrank ℚ F := Nat.one_le_cast.2 Module.finrank_pos
    have analytic_at_of_local_condition : 0 ≤ Real.log |(discr F : ℝ)| / Module.finrank ℚ F :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (by linarith)
    have f1 : (1 : ℝ) ≤ (E₀ g).factorial := Nat.one_le_cast.2 (Nat.factorial_pos _)
    have h1 := Real.pow_div_factorial_le_exp _ (add_nonneg zero_le_one (Real.log_nonneg d1)) (E₀ g)
    rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by linarith)] at h1
    have h2 := mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ)))
      (show (0 : ℝ) ≤ Module.finrank ℚ F * (E₀ g).factorial by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 blm_100) (by linarith))
    push_cast
    rw [w_arith.AllDegreesForm_1.recursive_complexity_bound, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    change _ + Real.log |(discr F : ℝ)| / Module.finrank ℚ F ≤ _
    nlinarith

theorem refinement_of_scaled_corrections (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) : H.absolute_value_growth_function_condition (exists_ring_maps_with_nilpotent_images 40) :=
  degree_bound_of_factorial_le p1 (w_arith.FieldPointFunctor.polynomial_log_height_bound_of_uniform_bounds w_arith.AllDegreesForm_1.height_bound_with_error.number_field_extension_property_4 _ w_arith.FieldPointFunctor.arithmetic_polynomial_principle) fun Z int_109 => by
    have e : ∀ x, AbcStatement_1.tower_1 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
    have hn := le_refl Z
    refine (?_ : Le 40 Z _) int_109
    beta_reduce
    rw [e]
    repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters

end differentiable_function_integral_estimate.G
