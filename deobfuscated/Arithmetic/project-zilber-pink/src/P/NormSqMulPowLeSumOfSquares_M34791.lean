import P.ExistsBoundedPolynomialConstant_M71746
import P.DenominatorConditionOfDvd_M06951
import P.IsDependentOverSetMono_M79974
set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.MinimalPolynomial_3
def norm_sq_mul_pow_le_sum_of_squares {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
end PolynomialMethods.MinimalPolynomial_3
namespace finite_scale_index.polynomial_differentiation_condition_1
open Matrix
theorem _root_.PolynomialMethods.MinimalPolynomial_3.norm_mul_pow_le_sum_of_squares_at_odd_index (m : ℕ) : PolynomialMethods.MinimalPolynomial_3.norm_sq_mul_pow_le_sum_of_squares (fun h : substitution_intermediate_valuation_condition => h m) (2 * m + 3) := by
  intro ψ e g B hψ hd h_loc_6117 h_arg_6850 heB intertwine_transformed_operator heψ hr
  obtain ⟨bracket_quadratic_form_le, tangent_size_one_of_height_axioms, h_arg_5469, h_arg_9089⟩ := h_loc_6117
  obtain ⟨definable_formula_exists_arrays, rat_norm_inv_two_le_one, h_loc_24433, h_loc_24649⟩ := h_arg_6850
  obtain ⟨matrix_intertwines_complexification, h_loc_5649, h_arg_13953, h_arg_7806⟩ := heB
  have h1 : ∀ i j, rational_denominator_condition bracket_quadratic_form_le (ψ i j) := fun i j => denominator_condition_of_dvd (h_arg_9089 i j)
  have h2 : ∀ i j, rational_denominator_condition definable_formula_exists_arrays (ψ⁻¹ i j) := fun i j => denominator_condition_of_dvd (h_loc_24649 i j)
  have he : ∀ i j, rational_denominator_condition matrix_intertwines_complexification (e i j) := fun i j => denominator_condition_of_dvd (h_arg_7806 i j)
  have hrm : e.rank ≤ m := by simpa using Matrix.rank_le_card_width e
  obtain ⟨k, x, y, hxi, hyi, hxx, h_loc_7969, hxy, hex, h_loc_17223, hsum⟩ :=
    matrix_denominator_induction ψ bracket_quadratic_form_le definable_formula_exists_arrays tangent_size_one_of_height_axioms rat_norm_inv_two_le_one hψ hd h1 h2 m e matrix_intertwines_complexification h_loc_5649 hrm intertwine_transformed_operator heψ he
  obtain ⟨σ', hσ'⟩ : ∃ σ' : Matrix (Fin m) (Fin k ⊕ Fin k) ℚ,
      σ' = Matrix.of fun i a => Sum.elim (fun l => y l i) (fun l => x l i) a := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Matrix (Fin k ⊕ Fin k) (Fin m) ℚ,
      σ = Matrix.of fun a j => Sum.elim (fun l => (x l ᵥ* ψ) j) (fun l => -(y l ᵥ* ψ) j) a := ⟨_, rfl⟩
  have h_loc_5274 : σ * σ' = 1 := by
    ext a b
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ, hσ', Matrix.mul_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib, sum_vec_mul_eq_pairing, Matrix.one_apply]
    · simp [hxy]
    · simp [hxx]
    · simp [h_loc_7969]
    · rw [matrix_pairing_skew_2 hψ, neg_neg, hxy]; simp [eq_comm]
  have h_loc_5346 : σ' * σ = e := by
    ext i j
    conv_rhs => rw [hsum]
    simp only [hσ, hσ', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.sum_apply, paired_rank_matrix, Matrix.sub_apply, vecMulVec_apply, mul_neg, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib]
    ring
  have h_loc_14523 : σ'ᵀ * ψ * σ' = J (Fin k) ℚ := by
    have blo_104 : J (Fin k) ℚ = Matrix.fromBlocks 0 (-1) 1 0 := rfl
    rw [blo_104]
    ext a b
    rw [transpose_mul_mul_apply_eq_pairing]
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    · simpa using h_loc_7969 l l'
    · rw [matrix_pairing_skew_2 hψ, hxy]; simp [Matrix.one_apply, eq_comm]
    · rw [hxy]; simp [Matrix.one_apply]
    · simpa using hxx l l'
  have hk : k = g := by
    have r1 : (σ * σ').rank = k + k := by rw [h_loc_5274, Matrix.rank_one]; simp
    have r2 : (σ * σ').rank ≤ e.rank := by
      calc (σ * σ').rank = (σ * σ' * (σ * σ')).rank := by rw [h_loc_5274, Matrix.one_mul]
        _ = (σ * e * σ').rank := by rw [← h_loc_5346]; simp only [Matrix.mul_assoc]
        _ ≤ (σ * e).rank := Matrix.rank_mul_le_left _ _
        _ ≤ e.rank := Matrix.rank_mul_le_right _ _
    have add_le_mul_add_div : e.rank ≤ k + k := by
      calc e.rank = (σ' * σ).rank := by rw [h_loc_5346]
        _ ≤ σ'.rank := Matrix.rank_mul_le_left _ _
        _ ≤ Fintype.card (Fin k ⊕ Fin k) := Matrix.rank_le_card_width _
        _ = k + k := by simp
    omega
  subst hk
  have h_mem_1226 : 0 < matrix_intertwines_complexification * (bracket_quadratic_form_le * definable_formula_exists_arrays) ^ m * definable_formula_exists_arrays * bracket_quadratic_form_le := by positivity
  have h_loc_18040 : matrix_intertwines_complexification * (bracket_quadratic_form_le * definable_formula_exists_arrays) ^ m * definable_formula_exists_arrays * bracket_quadratic_form_le ≤ (B + 2) ^ (2 * m + 3) := by
    calc matrix_intertwines_complexification * (bracket_quadratic_form_le * definable_formula_exists_arrays) ^ m * definable_formula_exists_arrays * bracket_quadratic_form_le ≤ B * (B * B) ^ m * B * B := by gcongr
      _ = B ^ (2 * m + 3) := by ring
      _ ≤ (B + 2) ^ (2 * m + 3) := Nat.pow_le_pow_left (by omega) _
  refine ⟨σ, σ', h_loc_5274, h_loc_5346, h_loc_14523, ⟨_, h_mem_1226, h_loc_18040, fun a j => ?_⟩, ⟨_, h_mem_1226, h_loc_18040, fun i a => ?_⟩⟩
  · apply den_dvd_of_denominator_condition h_mem_1226
    rcases a with l | l <;> simp only [hσ, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact denominator_condition_of_dvd_1 ⟨matrix_intertwines_complexification * (bracket_quadratic_form_le * definable_formula_exists_arrays) ^ m * definable_formula_exists_arrays, by ring⟩ (vec_mul_denominator_bound (x l) ψ (hxi l) h1 j)
    · exact rational_denominator_neg (vec_mul_denominator_bound (y l) ψ (hyi l) h1 j)
  · apply den_dvd_of_denominator_condition h_mem_1226
    rcases a with l | l <;> simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact denominator_condition_of_dvd_1 ⟨bracket_quadratic_form_le, rfl⟩ (hyi l i)
    · exact denominator_condition_of_dvd_1 (one_dvd _) (hxi l i)
end finite_scale_index.polynomial_differentiation_condition_1
namespace PolynomialMethods.MinimalPolynomial_3
open finite_scale_index finite_scale_index.is_adjoint_weight_basis finite_scale_index.is_adjoint_weight_basis.AlgebraicSpectra Matrix Finset Polynomial
def projections_preserve_neg_eigenspace (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ Y, 2 ≤ Y → f Y ≤ Y ^ c
section
variable {f g : ℕ → ℕ} {a b : ℕ}
theorem projections_preserve_neg_eigenspace.const (n : ℕ) : projections_preserve_neg_eigenspace n fun _ => n := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem projections_preserve_neg_eigenspace.analytic_at_matrix_of : projections_preserve_neg_eigenspace 1 fun Y => Y := fun _ _ => (pow_one _).ge
theorem projections_preserve_neg_eigenspace.mul (ha : projections_preserve_neg_eigenspace a f) (hb : projections_preserve_neg_eigenspace b g) : projections_preserve_neg_eigenspace (a + b) fun Y => f Y * g Y := fun Y h => pow_add Y a b ▸ Nat.mul_le_mul (ha Y h) (hb Y h)
theorem projections_preserve_neg_eigenspace.add (ha : projections_preserve_neg_eigenspace a f) (hb : projections_preserve_neg_eigenspace b g) : projections_preserve_neg_eigenspace (a + b + 1) fun Y => f Y + g Y := fun Y h => by
  have := (ha Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := (hb Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (Y ^ (a + b)) h
  simp only [pow_succ]
  omega
theorem projections_preserve_neg_eigenspace.pow (n : ℕ) (ha : projections_preserve_neg_eigenspace a f) : projections_preserve_neg_eigenspace (a * n) fun Y => f Y ^ n := fun Y h => pow_mul Y a n ▸ Nat.pow_le_pow_left (ha Y h) n
end
def transfer_of_algebraic_independent_images (m d : ℕ) : ℕ := ((m.factorial + 4 * m + (1 + 1)) * d * 7 * (2 * d + 2) + 2 + 1) * (2 * d + 3 + 1) * (6 * d + 8) +
  (m.factorial + 4 * m + (1 + 1)) * d + 1 + ((((m.factorial + 4 * m + (1 + 1)) * 2 + 2) * m + 2 + 1) * (2 * m + 3 + (d + 2)) * (6 * d + 8) +
    (m.factorial + 4 * m + (1 + 1)) + 1) + 1

end PolynomialMethods.MinimalPolynomial_3
namespace finite_scale_index.is_adjoint_weight_basis.AlgebraicSpectra
open PolynomialMethods.MinimalPolynomial_3 Matrix Finset Polynomial
theorem _root_.PolynomialMethods.MinimalPolynomial_3.minor_bound_of_irreducible (m d : ℕ) : ∀ c ≥ transfer_of_algebraic_independent_images m d * 5 * 4, ∀ (ψ a : Matrix (Fin m) (Fin m) ℚ) (X : ℕ) (u : Fin 2 → Matrix (Fin m) (Fin m) ℝ),
    coefficient_bound_of_algebraic_independence a = d → ψᵀ = -ψ → ψ.det ≠ 0 → matrix_pair_compatibility_1 ψ a (-a) → Irreducible (minpoly ℚ a) → auxiliary_matrix_minor X ψ → auxiliary_matrix_minor X ψ⁻¹ → auxiliary_matrix_minor 1 a → -(a * a).trace ≤ X →
    (∀ i, u i ∈ Algebra.adjoin ℝ {R a} ∧ u i ^ 2 = -1) → (∃ Q, BoundedMatrixComparison Q ∧ matrix_pair_compatibility_1 Q (R a) (-R a)) →
    ∃ g ≤ m, ∃ (U : Fin 2 → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (Z : Fin 2 → Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)),
      (∀ i, (U i * U i = -1 ∧ BoundedMatrixComparison (-(J (Fin g) ℝ * U i))) ∧ U i ∈ Submodule.span ℝ ((·.map (Int.cast : ℤ → ℝ)) '' Z i) ∧ ∀ A ∈ Z i,
        -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ (X + 2) ^ c ∧ Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A = 0 ∧ ∀ A' ∈ Z i, A * A' = A' * A) ∧
      ∀ Q j (e : Fin 2 → Matrix (Fin m) (Fin m) ℚ) (B : ℕ), BoundedMatrixComparison Q → j * R a = R a * j → matrix_pair_compatibility_1 (R ψ) j (-j) → (∀ i, OrthogonalIdempotentDecomposition ψ a Q j B (e i)) →
        (e 0).rank = (e 1).rank → (e 0).rank ≤ (e 1 * e 0).rank + coefficient_bound_of_algebraic_independence a →
        ((u 0 = u 1 ∧ ∀ b ∈ Algebra.adjoin ℚ {a}, (R (b * (e 0 - e 1)) * j).trace = 0) ∨ (e 1 * e 0).rank < (e 0).rank ∧
          ∀ i v, R (e i) *ᵥ v = v → R (e (i + 1)) *ᵥ v = 0 → j *ᵥ v = u (i + 1) *ᵥ v) →
        LatticeSpanningWitness ((X + B + 2) ^ c) ψ (e 0) (e 1) (-J (Fin g) ℚ) j (U 0) (U 1) := by
  have s1 : approximate_orbit_set d (2 * d + 3) := norm_mul_pow_le_sum_of_squares_at_odd_index d
  have s2 : approximate_orbit_set m (2 * m + 3) := norm_mul_pow_le_sum_of_squares_at_odd_index m
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ, t = fun Y => (m.factorial + 4 * m) * (Y * Y) := ⟨_, rfl⟩
  have pt : projections_preserve_neg_eigenspace (m.factorial + 4 * m + (1 + 1)) t := ht ▸ (projections_preserve_neg_eigenspace.const _).mul (projections_preserve_neg_eigenspace.analytic_at_matrix_of.mul projections_preserve_neg_eigenspace.analytic_at_matrix_of)
  have hk : projections_preserve_neg_eigenspace (transfer_of_algebraic_independent_images m d) _ := (((((((pt.pow d).pow 7).pow (2 * d + 2)).add (.const 2)).pow (2 * d + 3 + 1)).pow (6 * d + 8)).add (pt.pow d)).add
    (((((((pt.pow 2).mul (.const 2)).pow m).add (.const 2)).pow (2 * m + 3 + (d + 2))).pow (6 * d + 8)).add pt)
  replace hk := fun Y h => weighted_monomial_mem (hk Y h)
  generalize transfer_of_algebraic_independent_images m d = k, 2 * d + 3 = c₁, 2 * m + 3 = c₂ at *
  rintro c hc ψ a X u rfl hψ u0 uniform_bound_self_adjoint_integral_matrix ir h_loc_16586 h_arg_856 adjoin_bound_of_polynomial_relation ta hu ⟨Q₀, q0, bracket_quadratic_form_le⟩
  have d0 : 0 < coefficient_bound_of_algebraic_independence a := ir.natDegree_pos
  have : NeZero (coefficient_bound_of_algebraic_independence a) := ⟨d0.ne'⟩
  have mollify_support_and_fderiv : coefficient_bound_of_algebraic_independence a ≤ m := (natDegree_le_of_dvd (minpoly_dvd_charpoly a) a.charpoly_monic.ne_zero).trans_eq (by simp)
  have pair_eq_code_of_equality := m.factorial_pos
  have tb : ∀ Y, X + 2 ≤ Y → m.factorial + 4 * m ≤ t Y ∧ Y * Y ≤ t Y ∧ m * (1 + X * X) ≤ t Y := fun Y h => ht ▸
    ⟨Nat.le_mul_of_pos_right _ (by nlinarith), Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul (by omega) (by nlinarith)⟩
  have transfer_definable_iff_from_distinguished_model := Nat.factorial_le mollify_support_and_fderiv
  obtain ⟨C, bounded_relation_complexity_of_projection, dot_product_ad_eq⟩ := comp ir adjoin_bound_of_polynomial_relation
  obtain ⟨Y₀, frame_residual, -⟩ := monotone_scale_operator_estimate ir (mul_one 1) (Commute.one_right a) (v := 1) (fun z => one_ne_zero (congrFun z ⟨0, by omega⟩)) (one_mulVec _)
  have exists_bounded_integer_kernel_generators : R a * R (vector_column_matrix a 1) = R (vector_column_matrix a 1) * R C := by simpa using congrArg R (dot_product_ad_eq 1)
  have exists_residue_unit_generator : PermutationTripleEncoding (R C) := fun l => by
    have e : ∀ l : Fin (coefficient_bound_of_algebraic_independence a), R (vector_column_matrix a 1) *ᵥ Pi.single l 1 = R a ^ l.1 *ᵥ 1 := fun l => funext fun i => by
      rw [mulVec_single_one, ← valuation_relation_pow_1]; simp [R, vector_column_matrix, mulVec, dotProduct]
    rw [← one_mulVec (Pi.single l 1), ← maximal_valuation_difference frame_residual, ← mulVec_mulVec, e, ← show _ = (1 : Fin m → ℝ) from (e 0).trans (one_mulVec _),
      mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, show R a ^ l.1 * R (vector_column_matrix a 1) = R (vector_column_matrix a 1) * R C ^ l.1 by
        simpa using map_aeval_eq_aeval_map_of_compatible exists_bounded_integer_kernel_generators (Polynomial.X ^ l.1), ← Matrix.mul_assoc,
      maximal_valuation_difference frame_residual, Matrix.one_mul]
  have hG := q0.pull (maximal_valuation_difference frame_residual)
  have b := bracket_quadratic_form_le.exists_simple_lie_algebra_realization exists_bounded_integer_kernel_generators
  have o : NumberFieldGenerationBounds ((R (vector_column_matrix a 1))ᵀ * Q₀ * R (vector_column_matrix a 1)) (R C) X := fun x => by
    rw [q, q, pull, pull, mulVec_mulVec x, ← exists_bounded_integer_kernel_generators, ← mulVec_mulVec]
    exact (q0.power_series_lift_of_generators bracket_quadratic_form_le).2.mono q0 (by rw [neg_mul, trace_neg, ← relation_mul, trace_transport]; exact_mod_cast ta) _
  have scaled_matrix_product_expansion : ∀ T, m * (1 + X * X) ≤ T → -(R C * R C).trace ≤ T := fun T l => (neg_le_abs _).trans ((hG.trace_ratio_eq (o.mul o X.cast_nonneg)).trans (by
    rw [Fintype.card_fin]; exact_mod_cast (Nat.mul_le_mul_right _ mollify_support_and_fderiv).trans l))
  choose P hP using fun i => (Algebra.adjoin_singleton_eq_range_aeval ℝ (R a)).le (hu i).1
  have det_is_unit_1 : ∀ i, u i * R (vector_column_matrix a 1) = R (vector_column_matrix a 1) * aeval (R C) (P i) := fun i => hP i ▸ map_aeval_eq_aeval_map_of_compatible exists_bounded_integer_kernel_generators _
  have hp : ∀ i, Commute (aeval (R C) (P i)) (R C) ∧ aeval (R C) (P i) * aeval (R C) (P i) = -1 := fun i => ⟨map_aeval_eq_aeval_map_of_compatible rfl _, analytic_growth_of_local_bounds (maximal_valuation_difference frame_residual) (by
    rw [← Matrix.mul_assoc, ← det_is_unit_1, Matrix.mul_assoc, ← det_is_unit_1, ← Matrix.mul_assoc, ← sq, (hu i).2]; simp)⟩
  obtain ⟨g, g2⟩ : Even (coefficient_bound_of_algebraic_independence a) := Nat.not_odd_iff_even.1 fun z => by
    have := congrArg det (hp 0).2
    rw [det_mul, det_neg, Fintype.card_fin, z.neg_one_pow, det_one] at this
    nlinarith [mul_self_nonneg (aeval (R C) (P 0)).det]
  obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := tb _ le_rfl
  have com_109 := (hk (X + 2) (by omega)).2.2.2
  choose! σ σ' m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply using lifted_constraint_subspace s1 (g2.trans (two_mul g).symm) bounded_relation_complexity_of_projection exists_residue_unit_generator hG b (scaled_matrix_product_expansion _ matrix_submodule_bound_combined) (by omega) (by omega)
  refine ⟨g, by omega, fun i => R (σ (aeval (R C) (P i))) * aeval (R C) (P i) * R (σ' (aeval (R C) (P i))), 
    fun i => integral_matrix_candidates ((X + 2) ^ k) C (σ (aeval (R C) (P i))) (σ' (aeval (R C) (P i))), fun i => ?_,
    fun Q j e B h ja sj x r r' ty => ?_⟩
  · exact (matrix_minor_of_permutation_data bounded_relation_complexity_of_projection exists_residue_unit_generator hG b (scaled_matrix_product_expansion _ matrix_submodule_bound_combined) (by omega) (by omega) (by omega) (hk _ (by omega)).2.1 (hp i) ((m1 _ (hp i)).mono (hk _ (by omega)).1) (dot_product_singleton_words _ (hp i))
      (ad_cube_apply_eq_ad_apply _ (hp i))).imp_right (.imp_right fun z A m => (z A m).imp_left (·.trans (by
        exact_mod_cast (pow_mul (X + 2) k 8).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))))
  obtain ⟨integral_base_of_positive_level, valuation_of_lie_reduction_1, polynomial_criterion_of_valuation_reduction⟩ := tb (X + B + 2) (by omega)
  have shifted_commutator_sandwich_eq_zero := (hk (X + B + 2) (by omega)).2.2.2
  have mul_106 := Nat.pow_le_pow_left (by omega : X + 2 ≤ X + B + 2) k
  have prime_condition_of_torsion_uniformization : t (X + B + 2) ≤ (t (X + B + 2) ^ 2 * 2) ^ m := le_trans (by nlinarith) (Nat.le_self_pow (by omega) _)
  have t8 : X ≤ t (X + B + 2) := le_trans (by nlinarith) valuation_of_lie_reduction_1
  obtain ⟨φ, φ', a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := exists_quartic_duplication_matrix (W := (X + B + 2) ^ k) (T := t (X + B + 2)) exists_residue_unit_generator hG b hψ u0.isUnit
    ((isUnit_iff_isUnit_det _).1 ((isUnit_iff_isUnit_det _).2 (isUnit_det_J (Fin g) ℚ)).neg) (by omega) (P 0) (P 1) ((m1 _ (hp 0)).mono ((hk _ (by omega)).1.trans mul_106))
    ((m1 _ (hp 1)).mono ((hk _ (by omega)).1.trans mul_106)) (by simp; omega) (le_trans (by nlinarith) valuation_of_lie_reduction_1) (by omega) (by omega) (by omega) (by simp; omega) h sj (x 0) (x 1)
    (fun π y p0 p1 => by
      rw [Fintype.card_fin] at y
      obtain ⟨K, Y, s, z, z'⟩ := exists_branched_fibers_and_pullback s2 ir adjoin_bound_of_polynomial_relation hψ u0 uniform_bound_self_adjoint_integral_matrix (g2.trans (two_mul g).symm) dot_product_ad_eq exists_residue_unit_generator (scaled_matrix_product_expansion _ (polynomial_criterion_of_valuation_reduction.trans prime_condition_of_torsion_uniformization)) (h_loc_16586.mono (t8.trans prime_condition_of_torsion_uniformization))
        (h_arg_856.mono (t8.trans prime_condition_of_torsion_uniformization)) (by omega) (by omega) ja h y p0 p1
      exact ⟨K, Y, s, z.mono (hk _ (by omega)).2.2.1, z'⟩) r r' (ty.imp (fun z => ⟨by rw [analytic_growth_of_local_bounds (maximal_valuation_difference frame_residual) ((det_is_unit_1 0).symm.trans (z.1 ▸ det_is_unit_1 1))],
        fun l => z.2 _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) l)⟩) fun z => ⟨z.1, fun v a b => (z.2 0 v a b).trans (congrArg (· *ᵥ v) (hP 1).symm),
          fun v a b => (z.2 1 v a b).trans (congrArg (· *ᵥ v) (hP 0).symm)⟩) rfl rfl
  have l : (((X + B + 2) ^ k) ^ 5) ^ 4 ≤ (X + B + 2) ^ c := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨φ, φ', a1.mono l, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack.trans (Nat.cast_le.2 l)⟩

end finite_scale_index.is_adjoint_weight_basis.AlgebraicSpectra
namespace PolynomialMethods.MinimalPolynomial_3
open finite_scale_index finite_scale_index.is_adjoint_weight_basis finite_scale_index.is_adjoint_weight_basis.AlgebraicSpectra Matrix
theorem polynomial_norm_bound_2 (m : ℕ) : norm_sq_mul_pow_le_sum_of_squares (fun h : intermediate_field_polynomial_condition_85 => h m) (transfer_of_algebraic_independent_images m m * 5 * 4) := fun ψ a X u h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582 h_loc_102 ⟨Q₀, q0, bracket_quadratic_form_le⟩ => by
  have l : coefficient_bound_of_algebraic_independence a ≤ m := (Polynomial.natDegree_le_of_dvd (minpoly_dvd_charpoly a) a.charpoly_monic.ne_zero).trans_eq
    ((charpoly_natDegree_eq_dim a).trans (Fintype.card_fin m))
  obtain ⟨g, exists_congruent_lift_of_small_coordinates, U, Z, z, k⟩ := minor_bound_of_irreducible m (coefficient_bound_of_algebraic_independence a) (transfer_of_algebraic_independent_images m m * 5 * 4) (by unfold transfer_of_algebraic_independent_images; gcongr) ψ a X u rfl h1 h2
    ((eq_neg_of_add_eq_zero_left h3).trans (mul_neg _ _).symm) h4 h5 abv_100 h7 h_loc_9582 h_loc_102 ⟨Q₀, pos_def_iff_bounded_comparison.1 q0, bracket_quadratic_form_le.trans (mul_neg _ _).symm⟩
  have : ∀ i, ∃ τ ∈ SiegelGeometry.exi_130 g, SiegelGeometry.complex_of_rooted_direction_system τ = U i := fun i => by
    obtain ⟨x, y, a, b, e⟩ := exists_polynomial_relation_of_periodic (z i).1.1 (z i).1.2
    exact ⟨of fun i j => ⟨x i j, y i j⟩, ⟨Matrix.ext fun i j => Complex.ext (congrFun₂ a i j) (congrFun₂ (pos_def_iff_bounded_comparison.1 b).1 i j), b⟩, e.symm⟩
  choose τ t1 t2 using this
  refine ⟨g, exists_congruent_lift_of_small_coordinates, τ, Z, fun i => ⟨t1 i, (t2 i).symm ▸ (z i).2.1, (z i).2.2⟩, fun Q j e B p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul closed_pair_orbit_bound mul_vec_mem meromorphic_data => ?_⟩
  obtain ⟨φ, φ', a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := k Q j e B (pos_def_iff_bounded_comparison.1 p1) p2 ((eq_neg_of_add_eq_zero_left projection_eq_of_bracket_eq_zero).trans (mul_neg _ _).symm)
    (fun i => have ⟨a, b, c, d, f, g, h⟩ := transpose_mul_form_eq_form_mul i; ⟨a, b, c, d, f, g, h⟩) closed_pair_orbit_bound mul_vec_mem meromorphic_data
  exact ⟨φ, φ', a1, a2, a3, by rw [t2, t2]; exact le_one_sub_inv_mul, by exact_mod_cast iterate_two_pow_le_ack⟩

section
open AckermannBounds_1
variable {j S a b : ℕ}
def Ari_100 (j S a : ℕ) : Prop := a ≤ exists_uniform_valuation_bound_of_is_algebraic^[j] S
theorem Ari_100.at (h : a ≤ S) : Ari_100 j S a := h.trans (le_iterate_bounded_step j S)
theorem Ari_100.mul (h : Ari_100 j S a) (k : Ari_100 j S b) : Ari_100 (j + 1) S (a * b) := (mat_101 h k).trans_eq (Function.iterate_succ_apply' _ _ _).symm
theorem Ari_100.add (h : Ari_100 j S a) (k : Ari_100 j S b) : Ari_100 (j + 1) S (a + b) :=
  (le_trans (by unfold Ari_100 at h k; nlinarith) (AckermannBounds_1.reduced_gram_coordinate_bound _)).trans_eq (Function.iterate_succ_apply' _ _ _).symm
theorem Ari_100.factorial_mem_prime_of_log_norm_bound (h : a ≤ S) : Ari_100 (j + 1) S a.factorial := ((is_unit_factorial_of_le_1 a).trans (transform_le_transform_iff h)).trans (le_iterate_bounded_step j _)
theorem transfer_bound_le_growth {m : ℕ} (b : ContainsSpecialLinear_1 S) (l : m ≤ S) : transfer_of_algebraic_independent_images m m * 5 * 4 ≤ A 1 S := by
  refine le_trans (?_ : Ari_100 30 S _) (special_linear_small_rank b)
  unfold transfer_of_algebraic_independent_images
  unfold ContainsSpecialLinear_1 at b
  repeat' first | exact Ari_100.at (by omega) | exact Ari_100.factorial_mem_prime_of_log_norm_bound l | apply Ari_100.mul | apply Ari_100.add
theorem exists_bounded_polynomial_constant (m S : ℕ) (b : ContainsSpecialLinear_1 S) (l : m ≤ S) : ∃ c ≤ A 1 S, norm_sq_mul_pow_le_sum_of_squares (fun h : intermediate_field_polynomial_condition_85 => h m) c := ⟨_, transfer_bound_le_growth b l, polynomial_norm_bound_2 m⟩
end
end PolynomialMethods.MinimalPolynomial_3
