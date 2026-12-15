import P.ResidueMatrixCondition_M90018
import P.CoefficientNormEstimate_M19542
import P.DifferentialHeightDataMono_M70020
import P.PolynomialMatrixCriterion_M49751

set_option autoImplicit false
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace TorsionPoints_1.P.ExtendedDifferentialHypotheses
open Matrix
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system DifferentialHeightData)
open Fintype (card)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem local_parameter_eq_int_cast {α β R : Type} [Ring R] (a : Matrix α β ℤ) (i : α) (k : β) : local_parameter R a i k = (a i k : R) := rfl
theorem finite_span_pow_mul_and_finrank_le {α β : Type} {p : Matrix α κ ℤ} {q : Matrix κ β ℤ} {A B Y : ℕ} (hp : ∀ i j, |p i j| ≤ A) (hq : ∀ i j, |q i j| ≤ B) (hY : card κ ≤ Y) (i : α) (j : β) :
    |(p * q) i j| ≤ (Y * (A * B) : ℕ) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((A : ℤ) * B) fun k _ => ?_).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul (hp i k) (hq k j) (abs_nonneg _) (Int.natCast_nonneg _)
  · rw [Finset.card_univ, nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ hY
theorem abs_triple_matrix_mul_le {p : Matrix ι κ ℤ} {q : Matrix κ κ ℤ} {r : Matrix κ ι ℤ} {Y : ℕ} (hp : ∀ i j, |p i j| ≤ Y) (hq : ∀ i j, |q i j| ≤ Y) (hr : ∀ i j, |r i j| ≤ Y)
    (hY : card κ ≤ Y) (i j : ι) : |(p * q * r) i j| ≤ (Y ^ 5 : ℕ) := (finite_span_pow_mul_and_finrank_le (finite_span_pow_mul_and_finrank_le hp hq hY) hr hY i j).trans_eq (by push_cast; ring)

theorem integral_specialization_height_estimate (W : Submodule ℚ (Matrix ι ι ℚ)) {Y Z : ℕ} (h : W ≤ Submodule.span ℚ {x | x ∈ W ∧ ∃ z : Matrix ι ι ℤ, x = local_parameter ℚ z ∧ ∀ i j, |z i j| ≤ Y})
    (h1 : Y ≤ Z) (h2 : card ι * card ι * Y ≤ Z) : projective_point_field_condition Z {a | local_parameter ℚ a ∈ W} := fun a m => by
  obtain ⟨f, hf, sp, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ {x | x ∈ W ∧ ∃ z : Matrix ι ι ℤ, x = local_parameter ℚ z ∧ ∀ i j, |z i j| ≤ Y}
  have rk := (Submodule.span ℚ {x | x ∈ W ∧ ∃ z : Matrix ι ι ℤ, x = local_parameter ℚ z ∧ ∀ i j, |z i j| ≤ Y}).finrank_le
  rw [Module.finrank_matrix, Module.finrank_self, mul_one] at rk
  obtain ⟨q, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (sp.ge (h m))
  have witt_linear_map := fun i => (hf i).1
  choose z specialize_integer_variables exists_common_pullback_ring using fun i => (hf i).2
  have k : local_parameter ℚ (a - ∑ l, ⌊q l⌋ • z l) = ∑ l, Int.fract (q l) • f l := by
    ext i j
    have := congrFun (congrFun e i) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, specialize_integer_variables, local_parameter_eq_int_cast, smul_eq_mul, Matrix.sub_apply, Int.fract, sub_mul, Finset.sum_sub_distrib] at this ⊢
    push_cast
    rw [this]
  rw [← sub_add_cancel a (∑ l, ⌊q l⌋ • z l)]
  refine AddSubgroup.add_mem _ (AddSubgroup.subset_closure ?_) (AddSubgroup.sum_mem _ fun l _ => AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure ?_) _)
  swap
  · exact ⟨show local_parameter ℚ (z l) ∈ W from specialize_integer_variables l ▸ witt_linear_map l, fun i j => (exists_common_pullback_ring l i j).trans (Nat.cast_le.2 h1)⟩
  refine ⟨?_, fun i j => ?_⟩
  · show local_parameter ℚ _ ∈ W
    rw [k]
    exact W.sum_mem fun l _ => W.smul_mem _ (witt_linear_map l)
  have : |local_parameter ℚ (a - ∑ l, ⌊q l⌋ • z l) i j| ≤ Z := by
    rw [k, Matrix.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (Y : ℚ) fun l _ => ?_).trans ?_)
    · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, specialize_integer_variables, local_parameter_eq_int_cast, abs_of_nonneg (Int.fract_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (by exact_mod_cast exists_common_pullback_ring l i j)
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact_mod_cast (Nat.mul_le_mul_right Y rk).trans h2
  rw [local_parameter_eq_int_cast] at this
  exact_mod_cast this

theorem pull {j : Matrix ι ι ℝ} {j' : Matrix κ κ ℝ} {a : Matrix κ ι ℤ} {a' : Matrix ι κ ℤ} {δ : ℕ} {E : Matrix κ κ ℤ} (δ0 : 0 < δ) (e : a' * a = δ • 1)
    (c : local_parameter ℝ a * j = j' * local_parameter ℝ a) (h : PositiveTraceInvolution 1 (DerivationEmbeddingInvariance.theta_relations_of_matrix j') E) : PositiveTraceInvolution 1 (DerivationEmbeddingInvariance.theta_relations_of_matrix j) (aᵀ * E * a) := by
  obtain ⟨sec_103, ⟨sk, pd⟩, -⟩ := h
  have d : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ0.ne'
  have e' : local_parameter ℝ a' * local_parameter ℝ a = (δ : ℝ) • 1 := by
    rw [← local_parameter_mul, e]
    ext i k
    rw [local_parameter_eq_int_cast, Matrix.smul_apply, Matrix.smul_apply, one_apply, one_apply]
    split_ifs <;> simp
  refine ⟨smul_right_injective _ d ?_, ⟨?_, ?_⟩, fun s => by simp [DerivationEmbeddingInvariance.theta_relations_of_matrix]⟩
  · have : local_parameter ℝ a' * local_parameter ℝ a * (j * j) = local_parameter ℝ a' * local_parameter ℝ a * -1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ j, c, Matrix.mul_assoc j', c, ← Matrix.mul_assoc j', show j' * j' = -1 from sec_103]
      simp
    rw [e', Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at this
    exact this
  · simp only [transpose_mul, transpose_transpose, sk, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · have := pd.conjTranspose_mul_mul_same (B := local_parameter ℝ a) fun x y k => smul_right_injective _ d (by
      simpa only [mulVec_mulVec, e', smul_mulVec, one_mulVec] using congrArg (local_parameter ℝ a' *ᵥ ·) k)
    refine (congrArg PosDef ?_).mp this
    show _ * (j'ᵀ * local_parameter ℝ E) * _ = jᵀ * local_parameter ℝ (aᵀ * E * a)
    rw [local_parameter_mul, local_parameter_mul, conjTranspose_eq_transpose_of_trivial, show local_parameter ℝ aᵀ = (local_parameter ℝ a)ᵀ from rfl]
    simp only [← Matrix.mul_assoc, ← transpose_mul, c]

variable {h : ℕ} {τ : WittCoordinateLift h}
theorem coordinate_matrix_block_factorization (m : τ ∈ exi_130 h) : (-complex_of_rooted_direction_system τ)ᵀ * local_parameter ℝ (-J (Fin h) ℤ) = SiegelGeometry.finite_type_of_open_fiber_point τ := by
  have : local_parameter ℝ (J (Fin h) ℤ) = J (Fin h) ℝ := by ext (i | i) (k | k) <;> simp [J, one_apply, apply_ite]
  rw [local_parameter_neg, this, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  exact eq_neg_of_add_eq_zero_left ((SiegelGeometry.coefficient_norm_estimate h).1 τ m).2.1
theorem exists_bounded_integral_denominator (m : τ ∈ exi_130 h) : PositiveTraceInvolution 1 (DerivationEmbeddingInvariance.theta_relations_of_matrix (-complex_of_rooted_direction_system τ)) (-J (Fin h) ℤ) :=
  ⟨(neg_mul_neg (complex_of_rooted_direction_system τ) (complex_of_rooted_direction_system τ)).trans ((SiegelGeometry.coefficient_norm_estimate h).1 τ m).1, ⟨by rw [transpose_neg, J_transpose],
    (congrArg PosDef (coordinate_matrix_block_factorization m)).mpr ((SiegelGeometry.coefficient_norm_estimate h).1 τ m).2.2.1⟩, fun s => by simp [DerivationEmbeddingInvariance.theta_relations_of_matrix]⟩
theorem neg_valuation_orbit_eq_weighted_subobject : congruence_orbit_bound (-complex_of_rooted_direction_system τ) = SiegelGeometry.subobject_of_weighted_submodule τ := congrArg sInf (Set.ext fun 𝔥 => Submodule.neg_mem_iff (SiegelGeometry.derivation_residue_set 𝔥) (x := complex_of_rooted_direction_system τ))
theorem abs_neg_symplectic_entry_le (i k : power_series_order_ideal h) : |(-J (Fin h) ℤ) i k| ≤ 1 := by
  rcases i with i | i <;> rcases k with k | k <;> simp [J, one_apply] <;> split_ifs <;> simp
theorem translated_subobject_le (k R X : ℕ) : R ≤ exists_uniform_valuation_bound_of_is_algebraic k R X :=
  (PolynomialMatrix_4.le_expansion k R).trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left 2 X) _))
end TorsionPoints_1.P.ExtendedDifferentialHypotheses

open Matrix TorsionPoints_1.P.ExtendedDifferentialHypotheses Fintype in
theorem TorsionPoints_1.P.con_105 (red : TorsionPoints_1.valuation_reduction_principle) (proj_comp_smul_add : TorsionPoints_1.modular_matrix_condition_3) (analytic_bound_of_arithmetic_data : TorsionPoints_1.number_field_absolute_value_condition_17) (gen : TorsionPoints_1.product_locus_dimension_bound_1) (hpr : TorsionPoints_1.modular_matrix_condition_7) (num : TorsionPoints_1.finite_fiber_closure) : TorsionPoints_1.modular_matrix_hypothesis := by
  intro ι _ _ h R X τ j ⟨exi_138, sc⟩ ⟨a, b, bounded_aeval_int, eval_tensor_polynomial, exists_uniform_bound_of_bounded_displacement⟩ core
  obtain ⟨-, rR, hR⟩ := sc h le_rfl
  have m := core.1.1
  have c2 : card (SiegelGeometry.power_series_order_ideal h) = h + h := by simp
  have c1 : card ι ≤ card (SiegelGeometry.power_series_order_ideal h) := by
    rw [← rank_one (R := ℤ) (n := ι), ← bounded_aeval_int]
    exact (rank_mul_le_right b a).trans a.rank_le_card_height
  obtain ⟨γ, ⟨j₁, ρ₁⟩, E₁, w, g1, g2, ist_101, wt⟩ := red Unit ι (.theta_relations_of_matrix j) 1 ⟨_, pull one_pos (bounded_aeval_int.trans (one_smul _ _).symm) eval_tensor_polynomial (exists_bounded_integral_denominator m)⟩
  obtain rfl : ρ₁ = 1 := MonoidHom.ext fun _ => ρ₁.map_one
  replace g1 : local_parameter ℝ γ.1 * j₁ = j * local_parameter ℝ γ.1 := g1.1
  replace g2 : local_parameter ℝ γ⁻¹.1 * j = j₁ * local_parameter ℝ γ⁻¹.1 := g2.1
  have mixed_anticommute : γ⁻¹.1 * b * (a * γ.1) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc b, bounded_aeval_int, Matrix.one_mul, Units.inv_mul]
  have h_loc_14078 : local_parameter ℝ (a * γ.1) * j₁ = -SiegelGeometry.complex_of_rooted_direction_system τ * local_parameter ℝ (a * γ.1) := by rw [local_parameter_mul, Matrix.mul_assoc, g1, ← Matrix.mul_assoc, eval_tensor_polynomial, Matrix.mul_assoc]
  obtain ⟨N, hN, -, pr⟩ := (proj_comp_smul_add ι h R X τ j₁ exi_138 hR ⟨_, _, mixed_anticommute, h_loc_14078, by
    rw [local_parameter_mul, Matrix.mul_assoc, exists_uniform_bound_of_bounded_displacement, ← Matrix.mul_assoc, g2, Matrix.mul_assoc]⟩ m).2 core
  have tendsto_inv_pow_at_top_zero : (0 : ℝ) < SiegelGeometry.N.dist_le_of_rare_residue_error h := Nat.cast_pos.2 (SiegelGeometry.N.residue_error_bound_pos h)
  obtain ⟨c', block_matrix_complexity_bound, c0, determinant_product_equations_of_pos⟩ := SiegelGeometry.polynomial_matrix_criterion_2 h (1 / SiegelGeometry.N.dist_le_of_rare_residue_error h) (one_div_pos.2 tendsto_inv_pow_at_top_zero) R exi_138 (by omega) (by rw [one_div, inv_inv]; exact Nat.cast_le.2 rR)
  have pair_eq_code_of_equality : (0 : ℝ) < 1 / (card ι + 1).factorial := one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))
  have m0 := lt_min pair_eq_code_of_equality c0
  have det_102 := (determinant_product_equations_of_pos τ core.1).1
  rw [← coordinate_matrix_block_factorization m] at det_102
  have even_coordinate_form : (card ι + 1).factorial ≤ PolynomialMatrix_4.E 2 R :=
    PolynomialMatrix_4.up (PolynomialMatrix_4.valuation_comparison_of_relations exi_138 (PolynomialMatrix_4.Le.norm_group_error_le (PolynomialMatrix_4.Le.add (PolynomialMatrix_4.Le.measure_singleton_eq_zero (by omega)) PolynomialMatrix_4.Le.exists_exponential_counting_parameters)))
  have cont_diff_at_smul_fderiv_apply := analytic_bound_of_arithmetic_data Unit ι (SiegelGeometry.power_series_order_ideal h) (.theta_relations_of_matrix j₁) (.theta_relations_of_matrix (-SiegelGeometry.complex_of_rooted_direction_system τ)) (PolynomialMatrix_4.E 2 R) N _ 1 E₁ _ w _ ⊥ (exi_138.E 2) (PolynomialMatrix_4.exists_alg_hom_of_relations 2 (by omega)) m0 (by
      rcases min_choice (1 / ((card ι + 1).factorial : ℝ)) c' with e | e <;> rw [e]
      · rw [one_div, inv_inv]; exact Nat.cast_le.2 even_coordinate_form
      · exact block_matrix_complexity_bound) ist_101 (exists_bounded_integral_denominator m) ((SiegelGeometry.type_a_root_relations_1 ι ι _ _ _ pair_eq_code_of_equality wt).1 _ m0 (min_le_left _ _))
    ((SiegelGeometry.type_a_root_relations_1 _ ι _ _ _ c0 det_102).1 _ m0 (min_le_right _ _)) pr
  obtain ⟨a₁, u₁, δ, -, a₁', δ0, e₁, norm_sq_mul_pow_le_sum_of_squares⟩ := gen ι (SiegelGeometry.power_series_order_ideal h) R _ _ exi_138 (by omega) cont_diff_at_smul_fderiv_apply
    ⟨a * γ.1, ⟨h_loc_14078, fun s _ => by simp [DerivationEmbeddingInvariance.theta_relations_of_matrix]⟩, 1, one_pos, _, mixed_anticommute.trans (one_smul _ _).symm⟩
  have frame_residual : exists_uniform_valuation_bound_of_is_algebraic 1 R (exists_uniform_valuation_bound_of_is_algebraic 12 (PolynomialMatrix_4.E 2 R) N) ≤ exists_uniform_valuation_bound_of_is_algebraic 16 R X := num.1 1 15 16 R _ X exi_138 (by omega) (by omega) (by
    rw [exists_uniform_valuation_bound_of_is_algebraic, PolynomialMatrix_4.exp_iterate_add]
    exact num.1 14 4 15 R N X exi_138 (by omega) (by omega) hN)
  have mixed_anticommutator_eq_scaled_delta := translated_subobject_le 16 R X
  have y2 := (num.2.1 16 R X exi_138).1
  have h_le_4472 : exists_uniform_valuation_bound_of_is_algebraic 16 R X ^ 8 ≤ exists_uniform_valuation_bound_of_is_algebraic 17 R X := ((num.2.1 0 R _ exi_138).2.2 8 (le_trans (by norm_num) exi_138)).2.1.trans (num.1 1 16 17 R _ X exi_138 (by omega) (by omega) le_rfl)
  have distinguished_value_2 : exists_uniform_valuation_bound_of_is_algebraic 17 R X ^ card ι ≤ exists_uniform_valuation_bound_of_is_algebraic 24 R X := ((num.2.1 0 R _ exi_138).2.2 _ (by omega)).2.1.trans (num.1 1 17 24 R _ X exi_138 (by omega) (by omega) le_rfl)
  have h_loc_9460 : exists_uniform_valuation_bound_of_is_algebraic 17 R X ≤ exists_uniform_valuation_bound_of_is_algebraic 24 R X := num.1 17 0 24 R X X exi_138 (by omega) (by omega) (num.2.1 0 R X exi_138).1
  have evr_100 : ∀ i k, |a₁ i k| ≤ exists_uniform_valuation_bound_of_is_algebraic 16 R X := fun i k => (norm_sq_mul_pow_le_sum_of_squares i k).1.trans (Nat.cast_le.2 frame_residual)
  have blm_100 : ∀ i k, |a₁' i k| ≤ exists_uniform_valuation_bound_of_is_algebraic 16 R X := fun i k => (norm_sq_mul_pow_le_sum_of_squares k i).2.trans (Nat.cast_le.2 frame_residual)
  generalize exists_uniform_valuation_bound_of_is_algebraic 16 R X = Y at mixed_anticommutator_eq_scaled_delta y2 h_le_4472 evr_100 blm_100
  have AnalyticPolynomials_1 : 1 ≤ Y := le_trans (by norm_num) (le_trans exi_138 mixed_anticommutator_eq_scaled_delta)
  have weierstrass_coordinate_data : card (SiegelGeometry.power_series_order_ideal h) ≤ Y := by omega
  have log_growth_bound_1 : card ι ≤ Y := by omega
  have p : ∀ k ≤ 8, Y ^ k ≤ exists_uniform_valuation_bound_of_is_algebraic 17 R X := fun k l => (Nat.pow_le_pow_right AnalyticPolynomials_1 l).trans h_le_4472
  have relation_factorial_bound := abs_triple_matrix_mul_le (p := a₁ᵀ) (fun i k => evr_100 k i) (fun i k => (abs_neg_symplectic_entry_le i k).trans (Nat.one_le_cast.2 AnalyticPolynomials_1)) evr_100 weierstrass_coordinate_data
  refine ⟨γ, j₁, _, g1, (pull δ0 e₁ u₁.1 (exists_bounded_integral_denominator m)).2.1, integral_specialization_height_estimate (congruence_orbit_bound j₁).toSubmodule (Y := Y ^ 5) (fun y my => ?_) ((p 5 (by omega)).trans h_loc_9460) ?_,
    fun i k => (relation_factorial_bound i k).trans (Nat.cast_le.2 ((p 5 (by omega)).trans h_loc_9460)), (le_abs_self _).trans ((det_le (abv := AbsoluteValue.abs) relation_factorial_bound).trans ?_)⟩
  · have H := hpr ι (SiegelGeometry.power_series_order_ideal h) j₁ _ a₁ a₁' δ δ0 e₁ u₁.1
    obtain ⟨x, homogeneous_relation_matrix, rfl⟩ := (H y).1 my
    replace homogeneous_relation_matrix : x ∈ Submodule.span ℚ _ := core.2 ((neg_valuation_orbit_eq_weighted_subobject (τ := τ)).le homogeneous_relation_matrix)
    clear my
    induction homogeneous_relation_matrix using Submodule.span_induction with
    | mem x k =>
      obtain ⟨k, z, rfl, exists_common_pullback_ring⟩ := k
      refine Submodule.subset_span ⟨(H _).2 ⟨_, (neg_valuation_orbit_eq_weighted_subobject (τ := τ)).ge k, rfl⟩, a₁' * z * a₁, by rw [local_parameter_mul, local_parameter_mul]; rfl,
        abs_triple_matrix_mul_le blm_100 (fun i k => le_trans ?_ (Nat.cast_le.2 y2)) evr_100 weierstrass_coordinate_data⟩
      exact_mod_cast exists_common_pullback_ring i k
    | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
    | smul q x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul log_growth_bound_1 log_growth_bound_1)).trans (((show _ = Y ^ 7 by ring).trans_le (p 7 (by omega))).trans h_loc_9460)
  · rw [nsmul_eq_mul]
    have : (card ι).factorial * (Y ^ 5) ^ card ι ≤ exists_uniform_valuation_bound_of_is_algebraic 24 R X := by
      refine le_trans ?_ ((Nat.pow_le_pow_left (p 6 (by omega)) _).trans distinguished_value_2)
      rw [pow_succ' Y 5, mul_pow]
      exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left log_growth_bound_1 _))
    exact_mod_cast this
