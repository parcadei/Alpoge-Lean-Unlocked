import P.NumberFieldCoordinateConditions_M63426

set_option autoImplicit false
noncomputable section
namespace estimate_le_of_index_le.PolynomialExpansion_7
open MvPolynomial
def sum_109 (φ : OrthogonalTripotentDecomposition) : OrthogonalTripotentDecomposition := .exists_polynomial_lift_with_support id (fun _ i => 2 * i + 1) .id (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .snd)).to₂ φ
theorem saturated_reindex_iff (K : Type) [Field K] (φ : OrthogonalTripotentDecomposition) (n : ℕ) (e e' : ℕ → K) : (sum_109 φ).IsSaturated_1 K n (rel_index_eq_map_mul_ker e e') ↔ φ.IsSaturated_1 K n e' := by
  show φ.IsSaturated_1 K n (fun i => rel_index_eq_map_mul_ker e e' (2 * i + 1)) ↔ _
  rw [show (fun i => rel_index_eq_map_mul_ker e e' (2 * i + 1)) = e' from _root_.funext fun i => by rw [rel_index_eq_map_mul_ker, if_neg (by omega), show (2 * i + 1) / 2 = i by omega]]
def norm_sq_mul_pow_le_sum_of_squares (φ : OrthogonalTripotentDecomposition) : OrthogonalTripotentDecomposition := .not (.ex (sum_109 (.all (.not φ))))
theorem saturation_iff_forall_exists (K : Type) [Field K] (φ : OrthogonalTripotentDecomposition) (k W : ℕ) (e : ℕ → K) : (norm_sq_mul_pow_le_sum_of_squares φ).IsSaturated_1 K (Nat.pair k W) e ↔ ∀ e', ∃ w < W, φ.IsSaturated_1 K (Nat.pair k w) e' := by
  show (¬ ∃ e', (sum_109 (.all (.not φ))).IsSaturated_1 K _ (rel_index_eq_map_mul_ker e e')) ↔ _
  simp only [saturated_reindex_iff]
  simp [OrthogonalTripotentDecomposition.IsSaturated_1]
theorem saturated_iff_complex (matrix_intertwines_complexification : polynomial_saturation_criterion_1) (φ : OrthogonalTripotentDecomposition) (n : ℕ) (K : Type) [Field K] [IsAlgClosed K] [CharZero K] : φ.IsSaturated_1 K n 0 ↔ φ.IsSaturated_1 ℂ n 0 := by
  obtain ⟨T, h⟩ := matrix_intertwines_complexification φ n
  simp only [h K, h ℂ, aeval_zero, eq_intCast, ne_eq, Int.cast_eq_zero]
theorem power_and_exponent_le (j : ℕ) : sum_sq_norm_inner_matrix_mul_vec_eq (RecursiveComplexity.eventually_zero_of_wronskian_eq_zero HasComplexityBound) j = j := (Nat.succ_iterate 0 j).trans (zero_add j)

theorem complex_polynomial_estimate_1 : polynomial_relation_hypothesis_13 := by
  rintro computability_principle_3 matrix_intertwines_complexification exists_finite_valuation_cover_2 rep exists_bounded_conjugate_fields abs P ⟨φ, hφ⟩ tot
  have : ∀ s, Nonempty (HasComplexityBound s) := fun s => by cases s <;> infer_instance
  let reduction_of_canonical_height_hypotheses : ℕ → ℕ → Prop := fun k B => ∀ W < B, ¬ (norm_sq_mul_pow_le_sum_of_squares φ).IsSaturated_1 ℂ (Nat.pair k W) 0
  have mem_103 := RecursiveComplexity.IsTerm.hd (HasComplexityBound := HasComplexityBound) [.n, .n] .n
  have span_pow_le_derivation_filtration := (RecursiveComplexity.IsTerm.hd (HasComplexityBound := HasComplexityBound) [.n] .n).tendsto_coeff_sum_smul .n
  have exists_nonarchimedean_product_approximation := ((RecursiveComplexity.IsTerm.hd (HasComplexityBound := HasComplexityBound) [] .n).tendsto_coeff_sum_smul .n).tendsto_coeff_sum_smul .n
  have F := ((RecursiveComplexity.DefinableFormula.partial_derivative_relations reduction_of_canonical_height_hypotheses exists_nonarchimedean_product_approximation span_pow_le_derivation_filtration).and ((RecursiveComplexity.DefinableFormula.partial_derivative_relations (· < ·) mem_103 span_pow_le_derivation_filtration).and (RecursiveComplexity.DefinableFormula.partial_derivative_relations ((norm_sq_mul_pow_le_sum_of_squares φ).IsSaturated_1 ℂ) (RecursiveComplexity.IsTerm.ap (c := .n) Nat.pair exists_nonarchimedean_product_approximation mem_103) (RecursiveComplexity.IsTerm.matrix_reduction_of_auxiliary_bounds _ .e 0)))).not.all.all.all
  have E : RecursiveComplexity.IntegralMatrixHypotheses fun M : PadicComplexRealization => ∀ x B W, ¬ (M.partial_derivative_relations (a := .n) (b := .n) reduction_of_canonical_height_hypotheses x B ∧ M.partial_derivative_relations (a := .n) (b := .n) (· < ·) W B ∧
      M.partial_derivative_relations (a := .n) (b := .e) ((norm_sq_mul_pow_le_sum_of_squares φ).IsSaturated_1 ℂ) (M.ap (a := .n) (b := .n) (c := .n) Nat.pair x W) (M.matrix_reduction_of_auxiliary_bounds (a := .e) 0)) := ⟨_, F, fun x B W h => h.1 W h.2.1 h.2.2, fun _ h => h⟩
  obtain ⟨G, g, hG⟩ := computability_principle_3 model_pair_subobject HasComplexityBound .n (0 : ℕ) (fun a _ : ℕ => a + 1) (· < ·) reduction_of_canonical_height_hypotheses (((E.eve_100 (rep.1 _ Primrec₂.natPair)).eve_100 (exists_bounded_conjugate_fields.eve_100 (abs (norm_sq_mul_pow_le_sum_of_squares φ)))).mono (by
    rintro M ⟨⟨a, b⟩, ⟨⟨K, lie_representation_subquotient, c1, c2⟩, -⟩, d⟩ k B h u
    obtain ⟨W, hW⟩ := exists_finite_valuation_cover_2 (sum_109 φ) (Nat.pair k) 0 fun e => (tot k e).imp fun w v => (saturated_reindex_iff ℂ φ _ 0 e).2 ((hφ (k, w) e).1 v)
    refine a (sum_sq_norm_inner_matrix_mul_vec_eq M k) B (sum_sq_norm_inner_matrix_mul_vec_eq M (W + 1)) ⟨u, h _, ?_⟩
    rw [b, d K lie_representation_subquotient, saturation_iff_forall_exists, ← saturation_iff_forall_exists _ φ k _ 0, saturated_iff_complex matrix_intertwines_complexification, saturation_iff_forall_exists]
    exact fun e => (hW e).imp fun w v => ⟨Nat.lt_succ_of_le v.1, (saturated_reindex_iff ℂ φ _ 0 e).1 v.2⟩))
  refine ⟨G, g, fun k e => by_contra fun n => hG k (G k + 1) (fun j h => (congrArg (fun x : ℕ => x < G k + 1) (power_and_exponent_le j)).mpr (Nat.lt_succ_of_le h)) ((congrArg (reduction_of_canonical_height_hypotheses · (G k + 1)) (power_and_exponent_le k)).mpr fun W h v => n ?_)⟩
  obtain ⟨w, tez_100, twm_100⟩ := (saturation_iff_forall_exists ℂ φ k W 0).1 v e
  exact ⟨w, by omega, (hφ (k, w) e).2 twm_100⟩
end estimate_le_of_index_le.PolynomialExpansion_7
