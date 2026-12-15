import P.BlockMulJEqJMulInvParam_M23230
import P.WeightedIrreducibilityBounds_M55824
import P.ExistsMapOfAevalEqZeroIff_M05870

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.Q
open Matrix finite_scale_index ArithmeticMatrix ArithmeticMatrix.ProjectiveVarieties_1 AddSubgroup
def matrix_family_bound_1 (F : ℕ → ℕ) : Prop := affine_embedding_principle fun _ D μ₀ g r B 𝔲 e => ∀ R N, matrix_transform_bound e R → 0 < N → N ≤ R → ∃ e' : TaggedMatrixPreservation D μ₀ r B 𝔲, matrix_transform_bound e' (F R) ∧
  ∀ M Λ, differentiable_function_integral_estimate.Ari_100 9 g M → (F R).factorial ∣ M → e'.matrix_subgroup_level_condition M Λ → ∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j
namespace FiniteSpan
open SiegelGeometry (power_series_order_ideal upper_half_plane_relation GermExpressionBound exists_derivation_over_algebraic_extension)
open is_admissible_matrix (spe_100 low laurent_series_compatible)
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E Le)
variable {g r : ℕ}

section
variable {β : GermExpressionBound (g + r)} (p : laurent_series_compatible β)
include p
theorem reindexed_identity_column (j : Fin r) (a) : β.1 a (spe_100 g r (.inr (.inl j))) = (1 : upper_half_plane_relation (g + r) ℤ) a (spe_100 g r (.inr (.inl j))) := by
  have q := p j
  rw [low, mulVec_single_one] at q
  exact (congrFun q a).trans ((Pi.single_apply _ _ _).trans Matrix.one_apply.symm)
theorem reindex_last_block_entry (j : Fin r) (b) : β.1 (spe_100 g r (.inr (.inr j))) b = (1 : upper_half_plane_relation (g + r) ℤ) (spe_100 g r (.inr (.inr j))) b := by
  have q := congrArg (low ℤ g j ᵥ* ·) (SymplecticGroup.mem_iff'.1 β.2)
  have u : low ℤ g j ᵥ* J (Fin (g + r)) ℤ = -Pi.single (.inr (Fin.natAdd g j)) 1 := by
    rw [low, single_one_vecMul]
    ext (i | i) <;> simp [J, Matrix.one_apply, Pi.single_apply, eq_comm]
  simp only [← vecMul_vecMul, vecMul_transpose] at q
  rw [p j, u, neg_vecMul, neg_inj, single_one_vecMul] at q
  exact (congrFun q b).trans ((Pi.single_apply _ _ _).trans ((if_congr eq_comm rfl rfl).trans Matrix.one_apply.symm))
theorem symplectic_similitude_restriction {c : ℕ} (h : (c : ℚ) ≠ 0) {ε : ℤ} (o : Fin r → ε = 1) (u : ∀ i j, (c : ℤ) ∣ (is_admissible_matrix.algebraic_descent_of_valuation_tests β.1 - ε • (1 : upper_half_plane_relation g ℤ)) i j) :
    GeneratedFunctionAlgebra c (exists_alg_equiv_of_fixed_values (c : ℚ) (exists_derivation_over_algebraic_extension β.1) - (ε : ℚ) • (1 : upper_half_plane_relation (g + r) ℚ)) := fun a b => by
  rw [Matrix.sub_apply, weighted_conjugation_apply_1 h, Matrix.smul_apply, smul_eq_mul, exists_derivation_over_algebraic_extension, map_apply]
  have : (ε = 1 ∧ β.1 a b = (1 : upper_half_plane_relation (g + r) ℤ) a b) ∨ (∃ k : ℕ, ω g r a - ω g r b = (k + 1 : ℕ)) ∨
      ∃ i j, a = spe_100 g r (.inl i) ∧ b = spe_100 g r (.inl j) := by
    obtain ⟨a | a | a, rfl⟩ := (spe_100 g r).surjective a <;> obtain ⟨b | b | b, rfl⟩ := (spe_100 g r).surjective b
    exacts [.inr (.inr ⟨a, b, rfl, rfl⟩), .inl ⟨o b, reindexed_identity_column p b _⟩, .inr (.inl ⟨0, by rw [omega_inl, weight_inr_inr]; rfl⟩),
      .inr (.inl ⟨0, by rw [weight_middle_variable, omega_inl]; rfl⟩), .inl ⟨o b, reindexed_identity_column p b _⟩, .inr (.inl ⟨1, by rw [weight_middle_variable, weight_inr_inr]; rfl⟩),
      .inl ⟨o a, reindex_last_block_entry p a _⟩, .inl ⟨o a, reindex_last_block_entry p a _⟩, .inl ⟨o a, reindex_last_block_entry p a _⟩]
  obtain ⟨e, q⟩ | ⟨k, q⟩ | ⟨i, j, rfl, rfl⟩ := this
  · rw [e, q]
    by_cases i : a = b
    · subst i
      rw [sub_self, zpow_zero, one_apply_eq, one_apply_eq, Int.cast_one, sub_self]
      exact zero_mem _
    · rw [one_apply_ne i, one_apply_ne i, Int.cast_zero, mul_zero, mul_zero, sub_self]
      exact zero_mem _
  · rw [q, zpow_natCast, one_apply_ne fun i => by rw [i, sub_self] at q; omega]
    exact ⟨c ^ k * β.1 a b, by simp only [zsmul_eq_mul]; push_cast; ring⟩
  · obtain ⟨k, q⟩ := u i j
    have f : ∀ i, Sum.map (Fin.castAdd r) (Fin.castAdd r) i = spe_100 g r (.inl i) := by rintro (i | i) <;> rfl
    rw [Matrix.sub_apply, is_admissible_matrix.algebraic_descent_of_valuation_tests, submatrix_apply, f, f, Matrix.smul_apply, smul_eq_mul] at q
    refine ⟨k, ?_⟩
    rw [omega_inl, omega_inl, sub_eq_iff_eq_add.1 q]
    by_cases e : i = j <;> simp [Matrix.one_apply, e, mul_comm]
end
theorem den {b : ℕ} {q : ℚ} (h : PolynomialMethods.HeightAxioms b q) : q ∈ zmultiples (b.factorial : ℚ)⁻¹ := by
  obtain ⟨k, e⟩ := Nat.dvd_factorial q.den_pos h.2
  have : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (e ▸ b.factorial_ne_zero))
  refine ⟨q.num * k, ?_⟩
  simp only [zsmul_eq_mul, e]
  push_cast
  rw [← Rat.mul_den_eq_num]
  field_simp
theorem exists_homogenization {b : ℕ} {q : ℚ} (h : PolynomialMethods.HeightAxioms b q) (a) : PolynomialMethods.HeightAxioms b (q ^ ω g r a) := by
  obtain ⟨a | a | a, rfl⟩ := (spe_100 g r).surjective a
  · rw [omega_inl, zpow_zero]
    exact PolynomialMethods.B.log_height_monomials_le_1 (B := 1) ⟨by simp, by simp⟩ (q.den_pos.trans_le h.2)
  · rwa [weight_middle_variable, zpow_one]
  · rw [weight_inr_inr, _root_.zpow_neg_one]
    exact PolynomialMethods.B.FieldMatrixSubspaces.height_axioms_inv h

variable {n : ℕ} {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (e : TaggedMatrixPreservation D μ₀ r B 𝔲)
def Φ : Matrix (power_series_order_ideal (g + r) × power_series_order_ideal (g + r) ⊕ Fin B.D.n) (Fin n) ℚ := fromRows (of fun p k => e.ρ (Pi.single k 1) p.1 p.2) e.α
theorem normalized_coordinate_ratio (X : transform_compatible n ℚ) (k a b) : (Φ e * X) (.inl (a, b)) k = e.ρ (X *ᵥ Pi.single k 1) a b := by
  rw [mulVec_single_one, pi_eq_sum_univ' (X.col k), map_sum, Matrix.sum_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact mul_comm _ _
theorem linear_independent_algebraic_base_change {C : Matrix (Fin n) (power_series_order_ideal (g + r) × power_series_order_ideal (g + r) ⊕ Fin B.D.n) ℚ} (h : Φ e * C * Φ e = Φ e) : C * Φ e = 1 := by
  rw [Matrix.mul_assoc] at h
  replace h := h.trans (Matrix.mul_one _).symm
  ext i k
  have := ProjectiveVarieties_1.inj e (x := (C * Φ e) *ᵥ Pi.single k 1) (y := (1 : transform_compatible n ℚ) *ᵥ Pi.single k 1) (Matrix.ext fun a b => by rw [← normalized_coordinate_ratio, ← normalized_coordinate_ratio, h]) (by
    rw [mulVec_mulVec, mulVec_mulVec, show e.α * (C * Φ e) = e.α * (1 : transform_compatible n ℚ) from Matrix.ext fun a => congrFun (congrFun h (.inr a))])
  rw [mulVec_single_one, mulVec_single_one] at this
  exact congrFun this i
theorem exists_quartic_duplication_matrix {c d : ℚ} {G : transform_compatible n ℚ} {β : upper_half_plane_relation (g + r) ℚ} {δ : transform_compatible B.D.n ℚ} {ε : ℤ} (s : GeneratedFunctionAlgebra d (Φ e)) (i : GeneratedFunctionAlgebra 1 G) (u : (ε : ℚ) * ε = 1)
    (y : GeneratedFunctionAlgebra c (β - (ε : ℚ) • (1 : upper_half_plane_relation (g + r) ℚ)))
    (z : GeneratedFunctionAlgebra c (δ - 1)) (h : ProjectiveVarieties_1.Bou_100 e β δ G) : GeneratedFunctionAlgebra (c * d) (Φ e * (G - 1)) := by
  rintro (⟨a, b⟩ | a) k
  · have v : ∀ X : transform_compatible n ℚ, GeneratedFunctionAlgebra 1 X → GeneratedFunctionAlgebra d (e.ρ (X *ᵥ Pi.single k 1)) := fun X x a b => by rw [← normalized_coordinate_ratio]; exact s.bifiltration_and_deriv_compatibility_of_over x _ _
    have := zsmul_mem ((y.mul (v 1 exists_bounded_weight_map)).fg_adjoin_and_is_transcendence_basis (((v G i).mul y).mono 1 (by rw [Int.cast_one,       one_mul, mul_comm])) a b) ε
    rw [one_mulVec, sub_mul, mul_sub, h.2, sub_sub_sub_cancel_left, mul_smul_comm, smul_mul_assoc,       mul_one, one_mul, ← smul_sub,
      Matrix.smul_apply, zsmul_eq_mul, smul_eq_mul, ← mul_assoc, u, one_mul] at this
    rwa [normalized_coordinate_ratio, sub_mulVec, one_mulVec, map_sub]
  · have := z.mul (show GeneratedFunctionAlgebra d e.α from fun a => s (.inr a)) a k
    rwa [show (δ - 1) * e.α = e.α * (G - 1) by rw [Matrix.sub_mul, Matrix.mul_sub, h.1, Matrix.one_mul, Matrix.mul_one]] at this

theorem simultaneous_growth_bounds (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (arithmetic_valuation_condition_holds : PolynomialMethods.K.arithmetic_valuation_condition) (go : is_admissible_matrix.arithmetic_level_condition 9) (F : ℕ → ℕ) (f : PolynomialMethods.GradedFractionGenerators F) : matrix_family_bound_1 F := by
  intro n D μ₀ _ g r B 𝔲 e R N s is_compatible_lie_extension analytic_function_subring
  obtain ⟨⟨nR, -⟩, directional_data_of_sequence, ⟨⟨b, ⟨h_arg_14474, -⟩, -⟩, -⟩, sα, h_loc_11158, -⟩ := id s
  have l : E 4 (E 1 R) ≤ F R := (PolynomialMatrix_4.exp_iterate_add 4 1 R).trans_le (special_linear_of_iterate (m := 0) f b le_rfl)
  replace b : ContainsSpecialLinear_1 R := b
  have definable_vector_combination := Fact.mk (b.E 1)
  have : ProjectiveVarieties_1.N.ConvexCoordinateChart (E 1 R) (Fin n) := ⟨(Fintype.card_fin n).trans_le (nR.trans (PolynomialMatrix_4.le_expansion 1 R))⟩
  have : ProjectiveVarieties_1.N.ConvexCoordinateChart (E 1 R) (power_series_order_ideal (g + r) × power_series_order_ideal (g + r) ⊕ Fin B.D.n) := ⟨by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact PolynomialMatrix_4.valuation_comparison_of_relations b (.add (.mul (.add (.measure_singleton_eq_zero directional_data_of_sequence) (.measure_singleton_eq_zero directional_data_of_sequence)) (.add (.measure_singleton_eq_zero directional_data_of_sequence) (.measure_singleton_eq_zero directional_data_of_sequence))) (.measure_singleton_eq_zero h_arg_14474))⟩
  have h_loc_9510 : ∀ ν, ProjectiveVarieties_1.N.PolynomialExpressionBound ν (E 1 R) (Φ e) := fun ν => .exists_complementary_rank_minor (fun p k => ModularPolynomial.polynomial_bound_of_iterated_ideal arithmetic_valuation_condition_holds (h_loc_11158 k) ν p.1 p.2) (ModularPolynomial.polynomial_bound_of_iterated_ideal arithmetic_valuation_condition_holds sα ν)
  obtain ⟨C, hC, period_series_value⟩ := (h_loc_9510 0).exists_column_submatrix_factorization
  have hd : (E 1 (E 1 R)).factorial ≤ E 2 (E 1 R) := PolynomialMatrix_4.con_101 definable_vector_combination.1 (Le.norm_group_error_le (.measure_singleton_eq_zero le_rfl))
  have d0 := (E 1 (E 1 R)).factorial_pos
  have h_mem_1951 : GeneratedFunctionAlgebra ((E 1 (E 1 R)).factorial : ℚ)⁻¹ (Φ e) := fun p k => den (h_loc_9510 1 p k)
  have iC : GeneratedFunctionAlgebra ((E 1 (E 1 R)).factorial : ℚ)⁻¹ C := fun p k => den (period_series_value p k)
  generalize (E 1 (E 1 R)).factorial = d at hd d0 h_mem_1951 iC
  have hc : N * d * d ≤ E 3 (E 1 R) := PolynomialMatrix_4.con_101 definable_vector_combination.1 (.mul (.mul (.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations 2 (analytic_function_subring.trans (PolynomialMatrix_4.le_expansion 1 R)))) (.measure_singleton_eq_zero hd)) (.measure_singleton_eq_zero hd))
  have c0 : 0 < N * d * d := by positivity
  have ce : (d : ℚ)⁻¹ * ((N * d * d : ℕ) * (d : ℚ)⁻¹) = N := by
    have : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
    push_cast
    field_simp
  generalize N * d * d = c at hc c0 ce
  have h : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
  have h' := inv_ne_zero h
  have t : PolynomialMethods.HeightAxioms c (c : ℚ)⁻¹ := PolynomialMethods.B.FieldMatrixSubspaces.height_axioms_inv ⟨by simp, (Rat.den_natCast c).trans_le c0⟩
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, -, dominates_ackermann_of_graded_generators⟩ := ArithmeticAlgebra.E.matrix_transform_bound_mono s (lt_growth_function f R).le
  refine ⟨exists_polynomial_of_unit_derivative e h' (by rw [inv_inv]; exact Rat.den_natCast c), ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, fun k p q => ?_, dominates_ackermann_of_graded_generators⟩, fun M Λ lv exists_monic_division_degree_bound G γ m i j => ?_⟩
  · have := PolynomialMethods.B.log_height_monomials_le_1 (PolynomialMethods.B.height_axioms_mul (PolynomialMethods.B.height_axioms_mul (exists_homogenization t p) (ModularPolynomial.polynomial_bound_of_iterated_ideal arithmetic_valuation_condition_holds (h_loc_11158 k) 3 p q)) (exists_homogenization (PolynomialMethods.B.FieldMatrixSubspaces.height_axioms_inv t) q))
      ((PolynomialMatrix_4.con_101 definable_vector_combination.1 (.mul (.mul (.measure_singleton_eq_zero hc) (.measure_singleton_eq_zero le_rfl)) (.measure_singleton_eq_zero hc))).trans l)
    change PolynomialMethods.is_dependent_over_set _ (exists_alg_equiv_of_fixed_values (c : ℚ)⁻¹ (e.ρ (Pi.single k 1)) p q)
    rw [lie_target_unique, transfer_derivation_bounds, transfer_derivation_bounds, mul_diagonal, diagonal_mul]
    exact ArithmeticAlgebra.E.exists_bounded_annihilator_rat this.1 this.2
  · obtain ⟨β, generator_lattice_pairs, δ, mδ, r1, r2⟩ := G.2.1 γ m
    obtain ⟨κ, 𝒯, differential_height_operator_expansion⟩ := go g M lv
    have combine_algebra_blocks := a.b.adm_100 g r M κ 𝒯 differential_height_operator_expansion
    have scaled_observable_family : (c : ℤ) ∣ M := Int.natCast_dvd_natCast.2 ((Nat.dvd_factorial c0 ((hc.trans (PolynomialMatrix_4.exp_bound_mono (by omega) _)).trans l)).trans exists_monic_division_degree_bound)
    have c2 : (c : ℤ) ∣ (2 * M : ℕ) := scaled_observable_family.trans (Int.natCast_dvd_natCast.2 (dvd_mul_left M 2))
    obtain ⟨ε, u, o, w⟩ : ∃ ε : ℤ, (ε : ℚ) * ε = 1 ∧ (Fin r → ε = 1) ∧ ∀ i j, (c : ℤ) ∣ (is_admissible_matrix.algebraic_descent_of_valuation_tests β.1 - ε • (1 : upper_half_plane_relation g ℤ)) i j := by
      obtain w | ⟨tendsto_inv_pow_at_top_zero, w⟩ := (combine_algebra_blocks.symplectic_phase_eq β generator_lattice_pairs).1
      · exact ⟨1, by simp, fun _ => rfl, fun i j => by rw [one_smul]; exact c2.trans (w i j)⟩
      · exact ⟨-1, by simp, fun j => absurd j.2 (by omega), fun i j => by rw [neg_one_smul]; exact c2.trans (w i j)⟩
    obtain ⟨k, q⟩ := iC.mul (exists_quartic_duplication_matrix e h_mem_1951 (generated_algebra_of_integral γ.1) u (symplectic_similitude_restriction ((combine_algebra_blocks.mem β).1 generator_lattice_pairs).1 h o w)
      (rational_congruence_of_entrywise_dvd fun i j => scaled_observable_family.trans ((((x.lv B.D M).1 δ).1 mδ).2 i j)) ⟨r1, fun y => by
        have : exists_alg_equiv_of_fixed_values (c : ℚ)⁻¹⁻¹ (exists_alg_equiv_of_fixed_values (c : ℚ)⁻¹ (e.ρ (γ.1.map Int.cast *ᵥ y)) * exists_derivation_over_algebraic_extension β.1) =
            exists_alg_equiv_of_fixed_values (c : ℚ)⁻¹⁻¹ (exists_derivation_over_algebraic_extension β.1 * exists_alg_equiv_of_fixed_values (c : ℚ)⁻¹ (e.ρ y)) := congrArg _ (r2 y)
        rwa [local_matrix_data_mul_1 (inv_ne_zero h'), local_matrix_data_mul_1 (inv_ne_zero h'), subspace_image_inverse h', subspace_image_inverse h', inv_inv] at this⟩) i j
    rw [← Matrix.mul_assoc, linear_independent_algebraic_base_change e hC, Matrix.one_mul, ce] at q
    refine ⟨k, Int.cast_injective (α := ℚ) ?_⟩
    simp only [zsmul_eq_mul, Matrix.sub_apply, map_apply, Matrix.one_apply] at q ⊢
    push_cast
    rw [← q, mul_comm]
end FiniteSpan
end ArithmeticAlgebra.Q
