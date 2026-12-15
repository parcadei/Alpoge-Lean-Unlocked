import P.PolynomialEliminationCondition_M33731
import P.StageBoundMono_M44305
import P.TendstoOfFlatValuationTransfer_M92134
import P.ExistsUniformIntegralSpanBound_M83926
import P.AbsoluteValueComparisonOfExtensionTest_M86979
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.T
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.fib_100.BoundedMatrixComparison finite_scale_index.fib_100.coordinate_neighborhood is_admissible_matrix.LT.ComplexMatrices PeriodDomainRepresentation
open SiegelGeometry (upper_half_plane_relation power_series_order_ideal)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] PolynomialMethods.A

open Polynomial in
theorem exists_int_eq_coordinate {R : ℕ} {c : ℤ} (h : PolynomialMethods.is_dependent_over_set R (c : ℚ)) : |c| ≤ R := by
  obtain ⟨P, p0, -, b, e⟩ := h
  rcases eq_or_ne c 0 with rfl | c0
  · simp
  obtain ⟨Q, q, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P p0 0
  generalize rootMultiplicity 0 P = k at q
  rw [map_zero, sub_zero] at q n
  replace e : P.eval c = 0 := Int.cast_injective (α := ℚ) ((aeval_algebraMap_apply_eq_algebraMap_eval c P).symm.trans (e.trans Int.cast_zero.symm))
  rw [q, eval_mul, eval_pow, eval_X, mul_eq_zero_iff_left (pow_ne_zero k c0)] at e
  have := b (0 + k)
  rw [q, coeff_X_pow_mul] at this
  exact (Int.le_of_dvd (abs_pos.2 (mt X_dvd_iff.2 n)) ((abs_dvd _ _).2 ((dvd_abs _ _).2 (IsRoot.dvd_coeff_zero e)))).trans this
theorem homogeneous_bound_of_uniqueness {μ : Type} [Fintype μ] {n X : ℕ} {M : Matrix μ (Fin n) ℤ} (inj : ∀ s, M *ᵥ s = 0 → s = 0) {s : Fin n → ℤ}
    (hM : ∀ i j, |M i j| ≤ X) (ht : ∀ i, |(M *ᵥ s) i| ≤ X) (j) : |s j| ≤ (n.factorial * (Fintype.card μ * (X * X)) ^ n : ℕ) := by
  have d : (Mᵀ * M).det ≠ 0 := fun z => by
    obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 z
    refine v0 (inj v (dotProduct_self_eq_zero.1 ?_))
    have := congrArg (v ⬝ᵥ ·) e
    simp only [dotProduct_zero] at this
    rwa [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at this
  have b (f t : μ → ℤ) (p : ∀ i, |f i| ≤ X) (q : ∀ i, |t i| ≤ X) : |∑ i, f i * t i| ≤ (Fintype.card μ * (X * X) : ℕ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((X : ℤ) * X) fun i _ => (abs_mul _ _).trans_le
      (mul_le_mul (p i) (q i) (abs_nonneg _) (Int.natCast_nonneg _))).trans_eq (by simp))
  have a := det_le (A := (Mᵀ * M).updateCol j ((Mᵀ * M) *ᵥ s)) (abv := AbsoluteValue.abs)
    (x := ((Fintype.card μ * (X * X) : ℕ) : ℤ)) fun i k => by
      rw [updateCol_apply, ← mulVec_mulVec]
      split_ifs
      exacts [b _ _ (hM · i) ht, b _ _ (hM · i) (hM · k)]
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Fintype.card_fin,
    AbsoluteValue.abs_apply, Pi.smul_apply, smul_eq_mul, abs_mul, nsmul_eq_mul] at a
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d)).trans (a.trans_eq (by push_cast; rfl))
theorem forall_combined_family_iff {α : Type} {n n' m : ℕ} {e : Fin n ⊕ Fin n' ≃ Fin m} {x : Fin n → α} {x' : Fin n' → α} (P : α → Prop) :
    (∀ i, P (bound_succ_of_transfer e x x' i)) ↔ (∀ i, P (x i)) ∧ ∀ i, P (x' i) :=
  ⟨fun h => ⟨fun i => by simpa [bound_succ_of_transfer] using h (e (.inl i)), fun i => by simpa [bound_succ_of_transfer] using h (e (.inr i))⟩, fun h i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i
    exacts [by simpa [bound_succ_of_transfer] using h.1 i, by simpa [bound_succ_of_transfer] using h.2 i]⟩
theorem int_linear_combination_apply {g n : ℕ} (b : Fin n → upper_half_plane_relation g ℤ) (a : complex_coordinate_condition n ℤ) (p q) : commute_or_bounded_common_multiple ℤ b a p q = ∑ i, a i * b i p q := by
  rw [fixed_pair_count, Matrix.sum_apply]; rfl
theorem abs_basis_entry_le {g R : ℕ} {B : PeriodDomainRepresentation g} {b : Fin B.LieDirectSumDecomposition.n → upper_half_plane_relation g ℤ} (s : ArithmeticAlgebra.valuative_approximation B R) (ρ : B.ρ = commute_or_bounded_common_multiple ℚ b) (i p q) : |b i p q| ≤ R := by
  have := s.2.2.2 i p q
  rw [ρ, linear_combination_single_one] at this
  exact exists_int_eq_coordinate this

variable {g : ℕ} {B B' : PeriodDomainRepresentation g} {B₂ : PeriodDomainRepresentation (g + g)} {E₂ : IsHypersurfacePresentation} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n}
  {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n} {b : Fin B.LieDirectSumDecomposition.n → upper_half_plane_relation g ℤ} {b' : Fin B'.LieDirectSumDecomposition.n → upper_half_plane_relation g ℤ} {b₂ : Fin B₂.LieDirectSumDecomposition.n → upper_half_plane_relation (g + g) ℤ}
  {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ} (h : SeparatingLevelCoordinates e e₂ b b' b₂ Λ)
include h
theorem SeparatingLevelCoordinates.hom_100 {R : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 R) (hg : g ≤ R) (n1 : B.LieDirectSumDecomposition.n ≤ R) (power_growth_estimate_of_le_pow : B'.LieDirectSumDecomposition.n ≤ R) (polynomial_bound_by_sixth_power : B₂.LieDirectSumDecomposition.n ≤ R) (s1 : ∀ i p q, |b i p q| ≤ R)
    (s2 : ∀ i p q, |b' i p q| ≤ R) (mul_vec_eq_zero_of_det_ne_zero : ∀ i p q, |b₂ i p q| ≤ R) (i k) : |Λ i k| ≤ PolynomialMethods.A 9 R := by
  obtain ⟨a, d, a', d', w⟩ := exists_theta_mem_mul_with_smul_identity (e₂ := e₂) (Pi.single k (1 : ℤ))
  have o : ∀ j, |(Pi.single k 1 : complex_coordinate_condition E₂.n ℤ) j| ≤ (1 : ℕ) := fun j => by rw [Pi.single_apply]; split_ifs <;> simp
  obtain ⟨s, u, v⟩ := h.ex ℤ a d a' d'
  rw [← w] at u
  rw [w, forall_combined_family_iff (|·| ≤ ((1 : ℕ) : ℤ)), forall_combined_family_iff (|·| ≤ ((1 : ℕ) : ℤ)), forall_combined_family_iff (|·| ≤ ((1 : ℕ) : ℤ))] at o
  have : R ≤ R := le_rfl
  have r1 : ((1 : ℕ) : ℤ) ≤ PolynomialMethods.A 9 R := Int.ofNat_le.2 (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide))
  have m (t : complex_coordinate_condition B₂.LieDirectSumDecomposition.n ℤ) (p : power_series_order_ideal (g + g) × power_series_order_ideal (g + g)) : (of (fun (p : power_series_order_ideal (g + g) × power_series_order_ideal (g + g)) j => b₂ j p.1 p.2) *ᵥ t) p =
      commute_or_bounded_common_multiple ℤ b₂ t p.1 p.2 := (Finset.sum_congr rfl fun j _ => mul_comm (b₂ j p.1 p.2) (t j)).trans (int_linear_combination_apply b₂ t p.1 p.2).symm
  rw [show Λ i k = bound_succ_of_transfer B₂.e s (bound_succ_of_transfer e d d') i by rw [← u]; simp]
  refine (forall_combined_family_iff (|·| ≤ (PolynomialMethods.A 9 R : ℤ))).2 ⟨fun j => (homogeneous_bound_of_uniqueness (X := R * (1 * R))
    (M := of fun (p : power_series_order_ideal (g + g) × power_series_order_ideal (g + g)) j => b₂ j p.1 p.2) (fun t z => h.m₂.inj ((Matrix.ext fun p q =>
      (m t (p, q)).symm.trans (congrFun z _)).trans (map_zero _).symm)) (fun p j => (mul_vec_eq_zero_of_det_ne_zero ..).trans (Int.ofNat_le.2 ?_))
      (fun p => ?_) j).trans (Int.ofNat_le.2 ?_),
    (forall_combined_family_iff (|·| ≤ (PolynomialMethods.A 9 R : ℤ))).2 ⟨fun j => (o.1.2 j).trans r1, fun j => (o.2.2 j).trans r1⟩⟩ i
  · rw [one_mul]; exact Nat.le_mul_self R
  · rw [m, v, block_diagonal_compatibility, reindex_apply, submatrix_apply]
    rcases (is_admissible_matrix.spe_100 g g).symm p.1 with x | x <;> rcases (is_admissible_matrix.spe_100 g g).symm p.2 with y | y
    · exact (congrArg abs (int_linear_combination_apply b a x y)).trans_le ((bounded_integral_flat_relation.norm_sq_mul_pow_le_sum_of_squares o.1.1 (s1 · x y)).trans (Int.ofNat_le.2 (Nat.mul_le_mul_right _ n1)))
    · exact Int.natCast_nonneg _
    · exact Int.natCast_nonneg _
    · exact (congrArg abs (int_linear_combination_apply b' a' x y)).trans_le ((bounded_integral_flat_relation.norm_sq_mul_pow_le_sum_of_squares o.2.1 (s2 · x y)).trans (Int.ofNat_le.2 (Nat.mul_le_mul_right _ power_growth_estimate_of_le_pow)))
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat) in
theorem SeparatingLevelCoordinates.polynomial_matrix_expression_bound (l : is_admissible_matrix.ComplexMatrixIdentities) (G : is_admissible_matrix.ValuationGrowthHypotheses) (x : LieHeightHypotheses) (cont_diff_at_smul_fderiv_apply : PolynomialMethods.PolynomialGrowth.finite_matrix_condition_2) {R₀ R : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 R) (sz : PolynomialMethods.NumberFieldPolynomials_5.PolynomialExpressionBound B₂.E R) (n₂ : E₂.n ≤ R)
    (hA : ∀ i k, |Λ i k| ≤ R) (re : PolynomialMethods.finite_transformation_bound E₂ R₀) (separating_coordinates_smul : PolynomialMethods.matrix_transform_bounds E₂ R₀ R) : ∃ c ≤ PolynomialMethods.A 36 R, ∀ U N y, E₂.lie_subspace_compatible U y → E₂.subalgebra_compatibility U N →
    ∃ N' ≤ (N + 2) ^ c, B₂.E.subalgebra_compatibility (U.map (Λ.map Int.cast).mulVecLin) N' := by
  obtain ⟨a, _, ha⟩ := cont_diff_at_smul_fderiv_apply B₂.E R definable_vector_combination sz
  obtain ⟨k, analytic_growth_bound_of_local_estimates, hk⟩ := PolynomialMethods.NumberFieldPolynomials_5.exists_pow_bound_nat_polynomial ((C E₂.n * (C R * (C R * .X ^ 2)) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk analytic_growth_bound_of_local_estimates
  have : R ≤ R := le_rfl
  refine ⟨k, analytic_growth_bound_of_local_estimates.trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination), fun U N y o d => ?_⟩
  obtain ⟨γ, hγ, q⟩ := re y o.1
  have t := (((x.lv E₂ 3).1 γ).1 hγ).1
  have o' := (local_approximation_bound.trdeg_of_independent_coordinate_polynomials x.lv x.lie_compatible_arithmetic_action t o).1
  obtain ⟨v, complex_coordinate_components⟩ := ((x.count_le_succ_height_mul_pi E₂ _ _ o').2.1 N).1 (local_approximation_bound.matrix_condition_map t d)
  have s : finite_index_span_condition (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (R * N ^ 2) := InvariantSubmodule.pow_le_restrict_scalars complex_coordinate_components o' fun i => Submodule.subset_span ⟨(complex_coordinate_components.2 _).1, _, rfl, fun j => by
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact_mod_cast separating_coordinates_smul _ _ N v q o' complex_coordinate_components j i⟩
  obtain ⟨N', nb, exi_145⟩ := (ha _ (E₂.n * (R * (R * N ^ 2))) (Submodule.map_le_iff_le_comap.2 (bounded_integral_flat_relation.algebraic_independent_of_adjoin_eq_top s fun w u v =>
    Submodule.subset_span ⟨⟨_, u, rfl⟩, Λ *ᵥ w, (local_approximation_bound.int_mul_vec_cast_rat _ _).symm, fun i => bounded_integral_flat_relation.norm_sq_mul_pow_le_sum_of_squares (hA i) v⟩))).1 _
    (h.antilinear_part_eq.exists_spanning_field_generators (fun w => by rw [real_of_rat_int_matrix, h.exists_integral_commutator_expansion]) (h.mul_vec_mem_target l o'.1) o')
  obtain ⟨η, i, j⟩ := h.algebraic_adjoin_of_dimension_gap G.f.coefficient_norm_1 G.f.matrix_nondegenerate x.lv (inv_mem hγ)
  refine ⟨N', nb.trans (hk _), ?_⟩
  convert local_approximation_bound.matrix_condition_map i exi_145 using 1
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  refine congrArg (Submodule.map · _) (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, mulVecLin_apply, j]
  rw [mulVec_mulVec w (inv_height_bound_iff_mul_mem γ⁻¹), show inv_height_bound_iff_mul_mem γ⁻¹ * inv_height_bound_iff_mul_mem γ = 1 from (lift_mul_inv_and_inv_mul γ).2, one_mulVec]
omit h

theorem polynomial_matrix_size_bound (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (cont_diff_at_smul_fderiv_apply : PolynomialMethods.PolynomialGrowth.finite_matrix_condition_2) {F : ℕ → ℕ} (transfer_invariant_valuation_predicate : PolynomialMethods.GradedFractionGenerators F) (re : PolynomialMethods.valuation_reduction_principle F) : ArithmeticAlgebra.polynomial_elimination_condition_3 F^[6] := by
  intro g r B B' B₂ e E₂ e₂ R p p₂ hg s s' s₂ sd
  obtain ⟨b, ρ, m⟩ := exists_differential_span_certificate_1 B.real_bound_of_theta_relations
  obtain ⟨b', ρ', m'⟩ := exists_differential_span_certificate_1 B'.real_bound_of_theta_relations
  obtain ⟨b₂, ρ₂, m₂⟩ := exists_differential_span_certificate_1 B₂.real_bound_of_theta_relations
  obtain ⟨Λ, h⟩ := exists_separating_coordinates p p₂ m m' m₂
  have u (R) := (ArithmeticAlgebra.lt_growth_function transfer_invariant_valuation_predicate R).le
  have mem_subfield_of_algebraic_sequence := (u R).trans (u _)
  have h_loc_505 : PolynomialMethods.HeightGrowthBounds E₂ (F R) := ⟨sd.1.trans (u R), ⟨sd.2.1.1.trans (u R), fun i j k => (sd.2.1.2 i j k).trans (Int.ofNat_le.2 (u R))⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := sd.2.2 j; ⟨P, a, b.trans (u R), fun i => (c i).trans (Int.ofNat_le.2 (u R)), d⟩⟩
  obtain ⟨c, valuation_det_le_of_span, hc⟩ := h.polynomial_matrix_expression_bound a.l a.G x cont_diff_at_smul_fderiv_apply (R := F (F R)) (sd.1.trans mem_subfield_of_algebraic_sequence) ⟨s₂.2.2.1.2.1.1.trans mem_subfield_of_algebraic_sequence, fun i k m =>
    (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s₂.2.2.1.2.1.2 i k m))).trans mem_subfield_of_algebraic_sequence⟩ (sd.2.1.1.trans mem_subfield_of_algebraic_sequence)
    (fun i k => (h.hom_100 sd.1 hg s.2.1.2.1.1 s'.2.1.2.1.1 s₂.2.1.2.1.1 (abs_basis_entry_le s ρ) (abs_basis_entry_le s' ρ') (abs_basis_entry_le s₂ ρ₂) i k).trans
      (Int.ofNat_le.2 ((transfer_invariant_valuation_predicate.le R).trans (u _)))) (re E₂ R sd).1 (re E₂ _ h_loc_505).2.1
  refine fun G => ⟨_, fun N y o d => (hc G N y o d).imp fun _ q => ⟨q.1.trans (Nat.pow_le_pow_right (by omega)
    (valuation_det_le_of_span.trans (ArithmeticAlgebra.iterate_mono_3 transfer_invariant_valuation_predicate 4 _))), q.2⟩, fun 𝔥 z z' => and_congr_right fun u => ?_⟩
  obtain ⟨m1, dot_product_singleton_words⟩ := (block_sum_mem_iff _ _).1 u.1
  refine and_congr ((image_mem_iff_of_transform B₂ u.1).trans ((p.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (image_mem_iff_of_transform B m1) (image_mem_iff_of_transform B' dot_product_singleton_words))).symm))
    (and_congr h.antilinear_part_eq.fg_adjoin_and_is_transcendence_basis ?_)
  rw [h.image_kernel_factorizations a.l m1 dot_product_singleton_words, ← real_of_rat_int_matrix]
  exact h.antilinear_part_eq.pow_mul_mem_of_span_mul_le
theorem arithmetic_bound_mono {F G : ℕ → ℕ} (h : ArithmeticAlgebra.polynomial_elimination_condition_3 F) (l : ∀ R, F R ≤ G R) : ArithmeticAlgebra.polynomial_elimination_condition_3 G := fun g r B B' B₂ e E₂ e₂ R p p₂ hg s s' s₂ sd U =>
  (h g r B B' B₂ e E₂ e₂ R p p₂ hg s s' s₂ sd U).imp fun _ q => ⟨fun N y o d => (q.1 N y o d).imp fun _ q =>
    ⟨q.1.trans (Nat.pow_le_pow_right (by omega) (l R)), q.2⟩, q.2⟩
theorem bounded_theta_of_scaled_quotient (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (cont_diff_at_smul_fderiv_apply : PolynomialMethods.PolynomialGrowth.finite_matrix_condition_2) : ArithmeticAlgebra.filtration_integrability_of_analytic_extension := fun _ _ p =>
  arithmetic_bound_mono (polynomial_matrix_size_bound a x cont_diff_at_smul_fderiv_apply p.transfer_invariant_valuation_predicate.toGradedFractionGenerators p.red) (ArithmeticAlgebra.iterate_le_iterate_of_le_1 p.transfer_invariant_valuation_predicate.toGradedFractionGenerators (by norm_num))
end ArithmeticMatrix.T
