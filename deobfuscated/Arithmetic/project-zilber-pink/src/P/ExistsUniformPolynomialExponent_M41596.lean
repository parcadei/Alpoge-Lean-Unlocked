import P.ExistsFractionOfAdjoinEq_M20963
import P.ThetaRelationBound_M88317

set_option autoImplicit false
open PolynomialMethods.FiniteCoordinates (bounded_range_condition is_compatible_lie_extension add_le_pow_add_succ mul_le_pow_add_of_le_pow_3 pow_le_pow_mul_of_le_pow coordinate_field_condition_var centralizer_commute_image)
variable {R₀ : ℕ} (B₀ : PolynomialMethods.ContainsSpecialLinear_1 R₀)

section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.PeriodUniformization
open Matrix Module finite_scale_index.L finite_scale_index.LT.A.K finite_scale_index.integral_polynomial_hypothesis.B Filter
open Algebra (adjoin)
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
open E (Equ_100 complex_linear_map_of_rational analytic_matrix_condition_17)
open indexed_polynomial_row (matrix_complexity recursive_degree_bound_1 local_bracket_compatibility intermediate_field_condition_46 Ext)
open finitary_prime_condition (SeparatingLevelCoordinates exists_homogeneous_polynomial_over_algebra)
open integral_polynomial_hypothesis (PrimeAnalyticFamily BoundedAnalyticChart absolute_value_bound_statement chart_index_and_discriminant_condition kernel_generator_valuation_condition number_field_prime_condition frobenius_intertwining_matrix_criterion integer_kernel_valuation_condition valuation_condition_over_number_fields_1 number_field_data_nonempty)
open polynomial_differentiation_condition_1 (com_124)
theorem valuation_parameter_of_field_bounds (h_loc_9632 : chart_index_and_discriminant_condition) {c : ℕ} (h : PolynomialMethods.NumberFieldPolynomials_5.finite_prime_family_1 c) : PolynomialMethods.FiniteCoordinates.field_comparison c := fun k _ A τ r p₀ n tendsto_inv_pow_at_top_zero ⟨k', _, o⟩ u u' => by
  have := exists_extension_matrix_data k
  obtain ⟨p, v, a, b, b', ⟨g, d, e⟩, f⟩ := h (A.map (BoundedAnalyticChart k).subtype) τ r {p₀} ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, bounded_analytic_chart_antitone le_sup_left m⟩, o _ (bounded_analytic_chart_antitone le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) tendsto_inv_pow_at_top_zero
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, Finset.notMem_singleton.1 b', (eq_inv_mul_iff_mul_eq.1 e).symm, by
    simpa [Subgroup.index_map_subtype, (h_loc_9632 k).1] using f⟩
end finite_scale_index.BinaryPolynomial_1.PeriodUniformization
end
end
section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.PeriodUniformization
open Matrix Module finite_scale_index.L finite_scale_index.LT.A.K finite_scale_index.integral_polynomial_hypothesis.B Filter
open Algebra (adjoin)
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
open E (Equ_100 complex_linear_map_of_rational analytic_matrix_condition_17)
open indexed_polynomial_row (matrix_complexity recursive_degree_bound_1 local_bracket_compatibility intermediate_field_condition_46 Ext)
open finitary_prime_condition (SeparatingLevelCoordinates exists_homogeneous_polynomial_over_algebra)
open integral_polynomial_hypothesis (PrimeAnalyticFamily BoundedAnalyticChart absolute_value_bound_statement chart_index_and_discriminant_condition kernel_generator_valuation_condition number_field_prime_condition frobenius_intertwining_matrix_criterion integer_kernel_valuation_condition valuation_condition_over_number_fields_1 number_field_data_nonempty)
open polynomial_differentiation_condition_1 (com_124)
variable {S : DerivationEmbeddingInvariance} (exists_monic_division_degree_bound : kernel_generator_valuation_condition) (ne : intermediate_field_condition_46) (mul_le_small_rpow : number_field_prime_condition)
include exists_monic_division_degree_bound ne mul_le_small_rpow
theorem polynomial_specialization_of_integral_hypotheses (integral_field_realization_norm_of_coords : PolynomialMethods.NumberFieldPolynomials_5.matrix_norm_mul_pow_sum_bound) (D : IsHypersurfacePresentation) (l : ℕ) [Fact l.Prime] {c : ℕ} (h : PolynomialMethods.NumberFieldPolynomials_5.prime_indexed_valuation_specialization (Fin D.n) l (2 * D.n ^ 2) 1 c) :
    PolynomialMethods.FiniteCoordinates.prime_absolute_value D l c := by
  have q := integral_field_realization_norm_of_coords D.n 1
  simp only [PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares, one_mul, sub_self, add_zero] at q
  intro C k y R i G p reindex_sigma_of_admissible
  obtain ⟨τ, u, v⟩ := exists_max_on_nonempty_of_bounded (S := K R (l ^ 2)) (ev R i) (fun _ => matrix_complexity_le_dimension _) ⟨1, one_mem _⟩
  obtain ⟨m, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero reindex_sigma_of_admissible τ
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := q ((R.ϱ l (τ ^ m)).map i)
  obtain ⟨g₁, -, N, e, a2, -, -, iterate_two_pow_le_ack, e0, iterate_ack_le_higher_ack, a7⟩ := h G ((R.ϱ l).comp G.subtype) i (fun _ => Q) ⊤ 1 (fun g => radius_of_mem_prime_power_kernel (p g.2)) inferInstance
    (by simp) fun _ => ⟨bracket_quadratic_form_le, ⟨_, w⟩, definable_formula_exists_arrays⟩
  obtain ⟨j, z⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, g₁.2, N.map G.subtype, Subgroup.map_subtype_le N, j, ?_, ?_,
    fun x b => ⟨⟨x, b.1⟩, iterate_ack_le_higher_ack _ trivial fun u v => (radius_of_mem_prime_power_kernel b.2 u v).trans_lt z, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact ⟨_, a2.1 x b g₁, rfl⟩
  · rw [Subgroup.index_map_subtype]
    exact Nat.mul_le_mul_right _ (Subgroup.relIndex_top_right N ▸ iterate_two_pow_le_ack)
  · rintro _ ⟨x, b, rfl⟩ τ' t
    exact ((v τ' t).trans (uniform_polynomial_relations i mul_le_small_rpow u o).ge).trans (eva_104 ((R.ϱ l (g₁ * x)).map i) (one_mul g₁ ▸ a7 x b 0))
end finite_scale_index.BinaryPolynomial_1.PeriodUniformization
end
end
section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.B
open Matrix NumberField Module L finitary_prime_condition.MatrixAction
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100)
open E (Equ_100 embedded_point_condition complex_linear_map_of_rational analytic_matrix_condition_17)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open finitary_prime_condition (Val SeparatingLevelCoordinates PadicComplexValuation exists_homogeneous_polynomial_over_algebra)
open polynomial_differentiation_condition_1 (com_124)
variable {S : DerivationEmbeddingInvariance}
theorem finite_coordinate_bound_of_degree {D : IsHypersurfacePresentation} {c n : ℕ} (h : PolynomialMethods.NumberFieldPolynomials_5.finite_prime_family S D c n) : PolynomialMethods.FiniteCoordinates.absolute_value_restriction S D (c + 4 * (n ^ 2 + 1) + 1) := by
  intro y k η R N X a b is_compatible_lie_extension p q
  obtain ⟨r, tendsto_inv_pow_at_top_zero, r1, h⟩ := h y k η a b
  have := b.1
  have t : ∀ l ∈ N.primeFactors, 0 < l * Nat.card (GL (Fin n) (ZMod l)) ∧ l * Nat.card (GL (Fin n) (ZMod l)) ≤ l ^ (n ^ 2 + 1) :=
    fun l m => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors m)
    exact ⟨mul_pos this.out.pos Nat.card_pos, pow_succ' l _ ▸ Nat.mul_le_mul_left _
      (card_matrix_zmod_1 n l ▸ Nat.card_le_card_of_injective _ Units.val_injective)⟩
  have o := Finset.prod_pos fun l m => (t l m).1
  refine ⟨_, mul_pos tendsto_inv_pow_at_top_zero o, ?_, fun j q O σ u v w i => (R.ex σ).elim fun γ m => (mem_level_iff_period_congruence (pow_pos is_compatible_lie_extension j) m).2 (h _ q O σ γ (pow_pos is_compatible_lie_extension j) u
    (mt (·.mul_right _) v) (fun l f g => mt (fun d => (d.trans (Finset.dvd_prod_of_mem (a := l) (fun l => l * Nat.card (GL (Fin n) (ZMod l))) (Nat.mem_primeFactors.2
      ⟨f, f.dvd_of_dvd_pow g, is_compatible_lie_extension.ne'⟩))).mul_left _) v) w (fun a b c => i a c b) (mem_stabilizer_iff_1.1 σ.2) m)⟩
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  refine abs_add_abs_le_pow_succ (le_trans (by simp; positivity) p) (r1.trans (pow_le_pow_left₀ (by positivity) p c))
    ((Real.log_le_self (by positivity)).trans (le_trans ?_ (pow_bound_of_le q _)))
  exact_mod_cast (Finset.prod_le_prod fun l m => (t l m).2).trans (by
    rw [Finset.prod_pow]; exact Nat.pow_le_pow_left (Nat.le_of_dvd is_compatible_lie_extension N.prod_primeFactors_dvd) _)
end finite_scale_index.integral_polynomial_hypothesis.B
end
end
section

set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.OrthogonalIdempotentDecomposition
open Matrix Complex finite_scale_index.L finite_scale_index.ClosedProjectiveEmbedding Polynomial Submodule
open Lie (exists_integral_commutator_expansion)
open scoped ComplexOrder
variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} {T U V A B : RootCorootAxioms D.n} {v : complex_coordinate_condition D.n ℚ}
theorem factorial_coordinate_bound (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (D : IsHypersurfacePresentation) : PolynomialMethods.FiniteCoordinates.height_constant_1 D (D.n.factorial * (1 + D.n ^ 2)) := by
  intro y hy
  obtain ⟨a, map_tensor_action_1, b, combine_algebra_blocks, e⟩ := mem_sup.1 (derivation_residue_sup.le (derivation_residue_set_le_iff.2 (dist_le_of_rare_residue_error hy).ge (small_range_sequence_of_det hy).2.2))
  have k := factorial_scaled_ad_integral_realization hy map_tensor_action_1 combine_algebra_blocks e
  generalize D.n.factorial * (1 + D.n ^ 2) = c at k
  obtain ⟨Q, q⟩ := exists_intermediate_field_with_indep_generators (span ℂ {z ∈ exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y) | IntegralMatrixRealization c (ad D.L ℂ z)})
  have l : Q ≤ adjoint_conjugate_bracket_coordinates y := fun x m => mem_residue_set_iff.1 (block_mem_of_residue.1 (span_le.2 (fun _ => And.left) ((q x).1 m)))
  have d : _ ≤ exists_uniform_bound_of_small_sq_integral Q := bounded_generated_family_transfer (fun _ => finite_scale_index.analytic_matrix_data.ProjectiveCoordinates.fixed_of_rational_approximation a2) (W := span ℂ {z ∈ exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y) | IntegralMatrixRealization c (ad D.L ℂ z)}) (fun τ w m => by
    induction m using span_induction with
    | mem z m =>
      refine subset_span ⟨comp_aut_mem τ m.1, ?_⟩
      rw [show ad D.L ℂ (τ ∘ z) = τ.toRingHom.mapMatrix.toIntAlgHom (ad D.L ℂ z) by ext; simp [ad, Matrix.sum_apply], IntegralMatrixRealization,
        aeval_algHom_apply, m.2, map_zero]
    | zero => rw [show τ ∘ (0 : complex_coordinate_condition D.n ℂ) = 0 from funext fun _ => map_zero τ]; exact zero_mem _
    | add x z _ _ p r => rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _]; exact add_mem p r
    | smul s x _ p => rw [show τ ∘ (s • x) = τ s • τ ∘ x from funext fun _ => map_mul τ _ _]; exact smul_mem _ _ p)
    fun x m => by rw [← complex_coordinates_of_rat] at m ⊢; exact smooth_mollifier_commutator_deriv_bound ((q x).2 m)
  have l' : Q ⊔ D.aev_100 (D.subobject_of_weighted_submodule y) ≤ D.subobject_of_weighted_submodule y := sup_le (l.trans inf_le_left) (mollify_support_and_fderiv hy)
  have s : D.subobject_of_weighted_submodule y ≤ Q ⊔ D.aev_100 (D.subobject_of_weighted_submodule y) := sInf_le ⟨fun _ a _ b => mem_sup_right (ad_mem_derived_subspace (l' a) (l' b)),
    derivation_residue_sup.ge (mem_sup.2 ⟨a, block_mem_of_residue.1 ((smul_mem_iff _ I_ne_zero).1 ((smul_mem_iff _ (Nat.cast_ne_zero.2 D.n.factorial_ne_zero)).1
      (d (subset_span ⟨smul_mem _ _ (smul_mem _ _ (block_mem_of_residue.2 map_tensor_action_1)), k⟩)))), b, combine_algebra_blocks, e⟩)⟩
  refine linear_map_mem_of_span fun z m => (q z).1 ?_
  obtain ⟨u, u1, w, tez_100, rfl⟩ := mem_sup.1 (s m.1)
  rwa [vanishing_of_subobject_orthogonality hy tez_100 ((Submodule.add_mem_iff_right _ (l u1)).1 m).2, add_zero]
end finite_scale_index.BinaryPolynomial_1.OrthogonalIdempotentDecomposition
end
end
section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix Complex finite_scale_index.L finite_scale_index.BinaryPolynomial_1 Polynomial
open scoped Kronecker
variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n}
theorem exponential_coordinate_bound_1 (w : polynomial_valuation_condition_2) (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (D : IsHypersurfacePresentation) :
    True ∧ PolynomialMethods.FiniteCoordinates.absolute_value_extension_8 D (4 * ((D.n + 1) ^ D.n * 2)) := ⟨trivial, fun y U 𝔢 h => by
    obtain ⟨m, hm, ρ, i, S, S', J, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, p⟩ := pre w a2 count_le_succ_height_mul_pi lie_normalizer_reduction_1 h
    obtain ⟨E, -⟩ := exists_map_of_aeval_eq_zero_iff S S' map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le
    obtain ⟨τ, -, u⟩ := p.exists_period_isogeny_data E
    obtain ⟨r, c⟩ := exists_maximal_ideal_of_valuation U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ)
    exact ⟨_, by simpa using hm, _, τ, _, r, u, c⟩⟩
end finite_scale_index.ClosedProjectiveEmbedding
end
end
section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.LevelFieldConditions
open Matrix Complex finite_scale_index.L W ClosedProjectiveEmbedding
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {L : IntegralLieBracket n} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (ρ : complex_coordinate_condition n ℚ →ₗ[ℚ] Matrix ι ι ℚ)
variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n}
theorem exists_field_containing_coordinate_ratios {S : DerivationEmbeddingInvariance} (pl : valuation_conditions_comap_iff) (ge : product_locus_dimension_bound_1 S) {D : IsHypersurfacePresentation} {U₀ : RootCorootAxioms D.n} {c : ℕ} (hc : PolynomialMethods.FiniteCoordinates.valued_field_embedding_2 S D U₀ c) : PolynomialMethods.FiniteCoordinates.intermediate_field_norm S D U₀ c := by
  intro y hy k η i ho U 𝔢 g ρ τ d r
  obtain ⟨p, b, T, pp, -, exi_122, le, hs, h⟩ := hc y hy k η i ho 0
  refine ⟨p * b, ⟨Nat.mul_pos pp.pos exi_122, fun A m cm a sp q O σ qp nd v s => ?_⟩, by exact_mod_cast le⟩
  have := Fact.mk qp
  obtain ⟨P⟩ := (pl q).1
  obtain ⟨e, ⟨e1, -, 𝔱, t1, t2, matrix_submodule_bound_combined⟩, e2⟩ := h q P fun z => nd (z ▸ dvd_mul_right _ _)
  obtain ⟨shifted_commutator_sandwich_eq_zero, -, -, mul_106⟩ := ge D y k q P i U 𝔢 d
  obtain ⟨C, c1, c2⟩ := (analytic_comparison_of_trace d.2.1).exists_isCompl
  obtain ⟨ρ', r1, r2⟩ : ∃ ρ' : complex_coordinate_condition D.n ℚ →ₗ[ℚ] SiegelGeometry.upper_half_plane_relation g ℚ, (∀ x : C, ρ' x = 0) ∧ ∀ x : U, ρ' x = ρ x :=
    ⟨LinearMap.ofIsCompl c2 0 (ρ ∘ₗ U.subtype), by simp, by simp⟩
  replace r1 : ∀ x ∈ 𝔢, ρ' x = 0 := fun x m => r1 ⟨x, c1 (d.2.2.2.1 m)⟩
  replace r2 : ∀ x ∈ U, ρ' x = ρ x := fun x m => r2 ⟨x, m⟩
  have x1 := representation_bracket_eq_commutator (L := D.L) ρ' (V := 𝔢 ⊔ U) ((Submodule.forall_mem_sup _ _).2 fun a p b q => (Submodule.forall_mem_sup _ _).2
    fun a' p' b' q' => by
      rw [ad_add_3, add_mulVec, mulVec_add, mulVec_add, mem_matrix_centralizer_iff.1 (d.2.2.2.1 p') b q, ad_mul_vec_eq_neg_swap a b', mem_matrix_centralizer_iff.1 (d.2.2.2.1 p) b' q']
      simp only [map_add, neg_zero, map_zero, r1 _ p, r1 _ p', r1 _ (d.1.1.1.2.1 a p a' p'), r2 _ q, r2 _ q',
        r2 _ (d.2.1.1.2.1 b q b' q'), zero_add, (r.2.2.2.1 b q).2 b' q'])
  have sl : is_semisimple_ad_of_commuting (S.C D) k y P ≤ exists_uniform_bound_of_small_sq_integral (𝔢 ⊔ U) := d.2.2.1 ▸ inf_le_left
  have ul : exists_uniform_bound_of_small_sq_integral U ≤ exists_uniform_bound_of_small_sq_integral (𝔢 ⊔ U) := Submodule.span_mono (Set.image_mono (le_sup_right (a := 𝔢)))
  let R := reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := g) (n := g))
  have ch : ∀ a : ℂ, a ∈ spectrum ℂ (A.map (algebraMap ℚ ℂ)) ↔ Polynomial.aeval a A.charpoly = 0 := fun a => by
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly_map, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
  refine exists_independent_descent v s P hs (fun z => nd (z.mul_left _)) (t := fun x : Fin D.n × Fin D.n × Fin D.n => e x.1 x.2.1 x.2.2)
    (fun x => e2 _ _ _) A.charpoly_monic.ne_zero (fun φ f1 f2 a ha => exists_quartic_duplication_matrix shifted_commutator_sandwich_eq_zero e1 t1 t2
      (fun s m => matrix_submodule_bound_combined s (Submodule.mem_sup_left m)) (matrix_lattice_of_coprime_level ρ' ℂ) (fun x p z q => x1 x (sl p) z (sl q)) (matrix_lattice_map ρ') φ
      (fun x m => ⟨trace_span_of_paired_scalars f1 m, trace_span_of_paired_scalars (fun x => φ.symm_apply_eq.2 (f1 x).symm) m⟩) (fun χ => Matrix.ext fun i j => f2 (χ, i, j))
      (A := (Algebra.ofId ℚ ℂ).mapMatrix A) ?_ (fun x p => ?_) (Matrix.ext fun i j => map_ratCast φ.symm _) ((ch a).2 ha))
    ((ch a).1 sp)
  · refine Algebra.adjoin_le (S := ((Algebra.adjoin ℂ _).restrictScalars ℚ).comap (Algebra.ofId ℚ ℂ).mapMatrix) ?_ m
    rintro _ ⟨x, p, rfl⟩
    have := Algebra.adjoin_le (S := (Algebra.adjoin ℂ (matrix_lattice_of_coprime_level ρ' ℂ '' is_semisimple_ad_of_commuting (S.C D) k y P)).comap R.symm.toAlgHom) ?_
      (mul_106 _ (R.toLinearMap ∘ₗ matrix_lattice_of_coprime_level ρ' ℂ) (fun x p => ⟨fun z q => (congrArg R (x1 x (ul p) z (ul q))).trans (by
        rw [map_sub, map_mul, map_mul]; rfl), fun q τ => (map_pow R (matrix_lattice_of_coprime_level ρ' ℂ (τ ∘ x)) 2).symm.trans (by
          rw [← matrix_lattice_map, ← RingEquiv.mapMatrix_apply, ← map_pow, sq_le_sum_norm_pow_sq r r2 p q, map_zero, map_zero])⟩) _
        (Submodule.subset_span ⟨x, p, rfl⟩))
    · rw [← r2 x p]
      change R.symm (R (matrix_lattice_of_coprime_level ρ' ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x)))) ∈ Algebra.adjoin ℂ _ at this
      rwa [R.symm_apply_apply, complex_extension_apply_rat] at this
    rintro _ ⟨_, ⟨-, u⟩, rfl⟩
    obtain ⟨z, q, w, q', rfl⟩ := Submodule.mem_sup.1 u
    refine Algebra.subset_adjoin ⟨z, q, .symm ((R.symm_apply_apply (matrix_lattice_of_coprime_level ρ' ℂ (z + w))).trans ?_)⟩
    rw [map_add, show matrix_lattice_of_coprime_level ρ' ℂ w = 0 from linear_map_mem_of_span (W := LinearMap.ker _) (fun x m => by
      rw [LinearMap.mem_ker, complex_extension_apply_rat, r1 x m, map_zero]) q', add_zero]
  · refine linear_map_mem_of_span (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ _ ∘ₗ matrix_lattice_of_coprime_level ρ' ℂ) (LinearMap.mulRight ℂ _ ∘ₗ matrix_lattice_of_coprime_level ρ' ℂ))
      ((Submodule.forall_mem_sup _ _).2 fun a p b q => show _ * matrix_lattice_of_coprime_level ρ' ℂ _ = matrix_lattice_of_coprime_level ρ' ℂ _ * _ from ?_) (sl p)
    rw [complex_extension_apply_rat, ← map_mul, ← map_mul, map_add, r1 a p, r2 b q, zero_add, cm b q]
end finite_scale_index.BinaryPolynomial_1.LevelFieldConditions
end
end
section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1
open Matrix
theorem local_coordinate_bound_3 {S : DerivationEmbeddingInvariance} (h_arg_9902 : valuation_conditions_comap_iff) {D : IsHypersurfacePresentation} {U₀ : RootCorootAxioms D.n} {c0 matrix_reduction_of_auxiliary_bounds : ℕ} (hc0 : PolynomialMethods.FiniteCoordinates.analytic_matrix_condition_at D c0) (hct : PolynomialMethods.FiniteCoordinates.valued_field_embedding_2 S D U₀ matrix_reduction_of_auxiliary_bounds) :
    PolynomialMethods.FiniteCoordinates.intertwiner_space S D U₀ (2 * lie_bracket_bound D.L c0 + 4 * matrix_reduction_of_auxiliary_bounds) := by
  have hdk := det_ne_zero_of_integral_system D.L D.y₀ D.mem
  intro y hy k η combine_arithmetic_bounds h_loc_2362
  obtain ⟨p, b, s, hp, -, hb, hpb, -, hP⟩ := hct y hy k η combine_arithmetic_bounds h_loc_2362 1
  obtain ⟨p', b', s', hp', hpp', hb', h_loc_25035, -, hP'⟩ := hct y hy k η combine_arithmetic_bounds h_loc_2362 p
  have hV := (hc0 y combine_arithmetic_bounds.1).2.2.1
  have hl : ∀ (l : ℕ) [Fact l.Prime], ∃ map_polynomial_family_comp, (map_polynomial_family_comp = b ∨ map_polynomial_family_comp = b') ∧ ∃ O : ValuationSubring ℂ,
      (∀ q : ℚ, (q : ℂ) ∈ O → padicNorm l q ≤ 1) ∧ ∃ e : Fin D.n → transform_compatible D.n ℂ, CompleteOrthogonalIdempotents e ∧
        (∀ χ, complex_matrix_condition_9 O ((map_polynomial_family_comp : ℂ) • e χ)) ∧ ∀ s ∈ exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y), ad D.L ℂ s ∈ Submodule.span ℂ (Set.range e) := by
    intro l _
    obtain ⟨P⟩ := (h_arg_9902 l).1
    have hO : ∀ q : ℚ, (q : ℂ) ∈ P.O → padicNorm l q ≤ 1 := by
      intro q hq
      have h1 := (P.int (q : ℚ_[l])).1 (by rwa [map_ratCast])
      rw [Padic.eq_padicNorm] at h1
      exact_mod_cast h1
    by_cases mul_map_div_of_fixed : l = p
    · obtain ⟨e, ⟨he, h_mem_1483, 𝔱, -, -, commuting_matrix_polynomial_relation⟩, -⟩ := hP' l P (fun h => hpp' (h.symm.trans mul_map_div_of_fixed))
      exact ⟨b', Or.inr rfl, P.O, hO, e, he, h_mem_1483, fun s hs => commuting_matrix_polynomial_relation s (Submodule.mem_sup_right hs)⟩
    · obtain ⟨e, ⟨he, h_mem_1483, 𝔱, -, -, commuting_matrix_polynomial_relation⟩, -⟩ := hP l P mul_map_div_of_fixed
      exact ⟨b, Or.inl rfl, P.O, hO, e, he, h_mem_1483, fun s hs => commuting_matrix_polynomial_relation s (Submodule.mem_sup_right hs)⟩
  obtain ⟨N, lie_103, h_le_6503, h_arg_7365⟩ := uniform_lie_bound_of_prime_bounds D.L hdk (adjoint_conjugate_bracket_coordinates y) c0 hV b b' hb hb' hl
  refine ⟨N, ⟨lie_103, h_arg_7365⟩, ?_⟩
  have hη : 0 ≤ η := h_loc_2362.1
  have hX2 : (2 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)); linarith
  have h_le_7290 : ∀ (q map_polynomial_family_comp : ℕ), q.Prime → (q : ℝ) * map_polynomial_family_comp ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ matrix_reduction_of_auxiliary_bounds →
      (map_polynomial_family_comp : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ matrix_reduction_of_auxiliary_bounds := by
    intro q map_polynomial_family_comp hq h
    refine le_trans ?_ h
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
    nlinarith [Nat.cast_nonneg (α := ℝ) map_polynomial_family_comp]
  have hK : (lie_bracket_bound D.L c0 : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ lie_bracket_bound D.L c0 := by
    calc (lie_bracket_bound D.L c0 : ℝ) ≤ 2 ^ lie_bracket_bound D.L c0 := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hX2 _
  calc (N : ℝ) ≤ (lie_bracket_bound D.L c0 : ℝ) ^ 2 * (b : ℝ) ^ 2 * (b' : ℝ) ^ 2 := by exact_mod_cast h_le_6503
    _ ≤ (((Module.finrank ℚ k : ℝ) + η + 2) ^ lie_bracket_bound D.L c0) ^ 2 * (((Module.finrank ℚ k : ℝ) + η + 2) ^ matrix_reduction_of_auxiliary_bounds) ^ 2 *
        (((Module.finrank ℚ k : ℝ) + η + 2) ^ matrix_reduction_of_auxiliary_bounds) ^ 2 := by
        gcongr
        · exact h_le_7290 p b hp (by exact_mod_cast hpb)
        · exact h_le_7290 p' b' hp' (by exact_mod_cast h_loc_25035)
    _ = ((Module.finrank ℚ k : ℝ) + η + 2) ^ (2 * lie_bracket_bound D.L c0 + 4 * matrix_reduction_of_auxiliary_bounds) := by ring

end finite_scale_index.BinaryPolynomial_1
end
end
section

set_option autoImplicit false
namespace finite_scale_index.BinaryPolynomial_1
theorem coordinate_bound_of_local_estimates {S : DerivationEmbeddingInvariance} {D : IsHypersurfacePresentation} {U₀ : RootCorootAxioms D.n} {sum_sub_add_eq_card_mul ce cc coeff_add_2 : ℕ} (hcs : PolynomialMethods.FiniteCoordinates.analytic_matrix_condition_at D sum_sub_add_eq_card_mul) (hce : PolynomialMethods.FiniteCoordinates.arithmetic_valuation_witness_predicate S D ce)
    (hcc : PolynomialMethods.FiniteCoordinates.intertwiner_space S D U₀ cc) (hca : PolynomialMethods.FiniteCoordinates.valued_field_embedding_1 S D U₀ coeff_add_2) : PolynomialMethods.FiniteCoordinates.matrix_domain_data S D U₀ (cc + ce + coeff_add_2) := by
  intro y hy k η combine_arithmetic_bounds h_loc_2362
  obtain ⟨⟨𝔢, U, h_mem_1416⟩, -, -, h_loc_20523⟩ := hcs y combine_arithmetic_bounds.1
  obtain ⟨N, hN, h_le_6503⟩ := hcc y hy k η combine_arithmetic_bounds h_loc_2362
  obtain ⟨N', hN', hN'le⟩ := hce y k η 𝔢 combine_arithmetic_bounds h_loc_2362 h_mem_1416.1
  obtain ⟨N'', h_loc_21775, h_arg_5057⟩ := hca y hy k η combine_arithmetic_bounds h_loc_2362 U 𝔢 h_mem_1416
  refine ⟨N * N' * N'', (h_loc_20523 𝔢 U h_mem_1416).2.2 N N' N'' hN hN' h_loc_21775, ?_⟩
  have hX : (0 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := h_loc_2362.1; positivity
  push_cast
  rw [pow_add, pow_add]
  exact mul_le_mul (mul_le_mul h_le_6503 hN'le (by positivity) (pow_nonneg hX _)) h_arg_5057 (by positivity)
    (mul_nonneg (pow_nonneg hX _) (pow_nonneg hX _))


end finite_scale_index.BinaryPolynomial_1
end
include B₀
section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.PeriodUniformization
open Matrix Module finite_scale_index.L finite_scale_index.LT.A.K finite_scale_index.integral_polynomial_hypothesis.B Filter
open Algebra (adjoin)
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
open E (Equ_100 complex_linear_map_of_rational analytic_matrix_condition_17)
open indexed_polynomial_row (matrix_complexity recursive_degree_bound_1 local_bracket_compatibility intermediate_field_condition_46 Ext)
open finitary_prime_condition (SeparatingLevelCoordinates exists_homogeneous_polynomial_over_algebra)
open integral_polynomial_hypothesis (PrimeAnalyticFamily BoundedAnalyticChart absolute_value_bound_statement chart_index_and_discriminant_condition kernel_generator_valuation_condition number_field_prime_condition frobenius_intertwining_matrix_criterion integer_kernel_valuation_condition valuation_condition_over_number_fields_1 number_field_data_nonempty)
open polynomial_differentiation_condition_1 (com_124)
variable {S : DerivationEmbeddingInvariance} (exists_monic_division_degree_bound : kernel_generator_valuation_condition) (ne : intermediate_field_condition_46) (mul_le_small_rpow : number_field_prime_condition)
include exists_monic_division_degree_bound ne mul_le_small_rpow
variable (differential_span_of_derivation_stability : analytic_matrix_condition_17 → absolute_value_bound_statement) (h_loc_9632 : chart_index_and_discriminant_condition) (adjoint_transform_sub_valuation_le : frobenius_intertwining_matrix_criterion) (x : Ext S)
include differential_span_of_derivation_stability h_loc_9632 adjoint_transform_sub_valuation_le x
omit exists_monic_division_degree_bound ne mul_le_small_rpow differential_span_of_derivation_stability h_loc_9632 adjoint_transform_sub_valuation_le x in
theorem exists_uniform_polynomial_exponent_1 (I K a b b' c c' n : ℕ) (_ : I ≤ R₀) (_ : K ≤ R₀) (_ : a ≤ R₀) (_ : b ≤ R₀) (_ : b' ≤ R₀) (_ : c ≤ R₀) (_ : c' ≤ R₀)
    (_ : n ≤ R₀) : ∃ e, PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares (fun _ : True => sum_height_le I K a b b' c c' n) e ∧ e ≤ PolynomialMethods.A 30 R₀ :=
  ⟨_, fun X _ _ _ _ _ _ _ _ _ _ x _ _ _ _ _ _ _ J d s t t' u p N N' B =>
    have x' := x.trans_eq (pow_one X).symm
    have p := p.trans (pow_bound_of_le (abs_add_abs_le_pow_succ x (abs_add_abs_le_pow_succ x (abs_add_abs_le_pow_succ x (mul_le_pow_add_of_le x (J.trans (nat_cast_le_self_indexed_pow x I)) d) (abs_add_abs_le_pow_succ x s (abs_add_abs_le_pow_succ x t (abs_add_abs_le_pow_succ x t' (u.trans (nat_cast_le_self_indexed_pow x K))))))
      (one_le_two.trans x')) x') c)
    mul_le_pow_add_of_le x p (B.trans (pow_bound_of_le (mul_le_pow_add_of_le x x' (mul_le_pow_add_of_le x (N.trans (pow_bound_of_le p c')) (N'.trans (pow_bound_of_le p c')))) n)), (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide))⟩
end finite_scale_index.BinaryPolynomial_1.PeriodUniformization
end
end
section

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.PeriodUniformization
open Matrix Module finite_scale_index.L finite_scale_index.LT.A.K finite_scale_index.integral_polynomial_hypothesis.B Filter
open Algebra (adjoin)
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
open E (Equ_100 complex_linear_map_of_rational analytic_matrix_condition_17)
open indexed_polynomial_row (matrix_complexity recursive_degree_bound_1 local_bracket_compatibility intermediate_field_condition_46 Ext)
open finitary_prime_condition (SeparatingLevelCoordinates exists_homogeneous_polynomial_over_algebra)
open integral_polynomial_hypothesis (PrimeAnalyticFamily BoundedAnalyticChart absolute_value_bound_statement chart_index_and_discriminant_condition kernel_generator_valuation_condition number_field_prime_condition frobenius_intertwining_matrix_criterion integer_kernel_valuation_condition valuation_condition_over_number_fields_1 number_field_data_nonempty)
open polynomial_differentiation_condition_1 (com_124)
variable {S : DerivationEmbeddingInvariance} (exists_monic_division_degree_bound : kernel_generator_valuation_condition) (ne : intermediate_field_condition_46) (mul_le_small_rpow : number_field_prime_condition)
include exists_monic_division_degree_bound ne mul_le_small_rpow
variable (differential_span_of_derivation_stability : analytic_matrix_condition_17 → absolute_value_bound_statement) (h_loc_9632 : chart_index_and_discriminant_condition) (adjoint_transform_sub_valuation_le : frobenius_intertwining_matrix_criterion) (x : Ext S)
include differential_span_of_derivation_stability h_loc_9632 adjoint_transform_sub_valuation_le x
theorem exists_conjugates_length_le_finrank (kf : PolynomialMethods.K.power_series_valuation_hypothesis) (integral_field_realization_norm_of_coords : PolynomialMethods.NumberFieldPolynomials_5.matrix_norm_mul_pow_sum_bound) (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (log : indexed_polynomial_row.polynomial_relation_condition_18) (h_loc_23459 : valuation_condition_over_number_fields_1) (clear_denominators_of_polynomial_relation : integer_kernel_valuation_condition) (mk : number_field_data_nonempty) (eta_100 : polynomial_relation_condition_18)
    (height_data_reindex : valuation_conditions_comap_iff) (exists_injective_matrix_extension : analytic_matrix_condition_2) (lie_normalizer_reduction_bound : prime_valuation_condition S) (gen : product_locus_dimension_bound_1 S) {D : IsHypersurfacePresentation} {U₀ : RootCorootAxioms D.n} (i₀ : PolynomialMethods.NumberFieldPolynomials_5.DyadicComplexityBounds S D U₀ R₀) (e₀ : PolynomialMethods.FiniteCoordinates.joint_index_and_prime_data_bounds S D R₀) :
    bounded_range_condition 40 R₀ (PolynomialMethods.FiniteCoordinates.valued_field_embedding_2 S D U₀) := by
  have s := i₀.complexity_select_option
  have n₀ := i₀.sz.1
  obtain ⟨r₀, r₁, _, r2, exi_138, ⟨c, c', c₂, ζ, z₀, c0, az, transcendence_basis_specialization_step⟩, -⟩ := i₀.transcendence_basis_specialization_step
  obtain ⟨-, ⟨c₀, c₃, m768693⟩, ⟨c₁, c₄, g_of_lefschetz_and_symmetric_operators⟩, ⟨cp, h_loc_8047, pl⟩, a, a₀, st⟩ := e₀
  obtain ⟨_, id⟩ := clear_denominators_of_polynomial_relation D
  obtain ⟨_, exists_injective_matrix_extension⟩ := exists_injective_matrix_extension D
  replace st := @polynomial_specialization_of_integral_hypotheses exists_monic_division_degree_bound ne mul_le_small_rpow integral_field_realization_norm_of_coords D 3 _ _ st
  obtain ⟨b, b₀, matrix_map_mul_1⟩ : bounded_range_condition 6 R₀ (PolynomialMethods.FiniteCoordinates.absolute_value_restriction S D) := by
    obtain ⟨c, _, n, _, h⟩ := i₀.exists_integral_tuple_nonvanishing
    exact ⟨_, (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide)), @finite_coordinate_bound_of_degree _ _ _ _ h⟩
  replace pl := valuation_parameter_of_field_bounds h_loc_9632 pl
  dsimp only [PolynomialMethods.FiniteCoordinates.prime_absolute_value, PolynomialMethods.FiniteCoordinates.absolute_value_restriction, PolynomialMethods.FiniteCoordinates.field_comparison, PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares] at st matrix_map_mul_1 pl
  obtain ⟨i⟩ := (height_data_reindex 3).1
  have finite_type_countable_fibre_relations := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  obtain ⟨-, -, -, -, -, -, -, f₀⟩ := kf R₀ {ζ} B₀ (by rintro _ rfl; exact z₀)
  generalize IntermediateField.adjoin ℚ {ζ} = F at *
  have := exists_extension_matrix_data F
  obtain ⟨f₁, f₂⟩ := f₀
  obtain ⟨r', r₂, r1, u'⟩ : ∃ r ≤ PolynomialMethods.A 1 R₀, 0 < r ∧ integral_polynomial_hypothesis.mem_and_fixed_by_compatible_automorphisms r (BoundedAnalyticChart F) := ⟨_, by
    rw [Int.abs_eq_natAbs] at f₂; exact_mod_cast f₂, Int.natAbs_pos.2 (NumberField.discr_ne_zero F), (h_loc_9632 F).2⟩
  have M0 : 0 < 3 ^ 2 * r₀ := by positivity
  obtain ⟨e, h, e₁⟩ := exists_uniform_polynomial_exponent_1 (PolynomialMethods.NumberFieldPolynomials_5.exi_138 (j := 10) B₀) (a * ((3 ^ 2 * r₀) ^ D.n ^ 2 * finrank ℚ F)) (r' * (c' + 3).factorial) c₀
    (3 ^ 2 * r₀ * b) (3 ^ 2 * r₀ * c₁) cp c' (D.n ^ 2) (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide))
    (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide))
    (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide))
    (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide))
    (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide))
    (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide))
    (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide))
    (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | with_reducible (first | apply PolynomialMethods.NumberFieldPolynomials_5.ad B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B₀ | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero B₀ | apply PolynomialMethods.FiniteCoordinates.bounded_comparison_of_total_degree) | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B₀ (by decide))
  refine ⟨e, e₁.trans_eq PolynomialMethods.NumberFieldPolynomials_5.iterate_bound_add, fun y hy k η hi' hh' p₀ => ?_⟩
  obtain ⟨k₀, _, transfer_of_algebraic_independent_images, hi, hh, scaled_product_le⟩ := m768693 y k η hi' hh'
  obtain ⟨R⟩ := mk D _ k₀ y hi
  have := hi'.2.1
  have eta_pos := hh'.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have d1 : (finrank ℚ k₀ : ℝ) ≤ finrank ℚ k := by exact_mod_cast Submodule.finrank_mono (s := k₀.toSubmodule) (t := k.toSubmodule) transfer_of_algebraic_independent_images
  generalize hX : finrank ℚ k + η + 2 = X at scaled_product_le ⊢
  have deformed_anticommutator : 2 ≤ X := by linarith
  have cubic_parameter_bound : finrank ℚ k₀ + finrank ℚ k * η + 2 ≤ X ^ (3 ^ 2 * r₀) :=
    le_trans (by rw [← hX]; nlinarith [mul_nonneg d0 eta_pos]) (pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ _))
  obtain ⟨t, t0, t1, t2⟩ := matrix_map_mul_1 R _ _ hi hh M0 cubic_parameter_bound ((nat_cast_le_self_indexed_pow deformed_anticommutator _).trans (le_self_pow₀ (one_le_pow₀ (by linarith)) four_ne_zero))
  obtain ⟨r, tendsto_inv_pow_at_top_zero, add_le_mul_add_div, g_of_lefschetz_and_symmetric_operators⟩ := g_of_lefschetz_and_symmetric_operators y k₀ _ hi hh
  have o : NumberFieldGenerationBounds (K R (3 ^ 2 * r₀) ⊓ (BoundedAnalyticChart F).subgroupOf (BoundedAnalyticChart k₀)) := (generation_bounds_of_level_pos R M0).log_quadratic_bound ⟨F, inferInstance, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2', j, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := st R i.j _ (inf_le_left.trans (filtration_mono (dvd_mul_right _ _))) (o.exists_common_coordinate_indexing h_loc_9632)
  have com_109 := Int.natAbs_pos.2 (NumberField.discr_ne_zero k₀)
  obtain ⟨p, w, g, evr_100, blm_100, def_100, auxiliary_height_bound, par_102, polynomial_matrix_data_1⟩ := pl k₀ N g₁ ((NumberField.discr k₀).natAbs * (t * (r * (r' * (c' + 3).factorial)))) p₀ a3
    (by positivity) ((o.log_quadratic_bound (generation_bounds_of_level_pos R (pow_pos three_pos j))).mono iterate_two_pow_le_ack) (valuation_parameter_of_dvd (h_loc_9632 k₀).2 (dvd_mul_right _ _)) fun q O σ a b c d =>
      have := t2 (j + 1) q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d
      iterate_two_pow_le_ack ⟨⟨filtration_mono (dvd_pow_self _ j.succ_ne_zero) this, u' q O σ a (mt (fun f => (((f.mul_right _).mul_left _).mul_left _).mul_left _) b) c d⟩,
        filtration_mono (pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right r₀) j.le_succ) this⟩
  have projection_eq_of_bracket_eq_zero := lt_prime_of_factorial_dvd w def_100 ((((dvd_mul_left _ _).mul_left _).mul_left _).mul_left _)
  obtain ⟨m1, dot_product_singleton_words⟩ := mul_mem a1 (a2' evr_100)
  replace iterate_ack_le_higher_ack := iterate_ack_le_higher_ack g evr_100
  generalize g₁ * g = σ at *
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, transcendence_basis_specialization_step, -, ce, -⟩ := transcendence_basis_specialization_step p w y γ blm_100 (exi_138 y hi.1 hy) ((mem_level_iff_period_congruence (by omega) mk).1 (filtration_mono (dvd_mul_left _ _) m1))
    (by omega) (par_102 ▸ mem_stabilizer_iff_1.1 dot_product_singleton_words _ finite_type_countable_fibre_relations) (g_of_lefschetz_and_symmetric_operators p w (mt (fun d => ((d.mul_right _).mul_left _).mul_left _) def_100) (par_102 ▸ mem_stabilizer_iff_1.1 σ.2)) (par_102 ▸ mk)
  obtain ⟨θ, e1, e2, spe_100, ⟨n, n1, j', power_growth_estimate_of_le_pow⟩, n', polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ := ce x.ar.1
  obtain ⟨pair_eq_code_of_equality, -, g1, g2, ⟨_, -, lift_compatibility_of_intertwining⟩, -⟩ := transcendence_basis_specialization_step.frob
  have finite_of_separating_valuations : exists_positive_trace_ratio δ *ᵥ z = z := mul_vec_mem_of_generators (W := (exists_positive_trace_ratio δ).mulVecLin.eqLocus .id).2 (fun a h => (lifted_matrix_mul_vec δ a).trans (congrArg cartier_operator_of_perfect_field (g2 a h))) transcendence_basis_specialization_step.tor.1.2.2
  have cm : Commute (ad D.L ℝ z) (exists_positive_trace_ratio θ) := Algebra.commute_of_mem_adjoin_singleton_of_commute
    (mul_vec_mem_of_mem_adjoin (Rat.castHom ℝ) e1) ((finitary_prime_condition.MatrixAction.map_ad_intertwining (Rat.castHom ℝ) g1.1 z).trans (congrArg (ad D.L ℝ · * _) finite_of_separating_valuations)).symm
  obtain ⟨sep, -⟩ := id z transcendence_basis_specialization_step.tor.1.1 θ n n' (p ^ j') spe_100.1 cm.eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((h_loc_23459 D).1 𝔱 δ (Submodule.ext fun b =>
      mem_matrix_centralizer_iff.trans (transcendence_basis_specialization_step.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 lift_compatibility_of_intertwining.2.1.isUnit, g1.1⟩ g2 ω h).symm).eq.symm) power_growth_estimate_of_le_pow eight_mul_sq_le_add_three_cube mixed_sum_le_cube
  obtain ⟨β, 𝒮, h_ne_zero_720, h_le_6287, h_le_977, h_le_4920⟩ := small a2 w.hp.1 (mem_homogeneous_system_1 transcendence_basis_specialization_step.tor.1.1).2 (by
    rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (exists_positive_trace_ratio θ), ((Commute.one_left _).add_left ((cm.pow_left 2).smul_left 2)).eq, ← mul_assoc]
    exact congrArg (-(· * _)) ((finitary_prime_condition.MatrixAction.map_ad_intertwining (Rat.castHom ℝ) spe_100.1).scaled_mul_mem_filtration (mul_nonsing_inv _
      ((Rat.castHom ℝ).map_det θ ▸ power_growth_estimate_of_le_pow.2.1.isUnit.map _)))) sep power_growth_estimate_of_le_pow eight_mul_sq_le_add_three_cube mixed_sum_le_cube
  refine ⟨p, β, 𝒮, w.hp.1, auxiliary_height_bound, h_ne_zero_720, ?_, h_le_977, fun l _ P lp => ?_⟩
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at polynomial_matrix_data_1
    refine h X _ _ _ _ _ _ _ _ _ _ deformed_anticommutator (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) ?_ (by linarith) (by rwa [Nat.cast_natAbs, Int.cast_abs]) (pow_mul X _ b ▸ t1) (add_le_mul_add_div.trans (pow_bound_of_le cubic_parameter_bound c₁))
      (Real.log_le_self (by positivity)) polynomial_matrix_data_1 (by exact_mod_cast n1) (by exact_mod_cast polynomial_bound_by_sixth_power) h_le_6287
    exact_mod_cast le_one_sub_inv_mul.trans (Nat.mul_le_mul_left _ (Subgroup.index_inf_le.trans (Nat.mul_le_mul (congruence_index_ne_zero_and_le R M0).2 (by
      have := (Subgroup.relIndex_top_right _).trans (h_loc_9632 F).1
      exact this ▸ Subgroup.relIndex_le_of_le_right le_top (this ▸ finrank_pos.ne')))))
  have t := adjoint_transform_sub_valuation_le D _ k₀ y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk transcendence_basis_specialization_step
  obtain ⟨W, -, tez_100, -, analytic_tensor_entry, -⟩ := t l lp
  obtain ⟨W', -, invariant_period_coefficient, -, exponent_table, -⟩ := t 3 (by omega)
  obtain ⟨T, ε, v1, v2, v3, le_mul_pow_succ_of_div_le, integer_height_one_prime, v6⟩ := h_le_4920 l P W lp tez_100.1.1 tez_100.2.1 tez_100.2.2
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (congruence_index_ne_zero_and_le R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  obtain ⟨m', o', A, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := mutual_mem_adjoin_of_power eta_100 P log h
  rw [← pow_mul, ← pow_mul] at definable_formula_exists_arrays eva_104
  replace definable_formula_exists_arrays := mem_adjoin_singleton_trans (v6 _ (pow_mem (mul_vec_mem_of_mem_adjoin (Rat.castHom ℂ) e2) _) _ (semiconj_complexify_pow P.j analytic_tensor_entry (m * m'))) definable_formula_exists_arrays
  have homogeneous_relation_matrix := residual_ad_complexity_le eta_100 P (prime_bound_of_torsion_estimate exists_monic_division_degree_bound ne mul_le_small_rpow differential_span_of_derivation_stability h_loc_9632 adjoint_transform_sub_valuation_le x s hy R i.j hi hh iterate_ack_le_higher_ack l P.j)
  rw [← uniform_polynomial_relations i.j mul_le_small_rpow (filtration_mono (dvd_mul_right _ _) m1) (mul_pos (mul_pos c0 pair_eq_code_of_equality) (mul_pos o o')), matrix_power_complexity_eq _ invariant_period_coefficient exponent_table, ← matrix_power_complexity_eq P.j tez_100 analytic_tensor_entry] at homogeneous_relation_matrix
  rw [← (lie_normalizer_reduction_bound D y k₀ l P hi).2.2 k transfer_of_algebraic_independent_images inferInstance] at bracket_quadratic_form_le homogeneous_relation_matrix
  obtain ⟨⟨𝔢, U, de⟩, s1, s2, -⟩ := exists_injective_matrix_extension y hi.1
  obtain ⟨hu, exists_subst_hom_preserving_constant, -⟩ := lie_normalizer_reduction_bound D y k l P hi'
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, -⟩ := gen D y k l P hi' U 𝔢 de
  obtain ⟨h_arg_1795, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := spectral_subspace_inclusion hu exists_subst_hom_preserving_constant rfl shifted_commutator_sandwich_eq_zero mul_106 s1 s2 bracket_quadratic_form_le (v1.reindex_bounded_family definable_formula_exists_arrays) fun b q => (homogeneous_relation_matrix b q).trans (spectrum_ncard_le_of_mem_adjoin eva_104)
  exact ⟨ε, ⟨v2, v3, h_arg_1795, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, fun s q => integer_height_one_prime _ (mem_adjoin_singleton_trans definable_formula_exists_arrays (unit_equation_ratio_height_le s q))⟩, le_mul_pow_succ_of_div_le⟩
end finite_scale_index.BinaryPolynomial_1.PeriodUniformization
end
end
