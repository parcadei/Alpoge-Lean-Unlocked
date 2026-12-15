import P.ProjectiveSpecializationBound_M89480
import P.TransferOfAlgebraicIndependentImages_M25756
import P.ExistsFiniteTranscendenceBasis_M54753
import P.AlgebraicRelationOfCofiniteSpecializat_M03087

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformBounds_1.ValuationBasis_1
open IntermediateField GT ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Submodule Set Module
variable {k F K L M σ τ ι : Type} [Field k] [CharZero k] [Field F] [Field K] [Field L] [Field M] [Algebra k K] [Algebra k L] [Fintype σ] [DecidableEq σ] {z : σ → K} {φ : K →ₐ[k] L}
theorem map_coefficients_of_algebra_compatibility (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (complex_function_space : extension_valuation_condition k K) (tendsto_padic_of_pow_dvd_sub : IsTranscendenceBasis k z) (θ : Derivation k L L) (h : ∀ b, θ (φ (z b)) = 0) (a : K) : θ (φ a) = 0 := by
  obtain ⟨D, f⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial complex_function_space tendsto_padic_of_pow_dvd_sub
  have := f.coefficient_property_of_finite_expansion
  simp [value_direct_sum_ge_log_card f.dual φ θ a, h]
variable [Algebra k F] [Algebra F L] [IsScalarTower k F L] [Fintype τ] [DecidableEq τ] {t : τ → F} {D₀ : τ → Derivation k F F} {D : σ → Derivation F L L}
  {m c l r : ℕ} {b : Fin l → F} {x : Fin r → L}
variable (φ z t m c b x) in
def PolynomialExpressionBound : Prop := ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : F), ∃ e : ℕ, embedding_family_condition k F L (Λ × Fin r) fun M _ _ _ _ j => ∀ block_diagonal_sum, OrthogonalTripotentDecomposition (k := k) (Z t (φ ∘ z) j) block_diagonal_sum →
  PairedRepresentationBounds block_diagonal_sum m (fun O => ht (algebraMap F M ∘ b) O ^ c * ht (fun p : (Λ × Fin r) × σ => j p.1 (φ (z p.2))) O ^ e) (g • exists_integral_commutator_expansion x j)
variable (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) (pow : UniformBounds_1.differential_span_height_comparison) (exists_bounded_specializations : UniformBounds_1.projective_box_power_comparison) (f₀ : OrthogonalTripotentDecomposition t D₀) (finite_of_separating_valuations : OrthogonalTripotentDecomposition (φ ∘ z) D) (exists_iterate_stable_prime_subset : GeometricReductionHypotheses F L)
  (complex_function_space : extension_valuation_condition k K) (preserves_sum_symplectic_forms : GeometricReductionHypotheses k K) (gradient_eq_fderiv_sum : IndependentTriple F φ) (tendsto_padic_of_pow_dvd_sub : IsTranscendenceBasis k z) (m0 : 0 < m) (sz : PolynomialExpressionBound z φ t m c b x)
include exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd dvd_of_locally_bounded_ratio finite_bound_of_analytic_condition pow exists_bounded_specializations f₀ finite_of_separating_valuations exists_iterate_stable_prime_subset complex_function_space preserves_sum_symplectic_forms gradient_eq_fderiv_sum tendsto_padic_of_pow_dvd_sub m0 sz
theorem homogeneous_mem_span_of_degree_gt [Algebra F M] [Algebra k M] [IsScalarTower k F M] {j : Unit × Fin r → L →ₐ[F] M} (P : DerivationEmbeddingFamily j) [Fintype ι] {p : ι → F} {κ : ι → matrices_over_subring φ j} (li : LinearIndependent k κ)
    (eq : ∑ a, p a • (matrices_over_subring φ j).val (κ a) = exists_integral_commutator_expansion x j) (N : ℕ) : ∃ g ≠ (0 : F), ∀ a a' i i', i + i' = N → PairedRepresentationBounds D₀ m (fun O => ht b O ^ c) (g * (p a ^ i * p a' ^ i')) := by
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k F
  obtain ⟨M', _, _, j', P'⟩ := pow.1 F L finite_of_separating_valuations.fg (Fin N × Fin r)
  letI : Algebra k M' := ((algebraMap F M').comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F M' := .of_algebraMap_eq' rfl
  obtain ⟨weighted_polynomial_value, -, -, tb, -⟩ := pow.2 F L finite_of_separating_valuations.fg exists_iterate_stable_prime_subset M' _ j' P'
  obtain ⟨-, -, -, -, -, -, emb⟩ := pow.2 F L finite_of_separating_valuations.fg exists_iterate_stable_prime_subset M _ j P
  have t1 := tb _ _ finite_of_separating_valuations.tb
  obtain ⟨fK', h_le_1844, h_loc_5184, h_arg_8981⟩ := transfer_of_algebraic_independent_images pow complex_function_space preserves_sum_symplectic_forms gradient_eq_fderiv_sum P' tendsto_padic_of_pow_dvd_sub t1.1
  obtain ⟨block_diagonal_sum, specialize_bivariate_coeffs_2⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial (extension_valuation_condition.trans f₀.fg weighted_polynomial_value) (is_transcendence_basis_tower f₀.tb t1)
  obtain ⟨g, symmetric_shear_conjugation, e, H⟩ := sz (Fin N)
  refine ⟨g, symmetric_shear_conjugation, fun a a' i i' hi h_loc_21430 h_loc_22715 => ?_⟩
  rcases dvd_of_locally_bounded_ratio k F f₀.fg τ t D₀ f₀ h_loc_21430 h_loc_22715 with h | ⟨u, i₀, hd₀, h_arg_6119⟩
  · exact (etale_solution_of_level_one h m0 _).mono (one_le_pow₀ (one_le_height _ _))
  obtain ⟨O, cp, hd, un, eigenvalue_valuation_eq_of_integral_left_mul⟩ := exists_bounded_specializations k F M' _ _ fK' f₀.fg h_le_1844 h_loc_5184 τ _ h_loc_21430 u i₀ _ hd₀ h_arg_6119 h_arg_8981
  obtain ⟨bounded_complexity_of_uniform_implication, mem, -⟩ := dvd_of_frequently_pow_dvd k M' specialize_bivariate_coeffs_2.fg _ O _ _ hd
  have q := ((finite_bound_of_analytic_condition k M' specialize_bivariate_coeffs_2.fg _ _ block_diagonal_sum specialize_bivariate_coeffs_2 O bounded_complexity_of_uniform_implication).2.1 (Sum.elim (algebraMap F M' ∘ u) fun p => j' p.1 ((φ ∘ z) p.2)) (.inl i₀) m _ _ hd un).1 (H M' j' P' block_diagonal_sum specialize_bivariate_coeffs_2 O bounded_complexity_of_uniform_implication)
  rw [eval_sum_elim_eq_mul f₀ specialize_bivariate_coeffs_2, is_term_section_matrix (D := block_diagonal_sum ∘ .inr) (det_linear_evaluations_eq_det_mul_det specialize_bivariate_coeffs_2), mul_one] at q
  have v : O.valuation (exists_integral_commutator_expansion x j') = sup_coordinate_valuation O (algebraMap F M' ∘ p) ^ N := by
    rw [exists_integral_commutator_expansion, map_prod]
    refine (Finset.prod_congr rfl fun n _ => ?_).trans (Fin.prod_const _ _)
    obtain ⟨α, hα⟩ := emb M' _ j' ⟨fun p => (n, p.2), fun _ _ h => Prod.ext rfl (Prod.ext_iff.1 h).2⟩ P'
    have le : matrices_over_subring φ j ≤ (matrices_over_subring φ j').comap (α.restrictScalars k) := iSup_le fun s => by
      rintro _ ⟨y, rfl⟩
      exact show α (j s (φ y)) ∈ matrices_over_subring φ j' from (hα s _).symm ▸ matrix_entry_mem_subring φ j' _ y
    let ρ : matrices_over_subring φ j →ₐ[k] matrices_over_subring φ j' := ((α.restrictScalars k).comp (matrices_over_subring φ j).val).codRestrict (matrices_over_subring φ j').toSubalgebra fun y => le y.2
    rw [← eigenvalue_valuation_eq_of_integral_left_mul ι p _ (li.map' ρ.toLinearMap (LinearMap.ker_eq_bot.2 ρ.toRingHom.injective))]
    have : α (exists_integral_commutator_expansion x j) = _ := map_commutator_expansion (fun p : Unit × Fin r => j' (n, p.2)) α.toRingHom j (ψ := x) (x := x) fun s _ => hα s _
    rw [← eq, map_sum, exists_integral_commutator_expansion, Fintype.prod_unique] at this
    exact congrArg _ (this.symm.trans (Finset.sum_congr rfl fun a _ => map_smul α _ _))
  obtain ⟨β, -, exi_122, eβ⟩ := exists_valuation_eq_height b h_loc_21430
  obtain ⟨IsTraceDualFrame, transform_polynomial_pair⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial f₀.fg hd₀.1
  refine ⟨u, (dvd_of_frequently_pow_dvd k F f₀.fg τ h_loc_21430 u i₀ hd₀).2.1, ?_⟩
  beta_reduce
  rw [← eβ, ← map_pow, ← map_pow, ← map_mul]
  refine valuation_le_of_map_le _ cp (mul_ne_zero (pow_ne_zero _ exi_122) (pow_ne_zero _ (wei_130 exists_homogeneous_of_bounded_polynomial f₀ transform_polynomial_pair).1)) ?_
  rw [Algebra.smul_def, map_mul, v.trans ((congrArg _ hi.symm).trans (pow_add _ _ _))] at q
  simp only [map_mul, map_pow]
  exact ((mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' (valuation_le_sup_1 O (algebraMap F M' ∘ p) a) _) (pow_le_pow_left' (valuation_le_sup_1 O (algebraMap F M' ∘ p) a') _))).trans q).trans
    (mul_le_mul' ((mul_le_of_le_one_right' (pow_le_one' (pointed_extension_bound le_rfl fun s => (O.valuation_le_one_iff _).2 (mem (.inr s))) _)).trans (pow_le_pow_left' (height_le_of_valuation_extension _ cp eβ.ge) c)) le_rfl)
theorem flat (rel : UniformBounds_1.siegel_family_number_field_valuation_condition) (fin : UniformBounds_1.complex_family_condition) (den : UniformBounds_1.intermediate_field_polynomial_condition_5) (pol_113 : GeometricReductionHypotheses k F) (li : LinearIndependent F x) {lie_word_valuation_family : τ ⊕ σ → Derivation k L L}
    (fL : OrthogonalTripotentDecomposition (Sum.elim (algebraMap F L ∘ t) (φ ∘ z)) lie_word_valuation_family) (i : τ) (a : Fin r) : lie_word_valuation_family (.inl i) (x a) ∈ span F (range x) := by
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k F
  obtain ⟨M, _, _, j, P⟩ := pow.1 F L finite_of_separating_valuations.fg (Unit × Fin r)
  letI : Algebra k M := ((algebraMap F M).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F M := .of_algebraMap_eq' rfl
  obtain ⟨weighted_polynomial_value, -, -, tb, ind, -⟩ := pow.2 F L finite_of_separating_valuations.fg exists_iterate_stable_prime_subset M _ j P
  have t1 := tb _ _ finite_of_separating_valuations.tb
  obtain ⟨fK', h_le_1844, h_loc_5184, h_arg_8981⟩ := transfer_of_algebraic_independent_images pow complex_function_space preserves_sum_symplectic_forms gradient_eq_fderiv_sum P tendsto_padic_of_pow_dvd_sub t1.1
  obtain ⟨E, even_coordinate_form⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial weighted_polynomial_value t1
  obtain ⟨block_diagonal_sum, specialize_bivariate_coeffs_2⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial (extension_valuation_condition.trans f₀.fg weighted_polynomial_value) (is_transcendence_basis_tower f₀.tb t1)
  obtain ⟨g, symmetric_shear_conjugation, e, H⟩ := sz Unit
  obtain ⟨ι, _, p, κ, transcendence_basis_specialization_step, p0, eq⟩ := exists_independent_span_expansion _ ((smul_mem_iff _ symmetric_shear_conjugation).1 (den k F M _ _ h_le_1844 h_loc_5184 _ _ (fun p : (Unit × Fin r) × σ => ⟨_, matrix_entry_mem_subring φ j p.1 (z p.2)⟩) E
    (fun p : (Unit × Fin r) × σ => ⟨_, matrix_entry_mem_subring φ j p.1 (z p.2)⟩) m e _ fK' even_coordinate_form fun O bounded_complexity_of_uniform_implication => ((partial_derivative_relations rel even_coordinate_form specialize_bivariate_coeffs_2).2 O bounded_complexity_of_uniform_implication _ _ _).1 ((H M j P block_diagonal_sum specialize_bivariate_coeffs_2 O bounded_complexity_of_uniform_implication.exists_prime_le_of_derivative_det_not_mem).mono
      (mul_le_of_le_one_left' (pow_le_one' (pointed_extension_bound le_rfl fun i => (O.valuation_le_one_iff _).2 (bounded_complexity_of_uniform_implication.2 _)) c)))))
  obtain ⟨μ, hμ⟩ : ∃ μ, ∀ a, D₀ i (p a) = μ * p a := by
    rcases isEmpty_or_nonempty ι with h | ⟨⟨a'⟩⟩
    · exact ⟨0, h.elim⟩
    refine ⟨D₀ i (p a') / p a', fun a => ?_⟩
    obtain ⟨δ, d0, c', n, ν, hδ⟩ := fin k F f₀.fg τ t D₀ f₀ _ b
    obtain ⟨g', h_loc_15360, h⟩ := homogeneous_mem_span_of_degree_gt exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd dvd_of_locally_bounded_ratio finite_bound_of_analytic_condition pow exists_bounded_specializations f₀ finite_of_separating_valuations exists_iterate_stable_prime_subset complex_function_space preserves_sum_symplectic_forms gradient_eq_fderiv_sum tendsto_padic_of_pow_dvd_sub m0 sz P transcendence_basis_specialization_step eq (finrank k (span k (insert 1 (range t)) ^ (c' * (m + c + 1)) * map_aeval_eq_zero_of_ker_le k ν :))
    have n0 := p0 a'
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 (pol_113 (p a / p a') (integral_coordinate_specialization (((fg_span ((finite_range t).insert 1)).pow _).mul (coordinate_chart_fg ν))
      (mul_ne_zero (pow_ne_zero (m + c + 1) d0) (mul_ne_zero h_loc_15360 (pow_ne_zero (finrank k (span k (insert 1 (range t)) ^ (c' * (m + c + 1)) * map_aeval_eq_zero_of_ker_le k ν :)) n0))) fun s hs => by
        obtain ⟨s', e⟩ := Nat.exists_eq_add_of_le hs
        convert hδ m c _ (h a a' s s' e.symm) using 1
        rw [e, pow_add (p a'), div_pow]
        field_simp))
    rw [← (eq_div_iff n0).1 hq, ← Algebra.smul_def, Derivation.map_smul, mul_smul_comm, div_mul_cancel₀ _ n0]
  have d1 : ∀ s y, block_diagonal_sum (.inl i) (j s (φ (z y))) = 0 := fun s y => (specialize_bivariate_coeffs_2.dual (.inl i) (.inr (s, y))).trans (by simp)
  refine trace_span_of_paired_scalars (j := fun a => j ((), a)) (θ := block_diagonal_sum (.inl i)) (μ := μ) (fun f => (exists_monomial_expansion_2 ind fun s => f s.2).imp fun Φ h y => by
    simpa [Fintype.prod_prod_type] using h fun s => y s.2) (fun s y => ?_) li ?_ a
  · have := fL.coefficient_property_of_finite_expansion
    have d2 : ∀ y, block_diagonal_sum (.inl i) (algebraMap F M (t y)) = if i = y then 1 else 0 := fun y => (specialize_bivariate_coeffs_2.dual (.inl i) (.inl y)).trans (by simp)
    exact (value_direct_sum_ge_log_card fL.dual ((j ((), s)).restrictScalars k) (block_diagonal_sum (.inl i)) y).trans (by simp [d1, d2])
  · rw [exists_integral_commutator_expansion, Fintype.prod_unique] at eq
    refine (congrArg (block_diagonal_sum (.inl i)) eq.symm).trans (Eq.trans ?_ (congrArg (μ • ·) eq))
    beta_reduce
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, map_coefficients_of_algebra_compatibility (φ := (matrices_over_subring φ j).val) exists_homogeneous_of_bounded_polynomial fK' h_arg_8981 (block_diagonal_sum (.inl i)) (fun s => d1 s.1 s.2), (f₀.exists_valuation_adapted_coordinates specialize_bivariate_coeffs_2 _).1, hμ, smul_zero, zero_add, smul_eq_mul, mul_comm]
end UniformBounds_1.ValuationBasis_1

open IntermediateField GT ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Submodule Set UniformBounds_1 in
theorem UniformBounds_1.ValuationBasis_1.valuation_bound_of_extension (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) : UniformBounds_1.general_type_descent_of_valuation_comparison := by
  intro exists_homogeneous_of_bounded_polynomial dvd_of_locally_bounded_ratio finite_bound_of_analytic_condition rel exists_ring_model_of_product_independence pow fin den exists_bounded_specializations wp k F L _ _ _ _ _ _ _ _ K _ _ φ _ coordinate_bound_of_growth arithmetic_parameter_bound_3 pol_113 complex_function_space preserves_sum_symplectic_forms gradient_eq_fderiv_sum W gt
  classical
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k F
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k K
  obtain ⟨exists_iterate_stable_prime_subset, -⟩ := exists_ring_model_of_product_independence.1 k F L K φ complex_function_space preserves_sum_symplectic_forms gradient_eq_fderiv_sum
  obtain ⟨τ, _, t, tt⟩ := GeneratedSubfields.exists_finite_transcendence_basis arithmetic_parameter_bound_3
  obtain ⟨κ, _, y, ty⟩ := GeneratedSubfields.exists_finite_transcendence_basis gt.1
  obtain ⟨σ, _, z, tendsto_padic_of_pow_dvd_sub⟩ := GeneratedSubfields.exists_finite_transcendence_basis complex_function_space
  have t' := (GeneratedSubfields.theta_congruence_of_odd_level φ tendsto_padic_of_pow_dvd_sub gradient_eq_fderiv_sum.1 gradient_eq_fderiv_sum.2).isTranscendenceBasis_iff_isAlgebraic.2 (GeneratedSubfields.hypersurface_bound_of_jacobian φ tendsto_padic_of_pow_dvd_sub gradient_eq_fderiv_sum.1)
  have := GeneratedSubfields.hypersurface_bound_of_jacobian (F := W) (AlgHom.id F L) t' (top_unique fun a _ => subset_adjoin _ _ ⟨a, rfl⟩)
  obtain ⟨s, hs, residue_approximation_of_discrete_norm⟩ := exists_isTranscendenceBasis_subset (R := W) (range (AlgHom.id F L ∘ φ ∘ z))
  have := ((finite_range _).subset hs).fintype
  have := Fintype.ofFinite τ
  have := Fintype.ofFinite κ
  obtain ⟨ε⟩ := Cardinal.eq.1 ((is_transcendence_basis_tower ty residue_approximation_of_discrete_norm).cardinalMk_eq_trdeg.trans t'.cardinalMk_eq_trdeg.symm)
  have fL : extension_valuation_condition F L := by
    obtain ⟨T, e⟩ := complex_function_space
    have e' : adjoin F (φ '' T) = ⊤ := top_unique (gradient_eq_fderiv_sum.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun a => IntermediateFieldGenerators_1.tensor_map_of_pure_tensor_formula φ T a (e.ge trivial))))
    exact show (⊤ : IntermediateField F L).FG from e' ▸ fg_adjoin_of_finite (F := F) (T.finite_toSet.image φ)
  have inv_mem_and_exists_lift : GeometricReductionHypotheses F W := fun a h => IntermediateField.mem_bot.2 ((IntermediateField.mem_bot.1 (exists_iterate_stable_prime_subset a h.algebraMap)).imp fun _ => Subtype.ext)
  obtain ⟨D₀, f₀⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial arithmetic_parameter_bound_3 tt
  obtain ⟨derivation_y_eq, exists_map_of_commuting_action⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial gt.1 ty
  obtain ⟨D, finite_of_separating_valuations⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial fL (show IsTranscendenceBasis F (φ ∘ z ∘ ε) from t'.comp_equiv ε)
  obtain ⟨D', f'⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial fL (is_transcendence_basis_tower ty residue_approximation_of_discrete_norm)
  obtain ⟨lie_word_valuation_family, specialize_bivariate_coeffs_2⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial (extension_valuation_condition.trans arithmetic_parameter_bound_3 fL) (is_transcendence_basis_tower tt finite_of_separating_valuations.tb)
  obtain ⟨m, m0, c, l, r, b, ψ, ⟨-, li, top⟩, H⟩ := exists_uniform_witnesses exists_homogeneous_of_bounded_polynomial rel wp coordinate_bound_of_growth F W τ κ t y derivation_y_eq arithmetic_parameter_bound_3 tt exists_map_of_commuting_action inv_mem_and_exists_lift gt
  have complex_block_matrix := pow_ne_zero m (wei_130 exists_homogeneous_of_bounded_polynomial finite_of_separating_valuations f').1
  have hW := fun i => completion_limit_of_lie_relations (lie_word_valuation_family (.inl i)) (fun c => ((f₀.exists_valuation_adapted_coordinates specialize_bivariate_coeffs_2 c).1 i).symm ▸ W.algebraMap_mem _) complex_block_matrix top (flat (b := b) (c := c) exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd dvd_of_locally_bounded_ratio finite_bound_of_analytic_condition pow exists_bounded_specializations f₀ finite_of_separating_valuations exists_iterate_stable_prime_subset complex_function_space preserves_sum_symplectic_forms gradient_eq_fderiv_sum (tendsto_padic_of_pow_dvd_sub.comp_equiv ε) m0
    (fun Λ _ _ => (H Λ).imp fun g h => ⟨h.1, _, fun M _ _ _ _ j P block_diagonal_sum f O bounded_complexity_of_uniform_implication => size f₀ exists_homogeneous_of_bounded_polynomial rel pow gt.1 inv_mem_and_exists_lift exists_iterate_stable_prime_subset ty residue_approximation_of_discrete_norm finite_of_separating_valuations (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨i, e⟩ := hs a.2
      exact ⟨ε.symm i, by simpa using e⟩) h.2 P f bounded_complexity_of_uniform_implication fun _ _ => IntermediateFieldBases_1.comap_dvr_or_range_integral O bounded_complexity_of_uniform_implication.1⟩) rel fin den pol_113
    ((li.map' W.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)).map' (LinearMap.mulLeft F _) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ complex_block_matrix))) specialize_bivariate_coeffs_2 i)
  have wed_100 : ∀ i a, lie_word_valuation_family (.inl i) (φ a) = 0 := fun i => map_coefficients_of_algebra_compatibility exists_homogeneous_of_bounded_polynomial complex_function_space (tendsto_padic_of_pow_dvd_sub.comp_equiv ε) _ fun a => (specialize_bivariate_coeffs_2.dual (.inl i) (.inr a)).trans (by simp)
  have le : adjoin F (φ '' (W.restrictScalars k).comap φ) ≤ W := adjoin_le_iff.2 (image_preimage_subset _ _)
  refine ⟨(W.restrictScalars k).comap φ, le.antisymm' fun w hw => ?_⟩
  obtain ⟨T, p, q, e, n⟩ := IntermediateFieldGenerators_1.rep φ gradient_eq_fderiv_sum.1 w
  refine ratio_mem_intermediate_field hW wed_100 le (fun a ha h => ?_) hw T _ _ (fun _ _ => ⟨IntermediateField.algebraMap_mem _ _, IntermediateField.algebraMap_mem _ _⟩) e n
  letI := φ.toRingHom.toAlgebra
  have : IsScalarTower k K L := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have sum_vanishes_iff_on_uniqueness_sets : adjoin K (range (IsScalarTower.toAlgHom k F L)) = ⊤ := top_unique fun v _ => (gradient_eq_fderiv_sum.1.ge.trans ((adjoin_le_iff (T := (adjoin K (range (IsScalarTower.toAlgHom k F L))).toSubfield.toIntermediateField
    fun c => subset_adjoin K _ ⟨c, rfl⟩)).2 (range_subset_iff.2 fun a => (adjoin K (range (IsScalarTower.toAlgHom k F L))).algebraMap_mem a))) trivial
  have conjugate_field_at : IsTranscendenceBasis K (algebraMap F L ∘ t) := (GeneratedSubfields.valuation_bound_theta_conjugation tendsto_padic_of_pow_dvd_sub t'.1 tt.1).isTranscendenceBasis_iff_isAlgebraic.2 (GeneratedSubfields.hypersurface_bound_of_jacobian (IsScalarTower.toAlgHom k F L) tt sum_vanishes_iff_on_uniqueness_sets)
  obtain ⟨E, even_coordinate_form⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial (extension_valuation_condition.top K specialize_bivariate_coeffs_2.fg) conjugate_field_at
  have rr := (rel k K L _ τ _ lie_word_valuation_family E Function.Embedding.inl specialize_bivariate_coeffs_2 even_coordinate_form (by
    rintro (i | i) h
    exacts [(h ⟨i, rfl⟩).elim, ⟨_, rfl⟩])).1
  obtain ⟨a', rfl⟩ := IntermediateField.mem_bot.1 ((exists_ring_model_of_product_independence.1 k K L F _ arithmetic_parameter_bound_3 pol_113 ⟨sum_vanishes_iff_on_uniqueness_sets, conjugate_field_at.cardinalMk_eq_trdeg.symm.trans tt.cardinalMk_eq_trdeg⟩).1 a (IndependentFieldGenerators.algebraic_relation_of_cofinite_specializations even_coordinate_form fun i => (rr i a).symm.trans (h i)))
  exact subset_adjoin F _ ⟨a', ha, rfl⟩
