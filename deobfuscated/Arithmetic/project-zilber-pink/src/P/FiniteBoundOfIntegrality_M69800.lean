import P.DistLeOfRareResidueError_M13224
import P.RowMatrixSubmodule_M84336
import P.AffineLieMorphismOfTorsionFixed_M66426

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.Adj_101
open Matrix Polynomial NumberField
open E (Equ_100)
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition)
open W (aeval_eq_zero_iff_of_prime_relation)
open polynomial_differentiation_condition_1 (com_124)
theorem finite_bound_of_integrality (hO : indexed_polynomial_row.irreducibility_polynomial_measure_condition) (hE : intermediate_field_matrix_condition_4) (hA : integral_field_condition) : PolynomialMethods.number_field_polynomial_bound.matrix_submodule_generation := by
  rintro hC D R₀ valuation_filtration_piece h_loc_14320 definable_vector_combination _ h_le_7118 ⟨eq_zero_of_forall_lie_eq_zero, _, hT⟩ ⟨nat_matrix_to_real, _, hR⟩ hf
  have fx : ∀ (F : Equ_100) [FiniteDimensional ℚ F] z, (∀ σ : InvariantTensorStabilizer, characters_agree_on_domain F σ (.refl ℂ) → σ z = z) → z ∈ F := fun _ _ _ => AnalyticFieldExtensions_3.mem_subfield_of_fixed_by_aut
  obtain ⟨q₀, _, q0, hC⟩ : ∃ q ≤ PolynomialMethods.A 4 R₀, PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares (fun h : indexed_polynomial_row.uniform_modulus_separating_integer_span => h D.n) q := ⟨_, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, hC D.n⟩
  obtain ⟨⟨continuous_dbar_norm_sq_sum, _, hD⟩, coordinate_transform, h_le_5680, hB⟩ := hf ((D.n + q₀ + 1) ^ (D.n + q₀ + 1)) (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  replace definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece := le_trans definable_vector_combination h_le_7118
  refine ⟨coordinate_transform, h_le_5680, (((eq_zero_of_forall_lie_eq_zero + 2) * nat_matrix_to_real + 2) * continuous_dbar_norm_sq_sum + 2) * coordinate_transform + ((eq_zero_of_forall_lie_eq_zero + 2) * nat_matrix_to_real + (((eq_zero_of_forall_lie_eq_zero + 2) * nat_matrix_to_real + 2) * continuous_dbar_norm_sq_sum + 2) * coordinate_transform) + 1, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun y U B am exi_145 homogeneous_relation_matrix => ?_⟩
  obtain ⟨x, 𝔱, δ, tr, le⟩ := hT y U B am exi_145 homogeneous_relation_matrix
  obtain ⟨R, q, hq, definable_coordinate_bounds, dg, derivation_residue_set⟩ := hR _ _ _ _ _ _ _ tr
  obtain ⟨P0, r1, r2⟩ := roots_mul_cyclotomic_factor (minpoly.ne_zero_of_finite ℚ δ) q0 derivation_residue_set
  obtain ⟨M, leibniz_defect_le_1⟩ : ∃ M : Equ_100, M = .adjoin ℚ ((minpoly ℚ δ * (X ^ q₀ - C 1)).rootSet ℂ) := ⟨_, rfl⟩
  obtain ⟨⟨S, logarithmic_error_bound_1, hS⟩, fd, rk, cm⟩ := exists_bounded_conjugate_fields (d := D.n + q₀) P0 (natDegree_mul_le.trans (by
    rw [natDegree_X_pow_sub_C]; omega)) definable_coordinate_bounds.pt.2.1 r2 leibniz_defect_le_1
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ q₀ := ⟨_, Complex.isPrimitiveRoot_exp q₀ q0.ne'⟩
  have h_mem_2060 : ζ ∈ M := leibniz_defect_le_1 ▸ IntermediateField.subset_adjoin _ _ ((r1 ζ).2 (.inr hζ.pow_eq_one))
  have h_loc_20385 (j) : matrix_defined_over_coordinates M (R.π j) := fun a c => leibniz_defect_le_1 ▸ IntermediateField.adjoin.mono ℚ _ _ (fun z m => (r1 z).2 (.inl m)) ((definable_coordinate_bounds.pr j).2.2.1 a c)
  have h_loc_1633 := hζ.ne_zero q0.ne'
  have h_loc_21138 (k : ℤ) : IsIntegral ℤ (ζ ^ k) := IsIntegral.of_pow q0 (by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]; exact isIntegral_one)
  obtain ⟨F, h_loc_24023, mF⟩ : ∃ F : Equ_100, F ≤ M ∧ ∀ z, z ∈ F ↔ z ∈ M ∧ star z = z := ⟨M ⊓ RingOperationFiltration, inf_le_left, fun _ => Iff.rfl⟩
  have definable_generated_function_algebra {A : transform_compatible D.n ℂ} (p : matrix_defined_over_coordinates M A) (r : A.map (starRingAut : InvariantTensorStabilizer) = A) : matrix_defined_over_coordinates F A := fun a c => (mF _).2 ⟨p a c, congrFun (congrFun r a) c⟩
  haveI : FiniteDimensional ℚ F := .of_injective (IntermediateField.inclusion h_loc_24023).toLinearMap (IntermediateField.inclusion h_loc_24023).injective
  haveI : NumberField F := ⟨⟩
  haveI : NumberField M := ⟨⟩
  have πs (j) : (R.π j).map (starRingAut : InvariantTensorStabilizer) = R.π (R.polynomial_family_relation_of_det_bound j) := (definable_coordinate_bounds.pr j).2.2.2.2.1
  have valuation_extension_of_weighted_sequences : exists_uniform_bound_of_small_sq_integral 𝔱 ≤ exists_uniform_bound_of_small_sq_integral U := Submodule.span_mono (Set.image_mono le)
  have exists_subst_hom_preserving_constant {a} (m : a ∈ exists_uniform_bound_of_small_sq_integral U) := projection_zero_or_mem R (fun s p => lie_subspace_of_subobject am.2.1 s (valuation_extension_of_weighted_sequences p)) m
  obtain ⟨i⟩ : Nonempty (Fin R.m) := not_isEmpty_iff.1 fun e => h_loc_14320.1 (sub_mem_of_equal_images Complex.ofRealHom (((finite_scale_index.L.eq_zero_of_ad_eq_zero D.mem
    (matrix_ext_of_eval_eq fun a => ((R.isolate_weight_component _ (coordinate_estimate_bound R le_rfl e.elim)).1 _ (coordinate_estimate_bound R le_rfl e.elim)).trans (zero_mulVec a).symm))).trans (torsion_valuation_of_unit_order _).symm))
  obtain ⟨ε, hε, e1, e2, spe_100⟩ := exists_eigenprojector R D.mem i
  have h_loc_1502 {j} (h : ε *ᵥ R.z j = R.z j) : ε * R.π j = R.π j := matrix_ext_of_eval_eq fun a => by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((R.dec a).2 j)
    rw [← mulVec_mulVec, ← ht, mulVec_smul, h]
  have finite_prime_condition_of_max_valuation_diff (σ : InvariantTensorStabilizer) (g : characters_agree_on_domain F σ (.refl ℂ)) : ε * ε.map σ = ε := (spe_100 _ (valuation_compatible_homogeneous σ hε) 1 (by
    have p : (R.π i + R.π (R.polynomial_family_relation_of_det_bound i)) *ᵥ R.z i = R.z i := by
      rw [add_mulVec, (R.proj_comp_smul_add i).2.1, (R.proj_comp_smul_add i).2.2.1 _ fun e => by have := root_entry_neg R i i; rw [e, (R.co i).2.1] at this; omega, add_zero]
    have r : (R.π i + R.π (R.polynomial_family_relation_of_det_bound i)).map σ = R.π i + R.π (R.polynomial_family_relation_of_det_bound i) := map_eq_of_agree_on_coordinates (definable_generated_function_algebra (A := R.π i + R.π (R.polynomial_family_relation_of_det_bound i)) (fun a c => add_mem (h_loc_20385 _ a c) (h_loc_20385 _ a c)) (by
      rw [Matrix.map_add _ (map_add _), πs, πs, root_negation_involutive R i, add_comm])) g
    rw [one_smul, ← p, mulVec_mulVec, ← r, ← local_number_field_estimate, mul_add, h_loc_1502 e1, h_loc_1502 e2])).trans (one_smul _ _)
  obtain ⟨D₁, Y, n1, hY, ⟨b⟩⟩ := hB F ε ⟨inferInstance, fun z m σ => ⟨(mF _).2 ⟨(cm z (h_loc_24023 m) σ).1, by
      rw [← (cm z (h_loc_24023 m) σ).2, ((mF z).1 m).2]⟩, ((mF z).1 m).2⟩⟩ ((LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion h_loc_24023).toLinearMap) (IntermediateField.inclusion h_loc_24023).injective).trans rk)
    (fun a c => fx F _ fun σ g => congrFun (congrFun (show ε.map σ = ε by
      rw [← finite_prime_condition_of_max_valuation_diff σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm, local_number_field_estimate, exists_polynomial_period_bound, denominator_matrices_commute D (valuation_compatible_homogeneous σ hε) hε, finite_prime_condition_of_max_valuation_diff σ g,
        finite_prime_condition_of_max_valuation_diff σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm]) a) c) (finite_prime_condition_of_max_valuation_diff _ characters_agree_refl)
    (fun z => (R.proj_comp_smul_add i).1 (by rw [← e1, z, zero_mulVec])) hε fun ω c => (commutes_projector_and_preserves_eigenline R (fun s _ => c s) i).2.imp (spe_100 ω c)
  have valuation_subring_coordinate_criterion {A : transform_compatible D.n ℂ} {u : Fin R.m → ℤ} (p : ∀ s ∈ exists_uniform_bound_of_small_sq_integral 𝔱, A *ᵥ s = s) (h : ∀ j, A *ᵥ R.z j = ζ ^ u j • R.z j) : inv_smul_labelled_row_array q A := fun a c => by
    rw [eq_one_add_sum_eigenprojections R p h, smul_add]
    refine IsIntegral.add ((isIntegral_natCast q).mul ?_) (matrix_valuation_sum (fun j _ a c => ?_) a c)
    · rw [one_apply]; split_ifs; exacts [isIntegral_one, isIntegral_zero]
    · rw [smul_comm]; exact ((h_loc_21138 _).sub isIntegral_one).mul ((definable_coordinate_bounds.pr j).2.1 a c)
  have : ∀ j, ∃ A : growth_subalgebra D₁.n, (D₁.Hom D₁ A.1 ∧ polynomial_ideal_point_set_condition (Y * (q * Y)) A.1) ∧ ∀ a, (a ∈ U → A.1 *ᵥ finite_type_countable_fibre_relations ℚ b.ι *ᵥ a = finite_type_countable_fibre_relations ℚ b.ι *ᵥ a) ∧
      (A.1 *ᵥ finite_type_countable_fibre_relations ℚ b.ι *ᵥ a = finite_type_countable_fibre_relations ℚ b.ι *ᵥ a → R.π j *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = 0 ∨ R.z j ∈ exists_uniform_bound_of_small_sq_integral U) := fun j => by
    obtain ⟨ν, n1, power_growth_estimate_of_le_pow⟩ : ∃ ν, (R.z j ∉ exists_uniform_bound_of_small_sq_integral U → ¬ (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · j)) ∧ ∀ k, R.z k ∈ exists_uniform_bound_of_small_sq_integral U → (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · k) := by
      by_cases h : R.z j ∈ exists_uniform_bound_of_small_sq_integral U
      · exact ⟨0, fun n => absurd h n, fun _ _ => by simp⟩
      · refine (hC _ (projector_data_mono R) (fun j k => R.A k j) _ j (fun j k => ((R.co k).2.2 j).2) (mt (hO _ _ _ R _ ⟨_, D.mem⟩ (lie_subspace_of_subobject am.2.1)
          (fun k m => (exists_subst_hom_preserving_constant (mul_vec_mem_of_span starRingAut m) _).resolve_left ?_) j) h)).imp fun ν p => ⟨fun _ => p.1, p.2⟩
        rw [← πs, ← aeval_preserves_congruence, (R.proj_comp_smul_add k).2.1, ← torsion_valuation_of_unit_order (starRingAut : InvariantTensorStabilizer)]; exact mt (sub_mem_of_equal_images _) (R.proj_comp_smul_add k).1
    obtain ⟨t, g, t1, t2⟩ := exists_diagonal_weight_action R ν h_loc_1633
    have h_mem_1071 : ∀ s ∈ exists_uniform_bound_of_small_sq_integral U, t.1 *ᵥ s = s := fun s m => coordinate_estimate_bound R (W := LinearMap.eqLocus t.1.mulVecLin .id) t1 fun k =>
      (exists_subst_hom_preserving_constant m k).imp_right fun p => (t2 k).trans (by rw [(hζ.zpow_eq_one_iff_dvd _).2 (power_growth_estimate_of_le_pow k p), one_smul]; rfl)
    obtain ⟨A, u⟩ := (hE _ _ _ _ _ b hε).2.1 t g (by
      rw [eq_one_add_sum_eigenprojections R t1 t2]
      refine definable_generated_function_algebra (fun a c => add_mem (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) ?_) ?_
      · rw [Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (sub_mem (zpow_mem h_mem_2060 _) (one_mem _)) (h_loc_20385 k a c)
      · rw [Matrix.map_add _ (map_add _), supported_monomial_degree_bound]
        refine congrArg _ ((map_sum (starRingAut : InvariantTensorStabilizer).mapMatrix _ _).trans ((Finset.sum_congr rfl fun k _ => Matrix.ext fun a c => ?_).trans
          (Equiv.sum_comp (root_negation_involutive R).toPerm _)))
        have := congrFun (congrFun (πs k) a) c
        simp [← this, root_entry_neg, dotProduct, ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one q0.ne')])
    have fU : ∀ s ∈ exists_uniform_bound_of_small_sq_integral U, com_124 A.1 *ᵥ com_124 (finite_type_countable_fibre_relations ℚ b.ι) *ᵥ s = com_124 (finite_type_countable_fibre_relations ℚ b.ι) *ᵥ s := fun s m => vec_eq_of_conjugate_products b fun σ => by
      rw [mulVec_mulVec, up b u, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, matrix_factor_eq_of_mul_eq, ← local_number_field_estimate, ← (mem_weight_space_iff.1 g).2 _ hε, ← stabilizer_comp_symm σ s, ← aeval_preserves_congruence, ← aeval_preserves_congruence,
        ← mulVec_mulVec, h_mem_1071 _ (mul_vec_mem_of_span σ.symm m)]
    have rc {k l} (C : Matrix (Fin k) (Fin l) ℚ) (w) : Complex.ofRealHom ∘ aeval_eq_zero_iff_of_prime_relation C w = com_124 C *ᵥ (Complex.ofRealHom ∘ w) :=
      (aeval_preserves_congruence _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
    have distinguished_field_element_1 := b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1.2.2.2.1 y am.1
    refine ⟨A, ⟨(((hA D₁).1 A u.1).2.1.1 (((hA D₁).1 A u.1).2.2 ⟨_, distinguished_field_element_1, ?_⟩)).2.2, matrix_denominator_of_inverse b u definable_coordinate_bounds.pt.2.1 (valuation_subring_coordinate_criterion t1 t2)
      (valuation_subring_coordinate_criterion (u := fun k => -(ν ⬝ᵥ (R.A · k))) (fun s m => mem_iff_fixed.1 (inv_mem (mem_iff_fixed.2 (t1 s m)))) fun k => ?_)⟩,
      fun a => ⟨fun m => sub_mem_of_equal_images (Rat.castHom ℂ) (by rw [aeval_preserves_congruence, aeval_preserves_congruence]; exact fU _ (rat_cast_mem_iff.2 m)), fun e => or_iff_not_imp_right.2 fun n => ?_⟩⟩
    · rwa [sub_mem_of_equal_images Complex.ofRealHom (x := aeval_eq_zero_iff_of_prime_relation A.1 (aeval_eq_zero_iff_of_prime_relation _ y)) (y := aeval_eq_zero_iff_of_prime_relation _ y) (by
        rw [rc, rc]
        exact fU _ (finite_scale_index.L.mem_cell_iff_scaled_bounds.2 fun φ => finite_scale_index.L.mem_real_span_of_rational_duals.1 am.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))]
    · rw [_root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ h_loc_1633), ← mulVec_smul, ← t2, mulVec_mulVec, t.inv_mul, one_mulVec]
    · have e' : t.1 *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = ε *ᵥ (Rat.castHom ℂ ∘ a) := by
        have p : b.J' * com_124 (finite_type_countable_fibre_relations ℚ b.ι) = ε := matrix_factor_eq_of_mul_eq b (.refl ℂ)
        rw [← p, ← mulVec_mulVec, mulVec_mulVec _ t.1, ← u.2, ← mulVec_mulVec]
        exact congrArg _ (by have := congrArg (Rat.castHom ℂ ∘ ·) e; simp only [aeval_preserves_congruence] at this; exact this)
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 ((R.dec (ε *ᵥ (Rat.castHom ℂ ∘ a))).2 j)
      have := congrArg (R.π j *ᵥ ·) e'
      simp only [mulVec_mulVec _ (R.π j) t.1] at this
      rw [← (commutes_projector_and_preserves_eigenline R (fun s m => by rw [(mem_weight_space_iff.1 g).1, t1 s m]) j).1, ← mulVec_mulVec, ← hs, mulVec_smul, t2, smul_comm] at this
      rw [← hs]
      exact by_contra fun z => n1 n ((hζ.zpow_eq_one_iff_dvd _).1 (smul_left_injective ℂ z (this.trans (one_smul _ _).symm)))
  choose A a1 a2 using this
  have eval_eq_zero_of_aeval_eq_zero_of_indep := b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1
  have h1 := exists_uniform_valuation_bound_of_is_algebraic le_rfl hq
  have pol_105 := b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1
  refine ⟨D₁, finite_type_countable_fibre_relations ℚ b.ι, Y, Y * (q * Y), R.m, fun j => (A j).1, b.eval_eq_zero_of_aeval_eq_zero_of_indep.1, n1, ⟨eval_eq_zero_of_aeval_eq_zero_of_indep.1.imp fun _ p => ⟨p.1, p.2.1.trans pol_105, p.2.2⟩, eval_eq_zero_of_aeval_eq_zero_of_indep.2⟩,
    add_mul_mul_le_pow h1 (exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic h1 (hD M F S q rk logarithmic_error_bound_1 h_loc_24023 hS)) hY), (a1 i).2.1, a1, fun a => ⟨fun m j => (a2 j a).1 m, fun h => rat_cast_mem_iff.1 ?_⟩,
    determinant_fiber_bound_1 b hE hA hε⟩
  have m := coordinate_estimate_bound R valuation_extension_of_weighted_sequences fun j => (a2 j a).2 (h j)
  obtain ⟨I, hI⟩ := exists_analytic_local_left_inverse eval_eq_zero_of_aeval_eq_zero_of_indep.2.1
  refine coordinate_estimate_bound R valuation_extension_of_weighted_sequences fun j => or_iff_not_imp_right.2 fun n => ?_
  rw [← one_mulVec (_ *ᵥ _), ← supported_monomial_degree_bound (Rat.castHom ℂ), ← hI, local_number_field_estimate, ← mulVec_mulVec]
  refine (congrArg _ (vec_eq_of_conjugate_products b fun σ => ?_)).trans (mulVec_zero _)
  have := (exists_subst_hom_preserving_constant (mul_vec_mem_of_span σ m) j).resolve_right n
  rw [aeval_preserves_congruence, mulVec_mulVec, ← (commutes_projector_and_preserves_eigenline R (fun s _ => valuation_compatible_homogeneous σ hε s) j).1, ← matrix_factor_eq_of_mul_eq b, show σ ∘ Rat.castHom ℂ ∘ a = Rat.castHom ℂ ∘ a from
    funext fun _ => map_ratCast σ _, ← mulVec_mulVec, ← mulVec_mulVec] at this
  exact this.trans (mulVec_zero _).symm
end finite_scale_index.finitary_prime_condition.Adj_101
namespace finite_scale_index.indexed_polynomial_row.MatrixSubmodules_5
open Matrix finite_scale_index.Z.Ari_100 differential_independence_3
open finite_scale_index.fib_100 (generated_le_of_subset inverse_action_action)
open finite_scale_index.analytic_on_complex_ball.P (matrix_mul_action_eq_comp_apply one_matrix_action)
open finite_scale_index.H (aeval_preserves_congruence)
open W (aeval_eq_zero_iff_of_prime_relation)
open SiegelGeometry.F (exists_valuation_comparison_family)
theorem intermediate_field_of_theta (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (ch : holds_after_finite_extension.differential_continuity_condition_36) (bounded_aeval_int : absolute_value_hypothesis) (al : alg_of_size_of_invariant_siegel_quot) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : SiegelGeometry.F.prime_level_subgroup_1) (p2 : SiegelGeometry.F.BinaryPolynomial_1) (re : weighted_pullback_of_analytic_tests) (exists_common_pullback_ring : prime_field_condition_10) (S : DerivationEmbeddingInvariance) :
    PolynomialMethods.number_field_polynomial_bound.prime_map_matrix_norm_bound S := by
  rintro D n valuation_filtration_piece cr definable_vector_combination h_arg_2232 _ ⟨c₁, _, ta⟩ ⟨c₂, _, r, z, exists_rational_intertwiner_of_weight_vanishing⟩
  have is_term_sum : W.valuative_differential_condition D := let ⟨_, _, _, _, _, _, _, _, d⟩ := cr; d.cut.exists_limit_polynomial_system.1
  obtain ⟨w₀, E₀, -⟩ := (exists_rational_intertwiner_of_weight_vanishing D 1 ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3) 3 is_term_sum (by omega) ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, rank_one.trans (Fintype.card_fin _), fun x => by simp, fun y m => Set.mem_of_eq_of_mem (one_action_eq y) m, by
    push_cast; omega, fun v _ => Submodule.subset_span ⟨1, v, fun _ => by simp, by simp⟩⟩ three_pos dvd_rfl (by omega)).1
  have h_le_5693 : ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3 + 2) ^ c₂ ≤ PolynomialMethods.A 9 valuation_filtration_piece := by
    have := PolynomialMethods.NumberFieldPolynomials_5.abs_det_le_of_expression_bound definable_vector_combination h_arg_2232
    exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination
  generalize ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3 + 2) ^ c₂ = Δ at E₀ h_le_5693
  refine ⟨Δ + (3 + c₁ * 2) * D.n ^ 2 + (2 * n * w₀ + (c₁ + 3) * c₂) * W.differential_anticommutes_with_action D ^ 2, by
    have := (le_self_add.trans E₀.pos.2.2.2.2).trans h_le_5693
    have := h_arg_2232.1
    have := (PolynomialMethods.number_field_polynomial_bound.B.differential_index_le_dimension D).trans this
    exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun y U B M₀ a d homogeneous_relation_matrix m0 ad_cube_apply_eq_ad_apply => ?_⟩
  obtain ⟨D₁, ι, X, N, s, τ, s₁, n₁, eval_eq_zero_of_aeval_eq_zero_of_indep, sz, is_compatible_lie_extension, ht, hU, ex⟩ := ta y U B a d homogeneous_relation_matrix
  obtain rfl : U = exists_simple_lie_algebra_realization ι τ := Submodule.ext fun v => (hU v).trans mem_stabilizer_of_le.symm
  obtain ⟨w, E, -⟩ := (exists_rational_intertwiner_of_weight_vanishing D₁ ι (X + 3) 3 s₁ (by omega) ⟨eval_eq_zero_of_aeval_eq_zero_of_indep.1.imp fun _ p => ⟨p.1, by omega, p.2.2⟩, eval_eq_zero_of_aeval_eq_zero_of_indep.2.1, eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1, eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.1,
    eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.2.1.trans (by push_cast; omega), eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.2.2⟩ three_pos dvd_rfl (by omega)).1
  obtain ⟨e, j, e0, en, eventually_eq_of_equal_invariants, re⟩ := re D D₁ ι X X is_term_sum s₁ eval_eq_zero_of_aeval_eq_zero_of_indep
  obtain ⟨c, -⟩ := ch D₁
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * N ^ 2 * M₀ := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have lie_word_functional_list : 3 ∣ M := hM ▸ ad_cube_apply_eq_ad_apply.mul_left _
  obtain ⟨_, θ, 𝒯, b⟩ := bounded_aeval_int D M M0 lie_word_functional_list
  obtain ⟨K, G⟩ := exists_projective_graded_generators b
  have A := al D M _ θ 𝒯 M0 lie_word_functional_list b
  have I := fun j => ordered_family_iso_of_lift (ht j).2.2.1.isUnit (ht j).1.1 (ht j).1.2
  have l : ∀ j, ∀ γ ∈ D₁.norm_kronecker_eq_mul M, ∃ β ∈ D₁.norm_kronecker_eq_mul 3, τ j * inv_height_bound_iff_mul_mem γ = inv_height_bound_iff_mul_mem β * τ j := fun j γ g => by
    obtain ⟨P, P', p, p'⟩ := (ht j).2.2.2
    obtain ⟨S, s1, s2⟩ := affine_relation_arithmetic_action (I j) ⟨_, p.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩ ⟨_, p'.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
      ⟨_, hM⟩ (exists_entry_sub_one_eq_mul g)
    obtain ⟨β, evr_100, blm_100⟩ := exists_witness_of_equiv_pullbacks (ordered_family_iso_mul_1 (ordered_family_iso_mul_1 (I j) (congruence_subgroup_decomposition g)) (ordered_family_iso_inv (I j))) s1 s2
    exact ⟨β, evr_100, by rw [blm_100, nonsing_inv_mul_cancel_right _ _ (is_unit_det_of_ordered_family_iso (I j))]⟩
  obtain ⟨T, u, v⟩ := exists_equations_for_integral_candidates I l cn c E lie_word_functional_list
  have im := eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.1
  have up : ∀ β ∈ D.norm_kronecker_eq_mul M, ∃ β₁ ∈ D₁.norm_kronecker_eq_mul 3, (∀ x, aeval_eq_zero_iff_of_prime_relation ι (arithmeticAction_1 β x) = arithmeticAction_1 β₁ (aeval_eq_zero_iff_of_prime_relation ι x)) ∧ ∀ j, ∃ ε ∈ D₁.norm_kronecker_eq_mul 3, ∀ x,
      aeval_preserves_congruence D₁ (τ j) (arithmeticAction_1 β₁ x) = arithmeticAction_1 ε (aeval_preserves_congruence D₁ (τ j) x) := fun β g => by
    obtain ⟨β₁, p, q⟩ := ex M M0 lie_word_functional_list β g
    refine ⟨β₁, generated_le_of_subset lie_word_functional_list p, fun x => ?_, fun j => (l j β₁ p).imp fun ε t => ⟨t.1, fun x => ?_⟩⟩
    · rw [← eval_mul_arithmetic_action, ← eval_mul_arithmetic_action]
      exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) ((L.matrix_transform_mul_1 _ _).symm.trans ((congrArg exists_positive_trace_ratio q).trans (L.matrix_transform_mul_1 _ _)))).trans
        (mulVec_mulVec _ _ _).symm)
    · rw [← eval_mul_arithmetic_action, ← eval_mul_arithmetic_action, ← paired_matrix_action_mul, t.2, paired_matrix_action_mul]
  have h := fixed_of_equivariant_map.1 a.2.2
  have ws := (affine_lie_morphism_of_torsion_fixed eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1 I a.1 (im y a.1) h).2
  have finite_type_countable_fibre_relations : ∀ x, x ∈ {x ∈ D.X | ∀ f ∈ (fun f x => j x ^ (w + w) * f (aeval_eq_zero_iff_of_prime_relation ι x)) '' T, f x = 0} ↔ x ∈ D.X ∧ aeval_eq_zero_iff_of_prime_relation ι x ∈ integral_matrix_candidates τ := fun x =>
    and_congr_right fun m => by
      rw [← v, Set.forall_mem_image]
      exact ⟨fun p => ⟨im x m, fun f q => (mul_eq_zero.1 (p q)).resolve_left (pow_ne_zero _ (eventually_eq_of_equal_invariants x m))⟩,
        fun p f q => mul_eq_zero_of_right _ (p.2 f q)⟩
  obtain ⟨t1, t2⟩ := A ⊤ D.y₀ ⟨analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients, fun _ _ _ _ => trivial, fun _ _ => L.mem_derivation_residue_set_top⟩
  rw [show mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact rescaled_vector_mem g n.1)
    fun y n => mem_orbit_closure_of_mem ⟨n, L.mem_derivation_residue_set_top⟩] at t1 t2
  replace t2 : SiegelGeometry.F.dim D.X (exists_valuation_comparison_family θ) D.X = W.differential_anticommutes_with_action D := by rw [t2, IsHypersurfacePresentation.dyadic_quadratic_valuation_bound, inf_eq_right.2 fun _ _ => L.mem_derivation_residue_set_top]; rfl
  obtain ⟨-, -, -, wei_121, wd⟩ := E.pos
  refine fun k => local_bound_mono (exists_common_pullback_ring _ _ _ θ 𝒯 _ K G _ _ (e * (w + w)) w₀ (Δ * M ^ D.n ^ 2) _ t1 (fun k f a => by_contra fun n => ?_)
    (Set.image_subset_iff.2 fun f q => re _ (generated_le_of_subset lie_word_functional_list) _ (generated_le_of_subset lie_word_functional_list) (ex M M0 lie_word_functional_list) _ f (u q)) (by positivity) E₀.pos.2.2.2.1
    (fun y n => ?_) k) (analytic_tests_antitone (generated_le_of_subset ⟨_, hM.trans (mul_comm _ _)⟩)) (fun x m => ⟨_, ⟨(A _ _ (L.lie_compatible_of_small_range a)).2,
      ⟨(A _ _ (L.lie_compatible_of_small_range a)).1, ?_⟩, fun W ⟨sigma_mem_subring, le⟩ ge => ?_⟩, mem_orbit_closure_of_mem m⟩) (Nat.mul_le_mul_right _ ?_)
  · refine (E₀.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
      (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
    rw [t2]; exact Nat.lt_succ_self _
  · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z D 3 y = 0 => (E₀.exists_nilpotent_stabilizer y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
    exact ⟨_, analytic_tests_antitone (generated_le_of_subset lie_word_functional_list) (E₀.exists_valuation_comparison_family a), a0⟩
  · rintro _ ⟨β, g, x, n, rfl⟩
    obtain ⟨β₁, p, q, t⟩ := up β g
    refine (finite_type_countable_fibre_relations _).2 ⟨rescaled_vector_mem g n.1, im _ (rescaled_vector_mem g n.1), fun j => ?_⟩
    obtain ⟨ε, t1, t2⟩ := t j
    exact ⟨ε * β₁⁻¹, mul_mem t1 (inv_mem p), by rw [q, t2, (ws.subset n).2, matrix_mul_action_eq_comp_apply, inverse_action_action]⟩
  · haveI : Countable (transform_compatible D₁.n ℤ) := inferInstanceAs (Countable (Fin D₁.n → Fin D₁.n → ℤ))
    haveI : Countable (matrix_transformation_group D₁.n) := Units.val_injective.countable
    obtain ⟨_, ⟨γ, ⟨g, -⟩, rfl⟩, sub⟩ := lie_102 ad_mul_vec_eq_inclusion_mul_ad_mul_projection p2 b.model sigma_mem_subring ((Set.to_countable {γ : Fin s → matrix_transformation_group D₁.n | (∀ j, γ j ∈ D₁.norm_kronecker_eq_mul 3) ∧
        ∃ y ∈ D.X, ∀ j, aeval_preserves_congruence D₁ (inv_height_bound_iff_mul_mem (γ j) * τ j) (aeval_eq_zero_iff_of_prime_relation ι y) = aeval_eq_zero_iff_of_prime_relation ι y}).image fun γ => mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M)
          {y ∈ D.X | ∀ j, aeval_preserves_congruence D₁ (inv_height_bound_iff_mul_mem (γ j) * τ j) (aeval_eq_zero_iff_of_prime_relation ι y) = aeval_eq_zero_iff_of_prime_relation ι y}) (by
      rintro _ ⟨γ, ⟨g, y, n, e⟩, rfl⟩
      obtain ⟨p, q⟩ := affine_lie_morphism_of_torsion_fixed eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1 (fun j => ordered_family_iso_mul_1 (congruence_subgroup_decomposition (g j)) (I j)) n (im y n) e
      beta_reduce
      rw [← q]
      exact (A _ _ (L.lie_compatible_of_small_range p)).1.1) fun y n => by
      obtain ⟨p, -, q⟩ := (finite_type_countable_fibre_relations y).1 (le n)
      choose γ g e using q
      have : ∀ j, aeval_preserves_congruence D₁ (inv_height_bound_iff_mul_mem (γ j)⁻¹ * τ j) (aeval_eq_zero_iff_of_prime_relation ι y) = aeval_eq_zero_iff_of_prime_relation ι y := fun j => by rw [paired_matrix_action_mul, e, eval_mul_arithmetic_action, inverse_action_action]
      exact ⟨_, ⟨fun j => (γ j)⁻¹, ⟨fun j => inv_mem (g j), y, p, this⟩, rfl⟩, mem_orbit_closure_of_mem ⟨p, this⟩⟩
    obtain ⟨β, u, x', n, e'⟩ := sub (ge (mem_orbit_closure_of_mem (mem_own_neighborhood a.1)))
    obtain ⟨β₁, p, q, t⟩ := up β u
    refine sub.trans ?_
    rintro _ ⟨β', u', y', n', rfl⟩
    refine ⟨β' * β⁻¹, mul_mem u' (inv_mem u), _, ws.superset ⟨rescaled_vector_mem u n'.1, fun j => ?_⟩, by rw [matrix_mul_action_eq_comp_apply, inverse_action_action]⟩
    obtain ⟨ε, t1, t2⟩ := t j
    have k : ∀ y, aeval_preserves_congruence D₁ (inv_height_bound_iff_mul_mem (γ j) * τ j) y = y → arithmeticAction_1 (β₁ * γ j) (aeval_preserves_congruence D₁ (τ j) y) = arithmeticAction_1 β₁ y := fun y a => by
      rw [matrix_mul_action_eq_comp_apply, ← eval_mul_arithmetic_action (γ j), ← paired_matrix_action_mul, a]
    rw [q, t2, arithmetic_action_free t1 (mul_mem p (g j)) (mul_vec_apply_mem_subring (I j) (im _ n.1)) (by rw [← t2, k _ (n.2 j), ← q, ← e', h j]), k _ (n'.2 j)]
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = B + M₀ + 2 := ⟨_, rfl⟩
    have p : ∀ k, k + 1 ≤ Y ^ k := fun k => Nat.lt_pow_self (by omega)
    have q : X + N ≤ Y ^ c₁ := sz.trans (Nat.pow_le_pow_left (by omega) _)
    have h_le_4472 : 6 ≤ Y ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 3)
    have q' : w ≤ Y ^ ((c₁ + 3) * c₂) := by
      rw [pow_mul, pow_add]; exact le_trans (by omega) (wd.trans (Nat.pow_le_pow_left (by nlinarith) _))
    rw [t2, ← hY, pow_add, pow_add, pow_mul, pow_mul Y (_ + _), pow_add, pow_add, pow_mul Y c₁, hM, mul_right_comm 3]
    refine Nat.mul_le_mul (Nat.mul_le_mul (by linarith [p Δ]) (Nat.pow_le_pow_left (Nat.mul_le_mul ?_
      (Nat.pow_le_pow_left (by omega) _)) _)) (Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul (p _) q')) _)
    · rw [pow_succ]; exact Nat.mul_le_mul (p 2) (by omega)
    · nlinarith [Nat.mul_le_mul_right ((w + w) * w₀) (en.trans n₁)]
end finite_scale_index.indexed_polynomial_row.MatrixSubmodules_5
