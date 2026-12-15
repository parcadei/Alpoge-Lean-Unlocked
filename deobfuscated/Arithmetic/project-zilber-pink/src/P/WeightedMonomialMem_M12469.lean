import P.LieRepresentationOfAdjointGeneration_M69091
import P.MemSubfieldOfFixedByAut_M48658

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.vector_submodule_of_matrix
open Matrix finite_scale_index.L finite_scale_index.LT finite_scale_index.LT.A.K finite_scale_index.indexed_polynomial_row.R finite_scale_index.finitary_prime_condition Polynomial
open Algebra (adjoin)
open indexed_polynomial_row (polynomial_base map_aeval_eq_zero_of_ker_le)
open polynomial_differentiation_condition_1 (com_124)

theorem coefficient_property_of_finite_expansion {n : ℕ} {M e : transform_compatible n ℂ} (d : ideal_tuple_condition M) (i : e * e = e) (c : Commute M e) : (minpoly ℂ (M * e)).Separable := by
  have d' : ideal_tuple_condition (M * e) := fun W h => d W fun μ v k => sub_add_cancel v (e *ᵥ v) ▸ add_mem
    (h 0 _ (by rw [← mulVec_mulVec, mulVec_sub, mulVec_mulVec v, i, sub_self, mulVec_zero, zero_smul]))
    (h μ _ (by rw [← mulVec_mulVec, mulVec_mulVec v, i, valuation_comap_is_equiv c, k, mulVec_smul]))
  refine ((separable_prod_X_sub_C_iff' (f := id) (s := (M * e).finite_spectrum.toFinset)).2 fun _ _ _ _ h => h).of_dvd
    (minpoly.dvd ℂ _ (d'.ext fun μ v k => ?_))
  rw [polynomial_intertwine_of_linear _ _ μ v k, zero_mulVec, smul_eq_zero, or_iff_not_imp_right]
  exact fun z => (eval_prod _ _ _).trans (Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 (mem_spec_iff.2 ⟨v, z, k⟩)) (by simp))

theorem weighted_monomial_mem (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) : integral_polynomial_hypothesis.tagged_matrix_inverse_separation_condition := by
  intro D U y e 𝔱 B a f d inu_100 fa ⟨ker, ⟨f1, _, _, f2, _⟩, d0, _, d1⟩ le
  have σ := invariant_lie_subalgebra_of_reduction lie_normalizer_reduction_1 inu_100
  replace fa := matrix_condition_iff_auxiliary.1 fa
  have N := commutator_mem_of_ad_mem (L := D.L) (V := 𝔱) fun t m => adjoint_mem_linearized_chart (W := U) fun b k => by
    obtain ⟨u, p, c, q, rfl⟩ := Submodule.mem_sup.1 (le m)
    rw [ad_add_3, add_mulVec, ad_mul_vec_eq_neg_swap c, mem_matrix_centralizer_iff.1 q b k, neg_zero, add_zero]
    exact (lie_compatible_chart inu_100.1).2.1 u p b (le_linearized_chart k)
  have image_mem_target := ex_mem_closed_unit_ball ((ker _).1.2 (ad_mul_vec_self_1 _))
  have trace_ad_mul_ad_eq_dot_product : ∀ x, x ∈ exists_uniform_bound_of_small_sq_integral 𝔱 ↔ ad D.L ℂ (rational_to_complex_linear _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) *ᵥ x = 0 := fun x => ⟨mul_vec_mem_of_span (V := ⊥) (fun b m => (complexify_ad_mul_vec_2 _ b).symm.trans
    ((congrArg _ ((ker b).1.1 m)).trans (map_zero _))) x, fun k => mem_cell_iff_scaled_bounds.2 fun φ => (ker _).1.2 (exists_scaled_comparison_maps φ k)⟩
  have eval_tensor_polynomial : ∀ t ∈ exists_uniform_bound_of_small_sq_integral 𝔱, ad D.L ℂ t ∈ adjoin ℂ {ad D.L ℂ (rational_to_complex_linear _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a))} := (linear_map_mem_of_span (S := (adjoin ℂ
    {ad D.L ℂ (rational_to_complex_linear _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a))}).toSubmodule.comap (matrix_to_derivation_polynomial D.L ℂ))).2 fun t m => by
      change ad D.L ℂ _ ∈ adjoin ℂ _
      rw [ad_complexification_1, ad_complexification_1]
      exact Algebra.adjoin_le (S := ((adjoin ℂ {(ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)).map (algebraMap ℚ ℂ)}).restrictScalars ℚ).comap
        (Algebra.ofId ℚ ℂ).mapMatrix) (Set.singleton_subset_iff.2 (Algebra.self_mem_adjoin_singleton ℂ _)) ((ker t).2 m)
  have map_ring_bifiltration_exp_mul_exp : aeval (ad D.L ℂ (rational_to_complex_linear _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a))) (f.map (algebraMap ℤ ℂ)) = 0 := by
    rw [aeval_map_algebraMap, show ad D.L ℂ (rational_to_complex_linear _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) = (Algebra.ofId ℤ ℂ).mapMatrix (ad D.L ℤ a) by
      ext i j; simp [ad, rational_to_complex_linear, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Matrix.sum_apply, -zsmul_eq_mul]; simp only [zsmul_eq_mul], aeval_algHom_apply, f2, map_zero]
  have uniform_bound_self_adjoint_integral_matrix := fun τ : ℂ ≃+* ℂ => automorphism_fixes_rational_coordinates τ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)
  generalize rational_to_complex_linear _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = A at image_mem_target trace_ad_mul_ad_eq_dot_product eval_tensor_polynomial map_ring_bifiltration_exp_mul_exp uniform_bound_self_adjoint_integral_matrix
  have dg := ideal_tuple_of_separable_minpoly (Separable.of_dvd (by
    obtain ⟨u, v, k⟩ := Ideal.mem_span_pair.1 d1
    refine ⟨C (d : ℂ)⁻¹ * u.map (algebraMap ℤ ℂ), C (d : ℂ)⁻¹ * v.map (algebraMap ℤ ℂ), ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, k,
      Polynomial.map_natCast, ← map_natCast C, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 d0.ne'), map_one]) (minpoly.dvd ℂ _ map_ring_bifiltration_exp_mul_exp))
  have norm_bound_operator_action : ∀ s ∈ exists_uniform_bound_of_small_sq_integral 𝔱, ∀ t ∈ exists_uniform_bound_of_small_sq_integral 𝔱, ad D.L ℂ s *ᵥ t = 0 := fun s p t q => adjoint_kernel_of_mem_adjoin D.mem (eval_tensor_polynomial s p) ((trace_ad_mul_ad_eq_dot_product t).1 q)
  obtain ⟨R⟩ := valuation_growth_condition_holds _ D.L ℂ _ ⟨_, D.mem⟩ norm_bound_operator_action fun x m => (trace_ad_mul_ad_eq_dot_product x).2 (by
    obtain ⟨M, -, k⟩ := dg.exi_104 0
    simp only [zero_smul, sub_zero] at k
    rw [← k x, ad_mul_vec_eq_neg_swap A x, mulVec_neg, (trace_ad_mul_ad_eq_dot_product _).1 (mem_normalizer_iff_1.1 m A image_mem_target), neg_zero, mulVec_zero])
  have c : ∀ t ∈ exists_uniform_bound_of_small_sq_integral 𝔱, ad D.L ℂ t * e = e * ad D.L ℂ t := fun t m => ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]; exact (fa.commute_local_parameter_pow σ (N t m) x).symm
  have eT : ∀ b, b ∈ exists_unique_adic_variable_lift e 𝔱 ↔ e *ᵥ b = b ∧ b ∈ exists_uniform_bound_of_small_sq_integral 𝔱 := fun b =>
    ⟨by rintro ⟨t, m, rfl⟩; exact ⟨fa.eval_product_coeff_relation t, mul_vec_mem_of_commute_ad R c m⟩, fun k => ⟨b, k.2, k.1⟩⟩
  have z : ∀ x ∈ exists_unique_adic_variable_lift e 𝔱, (∀ i, e *ᵥ R.z i = R.z i → R.α i x = 0) → x = 0 := fun x m h => by
    obtain ⟨p, q⟩ := (eT x).1 m
    have : ad D.L ℂ x * e = 0 := matrix_ext_on_generators R (fun t o => by rw [← mulVec_mulVec, norm_bound_operator_action x q _ (mul_vec_mem_of_commute_ad R c o), zero_mulVec]) fun i => by
      rw [← mulVec_mulVec, zero_mulVec]
      obtain k | k := idempotent_weight_vector_dichotomy R fa.id c i
      · rw [k, ((R.isolate_weight_component x q).2 i).1, h i k, zero_smul]
      · rw [k, mulVec_zero]
    exact fa.eq_zero_of_fixed_commutator_vanishes σ p fun b k => ad_mul_vec_eq_zero_symm (by rw [← k, mulVec_mulVec, this, zero_mulVec])
  refine ⟨⟨R⟩, ⟨fun b => (eT b).trans (and_congr_right fun k => ⟨fun m s p => norm_bound_operator_action s ((eT s).1 p).2 b m, fun h => (trace_ad_mul_ad_eq_dot_product b).2
    ((fa.arithmeticAction_1 σ (N A image_mem_target) k).trans (h _ ⟨A, image_mem_target, rfl⟩))⟩), fun s m => coefficient_property_of_finite_expansion (dg.reindex_bounded_family (eval_tensor_polynomial s ((eT s).1 m).2)) fa.id (c s ((eT s).1 m).2)⟩,
    fun b m => ((eT b).1 m).2, le_antisymm (fun b m => ⟨b, map_inf_eq_inf.ge ⟨((eT b).1 m).2, ((eT b).1 m).1 ▸ fa.le b⟩, ((eT b).1 m).1⟩)
      (Submodule.map_mono (map_inf_eq_inf.trans_le inf_le_left)), ?_⟩
  intro F
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin fun x m =>
    IsIntegral.tower_top (R := ℤ) ⟨f, f1, aeval_eq_zero_of_mem_rootSet m⟩
  have w : ∀ τ : ℂ ≃+* ℂ, characters_agree_on_domain F τ (.refl ℂ) → ∀ i, ∃ t : ℂ, τ ∘ R.z i = t • R.z i := fun τ h i => eq_smul_of_root_vector R i fun s m => by
    have k := ((R.isolate_weight_component A image_mem_target).2 i).1
    obtain ⟨ψ, p⟩ := exists_bifiltration_of_mem_adjoin (eval_tensor_polynomial s m)
    rw [p (R.α i A) _ (by
      rw [← uniform_bound_self_adjoint_integral_matrix τ, ← comp_ad_mul_vec, k, combine_theta_smul, uniform_bound_self_adjoint_integral_matrix, h _ (IntermediateField.subset_adjoin ℚ _ (f1.mem_rootSet.2 (by
        have := polynomial_intertwine_of_linear _ (f.map (algebraMap ℤ ℂ)) _ _ k
        rw [map_ring_bifiltration_exp_mul_exp, zero_mulVec, eq_comm, smul_eq_zero] at this
        exact (eval_map_algebraMap f _).symm.trans (this.resolve_right (basis_coordinate_ne_zero R i)))))]; rfl),
      smul_left_injective ℂ (basis_coordinate_ne_zero R i) ((p _ _ k).symm.trans ((R.isolate_weight_component s m).2 i).1)]
  have g : ∀ τ : ℂ ≃+* ℂ, characters_agree_on_domain F τ (.refl ℂ) → e = e.map τ := fun τ h => by_contra fun q => by
    have k : ∀ i, e *ᵥ R.z i = 0 := fun i => (idempotent_weight_vector_dichotomy R fa.id c i).resolve_left fun k => theta_data_injective τ (basis_coordinate_ne_zero R i) (by
      obtain ⟨t, p⟩ := w τ h i
      rw [← zero_mulVec (τ ∘ R.z i), ← fa.ske_100 σ (fa.map τ fun _ _ => galois_comp_mem_root_set _) q, ← mulVec_mulVec, ← theta_data_image, k, p, mulVec_smul, k])
    obtain ⟨x, x1, deformed_anticommutator⟩ := fa.ex
    refine deformed_anticommutator (z x ((eT x).2 ⟨x1, (mem_iff_all_projections_zero R x).2 fun i => ?_⟩) fun i o => (basis_coordinate_ne_zero R i (o.symm.trans (k i))).elim)
    rw [← x1, mulVec_mulVec, matrix_ext_on_generators R (M := R.π i * e) (N := 0) (fun t o => by
      rw [← mulVec_mulVec, root_projection_eq_zero R i (mul_vec_mem_of_commute_ad R c o), zero_mulVec]) (fun j => by
        rw [← mulVec_mulVec, k, mulVec_zero, zero_mulVec]), zero_mulVec]
  refine ⟨fun i j => AnalyticFieldExtensions_3.mem_subfield_of_fixed_by_aut fun τ h => (congrFun₂ (g τ h) i j).symm, fun ν ⟨m, q⟩ l => AnalyticFieldExtensions_3.mem_subfield_of_fixed_by_aut fun τ h => ?_⟩
  obtain ⟨p, o⟩ := (eT ν).1 m
  refine congrFun (sub_eq_zero.1 (z (τ ∘ ν - ν) (sub_mem ((eT _).2 ⟨by rw [g τ h, ← theta_data_image, p], galois_comp_mem_root_set τ o⟩) m) fun i k => ?_)) l
  obtain ⟨r, u⟩ := q _ (mem_spec_iff.2 ⟨_, basis_coordinate_ne_zero R i, by rw [← mulVec_mulVec, k, ((R.isolate_weight_component ν o).2 i).1]⟩)
  obtain ⟨t, s⟩ := w τ h i
  rw [map_sub, sub_eq_zero]
  refine smul_left_injective ℂ (theta_data_injective τ (basis_coordinate_ne_zero R i)) (show _ • _ = _ • _ from ?_)
  rw [u, ← map_ratCast τ, ← u, ← combine_theta_smul, ← ((R.isolate_weight_component ν o).2 i).1, comp_ad_mul_vec, s, mulVec_smul, ((R.isolate_weight_component _ (galois_comp_mem_root_set τ o)).2 i).1, smul_comm]

end finite_scale_index.integral_polynomial_hypothesis.vector_submodule_of_matrix
