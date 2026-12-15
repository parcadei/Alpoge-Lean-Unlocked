import P.IterateGrowthBounds_M33989
set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.IntermediateValuations_1.W
open IntermediateField Set UniformPoints_1.W
open UniformBounds_1 (OrthogonalTripotentDecomposition is_valuation_minimal weighted_witt_matrix_condition)
open ValuedFieldExtensions_6 (Over)
section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
def finite_generator_algebra (A : Finset K) : Subalgebra k K where
  carrier := {a | GeneratedFunctionAlgebra k A a}
  mul_mem' := fun a b O o m => O.mul_mem _ _ (a O o m) (b O o m)
  add_mem' := fun a b O o m => O.add_mem _ _ (a O o m) (b O o m)
  algebraMap_mem' := fun c _ o _ => o c
variable {k}
theorem generated_function_algebra_of_mem {A : Finset K} {b : K} (h : b ∈ A) : GeneratedFunctionAlgebra k A b := fun _ _ m => m b h
theorem generated_algebra_of_integral {A : Finset K} {x : K} (h : IsIntegral (finite_generator_algebra k A) x) : GeneratedFunctionAlgebra k A x := fun O o m => by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O)
    (h.map_of_comp_eq ((algebraMap (finite_generator_algebra k A) K).codRestrict O fun r => r.2 O o m) (RingHom.id K) rfl)
  exact y.2
theorem adjoin_eq_top_of_transcendence_basis {σ : Type} {A : Finset K} {h : σ → K} (tb : IsTranscendenceBasis k h) (m : ∀ i, h i ∈ A) : adjoin k (finite_generator_algebra k A : Set K) = ⊤ := eq_top_iff.2 fun x _ => by
  obtain ⟨b, exi_122, hb⟩ := ((tb.isAlgebraic.isAlgebraic x).tower_top_of_subalgebra_le (B := finite_generator_algebra k A)
    (Algebra.adjoin_le (range_subset_iff.2 fun i => generated_function_algebra_of_mem (m i)))).exists_integral_multiple
  have evr_100 : (b : K) ≠ 0 := fun e => exi_122 (Subtype.ext e)
  have := div_mem (subset_adjoin k (finite_generator_algebra k A : Set K) (generated_algebra_of_integral hb)) (subset_adjoin k (finite_generator_algebra k A : Set K) b.2)
  rwa [Subalgebra.smul_def, smul_eq_mul, mul_div_cancel_left₀ _ evr_100] at this
theorem over_of_valuation_minimal {σ : Type} [Fintype σ] [DecidableEq σ] {O : ValuationSubring K} {u : σ → K} {i : σ} (h : is_valuation_minimal k O u i) : Over k O := fun c => by
  rcases eq_or_ne c 0 with rfl | c0
  · rw [map_zero]; exact O.zero_mem
  · have := h.2.2 (MvPolynomial.C c) (MvPolynomial.C_ne_zero.2 c0) (by simp [MvPolynomial.vars_C])
    rw [MvPolynomial.aeval_C] at this
    exact (O.valuation_le_one_iff _).1 this.le
end

theorem differential_valuation_family_of_cone (height_pair_one : UniformPoints_1.W.valuation_restriction_condition_6) (iterated_ratio_analytic_criterion : UniformPoints_1.W.stabilizer_index_and_conjugate_bounds) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) : UniformPoints_1.W.valued_intermediate_field_condition_for_iterates := by
  intro k K _ _ _ _ fg σ _ _ h D exists_valuation_comparison_family T A β ⟨⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩, un, D', h_loc_15331, de⟩
  obtain rfl : D = D' := (exists_homogeneous_of_bounded_polynomial k K fg σ h exists_valuation_comparison_family.tb).1.unique exists_valuation_comparison_family h_loc_15331
  have exists_invariant_of_bounded_degree : ∀ O, has_bounded_polynomial_representation k σ A O → Over k O := fun O ⟨_, _, _, d, _⟩ => over_of_valuation_minimal d
  have valuation_specialization_of_integral_generator : ∀ O, has_bounded_polynomial_representation k σ A O → ∀ i, ∀ a ∈ O, h i * D i a ∈ O := fun O pa i a ha =>
    (iterated_ratio_analytic_criterion k K fg σ A O (h i • D i) pa).1 (finite_generator_algebra k A) (fun b => generated_function_algebra_of_mem) (adjoin_eq_top_of_transcendence_basis exists_valuation_comparison_family.tb ad_cube_apply_eq_ad_apply) (fun a ha => ⟨ha O (exists_invariant_of_bounded_degree O pa) pa.1, (de i).2 a ha⟩) a trivial ha
  have eta_100 : ∀ O, has_bounded_polynomial_representation k σ A O → O.valuation β < 1 → ∀ i c, O.valuation (h i * D i c) ≤ O.valuation c := fun O pa l i =>
    (iterated_ratio_analytic_criterion k K fg σ A O (h i • D i) pa).2 β dot_product_singleton_words l (fun b hb => valuation_specialization_of_integral_generator O pa i b (pa.1 b hb)) ((de i).1 O (exists_invariant_of_bounded_degree O pa) pa.1)
  refine ⟨fun i τ hτ => height_pair_one k K fg σ h D exists_valuation_comparison_family A ⟨fun x => (exists_valuation_comparison_family.tb.isAlgebraic.isAlgebraic x).tower_top_of_subalgebra_le (B := (adjoin k (A : Set K)).toSubalgebra)
    (Algebra.adjoin_le (range_subset_iff.2 fun i => subset_adjoin k (A : Set K) (ad_cube_apply_eq_ad_apply i)))⟩ _ fun O pa => ?_,
    fun O pa => ⟨fun e => ⟨fun i => pa.1 _ (ad_cube_apply_eq_ad_apply i), D, exists_valuation_comparison_family, fun i a _ ha => ?_⟩, eta_100 O pa⟩⟩
  · rw [← O.valuation_le_one_iff, map_div₀]
    refine div_le_one_of_le₀ ?_ zero_le'
    rcases ((O.valuation_le_one_iff _).2 (pa.1 β m1)).eq_or_lt with e | l
    · have u := un O (exists_invariant_of_bounded_degree O pa) pa.1 e τ (.inl hτ)
      rw [u]
      exact (O.valuation_le_one_iff _).2 (valuation_specialization_of_integral_generator O pa i τ ((O.valuation_le_one_iff _).1 u.le))
    · exact eta_100 O pa l i τ
  · have := (O.valuation_le_one_iff _).2 (valuation_specialization_of_integral_generator O pa i a ha)
    rwa [map_mul, un O (exists_invariant_of_bounded_degree O pa) pa.1 e _ (.inr ⟨i, rfl⟩), one_mul, O.valuation_le_one_iff] at this
end UniformPoints_1.IntermediateValuations_1.W
