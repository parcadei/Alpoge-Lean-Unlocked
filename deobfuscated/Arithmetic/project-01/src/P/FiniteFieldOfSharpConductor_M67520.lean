import P.SharpConductorHypotheses_M17918
import P.ExistsValuationComparisonFamily_M15359
import P.AdjointCommutatorEstimate_M89121
set_option autoImplicit false

namespace ProjectiveVarieties_1.C
open MvPolynomial SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1 ProjectiveVarieties_1.E ProjectiveVarieties_1.B intermediate_field_analyticity_2
open Filter hiding map

theorem finite_field_of_sharp_conductor_1 : SharpConductorHypotheses → dedekind_extension_bound_2 := by
  intro o N n d p ι K R J _ _ _ _ _ _ φ y τ G x top hG ge total_degree_aeval_le_sq pulled_back_operator_condition
  obtain ⟨t, χ, t1, t2, matrix_submodule_bound_combined⟩ := o.exists_quotient_derivation_det n p _ R _ total_degree_aeval_le_sq pulled_back_operator_condition
  letI := φ.toAlgebra
  have ev : ∀ {V : Type} (z : V → ℂ) (f : MvPolynomial V (AlgebraicClosure K)), eval z (map φ f) = aeval z f := fun z f => eval_map φ z f
  obtain ⟨e, a, f, a1, a2, a3⟩ := homogeneous_descent_of_ratio_generation (S := ℂ) ge.1.1 ge.2 t1 (Z := WittCoordinateLift (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)) (fun f m h z w q => by
      obtain ⟨l, n0⟩ := Function.ne_iff.1 q.1
      obtain ⟨s, u⟩ := (ge.1.2 f m h).2 z l
      have := (Ideal.span_le (I := RingHom.ker (aeval w : is_polynomial_map N _ →ₐ[AlgebraicClosure K] ℂ))).2 (Set.range_subset_iff.2 fun j => (ev w _).symm.trans (q.2 j)) u
      rw [RingHom.mem_ker, map_mul, map_pow, aeval_X] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ n0))
    (fun z n0 h => ⟨n0, fun j => (ev z _).trans (h _ ((ValuedIntermediateField_2.on hG ge.1).2 _ (Ideal.subset_span ⟨j, rfl⟩)))⟩) matrix_submodule_bound_combined
  obtain ⟨M, m0, hM⟩ := den χ
  have al : ∀ {V : Type} (q : MvPolynomial V (AlgebraicClosure K)), ∀ᶠ k in atTop, GeneratedFunctionAlgebra {s | NaturalScalarFamilyCondition k (φ ∘ algebraMap K _ ∘ y) s} k (map φ q) := fun q =>
    eventually_degree_and_coeff _ (Z := fun k s => NaturalScalarFamilyCondition k (φ ∘ algebraMap K _ ∘ y) s) fun α => by rw [coeff_map]; exact ((o.sized ι ℂ _ _).2 (hypersurface_bound_of_jacobian φ top _)).1
  filter_upwards [eventually_ge_atTop e, eventually_all.2 fun i => al (a i), eventually_all.2 fun i => al (f i),
    eventually_degree_and_coeff (C (M : ℂ) * map φ (map (aeval (algebraMap K (AlgebraicClosure K) ∘ τ) : _ →ₐ[ℚ] _).toRingHom χ)) (Z := fun k s => EffectiveForm_1.Val k (φ ∘ algebraMap K _ ∘ τ) s) fun α => by
      obtain ⟨P, h⟩ := hM α
      refine (o.polynomial_family_condition_14 _ P 0).2.1.mono fun k w => ⟨P, w, ?_⟩
      rw [coeff_C_mul, coeff_map, coeff_map, ← aeval_map_algebraMap ℚ, h, map_mul, map_intCast]
      exact congrArg _ (comp_aeval_apply _ φ.toRatAlgHom _).symm] with k shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq
  refine ⟨e, shifted_commutator_sandwich_eq_zero, _, _, _, mul_ne_zero (C_ne_zero.2 (Int.cast_ne_zero.2 m0)) fun z => t2 (map_injective φ φ.injective (z.trans (map_zero _).symm)), scaled_product_le_scaled_sq,
    fun i => ⟨(a1 i).map φ, mul_106 i⟩, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, ?_, ?_⟩
  · simp only [map_mul, ev]
    exact fun z s u v w => (a2 z s u v w).imp_left fun r => by rw [r, mul_zero]
  · simp only [ev]
    exact a3

end ProjectiveVarieties_1.C
