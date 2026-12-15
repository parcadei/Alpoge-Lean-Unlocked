import P.ReductionAndAtlasHypotheses_M18148
import P.PolynomialExpressionBoundMapOfMonomial_M88068

set_option autoImplicit false
namespace ProjectiveVarieties_1
open MvPolynomial ScalarExtension
theorem field_algebra_of_dehomogenization : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → intermediate_field_valuation_condition_3 := by
  intro _ u N n d E R J _ _ _ _ _ G l S x D hd p Ω R' _ _ _ φ j exists_iterate_stable_prime_subset ⟨h1, h2, h3⟩
  let _ := φ.toAlgebra
  let _ := ((algebraMap Ω R').comp φ).toAlgebra
  have : IsScalarTower E Ω R' := .of_algebraMap_eq fun _ => rfl
  have : CharZero Ω := charZero_of_injective_ringHom φ.injective
  let j' : R →ₐ[E] R' := ⟨j, h1⟩
  have ld := (u.exists_ring_model_of_product_independence.1 E Ω R' R j' p.frame.fg exists_iterate_stable_prime_subset ⟨h2, h3⟩).2.1
  have t := top j' p.top h2
  have x1 : (j ∘ x) l = 1 := (congrArg j p.one).trans (map_one j)
  obtain ⟨D', exists_valuation_comparison_family, -⟩ := (u.exists_homogeneous_of_bounded_polynomial Ω R' (t ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_range _) :) (Fin n) _ (exists_integer_basis_of_coeff_bound j' ld p.frame.tb h3)).1
  refine ⟨D', ⟨Function.ne_iff.2 ⟨l, x1.trans_ne one_ne_zero⟩, fun f k hf => ⟨fun s => ?_, fun z => exists_prime_le_of_derivative_det_not_mem j' ld x f z (exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G))) fun g sub q l' => ?_⟩⟩, x1, t, exists_valuation_comparison_family⟩
  · obtain ⟨e, he⟩ := s l
    have z : aeval (j ∘ x) (X l ^ e * f) = 0 := (Ideal.span_le (I := RingHom.ker (aeval (j ∘ x) : is_polynomial_map N Ω →ₐ[Ω] R'))).2 (Set.range_subset_iff.2 fun i =>
      (ev j' x (G i)).trans ((congrArg j' ((p.tangent_finrank_eq_trdeg_of_adjoin_eq_top.2 _ d (hd i)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)⟩)).trans (map_zero _))) he
    rwa [map_mul, map_pow, aeval_X, x1, one_pow, one_mul] at z
  · obtain ⟨e, he⟩ := (p.tangent_finrank_eq_trdeg_of_adjoin_eq_top.2 g k fun α m => hf (mem_support_iff.1 (sub (mem_support_iff.2 m)))).2 q l'
    have m : map φ (X l' ^ e * g) ∈ gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) := (Ideal.span_le (I := (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)).comap (map φ))).2
      (Set.range_subset_iff.2 fun i => Ideal.subset_span ⟨i, rfl⟩) he
    rw [map_mul, map_pow, map_X] at m
    exact ⟨e, m⟩
end ProjectiveVarieties_1
