import P.ContDiffClmApplyOfContDiff_M71532
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ValuedPolynomialHypothesis_M93128
import P.IrreducibilityBoundsOfStandardGrowth_M12420
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.block_matrix_data
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A RankedValueSpace.BoundedLieFiltration IsHypersurfacePresentation
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses permutation_support_condition FiniteComparisonData PolynomialListBounds)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L N k : ℕ} {a a' : OrthogonalParitySystem e L}
  {S B A : Type} [CommRing S] [CommRing B] [CommRing A] {𝓗 : Set (transform_compatible D.n ℚ)} (ι : a.R →+* B) (ι' : a'.R →+* B) {ω : B} {ζ : e.w.V} (c : transform_compatible e.s.N B)
  (x : a.R →+* S) (x' : a'.R →+* S) (Γ : transform_compatible e.s.N S)
variable {ι ι' c x x' Γ}
open MvPowerSeries in
theorem polynomial_bound_of_automorphic_norm (exists_bounded_degree_coefficients : automorphic_norm_condition_1) : exists_nonzero_polynomial_for_sections := fun D 𝒞 g _ => (irreducibility_bounds_of_standard_growth g.hH.1).projective_point_condition_mono fun c h => ⟨h.1, by
  rintro p _ e rfl l M scaled_observable_family a m a' m' N κ
  have := (e.integral_matrix_bound_data.phi _ a m).1
  have := a.tendsto_of_completion_fixed
  have := prime_quotient_substitution_relations a.aeval_mem_span_of_quotient_span
  have := (e.w.V.subtype.comp e.ι).charZero
  by_cases n : ∃ α₀, matrix_congruent_at_level (3 * M) (skew_adjoint_of_hermitian_contraction p α₀) κ
  swap
  · exact ⟨1, one_ne_zero, fun α _ _ _ _ _ _ _ t => (n ⟨α, t.2.1⟩).elim⟩
  obtain ⟨α₀, g⟩ := n
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ := e.integral_matrix_bound_data.tg M scaled_observable_family a m a' m' (2 * N) False α₀
  obtain ⟨P, P0, hP⟩ := map_pow_and_aeval_of_map_mul_right ι (Sum.elim (ι' ∘ a'.t) fun l : _ × _ => c l.1 l.2) (Sum.elim 1 fun _ => p ^ k) (Sum.elim 1 fun _ => p ^ (2 * N))
    (Sum.rec (fun _ => one_ne_zero) fun _ => (a.aeval_mem_span_of_quotient_span.pow k).ne_zero)
    (Sum.rec (fun l => (T.alg _ (.inl ⟨l, rfl⟩)).1) fun l => (T.alg _ (.inr ⟨l.1, l.2, rfl⟩)).1)
  refine ⟨P, P0, fun α y x x' Γ ht f fl ⟨t1, t2, E, E', o, o', t⟩ => ?_⟩
  obtain ⟨c', c1, c2⟩ := exists_scaled_common_factor (k := k) t
  obtain ⟨z, -, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, rfl⟩ := (T.homogeneous_system_of_integral_extension _ _ c').2 ⟨α, (exists_multiple_of_eigenvalue_mem (height_constant_parameter_rank_nonneg scaled_observable_family) g).2 ⟨t1, t2, False.elim⟩, y, E, E', o, o', c1⟩
  have b : valuation_two_family_condition (2 * N) k ι ι' c x x' Γ (e.w.V.subtype.comp (e.ι.comp constantCoeff)) (e.w.V.subtype.comp z) :=
    ⟨congrArg e.w.V.subtype.comp map_zeta_ratio_inv_action.symm, congrArg e.w.V.subtype.comp determinant_product_equations_of_fintype.symm, c2.symm, (Nat.cast_ne_zero.2 prod_vars_is_homogeneous.ne_zero).isUnit,
      by rw [RingHom.map_det]; exact abs_val_eq_one_of_valuation_eq_one o' t1 t⟩
  have v := @exists_computable_phase_bound e.W _ (Fin e.s.m) _ _ (fun u => ∀ (A : Type) [CommRing A] (s : _ →+* A) β, valuation_two_family_condition (2 * N) k ι ι' c x x' Γ s β → s u = 0)
    (fun u h => Subtype.ext (Subtype.ext (h ℂ _ _ b))) fun u i hu A _ s β o => by
    obtain ⟨j, d, o'⟩ := con_101 T ((h.2 p _ prod_vars_is_homogeneous l (MonotoneOrbitBounds.finsupp_weight_bound e.toHomogeneousMonomialCircuit)).2 _ _ a.tendsto_of_completion_fixed (Ideal.mem_span_singleton_self _)) m m'
      (analytic_slice_decomposition.generic_point_degree_comparison (exists_bounded_degree_coefficients.2 p e.toLoc).2.1) f fl (dual_basis_of_derivation (pderiv i)) i (fun j => by
        obtain ⟨c, h⟩ := ht j
        show pderiv i _ = _
        simp [h, pderiv_X, Pi.single_apply, eq_comm]) o
    exact (o.2.2.2.1.pow j).mul_right_eq_zero.1 ((dual_expansion_snd s _ (dual_basis_of_derivation (pderiv i)) u).symm.trans (congrArg TrivSqZeroExt.snd (hu _ _ _ o')))
  refine ⟨fun i => v fun A _ s β o => ?_, fun i j => v fun A _ s β o => ?_⟩ <;> rw [Polynomial.hom_eval₂, o.1]
  · exact hP (.inl i) A β _ (congrArg _ (RingHom.congr_fun o.2.1 _))
  · exact hP (.inr (i, j)) A β _ (by simpa using congrFun₂ o.2.2.1 i j)⟩
end finite_scale_index.period_coordinate_list.block_matrix_data
