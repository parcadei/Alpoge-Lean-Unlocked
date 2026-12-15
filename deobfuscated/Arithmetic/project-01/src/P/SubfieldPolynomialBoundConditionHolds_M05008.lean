import P.AffineRelationSystem_M41489
import P.HomogeneousEliminationData_M87227
import P.EventuallyReduceMulSpanPow_M89954
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.M
end ValuedPolynomialAlgebra.M
namespace AlgebraicCoordinates.M
open ValuedPolynomialAlgebra ValuedPolynomialAlgebra.M
variable [lie_coordinate_transform]
open MvPolynomial ValuedFieldExtensions_6 E291425 ValuedFieldExtensions_3 ArithmeticPolynomials_5 w_arith.V.EffectiveForm_1 ArithmeticPolynomials_5.B.Z
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images

theorem cross_ratios_in_subfield (a b k : ℕ) : T a (T b k) ≤ T (a + b + 1) k := flat_local_transfer_1 (a + 1) b (Le.T a (j := 0) (.measure_singleton_eq_zero le_rfl))
theorem coordinate_specialization_condition.map {ι K F K' F' : Type} [Field K] [Field F] [Field K'] [Field F'] {g : ℕ} {β : ι → K} {b : ι → F} (h : coordinate_specialization_condition g β b)
    (φ : K →+* K') (ψ : F →+* F') : coordinate_specialization_condition g (φ ∘ β) (ψ ∘ b) := by
  refine ⟨fun R => ?_, fun R r => ?_⟩ <;> rw [← polynomial_intertwine_of_linear, ← polynomial_intertwine_of_linear, map_eq_zero φ, map_eq_zero ψ]
  exacts [h.1 R, h.2 R r]
theorem subfield_polynomial_bound_condition_holds : subfield_polynomial_bound_condition := fun sc exists_limit_polynomial_system polynomial_descent_of_dehomogenization uniform_points_of_dehomogenization_2 field_condition_of_dehomogenization_1 exists_iterate_stable_prime_subset homogeneous_system_of_integral_extension M κ δ D k G ok hG U G₀ u1 lo local_congruence_of_intertwining symmetric_shear_conjugation => by
  obtain ⟨σ, b, l, lb, transcendence_basis_specialization_step⟩ := exists_limit_polynomial_system M κ δ D k G ok hG U u1 lo
  obtain ⟨hy, hm, is_term_eval_section⟩ := polynomial_descent_of_dehomogenization M κ δ D σ _ transcendence_basis_specialization_step
  have id : ∀ x, x ≤ G₀ x := fun x => (le_iterate 60 x).trans (symmetric_shear_conjugation x)
  have l' : M + δ + σ.s + σ.d + σ.t ≤ T 30 k := l
  have t1 : 2 * T 30 k + 2 ≤ T 40 k := flat_local_transfer_1 2 30 (.add (.mul (j := 0) .exists_exponential_counting_parameters (.measure_singleton_eq_zero le_rfl)) .exists_exponential_counting_parameters)
  obtain ⟨k', S, shifted_commutator_sandwich_eq_zero, mul_106, ne, al⟩ := sc G₀^[2] (local_congruence_of_intertwining.iterate 2) (fun x => (id x).trans (id _)) matrix_index_space _ b (T 40 k) (by omega)
  have up : ∀ a ≤ 60, T a k' ≤ G₀ k' := fun a h => (transform_mono h le_rfl).trans (symmetric_shear_conjugation k')
  rw [Fintype.card_fin] at mul_106
  obtain ⟨Ω, _, _, β, top, pro_100, ty⟩ := uniform_points_of_dehomogenization_2 _ b S k' (T 20 k') (by rw [Fintype.card_fin]; omega) (transform_mono (by omega) le_rfl) al
    fun h => ne (exceptional_mono_genus h (((cross_ratios_in_subfield 10 20 k').trans (up _ (by omega))).trans (id _)))
  have norm_bound_operator_action : σ.Ab β := fun L _ _ _ =>
    have := charZero_of_injective_algebraMap (algebraMap Ω L).injective
    field_condition_of_dehomogenization_1 M κ δ σ L base_field k' _ _ (l'.trans (by omega)) (ty.map _ (algebraMap matrix_index_space base_field)) hy
  obtain ⟨I, ist_101, ite_101, ite_102, fou_104, iterate_five_apply⟩ := exists_iterate_stable_prime_subset M κ δ σ Ω β norm_bound_operator_action
  let ε := S.equivFin.symm
  let S' : Fin S.card ↪ Fin σ.s := ε.toEmbedding.trans (.subtype _)
  have exists_valuation_comparison_family : ∀ j, T 2 k' ≤ j → B.Inv_100 j (β ∘ S') β := fun j h => ⟨pro_100.1.comp ε ε.injective, by
    have := pro_100.2.1
    rw [Fintype.card_coe] at this
    rw [Fintype.card_fin]; omega, fun i => eventually_common_zero_condition (f := Option.map ε.symm) (Option.map_injective ε.symm.injective) (by
      refine Eq.mpr (congrArg (Exceptional_1 _) (funext ?_)) (pro_100.2.2 i)
      rintro (_ | o)
      exacts [rfl, congrArg (fun t : S => β t) (ε.apply_symm_apply o)]) h⟩
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := le_iterate 2 k'
  refine ⟨T 30 k', shifted_commutator_sandwich_eq_zero.trans (le_iterate _ _), ?_, ⟨⟨σ.s, σ.t, _, by omega, b, lb, S', fun h => ne (eventually_common_zero_condition (t := fun t : S => b t) ε.injective h
    (local_congruence_of_intertwining (up _ (by omega)))), Ω, β, top, exists_valuation_comparison_family _ (transform_mono (by omega) le_rfl), I, ist_101.1, ite_101, ite_102, σ.f, σ.c, fou_104, iterate_five_apply, transcendence_basis_specialization_step.sp, σ.e, transcendence_basis_specialization_step.par.ind, _,
    ⟨transcendence_basis_specialization_step.par.off, _, by omega, hm⟩, fun m => ?_⟩⟩⟩
  · refine ((up _ (by omega)).trans (local_congruence_of_intertwining (mul_106.trans ((local_congruence_of_intertwining.iterate 2).iterate _ ((transform_mono (by omega) le_rfl).trans (symmetric_shear_conjugation k)))))).trans ?_
    rw [← Function.iterate_mul, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply' G₀]
    exact Function.monotone_iterate_of_id_le id (le_trans (by omega) (transform_mono (j := 40) (by omega) le_rfl)) k
  obtain ⟨L, _, _, _, _, x, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := homogeneous_system_of_integral_extension M κ δ σ Ω β norm_bound_operator_action I ist_101 _ S' (T 2 k') m (l'.trans (by omega)) (exists_valuation_comparison_family _ le_rfl)
  exact ⟨L, _, ‹_›, ‹_›, _, x, a1, a2, a3, fun i l => exceptional_mono_genus (le_one_sub_inv_mul i l) ((cross_ratios_in_subfield 25 2 k').trans (transform_mono (by omega) le_rfl)), fun z h =>
    iterate_two_pow_le_ack _ z (ty.map (RingHom.id Ω) (algebraMap matrix_index_space base_field)).1 fun i => is_term_eval_section _ (h i).1 (h i).2.1 (h i).2.2⟩

end AlgebraicCoordinates.M
