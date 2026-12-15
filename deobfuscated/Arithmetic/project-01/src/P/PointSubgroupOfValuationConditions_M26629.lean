import P.RadicalModuleHypotheses_M20782
import P.SumFiberEqSumSigma_M05034
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces_1

namespace ProjectiveVarieties_1
namespace small_range_lie_subspace_laws

theorem lie_word_functional_of_index_bounds (analytic_growth_bound_of_local_estimates : RadicalModuleHypotheses) {s N c d : ℕ} {L : Type} [Field L] {F : matrix_coordinate_polynomial s N L} (h : polynomial_map_family_bound c (exists_ratio_generators d F)) (t : ∃ I, (weighted_partial_coeff_matrix I F).det ≠ 0) :
    iterated_derivative_bound c d ⊤ F := by
  let e : L →+* (⊤ : ValuationSubring L) := (RingHom.id L).codRestrict _ fun _ => ValuationSubring.mem_top _
  have e1 : (⊤ : ValuationSubring L).subtype.comp e = RingHom.id L := RingHom.ext fun _ => rfl
  obtain ⟨j, -, hj⟩ := (analytic_growth_bound_of_local_estimates.exists_ratio_generators s N d).1
  have e2 : exists_ratio_generators d (map e F) = eval_eq_zero_of_aeval_eq_zero_of_indep e (exists_ratio_generators d F) := funext fun β => MvPolynomial.ext _ _ fun α => by
    rw [hj, eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map, coeff_map, hj]
  have r : polynomial_map_family_condition c (exists_ratio_generators d F) := fun k _ φ x o => by
    obtain ⟨ι, κ, u, -, z⟩ := h k φ x o
    exact ⟨ι, κ, right_ne_zero_of_mul (by rwa [eval₂_mul] at z)⟩
  obtain ⟨I, hI⟩ := t
  refine ⟨map e F, by rw [map_map, e1, map_id], e2 ▸ (((analytic_growth_bound_of_local_estimates.gen N L _ (exists_ratio_generators d F)).2.2.2 _ e).2.2.1 c).1 r, I, ?_⟩
  rw [((analytic_growth_bound_of_local_estimates.matrix_action_on_polynomial s N L F).2.2.2.2.2.1 _ e).2.2.1 I]
  have u := (Ne.isUnit hI).map e
  rw [RingHom.map_det] at u
  exact u

end small_range_lie_subspace_laws
open SmoothHypersurfaces_1.IntermediateValuations

theorem point_subgroup_of_valuation_conditions_1 : RadicalModuleHypotheses → SmoothHypersurfaces_1.valuation_comparison_condition_8 → valued_field_extension_condition_3 → Base → SmoothHypersurfaces_1.exists_frame_with_integral_products → SmoothHypersurfaces_1.log_deriv_linear_combination → matrix_action_coefficient_derivation_formula → number_field_valuation_bound_3 → PointSubgroupData := by
  intro analytic_growth_bound_of_local_estimates adjoin_bound_of_polynomial_relation sl bounded_aeval_int nd ld ci is_semisimple_ad_of_commuting s' N n d a' b' c₀ θ 𝒞 mul_idempotent_both k K _ _ _ _ F 𝒯 graded_generator_bound fin mod
  have exists_subst_hom_preserving_constant := analytic_growth_bound_of_local_estimates.matrix_action_on_polynomial s' N
  haveI : CharZero k := RingHom.charZero (algebraMap k ℂ)
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have local_property_of_uniform_presentations := (𝒞.field K _ (algebraMap K (AlgebraicClosure K)) F).2 graded_generator_bound
  obtain ⟨p, τ, g1, sublattice_degree_inequalities, ind, s1, hD⟩ := bounded_aeval_int s' N (N - (n + 1)) d k K F (small_range_lie_subspace_laws.lie_word_functional_of_index_bounds analytic_growth_bound_of_local_estimates (𝒞.basic _ _ local_property_of_uniform_presentations).2.1.2.1 (𝒞.basic _ _ local_property_of_uniform_presentations).2.2)
  obtain ⟨q, g, hs, hO⟩ := is_semisimple_ad_of_commuting s' N (N - (n + 1)) d k K F 𝒯 (𝒞.basic K F graded_generator_bound).1 fin mod
  generalize map (algebraMap K (AlgebraicClosure K)) F = ComplexMatrixIdentities at s1 hD hs hO local_property_of_uniform_presentations ⊢
  have alg : ∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
      ((matrix_action_on_polynomial g1.val ComplexMatrixIdentities).coeff α) := fun α => ((adjoin_bound_of_polynomial_relation k _).1 _ _).2 fun D h => by
    rw [← ((exists_subst_hom_preserving_constant _ (matrix_action_on_polynomial g1.val ComplexMatrixIdentities)).2.2.2.2.2.2.2.2.2 k D).1 α, (hD D).1 fun a => h _ ⟨a, rfl⟩]
    rfl
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · refine ⟨0, 0, τ, 1, g1, ind, one_ne_zero, alg, fun O _ => ⟨1, ⟨0, Fin.elim0, fun a => a.elim0, fun i => i.elim0,
      fun _ a => a.elim0, fun I => by rw [Matrix.det_isEmpty]⟩, fun i => ?_⟩⟩
    have e : tendsto_of_flat_valuation_transfer τ i = 1 := Fin.cases (motive := fun i => tendsto_of_flat_valuation_transfer τ i = 1) rfl (fun a => a.elim0) i
    rw [e, pow_zero, mul_one, mul_one]
    exact O.one_mem
  have e : ∀ j, matrix_action_on_polynomial (g1⁻¹ * g j).val (matrix_action_on_polynomial g1.val ComplexMatrixIdentities) = matrix_action_on_polynomial (g j).val ComplexMatrixIdentities := fun j => by
    rw [(exists_subst_hom_preserving_constant _ ComplexMatrixIdentities).2.1, ← Units.val_mul, mul_inv_cancel_left]
  obtain ⟨m, s, m0, s0, core⟩ := ci s' N n d a' b' c₀ θ 𝒞 mul_idempotent_both p k (AlgebraicClosure K) (Fin q) (fun a => algebraMap K _ (τ a)) (matrix_action_on_polynomial g1.val ComplexMatrixIdentities)
    (fun j => g1⁻¹ * g j) p0
    (ind.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective)
    (𝒞.move _ ComplexMatrixIdentities g1 local_property_of_uniform_presentations)
    (fun D Y h => (hD D).2 ((sl s' N k _ ⊤ ComplexMatrixIdentities g1 sublattice_degree_inequalities s1 fun _ => ValuationSubring.mem_top _).2.2 D Y h))
    fun D h => ⟨(hD D).1 h, fun j => by
      obtain ⟨I, hI⟩ := hs j
      have t : integral_substitution_with_unit_det k ⊤ (matrix_action_on_polynomial g1.val ComplexMatrixIdentities) (g1⁻¹ * g j) I :=
        ⟨fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩, by rw [e]; exact hI.2⟩
      exact (sl s' N k _ ⊤ _ _ I t fun _ => ValuationSubring.mem_top _).2.1 D ((hD D).1 h)⟩
  simp only [e, valuation_extension_algebra_map] at core
  obtain ⟨r, f, pair_eq_code_of_equality, hn⟩ := nd k K p m τ s m0 s0 ind.ne_zero
  refine ⟨p, r, τ, f, g1, ind, pair_eq_code_of_equality, alg, fun O exists_invariant_of_bounded_degree => hn O _ ?_⟩
  rintro O' rfl i
  have h_loc_9410 : Over k O' := fun a => by
    rw [IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
    exact exists_invariant_of_bounded_degree a
  obtain ⟨⟨y, M, v1, v2⟩, c2⟩ := core O' h_loc_9410 i
  by_cases hT : ∃ T ∈ 𝒯, T ⊆ O'.comap (algebraMap K (AlgebraicClosure K))
  · obtain ⟨j, good, q', z, hz, hc⟩ := hO O' h_loc_9410 hT
    obtain ⟨α, M', tez_100, twm_100⟩ := c2 j good
    choose c c1 curve_point_vanishing_of_fiber_hypotheses using hc
    refine matrix_coordinate_transfer z (fun b => c (α b)) M' (fun l => ⟨fun z0 => ?_, fun _ => hz l⟩) (fun b => c1 (α b))
      (fun D b => (twm_100 D b).trans (curve_point_vanishing_of_fiber_hypotheses (α b) D)) tez_100
    have h := hz l
    rw [z0, map_zero] at h
    exact zero_ne_one h
  · choose q' z c c1 curve_point_vanishing_of_fiber_hypotheses using fun b => ld k K O' (y b) h_loc_9410
    refine matrix_coordinate_transfer (ι := Σ b, Fin (q' b)) (fun x => z x.1 x.2) (fun b x => if x.1 = b then c x.1 x.2 else 0) M
      (fun x => ⟨(c1 x.1 x.2).1, fun h => absurd h hT⟩) (fun b x => ?_)
      (fun D b => ((v2 D b).trans (curve_point_vanishing_of_fiber_hypotheses b D)).trans (sum_fiber_eq_sum_sigma c
        (fun b l => D (algebraMap K _ (z b l)) / algebraMap K _ (z b l)) b)) v1
    split_ifs
    · exact (c1 x.1 x.2).2
    · exact O'.zero_mem

end ProjectiveVarieties_1
