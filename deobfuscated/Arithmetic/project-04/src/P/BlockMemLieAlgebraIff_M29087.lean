import P.RankedValueSpace_M16746
import P.ExistsUniversalSupportPolynomial_M69354
import P.ExistsMapOfAevalEqZeroIff_M66159
import P.ExistsBoundedAnnihilatorOfAeval_M86320
import P.ExistsIntermediateFieldDescent_M55658

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace UniformPoints_1.AlgebraicSubextension.Y
open MvPolynomial Set IntermediateField
open IntegralPolynomialRelations_3 (ZeroFreePolydisc WeightedIrreducibilityBounds U le_upper_bound period_block_projection)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing)
open DynamicalSetting_1 (base_field)
open UniformPoints_1.S (definable_total_degree_le)
open UniformPoints_1.W (has_normalized_inverse_data)
open Fintype (card)
open scoped Classical

theorem monomial_relation_base_change (uniform_points_of_field_descent : UniformPoints_1.Y.field_point_uniform_lang_count_implication) (down : UniformBounds_1.mv_polynomial_elimination_condition) (sub : UniformBounds_1.parabolic_automorphism_condition) {K W W' σ : Type} [Field K] [Field W] [Field W'] [Algebra base_field K]
    [Algebra K W] [Algebra K W'] [Fintype σ] {M : Finset (Option σ →₀ ℕ)} {r r' : M → K} {w : Option σ → W} {w' : Option σ → W'}
    (t : adjoin K (range w) = ⊤) (t' : adjoin K (range w') = ⊤) (i : AlgebraicIndependent K (w ∘ some))
    (i' : AlgebraicIndependent K (w' ∘ some)) (le : eval_eq_zero_of_mapped_theta_vanishing base_field r' ≤ eval_eq_zero_of_mapped_theta_vanishing base_field r) (z : aeval w (exi_101 r) = 0) (z' : aeval w' (exi_101 r') = 0)
    (n : exi_101 r ≠ 0) (d : ∀ m ∈ M, m none ≤ definable_total_degree_le K w) (gt : GT.GeneralType_1 K W) : GT.GeneralType_1 K W' := by
  obtain ⟨F, _, _, j, p, sum_vanishes_iff_on_uniqueness_sets, rfl⟩ := gen (k := base_field) r
  obtain ⟨F', _, _, j', p', tp', rfl⟩ := gen (k := base_field) r'
  rw [quadratic_annihilator_comp_alg_hom, quadratic_annihilator_comp_alg_hom] at le
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap base_field F).injective
  have : CharZero F' := charZero_of_injective_algebraMap (algebraMap base_field F').injective
  let _ : Algebra F K := j.toRingHom.toAlgebra
  let _ : Algebra F' K := j'.toRingHom.toAlgebra
  let _ : Algebra F W := ((algebraMap K W).comp (algebraMap F K)).toAlgebra
  let _ : Algebra F' W' := ((algebraMap K W').comp (algebraMap F' K)).toAlgebra
  have : IsScalarTower F K W := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F' K W' := .of_algebraMap_eq fun _ => rfl
  obtain ⟨E, _, _, a, v, valuation_bound_weighted_family, rfl⟩ := gen (k := F) w
  obtain ⟨E', _, _, a', v', h_arg_1074, rfl⟩ := gen (k := F') w'
  let _ : Algebra base_field E' := ((algebraMap F' E').comp (algebraMap base_field F')).toAlgebra
  have : IsScalarTower base_field F' E' := .of_algebraMap_eq fun _ => rfl
  have e : exi_101 (j ∘ p) = MvPolynomial.map (algebraMap F K) (exi_101 p) := (map_bounded_annihilator (algebraMap F K) p).symm
  have e' : exi_101 (j' ∘ p') = MvPolynomial.map (algebraMap F' K) (exi_101 p') := (map_bounded_annihilator (algebraMap F' K) p').symm
  rw [e] at z n
  rw [e'] at z'
  obtain ⟨n1, d1, g1⟩ := exi_145 down valuation_bound_weighted_family t i z n gt
  refine up sub t' (uniform_points_of_field_descent base_field F' E' F E M σ (exi_101 X) p' p v' v tp' sum_vanishes_iff_on_uniqueness_sets le h_arg_1074 valuation_bound_weighted_family (low i' z').1 (low i z).1 ?_ ?_ ?_
    ((annihilator_degree_of_le _ d).trans d1) g1)
  · rw [annihilator_substitution_identity]
    exact (low i' z').2
  · rw [annihilator_substitution_identity]
    exact (low i z).2
  · rwa [annihilator_substitution_identity]

def block_mem_lie_algebra_iff (s : ℕ) : ℕ := (s + 2) ^ 2 ^ (s + 16)
def map_polynomial_family_comp (s : ℕ) : ℕ := U 9 s + (s + 1) * (block_mem_lie_algebra_iff s + 2) ^ s + block_mem_lie_algebra_iff s + s
def homogeneous_relation_matrix (s : ℕ) : ℕ := (map_polynomial_family_comp s + 1) ^ (s + 1)
def exists_factorial_unit_bound (s : ℕ) : ℕ := (map_polynomial_family_comp s + 9) * (homogeneous_relation_matrix s + s)

theorem bound (s : ℕ) : U 35 (U 20 (U 9 (U 9 (U 3 (99 * (exists_factorial_unit_bound s + 1)))))) ≤ UniformPoints_1.W.AdicFiberLiftingHypotheses 7 (100 ^ 3) s := by
  have c : has_normalized_inverse_data 7 4 s (block_mem_lie_algebra_iff s) := .pow (.resolution_step_of_smooth .measure_singleton_eq_zero) (.pow .exists_exponential_counting_parameters (.add .measure_singleton_eq_zero .exists_exponential_counting_parameters))
  have u : has_normalized_inverse_data 7 203 s (U 9 s) := has_normalized_inverse_data.mono (UniformPoints_1.ValuedPolynomialExtension_1.W.factor_pos_and_le 9 s)
  have c1 : has_normalized_inverse_data 7 200 s (block_mem_lie_algebra_iff s) := c.mono
  have c2 : has_normalized_inverse_data 7 204 s (block_mem_lie_algebra_iff s) := c.mono
  have b : has_normalized_inverse_data 7 206 s (map_polynomial_family_comp s) := .add (.add (.add u (.mul (.resolution_step_of_smooth .measure_singleton_eq_zero) (.pow (.resolution_step_of_smooth c1) .measure_singleton_eq_zero))) c2) .measure_singleton_eq_zero
  have m : has_normalized_inverse_data 7 208 s (homogeneous_relation_matrix s) := .pow (.resolution_step_of_smooth b) (.resolution_step_of_smooth .measure_singleton_eq_zero)
  have evr_100 : has_normalized_inverse_data 7 208 s (map_polynomial_family_comp s) := b.mono
  have p : has_normalized_inverse_data 7 210 s (exists_factorial_unit_bound s) := .mul (.add evr_100 .exists_exponential_counting_parameters) (.add m .measure_singleton_eq_zero)
  have g : has_normalized_inverse_data 7 212 s (99 * (exists_factorial_unit_bound s + 1)) := .mul .exists_exponential_counting_parameters (.resolution_step_of_smooth p)
  generalize 99 * (exists_factorial_unit_bound s + 1) = x at g
  have h : U 35 (U 20 (U 9 (U 9 (U 3 x)))) ≤ U 76 x :=
    period_block_projection (b := 41) (period_block_projection (b := 21) (period_block_projection (b := 12) (period_block_projection (b := 3) le_rfl)))
  exact has_normalized_inverse_data.mono (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (h.trans (UniformPoints_1.ValuedPolynomialExtension_1.W.factor_pos_and_le 76 x)) g)

theorem scale_separation_estimates_1 (s : ℕ) : s ≤ block_mem_lie_algebra_iff s ∧ map_polynomial_family_comp s < homogeneous_relation_matrix s ∧ (U 9 s + 1) ^ s ≤ homogeneous_relation_matrix s ∧ U 9 s * ((U 9 s + 1) ^ s + s) ≤ exists_factorial_unit_bound s ∧ homogeneous_relation_matrix s + s ≤ exists_factorial_unit_bound s ∧
    (s + 2) * homogeneous_relation_matrix s ≤ exists_factorial_unit_bound s ∧ U 9 s + (s + 1) * (block_mem_lie_algebra_iff s + 2) ^ s + block_mem_lie_algebra_iff s + s = map_polynomial_family_comp s := by
  have e : U 9 s + (s + 1) * (block_mem_lie_algebra_iff s + 2) ^ s + block_mem_lie_algebra_iff s + s = map_polynomial_family_comp s := rfl
  have a : (U 9 s + 1) ^ s ≤ homogeneous_relation_matrix s := (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ s))
  exact ⟨(Nat.le_add_right s 2).trans (Nat.le_self_pow (Nat.two_pow_pos _).ne' _), Nat.le_self_pow (Nat.succ_ne_zero s) _, a,
    Nat.mul_le_mul (by omega) (by omega), Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul (by omega) (by omega), e⟩

theorem first (uniform_points_of_valuation_extension : UniformPoints_1.S.intermediate_polynomial_hypothesis_3) (polynomial_condition_of_number_field : UniformPoints_1.S.principal_relation_ideal_degree_bound) (va : UniformPoints_1.ValuedFieldPolynomials_2.weighted_sequence_valuation_extension_condition) {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {N s c B e : ℕ} {X : Set (Fin N → K)} (cut : UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 s X) (h : UniformBounds_1.GeneralPosition_1.Dominates_1 e X) (bounded_polynomial_projection : (s + 2) ^ 2 ^ (N + 16) ≤ c)
    (n1 : s ≤ c) (power_growth_estimate_of_le_pow : c ≤ B) (polynomial_bound_by_sixth_power : (N + 1) * (c + 2) ^ N ≤ B) :
    ∃ (L W : Type) (_ : Field L) (_ : Field W) (_ : Algebra K L) (_ : Algebra K W) (ξ : Fin N → L) (d : ℕ) (w : Option (Fin d) → W)
      (M : Finset (Fin N →₀ ℕ)) (M' : Finset (Option (Fin d) →₀ ℕ)) (co : Option (Option (Fin d)) → M → K) (r : M' → K),
      d ≤ N ∧ Nonempty (Fin d) ∧ (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ m ∈ M, m.degree ≤ B) ∧ (∀ m ∈ M', m.degree ≤ B) ∧
      aeval ξ (exi_101 (co none)) ≠ 0 ∧ (AlgebraicIndependent K fun o => aeval ξ (exi_101 (co (some (some o)))) / aeval ξ (exi_101 (co none))) ∧
      aeval (fun o => aeval ξ (exi_101 (co (some o))) / aeval ξ (exi_101 (co none))) (exi_101 r) = 0 ∧ adjoin K (range w) = ⊤ ∧
      AlgebraicIndependent K (w ∘ some) ∧ aeval w (exi_101 r) = 0 ∧ exi_101 r ≠ 0 ∧ (∀ m ∈ M', m none ≤ definable_total_degree_le K w) ∧ GT.GeneralType_1 K W := by
  obtain ⟨L, _, _, ξ₁, a₁, b₁, W, h_loc_16821, -, -, hW, eventually_zero_of_wronskian_eq_zero, gt⟩ := h
  obtain ⟨L₀, _, _, j₀, ξ, h_mem_445, rfl⟩ := gen (k := K) ξ₁
  have hξ : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0 := fun P =>
    (SetLike.ext_iff.1 (quadratic_annihilator_comp_alg_hom j₀ ξ) P).symm.trans (h_loc_16821 P)
  have le : W ≤ j₀.fieldRange := hW.trans_le (adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    exact div_mem ⟨_, comp_aeval_apply ξ j₀ _⟩ ⟨_, comp_aeval_apply ξ j₀ _⟩))
  have j : W →ₐ[K] L₀ := ((AlgEquiv.ofInjectiveField j₀).symm : j₀.range →ₐ[K] L₀).comp (inclusion le)
  obtain ⟨d, hd, w, exists_ring_maps_with_nilpotent_images, weighted_idempotent_presentation, hw⟩ := uniform_points_of_valuation_extension va K L₀ N s _ ξ cut hξ h_mem_445 W gt ⟨j⟩
  obtain ⟨a, b, adjoin_bound_of_polynomial_relation, pulled_back_operator_condition, exi_122, hab⟩ := hw j
  have period_pairing_sequence : j ∘ w = fun o => aeval ξ (a o) / aeval ξ b := _root_.funext hab
  have ind : AlgebraicIndependent K ((j ∘ w) ∘ some) := exists_ring_maps_with_nilpotent_images.1.map' j.injective
  have dp : ¬ AlgebraicIndependent K (j ∘ w) := fun i => exists_polynomial_relation_of_finrank_lt exists_ring_maps_with_nilpotent_images (.of_comp j i)
  obtain ⟨R, hR, hypersurface_presentation_inr, etale_solution_span_pow⟩ : ∃ R, eval_eq_zero_of_mapped_theta_vanishing K (j ∘ w) = Ideal.span {R} ∧ R.degreeOf none = definable_total_degree_le K (j ∘ w) ∧
      R.totalDegree ≤ (N + 1) * (c + 2) ^ N := by
    rw [period_pairing_sequence] at ind dp ⊢
    exact polynomial_condition_of_number_field K L₀ N s _ ξ cut hξ h_mem_445 c n1 (Fin d) a b (fun o => (adjoin_bound_of_polynomial_relation o).trans bounded_polynomial_projection) (pulled_back_operator_condition.trans bounded_polynomial_projection) ind dp
  have local_pair_relation : R ≠ 0 := fun z => dp (algebraicIndependent_iff.2 fun P hP => by
    have : P ∈ Ideal.span {R} := hR.le hP
    rwa [z, Ideal.mem_span_singleton, zero_dvd_iff] at this)
  have maximal_valuation_difference : R ∈ eval_eq_zero_of_mapped_theta_vanishing K (j ∘ w) := hR.ge (Ideal.mem_span_singleton_self R)
  obtain ⟨M, co, matrix_directional_derivative, leibniz_defect_le_1⟩ := box (B := B) (fun o : Option (Option (Fin d)) => o.elim b a) fun o => by
    cases o with
    | none => exact (pulled_back_operator_condition.trans bounded_polynomial_projection).trans power_growth_estimate_of_le_pow
    | some o => exact ((adjoin_bound_of_polynomial_relation o).trans bounded_polynomial_projection).trans power_growth_estimate_of_le_pow
  obtain ⟨M', homogeneous_coeff_of_weighted_homogeneous, h_arg_6616, h_arg_4189⟩ := box (B := B) (fun _ : Unit => R) fun _ => etale_solution_span_pow.trans polynomial_bound_by_sixth_power
  have det_scaled_evaluation_matrix : ∀ m ∈ M', m none ≤ definable_total_degree_le K w := fun m hm =>
    ((h_arg_6616 m hm).2.elim fun _ h => monomial_le_degreeOf none h).trans (hypersurface_presentation_inr.trans_le (total_degree_le_of_base_change j exists_ring_maps_with_nilpotent_images))
  have has_prescribed_valuation_weights_1 : aeval w R = 0 := (quadratic_annihilator_comp_alg_hom j w).le maximal_valuation_difference
  rw [period_pairing_sequence] at ind maximal_valuation_difference
  have e1 : exi_101 (co none) = b := leibniz_defect_le_1 none
  have e2 : ∀ o, exi_101 (co (some o)) = a o := fun o => leibniz_defect_le_1 (some o)
  have spe_100 : exi_101 (homogeneous_coeff_of_weighted_homogeneous ()) = R := h_arg_4189 ()
  refine ⟨L₀, W, inferInstance, inferInstance, inferInstance, inferInstance, ξ, d, w, M, M', co, homogeneous_coeff_of_weighted_homogeneous (), hd, o097893 eventually_zero_of_wronskian_eq_zero exists_ring_maps_with_nilpotent_images, hξ,
    fun m hm => (matrix_directional_derivative m hm).1, fun m hm => (h_arg_6616 m hm).1, ?_⟩
  simp only [e1, e2, spe_100]
  exact ⟨exi_122, ind, maximal_valuation_difference, weighted_idempotent_presentation, exists_ring_maps_with_nilpotent_images.1, has_prescribed_valuation_weights_1, local_pair_relation, det_scaled_evaluation_matrix, gt⟩

theorem valuation_specialization {K L : Type} [Field K] [Field L] [Algebra K L] {N d : ℕ} {X : Set (Fin N → K)} {ξ : Fin N → L}
    (hξ : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) (A : Option (Option (Fin d)) → MvPolynomial (Fin N) K) (o : Fin d)
    {R : MvPolynomial (Option (Fin d)) K} (ind : AlgebraicIndependent K fun o => aeval ξ (A (some (some o))) / aeval ξ (A none))
    (hR : aeval (fun o => aeval ξ (A (some o)) / aeval ξ (A none)) R = 0)
    (H : ∀ (W : Type) [Field W] [Algebra K W] (v : Option (Fin d) → W), adjoin K (range v) = ⊤ → AlgebraicIndependent K (v ∘ some) →
      aeval v R = 0 → GT.GeneralType_1 K W) : ∃ e, UniformBounds_1.GeneralPosition_1.Dominates_1 e X := by
  obtain ⟨f, hf⟩ := generic_point_degree_comparison d (d + 1 + ∑ o, (A o).totalDegree) (by omega)
  have dA : ∀ o, (A o).totalDegree ≤ d + 1 + ∑ o, (A o).totalDegree := fun o =>
    (Finset.single_le_sum (f := fun o => (A o).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans (Nat.le_add_left _ _)
  obtain ⟨u, hu⟩ : ∃ u : Option (Fin d) → L, u = fun o => aeval ξ (A (some o)) / aeval ξ (A none) := ⟨_, rfl⟩
  have e0 : adjoin K (range u) = adjoin K (range fun i => aeval ξ (A (some (f i))) / aeval ξ (A none)) := by
    rw [← hf.range_comp u, hu]
    rfl
  have bounded_decomposition_of_component_bounds : AlgebraicIndependent K (u ∘ some) := by
    rw [hu]
    exact ind
  rw [← hu] at hR
  obtain ⟨v, valuation_bound_weighted_family, wed_100⟩ := top (k := K) u rfl
  have e1 : (adjoin K (range u)).val ∘ v = u := _root_.funext wed_100
  refine ⟨_, L, inferInstance, inferInstance, ξ, fun i => A (some (f i)), A none, adjoin K (range u), hξ, fun i => dA _, dA _, e0,
    fun h => ?_, H _ v valuation_bound_weighted_family (.of_comp (adjoin K (range u)).val ?_) ((quadratic_annihilator_comp_alg_hom (adjoin K (range u)).val v).le ?_)⟩
  · obtain ⟨x, hx⟩ := mem_bot.1 (h.le (subset_adjoin _ _ ⟨some o, rfl⟩))
    exact bounded_decomposition_of_component_bounds.transcendental o (by
      have := isAlgebraic_algebraMap (A := L) x
      rwa [hx] at this)
  · rw [← Function.comp_assoc, e1]
    exact bounded_decomposition_of_component_bounds
  · rw [e1]
    exact hR

set_option maxHeartbeats 400000 in
theorem mid (uniform_points_of_valuation_extension : UniformPoints_1.S.intermediate_polynomial_hypothesis_3) (polynomial_condition_of_number_field : UniformPoints_1.S.principal_relation_ideal_degree_bound) (uniform_points_of_field_descent : UniformPoints_1.Y.field_point_uniform_lang_count_implication) (down : UniformBounds_1.mv_polynomial_elimination_condition) (sub : UniformBounds_1.parabolic_automorphism_condition) (cont_diff_and_polynomial_of_linear_generators : IntegralPolynomialRelations_3.field_valuation_hypothesis) (finite_closure_of_mul_sub_mul : IntegralPolynomialRelations_3.automorphic_norm_condition)
    (h_arg_4023 : IntegralPolynomialRelations_3.valuation_tuple_number_field_condition_1) (cmp : IntegralPolynomialRelations_3.general_type_finite_sup_condition) (h_arg_10645 : IntegralPolynomialRelations_3.number_field_place_condition_2) (va : UniformPoints_1.ValuedFieldPolynomials_2.weighted_sequence_valuation_extension_condition) {K ι : Type} [Field K] [Algebra base_field K]
    [IsAlgClosed K] [Uncountable K] [Fintype ι] {N s c B m g e : ℕ} {T : Set (MvPolynomial (ι ⊕ Fin N) base_field)} {κ η : ι → K}
    (hs : card ι + N ≤ s) (hT : ∀ A ∈ T, ZeroFreePolydisc s A) (hη : IntegralPolynomialRelations_3.RelativelyClosedPullbackField s η) (hκ : IntegralPolynomialRelations_3.BoundedCentralizerWitness (U 35 (U 20 (U 9 (U 9 (U 3 g))))) (eval_eq_zero_of_mapped_theta_vanishing base_field η) κ)
    (h : UniformBounds_1.GeneralPosition_1.Dominates_1 e (UniformPoints_1.Y.projection_inverse_identities T κ)) (hm : (B + 1) ^ (s + 1) ≤ m) (eight_mul_sq_le_add_three_cube : 9 * ((s + 2) * m + m + s + B) + 9 ≤ g)
    (n : (s + 2) ^ 2 ^ (N + 16) ≤ c ∧ s ≤ c ∧ c ≤ B ∧ (N + 1) * (c + 2) ^ N ≤ B ∧
      9 * (U 9 s * ((U 9 s + 1) ^ s + s) + (U 9 s + 1) ^ s + U 9 s) + 9 ≤ g) : ∃ e, UniformBounds_1.GeneralPosition_1.Dominates_1 e (UniformPoints_1.Y.projection_inverse_identities T η) := by
  have : Algebra.IsAlgebraic ℚ base_field := AlgebraicClosure.isAlgebraic ℚ
  have : Countable base_field := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ base_field).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap base_field K).injective
  have cut : UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 s (UniformPoints_1.Y.projection_inverse_identities T κ) := ⟨ev κ '' T, by
    rintro _ ⟨A, a, rfl⟩
    exact (eventually_constant_adjoin_rank κ A).trans (hT A a).1, Set.ext fun x => by
      simp only [UniformPoints_1.Y.projection_inverse_identities, mem_setOf_eq, forall_mem_image, eval_partial_eval]⟩
  obtain ⟨L, W, _, _, _, _, ξ, d, w, M, M', co, r, hd, ⟨o⟩, hξ, matrix_directional_derivative, h_arg_6616, exi_122, ind, maximal_valuation_difference, weighted_idempotent_presentation, differential_subsystem_condition, has_prescribed_valuation_weights_1, local_pair_relation, det_scaled_evaluation_matrix, gt⟩ :=
    first uniform_points_of_valuation_extension polynomial_condition_of_number_field va cut h n.1 n.2.1 n.2.2.1 n.2.2.2.1
  have pr := minimal_relation_of_independent_eval cont_diff_and_polynomial_of_linear_generators finite_closure_of_mul_sub_mul h_arg_4023 (g := g) (X := UniformPoints_1.Y.projection_inverse_identities T κ) (κ := κ) (η := η) (by simpa using hs) hT n.2.2.2.2
    ((hκ.cont_diff_at_smul_fderiv_apply (IntegralPolynomialRelations_3.BoundedCentralizerWitness.self η)).dist_le_of_approximates_linear ((le_upper_bound 20 _).trans (le_upper_bound 35 _))) (fun _ => Iff.rfl) hξ
  clear n
  have g1 : g ≤ U 9 (U 9 (U 3 g)) := (le_upper_bound 3 g).trans ((le_upper_bound 9 _).trans (le_upper_bound 9 _))
  have scaled_observable_family : card M ≤ m := (elliptic_relation_descent matrix_directional_derivative).trans ((Nat.pow_le_pow_right (Nat.succ_pos B) (by simp; omega)).trans hm)
  have cM' : card M' ≤ m := (elliptic_relation_descent h_arg_6616).trans ((Nat.pow_le_pow_right (Nat.succ_pos B) (by simp; omega)).trans hm)
  clear hm
  have period_growth_1 : card (Option (Option (Fin d)) × M ⊕ M') ≤ (s + 2) * m + m := by
    rw [Fintype.card_sum, Fintype.card_prod]
    exact add_le_add (Nat.mul_le_mul (by simp; omega) scaled_observable_family) cM'
  generalize (s + 2) * m = q at eight_mul_sq_le_add_three_cube period_growth_1
  obtain ⟨c', cont_diff_at_smul_fderiv_apply, le'⟩ := exists_level_compatible_map cmp h_arg_10645 (fun k E _ _ _ _ _ _ => UniformPoints_1.ValuationBasis.Y.exists_map_of_aeval_eq_zero_iff k K E)
    (Sum.elim (fun q : Option (Option (Fin d)) × M => co q.1 q.2) r) (by omega) (hη.mono (by omega)) hκ
  obtain ⟨L', _, _, coordinate_values, h_arg_5938, -⟩ := exists_generic_point_of_prime (vanishingIdeal K {x | ∀ A ∈ T, aeval (Sum.elim η x) A = 0})
  have h_loc_11991 : ∀ P, aeval coordinate_values P = 0 ↔ ∀ x ∈ UniformPoints_1.Y.projection_inverse_identities T η, eval x P = 0 := fun P => (SetLike.ext_iff.1 h_arg_5938 P).trans (by
    simp only [mem_vanishingIdeal_iff, aeval_eq_eval, UniformPoints_1.Y.projection_inverse_identities])
  have c0 : card (ι ⊕ (Option (Option (Fin d)) × M ⊕ M')) = card ι + card (Option (Option (Fin d)) × M ⊕ M') := Fintype.card_sum
  have c1 : card (Fin N) = N := Fintype.card_fin N
  have c2 : card (Fin d) = d := Fintype.card_fin d
  obtain ⟨bounded_decomposition_of_component_bounds, hR'⟩ := trdeg_of_independent_coordinate_polynomials cont_diff_and_polynomial_of_linear_generators finite_closure_of_mul_sub_mul (τ := ι ⊕ (Option (Option (Fin d)) × M ⊕ M')) (M := M) (M' := M') (g := g) (T := T)
    (X := UniformPoints_1.Y.projection_inverse_identities T κ) (X' := UniformPoints_1.Y.projection_inverse_identities T η) (ξ := ξ) (coordinate_values := coordinate_values)
    (z := Sum.elim κ (Sum.elim (fun q : Option (Option (Fin d)) × M => co q.1 q.2) r)) (z' := Sum.elim η c')
    Sum.inl (fun o m => Sum.inr (Sum.inl (o, m))) (fun m => Sum.inr (Sum.inr m))
    (fun A h => (hT A h).mono (by omega)) (fun m hm => (matrix_directional_derivative m hm).trans_lt (by omega))
    (fun m hm => (h_arg_6616 m hm).trans_lt (by omega)) (by omega) cont_diff_at_smul_fderiv_apply (fun _ => Iff.rfl) hξ (fun _ => Iff.rfl) h_loc_11991 exi_122 ind maximal_valuation_difference
  refine valuation_specialization h_loc_11991 (fun o => exi_101 (Sum.elim η c' ∘ fun m : M => Sum.inr (Sum.inl (o, m)))) o bounded_decomposition_of_component_bounds hR' fun W' _ _ v valuation_bound_weighted_family exists_uniform_adjoint_residual_bound mixed_monomial_coordinate =>
    monomial_relation_base_change uniform_points_of_field_descent down sub (r := r) (r' := Sum.elim η c' ∘ fun m : M' => Sum.inr (Sum.inr m)) weighted_idempotent_presentation valuation_bound_weighted_family differential_subsystem_condition exists_uniform_adjoint_residual_bound (fun P hP => ?_) has_prescribed_valuation_weights_1 mixed_monomial_coordinate local_pair_relation det_scaled_evaluation_matrix gt
  exact (aeval_rename (fun m => Sum.inr (Sum.inr m)) (Sum.elim κ (Sum.elim (fun q : Option (Option (Fin d)) × M => co q.1 q.2) r)) P).symm.trans
    (le' ((aeval_rename (fun m => Sum.inr (Sum.inr m)) (Sum.elim η c') P).trans hP))

theorem integral_relations_of_norm_condition (uniform_points_of_valuation_extension : UniformPoints_1.S.intermediate_polynomial_hypothesis_3) (polynomial_condition_of_number_field : UniformPoints_1.S.principal_relation_ideal_degree_bound) (uniform_points_of_field_descent : UniformPoints_1.Y.field_point_uniform_lang_count_implication) (down : UniformBounds_1.mv_polynomial_elimination_condition) (sub : UniformBounds_1.parabolic_automorphism_condition) (cont_diff_and_polynomial_of_linear_generators : IntegralPolynomialRelations_3.field_valuation_hypothesis) (finite_closure_of_mul_sub_mul : IntegralPolynomialRelations_3.automorphic_norm_condition)
    (h_arg_4023 : IntegralPolynomialRelations_3.valuation_tuple_number_field_condition_1) (cmp : IntegralPolynomialRelations_3.general_type_finite_sup_condition) (h_arg_10645 : IntegralPolynomialRelations_3.number_field_place_condition_2) : UniformPoints_1.Y.number_field_subextension_bound := by
  intro va
  refine ⟨fun s => U 35 (U 20 (U 9 (U 9 (U 3 (99 * (exists_factorial_unit_bound s + 1)))))), bound, ?_⟩
  intro s K ι _ _ _ _ _ N T κ hs hT η hη hκ h
  obtain ⟨e, h⟩ := h
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube, triple_mul_le_cube, continuity_condition_9⟩ := scale_separation_estimates_1 s
  have exists_bezout_on_zero_locus : N ≤ s := (Nat.le_add_left N _).trans hs
  have h_ne_zero_678 : (N + 1) * (block_mem_lie_algebra_iff s + 2) ^ N ≤ (s + 1) * (block_mem_lie_algebra_iff s + 2) ^ s :=
    Nat.mul_le_mul (Nat.succ_le_succ exists_bezout_on_zero_locus) (Nat.pow_le_pow_right (Nat.succ_pos _) exists_bezout_on_zero_locus)
  have h_le_1824 : (s + 2) ^ 2 ^ (N + 16) ≤ block_mem_lie_algebra_iff s :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right exists_bezout_on_zero_locus 16))
  refine mid uniform_points_of_valuation_extension polynomial_condition_of_number_field uniform_points_of_field_descent down sub cont_diff_and_polynomial_of_linear_generators finite_closure_of_mul_sub_mul h_arg_4023 cmp h_arg_10645 va (c := block_mem_lie_algebra_iff s) (B := map_polynomial_family_comp s) (m := homogeneous_relation_matrix s) (g := 99 * (exists_factorial_unit_bound s + 1)) hs hT hη hκ h
    le_rfl ?_ ⟨h_le_1824, n1, ?_, h_ne_zero_678.trans ?_, ?_⟩
  all_goals
    clear h_ne_zero_678 h_le_1824 hκ
    omega

end UniformPoints_1.AlgebraicSubextension.Y
