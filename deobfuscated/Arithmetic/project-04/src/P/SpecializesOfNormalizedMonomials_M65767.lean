import P.RankedValueSpace_M16746
import P.ExistsUniversalSupportPolynomial_M69354
import P.FinrankAdjoinLeCardOfGaloisLabels_M73481
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.IntegralPolynomialRelation.Y
open MvPolynomial Set UniformPoints_1.W UniformPoints_1.Y UniformPoints_1.ValuedPolynomialExtension_1.W
open IntegralPolynomialRelations_3 (ZeroFreePolydisc U)
open DynamicalSetting_1 (base_field)
theorem normalized_inverse_homogeneous_bound (s : ℕ) : has_normalized_inverse_data 20 6 s (hom_100 s) :=
  have m : has_normalized_inverse_data 20 2 s ((s + 1) ^ s) := .pow (.resolution_step_of_smooth .measure_singleton_eq_zero) .measure_singleton_eq_zero
  show has_normalized_inverse_data 20 6 s ((s + 1) ^ s * (s + 1) ^ s + s * s + s + 1) from .resolution_step_of_smooth (.add (.add (.mul m m) (.mul .measure_singleton_eq_zero .measure_singleton_eq_zero)) .measure_singleton_eq_zero)
theorem specializes_of_normalized_monomials (z x : ℕ) : (U 30 ∘ fun n => U 9 (AdicFiberLiftingHypotheses 19 (100 ^ 4) (n + z))) x ≤ AdicFiberLiftingHypotheses 19 (101 ^ 4) (x + z) := by
  have a : has_normalized_inverse_data 19 (100 ^ 4) (x + z) (AdicFiberLiftingHypotheses 19 (100 ^ 4) (x + z)) := le_rfl
  rw [Function.comp_apply]
  exact (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (factor_pos_and_le 30 _) (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (factor_pos_and_le 9 _) a)).mono
theorem uniform_polynomial_condition_of_prime_bounds (exists_injective_aeval_in_adjoin : UniformPoints_1.Y.subst_hom_valuation_extension) (integral_relations_of_norm_condition : UniformPoints_1.Y.number_field_subextension_bound) (uniform_points_of_polynomial_relations : UniformPoints_1.Y.number_field_subextension_hypothesis) (exi_138 : IntegralPolynomialRelations_3.eventual_linear_change_height_criterion) (finite_closure_of_mul_sub_mul : IntegralPolynomialRelations_3.automorphic_norm_condition) (sub : UniformBounds_1.parabolic_automorphism_condition) (exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition) : UniformPoints_1.Y.number_field_subextension_criterion := by
  intro exists_monic_division_degree_bound wp
  obtain ⟨C₁, b₁, integral_relations_of_norm_condition⟩ := integral_relations_of_norm_condition exists_monic_division_degree_bound
  obtain ⟨C₂, b₂, uniform_points_of_polynomial_relations⟩ := uniform_points_of_polynomial_relations exists_monic_division_degree_bound wp
  refine ⟨_, fun _ => le_rfl, fun s k _ _ _ N l t ht S ⟨T, d, hS⟩ ⟨e, dom⟩ => ?_⟩
  obtain ⟨n, hn, g, coordinate_valuation_data, hg⟩ := UniformPoints_1.ComputableDegreeBounds.integral_coordinate_specialization T fun A m => (d A m).1
  obtain rfl : {x | ∀ i, eval x (g i) = 0} = S := Set.ext fun x => ⟨fun r => hS.ge (hg x r), fun r i => hS.le r _ (coordinate_valuation_data i)⟩
  choose a am ha using fun i => exists_bounded_monomial_expansion (d _ (coordinate_valuation_data i)).1
  have : Algebra.IsAlgebraic ℚ base_field := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra base_field k := (IsAlgClosed.lift (R := ℚ) (S := base_field) (M := k)).toRingHom.toAlgebra
  obtain ⟨K, _, _, _, _, _, _, -⟩ := exi_138 base_field k
  have p : (s + 1) ^ N ≤ (s + 1) ^ s := Nat.pow_le_pow_right s.succ_pos l
  have p2 := Nat.mul_le_mul (hn.trans p) p
  have projection_eq_of_bracket_eq_zero := Nat.le_mul_self ((s + 1) ^ s)
  have transpose_mul_form_eq_form_mul := Nat.mul_le_mul_right s l
  have zero_free_polydisc_iff_ring_bifiltration (i : Fin n) : ZeroFreePolydisc (hom_100 s) (map (Int.castRingHom base_field) (exists_universal_support_polynomial N s i)) :=
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((total_degree_support_polynomial i).trans (by unfold hom_100; omega)), fun m => by
      rw [coeff_map]
      exact IntegralPolynomialRelations_3.rational_weight_normalization ((coeff_support_polynomial_le i m).trans_lt (by unfold hom_100; omega))⟩
  have cd : Fintype.card (Fin n × (Fin N → Fin (s + 1))) + N + 1 ≤ hom_100 s := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    unfold hom_100
    omega
  have ev (E : Type) [Field E] [Algebra k E] [Algebra base_field E] (i x) :
      aeval (Sum.elim (fun q : Fin n × (Fin N → Fin (s + 1)) => algebraMap k E (a q.1 q.2)) x) (map (Int.castRingHom base_field) (exists_universal_support_polynomial N s i)) = aeval x (g i) := by
    rw [ha i, universal_polynomial_eq_sum]
    simp
  have mem (q : Fin n × (Fin N → Fin (s + 1))) : a q.1 q.2 ∈ IntermediateField.adjoin ℚ t := (am _ _).elim fun α r => r ▸ (d _ (coordinate_valuation_data _)).2 α
  have gradient_eq_fderiv_sum (E : Type) [Field E] [Algebra k E] [Algebra base_field E] : projection_inverse_identities (range fun i : Fin n => map (Int.castRingHom base_field) (exists_universal_support_polynomial N s i)) (fun q => algebraMap k E (a q.1 q.2)) = {x | ∀ i, aeval x (g i) = 0} :=
    Set.ext fun x => forall_mem_range.trans (forall_congr' fun i => by rw [ev])
  obtain ⟨m, hm, η, cont_diff_at_smul_fderiv_apply, gp⟩ := exists_injective_aeval_in_adjoin K _ (fun n => U 9 (AdicFiberLiftingHypotheses 19 (100 ^ 4) (n + hom_100 s))) (fun _ _ h => IntegralPolynomialRelations_3.root_submonoid_le le_rfl (adic_fiber_bound_mono le_rfl le_rfl (Nat.add_le_add_right h _)))
    (fun n => ((Nat.le_add_right n _).trans le_adic_fiber_bound).trans (IntegralPolynomialRelations_3.le_upper_bound _ _)) fun q : Fin n × (Fin N → Fin (s + 1)) => algebraMap k K (a q.1 q.2)
  have matrix_tuple_value : ∀ A ∈ range fun i : Fin n => map (Int.castRingHom base_field) (exists_universal_support_polynomial N s i), ZeroFreePolydisc (m + hom_100 s) A := forall_mem_range.2 fun i => (zero_free_polydisc_iff_ring_bifiltration i).mono (Nat.le_add_left _ _)
  replace cont_diff_at_smul_fderiv_apply := cont_diff_at_smul_fderiv_apply.mono (Nat.le_add_right m (hom_100 s))
  obtain ⟨r, hr, P, coordinate_components_invariant_1, ⟨x, summand_witt_lift, xz⟩, exists_computable_phase_bound⟩ := uniform_points_of_polynomial_relations (m + hom_100 s) K _ N _ η (by omega) matrix_tuple_value cont_diff_at_smul_fderiv_apply (integral_relations_of_norm_condition (m + hom_100 s) K _ N _ _ (by omega) matrix_tuple_value η cont_diff_at_smul_fderiv_apply
    (gp.dist_le_of_approximates_linear (((b₁ _).trans (adic_fiber_bound_mono (by omega) (by norm_num) le_rfl)).trans (IntegralPolynomialRelations_3.le_upper_bound _ _)))
    ⟨e, (congrArg (UniformBounds_1.GeneralPosition_1.Dominates_1 e) (gradient_eq_fderiv_sum K)).mpr (eval_eq_zero_of_aeval_eq_zero_of_indep sub exists_ring_model_of_product_independence dom)⟩)
  have c₂ : has_normalized_inverse_data 19 (100 ^ 3) (m + hom_100 s) (C₂ (m + hom_100 s)) := b₂ _
  have c₁ : has_normalized_inverse_data 19 (100 ^ 3) (m + hom_100 s) N := .measure_singleton_eq_zero
  have c₀ : has_normalized_inverse_data 19 (100 ^ 3 + 1) (m + hom_100 s) (Fintype.card (Fin n × (Fin N → Fin (s + 1)))) := .measure_singleton_eq_zero
  have c₃ : has_normalized_inverse_data 19 (100 ^ 4) (m + hom_100 s) (Fintype.card (Fin n × (Fin N → Fin (s + 1))) + r * N + 1) := (has_normalized_inverse_data.resolution_step_of_smooth (b := 1) (c₀.add (has_normalized_inverse_data.mul (hr.trans c₂) c₁))).mono
  have c₄ : has_normalized_inverse_data 19 (100 ^ 4) (m + hom_100 s) (C₂ (m + hom_100 s)) := c₂.mono
  have h_loc_8047 : has_normalized_inverse_data 20 6 s (101 ^ 4) := .pow .exists_exponential_counting_parameters .exists_exponential_counting_parameters
  have c₆ : has_normalized_inverse_data 20 10 s (100 ^ 3) := .pow .exists_exponential_counting_parameters .exists_exponential_counting_parameters
  have h_loc_2858 : has_normalized_inverse_data 20 (100 ^ 1) s (AdicFiberLiftingHypotheses 19 (100 ^ 3) (m + hom_100 s)) := (bound (normalized_inverse_homogeneous_bound s) h_loc_8047 c₆ (specializes_of_normalized_monomials _) (by omega) hm).mono
  exact (congrArg (complex_realization_condition _ _) (gradient_eq_fderiv_sum k)).mp (exists_quartic_duplication_matrix finite_closure_of_mul_sub_mul ht mem (fun A v => (matrix_tuple_value A v).mono le_adic_fiber_bound) gp c₃ (coordinate_components_invariant_1.mono c₄) (coordinate_components_invariant_1.1.trans (c₂.trans h_loc_2858)) summand_witt_lift xz exists_computable_phase_bound)
end UniformPoints_1.IntegralPolynomialRelation.Y
