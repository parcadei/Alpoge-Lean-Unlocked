import P.Core_M92971
import P.ContDiffAtSmulFderivApply_M99259
import P.ExistsQuarticDuplicationMatrix_M42371
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial hiding funext
open ValuedFieldExtensions_6 E291425 FieldCoordinates_2
open Fintype (card)
open scoped Classical
noncomputable section
namespace IntegralPolynomialRelations_3.K

namespace PolynomialModel
variable {K ι : Type} [Field K] [Algebra base_field K] {g : ℕ}
theorem lift {f : MvPolynomial ι K} (d : f.totalDegree ≤ g) (h : ∀ m, ∃ c, NormalizedWeightCoordinates g c ∧ algebraMap base_field K c = f.coeff m) :
    ∃ P, ZeroFreePolydisc g P ∧ map (algebraMap base_field K) P = f := by
  choose c c1 c2 using h
  obtain ⟨P, rfl⟩ : ∃ P, map (algebraMap base_field K) P = f := ⟨∑ m ∈ f.support, monomial m (c m), by
    simp only [map_sum, map_monomial, c2]
    exact f.as_sum.symm⟩
  refine ⟨P, ⟨le_of_eq_of_le ?_ d, fun m => ?_⟩, rfl⟩
  · rw [totalDegree, totalDegree, support_map_of_injective _ (algebraMap base_field K).injective]
  · rw [← (algebraMap base_field K).injective ((c2 m).trans (coeff_map _ _ _))]
    exact c1 m
theorem coordinate_derivative_of_simple_root (exp_ad_of_small_fixed_vector : number_field_valuation_product_condition_1) (cont_diff_and_polynomial_of_linear_generators : field_valuation_hypothesis) (hK : IsAlgClosed K) {x : K} (h : PolynomialMethods.K.is_lie_invariant.PolynomialModel.HermitianLieRepresentation g x) : ∃ c, NormalizedWeightCoordinates (U (1 + 1) g) c ∧ algebraMap base_field K c = x := by
  obtain ⟨P, p, z, t, n⟩ := h
  have b := add_le_succ_growth 0 g
  obtain ⟨P, q, rfl⟩ := lift (ι := Empty ⊕ Unit) (g := U 1 g) (f := P) (p.1.trans (le_upper_bound 1 g)) fun m =>
    ((exp_ad_of_small_fixed_vector K Empty Empty g (Nat.zero_le g) hK).2.2.2.1 _ (p.2 m)).imp fun _ u => ⟨u.1.mono (le_trans (by omega) b), u.2⟩
  have e : ∀ y : K, PolynomialMethods.ev ((), y) (map (algebraMap base_field K) P) = aeval (fun _ : Unit => y) (rename (fun _ => ()) P) := fun y =>
    ((eval_map _ _ _).trans (congrArg (aeval · P) (funext (Sum.rec (fun e => e.elim) fun _ => rfl)))).trans (aeval_rename _ _ _).symm
  rw [e] at z n
  have o : rename (fun _ => ()) P ≠ 0 := fun u => n (by rw [u, map_zero])
  have a : IsAlgebraic base_field x := by_contra fun u => o (algebraicIndependent_iff.1
    ((algebraicIndependent_unique_type_iff (x := fun _ : Unit => x)).2 u) _ z)
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one base_field x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
  rw [← growth_comp_add 1 1 g]
  refine ⟨c, (cont_diff_and_polynomial_of_linear_generators base_field Unit Empty (U 1 g) (le_trans (show 1 + 0 ≤ _ by omega) b)).2.2.2.2.2.1 (fun _ => c)
    ⟨_, o, q.exists_polynomial_lift_with_support (le_trans (by omega) b) ?_, ?_⟩, rfl⟩
  · rintro (e | _) (e' | _) -
    exacts [e.elim, e.elim, e'.elim, rfl]
  · exact (map_eq_zero (algebraMap base_field K)).1 ((aeval_algebraMap_apply K (fun _ : Unit => c) _).symm.trans z)
end PolynomialModel
open PolynomialModel
theorem prime_ideal_bound_of_valuation (exp_ad_of_small_fixed_vector : number_field_valuation_product_condition_1) (finite_closure_of_mul_sub_mul : automorphic_norm_condition) (cont_diff_and_polynomial_of_linear_generators : field_valuation_hypothesis) : valuation_tuple_number_field_condition_1 := fun K σ κ _ _ _ _ g hc hK => by
  have b := add_le_succ_growth 0 g
  refine ⟨fun S a un transfer_definable_iff_from_distinguished_model => ?_, fun V transfer_definable_iff_from_distinguished_model => le_antisymm ((PolynomialMethods.K.is_lie_invariant.le_span_unique_bounded_vectors V).trans (Submodule.span_le.2 ?_)) (Submodule.span_le.2 fun _ => And.left)⟩
  swap
  · rintro c ⟨i, Z, e, u⟩
    obtain ⟨c', n, cont_diff_at_smul_fderiv_apply⟩ := (finite_closure_of_mul_sub_mul base_field σ Empty (U 1 g) (le_trans (show card σ + 0 ≤ _ by omega) b) inferInstance).2.1 c
    have m : c' ∈ V := transfer_definable_iff_from_distinguished_model c c' (cont_diff_at_smul_fderiv_apply.dist_le_of_approximates_linear (le_upper_bound 1 g)) e.1
    have z : ∀ j, c j = 0 ↔ c' j = 0 := fun j => by simpa only [aeval_X] using cont_diff_at_smul_fderiv_apply (X j) (zero_free_polydisc_variable (le_trans (by omega) b) j)
    rw [← u ((c' i)⁻¹ • c') ⟨V.smul_mem _ m, inv_mul_cancel₀ fun y => one_ne_zero (e.2.1.symm.trans ((z i).2 y)),
      fun j y => mul_eq_zero_of_right _ ((z j).1 (e.2.2 j y))⟩]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, fun j => (n j).mono (period_block_projection le_rfl)⟩)
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap base_field K).injective
  have hc' : card (κ ⊕ σ) + card Empty ≤ g := show card (κ ⊕ σ) + 0 ≤ g by rw [Fintype.card_sum]; omega
  have n := (cont_diff_and_polynomial_of_linear_generators K (κ ⊕ σ) Empty g hc').2.2.2.1
  have group_action_of_lie_data := Set.finite_of_encard_le_coe n
  rw [group_action_of_lie_data.encard_eq_coe_toFinset_card, Nat.cast_le] at n
  obtain ⟨x1, -, deformed_anticommutator, -, -, cubic_parameter_bound⟩ := exp_ad_of_small_fixed_vector K (κ ⊕ σ) Empty g hc' hK
  obtain ⟨φ, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ : ∃ φ : MvPolynomial (κ ⊕ σ) base_field → MvPolynomial σ K, (∀ P, (φ P).totalDegree ≤ P.totalDegree) ∧
      ∀ (x : σ → K) P, aeval x (φ P) = aeval (Sum.elim a x) P :=
    ⟨fun P => aeval (Sum.elim (fun i => C (a i)) X) (map (algebraMap base_field K) P), fun P => (PolynomialMethods.K.is_lie_invariant.total_degree_aeval_weighted_le (Sum.rec
      (fun _ => (totalDegree_C _).trans_le zero_le_one) fun _ => (totalDegree_X _).le) _).trans (Finset.sup_mono (support_map_subset _ _)),
      fun x P => (comp_aeval_apply _ (aeval x) _).trans ((aeval_map_algebraMap K _ P).trans
        (congrArg (aeval · P) (funext (Sum.rec (fun _ => aeval_C _ _) fun _ => aeval_X _ _))))⟩
  have l : g ≤ U 2 g := le_upper_bound 2 g
  have blm_100 : 65536 ≤ U 2 g := le_add_self.trans (add_le_succ_growth 1 g)
  obtain ⟨c1, c2⟩ := PolynomialMethods.K.is_lie_invariant.PolynomialModel.exists_quartic_duplication_matrix (R := U 2 g) (S := {x | Sum.elim a x ∈ S}) (𝓕 := group_action_of_lie_data.toFinset.image φ) blm_100 ((le_self_add.trans hc).trans l)
    (fun x u x' v => transfer_definable_iff_from_distinguished_model _ _ (fun P p => by simpa only [definable_formula_exists_arrays] using v _ (Finset.mem_image_of_mem _ (group_action_of_lie_data.mem_toFinset.2 p))) u)
    (Finset.forall_mem_image.2 fun P p => (bracket_quadratic_form_le P).trans ((group_action_of_lie_data.mem_toFinset.1 p).1.trans l)) (Finset.card_image_le.trans (n.trans root_submonoid_le))
  have integral_base_of_positive_level : PolynomialMethods.A 4 (U 2 g) ≤ U 9 g := (polynomial_method_bound (k := 4) (c := 2) le_rfl).trans root_submonoid_le
  have t8 : PolynomialMethods.A 8 (U 2 g) ≤ U 10 g := polynomial_method_bound (k := 8) (c := 2) le_rfl
  refine ⟨c1.trans integral_base_of_positive_level, fun q u => ⟨bounded_ideal_complexity.mono (c2 q u).1 integral_base_of_positive_level, fun em => le_antisymm (((c2 q u).2 x1 (deformed_anticommutator un) ?_).trans
    (Ideal.span_mono fun f m => ⟨m.1, lift (m.2.1.trans (t8.trans root_submonoid_le)) fun i => (m.2.2 i).elim
      (fun z => ⟨0, normalized_weight_zero (le_trans (by omega) (add_le_succ_growth 14 g)), (map_zero _).trans z.symm⟩) fun z =>
        (coordinate_derivative_of_simple_root exp_ad_of_small_fixed_vector cont_diff_and_polynomial_of_linear_generators hK z).imp fun _ y => ⟨y.1.mono (period_block_projection t8), y.2⟩⟩)) (Ideal.span_le.2 fun _ => And.left)⟩⟩
  refine PolynomialMethods.K.is_lie_invariant.PolynomialModel.bounded_automorphy_reindex (S := fun z : κ ⊕ σ → K => z ∈ S) (by omega) ((cubic_parameter_bound S).1 transfer_definable_iff_from_distinguished_model) (fun t : Unit × (σ → K) => Sum.elim a t.2)
    (j := fun p : (κ ⊕ σ) × Unit => (p.1.elim em.elim' fun i => .inr (i, ()) : Empty ⊕ σ × Unit)) ?_ fun _ => funext ?_
  · rintro ⟨i | i, _⟩ ⟨j | j, _⟩ e
    exacts [em.elim i, em.elim i, em.elim j, congrArg (fun y => (Sum.inr y, ())) (Prod.mk.inj (Sum.inr.inj e)).1]
  · rintro ⟨i | i, _⟩
    exacts [em.elim i, rfl]
end IntegralPolynomialRelations_3.K
