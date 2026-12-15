import P.Core_M92971
import P.ContDiffAtSmulFderivApply_M99259
set_option autoImplicit false
open MvPolynomial ValuedFieldExtensions_6 E291425 FieldCoordinates_2
open Fintype (card)
open scoped Classical
noncomputable section
namespace IntegralPolynomialRelations_3.K

namespace ParameterIdentities
variable {σ τ K : Type} [Field K] [Algebra base_field K] [Fintype τ] {g : ℕ} {M : τ → MvPolynomial σ base_field}
theorem monomial_sum_bound (h : ∀ i, ∃ ν, M i = monomial ν 1) (d : ∀ i, (M i).totalDegree ≤ g) (c : card τ < g) : ZeroFreePolydisc g (∑ i, M i) := by
  refine ⟨totalDegree_finsetSum_le fun i _ => d i, fun m => ?_⟩
  choose ν e using h
  simp only [coeff_sum, e, coeff_monomial, Finset.sum_boole]
  rw [← Int.cast_natCast]
  exact rational_weight_normalization ((Finset.card_le_univ _).trans_lt c)
theorem zero_free_polydisc_variable_add_one (h : 3 ≤ g) (i : σ) : ZeroFreePolydisc g (X i + 1 : MvPolynomial σ base_field) := by
  have := monomial_sum_bound (g := g) (M := fun b : Bool => cond b (X i) 1) (Bool.forall_bool.2 ⟨⟨0, rfl⟩, _, rfl⟩)
    (Bool.forall_bool.2 ⟨(eval_one_commutes_translation (by omega)).1, (zero_free_polydisc_variable (by omega) i).1⟩) h
  rwa [Fintype.sum_bool] at this
variable [Fintype σ]
theorem transfer_definable_iff_from_distinguished_model (finite_closure_of_mul_sub_mul : automorphic_norm_condition) {a : σ → K} (s : ideal_degree_condition g (eval_eq_zero_of_mapped_theta_vanishing base_field a)) (h : ∀ i, ∃ ν, M i = monomial ν 1) (d : ∀ i, (M i).totalDegree < g)
    (l : card τ + card σ < g) : HasBoundedRelationComplexity (U 9 g) {c : τ → base_field | aeval a (∑ i, c i • M i) = 0} := fun c c' cont_diff_at_smul_fderiv_apply m => by
  refine (RingHom.ker_isPrime (aeval a : MvPolynomial σ base_field →ₐ[base_field] K)).isRadical
    ((vanishingIdeal_zeroLocus_eq_radical (K := base_field) _).le fun z o => ?_)
  obtain ⟨w, u⟩ := (finite_closure_of_mul_sub_mul base_field τ σ g l.le inferInstance).1 base_field c' c z cont_diff_at_smul_fderiv_apply.symm
  have e : ∀ (c : τ → base_field) (z : σ → base_field), aeval (Sum.elim c z) (∑ i, X (.inl i) * rename Sum.inr (M i)) = aeval z (∑ i, c i • M i) := fun c z => by
    simp only [map_sum, map_mul, map_smul, aeval_X, aeval_rename]
    rfl
  have p : ZeroFreePolydisc g (∑ i, X (.inl i) * rename Sum.inr (M i)) := monomial_sum_bound (fun i => (h i).elim fun ν e => ⟨_, by
    rw [e, rename_monomial, X, monomial_mul, mul_one]⟩) (fun i => (totalDegree_mul _ _).trans (by
      have := totalDegree_rename_le (Sum.inr : σ → τ ⊕ σ) (M i)
      have := d i
      rw [totalDegree_X]; omega)) (by omega)
  have v : eval_eq_zero_of_mapped_theta_vanishing base_field a ≤ eval_eq_zero_of_mapped_theta_vanishing base_field w := s.le fun P n q => (aeval_rename Sum.inr (Sum.elim c w) P).symm.trans
    ((u _ (q.exists_polynomial_lift_with_support (by omega) Sum.inr_injective)).1 ((aeval_rename Sum.inr (Sum.elim c' z) P).trans (o P n)))
  exact (e c' z).symm.trans ((u _ p).2 ((e c w).trans (v m)))
theorem exists_exponential_counting_parameters (g : ℕ) : (g + 1) ^ g + (g + g + 9) ≤ U 1 g :=
  have x : ∀ j, ArithmeticPolynomials_5.Le j (ArithmeticPolynomials_5.T 0 (U 0 g)) g := fun _ => .measure_singleton_eq_zero ((le_upper_bound 0 g).trans (ArithmeticPolynomials_5.le_iterate 0 _))
  mul_le_succ_bound 0 4 ((((x 0).add .exists_exponential_counting_parameters).pow (x 1)).add (((x 1).add (x 1)).add .exists_exponential_counting_parameters))
theorem ultrametric_theta_torsion_criterion {P : MvPolynomial σ base_field} (h : P.totalDegree ≤ g) (l : card σ ≤ g) : card P.support ≤ (g + 1) ^ g :=
  (Fintype.card_le_of_injective (fun (m : P.support) (i : σ) => (⟨m.1 i, Nat.lt_succ_of_le ((monomial_le_degreeOf i m.2).trans
    ((degreeOf_le_totalDegree P i).trans h))⟩ : Fin (g + 1))) fun _ _ e => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun e i))).trans
    (by rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_le_pow_right g.succ_pos l)
end ParameterIdentities
open ParameterIdentities
theorem exists_linear_map_of_smul_add (h_arg_4023 : valuation_tuple_number_field_condition_1) (finite_closure_of_mul_sub_mul : automorphic_norm_condition) : intermediate_field_elimination_condition_1 := fun K σ κ _ _ _ _ g l a => by
  have n := ParameterIdentities.exists_exponential_counting_parameters g
  have n' := le_upper_bound 9 (U 1 g)
  refine ⟨fun s c m => ?_, fun P d s => ?_⟩
  · have e : ∀ c : σ → base_field, c ∈ LinearMap.ker (Fintype.linearCombination base_field a) ↔ aeval a (∑ i, c i • (X i : MvPolynomial σ base_field)) = 0 := fun c => by
      simp only [map_sum, map_smul, aeval_X]
      rfl
    have f := transfer_definable_iff_from_distinguished_model (M := X) finite_closure_of_mul_sub_mul (s.2.mono (le_upper_bound 1 g)) (fun i => ⟨_, rfl⟩) (fun i => by rw [totalDegree_X]; omega) (by omega)
    refine Submodule.span_mono ?_ (((h_arg_4023 base_field σ κ (U 9 (U 1 g)) (by omega) inferInstance).2 (LinearMap.ker (Fintype.linearCombination base_field a))
      fun z z' u v => (e z').2 (f z z' u ((e z).1 v))).le m)
    exact fun c' o => ⟨o.1, fun i => (o.2 i).mono (period_block_projection (period_block_projection (c := 10) le_rfl))⟩
  have sp := ultrametric_theta_torsion_criterion d (by omega)
  have e : ∀ c : Option P.support → base_field, aeval (fun o : Option σ => o.elim (aeval a P) a) (∑ o, c o • (o.elim (X none)
      fun m => rename some (monomial m.1 1) : MvPolynomial (Option σ) base_field)) = c none • aeval a P + aeval a (∑ m : P.support, monomial m.1 (c (some m))) :=
    fun c => by
      rw [Fintype.sum_option, map_add, map_sum, map_sum, map_smul]
      refine congrArg₂ (· + ·) (congrArg _ (aeval_X _ _)) (Finset.sum_congr rfl fun m _ => ?_)
      rw [show monomial m.1 (c (some m)) = c (some m) • monomial m.1 (1 : base_field) by rw [smul_monomial, smul_eq_mul, mul_one], map_smul, map_smul]
      exact congrArg _ (aeval_rename _ _ _)
  have f := transfer_definable_iff_from_distinguished_model (M := fun o : Option P.support => o.elim (X none) fun m => rename some (monomial m.1 1)) finite_closure_of_mul_sub_mul (s.2.mono (le_upper_bound 1 g))
    (Option.forall.2 ⟨⟨_, rfl⟩, fun m => ⟨_, rename_monomial _ _ _⟩⟩) (Option.forall.2 ⟨(totalDegree_X _).trans_lt (by omega), fun m =>
      ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ((le_totalDegree m.2).trans d))).trans_lt (by omega)⟩)
    (by rw [Fintype.card_option, Fintype.card_option]; omega)
  obtain ⟨c, c1, c2⟩ := (finite_closure_of_mul_sub_mul base_field (Option P.support) κ (U 9 (U 1 g)) (by rw [Fintype.card_option]; omega) inferInstance).2.1
    fun o => o.elim (-1) fun m => P.coeff m.1
  have curve_point_vanishing_of_fiber_hypotheses := (c2 _ (zero_free_polydisc_variable_add_one (by omega) none)).1 (by simp)
  have integer_ring_criterion_of_saturation := (e c).symm.trans (f _ c c2 ((e _).trans (by
    exact (congrArg₂ (· + ·) (neg_one_smul base_field (aeval a P)) (congrArg (aeval a)
      ((Finset.sum_coe_sort P.support fun m => monomial m (P.coeff m)).trans P.support_sum_monomial_coeff))).trans (neg_add_cancel _))))
  rw [map_add, aeval_X, map_one, add_eq_zero_iff_eq_neg] at curve_point_vanishing_of_fiber_hypotheses
  rw [curve_point_vanishing_of_fiber_hypotheses, neg_one_smul, neg_add_eq_zero] at integer_ring_criterion_of_saturation
  have cf : ∀ n, (∑ m : P.support, monomial m.1 (c (some m))).coeff n = if h : n ∈ P.support then c (some ⟨n, h⟩) else 0 := fun n => by
    simp only [coeff_sum, coeff_monomial]
    split_ifs with h
    exacts [Eq.trans (Fintype.sum_eq_single (⟨n, h⟩ : P.support) fun m u => if_neg fun v => u (Subtype.ext v)) (if_pos rfl),
      Finset.sum_eq_zero fun m _ => if_neg fun v : m.1 = n => h (v ▸ m.2)]
  have exists_subst_hom_preserving_constant : (∑ m : P.support, monomial m.1 (c (some m))).support ⊆ P.support := fun n m =>
    by_contra fun h => mem_support_iff.1 m ((cf n).trans (dif_neg h))
  refine ⟨_, ⟨(totalDegree_le_of_support_subset exists_subst_hom_preserving_constant).trans (d.trans (le_upper_bound _ _)), fun n => ?_⟩, exists_subst_hom_preserving_constant, integer_ring_criterion_of_saturation.symm⟩
  rw [cf]
  split_ifs
  exacts [(c1 _).mono (period_block_projection (period_block_projection (c := 10) le_rfl)), normalized_weight_zero (le_trans (by omega) (add_le_succ_growth 69 g))]
end IntegralPolynomialRelations_3.K
