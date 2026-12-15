import P.PolynomialExpressionBoundMapOfMonomial_M25788
import P.MatrixMeasureMulLe_M87822
import P.PolynomialSpecializationConditionHolds_M25069
import P.AlgebraMapPre_M32813
import P.AevalWittConstantCoeff_M55976
import P.ExistsFieldExtensionOfIntegral_M28179
import P.EvalWeightedHomogeneousScale_M44801
import P.SupportPolynomialTopCoeff_M15677
import P.ExistsIndependentTestColumns_M34942
import P.MapWittPolynomialEval_M10684
import P.WittCoefficientConditionOfVariables_M75903
import P.PolynomialStepProperty_M10519
import P.Count_M25012
import P.ExistsBoundedLocalIdealExpansion_M62936
import P.PolynomialFiltrationMonotone_M19514
import P.DifferentialExactness_M80580
import P.ShiftedDifferentialExactness_M96972
import P.PowCoeffZero_M25230

section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2

section Weighted
variable {σ R M : Type} [CommRing R] [AddCommMonoid M] [LinearOrder M] (ω : σ → M)

private def rooted_direction_relation (w : M) (P : MvPolynomial σ R) : Prop :=
  ∀ e ∈ P.support, Finsupp.weight ω e < w

private def monomial_coefficient_condition (γ : R) (e : σ →₀ ℕ) (P : MvPolynomial σ R) : Prop :=
  rooted_direction_relation ω (Finsupp.weight ω e) (P - monomial e γ)

private lemma filtered_model_lift_sum {ι : Type} {w : M} (s : Finset ι) (f : ι → MvPolynomial σ R)
    (h : ∀ i ∈ s, rooted_direction_relation ω w (f i)) : rooted_direction_relation ω w (∑ i ∈ s, f i) := by
  classical
  intro e he
  obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.1 (support_sum he)
  exact h i hi e he

private lemma support_weight_le_monomial_weight {γ : R} {e d : σ →₀ ℕ} (hd : d ∈ (monomial e γ).support) :
    Finsupp.weight ω d ≤ Finsupp.weight ω e := by
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]

private lemma support_const_mul_variable {c : R} {s : σ} {e : σ →₀ ℕ}
    (he : e ∈ (C c * X s).support) : e = Finsupp.single s 1 := by
  classical
  rw [C_mul_X_eq_monomial] at he
  exact Finset.mem_singleton.1 (support_monomial_subset he)

private lemma monomial_coefficient_condition.exponent_le_sum_exponent_of_injective {γ : R} {e d : σ →₀ ℕ} {P : MvPolynomial σ R}
    (hP : monomial_coefficient_condition ω γ e P) (hd : d ∈ P.support) : Finsupp.weight ω d ≤ Finsupp.weight ω e := by
  classical
  have hsum : P = (P - monomial e γ) + monomial e γ := by ring
  rw [hsum] at hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact (hP d h).le
  · exact support_weight_le_monomial_weight ω h

private lemma filtered_model_lift_mul_right [IsOrderedCancelAddMonoid M]
    {w w' : M} {P Q : MvPolynomial σ R} (hP : rooted_direction_relation ω w P)
    (hQ : ∀ e ∈ Q.support, Finsupp.weight ω e ≤ w') : rooted_direction_relation ω (w + w') (P * Q) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q he)
  rw [map_add]
  exact add_lt_add_of_lt_of_le (hP a ha) (hQ b hb)

private lemma filtered_model_lift_mul_left [IsOrderedCancelAddMonoid M]
    {w w' : M} {P Q : MvPolynomial σ R}
    (hP : ∀ e ∈ P.support, Finsupp.weight ω e ≤ w) (hQ : rooted_direction_relation ω w' Q) :
    rooted_direction_relation ω (w + w') (P * Q) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q he)
  rw [map_add]
  exact add_lt_add_of_le_of_lt (hP a ha) (hQ b hb)

private lemma monomial_coefficient_condition.mul [IsOrderedCancelAddMonoid M]
    {γ δ : R} {e f : σ →₀ ℕ} {P Q : MvPolynomial σ R}
    (hP : monomial_coefficient_condition ω γ e P) (hQ : monomial_coefficient_condition ω δ f Q) : monomial_coefficient_condition ω (γ * δ) (e + f) (P * Q) := by
  classical
  have key : P * Q - monomial (e + f) (γ * δ) =
      (P - monomial e γ) * Q + monomial e γ * (Q - monomial f δ) := by
    rw [← monomial_mul_monomial]; ring
  unfold monomial_coefficient_condition
  rw [key, map_add]
  intro d hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact filtered_model_lift_mul_right ω hP (fun _ h' => hQ.exponent_le_sum_exponent_of_injective ω h') d h
  · exact filtered_model_lift_mul_left ω (fun _ h' => support_weight_le_monomial_weight ω h') hQ d h

private lemma monomial_coefficient_condition_one : monomial_coefficient_condition ω (1 : R) 0 (1 : MvPolynomial σ R) := by
  intro e he
  simp at he

private lemma monomial_coefficient_prod [IsOrderedCancelAddMonoid M]
    {ι : Type} (s : Finset ι) (γ : ι → R) (e : ι → σ →₀ ℕ)
    (P : ι → MvPolynomial σ R) (h : ∀ i ∈ s, monomial_coefficient_condition ω (γ i) (e i) (P i)) :
    monomial_coefficient_condition ω (∏ i ∈ s, γ i) (∑ i ∈ s, e i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using monomial_coefficient_condition_one ω
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul ω
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma monomial_coefficient_condition.pow [IsOrderedCancelAddMonoid M]
    {γ : R} {e : σ →₀ ℕ} {P : MvPolynomial σ R} (hP : monomial_coefficient_condition ω γ e P)
    (k : ℕ) : monomial_coefficient_condition ω (γ ^ k) (k • e) (P ^ k) := by
  induction k with
  | zero => simpa using monomial_coefficient_condition_one ω
  | succ k ih => rw [pow_succ, pow_succ, succ_nsmul]; exact ih.mul ω hP

private lemma monomial_coefficient_map [IsOrderedCancelAddMonoid M]
    (φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) (c : σ → R)
    (h : ∀ v, monomial_coefficient_condition ω (c v) (Finsupp.single v 1) (φ (X v))) (d : σ →₀ ℕ) :
    monomial_coefficient_condition ω (d.prod fun v k => c v ^ k) d (φ (monomial d 1)) := by
  classical
  have hφ : φ (monomial d 1) = ∏ v ∈ d.support, φ (X v) ^ d v := by
    rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
    simp
  have hd : ∑ v ∈ d.support, d v • Finsupp.single v 1 = d := by
    simp_rw [Finsupp.smul_single_one]
    exact Finsupp.sum_single d
  have := monomial_coefficient_prod ω d.support (fun v => c v ^ d v) (fun v => d v • Finsupp.single v 1)
    (fun v => φ (X v) ^ d v) fun v _ => (h v).pow ω (d v)
  rw [hd] at this
  rw [hφ]
  exact this

private lemma monomial_coefficient_condition.lift_differential_sum_eq [DecidableEq σ] {γ : R} {d e : σ →₀ ℕ} {P : MvPolynomial σ R}
    (hP : monomial_coefficient_condition ω γ d P) (hde : Finsupp.weight ω d ≤ Finsupp.weight ω e) :
    P.coeff e = if d = e then γ else 0 := by
  have h0 : (P - monomial d γ).coeff e = 0 := by
    by_contra eva_108
    exact absurd (hP e (mem_support_iff.2 eva_108)) (not_lt.2 hde)
  rw [coeff_sub, sub_eq_zero, coeff_monomial] at h0
  exact h0

end Weighted

private def prime_family_weight (p n m : ℕ) (v : RelationTerm fun _ : Fin n => m + 1) : Lex (Fin n → ℕ) :=
  toLex fun l => if v.1.1 = l then p ^ v.1.2 else 0

private lemma prime_family_weight_eq_lex (p n m : ℕ) (I : Mat_100 fun _ : Fin n => m + 1) :
    Finsupp.weight (prime_family_weight p n m) I = toLex (exists_ring_maps_with_nilpotent_images p I) := by
  rw [← toLex_ofLex (Finsupp.weight (prime_family_weight p n m) I)]
  congr 1
  funext l
  simp only [exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum]
  change (∑ x ∈ I.support, I x • (ofLex (prime_family_weight p n m x) : Fin n → ℕ)) l = _
  simp [Finset.sum_apply, prime_family_weight]

private lemma weighted_prod_eq_diagonal_prod (p m : ℕ) {n : ℕ} {S : Type} [CommRing S]
    (I : Mat_100 fun _ : Fin n => m + 1) (a : Fin n → Fin n → S) :
    (I.prod fun v k => (a v.1.1 v.1.1 ^ p ^ v.1.2) ^ k) = ∏ i, a i i ^ exists_ring_maps_with_nilpotent_images p I i := by
  classical
  simp only [exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm, Finsupp.prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1.1]
  · simp [← pow_mul, mul_comm]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem derivation_family_condition_holds : derivation_finset_family_compatibility := by
  intro p _ m n S _ P I a hI ha
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hw : ∀ w, Finsupp.weight (prime_family_weight p n m) (Finsupp.single w 1) = prime_family_weight p n m w := by
    intro w; simp [Finsupp.weight_apply]
  have hX : ∀ v, monomial_coefficient_condition (prime_family_weight p n m) (a v.1.1 v.1.1 ^ p ^ v.1.2) (Finsupp.single v 1)
      (polynomial_expression_bound_map_of_monomials p m a (X v)) := by
    intro v
    have hsplit : polynomial_expression_bound_map_of_monomials p m a (X v) - monomial (Finsupp.single v 1) (a v.1.1 v.1.1 ^ p ^ v.1.2) =
        ∑ k ∈ Finset.univ.erase v.1.1, C (a v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ := by
      have hm : ∀ b : S, C b * X v = monomial (Finsupp.single v 1) b := fun b => C_mul_X_eq_monomial
      rw [polynomial_expression_bound_map_of_monomials, aeval_X, ← Finset.add_sum_erase _ _ (Finset.mem_univ v.1.1), ← hm]
      exact add_sub_cancel_left _ _
    unfold monomial_coefficient_condition
    rw [hsplit, hw]
    refine filtered_model_lift_sum _ _ _ fun k hk => ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hlt | hgt
    · rw [ha _ _ hlt, zero_pow (pow_ne_zero _ hp.ne'), C_0, zero_mul]
      intro e he
      simp at he
    · intro e he
      rw [support_const_mul_variable he]
      refine lt_of_eq_of_lt (hw _) ?_
      exact ⟨v.1.1, fun i hi => by simp [prime_family_weight, hi.ne', (hi.trans hgt).ne'],
        by simp [prime_family_weight, hgt.ne', hp]⟩
  have hle : ∀ d ∈ P.support,
      Finsupp.weight (prime_family_weight p n m) d ≤ Finsupp.weight (prime_family_weight p n m) I := by
    intro d hd
    rw [prime_family_weight_eq_lex, prime_family_weight_eq_lex]
    exact hI d hd
  have hC : ∀ b, polynomial_expression_bound_map_of_monomials p m a (C b) = C b := fun b => by simp [polynomial_expression_bound_map_of_monomials]
  have h_loc_5629 : ∀ d ∈ P.support, (polynomial_expression_bound_map_of_monomials p m a (monomial d (P.coeff d))).coeff I =
      if d = I then P.coeff d * d.prod fun v k => (a v.1.1 v.1.1 ^ p ^ v.1.2) ^ k else 0 := by
    intro d hd
    rw [← mul_one (P.coeff d), ← C_mul_monomial, map_mul, hC, coeff_C_mul,
      (monomial_coefficient_map _ (polynomial_expression_bound_map_of_monomials p m a) _ hX d).lift_differential_sum_eq _ (hle d hd), mul_one, mul_ite, mul_zero]
  conv_lhs => rw [as_sum P]
  rw [map_sum, coeff_sum, Finset.sum_congr rfl h_loc_5629, Finset.sum_ite_eq', weighted_prod_eq_diagonal_prod]
  split_ifs with h
  · ring
  · simp only [mem_support_iff, not_not] at h
    rw [h, mul_zero]

end w_arith.V.CoprimeSumHypotheses

end

end

section

namespace w_arith.V.CoprimeSumHypotheses

theorem core_criterion_2 : siegel_generator_iteration_bounds := core_hypothesis_holds_1

theorem prime_finsupp_property : polynomial_atlas_condition_2 := prime_finsupp_property_alt

theorem coordinate_height_1 : number_field_differential_condition_4 :=
  prime_arithmetic_property
    (fun p _ => w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.finsupp_bound_of_specialization p (w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.witt_extended_weight_bound p)
      (w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.witt_auxiliary_weight_bound p) (w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.auxiliary_specialization_condition p))
    prime_finsupp_property

theorem period_index_condition_holds : period_index_condition := multivariate_poly_property

theorem multivariate_condition_of_prime_field_data : fraction_generator_mv_polynomial_condition :=
  polynomial_evaluation_condition_holds_3
    (fun p _ K _ _ => ⟨w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.variable_substitution p K,
      w_arith.exists_symplectic_action_with_shift.DifferentialExactness.differential_exactness_criterion p K w_arith.exists_symplectic_action_with_shift.DifferentialExactness.differential_exactness,
      w_arith.exists_symplectic_action_with_shift.DifferentialExactness.shifted_differential_exactness p K (w_arith.exists_symplectic_action_with_shift.DifferentialExactness.ideal_norm_character p) w_arith.exists_symplectic_action_with_shift.DifferentialExactness.differential_exactness,
      w_arith.exists_symplectic_action_with_shift.DifferentialExactness.differential_exactness_condition p K (w_arith.exists_symplectic_action_with_shift.DifferentialExactness.ideal_norm_character p) w_arith.exists_symplectic_action_with_shift.DifferentialExactness.differential_exactness⟩)
    coordinate_height_1 period_index_condition_holds

theorem polynomial_relation_condition_holds_8 : polynomial_relation_condition_13 := polynomial_relation_condition_holds_10

theorem polynomial_family_valid : polynomial_family_hypothesis_2 := polynomial_family_hypothesis_holds_1

theorem polynomial_frame_condition_holds : polynomial_frame_condition := polynomial_frame_condition_of_family_hypothesis polynomial_family_valid

theorem polynomial_substitution_of_auxiliary_bound : polynomial_substitution_condition_2 := auxiliary_poly_property polynomial_frame_condition_holds

theorem intermediate_field_valuation_spec : fraction_generator_specialization_condition := ring_property polynomial_family_valid polynomial_relation_condition_holds_8

theorem polynomial_base_property : witt_support_weight_lower_bound := witt_polynomial_condition_holds polynomial_family_valid polynomial_relation_condition_holds_8 polynomial_frame_condition_holds

theorem matrix_entry_poly : derivation_finset_family_compatibility := derivation_family_condition_holds

theorem polynomial_lifting : mv_polynomial_relation_lifting_condition := polynomial_substitution_condition_holds_5 polynomial_family_valid polynomial_relation_condition_holds_8

theorem multivariate_criterion_of_polynomial_lifting : mv_polynomial_criterion_2 :=
  polynomial_step_property intermediate_field_valuation_spec polynomial_base_property matrix_entry_poly polynomial_lifting

end w_arith.V.CoprimeSumHypotheses

end
