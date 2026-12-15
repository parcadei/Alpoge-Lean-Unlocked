module
public import P.DyadicScaleBounds_M53251
public import P.MemIffSupportWeightLe_M28137

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem coeff_mul_weighted_component {σ R : Type} [CommSemiring R] {w : σ → ℝ}
    {G : MvPolynomial σ R} {g : ℝ} (hG : G.IsWeightedHomogeneous w g) (A : MvPolynomial σ R) (c : ℝ)
    (d : σ →₀ ℕ) :
    (G * weightedHomogeneousComponent w c A).coeff d =
      if Finsupp.weight w d = g + c then (G * A).coeff d else 0 := by
  classical
  split_ifs with h
  · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with h2
    · rfl
    · by_cases hne_106 : G.coeff x.1 = 0
      · rw [hne_106, zero_mul, zero_mul]
      · exfalso
        apply h2
        have hx' : x.1 + x.2 = d := by simpa using hx
        rw [← hx', map_add, hG hne_106] at h
        linarith
  · rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with h2
    · by_cases hne_106 : G.coeff x.1 = 0
      · rw [hne_106, zero_mul]
      · exfalso
        apply h
        have hx' : x.1 + x.2 = d := by simpa using hx
        rw [← hx', map_add, hG hne_106, h2]
    · rw [mul_zero]

theorem finite_prime_set_bound : auxiliary_polynomial_condition_7 := by
  intro p _ ω n F G A w g hF hG hsum
  classical
  have hom : ∀ {Q : Pol_101 (preserves_product_and_polynomial p) not_independent_of_single_generator} {γ : ℝ}, Q ∈ weighted_polynomial_subspace p not_independent_of_single_generator (preserves_product_and_polynomial p) ω γ →
      Q.IsWeightedHomogeneous (fun v : RelationTerm not_independent_of_single_generator => ω v.1.1 * exists_monic_division_degree_bound p v) γ :=
    fun h _ hd => mem_weighted_polynomial_subspace_iff.1 h _ (mem_support_iff.2 hd)
  refine ⟨fun j => weightedHomogeneousComponent (fun v : RelationTerm not_independent_of_single_generator => ω v.1.1 * exists_monic_division_degree_bound p v) (w - g j) (A j),
    fun j => mem_iff_support_weight_le.2 fun m hm =>
      (weightedHomogeneousComponent_isWeightedHomogeneous _ _ (mem_support_iff.1 hm)).le, ?_⟩
  refine MvPolynomial.ext _ _ fun d => ?_
  have key := fun j => coeff_mul_weighted_component (hom (hG j)) (A j) (w - g j) d
  simp only [MvPolynomial.coeff_sum]
  by_cases h : Finsupp.weight (fun v : RelationTerm not_independent_of_single_generator => ω v.1.1 * exists_monic_division_degree_bound p v) d = w
  · have e : ∀ j ∈ Finset.range (n + 1), (G j *
        weightedHomogeneousComponent (fun v : RelationTerm not_independent_of_single_generator => ω v.1.1 * exists_monic_division_degree_bound p v) (w - g j) (A j)).coeff d =
        (G j * A j).coeff d := fun j _ => by
      rw [key j]
      exact if_pos (by rw [h]; ring)
    rw [Finset.sum_congr rfl e, hsum, MvPolynomial.coeff_sum]
  · have e : ∀ j ∈ Finset.range (n + 1), (G j *
        weightedHomogeneousComponent (fun v : RelationTerm not_independent_of_single_generator => ω v.1.1 * exists_monic_division_degree_bound p v) (w - g j) (A j)).coeff d = 0 :=
      fun j _ => by
        rw [key j]
        exact if_neg fun h' => h (by linarith)
    rw [Finset.sum_congr rfl e, Finset.sum_const_zero]
    by_contra eva_108
    exact h (hom hF eva_108)

end w_arith.Roth_1.NaturalScalarFamilyCondition
