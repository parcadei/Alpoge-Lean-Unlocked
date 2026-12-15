module
public import P.PolynomialSizeBoundsMono_M20204

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2.finite_span_reduction
open MvPolynomial w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 w_arith.V.number_field_polynomial_2.PolynomialSubstitution_25
open Fintype (card)

theorem coefficient_height_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) : coefficient_height (P + Q) ≤ coefficient_height P + coefficient_height Q := by
  classical
  unfold coefficient_height
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      rw [show (P + Q).coeff a = P.coeff a + Q.coeff a from by simp]
      exact Int.natAbs_add_le _ _

theorem coefficient_height_X {σ : Type} (i : σ) : coefficient_height (X i : MvPolynomial σ ℤ) = 1 := by
  classical
  unfold coefficient_height
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  simp

theorem coefficient_height_neg {σ : Type} (P : MvPolynomial σ ℤ) : coefficient_height (-P) = coefficient_height P := by
  unfold coefficient_height
  rw [MvPolynomial.support_neg]
  simp only [MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem coefficient_height_mul_variables_le_one {σ : Type} (i j : σ) : coefficient_height (X i * X j : MvPolynomial σ ℤ) = 1 := by
  classical
  unfold coefficient_height
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  simp [MvPolynomial.support_monomial, MvPolynomial.coeff_monomial]

theorem height_sum_variables_le_card {ι : Type} [Fintype ι] : coefficient_height (∑ i, X i : MvPolynomial ι ℤ) ≤ card ι := by
  classical
  have key : ∀ s : Finset ι, coefficient_height (∑ i ∈ s, X i : MvPolynomial ι ℤ) ≤ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [coefficient_height]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      have := coefficient_height_add_le (X i) (∑ i ∈ s, X i)
      rw [coefficient_height_X] at this
      omega
  simpa using key Finset.univ

theorem one_add_sum_pos_and_ge (L : ℕ) : L ≤ size L :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le)

theorem projective_point_condition_mono_1 {σ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (exists_weighted_homogeneous_monic_relation : P.totalDegree ≤ b)
    (hnorm : coefficient_height P ≤ b) : projective_point_field_condition X b P :=
  ⟨exists_weighted_homogeneous_monic_relation, hnorm.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hX b))⟩

theorem projective_point_field_condition_mono_1 {σ : Type} {X b b' : ℕ} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (h : b ≤ b') (hP : projective_point_field_condition X b P) :
    projective_point_field_condition X b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hX h)⟩

variable {F : Type} [Field F] {𝒢 : Germ F} {a X L : ℕ}

theorem arithmetic_scale_of_bound_le {L' k k' : ℕ} (h : 𝒢.ArithmeticScaleConditions a X L k) (hL : L ≤ L') (hk : L' + submodule_dimension_bound_of_span a k' ≤ L + submodule_dimension_bound_of_span a k) :
    𝒢.ArithmeticScaleConditions a X L' k' :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (projective_point_field_condition_mono_1 (by have := h.2.2.1; omega) (polynomial_size_bounds_mono_2 hk) hs)⟩

variable [CharZero F]

theorem projective_point_of_domain_maps (hR : absolute_value_integral_condition) (hs : 𝒢.s ≤ a) (h_ne_zero_72 : a ≤ L) (hX : 2 ≤ X) {ι : Type} [Fintype ι]
    (hι : card ι ≤ a) (t : ι → 𝒢.K) (ht : ∀ i, 𝒢.EquivariantDomainMap X L (t i)) : 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 1) (∑ i, t i) := by
  classical
  have h := (hR F 𝒢 a X L).2.2.2.1 ι t (∑ i, MvPolynomial.X i) hs h_ne_zero_72 hX (hι.trans (Nat.lt_two_pow_self).le) ht
    (projective_point_condition_mono_1 hX ((MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => by
      rw [MvPolynomial.totalDegree_X]; have := two_le_twice_floor_exp_add_one L; omega))
      (height_sum_variables_le_card.trans (hι.trans (h_ne_zero_72.trans (one_add_sum_pos_and_ge L)))))
  simpa [map_sum, MvPolynomial.aeval_X] using h

theorem equivariant_domain_comparison (hR : absolute_value_integral_condition) (hs : 𝒢.s ≤ a) (h_ne_zero_72 : a ≤ L) (hX : 2 ≤ X) (ha : 1 ≤ a)
    (P : MvPolynomial (Fin 2) ℤ) (exists_weighted_homogeneous_monic_relation : P.totalDegree ≤ 2) (hnorm : coefficient_height P ≤ 2) {x y : 𝒢.K} (hx : 𝒢.EquivariantDomainMap X L x)
    (hy : 𝒢.EquivariantDomainMap X L y) : 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 1) (aeval ![x, y] P) :=
  (hR F 𝒢 a X L).2.2.2.1 (Fin 2) ![x, y] P hs h_ne_zero_72 hX
    (by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) ha) (fun l => by fin_cases l <;> assumption)
    (projective_point_condition_mono_1 hX (exists_weighted_homogeneous_monic_relation.trans (two_le_twice_floor_exp_add_one L)) (hnorm.trans (two_le_twice_floor_exp_add_one L)))

theorem equivariant_domain_sub (hR : absolute_value_integral_condition) (hs : 𝒢.s ≤ a) (h_ne_zero_72 : a ≤ L) (hX : 2 ≤ X) (ha : 1 ≤ a) {x y : 𝒢.K}
    (hx : 𝒢.EquivariantDomainMap X L x) (hy : 𝒢.EquivariantDomainMap X L y) : 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 1) (x - y) := by
  have h := equivariant_domain_comparison hR hs h_ne_zero_72 hX ha (MvPolynomial.X 0 + -MvPolynomial.X 1)
    ((MvPolynomial.totalDegree_add _ _).trans (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_neg]))
    ((coefficient_height_add_le _ _).trans (by simp [coefficient_height_X, coefficient_height_neg])) hx hy
  simpa [sub_eq_add_neg] using h

theorem domain_mul (hR : absolute_value_integral_condition) (hs : 𝒢.s ≤ a) (h_ne_zero_72 : a ≤ L) (hX : 2 ≤ X) (ha : 1 ≤ a) {x y : 𝒢.K}
    (hx : 𝒢.EquivariantDomainMap X L x) (hy : 𝒢.EquivariantDomainMap X L y) : 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 1) (x * y) := by
  have h := equivariant_domain_comparison hR hs h_ne_zero_72 hX ha (MvPolynomial.X 0 * MvPolynomial.X 1)
    ((MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])) (by rw [coefficient_height_mul_variables_le_one]; omega)
    hx hy
  simpa using h

end w_arith.V.number_field_polynomial_2.finite_span_reduction
