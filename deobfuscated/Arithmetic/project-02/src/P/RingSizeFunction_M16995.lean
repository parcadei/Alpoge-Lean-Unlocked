import P.CardBoundedMultiindicesEqChooseTwo_M51030

noncomputable section

open MvPolynomial Matrix

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.number_ring_ideal_factorization_condition.MvPolynomialEmbedding

open PolynomialDegree_7

private structure RingSizeFunction {R : Type*} [CommRing R] (ν : R → ℕ) : Prop where
  map_zero : ν 0 = 0
  map_one : ν 1 = 1
  map_neg : ∀ x, ν (-x) = ν x
  map_add_le : ∀ x y, ν (x + y) ≤ ν x + ν y
  map_mul_le : ∀ x y, ν (x * y) ≤ ν x * ν y

private def coefficient_complexity_2 {R σ : Type*} [CommRing R] (ν : R → ℕ) (p : MvPolynomial σ R) : ℕ :=
  ∑ m ∈ p.support, ν (p.coeff m)

section DifferentialCoordinateSystem

variable {R σ : Type*} [CommRing R] {ν : R → ℕ}

private theorem valuation_sum_mul_le (hν : RingSizeFunction ν) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) :=
  Finset.le_sum_of_subadditive ν hν.map_zero.le hν.map_add_le s f

private theorem map_prod_le_prod (hν : RingSizeFunction ν) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ν (∏ i ∈ s, f i) ≤ ∏ i ∈ s, ν (f i) :=
  Finset.le_prod_of_submultiplicative ν hν.map_one.le hν.map_mul_le s f

private theorem coefficient_complexity_eq_sum_1 (hν : RingSizeFunction ν) {p : MvPolynomial σ R}
    {S : Finset (σ →₀ ℕ)} (hS : p.support ⊆ S) :
    coefficient_complexity_2 ν p = ∑ m ∈ S, ν (p.coeff m) := by
  unfold coefficient_complexity_2
  refine Finset.sum_subset hS fun m _ hm => ?_
  rw [notMem_support_iff.mp hm, hν.map_zero]

private theorem coefficient_complexity_monomial_1 (hν : RingSizeFunction ν) (s : σ →₀ ℕ) (c : R) :
    coefficient_complexity_2 ν (monomial s c) = ν c := by
  classical
  rw [coefficient_complexity_eq_sum_1 hν support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem coeff_size_le_coefficient_complexity (hν : RingSizeFunction ν) (p : MvPolynomial σ R)
    (m : σ →₀ ℕ) : ν (p.coeff m) ≤ coefficient_complexity_2 ν p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => ν (p.coeff m)) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.mp hm, hν.map_zero]
    exact Nat.zero_le _

private theorem coefficient_complexity_zero_1 :
    coefficient_complexity_2 ν (0 : MvPolynomial σ R) = 0 := by
  simp [coefficient_complexity_2]

private theorem coefficient_complexity_add_le [DecidableEq σ] (hν : RingSizeFunction ν)
    (p q : MvPolynomial σ R) :
    coefficient_complexity_2 ν (p + q) ≤ coefficient_complexity_2 ν p + coefficient_complexity_2 ν q := by
  rw [coefficient_complexity_eq_sum_1 hν support_add,
    coefficient_complexity_eq_sum_1 hν (Finset.subset_union_left (s₂ := q.support)),
    coefficient_complexity_eq_sum_1 hν (Finset.subset_union_right (s₁ := p.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by
    exact hν.map_add_le _ _

private theorem ring_size_function_coefficient_complexity [DecidableEq σ] (hν : RingSizeFunction ν) :
    RingSizeFunction (coefficient_complexity_2 (σ := σ) ν) where
  map_zero := coefficient_complexity_zero_1
  map_one := by
    rw [show (1 : MvPolynomial σ R) = monomial 0 1 by rw [← C_1, C_apply],
      coefficient_complexity_monomial_1 hν, hν.map_one]
  map_neg p := by
    simp only [coefficient_complexity_2, support_neg, coeff_neg, hν.map_neg]
  map_add_le := coefficient_complexity_add_le hν
  map_mul_le p q := by
    have h : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
        monomial (a + b) (p.coeff a * q.coeff b) := by
      conv_lhs => rw [p.as_sum, q.as_sum]
      rw [Finset.sum_mul_sum]
      simp only [monomial_mul_monomial]
    have hsum := fun {ι : Type _} (s : Finset ι) (f : ι → MvPolynomial σ R) =>
      Finset.le_sum_of_subadditive (coefficient_complexity_2 ν) (coefficient_complexity_zero_1).le
        (coefficient_complexity_add_le hν) s f
    rw [h]
    calc _ ≤ ∑ a ∈ p.support, coefficient_complexity_2 ν
          (∑ b ∈ q.support, monomial (a + b) (p.coeff a * q.coeff b)) := hsum _ _
      _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support,
          coefficient_complexity_2 ν (monomial (a + b) (p.coeff a * q.coeff b)) :=
        Finset.sum_le_sum fun a _ => hsum _ _
      _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, ν (p.coeff a) * ν (q.coeff b) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          rw [coefficient_complexity_monomial_1 hν]
          exact hν.map_mul_le _ _
      _ = coefficient_complexity_2 ν p * coefficient_complexity_2 ν q := by
        rw [coefficient_complexity_2, coefficient_complexity_2, Finset.sum_mul_sum]

private theorem nat_abs_ring_size : RingSizeFunction Int.natAbs where
  map_zero := rfl
  map_one := rfl
  map_neg := Int.natAbs_neg
  map_add_le := Int.natAbs_add_le
  map_mul_le x y := (Int.natAbs_mul x y).le

private theorem det_size_le_factorial_mul_pow {n : Type*} [Fintype n] [DecidableEq n] (hν : RingSizeFunction ν)
    (M : Matrix n n R) {E : ℕ} (hE : ∀ i j, ν (M i j) ≤ E) :
    ν M.det ≤ (Fintype.card n).factorial * E ^ Fintype.card n := by
  rw [det_apply]
  refine (valuation_sum_mul_le hν _ _).trans ?_
  calc ∑ τ : Equiv.Perm n, ν (Equiv.Perm.sign τ • ∏ i, M (τ i) i)
        ≤ ∑ h_arg_5252 : Equiv.Perm n, E ^ Fintype.card n := by
        refine Finset.sum_le_sum fun τ _ => ?_
        have hs : ν (Equiv.Perm.sign τ • ∏ i, M (τ i) i) = ν (∏ i, M (τ i) i) := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h]
          · rw [one_smul]
          · rw [Units.neg_smul, one_smul, hν.map_neg]
        rw [hs]
        refine (map_prod_le_prod hν _ _).trans ?_
        exact (Finset.prod_le_pow_card _ _ _ fun i _ => hE _ _).trans_eq (by rw [Finset.card_univ])
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]

end DifferentialCoordinateSystem

private theorem coefficient_complexity_is_ring_size :
    RingSizeFunction (coefficient_complexity_2 (σ := Fin 3 →₀ ℕ) Int.natAbs) :=
  ring_size_function_coefficient_complexity nat_abs_ring_size

private theorem ring_size_function_coefficient_complexity_1 :
    RingSizeFunction (coefficient_complexity_2 (σ := Fin 3) (coefficient_complexity_2 (σ := Fin 3 →₀ ℕ) Int.natAbs)) :=
  ring_size_function_coefficient_complexity coefficient_complexity_is_ring_size

private theorem universal_polynomial_pderiv_complexity_le (δ : ℕ) (i : Fin 3) :
    coefficient_complexity_2 (coefficient_complexity_2 Int.natAbs) (pderiv i (universal_ternary_form δ)) ≤ (bounded_finsupp_multiindices_1 δ).card * δ := by
  rw [universal_ternary_form, map_sum]
  refine (valuation_sum_mul_le ring_size_function_coefficient_complexity_1 _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_le_sum fun μ hμ => ?_
  rw [pderiv_monomial, coefficient_complexity_monomial_1 coefficient_complexity_is_ring_size, one_mul]
  refine (coefficient_complexity_is_ring_size.map_mul_le _ _).trans ?_
  have h1 : coefficient_complexity_2 Int.natAbs (X μ) = 1 := by
    rw [X, coefficient_complexity_monomial_1 nat_abs_ring_size]
    rfl
  have h2 : ((μ i : ℕ) : MvPolynomial (Fin 3 →₀ ℕ) ℤ) = monomial 0 ((μ i : ℕ) : ℤ) := by
    rw [← C_apply, map_natCast]
  have h3 : μ i ≤ δ := by
    rw [Finset.mem_finsuppAntidiag] at hμ
    rw [← hμ.1]
    exact Finset.single_le_sum (f := fun j => μ j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [h1, one_mul, h2, coefficient_complexity_monomial_1 nat_abs_ring_size, Int.natAbs_natCast]
  exact h3

private theorem coefficient_complexity_le (n : ℕ) (α : Fin 3 →₀ ℕ)
    (F : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ)) (j : Fin 3) :
    coefficient_complexity_2 (coefficient_complexity_2 Int.natAbs) (coordinate_polynomial_transform_1 n α F j) ≤ (bounded_finsupp_multiindices_1 n).card * coefficient_complexity_2 (coefficient_complexity_2 Int.natAbs) F := by
  unfold coordinate_polynomial_transform_1
  refine (valuation_sum_mul_le ring_size_function_coefficient_complexity_1 _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [one_mul]
  split_ifs
  · rw [coefficient_complexity_monomial_1 coefficient_complexity_is_ring_size]
    exact coeff_size_le_coefficient_complexity coefficient_complexity_is_ring_size F μ
  · rw [ring_size_function_coefficient_complexity_1.map_zero]
    exact Nat.zero_le _

private def lattice_term_size (δ : ℕ) : ℕ :=
  (bounded_finsupp_multiindices_1 δ).card * δ +
    6 * ((bounded_finsupp_multiindices_1 (δ - 1)).card * ((bounded_finsupp_multiindices_1 δ).card * δ)) ^ 3

private theorem polynomial_complexity_bound_19 (δ : ℕ) (r : degree_index_type δ) :
    coefficient_complexity_2 (coefficient_complexity_2 Int.natAbs) (jacobian_minor_family δ (universal_ternary_form δ) r) ≤ lattice_term_size δ := by
  rcases r with ⟨i, β⟩ | α
  · simp only [jacobian_minor_family]
    refine (ring_size_function_coefficient_complexity_1.map_mul_le _ _).trans ?_
    rw [coefficient_complexity_monomial_1 coefficient_complexity_is_ring_size, coefficient_complexity_is_ring_size.map_one,
      one_mul]
    exact (universal_polynomial_pderiv_complexity_le δ i).trans (Nat.le_add_right _ _)
  · simp only [jacobian_minor_family]
    refine (det_size_le_factorial_mul_pow ring_size_function_coefficient_complexity_1 _
      (E := (bounded_finsupp_multiindices_1 (δ - 1)).card * ((bounded_finsupp_multiindices_1 δ).card * δ))
      fun i j => ?_).trans ?_
    · exact (coefficient_complexity_le _ _ _ _).trans
        (Nat.mul_le_mul_left _ (universal_polynomial_pderiv_complexity_le δ i))
    · rw [Fintype.card_fin]
      exact Nat.le_add_left _ _

theorem coeff_nat_abs_le {δ : ℕ} (hδ : 2 ≤ δ) :
    ∑ m ∈ (ternary_coefficient_polynomial δ).support, ((ternary_coefficient_polynomial δ).coeff m).natAbs ≤
      2 ^ (3 * δ) ^ 5 := by
  have dif_105 : coefficient_complexity_2 Int.natAbs (ternary_coefficient_polynomial δ) ≤
      (Fintype.card (degree_matrix_index δ)).factorial * lattice_term_size δ ^ Fintype.card (degree_matrix_index δ) := by
    refine det_size_le_factorial_mul_pow coefficient_complexity_is_ring_size _ fun c γ => ?_
    exact (coeff_size_le_coefficient_complexity coefficient_complexity_is_ring_size _ γ.1).trans
      (polynomial_complexity_bound_19 δ _)
  refine dif_105.trans ?_
  have hN : Fintype.card (degree_matrix_index δ) = (2 * δ - 2).choose 2 := by
    rw [Fintype.card_coe, card_bounded_multiindices_eq_choose_two, show 2 * δ - 4 + 2 = 2 * δ - 2 by omega]
  rw [hN]
  set N := (2 * δ - 2).choose 2
  have ten_101 : ∀ a b : ℕ, a ≤ b → 2 ^ a ≤ 2 ^ b := fun a b h => Nat.pow_le_pow_right (by norm_num) h
  have hcard : ∀ n, (bounded_finsupp_multiindices_1 n).card ≤ 2 ^ (n + 2) := fun n => by
    rw [card_bounded_multiindices_eq_choose_two]
    exact Nat.choose_le_two_pow _ _
  have hA : (bounded_finsupp_multiindices_1 δ).card * δ ≤ 2 ^ (2 * δ + 2) := by
    calc (bounded_finsupp_multiindices_1 δ).card * δ ≤ 2 ^ (δ + 2) * 2 ^ δ :=
          Nat.mul_le_mul (hcard δ) Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * δ + 2) := by rw [← pow_add]; ring_nf
  have hB : (bounded_finsupp_multiindices_1 (δ - 1)).card * ((bounded_finsupp_multiindices_1 δ).card * δ) ≤
      2 ^ (3 * δ + 3) := by
    calc _ ≤ 2 ^ (δ + 1) * 2 ^ (2 * δ + 2) :=
          Nat.mul_le_mul ((hcard _).trans (ten_101 _ _ (by omega))) hA
      _ = 2 ^ (3 * δ + 3) := by rw [← pow_add]; ring_nf
  have hE : lattice_term_size δ ≤ 2 ^ (9 * δ + 12) := by
    unfold lattice_term_size
    have h3 : ((bounded_finsupp_multiindices_1 (δ - 1)).card * ((bounded_finsupp_multiindices_1 δ).card * δ)) ^ 3 ≤
        2 ^ (9 * δ + 9) :=
      (Nat.pow_le_pow_left hB 3).trans_eq (by rw [← pow_mul]; ring_nf)
    have h4 : 2 ^ (2 * δ + 2) ≤ 2 ^ (9 * δ + 9) := ten_101 _ _ (by omega)
    calc _ ≤ 2 ^ (9 * δ + 9) + 6 * 2 ^ (9 * δ + 9) := Nat.add_le_add (hA.trans h4) (by omega)
      _ ≤ 2 ^ (9 * δ + 12) := by
        have h_loc_9582 : 2 ^ (9 * δ + 12) = 8 * 2 ^ (9 * δ + 9) := by
          rw [show 9 * δ + 12 = 3 + (9 * δ + 9) by omega, pow_add]
          norm_num
        omega
  have hN2 : N ≤ 2 ^ (2 * δ) :=
    (Nat.choose_le_two_pow _ _).trans (ten_101 _ _ (by omega))
  have polynomial_relations : N ≤ 4 * δ ^ 2 :=
    (Nat.choose_le_pow _ _).trans (by
      calc (2 * δ - 2) ^ 2 ≤ (2 * δ) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * δ ^ 2 := by ring)
  have h_loc_24907 : N * lattice_term_size δ ≤ 2 ^ (11 * δ + 12) :=
    (Nat.mul_le_mul hN2 hE).trans_eq (by rw [← pow_add]; ring_nf)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (11 * δ + 12) * (4 * δ ^ 2) ≤ (3 * δ) ^ 5 := by
    have h2 : 4 ≤ δ ^ 2 := by nlinarith
    have h3 : 2 * δ ^ 2 ≤ δ ^ 3 := by nlinarith
    have h5 : 4 * δ ^ 3 ≤ δ ^ 5 := by nlinarith
    nlinarith
  calc N.factorial * lattice_term_size δ ^ N ≤ N ^ N * lattice_term_size δ ^ N :=
        Nat.mul_le_mul_right _ (Nat.factorial_le_pow N)
    _ = (N * lattice_term_size δ) ^ N := (mul_pow _ _ _).symm
    _ ≤ (2 ^ (11 * δ + 12)) ^ N := Nat.pow_le_pow_left h_loc_24907 N
    _ = 2 ^ ((11 * δ + 12) * N) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (3 * δ) ^ 5 := ten_101 _ _ ((Nat.mul_le_mul_left _ polynomial_relations).trans parabolic_lie_automorphism_exp_of_nilpotent_ad)

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.number_ring_ideal_factorization_condition.MvPolynomialEmbedding
