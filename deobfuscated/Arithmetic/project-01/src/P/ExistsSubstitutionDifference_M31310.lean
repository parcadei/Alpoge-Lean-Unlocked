module
public import P.WeightedNormMulLe_M02675

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

def characteristic_variable_polynomial {η : Type} (σ : Der_100 g 2 → Der_100 g M) :
    MvPolynomial (Der_100 g M ⊕ η) ℤ :=
  ∏ s, X (Sum.inl (σ s))

def derivation_exponent_polynomial {η : Type} (n : (Der_100 g 2 → Der_100 g M) → ℤ) :
    MvPolynomial (Der_100 g M ⊕ η) ℤ :=
  ∑ σ, C (n σ) * characteristic_variable_polynomial σ

namespace WeightedGenerators

variable (P : WeightedGenerators g M)

private theorem card_binary_rank_conditions : Fintype.card (Der_100 g 2) = 4 ^ g := by
  simp only [Der_100, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  norm_num

private theorem relative_degree_standard_monomial (i : P.sta_100) : relative_degree_bound_2 (P.weighted_norm_mul_le i) (P.standard_monomial i) := by
  rcases i with a | y
  · exact relative_degree_algebra_map (theta_constant_period_degree M a)
  · exact P.generator_weight_condition y

private theorem relative_polynomial_mem_subalgebra_2 (a : Der_100 g M) : relative_polynomial_of_rank M a ∈ relative_polynomial_subalgebra g M :=
  Subalgebra.mem_map.2 ⟨theta_constant M a, derivation_matrix_mem M a, rfl⟩

private theorem standard_monomial_mem (i : P.sta_100) : P.standard_monomial i ∈ level_function_field g M := by
  rcases i with a | y
  · exact relative_subalgebra_subset g M (relative_polynomial_mem_subalgebra_2 a)
  · exact P.generator_mem_2 y

private theorem standard_monomial_integral (i : P.sta_100) : IsIntegral (relative_polynomial_subalgebra g M) (P.standard_monomial i) := by
  rcases i with a | y
  · exact isIntegral_algebraMap (x := (⟨relative_polynomial_of_rank M a, relative_polynomial_mem_subalgebra_2 a⟩ : relative_polynomial_subalgebra g M))
  · obtain ⟨q, hq, e⟩ := P.integral y
    let φ : MvPolynomial (Der_100 g M) ℤ →+* relative_polynomial_subalgebra g M :=
      eval₂Hom (Int.castRingHom _) fun a => ⟨relative_polynomial_of_rank M a, relative_polynomial_mem_subalgebra_2 a⟩
    have hφ : (algebraMap (relative_polynomial_subalgebra g M) (relative_polynomial g)).comp φ =
        eval₂Hom (Int.castRingHom (relative_polynomial g)) (relative_polynomial_of_rank M) :=
      MvPolynomial.ringHom_ext (fun r => by simp [φ]) (fun a => by simp [φ])
    refine ⟨q.map φ, hq.map φ, ?_⟩
    rw [Polynomial.eval₂_map, hφ]
    exact e

private theorem exists_integer_multiple_aeval (Q : MvPolynomial P.sta_100 ℚ) :
    ∃ (n : ℕ) (G : MvPolynomial P.sta_100 ℤ), 0 < n ∧ aeval P.standard_monomial G = n * aeval P.standard_monomial Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, C a.num, a.den_pos, ?_⟩
    rw [aeval_C, aeval_C, algebraMap_int_eq, eq_intCast, ← map_natCast (algebraMap ℚ (relative_polynomial g)), ← map_mul,
      mul_comm, Rat.mul_den_eq_num, map_intCast]
  | add p q hp hq =>
    obtain ⟨n₁, G₁, h₁, e₁⟩ := hp
    obtain ⟨n₂, G₂, h₂, e₂⟩ := hq
    refine ⟨n₁ * n₂, C (n₂ : ℤ) * G₁ + C (n₁ : ℤ) * G₂, Nat.mul_pos h₁ h₂, ?_⟩
    simp only [map_add, map_mul, map_natCast, e₁, e₂, Nat.cast_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨n, G, h, e⟩ := hp
    exact ⟨n, G * X i, h, by rw [map_mul, map_mul, e, aeval_X, aeval_X, mul_assoc]⟩

theorem relative_polynomial_linear_combination (n : (Der_100 g 2 → Der_100 g M) → ℤ) :
    (derivation_exponent_polynomial (η := P.η) n).IsWeightedHomogeneous P.weighted_norm_mul_le (4 ^ g) := by
  unfold derivation_exponent_polynomial
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => IsWeightedHomogeneous.C_mul ?_ _
  have h := IsWeightedHomogeneous.prod (w := P.weighted_norm_mul_le) Finset.univ
    (fun s => (X (Sum.inl (σ s)) : MvPolynomial P.sta_100 ℤ)) (fun _ => 1)
    fun s _ => isWeightedHomogeneous_X ℤ P.weighted_norm_mul_le (Sum.inl (σ s))
  rw [Finset.sum_const, Finset.card_univ, card_binary_rank_conditions, smul_eq_mul, mul_one] at h
  exact h

theorem standard_monomial_eval_of_rank (σ : Der_100 g 2 → Der_100 g M) :
    aeval P.standard_monomial (characteristic_variable_polynomial (η := P.η) σ) =
      algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_reindex_matrix M σ).1 := by
  simp [characteristic_variable_polynomial, rank_reindex_matrix, standard_monomial, relative_polynomial_of_rank, map_prod]

theorem aeval_standard_monomial_transform (n : (Der_100 g 2 → Der_100 g M) → ℤ) :
    aeval P.standard_monomial (derivation_exponent_polynomial (η := P.η) n) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n) := by
  simp only [derivation_exponent_polynomial, polynomial_index_of_multiplicities, map_sum, map_mul, standard_monomial_eval_of_rank, eq_intCast, map_intCast]

theorem weighted_homogeneous_component_mem {G : MvPolynomial P.sta_100 ℤ} (hG : G ∈ P.valuation_approximation_of_dedekind) (m : ℕ) :
    weightedHomogeneousComponent P.weighted_norm_mul_le m G ∈ P.valuation_approximation_of_dedekind := by
  exact RingHom.mem_ker.2 (aeval_weighted_component_eq_zero_2 P.relative_degree_standard_monomial (RingHom.mem_ker.1 hG) m)

theorem relative_degree_of_weighted_homogeneous {G : MvPolynomial P.sta_100 ℤ} {d : ℕ}
    (hG : G.IsWeightedHomogeneous P.weighted_norm_mul_le d) : relative_degree_bound_2 d (aeval P.standard_monomial G) := by
  exact _root_.w_arith.AbelianHeights_1.relative_degree_of_weighted_homogeneous P.relative_degree_standard_monomial hG

theorem exists_substitution_difference {F : polynomial_index_space_1 g} (hF : F ∈ rational_polynomial_subalgebra g M) :
    ∃ (n : ℕ) (G : MvPolynomial P.sta_100 ℤ), 0 < n ∧
      aeval P.standard_monomial G = n * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F := by
  have hmem : algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F ∈ P.ring :=
    P.le_adjoin_generators (Subalgebra.mem_map.2 ⟨F, hF, rfl⟩)
  rw [ring, Algebra.adjoin_range_eq_range_aeval] at hmem
  obtain ⟨Q, hQ⟩ := hmem
  obtain ⟨n, G, hn, e⟩ := P.exists_integer_multiple_aeval Q
  exact ⟨n, G, hn, by rw [e, ← hQ]; rfl⟩

theorem standard_monomial_scalar_identity {F : polynomial_index_space_1 g} (hF : F ∈ rational_polynomial_subalgebra g M) {d : ℕ}
    (hd : period_degree_condition d F) :
    ∃ (n : ℕ) (G : MvPolynomial P.sta_100 ℤ), 0 < n ∧ G.IsWeightedHomogeneous P.weighted_norm_mul_le d ∧
      aeval P.standard_monomial G = n * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F := by
  obtain ⟨n, G, hn, e⟩ := P.exists_substitution_difference hF
  refine ⟨n, weightedHomogeneousComponent P.weighted_norm_mul_le d G, hn,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  set y := algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F
  let s := insert d (Finset.range (weightedTotalDegree P.weighted_norm_mul_le G + 1))
  let x : ℕ → relative_polynomial g := fun m => aeval P.standard_monomial (weightedHomogeneousComponent P.weighted_norm_mul_le m G) +
    if m = d then ((-1 : ℤ) : relative_polynomial g) * (((n : ℤ) : relative_polynomial g) * y) else 0
  have hx : ∀ m ∈ s, relative_degree_bound_2 m (x m) := by
    intro m _
    have hc := P.relative_degree_of_weighted_homogeneous
      (weightedHomogeneousComponent_isWeightedHomogeneous (w := P.weighted_norm_mul_le) (φ := G) m)
    simp only [x]
    split_ifs with h
    · subst h
      exact hc.add (((relative_degree_algebra_map hd).period_degree_nat_mul n).period_degree_nat_mul (-1))
    · rwa [add_zero]
  have hsupp : (Function.support fun m => weightedHomogeneousComponent P.weighted_norm_mul_le m G) ⊆ (s : Set ℕ) := by
    intro m hm
    by_contra hms
    apply hm
    apply weightedHomogeneousComponent_eq_zero
    simp only [s, Finset.coe_insert, Finset.coe_range, Set.mem_insert_iff, Set.mem_Iio, not_or] at hms
    omega
  have hsum : ∑ m ∈ s, weightedHomogeneousComponent P.weighted_norm_mul_le m G = G := by
    rw [← finsum_eq_sum_of_support_subset _ hsupp, sum_weightedHomogeneousComponent]
  have hds : d ∈ s := Finset.mem_insert_self _ _
  have house_zero_2 : ∑ m ∈ s, x m = 0 := by
    simp only [x, Finset.sum_add_distrib, Finset.sum_ite_eq', ← map_sum, hsum, e, hds, ↓reduceIte]
    push_cast
    ring
  have h := relative_degree_bound_2.integral_relation_of_relatively_closed hx house_zero_2 d hds
  simp only [x] at h
  push_cast at h
  linear_combination h

theorem aeval_standard_monomial_mem (G : MvPolynomial P.sta_100 ℤ) : aeval P.standard_monomial G ∈ P.ring := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem standard_evaluation_integral (G : MvPolynomial P.sta_100 ℤ) :
    aeval P.standard_monomial G ∈ level_function_field g M ∧ IsIntegral (relative_polynomial_subalgebra g M) (aeval P.standard_monomial G) := by
  refine ⟨?_, ?_⟩
  · induction G using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, algebraMap_int_eq, eq_intCast]
      exact intCast_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (P.standard_monomial_mem i)
  · suffices h : aeval P.standard_monomial G ∈ integralClosure (relative_polynomial_subalgebra g M) (relative_polynomial g) from h
    induction G using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, algebraMap_int_eq, eq_intCast]
      exact intCast_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (P.standard_monomial_integral i)

end WeightedGenerators

end w_arith.AbelianHeights_1
