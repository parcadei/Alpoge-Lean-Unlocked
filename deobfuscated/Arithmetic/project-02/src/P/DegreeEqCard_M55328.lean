import P.ExistsGluedResidueData_M36312

noncomputable section
namespace w_arith.AllDegreesForm_1.ArithmeticPolynomialMaps
open NumberField Module MvPolynomial Finset

variable {r k : ℕ}

abbrev section_field_1 (j : Fin (r * k)) : Fin r := (finProdFinEquiv.symm j).1

def label_count (J : Finset (Fin (r * k))) : Fin r →₀ ℕ := ∑ j ∈ J, Finsupp.single (section_field_1 j) 1

def expanded_multiindex_support (μ : Fin r →₀ ℕ) : Finset (Fin (r * k)) :=
  univ.filter fun j => ((finProdFinEquiv.symm j).2 : ℕ) < μ (finProdFinEquiv.symm j).1

theorem label_count_eq_card (J : Finset (Fin (r * k))) (i : Fin r) :
    label_count J i = (J.filter fun j => section_field_1 j = i).card := by
  simp [label_count, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

theorem degree_eq_card (J : Finset (Fin (r * k))) : (label_count J).degree = J.card := by
  simp [label_count, map_sum]

theorem prod_label_count {M : Type} [CommMonoid M] (J : Finset (Fin (r * k))) (f : Fin r → M) :
    (label_count J).prod (fun i n => f i ^ n) = ∏ j ∈ J, f (section_field_1 j) := by
  rw [label_count, ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Finsupp.prod_single_index]

theorem expanded_label_count {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    label_count (expanded_multiindex_support (k := k) μ) = μ := by
  ext i
  rw [label_count_eq_card]
  have : ((expanded_multiindex_support (k := k) μ).filter fun j => section_field_1 j = i) =
      (univ.filter fun t : Fin k => (t : ℕ) < μ i).map
        ⟨fun t => finProdFinEquiv (i, t), fun a b h => by simpa using h⟩ := by
    ext j
    simp only [expanded_multiindex_support, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(finProdFinEquiv.symm j).2, by rw [← h2]; exact h1, ?_⟩
      rw [← h2]
      exact finProdFinEquiv.apply_symm_apply j
    · rintro ⟨t, ht, rfl⟩
      change ((finProdFinEquiv.symm (finProdFinEquiv (i, t))).2 : ℕ) <
          μ (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 ∧
        (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 = i
      rw [Equiv.symm_apply_apply]
      exact ⟨ht, rfl⟩
  rw [this, card_map]
  have h := Fin.card_filter_val_lt (n := k) (m := μ i)
  have := hμ i
  rw [h]
  omega

section NormalizedMomentBounds
variable {F : Type} [Field F]

def subset_coefficient_value (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) (I : Finset (Fin (r * k))) :
    𝓞 F :=
  ∑ J, (c J : 𝓞 F) * phased_period_coordinate (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I J

def weighted_polynomial_endomorphism (c : Finset (Fin (r * k)) → ℤ) : MvPolynomial (Fin r) ℤ :=
  ∑ J, monomial (label_count J) (c J)

theorem translate_monomial_powerset (s : Fin r → 𝓞 F) (J : Finset (Fin (r * k))) (a : ℤ) :
    taylor_hom_subst s (monomial (label_count J) a) =
      ∑ I ∈ J.powerset, monomial (label_count I) ((a : 𝓞 F) * ∏ j ∈ J \ I, s (section_field_1 j)) := by
  rw [taylor_hom_subst, aeval_monomial, prod_label_count]
  have log_height_add_le_of_finrank_le : ∀ j : Fin (r * k),
      (C (s (section_field_1 j)) + X (section_field_1 j) : MvPolynomial (Fin r) (𝓞 F)) =
        X (section_field_1 j) + C (s (section_field_1 j)) := fun _ => add_comm _ _
  simp only [log_height_add_le_of_finrank_le]
  rw [prod_add, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  have hX :
      ∏ j ∈ I, (X (section_field_1 j) : MvPolynomial (Fin r) (𝓞 F)) = monomial (label_count I) 1 := by
    rw [label_count, monomial_sum_one]
    rfl
  rw [hX, ← map_prod C, eq_intCast,
    ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F)) a, mul_comm (monomial _ _),
    ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]

theorem weighted_endomorphism_expansion (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    taylor_hom_subst s (weighted_polynomial_endomorphism c) = ∑ I, monomial (label_count I) (subset_coefficient_value s c I) := by
  have h1 : taylor_hom_subst s (weighted_polynomial_endomorphism c) = ∑ J, taylor_hom_subst s (monomial (label_count J) (c J)) :=
    map_sum (aeval _) _ _
  rw [h1]
  simp_rw [translate_monomial_powerset, subset_coefficient_value, map_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  have ten_101 : J.powerset = univ.filter (· ⊆ J) := by
    ext
    simp
  rw [ten_101, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  unfold phased_period_coordinate
  split_ifs
  · rfl
  · simp

theorem subset_sum_eq_aeval (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    value_1 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = aeval s (weighted_polynomial_endomorphism c) := by
  rw [value_1, weighted_polynomial_endomorphism, map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [aeval_monomial, prod_label_count, phased_period_coordinate, ite_eq_left (empty_subset J), sdiff_empty, eq_intCast]

end NormalizedMomentBounds

end w_arith.AllDegreesForm_1.ArithmeticPolynomialMaps
