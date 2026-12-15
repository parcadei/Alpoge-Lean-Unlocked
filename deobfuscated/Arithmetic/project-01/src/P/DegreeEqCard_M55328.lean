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

theorem mem_degree_window_iff {m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ witt_root_ceiling_bounds r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [witt_root_ceiling_bounds, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true,
    Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact hn
  · intro h
    exact ⟨_, h, rfl⟩

theorem label_count_mem_degree_window {m : ℕ} (I : linear_independence_data m (r * k)) : label_count I.1 ∈ witt_root_ceiling_bounds r m := by
  rw [mem_degree_window_iff, degree_eq_card]
  exact I.2

def vanishes_to_order {R : Type} [CommRing R] (d : ℕ) (p : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < d → p.coeff μ = 0

theorem vanishes_to_order.mul {R : Type} [CommRing R] {a b : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : vanishes_to_order a p) (hq : vanishes_to_order b q) : vanishes_to_order (a + b) (p * q) := by
  classical
  intro μ hμ
  rw [coeff_mul]
  refine sum_eq_zero fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hp _ h1, zero_mul]
  · rw [hq _ (by omega), mul_zero]

theorem vanishes_to_order_zero {R : Type} [CommRing R] (p : MvPolynomial (Fin r) R) : vanishes_to_order 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem vanishes_of_constant_coeff_zero {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : constantCoeff p = 0) : vanishes_to_order 1 p := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  rwa [← constantCoeff_eq]

theorem vanishes_to_order_pow {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : vanishes_to_order 1 p) (n : ℕ) : vanishes_to_order n (p ^ n) := by
  induction n with
  | zero => exact vanishes_to_order_zero _
  | succ n ih => rw [pow_succ]; exact ih.mul hp

def substitution_coefficient {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) : R :=
  (aeval Φ (monomial ν (1 : R))).coeff μ

theorem vanishes_to_order_aeval_monomial {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) (ν : Fin r →₀ ℕ) :
    vanishes_to_order ν.degree (aeval Φ (monomial ν (1 : R))) := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod, Finsupp.degree_apply]
  generalize ν.support = S
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    exact vanishes_to_order_zero _
  | insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (vanishes_to_order_pow (vanishes_of_constant_coeff_zero (hΦ i)) _).mul ih

theorem substitution_coeff_zero_of_degree_lt {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {μ ν : Fin r →₀ ℕ} (h : μ.degree < ν.degree) :
    substitution_coefficient Φ μ ν = 0 :=
  vanishes_to_order_aeval_monomial hΦ ν μ h

theorem monomial_eq_const_mul_monomial {R : Type} [CommRing R] (ν : Fin r →₀ ℕ) (a : R) :
    monomial ν a = C a * monomial ν 1 := by
  rw [C_mul_monomial, mul_one]

theorem coeff_aeval_monomial {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) (a : R) :
    (aeval Φ (monomial ν a)).coeff μ = a * substitution_coefficient Φ μ ν := by
  rw [monomial_eq_const_mul_monomial, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, substitution_coefficient]

theorem low_degree_coeff_aeval {R : Type} [CommRing R] {m : ℕ}
    {Φ : Fin r → MvPolynomial (Fin r) R} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    {T : MvPolynomial (Fin r) R} (hT : constantCoeff T = 0) {μ : Fin r →₀ ℕ}
    (hμ : μ.degree < m) :
    (aeval Φ T).coeff μ = ∑ ν ∈ witt_root_ceiling_bounds r m, T.coeff ν * substitution_coefficient Φ μ ν := by
  classical
  conv_lhs => rw [← support_sum_monomial_coeff T]
  rw [map_sum, coeff_sum]
  simp_rw [coeff_aeval_monomial]
  refine (sum_subset subset_union_left fun ν _ hν => ?_).trans
    (sum_subset subset_union_right fun ν _ hν => ?_).symm
  · rw [notMem_support_iff.1 hν, zero_mul]
  · rw [mem_degree_window_iff, not_and_or, not_le, not_lt] at hν
    rcases hν with h | h
    · have : ν = 0 := (Finsupp.degree_eq_zero_iff ν).1 (by omega)
      rw [this, ← constantCoeff_eq, hT, zero_mul]
    · rw [substitution_coeff_zero_of_degree_lt hΦ (by omega), mul_zero]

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

theorem coeff_of_repeated_value_zero {m : ℕ} (s : Fin r → 𝓞 F)
    {Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (c : Finset (Fin (r * k)) → ℤ)
    (hc : value_1 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = 0)
    {μ : Fin r →₀ ℕ} (hμ : μ.degree < m) :
    (aeval Φ (taylor_hom_subst s (weighted_polynomial_endomorphism c))).coeff μ =
      ∑ I : linear_independence_data m (r * k), substitution_coefficient Φ μ (label_count I.1) * subset_coefficient_value s c I.1 := by
  rw [weighted_endomorphism_expansion, map_sum, coeff_sum]
  simp_rw [coeff_aeval_monomial, mul_comm (subset_coefficient_value s c _)]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun I : Finset (Fin (r * k)) => 1 ≤ I.card ∧ I.card < m), add_eq_left]
  refine sum_eq_zero fun I _ => ?_
  rcases not_and_or.1 I.2 with h | h
  · have hI : I.1 = ∅ := card_eq_zero.1 (by omega)
    rw [hI]
    have : subset_coefficient_value s c ∅ = 0 := hc
    rw [this, mul_zero]
  · rw [substitution_coeff_zero_of_degree_lt hΦ (by rw [degree_eq_card]; omega), zero_mul]

end NormalizedMomentBounds

end w_arith.AllDegreesForm_1.ArithmeticPolynomialMaps
