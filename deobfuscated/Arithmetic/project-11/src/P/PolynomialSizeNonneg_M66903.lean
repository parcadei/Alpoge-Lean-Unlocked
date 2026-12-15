import P.Value_M39105

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module WithZero w_arith.D

variable {K : Type} [Field K] [NumberField K]

def bivariate_polynomial_height_1 (P : (𝓞 K)[X][X]) : ℝ :=
  ∑ i ∈ P.support, ∑ j ∈ (P.coeff i).support, house (((P.coeff i).coeff j : 𝓞 K) : K)

section h_arg_308
variable {R : Type*} [Semiring R] (f : R → ℝ)

private def mvp_100 (p : R[X]) : ℝ := ∑ j ∈ p.support, f (p.coeff j)

variable {f}

private theorem absolute_size_eq_sum_of_support_subset_1 (h0 : f 0 = 0) {p : R[X]} {s : Finset ℕ}
    (hs : p.support ⊆ s) :
    mvp_100 f p = ∑ j ∈ s, f (p.coeff j) :=
  Finset.sum_subset hs fun _ _ hj => by rw [notMem_support_iff.mp hj, h0]

private theorem polynomial_absolute_size_nonneg_1 (hnn : ∀ a, 0 ≤ f a) (p : R[X]) : 0 ≤ mvp_100 f p :=
  Finset.sum_nonneg fun _ _ => hnn _

private theorem coeff_le_absolute_size (h0 : f 0 = 0) (hnn : ∀ a, 0 ≤ f a) (p : R[X]) (j : ℕ) :
    f (p.coeff j) ≤ mvp_100 f p := by
  by_cases hj : j ∈ p.support
  · exact Finset.single_le_sum (f := fun i => f (p.coeff i)) (fun i _ => hnn _) hj
  · rw [notMem_support_iff.mp hj, h0]
    exact polynomial_absolute_size_nonneg_1 hnn p

private theorem polynomial_absolute_size_zero : mvp_100 f (0 : R[X]) = 0 := by
  simp [mvp_100]

private theorem sum_nat_abs_coeff_monomial_2 (h0 : f 0 = 0) (n : ℕ) (c : R) : mvp_100 f (monomial n c) =
    f c := by
  rw [absolute_size_eq_sum_of_support_subset_1 h0 (support_monomial_subset n c), Finset.sum_singleton,
      coeff_monomial_same]

private theorem coe_107 (h0 : f 0 = 0) (log_height_add_le_of_finrank_le : ∀ a b, f (a + b) ≤ f a + f b) (p q : R[X]) :
    mvp_100 f (p + q) ≤ mvp_100 f p + mvp_100 f q := by
  rw [absolute_size_eq_sum_of_support_subset_1 h0 (support_add (p := p) (q := q)),
    absolute_size_eq_sum_of_support_subset_1 h0 (Finset.subset_union_left (s₂ := q.support)),
    absolute_size_eq_sum_of_support_subset_1 h0 (Finset.subset_union_right (s₁ := p.support)),
        ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by rw [coeff_add]; exact log_height_add_le_of_finrank_le _ _

private theorem sum_101 (h0 : f 0 = 0) (log_height_add_le_of_finrank_le : ∀ a b, f (a + b) ≤ f a + f b) {ι : Type*}
    (s : Finset ι) (g : ι → R[X]) : mvp_100 f (∑ i ∈ s, g i) ≤ ∑ i ∈ s, mvp_100 f (g i) :=
  Finset.le_sum_of_subadditive (mvp_100 f) polynomial_absolute_size_zero.le (coe_107 h0 log_height_add_le_of_finrank_le) s g

private theorem polynomial_size_product_bound_3 (h0 : f 0 = 0) (log_height_add_le_of_finrank_le : ∀ a b, f (a + b) ≤ f a + f b)
    (hmul : ∀ a b, f (a * b) ≤ f a * f b) (p q : R[X]) :
    mvp_100 f (p * q) ≤ mvp_100 f p * mvp_100 f q := by
  calc mvp_100 f (p * q)
      = mvp_100 f (∑ i ∈ p.support, ∑ j ∈ q.support,
          monomial (i + j) (p.coeff i * q.coeff j)) := by
        rw [mul_eq_sum_sum]; rfl
    _ ≤ ∑ i ∈ p.support, mvp_100 f (∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j)) :=
        sum_101 h0 log_height_add_le_of_finrank_le _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, mvp_100 f (monomial (i + j) (p.coeff i * q.coeff j)) :=
        Finset.sum_le_sum fun i _ => sum_101 h0 log_height_add_le_of_finrank_le _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, f (p.coeff i) * f (q.coeff j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [sum_nat_abs_coeff_monomial_2 h0]; exact hmul _ _
    _ = mvp_100 f p * mvp_100 f q := by rw [mvp_100, mvp_100, Finset.sum_mul_sum]

private theorem subadditive_nsmul_le (h0 : f 0 = 0) (log_height_add_le_of_finrank_le : ∀ a b, f (a + b) ≤ f a + f b) (m : ℕ) (a : R) :
    f (m • a) ≤ m * f a := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [succ_nsmul]
    push_cast
    linarith [log_height_add_le_of_finrank_le (m • a) a]

private theorem derivative_absolute_size_le (h0 : f 0 = 0) (log_height_add_le_of_finrank_le : ∀ a b, f (a + b) ≤ f a + f b)
    (hnn : ∀ a, 0 ≤ f a) (p : R[X]) : mvp_100 f (derivative p) ≤ p.natDegree * mvp_100 f p := by
  calc mvp_100 f (derivative p)
      = mvp_100 f (∑ n ∈ p.support, C (p.coeff n * n) * X ^ (n - 1)) := by
        rw [derivative_apply]; rfl
    _ ≤ ∑ n ∈ p.support, mvp_100 f (C (p.coeff n * n) * X ^ (n - 1)) := sum_101 h0 log_height_add_le_of_finrank_le _ _
    _ ≤ ∑ n ∈ p.support, (p.natDegree : ℝ) * f (p.coeff n) := Finset.sum_le_sum fun n hn => by
        rw [C_mul_X_pow_eq_monomial, sum_nat_abs_coeff_monomial_2 h0, ← nsmul_eq_mul']
        exact (subadditive_nsmul_le h0 log_height_add_le_of_finrank_le n _).trans <| mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (le_natDegree_of_mem_supp n hn)) (hnn _)
    _ = p.natDegree * mvp_100 f p := by rw [mvp_100, Finset.mul_sum]

end h_arg_308

private def algebraic_integer_weight (a : 𝓞 K) : ℝ := house (a : K)

private theorem integer_weight_zero : algebraic_integer_weight (0 : 𝓞 K) = 0 := by
  simp [algebraic_integer_weight, house]

private theorem integer_weight_nonneg_2 (a : 𝓞 K) : 0 ≤ algebraic_integer_weight a := house_nonneg _

private theorem integer_weight_add_le (a b : 𝓞 K) : algebraic_integer_weight (a + b) ≤ algebraic_integer_weight a + algebraic_integer_weight b := by
  simpa [algebraic_integer_weight] using house_add_le (a : K) b

private theorem integer_weight_mul_le_1 (a b : 𝓞 K) : algebraic_integer_weight (a * b) ≤ algebraic_integer_weight a * algebraic_integer_weight b := by
  simpa [algebraic_integer_weight] using house_mul_le (a : K) b

private def integral_polynomial_height_1 (p : (𝓞 K)[X]) : ℝ := mvp_100 algebraic_integer_weight p

private theorem integral_polynomial_height_zero : integral_polynomial_height_1 (0 : (𝓞 K)[X]) = 0 := polynomial_absolute_size_zero

private theorem integral_polynomial_height_nonneg_1 (p : (𝓞 K)[X]) : 0 ≤ integral_polynomial_height_1 p :=
  polynomial_absolute_size_nonneg_1 integer_weight_nonneg_2 p

private theorem integral_polynomial_height_add_le (p q : (𝓞 K)[X]) :
    integral_polynomial_height_1 (p + q) ≤ integral_polynomial_height_1 p + integral_polynomial_height_1 q :=
  coe_107 integer_weight_zero integer_weight_add_le p q

private theorem integral_polynomial_height_mul_le (p q : (𝓞 K)[X]) :
    integral_polynomial_height_1 (p * q) ≤ integral_polynomial_height_1 p * integral_polynomial_height_1 q :=
  polynomial_size_product_bound_3 integer_weight_zero integer_weight_add_le integer_weight_mul_le_1 p q

private theorem polynomial_height_eq_absolute_size (P : (𝓞 K)[X][X]) : bivariate_polynomial_height_1 P = mvp_100 integral_polynomial_height_1 P := rfl

theorem polynomial_size_nonneg (P : (𝓞 K)[X][X]) : 0 ≤ bivariate_polynomial_height_1 P :=
  polynomial_absolute_size_nonneg_1 integral_polynomial_height_nonneg_1 P

theorem house_coeff_le_height_1 (P : (𝓞 K)[X][X]) (i j : ℕ) :
    house (((P.coeff i).coeff j : 𝓞 K) : K) ≤ bivariate_polynomial_height_1 P :=
  (coeff_le_absolute_size integer_weight_zero integer_weight_nonneg_2 (P.coeff i) j).trans
    ((coeff_le_absolute_size integral_polynomial_height_zero integral_polynomial_height_nonneg_1 P i).trans_eq (polynomial_height_eq_absolute_size P).symm)

theorem bivariate_height_const_eq_sum_house (p : (𝓞 K)[X]) :
    bivariate_polynomial_height_1 (C p) = ∑ j ∈ p.support, house ((p.coeff j : 𝓞 K) : K) := by
  rw [polynomial_height_eq_absolute_size, ← monomial_zero_left, sum_nat_abs_coeff_monomial_2 integral_polynomial_height_zero]
  rfl

theorem bivariate_polynomial_height_add_le (P Q : (𝓞 K)[X][X]) : bivariate_polynomial_height_1 (P + Q) ≤ bivariate_polynomial_height_1 P + bivariate_polynomial_height_1 Q :=
  coe_107 integral_polynomial_height_zero integral_polynomial_height_add_le P Q

theorem polynomial_height_mul_le (P Q : (𝓞 K)[X][X]) : bivariate_polynomial_height_1 (P * Q) ≤ bivariate_polynomial_height_1 P * bivariate_polynomial_height_1 Q :=
  polynomial_size_product_bound_3 integral_polynomial_height_zero integral_polynomial_height_add_le integral_polynomial_height_mul_le P Q

theorem polynomial_norm_pow_le (P : (𝓞 K)[X][X]) (n : ℕ) : bivariate_polynomial_height_1 (P ^ n) ≤ max 1 (bivariate_polynomial_height_1 P) ^ n := by
  induction n with
  | zero =>
    have h1 : house (1 : K) = 1 := by simpa using house_pow (1 : K) 0
    rw [pow_zero, pow_zero, polynomial_height_eq_absolute_size, ← C_1, ← monomial_zero_left,
      sum_nat_abs_coeff_monomial_2 integral_polynomial_height_zero, integral_polynomial_height_1, ← C_1, ← monomial_zero_left,
      sum_nat_abs_coeff_monomial_2 integer_weight_zero, algebraic_integer_weight]
    simp [h1]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (polynomial_height_mul_le _ _).trans <| mul_le_mul ih (le_max_right _ _) (polynomial_size_nonneg P)
      (pow_nonneg (zero_le_one.trans (le_max_left _ _)) n)

theorem bivariate_height_derivative_le (P : (𝓞 K)[X][X]) :
    bivariate_polynomial_height_1 (derivative P) ≤ P.natDegree * bivariate_polynomial_height_1 P :=
  derivative_absolute_size_le integral_polynomial_height_zero integral_polynomial_height_add_le integral_polynomial_height_nonneg_1 P

theorem height_coeff_derivative_le (P : (𝓞 K)[X][X]) (n : ℕ) (hn : ∀ i, (P.coeff i).natDegree ≤ n) :
    bivariate_polynomial_height_1 (P.sum fun i p => monomial i (derivative p)) ≤ n * bivariate_polynomial_height_1 P := by
  rw [polynomial_height_eq_absolute_size, polynomial_height_eq_absolute_size, Polynomial.sum_def]
  calc mvp_100 integral_polynomial_height_1 (∑ i ∈ P.support, monomial i (derivative (P.coeff i)))
      ≤ ∑ i ∈ P.support, mvp_100 integral_polynomial_height_1 (monomial i (derivative (P.coeff i))) :=
        sum_101 integral_polynomial_height_zero integral_polynomial_height_add_le _ _
    _ ≤ ∑ i ∈ P.support, (n : ℝ) * integral_polynomial_height_1 (P.coeff i) := Finset.sum_le_sum fun i _ => by
        rw [sum_nat_abs_coeff_monomial_2 integral_polynomial_height_zero]
        exact (derivative_absolute_size_le integer_weight_zero integer_weight_add_le integer_weight_nonneg_2 _).trans <|
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hn i)) (integral_polynomial_height_nonneg_1 _)
    _ = n * mvp_100 integral_polynomial_height_1 P := by rw [mvp_100, Finset.mul_sum]

private theorem coeff_house_le_of_sized {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (h : Sized_1 P n Λ)
    (i j : ℕ) :
    house (((P.coeff i).coeff j : 𝓞 K) : K) ≤ Real.exp Λ := by
  have hl := (h.2 i).2 j
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at hl
  exact (le_max_right _ _).trans hl

theorem bivariate_height_le_of_sized {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (h : Sized_1 P n Λ) :
    bivariate_polynomial_height_1 P ≤ (n + 1) ^ 2 * Real.exp Λ := by
  rw [polynomial_height_eq_absolute_size, absolute_size_eq_sum_of_support_subset_1 integral_polynomial_height_zero
      (supp_subset_range (Nat.lt_succ_of_le h.1))]
  calc ∑ i ∈ Finset.range (n + 1), integral_polynomial_height_1 (P.coeff i)
      ≤ ∑ i ∈ Finset.range (n + 1), ((n + 1) * Real.exp Λ : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [integral_polynomial_height_1, absolute_size_eq_sum_of_support_subset_1 integer_weight_zero
          (supp_subset_range (Nat.lt_succ_of_le (h.2 i).1))]
        calc ∑ j ∈ Finset.range (n + 1), algebraic_integer_weight ((P.coeff i).coeff j)
            ≤ ∑ j ∈ Finset.range (n + 1), Real.exp Λ :=
              Finset.sum_le_sum fun j _ => coeff_house_le_of_sized h i j
          _ = (n + 1) * Real.exp Λ := by simp
    _ = (n + 1) ^ 2 * Real.exp Λ := by simp; ring

theorem sized_of_degree_height_bounds {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (exists_weighted_homogeneous_monic_relation : P.natDegree ≤ n)
    (h_le_2070 : ∀ i, (P.coeff i).natDegree ≤ n) (h : bivariate_polynomial_height_1 P ≤ Real.exp Λ) : Sized_1 P n Λ := by
  refine ⟨exists_weighted_homogeneous_monic_relation, fun i => ⟨h_le_2070 i, fun j => ?_⟩⟩
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact max_le (Real.one_le_exp hΛ) ((house_coeff_le_height_1 P i j).trans h)

end ExplicitBounds_1.NumberFieldPlaces_1
