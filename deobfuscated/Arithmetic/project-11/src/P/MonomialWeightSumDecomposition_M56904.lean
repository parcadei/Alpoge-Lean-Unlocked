import P.PolynomialExpressionBoundMapOfMonomial_M31974
import P.MonomialWeightSumEqTsum_M57897

section

noncomputable section
open scoped ENNReal

namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints


variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
open Classical in
private theorem monomial_weight_sum_decomposition {s m : ℕ} (x : ℝ≥0∞) (A B : (Fin s × Fin m →₀ ℕ) → Prop)
    (C : Fin s → (Fin s × Fin m →₀ ℕ) → Prop) (h : ∀ b, A b → B b ∨ ∃ i, C i b) :
    multivariate_polynomial_hypothesis_3.monomial_weight_sum p x A ≤ multivariate_polynomial_hypothesis_3.monomial_weight_sum p x B + ∑ i,
        multivariate_polynomial_hypothesis_3.monomial_weight_sum p x (C i) := by
  unfold multivariate_polynomial_hypothesis_3.monomial_weight_sum
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun b => ?_
  by_cases hA : A b
  · rcases h b hA with hB | ⟨i, hC⟩
    · simp only [hA, hB, ite_true]
      exact le_self_add
    · refine le_trans ?_ le_add_self
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun i => if C i b then x ^ Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b else 0)
        (fun _ _ => zero_le) (Finset.mem_univ i))
      simp [hA, hC]
  · simp [hA]

private theorem tsum_integer_vectors_geometric_le (s k : ℕ) :
    ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((2 * k + ∑ i, (e i).natAbs) / 2) ≤ 8 ^ s * 2⁻¹ ^ k := by
  calc _ ≤ ∑' e : Fin s → ℤ, 2⁻¹ ^ k * ∏ i, (2⁻¹ : ℝ≥0∞) ^ ((e i).natAbs / 2) := by
        refine ENNReal.tsum_le_tsum fun e => ?_
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
        refine pow_le_pow_right_of_le_one' (by norm_num) ?_
        have h : (∑ i, (e i).natAbs / 2) * 2 ≤ ∑ i, (e i).natAbs := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _
        omega
    _ = 2⁻¹ ^ k * (∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) ^ s := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact multivariate_polynomial_hypothesis_3.empty_tuple_sum (fun n : ℤ => (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) s
    _ ≤ 2⁻¹ ^ k * 8 ^ s := by gcongr; exact multivariate_polynomial_hypothesis_3.integer_geometric_sum_bound
    _ = _ := mul_comm _ _

omit [Fact p.Prime] in
private theorem monomial_weight_geometric_estimate {s l : ℕ} {x Z : ℝ≥0∞}
    (height_linear_forms_le : ∀ (i : Fin s) (y : ℕ), 2 ^ (y / 2) *
      multivariate_polynomial_hypothesis_3.monomial_weight_sum p (m := 2 ^ l) x
          (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b) ≤ 4 * Z)
    (k : ℕ) :
    ∑' w, x ^ w * ((∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ w ∧
          (l + 2 * k + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i₀)
              b}.ncard : ℕ) :
        ℝ≥0∞) ≤
      ((s * 4 * 8 ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ k * (Z * (1 - x)⁻¹) := by
  have hq : ∀ (e : Fin s → ℤ) (i₀ : Fin s), multivariate_polynomial_hypothesis_3.monomial_weight_sum p (m := 2 ^ l) x
      (fun b => (l + 2 * k + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight
          (IntegralPolynomialModel.relation_coefficient p i₀) b) ≤
        4 * Z * 2⁻¹ ^ ((2 * k + ∑ i, (e i).natAbs) / 2) := by
    intro e i₀
    have h := multivariate_polynomial_hypothesis_3.le_mul_inv_pow (height_linear_forms_le i₀ (2 * k + ∑ i, (e i).natAbs))
    rwa [← add_assoc] at h
  calc _ ≤ ∑' w, x ^ w * ∑' e : Fin s → ℤ, ∑ i₀ : Fin s,
          multivariate_polynomial_hypothesis_3.extended_cardinality {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight
              (IntegralPolynomialModel.prime_local_pole_data p) b ≤ w ∧
              (l + 2 * k + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (IntegralPolynomialModel.relation_coefficient p
                  i₀) b} := by
        refine ENNReal.tsum_le_tsum fun w => mul_le_mul_right ?_ _
        refine (multivariate_polynomial_hypothesis_3.coe_finsum_le_tsum _).trans (ENNReal.tsum_le_tsum fun e => ?_)
        rw [finsum_eq_sum_of_fintype, Nat.cast_sum]
        exact Finset.sum_le_sum fun i₀ _ => multivariate_polynomial_hypothesis_3.ncard_le_extended_cardinality _
    _ = ∑' e : Fin s → ℤ, ∑ i₀ : Fin s, multivariate_polynomial_hypothesis_3.monomial_weight_sum p (m := 2 ^ l) x
          (fun b => (l + 2 * k + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight
              (IntegralPolynomialModel.relation_coefficient p i₀) b) *
            (1 - x)⁻¹ := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun e => ?_
        simp only [Finset.mul_sum]
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        exact Finset.sum_congr rfl fun i₀ _ => multivariate_polynomial_hypothesis_3.cumulative_weight_tsum p x _
    _ ≤ ∑' e : Fin s → ℤ, ∑ h_arg_13403 : Fin s,
          4 * Z * 2⁻¹ ^ ((2 * k + ∑ i, (e i).natAbs) / 2) * (1 - x)⁻¹ :=
        ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i₀ _ =>
          mul_le_mul_left (hq e i₀) _
    _ = (s * 4 * (Z * (1 - x)⁻¹)) *
          ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((2 * k + ∑ i, (e i).natAbs) / 2) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun e => ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (s * 4 * (Z * (1 - x)⁻¹)) * (8 ^ s * 2⁻¹ ^ k) :=
        mul_le_mul_right (tsum_integer_vectors_geometric_le s k) _
    _ = _ := by push_cast; ring

omit [Fact p.Prime] in
private theorem monomial_weight_double_exponential_estimate {s l y H : ℕ} {x Z : ℝ≥0∞}
    (hei_109 : ∀ i : Fin s, 2 ^ 2 ^ y * multivariate_polynomial_hypothesis_3.monomial_weight_sum p (m := 2 ^ l) x
      (fun b => Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b +
          (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤ 16 * Z) :
    ∑' w, x ^ w * ((H * {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ w
        ∧
        ∃ i, Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^
            l}.ncard : ℕ) : ℝ≥0∞) ≤
      ((H * s * 16 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 2 ^ y * (Z * (1 - x)⁻¹) := by
  calc _ ≤ ∑' w, (H : ℝ≥0∞) * (x ^ w * multivariate_polynomial_hypothesis_3.extended_cardinality {b : Fin s × Fin (2 ^ l) →₀ ℕ |
          Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ w ∧
            ∃ i, Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^
                l}) := by
        refine ENNReal.tsum_le_tsum fun w => ?_
        rw [Nat.cast_mul, mul_left_comm]
        gcongr
        exact multivariate_polynomial_hypothesis_3.ncard_le_extended_cardinality _
    _ = H * (multivariate_polynomial_hypothesis_3.monomial_weight_sum p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
          ∃ i, Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) *
              (1 - x)⁻¹) := by
        rw [ENNReal.tsum_mul_left, multivariate_polynomial_hypothesis_3.cumulative_weight_tsum]
    _ ≤ H * ((0 + ∑ _i : Fin s, 16 * Z * 2⁻¹ ^ 2 ^ y) * (1 - x)⁻¹) := by
        gcongr
        refine (monomial_weight_sum_decomposition p x
          (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
            ∃ i, Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l)
          (fun _ => False)
          (fun i b => Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b +
              (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l)
          fun b hb => Or.inr hb).trans ?_
        refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum
            fun i _ => multivariate_polynomial_hypothesis_3.le_mul_inv_pow (hei_109 i))
        simp [multivariate_polynomial_hypothesis_3.monomial_weight_sum]
    _ = _ := by
        simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

private theorem half_weight_series_le_truncated_weight_sum {s l : ℕ} {x Z : ℝ≥0∞}
    (int_109 : multivariate_polynomial_hypothesis_3.monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True) = Z) (h_loc_6922 : Z ≠ ⊤)
    (height_linear_forms_le : ∀ (i : Fin s) (y : ℕ), 2 ^ (y / 2) *
      multivariate_polynomial_hypothesis_3.monomial_weight_sum p (m := 2 ^ l) x
          (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b) ≤ 4 * Z)
    (k : ℕ) (hk : s * 4 * 2 ≤ 2 ^ k) :
    2⁻¹ * (Z * (1 - x)⁻¹) ≤ ∑' w, x ^ w * (({b : Fin s × Fin (2 ^ l) →₀ ℕ |
      Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b ≤ w ∧
        ∀ i, Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b ≤ (l + 2 * k) * p ^ 2 ^ l}.ncard : ℕ) :
        ℝ≥0∞) := by
  have blo_104 : 2⁻¹ * Z ≤ multivariate_polynomial_hypothesis_3.monomial_weight_sum p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
      ∀ i, Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b ≤ (l + 2 * k) * p ^ 2 ^ l) := by
    have h1 := monomial_weight_sum_decomposition p x (fun _ => True)
      (fun b : Fin s × Fin (2 ^ l) →₀ ℕ => ∀ i, Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b ≤
          (l + 2 * k) * p ^ 2 ^ l)
      (fun i b => (l + 2 * k) * p ^ 2 ^ l < Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b)
          fun b _ => by
        by_cases h : ∀ i, Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b ≤ (l + 2 * k) * p ^ 2 ^ l
        · exact Or.inl h
        · simp only [not_forall, not_le] at h
          exact Or.inr h
    rw [int_109] at h1
    have h2 : ∑ i : Fin s, multivariate_polynomial_hypothesis_3.monomial_weight_sum p (m := 2 ^ l) x
        (fun b => (l + 2 * k) * p ^ 2 ^ l < Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b) ≤
            2⁻¹ * Z := by
      calc _ ≤ ∑ _i : Fin s, 4 * Z * 2⁻¹ ^ k := Finset.sum_le_sum fun i _ => by
              have h := multivariate_polynomial_hypothesis_3.le_mul_inv_pow (height_linear_forms_le i (2 * k))
              rwa [Nat.mul_div_cancel_left k two_pos] at h
        _ = ((s * 4 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ k * Z := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
        _ ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 * Z :=
            mul_le_mul_left
              (multivariate_polynomial_hypothesis_3.dyadic_ratio_le
                  (by rw [pow_one, one_mul]; exact hk)) _
        _ = 2⁻¹ * Z := by rw [Nat.cast_one, one_mul, pow_one]
    have h4 : 2⁻¹ * Z + 2⁻¹ * Z ≤ multivariate_polynomial_hypothesis_3.monomial_weight_sum p x
        (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
        ∀ i, Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b ≤ (l + 2 * k) * p ^ 2 ^ l) + 2⁻¹ * Z := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
      exact h1.trans (add_le_add le_rfl h2)
    exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (by norm_num) h_loc_6922) h4
  calc 2⁻¹ * (Z * (1 - x)⁻¹) = 2⁻¹ * Z * (1 - x)⁻¹ := (mul_assoc _ _ _).symm
    _ ≤ multivariate_polynomial_hypothesis_3.monomial_weight_sum p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
          ∀ i, Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b ≤ (l + 2 * k) * p ^ 2 ^ l) * (1 -
              x)⁻¹ :=
        mul_le_mul_left blo_104 _
    _ = ∑' w, x ^ w * multivariate_polynomial_hypothesis_3.extended_cardinality {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight
        (IntegralPolynomialModel.prime_local_pole_data p) b ≤ w ∧
          ∀ i, Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b ≤ (l + 2 * k) * p ^ 2 ^ l} :=
        (multivariate_polynomial_hypothesis_3.cumulative_weight_tsum p x _).symm
    _ = _ := by
        refine tsum_congr fun w => ?_
        rw [multivariate_polynomial_hypothesis_3.coe_ncard_eq_extended
          ((multivariate_polynomial_hypothesis_3.finite_weight_le p _ _ w).subset fun b hb => hb.1)]

private theorem tsum_weighted_add_le {x β γ : ℝ≥0∞} {B C : ℕ → ℕ} (hB : ∑' w, x ^ w * (B w : ℝ≥0∞) ≤ β)
    (hC : ∑' w, x ^ w * (C w : ℝ≥0∞) ≤ γ) : ∑' w, x ^ w * ((B w + C w : ℕ) : ℝ≥0∞) ≤ β + γ := by
  calc _ = ∑' w, x ^ w * (B w : ℝ≥0∞) + ∑' w, x ^ w * (C w : ℝ≥0∞) := by
        rw [← ENNReal.tsum_add]
        refine tsum_congr fun w => ?_
        push_cast
        ring
    _ ≤ β + γ := add_le_add hB hC

private theorem geometric_constant_le_power_two (s : ℕ) : s * 4 * 8 ^ s * 2 ^ 3 ≤ 1 * 2 ^ (5 * s + 5) := by
  have hs : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
  calc s * 4 * 8 ^ s * 2 ^ 3 ≤ 2 ^ s * 4 * 8 ^ s * 2 ^ 3 := by gcongr
    _ = 2 ^ (4 * s + 5) := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
        ring
    _ ≤ 1 * 2 ^ (5 * s + 5) := by
        rw [one_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem prime_arithmetic_property : differential_condition_of_prime_polynomials := by
  intro hM hD p _ s l y H hs hl hH
  obtain ⟨x, hx0, hx1, h_loc_6446, h_diff, h_loc_11800, htail⟩ := hM p s l hl
  have height_linear_forms_le := fun (i : Fin s) (y : ℕ) => (htail i y).1
  have hei_109 := fun i : Fin s => hD p s l x hl hx0 hx1 h_loc_6446 i y
  rw [show l + 10 * s + 10 = l + 2 * (5 * s + 5) by ring]
  have h_loc_8269 : multivariate_polynomial_hypothesis_3.monomial_weight_sum p (s := s) (m := 2 ^ l) x
      (fun _ => True) * (1 - x)⁻¹ ≠ 0 :=
    mul_ne_zero h_diff (ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top))
  have h_loc_21901 : multivariate_polynomial_hypothesis_3.monomial_weight_sum p (s := s) (m := 2 ^ l) x
      (fun _ => True) * (1 - x)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top h_loc_11800 (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx1).ne')
  refine multivariate_polynomial_hypothesis_3.exists_lt_of_weighted_sum_gap (x := x)
    (Q := multivariate_polynomial_hypothesis_3.monomial_weight_sum p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹)
    (a := ((3 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3) (b := 2⁻¹) _ _ h_loc_8269 h_loc_21901 ?_ ?_ ?_
  · refine (tsum_weighted_add_le (monomial_weight_geometric_estimate p height_linear_forms_le (5 * s + 5)) (monomial_weight_double_exponential_estimate p (H := H) hei_109)).trans ?_
    have c1 : ((s * 4 * 8 ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (5 * s + 5) ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 :=
      multivariate_polynomial_hypothesis_3.dyadic_ratio_le (geometric_constant_le_power_two s)
    have c2 : ((H * s * 16 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 2 ^ y ≤ ((2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 := by
      refine multivariate_polynomial_hypothesis_3.dyadic_ratio_le ?_
      calc H * s * 16 * 2 ^ 3 = 2 * (64 * s * H) := by ring
        _ ≤ 2 * 2 ^ 2 ^ y := Nat.mul_le_mul_left 2 hH
    generalize multivariate_polynomial_hypothesis_3.monomial_weight_sum p (s := s) (m := 2 ^ l) x
        (fun _ => True) * (1 - x)⁻¹ = Z' at *
    calc _ ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 * Z' + ((2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 * Z' :=
          add_le_add (mul_le_mul_left c1 _) (mul_le_mul_left c2 _)
      _ = _ := by push_cast; ring
  · refine half_weight_series_le_truncated_weight_sum p rfl h_loc_11800 height_linear_forms_le (5 * s + 5) ?_
    have det_eq_weight_two_minor : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
    calc s * 4 * 2 ≤ 2 ^ s * 2 ^ 3 := by omega
      _ = 2 ^ (s + 3) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (5 * s + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · by_contra h
    rw [not_lt] at h
    have h1 : ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 ≤ ((3 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 := by
      rw [Nat.cast_one, one_mul, pow_one]
      exact h
    have h' := multivariate_polynomial_hypothesis_3.dyadic_cross_multiply h1
    omega

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
