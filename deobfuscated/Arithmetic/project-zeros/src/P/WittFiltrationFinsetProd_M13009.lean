module
public import P.IntegralLieMatrixRealization_M45919

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants.PolynomialFamilyBounds

open ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants Polynomial

def sum_nat_abs_coeff (N : ℕ) (f : ℤ[X]) : ℤ := ∑ n ∈ Finset.range N, |f.coeff n|

theorem polynomial_height_nonneg_5 (N : ℕ) (f : ℤ[X]) : 0 ≤ sum_nat_abs_coeff N f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem polynomial_height_add_le_3 (N : ℕ) (f g : ℤ[X]) : sum_nat_abs_coeff N (f + g) ≤ sum_nat_abs_coeff N f + sum_nat_abs_coeff N g := by
  unfold sum_nat_abs_coeff
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by rw [coeff_add]; exact abs_add_le _ _

theorem polynomial_height_const_mul (N : ℕ) (a : ℤ) (f : ℤ[X]) : sum_nat_abs_coeff N (C a * f) = |a| * sum_nat_abs_coeff N f := by
  unfold sum_nat_abs_coeff
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [coeff_C_mul, abs_mul]

theorem polynomial_height_x_mul_le (N : ℕ) (f : ℤ[X]) : sum_nat_abs_coeff N (X * f) ≤ sum_nat_abs_coeff N f := by
  unfold sum_nat_abs_coeff
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ', coeff_X_mul_zero, abs_zero, add_zero, Finset.sum_range_succ]
    simp_rw [coeff_X_mul]
    exact le_add_of_nonneg_right (abs_nonneg _)

theorem polynomial_height_one_le (N : ℕ) : sum_nat_abs_coeff N 1 ≤ 1 := by
  unfold sum_nat_abs_coeff
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ']
    simp [coeff_one]

def integer_polynomial_value_condition (N : ℕ) (p : ℤ[X]) (c : ℤ) : Prop :=
  ∀ f : ℤ[X], sum_nat_abs_coeff N (p * f) ≤ c * sum_nat_abs_coeff N f

theorem polynomial_condition_one (N : ℕ) : integer_polynomial_value_condition N 1 1 := fun f => by rw [one_mul, one_mul]

theorem integer_polynomial_value_condition.mul {N : ℕ} {p q : ℤ[X]} {c d : ℤ} (hp : integer_polynomial_value_condition N p c) (hq : integer_polynomial_value_condition N q d)
    (hc : 0 ≤ c) : integer_polynomial_value_condition N (p * q) (c * d) := fun f => by
  rw [mul_assoc, mul_assoc]
  exact (hp _).trans (mul_le_mul_of_nonneg_left (hq f) hc)

theorem integer_polynomial_value_condition.mono {N : ℕ} {p : ℤ[X]} {c c' : ℤ} (hp : integer_polynomial_value_condition N p c) (h : c ≤ c') :
    integer_polynomial_value_condition N p c' := fun f =>
  (hp f).trans (mul_le_mul_of_nonneg_right h (polynomial_height_nonneg_5 N f))

theorem integer_polynomial_value_condition.pow {N : ℕ} {p : ℤ[X]} {c : ℤ} (hp : integer_polynomial_value_condition N p c) (hc : 0 ≤ c) (e : ℕ) :
    integer_polynomial_value_condition N (p ^ e) (c ^ e) := by
  induction e with
  | zero => simpa using polynomial_condition_one N
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hp (pow_nonneg hc e)

theorem integer_polynomial_value_condition.witt_filtration_finset_prod {N : ℕ} {ι : Type*} (s : Finset ι) (p : ι → ℤ[X]) (c : ι → ℤ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hp : ∀ i ∈ s, integer_polynomial_value_condition N (p i) (c i)) :
    integer_polynomial_value_condition N (∏ i ∈ s, p i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polynomial_condition_one N
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (hp a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
        (fun i hi => hp i (Finset.mem_insert_of_mem hi)))
      (hc a (Finset.mem_insert_self a s))

theorem height_bound_x_add_const (N : ℕ) (a : ℤ) : integer_polynomial_value_condition N (X + C a) (1 + |a|) := fun f => by
  rw [add_mul, add_mul, one_mul, ← polynomial_height_const_mul]
  exact (polynomial_height_add_le_3 N _ _).trans (add_le_add (polynomial_height_x_mul_le N f) le_rfl)

variable {k : ℕ} (node : Fin k → ℤ)

theorem taylor_auxiliary_polynomial (r : ℤ) : taylor r (auxiliary_int_polynomial node) = ∏ w, (X + C (r - node w)) := by
  rw [taylor_apply, auxiliary_int_polynomial, prod_comp]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [sub_comp, X_comp, C_comp, C_sub]
  ring

theorem abs_weighted_column_le {H : ℕ} (hH : 1 ≤ H) (hn : ∀ v, |node v| ≤ H) (b : ℕ)
    (x y : Fin (2 * b) × Fin k) : |WeightedColumnData node b x y| ≤ (4 * H : ℤ) ^ (6 * k * b) := by
  have h_le_7456 : (1 : ℤ) ≤ H := by exact_mod_cast hH
  have h_loc_530 : (0 : ℤ) ≤ 2 * H + 1 := by linarith
  have coefficient_linear_map_3 : ∀ (N : ℕ) (a : ℤ), |a| ≤ 2 * H → integer_polynomial_value_condition N (X + C a) (2 * H + 1) :=
    fun N a ha => (height_bound_x_add_const N a).mono (by linarith)
  obtain ⟨⟨m, hm⟩, v⟩ := x
  obtain ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ := y
  have wed_100 := abs_le.1 (hn v)
  have hf : ∀ w ∈ (Finset.univ : Finset (Fin k)),
      integer_polynomial_value_condition (m + 1) (X + C (node v - node w)) (2 * H + 1) := by
    intro w _
    apply coefficient_linear_map_3
    have hw := abs_le.1 (hn w)
    rw [abs_le]
    constructor <;> linarith
  have hP := integer_polynomial_value_condition.witt_filtration_finset_prod (N := m + 1) Finset.univ (fun w => X + C (node v - node w))
    (fun _ => (2 * H + 1 : ℤ)) (fun _ _ => h_loc_530) hf
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hP
  have hB : integer_polynomial_value_condition (m + 1) (taylor (node v) (X ^ i * auxiliary_int_polynomial node ^ j))
      ((2 * H + 1) ^ i * ((2 * H + 1) ^ k) ^ j) := by
    rw [taylor_mul, taylor_X_pow, taylor_pow, taylor_auxiliary_polynomial]
    exact ((coefficient_linear_map_3 _ _ (by rw [abs_le]; constructor <;> linarith)).pow h_loc_530 i).mul
      (hP.pow (pow_nonneg h_loc_530 k) j) (pow_nonneg h_loc_530 i)
  have hc : (0 : ℤ) ≤ (2 * H + 1) ^ i * ((2 * H + 1) ^ k) ^ j := by positivity
  have hcoeff : |(taylor (node v) (X ^ i * auxiliary_int_polynomial node ^ j)).coeff m|
      ≤ sum_nat_abs_coeff (m + 1) (taylor (node v) (X ^ i * auxiliary_int_polynomial node ^ j)) :=
    Finset.single_le_sum (f := fun n => |(taylor (node v) (X ^ i * auxiliary_int_polynomial node ^ j)).coeff n|)
      (fun _ _ => abs_nonneg _) (Finset.self_mem_range_succ m)
  have h1 := hB 1
  rw [mul_one] at h1
  have hidx : i + k * j ≤ 6 * k * b := by
    have h := Nat.mul_le_mul_left k (show j + 1 ≤ 2 * b by omega)
    nlinarith
  calc |WeightedColumnData node b (⟨m, hm⟩, v) (⟨j, hj⟩, ⟨i, hi⟩)|
      = |(taylor (node v) (X ^ i * auxiliary_int_polynomial node ^ j)).coeff m| := rfl
    _ ≤ (2 * H + 1) ^ i * ((2 * H + 1) ^ k) ^ j :=
      hcoeff.trans (h1.trans (mul_le_of_le_one_right hc (polynomial_height_one_le _)))
    _ = (2 * H + 1) ^ (i + k * j) := by rw [pow_add, pow_mul]
    _ ≤ (4 * H : ℤ) ^ (i + k * j) := pow_le_pow_left₀ h_loc_530 (by linarith) _
    _ ≤ (4 * H : ℤ) ^ (6 * k * b) := pow_le_pow_right₀ (by linarith) hidx

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants.PolynomialFamilyBounds
