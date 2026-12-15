import Mathlib
import P.BoundedCoefficientFamily_M44476
import P.PolynomialNormMulLe_M72770
import P.ExistsEmbeddingOfDvdDiscr_M95921
import P.LogProductRatioLeMatrixBound_M49818

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.X.PolynomialCoordinates_5

open MvPolynomial residue_matrix_condition_6.G residue_matrix_condition_6.E

theorem complexity_degree_add_le (f g : LocalScaleSystem) : coefficient_complexity (f + g) ≤ coefficient_complexity f + coefficient_complexity g ∧
    (f + g).totalDegree ≤ max f.totalDegree g.totalDegree := by
  have h := polynomial_degree_result (Fin 10) Bool Finset.univ (fun b => if b then f else g)
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at h
  refine ⟨h.1, h.2.trans ?_⟩
  apply Finset.sup_le
  intro b _
  cases b <;> simp

theorem coefficient_complexity_neg (f : LocalScaleSystem) : coefficient_complexity (-f) = coefficient_complexity f := by
  unfold coefficient_complexity
  rw [support_neg]
  apply Finset.sum_congr rfl
  intro m _
  rw [coeff_neg, Int.natAbs_neg]

theorem complexity_degree_sub_le (f g : LocalScaleSystem) : coefficient_complexity (f - g) ≤ coefficient_complexity f + coefficient_complexity g ∧
    (f - g).totalDegree ≤ max f.totalDegree g.totalDegree := by
  have h := complexity_degree_add_le f (-g)
  rw [← sub_eq_add_neg, coefficient_complexity_neg, totalDegree_neg] at h
  exact h

theorem complexity_and_degree_pow_le (f : LocalScaleSystem) (n : ℕ) : coefficient_complexity (f ^ n) ≤ coefficient_complexity f ^ n ∧
    (f ^ n).totalDegree ≤ n * f.totalDegree := by
  induction n with
  | zero =>
    refine ⟨?_, by simp⟩
    rw [pow_zero, pow_zero]
    unfold coefficient_complexity
    rw [show (1 : LocalScaleSystem) = C 1 from rfl, support_C]
    simp
  | succ n ih =>
    have h := polynomial_coefficient_result (Fin 10) (f ^ n) f
    rw [pow_succ]
    refine ⟨h.1.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih.1), h.2.trans ?_⟩
    have := ih.2; rw [Nat.succ_mul]; omega

theorem coefficient_complexity_constant_le (a : ℤ) : coefficient_complexity (C a : LocalScaleSystem) ≤ a.natAbs := by
  classical
  unfold coefficient_complexity
  by_cases ha : a = 0
  · subst ha; simp
  · rw [support_C, if_neg ha, Finset.sum_singleton, coeff_C, if_pos rfl]

theorem coefficient_complexity_variable_le_one_1 (i : Fin 10) : coefficient_complexity (X i : LocalScaleSystem) ≤ 1 := by
  classical
  unfold coefficient_complexity
  rw [support_X, Finset.sum_singleton, coeff_X]
  simp

theorem complexity_and_degree_const_mul (a : ℤ) (f : LocalScaleSystem) : coefficient_complexity (C a * f) ≤ a.natAbs * coefficient_complexity f ∧
    (C a * f).totalDegree ≤ f.totalDegree := by
  have h := polynomial_coefficient_result (Fin 10) (C a) f
  refine ⟨h.1.trans (Nat.mul_le_mul_right _ (coefficient_complexity_constant_le a)), h.2.trans (by rw [totalDegree_C, zero_add])⟩

theorem local_scale_complexity_and_degree : coefficient_complexity local_scale_system ≤ 2 ∧ local_scale_system.totalDegree ≤ 1 := by
  unfold local_scale_system
  have h := complexity_degree_sub_le (fin_five_int_polynomial_family 0) (integral_coordinate_polynomial 0)
  have h1 := coefficient_complexity_variable_le_one_1 (Fin.natAdd 5 (0 : Fin 5))
  have h2 := coefficient_complexity_variable_le_one_1 (Fin.castAdd 5 (0 : Fin 5))
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · simp only [fin_five_int_polynomial_family, integral_coordinate_polynomial] at *; omega
  · simp [fin_five_int_polynomial_family, integral_coordinate_polynomial, totalDegree_X]

theorem integral_substitution_complexity_le (g : Y) : coefficient_complexity (bind₁ integral_coordinate_polynomial g) ≤ coefficient_complexity g ∧
    (bind₁ integral_coordinate_polynomial g).totalDegree ≤ g.totalDegree := by
  have h := effective_valuation_condition_holds (Fin 5) (Fin 10) g integral_coordinate_polynomial
  refine ⟨?_, h.2 (fun i => by simp [integral_coordinate_polynomial, totalDegree_X])⟩
  have := h.1 1 le_rfl (fun i => coefficient_complexity_variable_le_one_1 _)
  simpa using this

theorem norm_sum_monomials_lt_one {ι : Type} (s : Finset ι) (f : ι → LocalScaleSystem) (B D : ℕ)
    (hB : ∀ i ∈ s, coefficient_complexity (f i) ≤ B) (hD : ∀ i ∈ s, (f i).totalDegree ≤ D) :
    coefficient_complexity (∑ i ∈ s, f i) ≤ s.card * B ∧ (∑ i ∈ s, f i).totalDegree ≤ D := by
  have h := polynomial_degree_result (Fin 10) ι s f
  refine ⟨h.1.trans ?_, h.2.trans (Finset.sup_le hD)⟩
  calc ∑ i ∈ s, coefficient_complexity (f i) ≤ ∑ _i ∈ s, B := Finset.sum_le_sum hB
    _ = s.card * B := by rw [Finset.sum_const, smul_eq_mul]

def FiniteComparisonData (μ : ℕ) : ℕ := μ ^ μ * (100 * (μ + 1)) ^ μ * 2 ^ μ

theorem auxiliary_polynomial_complexity_le (μ : ℕ) (i : Fin 5) : coefficient_complexity (weighted_auxiliary_polynomial μ i) ≤ (μ + 2) * FiniteComparisonData μ ∧
    (weighted_auxiliary_polynomial μ i).totalDegree ≤ 3 * μ + 1 := by
  have hfac : μ.factorial ≤ μ ^ μ := Nat.factorial_le_pow μ
  have h_loc_5629 : ∀ j ∈ Finset.range (μ + 1),
      coefficient_complexity (((μ.factorial / j.factorial : ℕ) : LocalScaleSystem) * bind₁ integral_coordinate_polynomial ((D ℤ)^[j] (X i)) *
        (fin_five_int_polynomial_family 0 - integral_coordinate_polynomial 0) ^ j) ≤ FiniteComparisonData μ ∧
      (((μ.factorial / j.factorial : ℕ) : LocalScaleSystem) * bind₁ integral_coordinate_polynomial ((D ℤ)^[j] (X i)) *
        (fin_five_int_polynomial_family 0 - integral_coordinate_polynomial 0) ^ j).totalDegree ≤ 3 * μ + 1 := by
    intro j hj
    have h_le_4253 : j ≤ μ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hD := iterate_derivation_degree_and_coeff_bounds j i
    have hY := integral_substitution_complexity_le ((D ℤ)^[j] (X i))
    have ht := complexity_and_degree_pow_le (fin_five_int_polynomial_family 0 - integral_coordinate_polynomial 0) j
    have exc_101 := local_scale_complexity_and_degree
    simp only [local_scale_system] at exc_101
    have hC := complexity_and_degree_const_mul ((μ.factorial / j.factorial : ℕ) : ℤ) (bind₁ integral_coordinate_polynomial ((D ℤ)^[j] (X i)))
    have hm := polynomial_coefficient_result (Fin 10) (C (((μ.factorial / j.factorial : ℕ) : ℤ)) *
      bind₁ integral_coordinate_polynomial ((D ℤ)^[j] (X i))) ((fin_five_int_polynomial_family 0 - integral_coordinate_polynomial 0) ^ j)
    have e : ((μ.factorial / j.factorial : ℕ) : LocalScaleSystem) = C (((μ.factorial / j.factorial : ℕ) : ℤ)) :=
      (map_natCast (C (σ := Fin 10) (R := ℤ)) _).symm
    rw [e]
    constructor
    · refine hm.1.trans ?_
      unfold FiniteComparisonData
      have h1 : coefficient_complexity (C (((μ.factorial / j.factorial : ℕ) : ℤ)) * bind₁ integral_coordinate_polynomial ((D ℤ)^[j] (X i)))
          ≤ μ ^ μ * (100 * (μ + 1)) ^ μ := by
        refine hC.1.trans ?_
        rw [Int.natAbs_natCast]
        refine Nat.mul_le_mul ((Nat.div_le_self _ _).trans hfac) (hY.1.trans (hD.2.trans ?_))
        calc (100 * (j + 1)) ^ j ≤ (100 * (μ + 1)) ^ j :=
              Nat.pow_le_pow_left (by omega) j
          _ ≤ (100 * (μ + 1)) ^ μ := Nat.pow_le_pow_right (by omega) h_le_4253
      have h2 : coefficient_complexity ((fin_five_int_polynomial_family 0 - integral_coordinate_polynomial 0) ^ j) ≤ 2 ^ μ :=
        ht.1.trans ((Nat.pow_le_pow_left exc_101.1 j).trans (Nat.pow_le_pow_right (by omega) h_le_4253))
      exact Nat.mul_le_mul h1 h2
    · refine hm.2.trans ?_
      have := hC.2.trans (hY.2.trans hD.1)
      have := ht.2
      have : j * (fin_five_int_polynomial_family 0 - integral_coordinate_polynomial 0).totalDegree ≤ j := by
        have := exc_101.2; nlinarith
      omega
  have hs := norm_sum_monomials_lt_one (Finset.range (μ + 1)) _ (FiniteComparisonData μ) (3 * μ + 1) (fun j hj => (h_loc_5629 j hj).1)
    (fun j hj => (h_loc_5629 j hj).2)
  have hq : coefficient_complexity ((μ.factorial : LocalScaleSystem) * fin_five_int_polynomial_family i) ≤ μ ^ μ ∧
      ((μ.factorial : LocalScaleSystem) * fin_five_int_polynomial_family i).totalDegree ≤ 1 := by
    have e : (μ.factorial : LocalScaleSystem) = C ((μ.factorial : ℕ) : ℤ) :=
      (map_natCast (C (σ := Fin 10) (R := ℤ)) _).symm
    rw [e]
    have h := complexity_and_degree_const_mul ((μ.factorial : ℕ) : ℤ) (fin_five_int_polynomial_family i)
    refine ⟨h.1.trans ?_, h.2.trans (by simp [fin_five_int_polynomial_family, totalDegree_X])⟩
    rw [Int.natAbs_natCast]
    have := coefficient_complexity_variable_le_one_1 (Fin.natAdd 5 i)
    calc μ.factorial * coefficient_complexity (fin_five_int_polynomial_family i) ≤ μ.factorial * 1 := Nat.mul_le_mul_left _ this
      _ ≤ μ ^ μ := by rw [mul_one]; exact hfac
  have hsub := complexity_degree_sub_le ((μ.factorial : LocalScaleSystem) * fin_five_int_polynomial_family i) (∑ j ∈ Finset.range (μ + 1),
    ((μ.factorial / j.factorial : ℕ) : LocalScaleSystem) * bind₁ integral_coordinate_polynomial ((D ℤ)^[j] (X i)) *
      (fin_five_int_polynomial_family 0 - integral_coordinate_polynomial 0) ^ j)
  unfold weighted_auxiliary_polynomial
  refine ⟨hsub.1.trans ?_, hsub.2.trans (max_le (by omega) hs.2)⟩
  rw [Finset.card_range] at hs
  have hT : μ ^ μ ≤ FiniteComparisonData μ := by
    unfold FiniteComparisonData
    calc μ ^ μ = μ ^ μ * 1 * 1 := by ring
      _ ≤ μ ^ μ * (100 * (μ + 1)) ^ μ * 2 ^ μ := by
        apply Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.one_le_pow _ _ (by omega)))
          (Nat.one_le_two_pow)
  nlinarith [hq.1, hs.1]


theorem local_scale_complexity_degree_bound (μ c : ℕ) : coefficient_complexity (local_scale_system_1 μ c) ≤ μ ^ μ * 2 ^ (μ + 1) + 3 * ((c + 1) ^ 3 * ((μ + 2) * FiniteComparisonData μ)) ∧
    (local_scale_system_1 μ c).totalDegree ≤ 3 * μ + 1 := by
  have ht := complexity_and_degree_pow_le local_scale_system (μ + 1)
  have exc_101 := local_scale_complexity_and_degree
  have h1 := complexity_and_degree_const_mul (μ.factorial : ℤ) (local_scale_system ^ (μ + 1))
  have h_loc_15793 : coefficient_complexity (C (μ.factorial : ℤ) * local_scale_system ^ (μ + 1)) ≤ μ ^ μ * 2 ^ (μ + 1) ∧
      (C (μ.factorial : ℤ) * local_scale_system ^ (μ + 1)).totalDegree ≤ 3 * μ + 1 := by
    refine ⟨h1.1.trans ?_, h1.2.trans (ht.2.trans ?_)⟩
    · rw [Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.factorial_le_pow μ) (ht.1.trans (Nat.pow_le_pow_left exc_101.1 _))
    · have := exc_101.2; nlinarith
  have hs := norm_sum_monomials_lt_one (Finset.univ : Finset (Fin 3))
    (fun i => C ((c : ℤ) ^ (i.val + 1)) * weighted_auxiliary_polynomial μ (residue_matrix_condition_6.M.triple_index_map_2 i))
    ((c + 1) ^ 3 * ((μ + 2) * FiniteComparisonData μ)) (3 * μ + 1) (fun i _ => by
      have h := complexity_and_degree_const_mul ((c : ℤ) ^ (i.val + 1)) (weighted_auxiliary_polynomial μ (residue_matrix_condition_6.M.triple_index_map_2 i))
      have hg := auxiliary_polynomial_complexity_le μ (residue_matrix_condition_6.M.triple_index_map_2 i)
      refine h.1.trans (Nat.mul_le_mul ?_ hg.1)
      rw [Int.natAbs_pow, Int.natAbs_natCast]
      calc c ^ (i.val + 1) ≤ (c + 1) ^ (i.val + 1) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (c + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega))
    (fun i _ => (complexity_and_degree_const_mul _ _).2.trans (auxiliary_polynomial_complexity_le μ _).2)
  rw [Finset.card_univ, Fintype.card_fin] at hs
  have h := complexity_degree_add_le (C (μ.factorial : ℤ) * local_scale_system ^ (μ + 1))
    (∑ i : Fin 3, C ((c : ℤ) ^ (i.val + 1)) * weighted_auxiliary_polynomial μ (residue_matrix_condition_6.M.triple_index_map_2 i))
  unfold local_scale_system_1
  exact ⟨h.1.trans (Nat.add_le_add h_loc_15793.1 hs.1), h.2.trans (max_le h_loc_15793.2 hs.2)⟩

theorem mul_le_two_pow_add {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy

theorem pow_le_two_pow_mul {x a : ℕ} (hx : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left hx k

theorem le_two_pow_mono {x a b : ℕ} (hx : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b :=
  hx.trans (Nat.pow_le_pow_right (by norm_num) hab)

theorem scale_estimate_le_power (d c : ℕ) (hd : 1024 ≤ d) (hc : c ≤ 3 * d ^ 24) :
    (d ^ 28) ^ (d ^ 28) * 2 ^ (d ^ 28 + 1) + 3 * ((c + 1) ^ 3 * ((d ^ 28 + 2) * FiniteComparisonData (d ^ 28))) ≤
      2 ^ (d ^ 30) := by
  have has_deriv_at_linear_mul_difference : d ≤ 2 ^ d := (Nat.lt_two_pow_self).le
  have h_loc_14165 : d * d ^ 28 = d ^ 29 := by ring
  have h_le_4359 : d ^ 2 ≤ d ^ 29 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_diff_20 : 1024 * d ≤ d ^ 2 := by nlinarith
  have h_loc_20446 : d ^ 28 ≤ d ^ 29 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hμ : d ^ 28 ≤ 2 ^ (d * 28) := pow_le_two_pow_mul has_deriv_at_linear_mul_difference 28
  have h_le_2225 : (d ^ 28) ^ (d ^ 28) ≤ 2 ^ (28 * d ^ 29) := by
    have := pow_le_two_pow_mul hμ (d ^ 28)
    refine this.trans (Nat.pow_le_pow_right (by norm_num) (le_of_eq ?_))
    rw [← h_loc_14165]; ring
  have h_loc_18083 : 100 * (d ^ 28 + 1) ≤ 2 ^ (d * 29) := by
    have h1 : 100 * (d ^ 28 + 1) ≤ 2 ^ 8 * 2 ^ (d * 28) := by
      have : 1 ≤ d ^ 28 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    refine h1.trans ?_
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h_le_1975 : (100 * (d ^ 28 + 1)) ^ (d ^ 28) ≤ 2 ^ (29 * d ^ 29) := by
    refine (pow_le_two_pow_mul h_loc_18083 _).trans (Nat.pow_le_pow_right (by norm_num) (le_of_eq ?_))
    rw [← h_loc_14165]; ring
  have h_le_7036 : 2 ^ (d ^ 28) ≤ 2 ^ (d ^ 29) := Nat.pow_le_pow_right (by norm_num) h_loc_20446
  have h_le_1198 : FiniteComparisonData (d ^ 28) ≤ 2 ^ (58 * d ^ 29) := by
    unfold FiniteComparisonData
    refine (mul_le_two_pow_add (mul_le_two_pow_add h_le_2225 h_le_1975) h_le_7036).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h_le_8774 : d ^ 28 + 2 ≤ 2 ^ (d ^ 29) := by
    have h1 : d ^ 28 + 2 ≤ 2 ^ (d * 28) * 2 := by
      have : 2 ≤ 2 ^ (d * 28) :=
        (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    refine h1.trans ?_
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hc1 : (c + 1) ^ 3 ≤ 2 ^ (d ^ 29) := by
    have h1 : c + 1 ≤ 2 ^ (d * 24 + 2) := by
      have h_loc_19667 : d ^ 24 ≤ 2 ^ (d * 24) := pow_le_two_pow_mul has_deriv_at_linear_mul_difference 24
      have : 1 ≤ 2 ^ (d * 24) := Nat.one_le_two_pow
      calc c + 1 ≤ 2 ^ (d * 24) * 4 := by omega
        _ = 2 ^ (d * 24 + 2) := by rw [pow_add]; norm_num
    refine (pow_le_two_pow_mul h1 3).trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have h3 : (3 : ℕ) ≤ 2 ^ (d ^ 29) := le_two_pow_mono (a := 2) (by norm_num) (by nlinarith)
  have h_loc_13279 : 3 * ((c + 1) ^ 3 * ((d ^ 28 + 2) * FiniteComparisonData (d ^ 28))) ≤ 2 ^ (61 * d ^ 29) := by
    refine (mul_le_two_pow_add h3 (mul_le_two_pow_add hc1 (mul_le_two_pow_add h_le_8774 h_le_1198))).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h_loc_15793 : (d ^ 28) ^ (d ^ 28) * 2 ^ (d ^ 28 + 1) ≤ 2 ^ (61 * d ^ 29) := by
    refine (mul_le_two_pow_add h_le_2225 (le_refl (2 ^ (d ^ 28 + 1)))).trans
      (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have hsum : (d ^ 28) ^ (d ^ 28) * 2 ^ (d ^ 28 + 1) +
      3 * ((c + 1) ^ 3 * ((d ^ 28 + 2) * FiniteComparisonData (d ^ 28))) ≤ 2 ^ (61 * d ^ 29 + 1) :=
    calc _ ≤ 2 ^ (61 * d ^ 29) + 2 ^ (61 * d ^ 29) := Nat.add_le_add h_loc_15793 h_loc_13279
      _ = 2 ^ (61 * d ^ 29 + 1) := by rw [pow_succ]; ring
  refine hsum.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have h_loc_6294 : d ^ 30 = d * d ^ 29 := by ring
  have : 1 ≤ d ^ 29 := Nat.one_le_pow _ _ (by omega)
  rw [h_loc_6294]; nlinarith

theorem specialized_scale_degree_complexity_bound (δ c : ℕ) (hδ : 1024 ≤ δ) (hc : c ≤ 3 * δ ^ 24) (lam : Fin 10 → LocalScaleSystem)
    (hl : ∀ i, (lam i).totalDegree ≤ 1 ∧ coefficient_complexity (lam i) ≤ 2 ^ (δ ^ 2)) :
    (bind₁ lam (local_scale_system ^ valuation_degree_cutoff δ)).totalDegree ≤ 3 * δ ^ 28 + 1 ∧
      coefficient_complexity (bind₁ lam (local_scale_system ^ valuation_degree_cutoff δ)) ≤ 2 ^ (δ ^ 31) ∧
      (bind₁ lam (local_scale_system_1 (valuation_degree_cutoff δ) c)).totalDegree ≤ 3 * δ ^ 28 + 1 ∧
      coefficient_complexity (bind₁ lam (local_scale_system_1 (valuation_degree_cutoff δ) c)) ≤ 2 ^ (δ ^ 31) := by
  have hM : 1 ≤ 2 ^ (δ ^ 2) := Nat.one_le_two_pow
  have hst := effective_valuation_condition_holds (Fin 10) (Fin 10) (local_scale_system ^ valuation_degree_cutoff δ) lam
  have intermediate_field_valuation_condition_holds_3 := effective_valuation_condition_holds (Fin 10) (Fin 10) (local_scale_system_1 (valuation_degree_cutoff δ) c) lam
  have ht := complexity_and_degree_pow_le local_scale_system (valuation_degree_cutoff δ)
  have exc_101 := local_scale_complexity_and_degree
  have wed_100 := local_scale_complexity_degree_bound (valuation_degree_cutoff δ) c
  have h_loc_21870 := scale_estimate_le_power δ c hδ hc
  unfold valuation_degree_cutoff at *
  have h_le_8516 : (local_scale_system ^ δ ^ 28).totalDegree ≤ δ ^ 28 := by
    have := exc_101.2; nlinarith [ht.2]
  have h_loc_18111 : ∀ i, (lam i).totalDegree ≤ 1 := fun i => (hl i).1
  have h_loc_20446 : δ ^ 28 ≤ 3 * δ ^ 28 + 1 := by omega
  have h_loc_14526 : δ ^ 31 = δ * δ ^ 30 := by ring
  have h_loc_6294 : δ ^ 30 = δ ^ 2 * δ ^ 28 := by ring
  have h_le_6153 : 1 ≤ δ ^ 28 := Nat.one_le_pow _ _ (by omega)
  refine ⟨(hst.2 h_loc_18111).trans (h_le_8516.trans h_loc_20446), ?_, (intermediate_field_valuation_condition_holds_3.2 h_loc_18111).trans wed_100.2, ?_⟩
  · refine (hst.1 _ hM (fun i => (hl i).2)).trans ?_
    have h1 : coefficient_complexity (local_scale_system ^ δ ^ 28) ≤ 2 ^ (δ ^ 28) :=
      ht.1.trans (Nat.pow_le_pow_left exc_101.1 _)
    have h2 : (2 ^ (δ ^ 2)) ^ (local_scale_system ^ δ ^ 28).totalDegree ≤ 2 ^ (δ ^ 2 * δ ^ 28) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ h_le_8516)
    refine (mul_le_two_pow_add h1 h2).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [← h_loc_6294, h_loc_14526]
    have h_loc_21736 : δ ^ 28 ≤ δ ^ 30 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2' : 2 * δ ^ 30 ≤ δ * δ ^ 30 := Nat.mul_le_mul_right _ (by omega)
    omega
  · refine (intermediate_field_valuation_condition_holds_3.1 _ hM (fun i => (hl i).2)).trans ?_
    have h2 : (2 ^ (δ ^ 2)) ^ (local_scale_system_1 (δ ^ 28) c).totalDegree ≤ 2 ^ (δ ^ 2 * (3 * δ ^ 28 + 1)) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ wed_100.2)
    refine (mul_le_two_pow_add (wed_100.1.trans h_loc_21870) h2).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    have : δ ^ 2 ≤ δ ^ 30 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h_loc_24669 : δ ^ 2 * (3 * δ ^ 28 + 1) = 3 * δ ^ 30 + δ ^ 2 := by rw [h_loc_6294]; ring
    have h2' : 5 * δ ^ 30 ≤ δ * δ ^ 30 := Nat.mul_le_mul_right _ (by omega)
    rw [h_loc_14526, h_loc_24669]; omega

end residue_matrix_condition_6.X.PolynomialCoordinates_5
