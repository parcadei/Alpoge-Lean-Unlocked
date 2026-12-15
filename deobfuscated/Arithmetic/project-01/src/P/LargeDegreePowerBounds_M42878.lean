import Mathlib
import P.LogProductRatioLeMatrixBound_M49818
import P.SumMapProductsFactor_M05466
import P.PolynomialNormMulLe_M72770
import P.ExistsEmbeddingOfDvdDiscr_M95921
import P.BoundedLatticePairs_M71648
import P.StableUnderFiberExtension_M15053

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.X.DedekindPolynomial

open MvPolynomial NumberField IsDedekindDomain residue_matrix_condition_6.G residue_matrix_condition_6.E

noncomputable section

section Num

theorem pow_add_pow_le_pow {δ a b e : ℕ} (hδ : 2 ≤ δ) (ha : a < e) (hb : b < e) : δ ^ a + δ ^ b ≤ δ ^ e := by
  have h1 : δ ^ a ≤ δ ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : δ ^ b ≤ δ ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have : δ ^ e = δ * δ ^ (e - 1) := by rw [← pow_succ']; congr 1; omega
  calc δ ^ a + δ ^ b ≤ δ ^ (e - 1) + δ ^ (e - 1) := Nat.add_le_add h1 h2
    _ = 2 * δ ^ (e - 1) := by ring
    _ ≤ δ * δ ^ (e - 1) := Nat.mul_le_mul_right _ hδ
    _ = δ ^ e := this.symm

theorem tensor_sum_mem_of_mul_left {δ x y a b e : ℕ} (hδ : 2 ≤ δ) (hx : x ≤ 2 ^ δ ^ a) (hy : y ≤ 2 ^ δ ^ b) (ha : a < e)
    (hb : b < e) : x * y ≤ 2 ^ δ ^ e :=
  calc x * y ≤ 2 ^ δ ^ a * 2 ^ δ ^ b := Nat.mul_le_mul hx hy
    _ = 2 ^ (δ ^ a + δ ^ b) := (pow_add _ _ _).symm
    _ ≤ 2 ^ δ ^ e := Nat.pow_le_pow_right (by norm_num) (pow_add_pow_le_pow hδ ha hb)

theorem double_power_bound_mono {δ x a e : ℕ} (hδ : 1 ≤ δ) (hx : x ≤ 2 ^ δ ^ a) (h : a ≤ e) : x ≤ 2 ^ δ ^ e :=
  hx.trans (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hδ h))

theorem period_uniformization_trans {δ x y a b e : ℕ} (hδ : 2 ≤ δ) (hx : x ≤ 2 ^ δ ^ a) (hy : y ≤ 2 ^ δ ^ b) (ha : a < e)
    (hb : b < e) : x + y ≤ 2 ^ δ ^ e := by
  have h1 := double_power_bound_mono (by omega) hx (show a ≤ e - 1 by omega)
  have h2 := double_power_bound_mono (by omega) hy (show b ≤ e - 1 by omega)
  calc x + y ≤ 2 ^ δ ^ (e - 1) * 2 ^ δ ^ 0 := by simp; omega
    _ ≤ _ := tensor_sum_mem_of_mul_left hδ le_rfl le_rfl (by omega) (by omega)

theorem pow_le_double_pow {δ x k a b e : ℕ} (hδ : 1 ≤ δ) (hx : x ≤ 2 ^ δ ^ a) (hk : k ≤ δ ^ b) (h : a + b ≤ e) :
    x ^ k ≤ 2 ^ δ ^ e :=
  calc x ^ k ≤ (2 ^ δ ^ a) ^ k := Nat.pow_le_pow_left hx k
    _ = 2 ^ (δ ^ a * k) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (δ ^ a * δ ^ b) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul le_rfl hk)
    _ = 2 ^ δ ^ (a + b) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hδ h)

theorem le_two_pow_of_le_pow {δ x a : ℕ} (hx : x ≤ δ ^ a) : x ≤ 2 ^ δ ^ a :=
  hx.trans Nat.lt_two_pow_self.le

theorem factorial_le_double_power {δ n a : ℕ} (hδ : 1 ≤ δ) (hn : n ≤ δ ^ a) : n.factorial ≤ 2 ^ δ ^ (2 * a) :=
  (Nat.factorial_le_pow n).trans (pow_le_double_pow hδ (le_two_pow_of_le_pow hn) hn (by omega))

theorem large_degree_power_bounds (δ K : ℕ) (hδ : 1024 ≤ δ) (hK1 : 1 ≤ K) (hK : K ≤ δ) :
    K * (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1)) ≤ δ ^ 673 ∧
    10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1) + δ ^ 63 * (K * (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1))) + 1 ≤
      (20 * δ ^ 63 * K) * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1) ∧
    10 * K * δ ^ 86 * (20 * δ ^ 63 * K) ^ 8 < δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1 ∧
    δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1 ≤ δ ^ 673 := by
  set A := 20 * δ ^ 63 * K with hA
  have exists_normalized_moment_derivative : 1 ≤ δ ^ 63 := Nat.one_le_pow _ _ (by omega)
  have hA1 : 20 * K ≤ A := by rw [hA]; nlinarith
  have valuation_test_element : A ≤ 20 * δ ^ 64 := by rw [hA, pow_succ]; nlinarith
  have h_le_6587 : 20 ^ 10 ≤ δ ^ 5 := (show 20 ^ 10 ≤ 1024 ^ 5 by norm_num).trans (Nat.pow_le_pow_left hδ 5)
  have h_le_5034 : A ^ 9 ≤ 20 ^ 9 * δ ^ 576 := by
    calc A ^ 9 ≤ (20 * δ ^ 64) ^ 9 := Nat.pow_le_pow_left valuation_test_element 9
      _ = _ := by ring
  have hpos : 1 ≤ δ ^ 86 * A ^ 9 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hD1 : δ ^ 86 * A ^ 9 + 1 ≤ 2 * 20 ^ 9 * δ ^ 662 := by
    calc _ ≤ 2 * (δ ^ 86 * A ^ 9) := by omega
      _ ≤ 2 * (δ ^ 86 * (20 ^ 9 * δ ^ 576)) := by gcongr
      _ = _ := by ring
  have h_loc_79 : δ ^ 662 * δ ^ 6 = δ ^ 668 := by rw [← pow_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc K * (10 * (δ ^ 86 * A ^ 9 + 1)) ≤ δ * (10 * (2 * 20 ^ 9 * δ ^ 662)) := by gcongr
      _ = 20 ^ 10 * δ ^ 663 := by ring
      _ ≤ δ ^ 5 * δ ^ 663 := by gcongr
      _ = δ ^ 668 := by rw [← pow_add]
      _ ≤ δ ^ 673 := Nat.pow_le_pow_right (by omega) (by omega)
  · have hX : 2 ≤ δ ^ 63 * K := by
      have : δ ≤ δ ^ 63 := Nat.le_self_pow (by norm_num) δ
      nlinarith
    set D := δ ^ 86 * A ^ 9 + 1 with h_arg_1973
    have hD : 1 ≤ D := by omega
    have e2 : δ ^ 63 * (K * (10 * D)) = 10 * (δ ^ 63 * K * D) := by ring
    have spe_100 : A * D = 20 * (δ ^ 63 * K * D) := by rw [hA]; ring
    have h4 : 2 * D ≤ δ ^ 63 * K * D := Nat.mul_le_mul_right D hX
    rw [e2, spe_100]; omega
  · calc 10 * K * δ ^ 86 * A ^ 8 < A * δ ^ 86 * A ^ 8 + 1 := by
          have : 0 < δ ^ 86 * A ^ 8 := by positivity
          nlinarith
      _ = _ := by ring
  · calc _ ≤ 2 * 20 ^ 9 * δ ^ 662 := hD1
      _ ≤ 20 ^ 10 * δ ^ 662 := by gcongr; norm_num
      _ ≤ δ ^ 5 * δ ^ 662 := by gcongr
      _ = δ ^ 667 := by rw [← pow_add]
      _ ≤ δ ^ 673 := Nat.pow_le_pow_right (by omega) (by omega)

theorem valuation_product_estimate (δ K z ρ : ℕ) (hδ : 1024 ≤ δ) (hK1 : 1 ≤ K) (hK : K ≤ δ) (hz2 : 2 ≤ z) (hz : z ≤ 10)
    (hρ : ρ ≤ δ ^ 86) :
    K * (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1)) * ρ *
      (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1) + δ ^ 63 * (K * (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1))) + 1) ^ (z - 2) <
      (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1) ^ z := by
  obtain ⟨-, h2, h3, -⟩ := large_degree_power_bounds δ K hδ hK1 hK
  set A := 20 * δ ^ 63 * K
  set D1 := δ ^ 86 * A ^ 9 + 1
  have hA : 1 ≤ A := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hD : 0 < D1 := by positivity
  calc _ ≤ (10 * K * D1) * δ ^ 86 * (A * D1) ^ (z - 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (le_of_eq (by ring)) hρ) (Nat.pow_le_pow_left h2 _)
    _ = (10 * K * δ ^ 86 * A ^ (z - 2)) * D1 ^ (z - 1) := by
        rw [mul_pow, show z - 1 = (z - 2) + 1 by omega, pow_succ]; ring
    _ ≤ (10 * K * δ ^ 86 * A ^ 8) * D1 ^ (z - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hA (by omega)))
    _ < D1 * D1 ^ (z - 1) := Nat.mul_lt_mul_of_pos_right h3 (by positivity)
    _ = D1 ^ z := by rw [← pow_succ']; congr 1; omega

end Num

section valuation_tower_compatibility_4

theorem support_const_mul_of_ne_zero (n : ℤ) (hn : n ≠ 0) (p : LocalScaleSystem) : (C n * p).support = p.support := by
  ext m
  rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, coeff_C_mul]
  exact not_congr ⟨fun h => (mul_eq_zero.1 h).resolve_left hn, fun h => by rw [h, mul_zero]⟩

theorem total_degree_const_mul (n : ℤ) (hn : n ≠ 0) (p : LocalScaleSystem) : (C n * p).totalDegree = p.totalDegree := by
  simp only [totalDegree, support_const_mul_of_ne_zero n hn]

theorem variable_condition_const_mul (j : Fin 10) (n : ℤ) (hn : n ≠ 0) (p : LocalScaleSystem) (h : polynomial_variable_condition_1 j p) : polynomial_variable_condition_1 j (C n * p) := by
  refine ⟨⟨by rw [vars_C_mul n hn]; exact h.1.1, ?_⟩, by rw [total_degree_const_mul n hn]; exact h.2⟩
  rw [total_degree_const_mul n hn, coeff_C_mul]; exact mul_ne_zero hn h.1.2

theorem total_degree_le_one_of_homogeneous (p : LocalScaleSystem) (h : p.IsHomogeneous 1) : p.totalDegree ≤ 1 := by
  by_cases hp : p = 0
  · simp [hp]
  · exact (h.totalDegree hp).le

variable (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hc : ∀ i, c i ≤ b)
include hc

theorem vector_covector_operator_mem (H : LocalScaleSystem) : (bind₁ (finite_polynomial_system_estimate j c) H).totalDegree = H.totalDegree :=
  (polynomial_conversion_property_2 10 j c b hc H).1

theorem total_degree_coordinate_substitution_1 (H : LocalScaleSystem) : (bind₁ (triangular_coordinate_shear j c) H).totalDegree = H.totalDegree :=
  (polynomial_conversion_property_2 10 j c b hc H).2.1

theorem exponential_approximation_bound (H : LocalScaleSystem) : coefficient_complexity (bind₁ (finite_polynomial_system_estimate j c) H) ≤ coefficient_complexity H * (b + 1) ^ H.totalDegree :=
  (polynomial_conversion_property_2 10 j c b hc H).2.2.1

theorem complexity_coordinate_substitution_le (H : LocalScaleSystem) : coefficient_complexity (bind₁ (triangular_coordinate_shear j c) H) ≤ coefficient_complexity H * (b + 1) ^ H.totalDegree :=
  (polynomial_conversion_property_2 10 j c b hc H).2.2.2.1

theorem inverse_bind_coordinate_substitution (H : LocalScaleSystem) : bind₁ (finite_polynomial_system_estimate j c) (bind₁ (triangular_coordinate_shear j c) H) = H :=
  (polynomial_conversion_property_2 10 j c b hc H).2.2.2.2.1

theorem coordinate_substitution_bind_inverse (H : LocalScaleSystem) : bind₁ (triangular_coordinate_shear j c) (bind₁ (finite_polynomial_system_estimate j c) H) = H :=
  (polynomial_conversion_property_2 10 j c b hc H).2.2.2.2.2.1

theorem variable_condition_inverse_bind (j' : Fin 10) (hj : j < j') (H : LocalScaleSystem) (h : polynomial_variable_condition_1 j' H) : polynomial_variable_condition_1 j' (bind₁ (finite_polynomial_system_estimate j c) H) :=
  ⟨((polynomial_conversion_property_2 10 j c b hc H).2.2.2.2.2.2 j' hj).1 h.1, by rw [vector_covector_operator_mem j c b hc]; exact h.2⟩

theorem local_scale_map_compatibility (P : Polynomial LocalScaleSystem) {a b' : ℕ} (h : BoundedLatticePairs P a b') :
    BoundedLatticePairs (P.map (bind₁ (finite_polynomial_system_estimate j c) : LocalScaleSystem →ₐ[ℤ] LocalScaleSystem).toRingHom) a b' :=
  bounded_pairs_map _ (fun p => (vector_covector_operator_mem j c b hc p).le) h

theorem factorial_bound_coordinate_map_le (P : Polynomial LocalScaleSystem) (D : ℕ) (h : BoundedLatticePairs P D 0) :
    exists_factorial_unit_bound (P.map (bind₁ (finite_polynomial_system_estimate j c) : LocalScaleSystem →ₐ[ℤ] LocalScaleSystem).toRingHom) ≤ exists_factorial_unit_bound P * (b + 1) ^ D :=
  factorial_bound_map_le _ P D _ (fun a ha => (exponential_approximation_bound j c b hc a).trans
    (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right (by omega) ha))) (fun n => by simpa using h n)

theorem aeval_inverse_coordinate_substitution {F : Type*} [Field F] (ξ : Fin 10 → F) (i : Fin 10) :
    aeval (fun i => aeval ξ (triangular_coordinate_shear j c i)) (finite_polynomial_system_estimate j c i) = ξ i := by
  rw [← aeval_bind₁ ξ (triangular_coordinate_shear j c), show finite_polynomial_system_estimate j c i = bind₁ (finite_polynomial_system_estimate j c) (X i) by simp,
    coordinate_substitution_bind_inverse j c b hc]
  simp

end valuation_tower_compatibility_4

theorem constant_coeff_factorial_identity (lam : Fin 10 → LocalScaleSystem) (μ T' c : ℕ) (N subset_polynomial : Polynomial LocalScaleSystem) (α β' : LocalScaleSystem) :
    (local_scale_polynomial_1 lam μ T' c N subset_polynomial α β').coeff 0 =
      C (((T' + μ).factorial ^ subset_polynomial.natDegree : ℕ) : ℤ) * (α * N.coeff 0 + β' * subset_polynomial.leadingCoeff) := by
  unfold local_scale_polynomial_1
  rw [Finset.sum_range_succ']
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, mul_pow,
    pow_zero, mul_one, Nat.sub_zero, Polynomial.coeff_C_zero, Polynomial.leadingCoeff]
  have h0 : ∀ (i : ℕ) (p : Polynomial LocalScaleSystem), (Polynomial.X ^ (i + 1) * p).coeff 0 = 0 := fun i p => by
    rw [Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  simp only [h0, mul_zero, Finset.sum_const_zero, zero_add]
  ring

end
end residue_matrix_condition_6.X.DedekindPolynomial
