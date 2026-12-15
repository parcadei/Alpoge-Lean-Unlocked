module
public import P.PrimeSetCardBound_M12569

public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.PrimeAverages_1

namespace measure_bound_of_prime_card_bound

def exists_scalar_mul_primitive (a : ℕ) (y : Fin 3 → ℤ) : ℕ := Int.gcd a (Int.gcd (y 0) (Int.gcd (y 1) (y 2)))

lemma common_factor_dvd_coordinates (a : ℕ) (y : Fin 3 → ℤ) :
    (exists_scalar_mul_primitive a y : ℤ) ∣ a ∧ ∀ i, (exists_scalar_mul_primitive a y : ℤ) ∣ y i := by
  have h0 : (exists_scalar_mul_primitive a y : ℤ) ∣ ((Int.gcd (y 0) (Int.gcd (y 1) (y 2)) : ℕ) : ℤ) := Int.gcd_dvd_right ..
  have h1 : ((Int.gcd (y 0) (Int.gcd (y 1) (y 2)) : ℕ) : ℤ) ∣ y 0 := Int.gcd_dvd_left ..
  have h2 : ((Int.gcd (y 0) (Int.gcd (y 1) (y 2)) : ℕ) : ℤ) ∣ ((Int.gcd (y 1) (y 2) : ℕ) : ℤ) :=
    Int.gcd_dvd_right ..
  have h3 : ((Int.gcd (y 1) (y 2) : ℕ) : ℤ) ∣ y 1 := Int.gcd_dvd_left ..
  have h4 : ((Int.gcd (y 1) (y 2) : ℕ) : ℤ) ∣ y 2 := Int.gcd_dvd_right ..
  refine ⟨Int.gcd_dvd_left .., fun i => ?_⟩
  fin_cases i
  · exact h0.trans h1
  · exact h0.trans (h2.trans h3)
  · exact h0.trans (h2.trans h4)

lemma dvd_content_of_dvd_coords {a : ℕ} {y : Fin 3 → ℤ} {k : ℤ} (ha : k ∣ a) (hy : ∀ i, k ∣ y i) :
    k ∣ (exists_scalar_mul_primitive a y : ℤ) := by
  unfold exists_scalar_mul_primitive
  exact Int.dvd_coe_gcd ha (Int.dvd_coe_gcd (hy 0) (Int.dvd_coe_gcd (hy 1) (hy 2)))

lemma cubic_form_mul (g a u v w : ℤ) : integer_polynomial_value_1 (g * a) (g * u) (g * v) (g * w) = g ^ 3 * integer_polynomial_value_1 a u v w := by
  unfold integer_polynomial_value_1; ring

lemma card_cubic_fixed_content_le (K : ℕ → ℕ) (hK : prime_set_card_bound K) (n a g : ℕ) (ha : 1 ≤ a) (hg : g ∣ a)
    (m : ℤ) (S : Finset (Fin 3 → ℤ))
    (hS : ∀ y ∈ S, (∀ i, 3 * |y i| ≤ a) ∧ integer_polynomial_value_1 a (y 0) (y 1) (y 2) = m ∧ exists_scalar_mul_primitive a y = g) :
    (S.card : ℝ) ≤ K n * (a : ℝ) ^ (1 / (n + 1) : ℝ) := by
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hg ha
  have h_ne_zero_105 : (g : ℤ) ≠ 0 := by exact_mod_cast hg0.ne'
  set s := a / g with hs
  have is_unit_of_invertible_change : (a : ℤ) = g * s := by rw [hs]; exact_mod_cast (Nat.mul_div_cancel' hg).symm
  have hs1 : 1 ≤ s := Nat.div_pos (Nat.le_of_dvd ha hg) hg0
  have hinj : Set.InjOn (fun y : Fin 3 → ℤ => fun i => y i / g) S := by
    intro y hy y' hy' h
    funext i
    have e := congrFun h i
    simp only at e
    obtain ⟨_, _, hc⟩ := hS y hy
    obtain ⟨_, _, hc'⟩ := hS y' hy'
    have d := (common_factor_dvd_coordinates a y).2 i
    have d' := (common_factor_dvd_coordinates a y').2 i
    rw [hc] at d
    rw [hc'] at d'
    rw [← Int.ediv_mul_cancel d, ← Int.ediv_mul_cancel d', e]
  have key := hK n s hs1 (m / (g : ℤ) ^ 3) (S.image fun y i => y i / g) (by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨height_bound_scaled_monomial, hm, hc⟩ := hS y hy
    have hd := (common_factor_dvd_coordinates a y).2
    rw [hc] at hd
    have hy' : ∀ i, y i = g * (y i / g) := fun i => (Int.mul_ediv_cancel' (hd i)).symm
    refine ⟨fun i => ?_, ?_, ?_⟩
    · have h1 := height_bound_scaled_monomial i
      rw [hy' i, is_unit_of_invertible_change, abs_mul, abs_of_pos (by exact_mod_cast hg0 : (0 : ℤ) < g)] at h1
      have : (g : ℤ) * (3 * |y i / g|) ≤ g * s := by linarith
      exact le_of_mul_le_mul_left this (by exact_mod_cast hg0)
    · rw [← hm, is_unit_of_invertible_change, hy' 0, hy' 1, hy' 2, cubic_form_mul, Int.mul_ediv_cancel_left _ (pow_ne_zero 3 h_ne_zero_105)]
    · intro p hp ⟨hps, hpy⟩
      have hmul : (g : ℤ) * p ∣ (exists_scalar_mul_primitive a y : ℤ) := by
        refine dvd_content_of_dvd_coords ?_ fun i => ?_
        · rw [is_unit_of_invertible_change]; exact mul_dvd_mul_left _ hps
        · rw [hy' i]; exact mul_dvd_mul_left _ (hpy i)
      rw [hc] at hmul
      have h1 : (g : ℤ) * p ∣ g * 1 := by simpa using hmul
      have h2 : (p : ℤ) ∣ 1 := (mul_dvd_mul_iff_left h_ne_zero_105).mp h1
      have : p ∣ 1 := by exact_mod_cast h2
      exact hp.one_lt.ne' (Nat.dvd_one.mp this))
  rw [Finset.card_image_of_injOn hinj] at key
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.div_le_self a g) (by positivity)

lemma card_cubic_le_divisors (K : ℕ → ℕ) (hK : prime_set_card_bound K) (n a : ℕ) (ha : 1 ≤ a) (m : ℤ)
    (S : Finset (Fin 3 → ℤ)) (hS : ∀ y ∈ S, (∀ i, 3 * |y i| ≤ a) ∧ integer_polynomial_value_1 a (y 0) (y 1) (y 2) = m) :
    (S.card : ℝ) ≤ a.divisors.card * (K n * (a : ℝ) ^ (1 / (n + 1) : ℝ)) := by
  have hmaps : ∀ y ∈ S, exists_scalar_mul_primitive a y ∈ a.divisors := by
    intro y _
    refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
    exact_mod_cast (common_factor_dvd_coordinates a y).1
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun g hg => ?_
  refine card_cubic_fixed_content_le K hK n a g ha (Nat.dvd_of_mem_divisors hg) m _ fun y hy => ?_
  obtain ⟨hyS, hyg⟩ := Finset.mem_filter.mp hy
  exact ⟨(hS y hyS).1, (hS y hyS).2, hyg⟩

def exists_embedding_tensor_retraction (x : Fin 4 → ℤ) : Fin 3 → ℤ :=
  ![x 0 + x 1 - x 2 - x 3, x 0 - x 1 + x 2 - x 3, x 0 - x 1 - x 2 + x 3]

lemma projection_inj_on_fixed_sum (a : ℤ) (T : Finset (Fin 4 → ℤ)) (hT : ∀ x ∈ T, ∑ i, x i = a) : Set.InjOn exists_embedding_tensor_retraction T := by
  intro x hx x' hx' h
  have s := hT x hx
  have s' := hT x' hx'
  simp only [Fin.sum_univ_four] at s s'
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  simp [exists_embedding_tensor_retraction] at e0 e1 e2
  funext i
  fin_cases i <;> simp <;> linarith

lemma rpow_le_eight_mul (a N : ℕ) (n : ℕ) (haN : a ≤ 8 * N) :
    (a : ℝ) ^ (1 / (n + 1) : ℝ) ≤ 8 * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
  have he : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
  have he1 : (1 / (n + 1) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc (a : ℝ) ^ (1 / (n + 1) : ℝ) ≤ ((8 : ℝ) * N) ^ (1 / (n + 1) : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast haN) he
    _ = (8 : ℝ) ^ (1 / (n + 1) : ℝ) * (N : ℝ) ^ (1 / (n + 1) : ℝ) :=
        Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
    _ ≤ 8 * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (8 : ℝ) ^ (1 / (n + 1) : ℝ) ≤ (8 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
          _ = 8 := Real.rpow_one 8

end measure_bound_of_prime_card_bound

open measure_bound_of_prime_card_bound in
theorem finite_prime_set_of_coordinates (hD : w_arith.PolynomialMeasure_10.is_dedekind_bound) (hC : affine_ratio_cover_point_coordinates) :
    measure_bound_of_prime_card_bound := by
  intro K hK n N hN a b T hT
  have hrhs : (0 : ℝ) ≤ ((8 * iteration_bound n * K (2 * n + 1) : ℕ) : ℝ) * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
    positivity
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simpa using hrhs
  have h_loc_14752 : ∀ x ∈ T, ∀ i, x i ∈ Finset.Icc (N : ℤ) (2 * N) := fun x hx i =>
    Finset.mem_Icc.mpr ((hT x hx).1 i)
  have hN1 : (1 : ℤ) ≤ N := by exact_mod_cast hN
  have ha4 : 4 * (N : ℤ) ≤ a ∧ a ≤ 8 * N := by
    obtain ⟨hb₀, hs₀, -⟩ := hT x₀ hx₀
    rw [← hs₀]
    simp only [Fin.sum_univ_four]
    obtain ⟨analytic_at_of_local_condition, u0⟩ := hb₀ 0
    obtain ⟨l1, u1⟩ := hb₀ 1
    obtain ⟨exists_square_decomposition_of_quartic, mem_subfield_of_algebraic_sequence⟩ := hb₀ 2
    obtain ⟨exi_119, triple_sub_one_mul_eq_zero⟩ := hb₀ 3
    constructor <;> linarith
  lift a to ℕ using (by linarith)
  have harnack_imaginary_part : 1 ≤ a := by
    have : (1 : ℤ) ≤ a := by linarith
    exact_mod_cast this
  have haN : a ≤ 8 * N := by exact_mod_cast ha4.2
  have hS : ∀ y ∈ T.image exists_embedding_tensor_retraction, (∀ i, 3 * |y i| ≤ (a : ℤ)) ∧
      integer_polynomial_value_1 a (y 0) (y 1) (y 2) = integer_polynomial_value_1 a (exists_embedding_tensor_retraction x₀ 0) (exists_embedding_tensor_retraction x₀ 1) (exists_embedding_tensor_retraction x₀ 2) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h0, h1, h2, h3⟩ := hC N x (h_loc_14752 x hx)
    obtain ⟨-, -, -, h_arg_10635⟩ := hC N x₀ (h_loc_14752 x₀ hx₀)
    simp only [(hT x hx).2.1, (hT x hx).2.2] at h0 h1 h2 h3
    simp only [(hT x₀ hx₀).2.1, (hT x₀ hx₀).2.2] at h_arg_10635
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · simpa [exists_embedding_tensor_retraction] using h0
      · simpa [exists_embedding_tensor_retraction] using h1
      · simpa [exists_embedding_tensor_retraction] using h2
    · have e : 3 * integer_polynomial_value_1 a (exists_embedding_tensor_retraction x 0) (exists_embedding_tensor_retraction x 1) (exists_embedding_tensor_retraction x 2) =
          3 * integer_polynomial_value_1 a (exists_embedding_tensor_retraction x₀ 0) (exists_embedding_tensor_retraction x₀ 1) (exists_embedding_tensor_retraction x₀ 2) := by
        simp only [integer_polynomial_value_1, exists_embedding_tensor_retraction, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        linear_combination h3 - h_arg_10635
      exact mul_left_cancel₀ three_ne_zero e
  have hcard := card_cubic_le_divisors K hK (2 * n + 1) a harnack_imaginary_part _ (T.image exists_embedding_tensor_retraction) hS
  rw [Finset.card_image_of_injOn (projection_inj_on_fixed_sum a T fun x hx => (hT x hx).2.1)] at hcard
  have he : (1 / (((2 * n + 1 : ℕ) : ℝ) + 1) : ℝ) = 1 / (2 * n + 2) := by push_cast; ring
  rw [he] at hcard
  have h_lt_942 : (0 : ℝ) < a := Nat.cast_pos.mpr harnack_imaginary_part
  have ten_101 : (a : ℝ) ^ (1 / (2 * n + 2) : ℝ) * (a : ℝ) ^ (1 / (2 * n + 2) : ℝ) =
      (a : ℝ) ^ (1 / (n + 1) : ℝ) := by
    rw [← Real.rpow_add h_lt_942]
    congr 1
    field_simp
    ring
  calc (T.card : ℝ) ≤ a.divisors.card * (K (2 * n + 1) * (a : ℝ) ^ (1 / (2 * n + 2) : ℝ)) := hcard
    _ ≤ (iteration_bound n * (a : ℝ) ^ (1 / (2 * n + 2) : ℝ)) * (K (2 * n + 1) * (a : ℝ) ^ (1 / (2 * n + 2) : ℝ)) :=
        mul_le_mul_of_nonneg_right (hD n a harnack_imaginary_part) (by positivity)
    _ = iteration_bound n * K (2 * n + 1) * (a : ℝ) ^ (1 / (n + 1) : ℝ) := by rw [← ten_101]; ring
    _ ≤ iteration_bound n * K (2 * n + 1) * (8 * (N : ℝ) ^ (1 / (n + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left (rpow_le_eight_mul a N n haN) (by positivity)
    _ = ((8 * iteration_bound n * K (2 * n + 1) : ℕ) : ℝ) * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by push_cast; ring

end w_arith.PolynomialMeasure_10.PrimeAverages_1
