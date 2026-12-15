import P.AdaptedFamilyMono_M89320
import P.TotalDegreeXLeOne_M83430

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open w_arith Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open Fintype (card)

private theorem add_le_pow_max_succ {y i j x z : ℕ} (hy : 2 ≤ y) (hx : x ≤ y ^ i) (hz : z ≤ y ^ j) :
    x + z ≤ y ^ (max i j + 1) := by
  have h1 : y ^ i ≤ y ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left i j)
  have h2 : y ^ j ≤ y ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right i j)
  calc x + z ≤ y ^ max i j * 2 := by omega
    _ ≤ y ^ max i j * y := Nat.mul_le_mul_left _ hy
    _ = y ^ (max i j + 1) := (pow_succ y _).symm

private theorem le_pow_of_le_eight_mul_pow {y x K : ℕ} (hy : 2 ≤ y) (N : ℕ) (hK : N + 3 ≤ K)
    (hx : x ≤ 8 * y ^ N) : x ≤ y ^ K := by
  have h : 2 ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left hy 3
  calc x ≤ y ^ N * 2 ^ 3 := by omega
    _ ≤ y ^ N * y ^ 3 := Nat.mul_le_mul_left _ h
    _ = y ^ (N + 3) := (pow_add y N 3).symm
    _ ≤ y ^ K := Nat.pow_le_pow_right (by omega) hK

private theorem mul_le_pow_add_1 {y i j x z : ℕ} (hx : x ≤ y ^ i) (hz : z ≤ y ^ j) :
    x * z ≤ y ^ (i + j) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hz

private theorem pow_le_pow_mul {y i x : ℕ} (hx : x ≤ y ^ i) (c : ℕ) : x ^ c ≤ y ^ (i * c) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx c

private theorem elementary_power_bounds {y : ℕ} (hy : 2 ≤ y) (x : ℕ) : x ≤ y ^ x :=
  (Nat.lt_pow_self (by omega)).le

private theorem le_pow_of_le_pow_of_le_1 {y i j x : ℕ} (hy : 1 ≤ y) (hx : x ≤ y ^ i) (h : i ≤ j) :
    x ≤ y ^ j :=
  hx.trans (Nat.pow_le_pow_right hy h)

private theorem factorial_le_pow_sq {y : ℕ} (hy : 2 ≤ y) (m : ℕ) : m.factorial ≤ y ^ (m * m) :=
  (Nat.factorial_le_pow m).trans ((Nat.pow_le_pow_left (elementary_power_bounds hy m) m).trans_eq
    (pow_mul y m m).symm)

private theorem le_majorant_of_le_pow_1 {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) {Z x c : ℕ}
    (hx : x ≤ (Z + 2) ^ c) (hc : c ≤ (a + 10) ^ 2) : x ≤ G Z :=
  hx.trans ((Nat.pow_le_pow_left (by omega) c).trans
    ((Nat.pow_le_pow_right (by omega) hc).trans (hG.2 Z)))

private theorem majorant_lower_bounds {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (x : ℕ) : x < G x :=
  le_majorant_of_le_pow_1 hG (x := x + 1) (c := 1) (by rw [pow_one]; omega) (Nat.one_le_pow _ _ (by omega))

set_option maxHeartbeats 400000 in
private theorem uni_113 {a z d k b a' κ E m PeriodGrowthBounds c₀ N₂ Gg PolynomialMatrixConditions PolynomialIndependence_7 W₀ ModularBranchData T A S₀ M : ℕ}
    (hz : 100 ≤ z) (hd : d ≤ z) (hk : k ≤ z) (hb : b ≤ z) (ha' : a' ≤ z) (hκ : κ ≤ z) (hE : E ≤ z)
    (hm : m ≤ z) (h_le_1542 : PeriodGrowthBounds ≤ z) (hc₀ : c₀ ≤ z) (hN₂ : N₂ ≤ z) (h_le_422 : Gg ≤ z) (h_loc_7876 : PolynomialMatrixConditions ≤ z)
    (hGX : PolynomialIndependence_7 ≤ z) (h_loc_19809 : W₀ = κ * k + PeriodGrowthBounds + 2) (h_mem_1963 : ModularBranchData = Gg * (k + 1) + 2 * d)
    (hT : T = k + b * k + (d + 1 + E) * ModularBranchData + 2 * W₀) (hA : A = c₀ * T + 1 + a' * W₀ + d * a' * W₀)
    (h_loc_5334 : S₀ = 4 * d * A * (4 * W₀ * d + 1) ^ a)
    (hM : M = (S₀ + d + 2) * PolynomialMatrixConditions + (k + 2 + T) + (S₀ + d + 2) + N₂ +
      (k + d * (2 * ModularBranchData + W₀ + m * W₀ + 1) + m * m)) :
    4 + 1 + (PeriodGrowthBounds + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1 + (M + 3) * PolynomialIndependence_7) + 3 ≤
      (z + 2) ^ (32 + 10 * a) := by
  have hy : 2 ≤ z + 2 := by omega
  have hy1 : 1 ≤ z + 2 := by omega
  have aeval_rational_section : ∀ x, x ≤ z + 2 → x ≤ (z + 2) ^ 1 := fun x h => by rw [pow_one]; exact h
  have up : ∀ {x i : ℕ}, x ≤ (z + 2) ^ i → ∀ j, i ≤ j → x ≤ (z + 2) ^ j :=
    fun h j hij => le_pow_of_le_pow_of_le_1 hy1 h hij
  have h_lt_573 := aeval_rational_section d (by omega)
  have h_loc_22265 := aeval_rational_section k (by omega)
  have h_loc_14029 := aeval_rational_section (k + 1) (by omega)
  have hbz := aeval_rational_section b (by omega)
  have h_loc_19395 := aeval_rational_section a' (by omega)
  have h_loc_18840 := aeval_rational_section κ (by omega)
  have h_loc_2030 := aeval_rational_section E (by omega)
  have h_le_8158 := aeval_rational_section m (by omega)
  have h_loc_13822 := aeval_rational_section PeriodGrowthBounds (by omega)
  have h_loc_17907 := aeval_rational_section c₀ (by omega)
  have h_loc_25007 := aeval_rational_section N₂ (by omega)
  have h_loc_22167 := aeval_rational_section Gg (by omega)
  have h_loc_21092 := aeval_rational_section PolynomialMatrixConditions (by omega)
  have h_loc_14228 := aeval_rational_section PolynomialIndependence_7 (by omega)
  have h_loc_8089 := aeval_rational_section 2 (by omega)
  have h_loc_13496 := aeval_rational_section 4 (by omega)
  have h_loc_17538 := aeval_rational_section 8 (by omega)
  have h_loc_5124 := aeval_rational_section 1 (by omega)
  have hW : W₀ ≤ (z + 2) ^ 5 := by
    have h1 := up (mul_le_pow_add_1 h_loc_18840 h_loc_22265) 2 (by norm_num)
    have h2 := up h_loc_13822 2 (by norm_num)
    have h3 := up h_loc_8089 2 (by norm_num)
    exact le_pow_of_le_eight_mul_pow hy 2 (by omega) (by rw [h_loc_19809]; linarith)
  have hP : ModularBranchData ≤ (z + 2) ^ 5 := by
    have h1 := up (mul_le_pow_add_1 h_loc_22167 h_loc_14029) 2 (by norm_num)
    have h2 := up (mul_le_pow_add_1 h_loc_8089 h_lt_573) 2 (by norm_num)
    exact le_pow_of_le_eight_mul_pow hy 2 (by omega) (by rw [h_mem_1963]; linarith)
  have hD1 : d + 1 + E ≤ (z + 2) ^ 4 := le_pow_of_le_eight_mul_pow hy 1 (by omega) (by linarith)
  have h_loc_10516 : T ≤ (z + 2) ^ 12 := by
    have h1 := up h_loc_22265 9 (by norm_num)
    have h2 := up (mul_le_pow_add_1 hbz h_loc_22265) 9 (by norm_num)
    have h3 := up (mul_le_pow_add_1 hD1 hP) 9 (by norm_num)
    have h4 := up (mul_le_pow_add_1 h_loc_8089 hW) 9 (by norm_num)
    exact le_pow_of_le_eight_mul_pow hy 9 (by omega) (by rw [hT]; linarith)
  have h_loc_18478 : A ≤ (z + 2) ^ 16 := by
    have h1 := up (mul_le_pow_add_1 h_loc_17907 h_loc_10516) 13 (by norm_num)
    have h2 := up h_loc_5124 13 (by norm_num)
    have h3 := up (mul_le_pow_add_1 h_loc_19395 hW) 13 (by norm_num)
    have h4 := up (mul_le_pow_add_1 (mul_le_pow_add_1 h_lt_573 h_loc_19395) hW) 13 (by norm_num)
    exact le_pow_of_le_eight_mul_pow hy 13 (by omega) (by rw [hA]; linarith)
  have hV : 4 * W₀ * d + 1 ≤ (z + 2) ^ 10 := by
    have h1 := up (mul_le_pow_add_1 (mul_le_pow_add_1 h_loc_13496 hW) h_lt_573) 7 (by norm_num)
    have h2 := up h_loc_5124 7 (by norm_num)
    exact le_pow_of_le_eight_mul_pow hy 7 (by omega) (by linarith)
  have h_le_1997 : S₀ ≤ (z + 2) ^ (18 + 10 * a) := by
    rw [h_loc_5334]
    exact up (mul_le_pow_add_1 (mul_le_pow_add_1 (mul_le_pow_add_1 h_loc_13496 h_lt_573) h_loc_18478) (pow_le_pow_mul hV a))
      _ (by omega)
  have h_le_8070 : S₀ + d + 2 ≤ (z + 2) ^ (21 + 10 * a) := by
    have h2 := up h_lt_573 (18 + 10 * a) (by omega)
    have h3 := up h_loc_8089 (18 + 10 * a) (by omega)
    exact le_pow_of_le_eight_mul_pow hy (18 + 10 * a) (by omega) (by linarith)
  have h_le_8358 : k + 2 + T ≤ (z + 2) ^ 15 := by
    have h1 := up h_loc_22265 12 (by norm_num)
    have h2 := up h_loc_8089 12 (by norm_num)
    exact le_pow_of_le_eight_mul_pow hy 12 (by omega) (by linarith)
  have h_le_5925 : k + d * (2 * ModularBranchData + W₀ + m * W₀ + 1) + m * m ≤ (z + 2) ^ 16 := by
    have combine_arithmetic_bounds : 2 * ModularBranchData + W₀ + m * W₀ + 1 ≤ (z + 2) ^ 9 := by
      have h1 := up (mul_le_pow_add_1 h_loc_8089 hP) 6 (by norm_num)
      have h2 := up hW 6 (by norm_num)
      have h3 := up (mul_le_pow_add_1 h_le_8158 hW) 6 (by norm_num)
      have h4 := up h_loc_5124 6 (by norm_num)
      exact le_pow_of_le_eight_mul_pow hy 6 (by omega) (by linarith)
    have h1 := up (mul_le_pow_add_1 h_lt_573 combine_arithmetic_bounds) 13 (by norm_num)
    have h2 := up h_loc_22265 13 (by norm_num)
    have h3 := up (mul_le_pow_add_1 h_le_8158 h_le_8158) 13 (by norm_num)
    exact le_pow_of_le_eight_mul_pow hy 13 (by omega) (by linarith)
  have h_loc_5860 : M ≤ (z + 2) ^ (25 + 10 * a) := by
    have h1 := up (mul_le_pow_add_1 h_le_8070 h_loc_21092) (22 + 10 * a) (by omega)
    have h2 := up h_le_8358 (22 + 10 * a) (by omega)
    have h3 := up h_le_8070 (22 + 10 * a) (by omega)
    have h4 := up h_loc_25007 (22 + 10 * a) (by omega)
    have h5 := up h_le_5925 (22 + 10 * a) (by omega)
    exact le_pow_of_le_eight_mul_pow hy (22 + 10 * a) (by omega) (by rw [hM]; linarith)
  have hM3 : M + 3 ≤ (z + 2) ^ (28 + 10 * a) := by
    have h1 := up (aeval_rational_section 3 (by omega)) (25 + 10 * a) (by omega)
    exact le_pow_of_le_eight_mul_pow hy (25 + 10 * a) (by omega) (by linarith)
  have h1 := up (mul_le_pow_add_1 hM3 h_loc_14228) (29 + 10 * a) (by omega)
  have h2 := up h_loc_13496 (29 + 10 * a) (by omega)
  have h3 := up h_loc_5124 (29 + 10 * a) (by omega)
  have h4 := up (aeval_rational_section (PeriodGrowthBounds + 1) (by omega)) (29 + 10 * a) (by omega)
  have h5 := up (mul_le_pow_add_1 (mul_le_pow_add_1 h_loc_17538 h_loc_2030) (pow_le_pow_mul h_lt_573 2))
    (29 + 10 * a) (by omega)
  have abv_100 := up (aeval_rational_section (N₂ + 1) (by omega)) (29 + 10 * a) (by omega)
  have h7 := up (aeval_rational_section 3 (by omega)) (29 + 10 * a) (by omega)
  exact le_pow_of_le_eight_mul_pow hy (29 + 10 * a) (by omega) (by linarith)

set_option maxHeartbeats 1000000 in
theorem coefficient_condition_of_siegel_step : number_field_polynomial_complexity_condition := by
  intro a G G' exists_square_parameter_configuration h_le_7551 wide algebra short bound γ α β σ _ _ _ _ den num e u n k d b a' κ E g Q
    r₁ h_loc_6959 hn hsize hden hnum hr₁
  classical
  have hF : is_monotone_majorant a G := exists_square_parameter_configuration.1
  have hlt : ∀ x, x < G x := majorant_lower_bounds hF
  have hmono : Monotone G := hF.1
  have hg1 : 1 ≤ g := by omega
  set r : ℝ := min r₁ 1 with h_arg_1849
  have h_ne_zero_368 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hr : 1 ≤ ((Q + 1 : ℕ) : ℝ) * r := by
    push_cast
    rcases min_cases r₁ 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h_arg_1849, h] <;> linarith
  have hr1 : r ≤ 1 := min_le_right _ _
  have hr0 : 0 < r := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (Q + 1) : (0 : ℝ) ≤ ((Q + 1 : ℕ) : ℝ))
    linarith
  let _ : Fintype (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ) :=
    @Fintype.ofFinite _ (Finsupp.finite_of_degree_eq κ).to_subtype
  set m : ℕ := Fintype.card (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ) with hm
  have h_le_4818 : m ≤ (κ + 1) ^ Fintype.card σ := ArithmeticPolynomials.IntegralPolynomialModels.card_fixed_degree_le σ κ
  set c₀ := (algebra d g n k b a' κ E hn).choose with hc₀
  have h_le_5016 : c₀ ≤ G (d + g + n + k + b + a' + κ + E) :=
    (algebra d g n k b a' κ E hn).choose_spec.1
  set PeriodGrowthBounds : ℕ := G (d + m) with h_le_1542
  have h_le_5179 : (short d (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ)).choose ≤ PeriodGrowthBounds :=
    (short d (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ)).choose_spec.1
  set N₂ : ℕ := G (g + 1) with hN₂
  set W₀ : ℕ := κ * k + PeriodGrowthBounds + 2 with h_loc_19809
  set ModularBranchData : ℕ := G g * (k + 1) + 2 * d with h_mem_1963
  set T : ℕ := k + b * k + (d + 1 + E) * ModularBranchData + 2 * W₀ with hT
  set A : ℕ := c₀ * T + 1 + a' * W₀ + d * a' * W₀ with hA
  set Γ : ℕ → ℕ := fun j => 4 * A * (Q + 1) * (4 * W₀ * d * (Q + 1) + 1) ^ j with hΓ
  have h_loc_23877 : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j :=
    ArithmeticPolynomials.IntegralPolynomialModels.geometric_sum_le_quarter_term A W₀ d (Q + 1) hr
  set h_loc_3423 : ℕ := ∑ j ∈ Finset.range d, Γ j with h_le_292
  set K₁ : ℕ := k + d * (2 * ModularBranchData + W₀ + m * W₀ + m.factorial) with hK₁
  set k₀ : ℕ := G (d + g + n + k + b + a' + κ + E + h_loc_3423) with hk₀
  set k' : ℕ := k₀ + k + 2 + T + h_loc_3423 + N₂ + K₁ with hk'
  have h_lt_883 : 0 < k' := by omega
  set ρ' := (wide d (height_bound_with_error.is_adapted_family.polynomial_relation_index α β (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ))
    (β ⊕ Bool ⊕ (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ) ×
        (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ)) n (d + 1) k' hn h_lt_883).choose with h_loc_17569
  have h_loc_21368 := (wide d (height_bound_with_error.is_adapted_family.polynomial_relation_index α β (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ
      κ))
    (β ⊕ Bool ⊕ (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ) ×
        (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ)) n (d + 1) k' hn h_lt_883).choose_spec.1
  set X : ℕ := d + Fintype.card (height_bound_with_error.is_adapted_family.polynomial_relation_index α β
      (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ)) +
    Fintype.card (β ⊕ Bool ⊕ (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ) ×
        (ArithmeticPolynomials.IntegralPolynomialModels.indexed_polynomial_ring σ κ)) + n +
    (d + 1) with hX
  set R : ℕ := 4 * (Q + 1) * (PeriodGrowthBounds + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * (k' + 2) ^ G X with hR
  have h_loc_22470 : R ≤ (Q + 2) ^ G' g := by
    have hsq : 20 * a + 100 ≤ (a + 10) ^ 2 := by nlinarith only [Nat.zero_le (a * a)]
    have h_le_5883 : ∀ c, c ≤ 20 * a + 100 → c ≤ (a + 10) ^ 2 := fun c hc => hc.trans hsq
    have hda : d ≤ a := by omega
    have h_loc_16077 : Fintype.card σ ≤ a := by omega
    have hei_103 : g ≤ G g := (hlt g).le
    have h12 : G g ≤ G (G g) := (hlt _).le
    have h23 : G (G g) ≤ G (G (G g)) := (hlt _).le
    have exists_homogeneous_specialization : m ≤ (g + 2) ^ a := h_le_4818.trans ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) h_loc_16077))
    have hm1 : m ≤ G g := le_majorant_of_le_pow_1 hF exists_homogeneous_specialization (h_le_5883 _ (by omega))
    have hdm : d + m ≤ G g :=
      le_majorant_of_le_pow_1 hF (add_le_pow_max_succ (by omega) (hda.trans (elementary_power_bounds (by omega) a)) exists_homogeneous_specialization)
        (h_le_5883 _ (by omega))
    have hy0 : d + g + n + k + b + a' + κ + E ≤ G g :=
      le_majorant_of_le_pow_1 hF (c := 2) (by nlinarith only [hsize, Nat.zero_le (g * g)]) (h_le_5883 _ (by omega))
    have h_le_4568 : PeriodGrowthBounds ≤ G (G g) := hmono hdm
    have h_le_6655 : c₀ ≤ G (G g) := h_le_5016.trans (hmono hy0)
    have h_loc_7876 : G (d + g + n + k + b + a' + κ + E) ≤ G (G g) := hmono hy0
    have h_le_6957 : N₂ ≤ G (G g) :=
      hmono (le_majorant_of_le_pow_1 hF (c := 1) (by rw [pow_one]; omega) (h_le_5883 _ (by omega)))
    have hX2 : X ≤ G (G g) := by
      refine le_majorant_of_le_pow_1 hF (Z := G g) (c := 3) ?_ (h_le_5883 _ (by omega))
      rw [hX]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ← hm]
      have hmm := Nat.mul_le_mul hm1 hm1
      have hca : Fintype.card α ≤ G g := by omega
      have hcb : Fintype.card β ≤ G g := by omega
      have con_105 : d ≤ G g := by omega
      have hng : n ≤ G g := by omega
      nlinarith only [hmm, hm1, hca, hcb, con_105, hng]
    have hGX : G X ≤ G (G (G g)) := hmono hX2
    set z := G (G (G g)) with hz
    have h_le_6197 : 100 ≤ z := le_majorant_of_le_pow_1 hF (Z := G (G g)) (c := 7)
      (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ G (G g) + 2) 7))
      (h_le_5883 _ (by omega))
    obtain ⟨S₀, h_loc_5334⟩ : ∃ S, S = 4 * d * A * (4 * W₀ * d + 1) ^ a := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = (S₀ + d + 2) * G (d + g + n + k + b + a' + κ + E) + (k + 2 + T) +
        (S₀ + d + 2) + N₂ + (k + d * (2 * ModularBranchData + W₀ + m * W₀ + 1) + m * m) := ⟨_, rfl⟩
    obtain ⟨e₃, h_le_5059⟩ : ∃ e, e = 4 + 1 + (PeriodGrowthBounds + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1 + (M + 3) * G X) :=
      ⟨_, rfl⟩
    have h_le_3107 : e₃ + 3 ≤ (z + 2) ^ (32 + 10 * a) := by
      rw [h_le_5059]
      exact uni_113 h_le_6197 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGX h_loc_19809 h_mem_1963 hT hA h_loc_5334 hM
    have exists_strip_exp_power : G z ≤ G' g :=
      (Function.monotone_iterate_of_id_le (fun x => (hlt x).le) (by norm_num : 4 ≤ 9) g).trans
        (exists_square_parameter_configuration.2 g)
    have hfin : e₃ + 3 ≤ G' g := (le_majorant_of_le_pow_1 hF h_le_3107 (h_le_5883 _ (by omega))).trans exists_strip_exp_power
    have hB : 2 ≤ Q + 2 := by omega
    have hB1 : 1 ≤ Q + 2 := by omega
    have h_loc_7348 : Q + 1 ≤ (Q + 2) ^ 1 := by rw [pow_one]; omega
    have h_le_292 : h_loc_3423 ≤ S₀ * (Q + 1) ^ (d + 1) := by
      have h_le_3363 : ∀ j < d, Γ j ≤ 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) := by
        intro j hj
        have hx : 4 * W₀ * d * (Q + 1) + 1 ≤ (4 * W₀ * d + 1) * (Q + 1) := by
          rw [add_mul, one_mul]
          exact Nat.add_le_add_left (by omega) _
        have h1 : (4 * W₀ * d * (Q + 1) + 1) ^ j ≤ ((4 * W₀ * d + 1) * (Q + 1)) ^ d :=
          (Nat.pow_le_pow_left hx j).trans (Nat.pow_le_pow_right (by positivity) hj.le)
        have h2 : ((4 * W₀ * d + 1) * (Q + 1)) ^ d ≤ (4 * W₀ * d + 1) ^ a * (Q + 1) ^ d := by
          rw [mul_pow]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hda)
        calc Γ j = 4 * A * (Q + 1) * (4 * W₀ * d * (Q + 1) + 1) ^ j := rfl
          _ ≤ 4 * A * (Q + 1) * ((4 * W₀ * d + 1) ^ a * (Q + 1) ^ d) :=
            Nat.mul_le_mul_left _ (h1.trans h2)
          _ = 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) := by ring
      calc h_loc_3423 ≤ ∑ j ∈ Finset.range d, 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) :=
            Finset.sum_le_sum fun j hj => h_le_3363 j (Finset.mem_range.mp hj)
        _ = S₀ * (Q + 1) ^ (d + 1) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, h_loc_5334]
            ring
    have he₁ : h_loc_3423 + 2 ≤ (Q + 2) ^ (S₀ + d + 2) := by
      have h1 := h_le_292.trans (mul_le_pow_add_1 (elementary_power_bounds hB S₀) (pow_le_pow_mul h_loc_7348 (d + 1)))
      have h2 : 2 ≤ (Q + 2) ^ 1 := by rw [pow_one]; omega
      exact le_pow_of_le_pow_of_le_1 hB1 (add_le_pow_max_succ hB h1 h2) (by omega)
    have hk₀ : k₀ ≤ (Q + 2) ^ ((S₀ + d + 2) * G (d + g + n + k + b + a' + κ + E)) := by
      rw [pow_mul]
      exact (h_le_7551 (d + g + n + k + b + a' + κ + E) h_loc_3423).trans (Nat.pow_le_pow_left he₁ _)
    have hK : K₁ ≤ (Q + 2) ^ (k + d * (2 * ModularBranchData + W₀ + m * W₀ + 1) + m * m) := by
      have hf : 1 ≤ m.factorial := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h1 : K₁ ≤ (k + d * (2 * ModularBranchData + W₀ + m * W₀ + 1)) * m.factorial := by
        have h2 := Nat.mul_le_mul_left k hf
        have h3 := Nat.mul_le_mul_left (d * (2 * ModularBranchData + W₀ + m * W₀)) hf
        rw [hK₁]
        nlinarith only [h2, h3]
      exact h1.trans (mul_le_pow_add_1 (elementary_power_bounds hB _) (factorial_le_pow_sq hB m))
    have h_le_2839 : k' + 2 ≤ (Q + 2) ^ (M + 3) := by
      have hM2 : S₀ + d + 2 ≤ M := by rw [hM]; omega
      have h1 := le_pow_of_le_pow_of_le_1 (j := M) hB1 hk₀ (by rw [hM]; omega)
      have h2 := le_pow_of_le_pow_of_le_1 (j := M) hB1 (elementary_power_bounds hB (k + 2 + T)) (by rw [hM]; omega)
      have h3 := le_pow_of_le_pow_of_le_1 hB1 he₁ hM2
      have h4 := le_pow_of_le_pow_of_le_1 (j := M) hB1 (elementary_power_bounds hB N₂) (by rw [hM]; omega)
      have h5 := le_pow_of_le_pow_of_le_1 (j := M) hB1 hK (by rw [hM]; omega)
      have abv_100 := le_pow_of_le_pow_of_le_1 (j := M) hB1 (show 2 ≤ (Q + 2) ^ 1 by rw [pow_one]; omega) (by omega)
      exact le_pow_of_le_eight_mul_pow hB M le_rfl (by rw [hk']; linarith only [h1, h2, h3, h4, h5, abv_100])
    have h_loc_13832 : R ≤ (Q + 2) ^ (e₃ + 3) := by
      have h1 := le_pow_of_le_pow_of_le_1 (j := e₃) hB1 (mul_le_pow_add_1 (mul_le_pow_add_1 (elementary_power_bounds hB 4) h_loc_7348)
        (elementary_power_bounds hB (PeriodGrowthBounds + 1))) (by rw [h_le_5059]; omega)
      have h2 := le_pow_of_le_pow_of_le_1 (j := e₃) hB1 (elementary_power_bounds hB (8 * E * d ^ 2 + 1))
        (by rw [h_le_5059]; omega)
      have h3 := le_pow_of_le_pow_of_le_1 (j := e₃) hB1 (mul_le_pow_add_1 (elementary_power_bounds hB (N₂ + 1))
        (pow_le_pow_mul h_le_2839 (G X))) (by rw [h_le_5059]; omega)
      exact le_pow_of_le_eight_mul_pow hB e₃ le_rfl ((Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans
        (by linarith only [Nat.zero_le ((Q + 2) ^ e₃)]))
    exact h_loc_13832.trans (Nat.pow_le_pow_right hB1 hfin)
  have h_lt_809 : 0 < R := by rw [hR]; positivity
  have h_lt_205 : (0 : ℝ) < R := Nat.cast_pos.mpr h_lt_809
  have h_loc_4634 : (R : ℝ) = 4 * (Q + 1) * (PeriodGrowthBounds + 1) + (8 * E * d ^ 2 + 1) +
      (N₂ + 1) * ((k' : ℝ) + 2) ^ G X := by
    rw [hR]
    push_cast
    ring
  have h_loc_17627 : (0 : ℝ) ≤ (k' : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) k'; linarith
  have h_lt_1294 : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le h_loc_21368) (pow_nonneg h_loc_17627 _)
  set ρ : ℝ := 1 / R with hρ
  have h_lt_505 : 0 < ρ := by rw [hρ]; exact one_div_pos.mpr h_lt_205
  have hR₁ : (0 : ℝ) ≤ 4 * (Q + 1) * (PeriodGrowthBounds + 1) := by positivity
  have hR₂ : (0 : ℝ) ≤ 8 * E * d ^ 2 := by positivity
  have h_loc_19996 : (0 : ℝ) ≤ (N₂ + 1) * ((k' : ℝ) + 2) ^ G X :=
    mul_nonneg (by have := Nat.cast_nonneg (α := ℝ) N₂; linarith) (pow_nonneg h_loc_17627 _)
  have h_le_5827 : ρ ≤ 1 := by
    rw [hρ, div_le_one h_lt_205, h_loc_4634]
    linarith
  have h_loc_18951 : ρ ≤ r / (4 * (PeriodGrowthBounds + 1)) := by
    rw [hρ, div_le_div_iff₀ h_lt_205 (by positivity), one_mul]
    have h_le_7490 : (4 * (Q + 1) * (PeriodGrowthBounds + 1) : ℝ) ≤ R := by rw [h_loc_4634]; linarith
    have h1 : r * (4 * (Q + 1) * (PeriodGrowthBounds + 1)) ≤ r * R := mul_le_mul_of_nonneg_left h_le_7490 hr0.le
    have h2 : (1 : ℝ) ≤ (Q + 1) * r := by exact_mod_cast hr
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * (PeriodGrowthBounds + 1))
    linarith
  have h_loc_12641 : ρ ≤ 1 / (8 * E * d ^ 2 + 1) := by
    rw [hρ]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [h_loc_4634]
    linarith
  have h_le_7320 : ρ ≤ ρ' / (N₂ + 1) := by
    rw [hρ, div_le_div_iff₀ h_lt_205 (by positivity), one_mul]
    have h1 : ((N₂ + 1) * ((k' : ℝ) + 2) ^ G X : ℝ) ≤ R := by rw [h_loc_4634]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 h_lt_1294.le
    have h3 := mul_le_mul_of_nonneg_left h_loc_21368 (by positivity : (0 : ℝ) ≤ N₂ + 1)
    linarith
  refine ⟨ρ, ?_, polynomial_estimate_of_witt_bounds height_bound_with_error.is_adapted_family.number_field_ideal_condition_25 hlt wide algebra
    short bound den num e u hn hg1 (by omega) (by omega) hden hnum hr0 hr1 (min_le_left _ _) h_le_5179
    h_loc_19809 h_mem_1963 hT hA h_loc_23877 hK₁ le_rfl h_lt_883 h_lt_505 h_le_5827 h_loc_18951 h_loc_12641 h_le_7320⟩
  rw [hρ, mul_one_div, le_div_iff₀ h_lt_205, one_mul]
  exact_mod_cast h_loc_22470

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
