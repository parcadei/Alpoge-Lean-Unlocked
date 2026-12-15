module
public import P.WeierstrassCoordinateLaws_M81398

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {A K : Type*} [AddCommGroup A] [Field K] {N : AddSubgroup A} {g₂ g₃ : K} {X Y : A → K}

private theorem cubic_chord_root_identity {xa filtration_height_data cubic_parameter_bound lam nu α β : K}
    (hQ : 4 * xa ^ 3 - g₂ * xa - g₃ = (lam * xa + nu) ^ 2)
    (hq : 4 * (xa ^ 2 + xa * filtration_height_data + filtration_height_data ^ 2) - lam ^ 2 * (xa + filtration_height_data) - (g₂ + 2 * lam * nu) = 0)
    (hx3 : 4 * (xa + filtration_height_data + cubic_parameter_bound) = lam ^ 2) (hαβ : α + β * lam = 0) (h_loc_23928 : β * nu = 1) :
    4 - g₂ * α ^ 2 - g₃ * α ^ 3 =
        4 * (β * (lam * xa + nu)) * (β * (lam * filtration_height_data + nu)) * (β * (lam * cubic_parameter_bound + nu)) ∧
      -2 * g₂ * α * β - 3 * g₃ * α ^ 2 * β =
        -4 * β * (xa * (β * (lam * filtration_height_data + nu)) * (β * (lam * cubic_parameter_bound + nu)) +
          (β * (lam * xa + nu)) * filtration_height_data * (β * (lam * cubic_parameter_bound + nu)) +
          (β * (lam * xa + nu)) * (β * (lam * filtration_height_data + nu)) * cubic_parameter_bound) := by
  have h2 : g₂ + 2 * lam * nu = -4 * (xa * filtration_height_data + xa * cubic_parameter_bound + filtration_height_data * cubic_parameter_bound) := by
    linear_combination (-1) * hq + (xa + filtration_height_data) * hx3
  have h3 : g₃ + nu ^ 2 = 4 * xa * filtration_height_data * cubic_parameter_bound := by linear_combination xa ^ 2 * hx3 - xa * h2 - hQ
  have hl : lam + nu * α = 0 := by linear_combination nu * hαβ - lam * h_loc_23928
  have hy : ∀ x, β * (lam * x + nu) = 1 - α * x := fun x => by linear_combination x * hαβ + h_loc_23928
  rw [hy, hy, hy]
  constructor
  · linear_combination α * hx3 - α ^ 2 * h2 - α ^ 3 * h3 + α * (lam + nu * α) * hl
  · linear_combination β * hx3 - 2 * α * β * h2 - 3 * α ^ 2 * β * h3 + β * (lam + 3 * nu * α) * hl

private theorem valuation_bounds_at_infinity (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {x y : K} (hc : y ^ 2 = 4 * x ^ 3 - g₂ * x - g₃)
    (hx : 1 < v x) : y ≠ 0 ∧ 0 < v (x / y) ∧ v (x / y) < 1 ∧ v (1 / y) = v (x / y) ^ 3 := by
  have h4 : v 4 = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hx3 : v x < v x ^ 3 := lt_self_pow₀ hx (by norm_num)
  have h_loc_18716 : v (g₂ * x + g₃) < v (4 * x ^ 3) := by
    rw [map_mul, map_pow, h4, one_mul]
    refine lt_of_le_of_lt (v.map_add_le ?_ ?_) hx3
    · rw [map_mul]; exact mul_le_of_le_one_left (by positivity) hg₂
    · exact hg₃.trans hx.le
  have hy2 : v y ^ 2 = v x ^ 3 := by
    rw [← map_pow, hc, show 4 * x ^ 3 - g₂ * x - g₃ = 4 * x ^ 3 - (g₂ * x + g₃) by ring,
      v.map_sub_eq_of_lt_left h_loc_18716, map_mul, map_pow, h4, one_mul]
  have hx0 : 0 < v x := zero_lt_one.trans hx
  have hw : 0 < v y := by
    rcases (show (0 : ℝ≥0) ≤ v y by positivity).lt_or_eq with h | h
    · exact h
    · rw [← h] at hy2; rw [zero_pow two_ne_zero] at hy2; exact absurd hy2.symm (pow_pos hx0 3).ne'
  have hy0 : y ≠ 0 := (v.ne_zero_iff).1 hw.ne'
  refine ⟨hy0, ?_, ?_, ?_⟩
  · rw [map_div₀]; exact div_pos hx0 hw
  · rw [map_div₀, div_lt_one hw]
    have : v x ^ 2 < v y ^ 2 := by rw [hy2]; exact pow_lt_pow_right₀ hx (by norm_num)
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
  · rw [map_div₀, map_div₀, map_one, div_pow, ← hy2]
    field_simp

private theorem local_cubic_parameter_estimate (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {uniform_bound_self_adjoint_integral_matrix transform_germ_index exists_subst_hom_preserving_constant ub : K} {m : ℝ≥0} (hm : m < 1)
    (hsa : v uniform_bound_self_adjoint_integral_matrix ≤ m) (qua_113 : v exists_subst_hom_preserving_constant ≤ m) (hua : v transform_germ_index ≤ m ^ 3) (valuation_polynomial_data : v ub ≤ m ^ 3) :
    v (1 + g₂ * exists_subst_hom_preserving_constant * (transform_germ_index + ub) + g₃ * (transform_germ_index ^ 2 + transform_germ_index * ub + ub ^ 2)) = 1 ∧
      v (4 * (uniform_bound_self_adjoint_integral_matrix ^ 2 + uniform_bound_self_adjoint_integral_matrix * exists_subst_hom_preserving_constant + exists_subst_hom_preserving_constant ^ 2) - g₂ * transform_germ_index ^ 2) ≤ m ^ 2 := by
  have hm1 : m ≤ 1 := hm.le
  have thr_100 : m ^ 3 ≤ m := pow_le_of_le_one (by positivity) hm1 (by norm_num)
  have h_loc_2743 : v transform_germ_index ≤ m := hua.trans thr_100
  have h_loc_3070 : v ub ≤ m := valuation_polynomial_data.trans thr_100
  have h4 : v 4 = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hmm : m * m ≤ m := mul_le_of_le_one_left (by positivity) hm1
  have prod : ∀ x y, v x ≤ m → v y ≤ m → v (x * y) ≤ m * m := fun x y hx hy => by
    rw [map_mul]; exact mul_le_mul' hx hy
  constructor
  · rw [add_assoc]
    apply v.map_one_add_of_lt
    refine lt_of_le_of_lt (v.map_add_le ?_ ?_) hm
    · rw [map_mul, map_mul]
      calc v g₂ * v exists_subst_hom_preserving_constant * v (transform_germ_index + ub) ≤ 1 * m * m := by
            gcongr
            exact v.map_add_le h_loc_2743 h_loc_3070
        _ ≤ m := by rw [one_mul]; exact hmm
    · rw [map_mul]
      calc v g₃ * v (transform_germ_index ^ 2 + transform_germ_index * ub + ub ^ 2) ≤ 1 * m := by
            gcongr
            rw [sq, sq]
            exact v.map_add_le (v.map_add_le ((prod _ _ h_loc_2743 h_loc_2743).trans hmm)
              ((prod _ _ h_loc_2743 h_loc_3070).trans hmm)) ((prod _ _ h_loc_3070 h_loc_3070).trans hmm)
        _ = m := one_mul m
  · refine v.map_sub_le ?_ ?_
    · rw [map_mul, h4, one_mul, sq uniform_bound_self_adjoint_integral_matrix, sq exists_subst_hom_preserving_constant, sq m]
      exact v.map_add_le (v.map_add_le (prod _ _ hsa hsa) (prod _ _ hsa qua_113)) (prod _ _ qua_113 qua_113)
    · rw [map_mul, map_pow]
      calc v g₂ * v transform_germ_index ^ 2 ≤ 1 * (m ^ 3) ^ 2 := by gcongr
        _ ≤ m ^ 2 := by
          rw [one_mul, ← pow_mul]
          exact pow_le_pow_of_le_one (by positivity)     hm1 (by norm_num)

private theorem small_chord_coefficient_estimate (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {xa distinguished_group_element filtration_height_data yb cubic_parameter_bound h_le_4472 lam nu α β : K} {m : ℝ≥0} (hm0 : 0 < m)
    (hm : m < 1) (hα : v α ≤ m ^ 2) (hβ : v β ≤ m ^ 3) (hya : distinguished_group_element ≠ 0) (hyb : yb ≠ 0)
    (hca : distinguished_group_element ^ 2 = 4 * xa ^ 3 - g₂ * xa - g₃) (hc3 : h_le_4472 ^ 2 = 4 * cubic_parameter_bound ^ 3 - g₂ * cubic_parameter_bound - g₃)
    (h_loc_20638 : distinguished_group_element = lam * xa + nu) (h_le_854 : yb = lam * filtration_height_data + nu) (h_le_5584 : h_le_4472 = -(lam * cubic_parameter_bound + nu))
    (hq : 4 * (xa ^ 2 + xa * filtration_height_data + filtration_height_data ^ 2) - lam ^ 2 * (xa + filtration_height_data) - (g₂ + 2 * lam * nu) = 0)
    (hx3 : cubic_parameter_bound = lam ^ 2 / 4 - xa - filtration_height_data) (hαβ : α + β * lam = 0) (h_loc_23928 : β * nu = 1) :
    1 < v cubic_parameter_bound ∧ v (cubic_parameter_bound / h_le_4472 - xa / distinguished_group_element - filtration_height_data / yb) < m := by
  have h4 : v 4 = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hlo_139 : (4 : K) ≠ 0 := fun h => by rw [h, map_zero] at h4; exact zero_ne_one h4
  have hQ : 4 * xa ^ 3 - g₂ * xa - g₃ = (lam * xa + nu) ^ 2 := by rw [← h_loc_20638, hca]
  have h_loc_11703 : 4 * (xa + filtration_height_data + cubic_parameter_bound) = lam ^ 2 := by rw [hx3]; field_simp; ring
  obtain ⟨hA, hB⟩ := cubic_chord_root_identity hQ hq h_loc_11703 hαβ h_loc_23928
  rw [← h_loc_20638, ← h_le_854] at hA hB
  have hm1 : m ≤ 1 := hm.le
  have hα1 : v α < 1 := hα.trans_lt (pow_lt_one₀ (by positivity) hm (by norm_num))
  have h_le_1699 : v β < 1 := hβ.trans_lt (pow_lt_one₀ (by positivity) hm (by norm_num))
  have h_lt_65 : v (4 - g₂ * α ^ 2 - g₃ * α ^ 3) = 1 := by
    rw [show 4 - g₂ * α ^ 2 - g₃ * α ^ 3 = 4 - (g₂ * α ^ 2 + g₃ * α ^ 3) by ring,
      v.map_sub_eq_of_lt_left, h4]
    rw [h4]
    refine v.map_add_lt ?_ ?_ <;> rw [map_mul, map_pow]
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hg₂)
        (pow_lt_one₀ (by positivity) hα1 (by norm_num))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hg₃)
        (pow_lt_one₀ (by positivity) hα1 (by norm_num))
  have h_ne_zero_861 : 4 - g₂ * α ^ 2 - g₃ * α ^ 3 ≠ 0 := fun h => by
    rw [h, map_zero] at h_lt_65; exact zero_ne_one h_lt_65
  have h_loc_18248 : lam * cubic_parameter_bound + nu ≠ 0 := fun h => by rw [h, mul_zero, mul_zero] at hA; exact h_ne_zero_861 hA
  have h_ne_zero_1056 : β ≠ 0 := fun h => by rw [h, zero_mul] at h_loc_23928; exact zero_ne_one h_loc_23928
  have h_loc_17868 : β * (lam * cubic_parameter_bound + nu) = 1 - α * cubic_parameter_bound := by linear_combination cubic_parameter_bound * hαβ + h_loc_23928
  constructor
  · by_contra hle
    push Not at hle
    have hv1 : v (β * (lam * cubic_parameter_bound + nu)) = 1 := by
      rw [h_loc_17868]
      apply v.map_one_sub_of_lt
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hle) hα1
    have hvy : v (lam * cubic_parameter_bound + nu) ≤ 1 := by
      rw [← sq_le_one_iff₀ (by positivity), ← map_pow, ← neg_sq, ← h_le_5584, hc3]
      refine v.map_sub_le (v.map_sub_le ?_ ?_) hg₃
      · rw [map_mul, map_pow, h4, one_mul]; exact pow_le_one₀ (by positivity) hle
      · rw [map_mul]; exact mul_le_one' hg₂ hle
    rw [map_mul] at hv1
    have : v β * v (lam * cubic_parameter_bound + nu) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hvy) h_le_1699
    exact this.ne hv1
  · have key : cubic_parameter_bound / h_le_4472 - xa / distinguished_group_element - filtration_height_data / yb = (-2 * g₂ * α * β - 3 * g₃ * α ^ 2 * β) /
        (4 - g₂ * α ^ 2 - g₃ * α ^ 3) := by
      rw [eq_div_iff h_ne_zero_861, hA, hB, h_le_5584]
      generalize lam * cubic_parameter_bound + nu = y at h_loc_18248 ⊢
      field_simp
      ring
    rw [key, map_div₀, h_lt_65, div_one]
    have h3 : v 3 ≤ 1 := by
      rw [show (3 : K) = 2 + 1 by norm_num]
      exact v.map_add_le h2.le (map_one v).le
    calc v (-2 * g₂ * α * β - 3 * g₃ * α ^ 2 * β) = v (β * α * (-(2 * g₂) - 3 * g₃ * α)) := by
          congr 1; ring
      _ ≤ m ^ 3 * m ^ 2 * 1 := by
          rw [map_mul, map_mul]
          gcongr
          refine v.map_sub_le ?_ ?_
          · rw [v.map_neg, map_mul, h2, one_mul]; exact hg₂
          · rw [map_mul, map_mul]
            exact mul_le_one' (mul_le_one' h3 hg₃) hα1.le
      _ = m ^ 5 := by ring
      _ < m := pow_lt_self_of_lt_one₀ hm0 hm (by norm_num)

private theorem weierstrass_chord_valuation_bound (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {xa distinguished_group_element filtration_height_data yb : K} {m : ℝ≥0} (hm : m < 1) (hya : distinguished_group_element ≠ 0)
    (hyb : yb ≠ 0) (hca : distinguished_group_element ^ 2 = 4 * xa ^ 3 - g₂ * xa - g₃)
    (hcb : yb ^ 2 = 4 * filtration_height_data ^ 3 - g₂ * filtration_height_data - g₃)
    (hsa : v (xa / distinguished_group_element) ≤ m) (qua_113 : v (filtration_height_data / yb) ≤ m) (hua : v (1 / distinguished_group_element) ≤ m ^ 3)
    (valuation_polynomial_data : v (1 / yb) ≤ m ^ 3) :
    ∃ α β, v α ≤ m ^ 2 ∧ v β ≤ m ^ 3 ∧ α * xa + β * distinguished_group_element = 1 ∧ α * filtration_height_data + β * yb = 1 ∧
      (xa = filtration_height_data → distinguished_group_element = yb → α + β * ((12 * xa ^ 2 - g₂) / (2 * distinguished_group_element)) = 0) := by
  obtain ⟨uniform_bound_self_adjoint_integral_matrix, h_arg_2399⟩ : ∃ s, s = xa / distinguished_group_element := ⟨_, rfl⟩
  obtain ⟨exists_subst_hom_preserving_constant, h_arg_4891⟩ : ∃ s, s = filtration_height_data / yb := ⟨_, rfl⟩
  obtain ⟨transform_germ_index, h_arg_290⟩ : ∃ u, u = 1 / distinguished_group_element := ⟨_, rfl⟩
  obtain ⟨ub, h_arg_14560⟩ : ∃ u, u = 1 / yb := ⟨_, rfl⟩
  rw [← h_arg_2399] at hsa
  rw [← h_arg_4891] at qua_113
  rw [← h_arg_290] at hua
  rw [← h_arg_14560] at valuation_polynomial_data
  obtain ⟨hD, hN⟩ := local_cubic_parameter_estimate v h2 hg₂ hg₃ hm hsa qua_113 hua valuation_polynomial_data
  obtain ⟨D, h_arg_7868⟩ : ∃ D, D = 1 + g₂ * exists_subst_hom_preserving_constant * (transform_germ_index + ub) + g₃ * (transform_germ_index ^ 2 + transform_germ_index * ub + ub ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨N, h_arg_2983⟩ : ∃ N, N = 4 * (uniform_bound_self_adjoint_integral_matrix ^ 2 + uniform_bound_self_adjoint_integral_matrix * exists_subst_hom_preserving_constant + exists_subst_hom_preserving_constant ^ 2) - g₂ * transform_germ_index ^ 2 := ⟨_, rfl⟩
  rw [← h_arg_7868] at hD
  rw [← h_arg_2983] at hN
  have h_le_6587 : (2 : K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
  have hD0 : D ≠ 0 := fun h => by rw [h, map_zero] at hD; exact zero_ne_one hD
  have h_loc_13558 : N / D * D = N := div_mul_cancel₀ N hD0
  have h_loc_14726 : transform_germ_index = 4 * uniform_bound_self_adjoint_integral_matrix ^ 3 - g₂ * uniform_bound_self_adjoint_integral_matrix * transform_germ_index ^ 2 - g₃ * transform_germ_index ^ 3 := by
    subst h_arg_2399 h_arg_290
    field_simp
    linear_combination hca
  have hsub : ub = 4 * exists_subst_hom_preserving_constant ^ 3 - g₂ * exists_subst_hom_preserving_constant * ub ^ 2 - g₃ * ub ^ 3 := by
    subst h_arg_4891 h_arg_14560
    field_simp
    linear_combination hcb
  have h_loc_11700 : (N / D * (uniform_bound_self_adjoint_integral_matrix - exists_subst_hom_preserving_constant) - (transform_germ_index - ub)) * D = 0 := by
    rw [h_arg_7868, h_arg_2983] at h_loc_13558 ⊢
    linear_combination (uniform_bound_self_adjoint_integral_matrix - exists_subst_hom_preserving_constant) * h_loc_13558 - h_loc_14726 + hsub
  have hla : N / D * xa + (transform_germ_index - N / D * uniform_bound_self_adjoint_integral_matrix) * distinguished_group_element = 1 := by
    subst h_arg_2399 h_arg_290
    field_simp
    ring
  refine ⟨N / D, transform_germ_index - N / D * uniform_bound_self_adjoint_integral_matrix, ?_, ?_, hla, ?_, ?_⟩
  · rw [map_div₀, hD, div_one]; exact hN
  · refine v.map_sub_le hua ?_
    rw [map_mul, map_div₀, hD, div_one]
    exact (mul_le_mul' hN hsa).trans_eq (by ring)
  · have hc := (mul_eq_zero.1 h_loc_11700).resolve_right hD0
    have h_loc_3070 : ub = N / D * exists_subst_hom_preserving_constant + (transform_germ_index - N / D * uniform_bound_self_adjoint_integral_matrix) := by linear_combination hc
    rw [h_arg_4891, h_arg_14560] at h_loc_3070
    calc N / D * filtration_height_data + (transform_germ_index - N / D * uniform_bound_self_adjoint_integral_matrix) * yb = (N / D * (filtration_height_data / yb) + (transform_germ_index - N / D * uniform_bound_self_adjoint_integral_matrix)) * yb := by
          field_simp
      _ = 1 := by rw [← h_loc_3070]; field_simp
  · intro hx hy
    subst hx hy
    have e1 : (N / D + (transform_germ_index - N / D * uniform_bound_self_adjoint_integral_matrix) * ((12 * xa ^ 2 - g₂) / (2 * distinguished_group_element))) * D =
        N * (1 - uniform_bound_self_adjoint_integral_matrix * ((12 * xa ^ 2 - g₂) / (2 * distinguished_group_element))) +
          D * transform_germ_index * ((12 * xa ^ 2 - g₂) / (2 * distinguished_group_element)) := by
      linear_combination (1 - uniform_bound_self_adjoint_integral_matrix * ((12 * xa ^ 2 - g₂) / (2 * distinguished_group_element))) * h_loc_13558
    have e2 : N * (1 - uniform_bound_self_adjoint_integral_matrix * ((12 * xa ^ 2 - g₂) / (2 * distinguished_group_element))) +
        D * transform_germ_index * ((12 * xa ^ 2 - g₂) / (2 * distinguished_group_element)) = 0 := by
      subst h_arg_2983 h_arg_7868 h_arg_2399 h_arg_4891 h_arg_290 h_arg_14560
      field_simp
      linear_combination (36 * xa ^ 2 - 3 * g₂) * hca
    rw [e2] at e1
    exact (mul_eq_zero.1 e1).resolve_right hD0

theorem WeierstrassCoordinateLaws.valuation_coordinate_add (h : WeierstrassCoordinateLaws N g₂ g₃ X Y) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {a b : A} (ha : a ∉ N) (hb : b ∉ N) (hab : a + b ∉ N)
    (h_loc_2332 : 1 < v (X a)) (h_le_6741 : 1 < v (X b)) :
    1 < v (X (a + b)) ∧ v (X (a + b) / Y (a + b) - X a / Y a - X b / Y b) <
      max (v (X a / Y a)) (v (X b / Y b)) := by
  have hca := h.has_100 a ha
  have hcb := h.has_100 b hb
  obtain ⟨hya, h_lt_497, h_le_5219, hua⟩ := valuation_bounds_at_infinity v h2 hg₂ hg₃ hca h_loc_2332
  obtain ⟨hyb, h_ne_zero_1271, h_le_7991, valuation_polynomial_data⟩ := valuation_bounds_at_infinity v h2 hg₂ hg₃ hcb h_le_6741
  have hm0 : 0 < max (v (X a / Y a)) (v (X b / Y b)) := lt_max_of_lt_left h_lt_497
  have hm1 : max (v (X a / Y a)) (v (X b / Y b)) < 1 := max_lt h_le_5219 h_le_7991
  have hsa := le_max_left (v (X a / Y a)) (v (X b / Y b))
  have qua_113 := le_max_right (v (X a / Y a)) (v (X b / Y b))
  have h_loc_2743 : v (1 / Y a) ≤ (max (v (X a / Y a)) (v (X b / Y b))) ^ 3 := by
    rw [hua]; exact pow_le_pow_left₀ (by positivity) hsa 3
  have h_loc_3070 : v (1 / Y b) ≤ (max (v (X a / Y a)) (v (X b / Y b))) ^ 3 := by
    rw [valuation_polynomial_data]; exact pow_le_pow_left₀ (by positivity) qua_113 3
  obtain ⟨α, β, hα, hβ, hla, hlb, htan⟩ :=
    weierstrass_chord_valuation_bound v h2 hg₂ hg₃ hm1 hya hyb hca hcb hsa qua_113 h_loc_2743 h_loc_3070
  have h_le_6587 : (2 : K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
  obtain ⟨lam, nu, h_loc_20638, h_le_854, h_le_5584, hq, hx3, hαβ, h_loc_23928⟩ : ∃ lam nu, Y a = lam * X a + nu ∧
      Y b = lam * X b + nu ∧ Y (a + b) = -(lam * X (a + b) + nu) ∧
      4 * (X a ^ 2 + X a * X b + X b ^ 2) - lam ^ 2 * (X a + X b) - (g₂ + 2 * lam * nu) = 0 ∧
      X (a + b) = lam ^ 2 / 4 - X a - X b ∧ α + β * lam = 0 ∧ β * nu = 1 := by
    by_cases hx : X a = X b
    · have hN := (h.fibre a b ha hb hx).resolve_right hab
      have hy := (h.periodic a b hN).2
      have idempotent_1 : a + a ∉ N := fun h' => hab (by
        have := N.sub_mem h' hN
        rwa [show a + a - (a - b) = a + b by abel] at this)
      obtain ⟨h_loc_12155, h_arg_11679⟩ := h.periodic (a + b) (a + a)
        (by rw [show a + b - (a + a) = -(a - b) by abel]; exact N.neg_mem hN)
      obtain ⟨hdx, hdy⟩ := h.double a ha idempotent_1
      have h_loc_12095 := htan hx hy
      refine ⟨(12 * X a ^ 2 - g₂) / (2 * Y a), Y a - (12 * X a ^ 2 - g₂) / (2 * Y a) * X a, by ring,
        by rw [← hy, ← hx]; ring, by rw [h_arg_11679, hdy, h_loc_12155]; ring, ?_,
        by rw [h_loc_12155, hdx, ← hx]; ring, h_loc_12095, ?_⟩
      · rw [← hx]
        field_simp
        ring
      · linear_combination hla - X a * h_loc_12095
    · obtain ⟨h_loc_12155, h_arg_11679⟩ := h.add a b ha hb hab hx
      have hxx : X a - X b ≠ 0 := sub_ne_zero.2 hx
      obtain ⟨lam, h_arg_14554⟩ : ∃ l, l = (Y a - Y b) / (X a - X b) := ⟨_, rfl⟩
      rw [← h_arg_14554] at h_loc_12155 h_arg_11679
      have homogeneous_pred : lam * (X a - X b) = Y a - Y b := by rw [h_arg_14554]; field_simp
      have h_le_854 : Y b = lam * X b + (Y a - lam * X a) := by linear_combination homogeneous_pred
      have hαβ : α + β * lam = 0 := by
        have : (α + β * lam) * (X a - X b) = 0 := by
          linear_combination hla - hlb + β * h_le_854
        exact (mul_eq_zero.1 this).resolve_right hxx
      refine ⟨lam, Y a - lam * X a, by ring, h_le_854, by rw [h_arg_11679]; ring, ?_, h_loc_12155, hαβ,
        by linear_combination hla - X a * hαβ⟩
      have : (4 * (X a ^ 2 + X a * X b + X b ^ 2) - lam ^ 2 * (X a + X b) -
          (g₂ + 2 * lam * (Y a - lam * X a))) * (X a - X b) = 0 := by
        linear_combination (-1) * hca + hcb + ((lam * (X a - X b) - (Y a - Y b)) - 2 * Y b) * homogeneous_pred
      exact (mul_eq_zero.1 this).resolve_right hxx
  exact small_chord_coefficient_estimate v h2 hg₂ hg₃ hm0 hm1 hα hβ hya hyb hca (h.has_100 _ hab) h_loc_20638 h_le_854 h_le_5584 hq hx3
    hαβ h_loc_23928

end Corollaries_1.SubspaceDegree
