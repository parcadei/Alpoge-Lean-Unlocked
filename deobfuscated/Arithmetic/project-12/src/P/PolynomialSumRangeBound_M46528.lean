import P.FieldValuedPoint_M60413

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom Polynomial Equiv
open Classical

namespace valuation_constraint_of_exponent_gap

section

theorem value_eq_lex_zero_neg_order (γ : Γ) (h : γ ≠ 0) (h0 : eta_100 γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0:ℝ), -sum_109 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h0 ⊢
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext <;> simp [h0]

theorem sum_compl_coordinates_pow (γ : Γ) (n : ℕ) : sum_109 (γ ^ n) = n * sum_109 γ := by
  rcases eq_or_ne γ 0 with rfl | h
  · rcases n with _ | n
    · simp only [pow_zero, sum_109]
      split_ifs with h
      · simp
      · exact rfl
    · simp [sum_109]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [← WithZero.coe_pow]
  simp only [sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_pow]
  simp

theorem uniformizer_pow_vertical (γ : Γ) (h : γ ≠ 0) (h0 : eta_100 γ = 0) (h1 : sum_109 γ = 1) (n : ℤ) :
    γ ^ n = ((Multiplicative.ofAdd (toLex ((0:ℝ), -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [value_eq_lex_zero_neg_order γ h h0, h1, ← WithZero.coe_zpow, ← ofAdd_zsmul]
  congr 1
  change toLex (n • ((0:ℝ), (-1:ℤ))) = _
  simp
  rfl

variable {F : Type} [Field F] {v : Valuation F Γ} {t : F}

theorem rat_func_map_sub_const_ne_zero (ht : sum_109 (v t) = 1) : v t ≠ 0 := by
  intro h; rw [h] at ht; simp [sum_109] at ht

theorem order_uniformizer_zpow (wed_100 : ∀ g, eta_100 (v g) = 0) (ht : sum_109 (v t) = 1) (n : ℤ) : sum_109 (v t ^ n) = n := by
  rw [uniformizer_pow_vertical _ (rat_func_map_sub_const_ne_zero ht) (wed_100 t) ht n]
  simp [sum_109]

theorem valuation_lt_one_of_order_one_1 (wed_100 : ∀ g, eta_100 (v g) = 0) (ht : sum_109 (v t) = 1) : v t < 1 := by
  have := uniformizer_pow_vertical _ (rat_func_map_sub_const_ne_zero ht) (wed_100 t) ht 1
  rw [zpow_one] at this
  rw [this, ← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt]
  change toLex ((0:ℝ), (-1:ℤ)) < toLex (0, 0)
  rw [Prod.Lex.toLex_lt_toLex]
  right; exact ⟨rfl, by norm_num⟩

theorem transfer_of_surjective_reindexing (wed_100 : ∀ g, eta_100 (v g) = 0) (ht : sum_109 (v t) = 1) {g : F} (hg : g ≠ 0) :
    v g = v t ^ sum_109 (v g) := by
  rw [uniformizer_pow_vertical _ (rat_func_map_sub_const_ne_zero ht) (wed_100 t) ht, ← value_eq_lex_zero_neg_order _ ((map_ne_zero v).mpr hg) (wed_100 g)]

theorem valuation_le_iff_inv_mul_mem_comap (wed_100 : ∀ g, eta_100 (v g) = 0) (ht : sum_109 (v t) = 1) {g : F} (hg : g ≠ 0) (n : ℤ) :
    v g ≤ v t ^ n ↔ n ≤ sum_109 (v g) := by
  rw [transfer_of_surjective_reindexing wed_100 ht hg, zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.mpr (rat_func_map_sub_const_ne_zero ht))
      (valuation_lt_one_of_order_one_1 wed_100 ht),
    ← transfer_of_surjective_reindexing wed_100 ht hg]

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v : Valuation F Γ} {t : F}

structure RationalMatrixAlgebraConditions (D : Derivation K F F) (δ q : F → F) (v : Valuation F Γ) (t : F) : Prop where
  finite_dimensional_algebra_continuity : ∀ g, eta_100 (v g) = 0
  ht : sum_109 (v t) = 1
  hD : ∀ g, D g ≠ 0 → (0 ≤ sum_109 (v g) → 0 ≤ sum_109 (v (D g))) ∧ -1 ≤ sum_109 (v (D g)) - sum_109 (v g)
  hδ : ∀ g, v (δ g) ≤ v g
  hq : ∀ g, v (q g) ≤ v g ^ 2
  two : v 2 = 1

section
variable (ht : sum_109 (v t) = 1) (wed_100 : ∀ g, eta_100 (v g) = 0)
include ht wed_100

theorem bounded_rename_monomial_mul_var {x y : F} {a b : ℤ} (hx : v x ≤ v t ^ a) (hy : v y ≤ v t ^ b) :
    v (x * y) ≤ v t ^ (a + b) := by
  rw [map_mul, zpow_add₀ (rat_func_map_sub_const_ne_zero ht)]; exact mul_le_mul' hx hy

theorem exists_approximation_of_norm_lt {x : F} {a b : ℤ} (hx : v x ≤ v t ^ a) (hb : b ≤ a) : v x ≤ v t ^ b :=
  hx.trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.mpr (rat_func_map_sub_const_ne_zero ht)) (valuation_lt_one_of_order_one_1 wed_100 ht).le hb)

theorem bounded_aeval_int {x y : F} {a b c : ℤ} (hx : v x ≤ v t ^ a) (hy : v y ≤ v t ^ b) (ha : c ≤ a)
    (hb : c ≤ b) :
    v (x + y) ≤ v t ^ c :=
  v.map_add_le (exists_approximation_of_norm_lt ht wed_100 hx ha) (exists_approximation_of_norm_lt ht wed_100 hy hb)

theorem polynomial_sum_range_bound {x y : F} {a b c : ℤ} (hx : v x ≤ v t ^ a) (hy : v y ≤ v t ^ b) (ha : c ≤ a)
    (hb : c ≤ b) :
    v (x - y) ≤ v t ^ c :=
  v.map_sub_le (exists_approximation_of_norm_lt ht wed_100 hx ha) (exists_approximation_of_norm_lt ht wed_100 hy hb)

theorem bounded_pow {x : F} {a : ℤ} (hx : v x ≤ v t ^ a) (n : ℕ) : v (x ^ n) ≤ v t ^ (n * a) := by
  rw [map_pow, mul_comm, zpow_mul, zpow_natCast]
  exact pow_le_pow_left₀ zero_le hx n

theorem valuation_le_pow_order {g : F} (hg : g ≠ 0) : v g ≤ v t ^ sum_109 (v g) := le_of_eq (transfer_of_surjective_reindexing wed_100 ht hg)

theorem valuation_inv_le_zpow {g : F} (hg : g ≠ 0) : v g⁻¹ ≤ v t ^ (-sum_109 (v g)) := by
  rw [map_inv₀, transfer_of_surjective_reindexing wed_100 ht hg, zpow_neg, order_uniformizer_zpow wed_100 ht]

end

variable {D : Derivation K F F} {δ q : F → F}

theorem valuation_div_two_le (e : RationalMatrixAlgebraConditions D δ q v t) {x : F} {a : ℤ} (hx : v x ≤ v t ^ a) : v (x / 2) ≤ v t ^ a := by
  rw [map_div₀, e.two, div_one]; exact hx

theorem valuation_log_deriv_le_one (e : RationalMatrixAlgebraConditions D δ q v t) (g : F) : v (δ g / g) ≤ v t ^ (0 : ℤ) := by
  rw [zpow_zero, map_div₀]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr hg))).mpr (e.hδ g)

theorem normalized_inverse_data_of_eval (e : RationalMatrixAlgebraConditions D δ q v t) (g : F) : v (q g / g ^ 2) ≤ v t ^ (0 : ℤ) := by
  rw [zpow_zero, map_div₀]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr (pow_ne_zero 2 hg)))).mpr
    (by rw [map_pow]; exact e.hq g)

theorem valuation_adjoint_separator_le (e : RationalMatrixAlgebraConditions D δ q v t) {g : F} (hg : g ≠ 0) (n : ℤ) (hn : 1 ≤ n ∨ (0 ≤ n ∧ sum_109 (v g) = 0)) :
    v (exists_integral_adjoint_separator D g) ≤ v t ^ (-n) := by
  unfold exists_integral_adjoint_separator
  by_cases h_loc_2606 : D g = 0
  · simp [h_loc_2606]
  have h12 := e.hD g h_loc_2606
  rw [map_div₀, transfer_of_surjective_reindexing e.finite_dimensional_algebra_continuity e.ht h_loc_2606, transfer_of_surjective_reindexing e.finite_dimensional_algebra_continuity e.ht hg, ← zpow_sub₀ (rat_func_map_sub_const_ne_zero e.ht)]
  apply zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.mpr (rat_func_map_sub_const_ne_zero e.ht)) (valuation_lt_one_of_order_one_1 e.finite_dimensional_algebra_continuity e.ht).le
  rcases hn with hn | ⟨hn, h0⟩
  · omega
  · have := h12.1 (by omega); omega

theorem automorphy_factor_valuation_bound (e : RationalMatrixAlgebraConditions D δ q v t) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {n : ℤ}
    (h1 : v (exists_integral_adjoint_separator D g) ≤ v t ^ (-n)) (h2 : v (exists_integral_adjoint_separator D h) ≤ v t ^ (-n)) : v (sec_103 D δ g h) ≤ v t ^
        (-n) := by
  have : sec_103 D δ g h = (δ g / g * exists_integral_adjoint_separator D h - δ h / h * exists_integral_adjoint_separator D g) / 2 := by
    unfold sec_103 symbol exists_integral_adjoint_separator; field_simp
  rw [this]
  refine valuation_div_two_le e (polynomial_sum_range_bound e.ht e.finite_dimensional_algebra_continuity (bounded_rename_monomial_mul_var e.ht e.finite_dimensional_algebra_continuity (valuation_log_deriv_le_one e g) h2) (bounded_rename_monomial_mul_var e.ht e.finite_dimensional_algebra_continuity
      (valuation_log_deriv_le_one e h) h1) ?_ ?_) <;> omega

theorem valuation_gram_form_le (e : RationalMatrixAlgebraConditions D δ q v t) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {n : ℤ}
    (h1 : v (exists_integral_adjoint_separator D g) ≤ v t ^ (-n)) (h2 : v (exists_integral_adjoint_separator D h) ≤ v t ^ (-n)) :
    v (gram_form_eq_quadratic_of_sum D δ q g h) ≤ v t ^ (-n + -n) := by
  have hj := automorphy_factor_valuation_bound e hg hh h1 h2
  unfold gram_form_eq_quadratic_of_sum
  have ht := e.ht; have wed_100 := e.finite_dimensional_algebra_continuity
  refine bounded_aeval_int (c := -n + -n) ht wed_100 (bounded_aeval_int (c := -n + -n) ht wed_100 (bounded_aeval_int (c := -n + -n) ht wed_100 (bounded_pow ht wed_100 hj 2)
    (bounded_rename_monomial_mul_var ht wed_100 (normalized_inverse_data_of_eval e g) (bounded_pow ht wed_100 h2 2)) ?_ ?_) (bounded_rename_monomial_mul_var ht wed_100 (normalized_inverse_data_of_eval e h) (bounded_pow ht wed_100 h1 2)) ?_ ?_)
    (bounded_rename_monomial_mul_var ht wed_100 h1 h2) ?_ ?_ <;> push_cast <;> omega

end

section

variable {F : Type} [Field F]

theorem mono_single_one {L : List F} {x : F} (hx : x ∈ L) {N : ℕ} (n : ℤ) (hn : |n| ≤ N) :
    x ^ n ∈ bounded_multi_indices N L := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨fun j => if j = i then n else 0, fun j => ?_, ?_⟩
  · show |(if j = i then n else 0)| ≤ _
    split_ifs <;> simp [hn]
  · rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp

theorem exponent_eq_zero_of_prod_ne_zero {L : List F} (e : Fin L.length → ℤ) (h : ∏ i, L.get i ^ e i ≠ 0)
    (i : Fin L.length)
    (hi : L.get i = 0) : e i = 0 := by
  by_contra he
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; exact zero_zpow _ he))

theorem mul_mem_bounded_indices {L : List F} {a b : ℕ} {g h : F} (hg : g ∈ bounded_multi_indices a L) (hh : h ∈ bounded_multi_indices b L)
    (symmetric_shear_conjugation : g ≠ 0)
    (h0 : h ≠ 0) : g * h ∈ bounded_multi_indices (a + b) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨e', lie_bracket_eq_zero_of_ne, rfl⟩ := hh
  refine ⟨e + e', fun i => ?_, ?_⟩
  · simp only [Pi.add_apply]; push_cast
    exact (abs_add_le _ _).trans (add_le_add (he i) (lie_bracket_eq_zero_of_ne i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases eq_or_ne (L.get i) 0 with hi | hi
    · simp [exponent_eq_zero_of_prod_ne_zero e symmetric_shear_conjugation i hi, exponent_eq_zero_of_prod_ne_zero e' h0 i hi]
    · simp only [Pi.add_apply]; rw [zpow_add₀ hi]

theorem base_change_bound_mono {L : List F} {a b : ℕ} (hab : a ≤ b) {g : F}
    (hg : g ∈ bounded_multi_indices a L) : g ∈ bounded_multi_indices b L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast hab), rfl⟩

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}

theorem prod_beta_mem_span {x : F} (hx : x ∈ L) : x ∈ bounded_multi_indices 400 L := by
  have := mono_single_one hx (N := 400) 1 (by norm_num)
  rwa [zpow_one] at this

theorem sum_compl_coordinates_map_div (wed_100 : ∀ g, eta_100 (v g) = 0) (ht : sum_109 (v t) = 1) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    sum_109 (v (x / y)) = sum_109 (v x) - sum_109 (v y) := by
  rw [map_div₀, transfer_of_surjective_reindexing wed_100 ht hx, transfer_of_surjective_reindexing wed_100 ht hy, ← zpow_sub₀ (rat_func_map_sub_const_ne_zero ht)]
  simp only [order_uniformizer_zpow wed_100 ht]

theorem valuation_comparison_of_local_agreement (wed_100 : ∀ g, eta_100 (v g) = 0) (ht : sum_109 (v t) = 1)
    (hT : ∀ g ∈ bounded_multi_indices 400 L, sum_109 (w g) = sum_109 (v g) ∧ (w g ≤ 1 → v g ≤ 1))
    {x y : F} (hx : x ∈ L) (hy : y ∈ L) (x0 : x ≠ 0) (frame_residual : y ≠ 0) (hxy : w x ≤ w y) :
    sum_109 (v y) ≤ sum_109 (v x) := by
  have hm : x * y ^ (-1 : ℤ) ∈ bounded_multi_indices 400 L := by
    have := mul_mem_bounded_indices (mono_single_one hx (N := 1) 1 (by norm_num)) (mono_single_one hy (N := 1) (-1)
        (by norm_num))
      (zpow_ne_zero _ x0) (zpow_ne_zero _ frame_residual)
    rw [zpow_one] at this
    exact base_change_bound_mono (by norm_num) this
  have hw : w (x * y ^ (-1 : ℤ)) ≤ 1 := by
    rw [map_mul, map_zpow₀, zpow_neg_one, ← div_eq_mul_inv]
    exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero w).mpr frame_residual))).mpr hxy
  have hv1 := (hT _ hm).2 hw
  rw [map_mul, map_zpow₀, zpow_neg_one, ← div_eq_mul_inv,
    div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr frame_residual))] at hv1
  rwa [transfer_of_surjective_reindexing wed_100 ht frame_residual, valuation_le_iff_inv_mul_mem_comap wed_100 ht x0] at hv1

theorem symplectic_transform_formula (hT : ∀ g ∈ bounded_multi_indices 400 L, sum_109 (w g) = sum_109 (v g) ∧ (w g ≤ 1 → v g ≤ 1))
    {x y : F} (hx : x ∈ L) (hy : y ∈ L) (hxy : w x = w y) : sum_109 (v x) = sum_109 (v y) := by
  rw [← (hT x (prod_beta_mem_span hx)).1, ← (hT y (prod_beta_mem_span hy)).1, hxy]

theorem transfer_valuation_power_bound (wed_100 : ∀ g, eta_100 (v g) = 0) (ht : sum_109 (v t) = 1)
    (hT : ∀ g ∈ bounded_multi_indices 400 L, sum_109 (w g) = sum_109 (v g) ∧ (w g ≤ 1 → v g ≤ 1))
    {X : F} (hX : X ∈ bounded_multi_indices 400 L) (first_variable_not_mem_ideal : X ≠ 0) {N : ℤ} (hN : v X ≤ v t ^ N) : N ≤ sum_109 (w X) := by
  rw [(hT X hX).1]; exact (valuation_le_iff_inv_mul_mem_comap wed_100 ht first_variable_not_mem_ideal N).mp hN

theorem weighted_product_mem_bounded_monomials (u : Fin 4 → F) (hu : ∀ i, u i ∈ L) (u0 : ∀ i, u i ≠ 0) {M : F} (hM : M ∈ L)
    (M0 : M ≠ 0)
    (k : ℕ) (hk : k ≤ 8) :
    u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) * u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * M ^ (7 : ℤ) * u 0 ^ (-(k : ℤ))
      ∈ bounded_multi_indices 400 L := by
  have s := fun i (n : ℤ) => mono_single_one (hu i) (N := n.natAbs) n (by simp)
  have z := fun i (n : ℤ) => zpow_ne_zero n (u0 i)
  have h := mul_mem_bounded_indices (mul_mem_bounded_indices (mul_mem_bounded_indices (mul_mem_bounded_indices (mul_mem_bounded_indices (s 0 2) (s 1 2) (z 0 2) (z 1 2))
      (s 2 2)
    (by simp [u0]) (z 2 2)) (s 3 2) (by simp [u0]) (z 3 2))
    (mono_single_one hM (N := 7) 7 (by norm_num)) (by simp [u0]) (zpow_ne_zero _ M0)) (s 0 (-(k : ℤ)))
    (by simp [u0, M0]) (z 0 _)
  exact base_change_bound_mono (by simp; omega) h

theorem pairwise_congruent_mod_seven (m : Fin 4 → ℤ) (h1 : 7 ∣ m 1 - m 0) (h2 : 7 ∣ m 2 - m 0) (h3 : 7 ∣ m 3 - m 0) :
    ∀ i j, 7 ∣ m i - m j := by
  have h : ∀ i, 7 ∣ m i - m 0 := by
    intro i; fin_cases i
    · simp
    · exact h1
    · exact h2
    · exact h3
  intro i j
  have := dvd_sub (h i) (h j)
  rwa [sub_sub_sub_cancel_right] at this

theorem exponent_gap_dichotomy (m : Fin 4 → ℤ) (h : ∃ j, ∀ i, m i = m j ∨ m j + 7 ≤ m i) :
    ∃ exi_136, (m 0 = exi_136 ∨ exi_136 + 7 ≤ m 0) ∧ (m 1 = exi_136 ∨ exi_136 + 7 ≤ m 1) ∧ (m 2 = exi_136 ∨ exi_136 + 7 ≤ m 2) ∧
      (m 3 = exi_136 ∨ exi_136 + 7 ≤ m 3) ∧ (m 0 = exi_136 ∨ m 1 = exi_136 ∨ m 2 = exi_136 ∨ m 3 = exi_136) := by
  obtain ⟨j, hj⟩ := h
  refine ⟨m j, hj 0, hj 1, hj 2, hj 3, ?_⟩
  fin_cases j <;> simp

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem order_neg_div (wed_100 : ∀ g, eta_100 (v g) = 0) (ht : sum_109 (v t) = 1) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    sum_109 (v (-x / y)) = sum_109 (v x) - sum_109 (v y) := by
  rw [neg_div, Valuation.map_neg, sum_compl_coordinates_map_div wed_100 ht hx hy]

theorem log_deriv_div_le (e : RationalMatrixAlgebraConditions D δ q v t) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v (exists_integral_adjoint_separator D (x / y)) ≤ v t ^ (-(if sum_109 (v x) = sum_109 (v y) then 0 else 1 : ℤ)) := by
  apply valuation_adjoint_separator_le e (div_ne_zero hx hy)
  split_ifs with h
  · right; rw [sum_compl_coordinates_map_div e.finite_dimensional_algebra_continuity e.ht hx hy]; omega
  · left; rfl

theorem log_deriv_neg_div_le (e : RationalMatrixAlgebraConditions D δ q v t) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v (exists_integral_adjoint_separator D (-x / y)) ≤ v t ^ (-(if sum_109 (v x) = sum_109 (v y) then 0 else 1 : ℤ)) := by
  have : exists_integral_adjoint_separator D (-x / y) = exists_integral_adjoint_separator D (x / y) := by
    unfold exists_integral_adjoint_separator; rw [neg_div, map_neg, neg_div_neg_eq]
  rw [this]; exact log_deriv_div_le e hx hy

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem transfer_bound_at_maximum (e : RationalMatrixAlgebraConditions D δ q v t) (hT : ∀ g ∈ bounded_multi_indices 400 L, sum_109 (w g) = sum_109 (v g) ∧
    (w g ≤ 1 → v g ≤ 1))
    (u : Fin 4 → F) (eva_108 : ∀ i, u i ≠ 0) (hL : ∀ i, u i ∈ L) (hM : transfer_derivation_bounds D δ q u ∈ L)
    (hmax : w (u 0) = n746359 w u)
    (h_loc_14065 : ∃ j, ∀ i, sum_109 (v (u i)) = sum_109 (v (u j)) ∨ sum_109 (v (u j)) + 7 ≤ sum_109 (v (u i)))
    (hX : (∏ i, u i) ^ 2 * (transfer_derivation_bounds D δ q u / u 0) ^ 7 / u 0 ≠ 0) :
    0 ≤ sum_109 (w ((∏ i, u i) ^ 2 * (transfer_derivation_bounds D δ q u / u 0) ^ 7 / u 0)) ∧
    (sum_109 (w ((∏ i, u i) ^ 2 * (transfer_derivation_bounds D δ q u / u 0) ^ 7 / u 0)) = 0 →
      ∀ i j, 7 ∣ sum_109 (v (u i)) - sum_109 (v (u j))) := by
  have wed_100 := e.finite_dimensional_algebra_continuity; have ht := e.ht
  have first_period_eq : transfer_derivation_bounds D δ q u ≠ 0 := by
    intro h; apply hX; simp [h]
  have h1 : (∏ i, u i) ^ 2 * (transfer_derivation_bounds D δ q u / u 0) ^ 7 / u 0 = u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) *
      u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * transfer_derivation_bounds D δ q u ^ (7 : ℤ) * u 0 ^ (-((8 : ℕ) : ℤ)) := by
    rw [Fin.prod_univ_four, zpow_neg, zpow_natCast]; simp only [zpow_ofNat]; field_simp
  have h2 : (∏ i, u i) ^ 2 * (transfer_derivation_bounds D δ q u / u 0) ^ 7 / u 0 =
      u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * transfer_derivation_bounds D δ q u ^ 7 * (u 0)⁻¹ ^ 8 := by
    rw [Fin.prod_univ_four]; field_simp
  have hXm : (∏ i, u i) ^ 2 * (transfer_derivation_bounds D δ q u / u 0) ^ 7 / u 0 ∈ bounded_multi_indices 400 L := by
    rw [h1]; exact weighted_product_mem_bounded_monomials u hL eva_108 hM first_period_eq 8 (by norm_num)
  have stable_subspace_of_commuting_span : ∀ j, sum_109 (v (u 0)) ≤ sum_109 (v (u j)) := fun j =>
    valuation_comparison_of_local_agreement wed_100 ht hT (hL j) (hL 0) (eva_108 j) (eva_108 0)
      (hmax ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j))
  obtain ⟨exi_136, a0, a1, a2, a3, directional_valuation_bounds⟩ := exponent_gap_dichotomy (fun i => sum_109 (v (u i))) h_loc_14065
  have m1 := stable_subspace_of_commuting_span 1; have dot_product_singleton_words := stable_subspace_of_commuting_span 2; have ad_cube_apply_eq_ad_apply := stable_subspace_of_commuting_span 3
  set n : ℤ := if sum_109 (v (u 1)) = sum_109 (v (u 3)) ∧ sum_109 (v (u 2)) = sum_109 (v (u 3)) then 0 else 1 with hn
  have hn' : (n = 0 ∧ sum_109 (v (u 1)) = sum_109 (v (u 3)) ∧ sum_109 (v (u 2)) = sum_109 (v (u 3))) ∨ n = 1 := by
    rw [hn]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have hf : v (transfer_derivation_bounds D δ q u) ≤ v t ^ (-n + -n) := by
    unfold transfer_derivation_bounds
    refine valuation_gram_form_le e (div_ne_zero (neg_ne_zero.mpr (eva_108 1)) (eva_108 3))
      (div_ne_zero (neg_ne_zero.mpr (eva_108 2)) (eva_108 3))
      (exists_approximation_of_norm_lt ht wed_100 (log_deriv_neg_div_le e (eva_108 1) (eva_108 3)) ?_) (exists_approximation_of_norm_lt ht wed_100 (log_deriv_neg_div_le e (eva_108 2) (eva_108 3)) ?_)
    · split_ifs <;> omega
    · split_ifs <;> omega
  have hb := bounded_rename_monomial_mul_var ht wed_100 (bounded_rename_monomial_mul_var ht wed_100 (bounded_rename_monomial_mul_var ht wed_100 (bounded_rename_monomial_mul_var ht wed_100 (bounded_rename_monomial_mul_var ht wed_100 (bounded_pow ht wed_100 (valuation_le_pow_order ht wed_100 (eva_108 0)) 2)
    (bounded_pow ht wed_100 (valuation_le_pow_order ht wed_100 (eva_108 1)) 2)) (bounded_pow ht wed_100 (valuation_le_pow_order ht wed_100 (eva_108 2)) 2))
    (bounded_pow ht wed_100 (valuation_le_pow_order ht wed_100 (eva_108 3)) 2)) (bounded_pow ht wed_100 hf 7)) (bounded_pow ht wed_100 (valuation_inv_le_zpow ht wed_100 (eva_108 0)) 8)
  rw [← h2] at hb
  have hfin := transfer_valuation_power_bound wed_100 ht hT hXm hX hb
  push_cast at hfin
  refine ⟨by omega, fun h0 => pairwise_congruent_mod_seven (fun i => sum_109 (v (u i))) ?_ ?_ ?_⟩ <;> omega

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem transfer_bound_after_swap (e : RationalMatrixAlgebraConditions D δ q v t) (hT : ∀ g ∈ bounded_multi_indices 400 L, sum_109 (w g) = sum_109 (v g) ∧
    (w g ≤ 1 → v g ≤ 1))
    (u : Fin 4 → F) (eva_108 : ∀ i, u i ≠ 0) (hL : ∀ i, u i ∈ L)
    (hM : u 0 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + exists_integral_adjoint_separator D (u 1 / u 3) * recursive_weight_bound D u / u 2 ∈ L)
    (h_loc_4803 : w (u 2) = n746359 w u) (h_loc_2122 : w (u 3) = n746359 w u)
    (h_loc_14065 : ∃ j, ∀ i, sum_109 (v (u i)) = sum_109 (v (u j)) ∨ sum_109 (v (u j)) + 7 ≤ sum_109 (v (u i)))
    (hX : (∏ i, u i) ^ 2 *
      (u 0 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + exists_integral_adjoint_separator D
          (u 1 / u 3) * recursive_weight_bound D u / u 2) ^ 7 / u 0 ≠ 0) :
    0 ≤ sum_109 (w ((∏ i, u i) ^ 2 *
      (u 0 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + exists_integral_adjoint_separator D
          (u 1 / u 3) * recursive_weight_bound D u / u 2) ^ 7 / u 0)) ∧
    (sum_109 (w ((∏ i, u i) ^ 2 *
      (u 0 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + exists_integral_adjoint_separator D
          (u 1 / u 3) * recursive_weight_bound D u / u 2) ^ 7 / u 0)) = 0 →
      ∀ i j, 7 ∣ sum_109 (v (u i)) - sum_109 (v (u j))) := by
  have wed_100 := e.finite_dimensional_algebra_continuity; have ht := e.ht
  set M := u 0 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + exists_integral_adjoint_separator D
      (u 1 / u 3) * recursive_weight_bound D u / u 2 with h_arg_5284
  have first_period_eq : M ≠ 0 := by
    intro h; apply hX; simp [h]
  have h1 : (∏ i, u i) ^ 2 * M ^ 7 / u 0 = u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) *
      u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * M ^ (7 : ℤ) * u 0 ^ (-((1 : ℕ) : ℤ)) := by
    rw [Fin.prod_univ_four, zpow_neg, zpow_natCast]; simp only [zpow_ofNat]; field_simp
  have h2 : (∏ i, u i) ^ 2 * M ^ 7 / u 0 =
      u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * M ^ 7 * (u 0)⁻¹ ^ 1 := by
    rw [Fin.prod_univ_four]; field_simp
  have hXm : (∏ i, u i) ^ 2 * M ^ 7 / u 0 ∈ bounded_multi_indices 400 L := by
    rw [h1]; exact weighted_product_mem_bounded_monomials u hL eva_108 hM first_period_eq 1 (by norm_num)
  have stable_subspace_of_commuting_span : ∀ j, sum_109 (v (u 2)) ≤ sum_109 (v (u j)) := fun j =>
    valuation_comparison_of_local_agreement wed_100 ht hT (hL j) (hL 2) (eva_108 j) (eva_108 2)
      (h_loc_4803 ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j))
  have h_loc_21585 : ∀ j, sum_109 (v (u 3)) ≤ sum_109 (v (u j)) := fun j =>
    valuation_comparison_of_local_agreement wed_100 ht hT (hL j) (hL 3) (eva_108 j) (eva_108 3)
      (h_loc_2122 ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j))
  obtain ⟨exi_136, a0, a1, a2, a3, directional_valuation_bounds⟩ := exponent_gap_dichotomy (fun i => sum_109 (v (u i))) h_loc_14065
  have m0 := stable_subspace_of_commuting_span 0; have m1 := stable_subspace_of_commuting_span 1; have ad_cube_apply_eq_ad_apply := stable_subspace_of_commuting_span 3; have dot_product_singleton_words := h_loc_21585 2
  have hlo_119 : transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) = gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) (-u 0 / u 3) := by
    simp [transfer_derivation_bounds, Equiv.swap_apply_of_ne_of_ne]
  set n1 : ℤ := if sum_109 (v (u 1)) = sum_109 (v (u 3)) ∧ sum_109 (v (u 0)) = sum_109 (v (u 3)) then 0 else 1 with hn1
  have h_loc_6540 : (n1 = 0 ∧ sum_109 (v (u 1)) = sum_109 (v (u 3)) ∧ sum_109 (v (u 0)) = sum_109 (v (u 3))) ∨ n1 = 1 := by
    rw [hn1]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  set power_growth_estimate_of_le_pow : ℤ := if sum_109 (v (u 1)) = sum_109 (v (u 3)) then 0 else 1 with hn2
  have h_loc_10648 : (power_growth_estimate_of_le_pow = 0 ∧ sum_109 (v (u 1)) = sum_109 (v (u 3))) ∨ power_growth_estimate_of_le_pow = 1 := by
    rw [hn2]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  set polynomial_bound_by_sixth_power : ℤ := if sum_109 (v (u 0)) = sum_109 (v (u 1)) then 0 else 1 with hn3
  have h_loc_17267 : (polynomial_bound_by_sixth_power = 0 ∧ sum_109 (v (u 0)) = sum_109 (v (u 1))) ∨ polynomial_bound_by_sixth_power = 1 := by
    rw [hn3]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have hf : v (transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2)) ≤ v t ^ (-n1 + -n1) := by
    rw [hlo_119]
    refine valuation_gram_form_le e (div_ne_zero (neg_ne_zero.mpr (eva_108 1)) (eva_108 3))
      (div_ne_zero (neg_ne_zero.mpr (eva_108 0)) (eva_108 3))
      (exists_approximation_of_norm_lt ht wed_100 (log_deriv_neg_div_le e (eva_108 1) (eva_108 3)) ?_) (exists_approximation_of_norm_lt ht wed_100 (log_deriv_neg_div_le e (eva_108 0) (eva_108 3)) ?_)
    · split_ifs <;> omega
    · split_ifs <;> omega
  have pol_110 : v (u 0 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2) ≤
      v t ^ (sum_109 (v (u 0)) + (-n1 + -n1) + 2 * -sum_109 (v (u 2))) := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact bounded_rename_monomial_mul_var ht wed_100 (bounded_rename_monomial_mul_var ht wed_100 (valuation_le_pow_order ht wed_100 (eva_108 0)) hf) (bounded_pow ht wed_100 (valuation_inv_le_zpow ht wed_100 (eva_108 2)) 2)
  have length_condition : v (recursive_weight_bound D u) ≤ v t ^ (-polynomial_bound_by_sixth_power) := by
    unfold recursive_weight_bound
    refine bounded_aeval_int ht wed_100 (log_deriv_div_le e (eva_108 0) (eva_108 1)) (log_deriv_div_le e (eva_108 2) (eva_108 3)) le_rfl ?_
    split_ifs <;> omega
  have polynomial_relation_iff : v (exists_integral_adjoint_separator D (u 1 / u 3) * recursive_weight_bound D u / u 2) ≤ v t ^ (-power_growth_estimate_of_le_pow + -polynomial_bound_by_sixth_power + -sum_109 (v (u 2))) := by
    rw [div_eq_mul_inv]
    exact bounded_rename_monomial_mul_var ht wed_100 (bounded_rename_monomial_mul_var ht wed_100 (log_deriv_div_le e (eva_108 1) (eva_108 3)) length_condition) (valuation_inv_le_zpow ht wed_100 (eva_108 2))
  have hE := bounded_aeval_int ht wed_100 pol_110 polynomial_relation_iff (min_le_left _ _) (min_le_right _ _)
  rw [← h_arg_5284] at hE
  have hb := bounded_rename_monomial_mul_var ht wed_100 (bounded_rename_monomial_mul_var ht wed_100 (bounded_rename_monomial_mul_var ht wed_100 (bounded_rename_monomial_mul_var ht wed_100 (bounded_rename_monomial_mul_var ht wed_100 (bounded_pow ht wed_100 (valuation_le_pow_order ht wed_100 (eva_108 0)) 2)
    (bounded_pow ht wed_100 (valuation_le_pow_order ht wed_100 (eva_108 1)) 2)) (bounded_pow ht wed_100 (valuation_le_pow_order ht wed_100 (eva_108 2)) 2))
    (bounded_pow ht wed_100 (valuation_le_pow_order ht wed_100 (eva_108 3)) 2)) (bounded_pow ht wed_100 hE 7)) (bounded_pow ht wed_100 (valuation_inv_le_zpow ht wed_100 (eva_108 0)) 1)
  rw [← h2] at hb
  have hfin := transfer_valuation_power_bound wed_100 ht hT hXm hX hb
  push_cast at hfin
  refine ⟨by omega, fun h0 => pairwise_congruent_mod_seven (fun i => sum_109 (v (u i))) ?_ ?_ ?_⟩ <;> omega

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem transfer_bound_of_nonzero_sum (e : RationalMatrixAlgebraConditions D δ q v t) (hT : ∀ g ∈ bounded_multi_indices 400 L, sum_109 (w g) = sum_109 (v g) ∧
    (w g ≤ 1 → v g ≤ 1))
    (u : Fin 4 → F) (eva_108 : ∀ i, u i ≠ 0) (hsum : ∑ i, u i = 0) (hei_103 : u 0 + u 1 ≠ 0)
        (hL : ∀ i, u i ∈ L)
    (h_loc_12253 : u 0 + u 1 ∈ L) (hM : valuation_test_element D δ q u ∈ L) (hN : SquareCornerBounds D w u)
    (h_loc_14065 : ∃ j, ∀ i, sum_109 (v (u i)) = sum_109 (v (u j)) ∨ sum_109 (v (u j)) + 7 ≤ sum_109 (v (u i)))
    (hX : (∏ i, u i) ^ 2 * (valuation_test_element D δ q u / u 0) ^ 7 / u 0 ≠ 0) :
    0 ≤ sum_109 (w ((∏ i, u i) ^ 2 * (valuation_test_element D δ q u / u 0) ^ 7 / u 0)) ∧
    (sum_109 (w ((∏ i, u i) ^ 2 * (valuation_test_element D δ q u / u 0) ^ 7 / u 0)) = 0 →
      ∀ i j, 7 ∣ sum_109 (v (u i)) - sum_109 (v (u j))) := by
  have wed_100 := e.finite_dimensional_algebra_continuity; have ht := e.ht
  obtain ⟨-, hn1, hn3⟩ := hN
  have first_period_eq : valuation_test_element D δ q u ≠ 0 := by
    intro h; apply hX; simp [h]
  have h1 : (∏ i, u i) ^ 2 * (valuation_test_element D δ q u / u 0) ^ 7 / u 0 = u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) *
      u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * valuation_test_element D δ q u ^ (7 : ℤ) * u 0 ^ (-((8 : ℕ) : ℤ)) := by
    rw [Fin.prod_univ_four, zpow_neg, zpow_natCast]; simp only [zpow_ofNat]; field_simp
  have h2 : (∏ i, u i) ^ 2 * (valuation_test_element D δ q u / u 0) ^ 7 / u 0 =
      u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * valuation_test_element D δ q u ^ 7 * (u 0)⁻¹ ^ 8 := by
    rw [Fin.prod_univ_four]; field_simp
  have hXm : (∏ i, u i) ^ 2 * (valuation_test_element D δ q u / u 0) ^ 7 / u 0 ∈ bounded_multi_indices 400 L := by
    rw [h1]; exact weighted_product_mem_bounded_monomials u hL eva_108 hM first_period_eq 8 (by norm_num)
  obtain ⟨exi_136, a0, a1, a2, a3, directional_valuation_bounds⟩ := exponent_gap_dichotomy (fun i => sum_109 (v (u i))) h_loc_14065
  rw [Fin.sum_univ_four] at hsum
  have hw01 : w (u 0) = w (u 1) := by
    have := w.map_sub_eq_of_lt_right hn1
    rwa [add_sub_cancel_right] at this
  have h_loc_20288 : w (u 2) = w (u 3) := by
    have h23 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    have : w (u 2 + u 3) < w (u 3) := by rw [h23, Valuation.map_neg]; exact hn3
    have := w.map_sub_eq_of_lt_right this
    rwa [add_sub_cancel_right] at this
  have h_loc_17818 := symplectic_transform_formula hT (hL 0) (hL 1) hw01
  have h_mem_1088 := symplectic_transform_formula hT (hL 2) (hL 3) h_loc_20288
  have s1 := valuation_comparison_of_local_agreement wed_100 ht hT h_loc_12253 (hL 1) hei_103 (eva_108 1) hn1.le
  have mul_vec_eq_zero_of_det_ne_zero := valuation_comparison_of_local_agreement wed_100 ht hT h_loc_12253 (hL 3) hei_103 (eva_108 3) hn3.le
  set s := sum_109 (v (u 0 + u 1))
  set number_field_pair_height : ℤ := if sum_109 (v (u 1)) = sum_109 (v (u 3)) then 0 else 1 with h_ne_zero_562
  have h_loc_9599 : (number_field_pair_height = 0 ∧ sum_109 (v (u 1)) = sum_109 (v (u 3))) ∨ number_field_pair_height = 1 := by
    rw [h_ne_zero_562]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  set nb : ℤ := if s = sum_109 (v (u 3)) then 0 else 1 with hnb
  set h_loc_20774 : ℤ := if sum_109 (v (u 1)) = sum_109 (v (u 3)) ∧ s = sum_109 (v (u 3)) then 0 else 1 with h_loc_12245
  have h_loc_860 : (h_loc_20774 = 0 ∧ sum_109 (v (u 1)) = sum_109 (v (u 3)) ∧ s = sum_109 (v (u 3))) ∨ h_loc_20774 = 1 := by
    rw [h_loc_12245]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have analytic_polynomial_condition_of_special_linear : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero hei_103 (eva_108 3)
  have h_loc_10578 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (eva_108 1)) (eva_108 3)
  have hvb : v ((u 0 + u 1) / u 3) ≤ v t ^ (s - sum_109 (v (u 3))) := by
    have := valuation_le_pow_order ht wed_100 analytic_polynomial_condition_of_special_linear; rwa [sum_compl_coordinates_map_div wed_100 ht hei_103 (eva_108 3)] at this
  have h_le_1665 : v (exists_integral_adjoint_separator D (-u 1 / u 3)) ≤ v t ^ (-number_field_pair_height) := log_deriv_neg_div_le e (eva_108 1) (eva_108 3)
  have h_le_4979 : v (exists_integral_adjoint_separator D ((u 0 + u 1) / u 3)) ≤ v t ^ (-nb) := log_deriv_div_le e hei_103 (eva_108 3)
  have hf : v (gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤ v t ^ (-h_loc_20774 + -h_loc_20774) := by
    refine valuation_gram_form_le e h_loc_10578 analytic_polynomial_condition_of_special_linear (exists_approximation_of_norm_lt ht wed_100 h_le_1665 ?_) (exists_approximation_of_norm_lt ht wed_100 h_le_4979 ?_)
    · simp only [h_loc_12245, h_ne_zero_562]; split_ifs <;> omega
    · simp only [h_loc_12245, hnb]; split_ifs <;> omega
  have hnum := bounded_aeval_int ht wed_100 (bounded_rename_monomial_mul_var ht wed_100 (bounded_pow ht wed_100 hvb 2) hf)
    (bounded_rename_monomial_mul_var ht wed_100 (bounded_rename_monomial_mul_var ht wed_100 hvb h_le_1665) (polynomial_sum_range_bound ht wed_100 h_le_4979 h_le_1665 (c := -h_loc_20774)
             (by simp only [h_loc_12245, hnb]; split_ifs <;> omega)
      (by simp only [h_loc_12245, h_ne_zero_562]; split_ifs <;> omega))) (min_le_left _ _) (min_le_right _ _)
  have h1b : 1 + (u 0 + u 1) / u 3 = -u 2 / u 3 := by
    rw [eq_div_iff (eva_108 3), add_mul, div_mul_cancel₀ _ (eva_108 3)]; linear_combination hsum
  have h_loc_11954 : v (1 + (u 0 + u 1) / u 3) = 1 := by
    rw [h1b, transfer_of_surjective_reindexing wed_100 ht (div_ne_zero (neg_ne_zero.mpr (eva_108 2)) (eva_108 3)),
      order_neg_div wed_100 ht (eva_108 2) (eva_108 3), h_mem_1088, sub_self, zpow_zero]
  have hA : v (valuation_test_element D δ q u) ≤ v t ^ (min (2 * (s - sum_109 (v (u 3))) + (-h_loc_20774 + -h_loc_20774))
      (s - sum_109 (v (u 3)) + -number_field_pair_height + -h_loc_20774)) := by
    unfold valuation_test_element
    simp only
    rw [map_div₀, map_pow, h_loc_11954, one_pow, div_one]
    push_cast at hnum
    exact hnum
  have hb := bounded_rename_monomial_mul_var ht wed_100 (bounded_rename_monomial_mul_var ht wed_100 (bounded_rename_monomial_mul_var ht wed_100 (bounded_rename_monomial_mul_var ht wed_100 (bounded_rename_monomial_mul_var ht wed_100 (bounded_pow ht wed_100 (valuation_le_pow_order ht wed_100 (eva_108 0)) 2)
    (bounded_pow ht wed_100 (valuation_le_pow_order ht wed_100 (eva_108 1)) 2)) (bounded_pow ht wed_100 (valuation_le_pow_order ht wed_100 (eva_108 2)) 2))
    (bounded_pow ht wed_100 (valuation_le_pow_order ht wed_100 (eva_108 3)) 2)) (bounded_pow ht wed_100 hA 7)) (bounded_pow ht wed_100 (valuation_inv_le_zpow ht wed_100 (eva_108 0)) 8)
  rw [← h2] at hb
  have hfin := transfer_valuation_power_bound wed_100 ht hT hXm hX hb
  push_cast at hfin
  refine ⟨by omega, fun h0 => pairwise_congruent_mod_seven (fun i => sum_109 (v (u i))) ?_ ?_ ?_⟩ <;> omega

end

end valuation_constraint_of_exponent_gap

theorem valuation_constraint_of_exponent_gap : uniformizer_condition_1 := by
  intro K F _ _ _ _ _ D u h_loc_22023 S q0 q hB hF0 hF h_loc_14065 d k h_arg_5042 h_loc_21909
  obtain ⟨v, hPl, ⟨t, ht⟩, hD, h_le_4556, h_loc_8922⟩ := h_arg_5042
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero
  have e : valuation_constraint_of_exponent_gap.RationalMatrixAlgebraConditions D (S.δ d) (q d) v t :=
    { finite_dimensional_algebra_continuity := hPl.1, ht := ht, hD := hD, hδ := fun g => (h_le_4556 g).1, hq := fun g => (h_le_4556 g).2,
      two := by
        rw [valuation_constraint_of_exponent_gap.transfer_of_surjective_reindexing hPl.1 ht h2]
        have := hPl.2 2
        rw [map_ofNat] at this
        rw [this, zpow_zero] }
  set L := exists_finite_bihomogeneous_relations D (S.δ d) u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
    fun σ => valuation_parameters D (S.δ d) (q d) (u ∘ σ) with h_loc_21268
  have hT : ∀ g ∈ bounded_multi_indices 400 L, sum_109 (S.w d g) = sum_109 (v g) ∧ (S.w d g ≤ 1 → v g ≤ 1) := h_loc_8922
  have h_loc_4062 : ∀ i, u i ∈ L := by
    intro i
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))))
  have hL2 : ∀ i j, u i + u j ∈ L := by
    intro i j
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩)))
  have period_coordinates_2 : ∀ σ : Equiv.Perm (Fin 4), ∀ x ∈ valuation_parameters D (S.δ d) (q d) (u ∘ σ), x ∈ L := by
    intro σ x hx
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨σ, by simp, hx⟩)
  have h_loc_12986 := h_loc_14065 v hPl ⟨t, ht⟩
  obtain ⟨derivation_coordinate_eq_sum, -, hj1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v
      (u i))
  have h_loc_8503 : ∀ i, sum_109 (v (u i)) = sum_109 (v (u derivation_coordinate_eq_sum)) ∨ sum_109 (v (u derivation_coordinate_eq_sum)) + 7 ≤ sum_109 (v (u i)) := by
    intro i; have := h_loc_12986 i; simp only [valuation_pow_degree_le_of_total_degree_le, n746359, hj1] at this; omega
  obtain ⟨eventually_eq_of_equal_invariants, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.w d
      (u i))
  unfold integral_field_realization_norm_of_coords at h_loc_21909 ⊢
  split_ifs at h_loc_21909 ⊢ with hc
  · obtain ⟨-, hIs⟩ := hc.choose_spec
    set σ := hc.choose.1
    set E := hc.choose.2
    have hne' : ∀ i, (u ∘ σ) i ≠ 0 := fun i => h_loc_22023.ne _
    have hL' : ∀ i, (u ∘ σ) i ∈ L := fun i => h_loc_4062 _
    have hsum' : ∑ i, (u ∘ σ) i = 0 := (Equiv.sum_comp σ u).trans h_loc_22023.eq
    have h_ne_zero_1021 : (u ∘ σ) 0 + (u ∘ σ) 1 ≠ 0 := h_loc_22023.off _ _ (σ.injective.ne (by decide))
    have h_exists_116 : ∃ j, ∀ i, sum_109 (v ((u ∘ σ) i)) = sum_109 (v ((u ∘ σ) j)) ∨
        sum_109 (v ((u ∘ σ) j)) + 7 ≤ sum_109 (v ((u ∘ σ) i)) :=
      ⟨σ.symm derivation_coordinate_eq_sum, fun i => by simp only [Function.comp, Equiv.apply_symm_apply]; exact h_loc_8503 (σ i)⟩
    have hX : (∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0 ≠ 0 := by
      intro h; apply h_loc_21909; simp only [exists_fixed_tripotent_of_idempotent]; rw [h]; simp
    have key : 0 ≤ sum_109 (S.w d ((∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0)) ∧
        (sum_109 (S.w d ((∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0)) = 0 →
          ∀ i j, 7 ∣ sum_109 (v ((u ∘ σ) i)) - sum_109 (v ((u ∘ σ) j))) := by
      rcases hIs with ⟨hN, hE⟩ | ⟨-, ⟨hmax, hE⟩ | ⟨-, par_101, thr_100, hE⟩⟩
      · rw [hE] at hX ⊢
        exact valuation_constraint_of_exponent_gap.transfer_bound_of_nonzero_sum e hT _ hne' hsum' h_ne_zero_1021 hL' (hL2 _ _) (period_coordinates_2 σ _
            (by simp [valuation_parameters])) hN h_exists_116 hX
      · rw [hE] at hX ⊢
        exact valuation_constraint_of_exponent_gap.transfer_bound_at_maximum e hT _ hne' hL' (period_coordinates_2 σ _ (by simp [valuation_parameters])) hmax h_exists_116 hX
      · rw [hE] at hX ⊢
        exact valuation_constraint_of_exponent_gap.transfer_bound_after_swap e hT _ hne' hL' (period_coordinates_2 σ _ (by simp [valuation_parameters])) par_101 thr_100 h_exists_116 hX
    have h_loc_6260 : sum_109 (exists_fixed_tripotent_of_idempotent (S.w d) (u ∘ σ) E) =
        7 * sum_109 (S.w d ((∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0)) := by
      unfold exists_fixed_tripotent_of_idempotent; rw [valuation_constraint_of_exponent_gap.sum_compl_coordinates_pow]; push_cast; ring
    rw [h_loc_6260]
    refine ⟨by omega, fun h0 i => ?_⟩
    have := key.2 (by omega) (σ.symm i) (σ.symm eventually_eq_of_equal_invariants)
    simp only [Function.comp, Equiv.apply_symm_apply] at this
    unfold valuation_pow_degree_le_of_total_degree_le n746359
    rw [hj0, (hT _ (valuation_constraint_of_exponent_gap.prod_beta_mem_span (h_loc_4062 i))).1, (hT _ (valuation_constraint_of_exponent_gap.prod_beta_mem_span (h_loc_4062 eventually_eq_of_equal_invariants))).1]
    exact this
  · exact absurd rfl h_loc_21909

end w_arith.LevelSeven_1
