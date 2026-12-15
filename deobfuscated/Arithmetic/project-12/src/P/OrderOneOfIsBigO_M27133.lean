import P.FieldValuedPoint_M60413

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom Polynomial Equiv
open Classical

namespace polynomial_valuation_condition_holds_3

theorem order_coe_eq_neg_snd (x : Multiplicative (ℝ ×ₗ ℤ)) :
    sum_109 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [sum_109]

theorem sum_compl_eq_zero_of_nonneg : sum_109 (0 : Γ) = 0 := by simp [sum_109]

theorem order_one_of_is_big_o : sum_109 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, order_coe_eq_neg_snd]; simp

theorem mul_103 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : sum_109 (a * b) = sum_109 a + sum_109 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, order_coe_eq_neg_snd, order_coe_eq_neg_snd, order_coe_eq_neg_snd, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem sum_104 (a : Γ) : sum_109 a⁻¹ = -sum_109 a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [sum_compl_eq_zero_of_nonneg]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  rw [← WithZero.coe_inv, order_coe_eq_neg_snd, order_coe_eq_neg_snd]
  simp

theorem sum_compl_coordinates_mul_nonneg_1 {a b : Γ} (ha : 0 ≤ sum_109 a) (hb : 0 ≤ sum_109 b) : 0 ≤ sum_109 (a * b) := by
  rcases eq_or_ne a 0 with rfl | h1
  · simp [sum_compl_eq_zero_of_nonneg]
  rcases eq_or_ne b 0 with rfl | h2
  · simp [sum_compl_eq_zero_of_nonneg]
  rw [mul_103 h1 h2]; omega

theorem order_mul_nonpos {a b : Γ} (ha : sum_109 a ≤ 0) (hb : sum_109 b ≤ 0) : sum_109 (a * b) ≤ 0 := by
  rcases eq_or_ne a 0 with rfl | h1
  · simp [sum_compl_eq_zero_of_nonneg]
  rcases eq_or_ne b 0 with rfl | h2
  · simp [sum_compl_eq_zero_of_nonneg]
  rw [mul_103 h1 h2]; omega

theorem sum_compl_coordinates_pow_nonneg_1 {a : Γ} (ha : 0 ≤ sum_109 a) (n : ℕ) : 0 ≤ sum_109 (a ^ n) := by
  induction n with
  | zero => simp [order_one_of_is_big_o]
  | succ n ih => rw [pow_succ]; exact sum_compl_coordinates_mul_nonneg_1 ih ha

theorem order_pow_nonpos {a : Γ} (ha : sum_109 a ≤ 0) (n : ℕ) : sum_109 (a ^ n) ≤ 0 := by
  induction n with
  | zero => simp [order_one_of_is_big_o]
  | succ n ih => rw [pow_succ]; exact order_mul_nonpos ih ha

theorem order_div_nonneg {a b : Γ} (ha : 0 ≤ sum_109 a) (hb : sum_109 b ≤ 0) : 0 ≤ sum_109 (a / b) := by
  rw [div_eq_mul_inv]; exact sum_compl_coordinates_mul_nonneg_1 ha (by rw [sum_104]; omega)

theorem order_div_nonpos {a b : Γ} (ha : sum_109 a ≤ 0) (hb : 0 ≤ sum_109 b) : sum_109 (a / b) ≤ 0 := by
  rw [div_eq_mul_inv]; exact order_mul_nonpos ha (by rw [sum_104]; omega)

theorem sum_compl_max_nonneg {a b : Γ} (ha : 0 ≤ sum_109 a) (hb : 0 ≤ sum_109 b) : 0 ≤ sum_109 (max a b) := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem order_max_nonpos {a b : Γ} (ha : sum_109 a ≤ 0) (hb : sum_109 b ≤ 0) : sum_109 (max a b) ≤ 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem order_min_nonneg {a b : Γ} (ha : 0 ≤ sum_109 a) (hb : 0 ≤ sum_109 b) : 0 ≤ sum_109 (min a b) := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem order_min_nonpos {a b : Γ} (ha : sum_109 a ≤ 0) (hb : sum_109 b ≤ 0) : sum_109 (min a b) ≤ 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem bot_eq_zero_1 : (⊥ : Γ) = 0 := le_antisymm bot_le zero_le

theorem order_sup_nonneg_1 {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, 0 ≤ sum_109 (f i)) :
    0 ≤ sum_109 (s.sup f) :=
  Finset.sup_induction (p := fun a => 0 ≤ sum_109 a) (by rw [bot_eq_zero_1]; simp [sum_compl_eq_zero_of_nonneg])
    (fun _ ha _ hb => sum_compl_max_nonneg ha hb) (fun i _ => h i)

theorem order_sup_nonpos {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, sum_109 (f i) ≤ 0) :
    sum_109 (s.sup f) ≤ 0 :=
  Finset.sup_induction (p := fun a => sum_109 a ≤ 0) (by rw [bot_eq_zero_1]; simp [sum_compl_eq_zero_of_nonneg])
    (fun _ ha _ hb => order_max_nonpos ha hb) (fun i _ => h i)

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def U (R : Subalgebra K F) (x : F) : Prop := x ∈ R ∧ x⁻¹ ∈ R

variable {R : Subalgebra K F}

theorem unit_mul_1 {x y : F} (hx : U R x) (hy : U R y) : U R (x * y) :=
  ⟨mul_mem hx.1 hy.1, by rw [mul_inv]; exact mul_mem hx.2 hy.2⟩

theorem exists_right_inverse {x : F} (hx : U R x) : U R x⁻¹ := ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

theorem unit_condition_div {x y : F} (hx : U R x) (hy : U R y) : U R (x / y) := by
  rw [div_eq_mul_inv]; exact unit_mul_1 hx (exists_right_inverse hy)

theorem point_valuation_neg {x : F} (hx : U R x) : U R (-x) :=
  ⟨neg_mem hx.1, by rw [inv_neg]; exact neg_mem hx.2⟩

theorem admissible_pow {x : F} (hx : U R x) (n : ℕ) : U R (x ^ n) :=
  ⟨pow_mem hx.1 n, by rw [← inv_pow]; exact pow_mem hx.2 n⟩

theorem two_is_unit : U R (2 : F) :=
  ⟨by have := R.algebraMap_mem (2 : K); rwa [map_ofNat] at this,
    by have := R.algebraMap_mem (2⁻¹ : K); rwa [map_inv₀, map_ofNat] at this⟩

def analytic_ideal_condition_1 (R : Subalgebra K F) (v : Fin 4 → F) : Prop := ∀ i j, U R (v i) ∧ U R (v i + v j)

theorem analytic_ideal_comp_perm {v : Fin 4 → F} (h : analytic_ideal_condition_1 R v) (σ : Equiv.Perm (Fin 4)) : analytic_ideal_condition_1 R (v ∘ σ) :=
  fun i j => h (σ i) (σ j)

theorem ideal_condition_swap {v : Fin 4 → F} (h : analytic_ideal_condition_1 R v) (i : Fin 3) : analytic_ideal_condition_1 R (mul_eq_map_inv_of_inv_eq i v) :=
  analytic_ideal_comp_perm h _

theorem ideal_condition_swap_blocks {v : Fin 4 → F} (h : analytic_ideal_condition_1 R v) : analytic_ideal_condition_1 R (exi_116 v) := by
  have key : ∀ i, ∃ j, exi_116 v i = v j := by
    intro i; fin_cases i
    exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  intro i j
  obtain ⟨a, ha⟩ := key i
  obtain ⟨b, hb⟩ := key j
  rw [ha, hb]; exact h a b

variable {D : Derivation K F F} {δ q : F → F}

theorem adjoint_mem (hD : ∀ g ∈ R, D g ∈ R) {g : F} (hg : U R g) : w_arith.LevelSeven_1.exists_integral_adjoint_separator D g ∈ R := by
  unfold w_arith.LevelSeven_1.exists_integral_adjoint_separator; rw [div_eq_mul_inv]; exact mul_mem (hD g hg.1) hg.2

theorem automorphy_factor_mem_1 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) {g h : F} (hg : U R g)
    (hh : U R h) : w_arith.LevelSeven_1.sec_103 D δ g h ∈ R := by
  unfold w_arith.LevelSeven_1.sec_103 w_arith.PolyValuations.symbol
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_mem (mul_mem (sub_mem (mul_mem (hδ g hg.1) (hD h hh.1))
    (mul_mem (hδ h hh.1) (hD g hg.1))) (unit_mul_1 hg hh).2) two_is_unit.2

theorem frame_div_pow_mem (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    {g h : F} (hg : U R g) (hh : U R h) : w_arith.LevelSeven_1.gram_form_eq_quadratic_of_sum D δ q g h ∈ R := by
  unfold w_arith.LevelSeven_1.gram_form_eq_quadratic_of_sum
  have e1 : q g / g ^ 2 ∈ R := by rw [div_eq_mul_inv]; exact mul_mem (hq g hg.1) (admissible_pow hg 2).2
  have e2 : q h / h ^ 2 ∈ R := by rw [div_eq_mul_inv]; exact mul_mem (hq h hh.1) (admissible_pow hh 2).2
  have a := automorphy_factor_mem_1 hD hδ hg hh
  have b := adjoint_mem hD hg
  have c := adjoint_mem hD hh
  exact add_mem (add_mem (add_mem (pow_mem a 2) (mul_mem e1 (pow_mem c 2)))
    (mul_mem e2 (pow_mem b 2))) (mul_mem b c)

variable {w : Valuation F Γ}

theorem order_unit_eq_zero (hw : ∀ g ∈ R, 0 ≤ sum_109 (w g)) {x : F} (hx : U R x) : sum_109 (w x) = 0 := by
  have h1 := hw x hx.1
  have h2 := hw _ hx.2
  rw [map_inv₀, sum_104] at h2; omega

end

end polynomial_valuation_condition_holds_3

namespace polynomial_valuation_condition_holds_3

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R : Subalgebra K F}
  {D : Derivation K F F} {δ q : F → F} {w : Valuation F Γ} {v : Fin 4 → F}

theorem div_mem_of_unit {x y : F} (hx : x ∈ R) (hy : U R y) : x / y ∈ R := by
  rw [div_eq_mul_inv]; exact mul_mem hx hy.2

theorem tuple_height_order_zero (hw : ∀ g ∈ R, 0 ≤ sum_109 (w g)) (wed_100 : analytic_ideal_condition_1 R v) : sum_109 (n746359 w v) = 0 := by
  unfold w_arith.PolyValuations.n746359
  have h1 := order_sup_nonneg_1 Finset.univ (fun i => w (v i)) fun i => (order_unit_eq_zero hw (wed_100 i i).1).ge
  have h2 := order_sup_nonpos Finset.univ (fun i => w (v i)) fun i => (order_unit_eq_zero hw (wed_100 i i).1).le
  omega

theorem height_order_eq_zero (hw : ∀ g ∈ R, 0 ≤ sum_109 (w g)) (wed_100 : analytic_ideal_condition_1 R v) : sum_109 (scaled_from_cols_weight_le w v) = 0 := by
  unfold w_arith.PolyValuations.scaled_from_cols_weight_le
  have a : ∀ i, sum_109 (w (v i)) = 0 := fun i => order_unit_eq_zero hw (wed_100 i i).1
  have n := tuple_height_order_zero hw wed_100
  have h1 := order_div_nonneg (order_min_nonneg (sum_compl_max_nonneg (a 0).ge (a 1).ge) (sum_compl_max_nonneg (a 2).ge (a 3).ge)) n.le
  have h2 := order_div_nonpos (order_min_nonpos (order_max_nonpos (a 0).le (a 1).le) (order_max_nonpos (a 2).le (a 3).le)) n.ge
  omega

theorem pair_value_order_nonneg (hD : ∀ g ∈ R, D g ∈ R) (hw : ∀ g ∈ R, 0 ≤ sum_109 (w g)) (wed_100 : analytic_ideal_condition_1 R v) (i j : Fin 4) :
    0 ≤ sum_109 (w_arith.LevelSeven_1.pp D w v i j) := by
  unfold w_arith.LevelSeven_1.pp
  exact order_div_nonneg (hw _ (mul_mem (mul_mem (wed_100 i i).1.1 (wed_100 j j).1.1)
    (pow_mem (adjoint_mem hD (unit_condition_div (wed_100 i i).1 (wed_100 j j).1)) 7))) (order_pow_nonpos (tuple_height_order_zero hw wed_100).le 2)

theorem derivative_height_order_nonneg (hD : ∀ g ∈ R, D g ∈ R) (hw : ∀ g ∈ R, 0 ≤ sum_109 (w g)) (wed_100 : analytic_ideal_condition_1 R v) :
    0 ≤ sum_109 (w_arith.LevelSeven_1.f670928 D w v) := by
  unfold w_arith.LevelSeven_1.f670928
  exact order_sup_nonneg_1 _ _ fun c => pair_value_order_nonneg hD hw wed_100 c.1 c.2

theorem level_seven_order_nonneg (hD : ∀ g ∈ R, D g ∈ R) (hw : ∀ g ∈ R, 0 ≤ sum_109 (w g)) (wed_100 : analytic_ideal_condition_1 R v) :
    0 ≤ sum_109 (w_arith.LevelSeven_1.o153732 D w v) := by
  unfold w_arith.LevelSeven_1.o153732
  exact sum_compl_max_nonneg (pair_value_order_nonneg hD hw wed_100 0 1) (pair_value_order_nonneg hD hw wed_100 2 3)

theorem jacobian_order_nonneg (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ sum_109 (w g))
    (wed_100 : analytic_ideal_condition_1 R v) : 0 ≤ sum_109 (w_arith.LevelSeven_1.jacobian_matrix_identity D w δ v) := by
  unfold w_arith.LevelSeven_1.jacobian_matrix_identity
  exact order_div_nonneg (hw _ (mul_mem (prod_mem fun i _ => (wed_100 i i).1.1)
    (pow_mem (automorphy_factor_mem_1 hD hδ (unit_condition_div (wed_100 1 1).1 (wed_100 3 3).1) (unit_condition_div (wed_100 2 2).1 (wed_100 3 3).1)) 7)))
    (order_pow_nonpos (tuple_height_order_zero hw wed_100).le 4)

theorem distinguished_element_mem (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (wed_100 : analytic_ideal_condition_1 R v) :
    w_arith.LevelSeven_1.distinguished_field_element_5 D δ v ∈ R := by
  unfold w_arith.LevelSeven_1.distinguished_field_element_5
  exact div_mem_of_unit (mul_mem (wed_100 0 1).2.1
    (automorphy_factor_mem_1 hD hδ (unit_condition_div (wed_100 1 1).1 (wed_100 3 3).1) (unit_condition_div (wed_100 0 1).2 (wed_100 3 3).1)))
    (unit_mul_1 (wed_100 1 1).1 (wed_100 3 3).1)

theorem threshold_order_nonneg (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ sum_109 (w g))
    (wed_100 : analytic_ideal_condition_1 R v) : 0 ≤ sum_109 (w_arith.LevelSeven_1.valuation_threshold_1 D w δ v) := by
  unfold w_arith.LevelSeven_1.valuation_threshold_1
  split_ifs
  · exact sum_compl_coordinates_mul_nonneg_1 (hw _ (mul_mem (prod_mem fun i _ => (wed_100 i i).1.1)
      (pow_mem (distinguished_element_mem hD hδ wed_100) 7))) (sum_compl_coordinates_pow_nonneg_1 (tuple_height_order_zero hw wed_100).ge 3)
  · exact jacobian_order_nonneg hD hδ hw wed_100
  · exact jacobian_order_nonneg hD hδ hw (ideal_condition_swap_blocks wed_100)

theorem strict_product_order_nonneg (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ sum_109 (w g))
    (wed_100 : analytic_ideal_condition_1 R v) : 0 ≤ sum_109 (w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ v) := by
  unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
  have e := derivative_height_order_nonneg hD hw wed_100
  have n := level_seven_order_nonneg hD hw wed_100
  have s := height_order_eq_zero hw wed_100
  have j := threshold_order_nonneg hD hδ hw wed_100
  have a : sum_109 (w (v 0 + v 1)) = 0 := order_unit_eq_zero hw (wed_100 0 1).2
  have m := tuple_height_order_zero hw wed_100
  exact sum_compl_max_nonneg (sum_compl_max_nonneg (sum_compl_coordinates_pow_nonneg_1 (sum_compl_coordinates_mul_nonneg_1 e n) 7)
    (sum_compl_coordinates_pow_nonneg_1 (order_div_nonneg (sum_compl_coordinates_mul_nonneg_1 (sum_compl_coordinates_pow_nonneg_1 (order_div_nonneg a.ge m.le) 7) (sum_compl_coordinates_pow_nonneg_1 e 2)) (order_pow_nonpos s.le 5)) 7))
    (sum_compl_max_nonneg (sum_compl_coordinates_mul_nonneg_1 (sum_compl_coordinates_pow_nonneg_1 (sum_compl_coordinates_mul_nonneg_1 s.ge e) 6) (sum_compl_coordinates_pow_nonneg_1 j 8)) (sum_compl_coordinates_pow_nonneg_1 j 14))

theorem comparison_order_nonneg (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ sum_109 (w g))
    (wed_100 : analytic_ideal_condition_1 R v) : 0 ≤ sum_109 (w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ v) := by
  unfold w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons
  split_ifs
  · exact strict_product_order_nonneg hD hδ hw (ideal_condition_swap wed_100 _)
  · exact sum_compl_coordinates_pow_nonneg_1 (sum_compl_max_nonneg (derivative_height_order_nonneg hD hw wed_100) (order_sup_nonneg_1 _ _ fun _ => jacobian_order_nonneg hD hδ hw (analytic_ideal_comp_perm wed_100 _))) 14

theorem transfer_derivation_mem (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (wed_100 : analytic_ideal_condition_1 R v) : w_arith.LevelSeven_1.transfer_derivation_bounds D δ q v ∈ R := by
  unfold w_arith.LevelSeven_1.transfer_derivation_bounds
  exact frame_div_pow_mem hD hδ hq (unit_condition_div (point_valuation_neg (wed_100 1 1).1) (wed_100 3 3).1)
    (unit_condition_div (point_valuation_neg (wed_100 2 2).1) (wed_100 3 3).1)

theorem test_element_mem (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (wed_100 : analytic_ideal_condition_1 R v) (hs : v 0 + v 1 + v 2 + v 3 = 0) (h3 : v 3 ≠ 0) :
    w_arith.LevelSeven_1.valuation_test_element D δ q v ∈ R := by
  have hb : U R ((v 0 + v 1) / v 3) := unit_condition_div (wed_100 0 1).2 (wed_100 3 3).1
  have hU : U R (-v 1 / v 3) := unit_condition_div (point_valuation_neg (wed_100 1 1).1) (wed_100 3 3).1
  have e : 1 + (v 0 + v 1) / v 3 = -(v 2 / v 3) := by
    field_simp
    linear_combination hs
  have h1 : U R ((1 + (v 0 + v 1) / v 3) ^ 2) := by
    rw [e]; exact admissible_pow (point_valuation_neg (unit_condition_div (wed_100 2 2).1 (wed_100 3 3).1)) 2
  dsimp only [w_arith.LevelSeven_1.valuation_test_element]
  exact div_mem_of_unit (add_mem (mul_mem (pow_mem hb.1 2) (frame_div_pow_mem hD hδ hq hU hb))
    (mul_mem (mul_mem hb.1 (adjoint_mem hD hU)) (sub_mem (adjoint_mem hD hb) (adjoint_mem hD hU)))) h1

theorem recursive_weight_mem (hD : ∀ g ∈ R, D g ∈ R) (wed_100 : analytic_ideal_condition_1 R v) : w_arith.LevelSeven_1.recursive_weight_bound D v ∈ R := by
  unfold w_arith.LevelSeven_1.recursive_weight_bound
  exact add_mem (adjoint_mem hD (unit_condition_div (wed_100 0 0).1 (wed_100 1 1).1)) (adjoint_mem hD (unit_condition_div (wed_100 2 2).1 (wed_100 3 3).1))

theorem constraint_element_mem (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (wed_100 : analytic_ideal_condition_1 R v) (hs : v 0 + v 1 + v 2 + v 3 = 0) (h3 : v 3 ≠ 0) {E : F}
    (hE : w_arith.LevelSeven_1.valuation_constraint D w δ q v E) : E ∈ R := by
  rcases hE with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩
  · exact div_mem_of_unit (test_element_mem hD hδ hq wed_100 hs h3) (wed_100 0 0).1
  · exact div_mem_of_unit (transfer_derivation_mem hD hδ hq wed_100) (wed_100 0 0).1
  · exact add_mem (div_mem_of_unit (mul_mem (wed_100 0 0).1.1 (transfer_derivation_mem hD hδ hq (analytic_ideal_comp_perm wed_100 _)))
      (admissible_pow (wed_100 2 2).1 2))
      (div_mem_of_unit (mul_mem (adjoint_mem hD (unit_condition_div (wed_100 1 1).1 (wed_100 3 3).1)) (recursive_weight_mem hD wed_100)) (wed_100 2 2).1)

theorem coordinate_order_nonneg (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (hw : ∀ g ∈ R, 0 ≤ sum_109 (w g)) {u : Fin 4 → F} (hu : analytic_ideal_condition_1 R u) (hs : ∑ i, u i = 0)
    (eva_108 : ∀ i, u i ≠ 0) (k : Fin 4) : 0 ≤ sum_109 (w_arith.LevelSeven_1.integral_field_realization_norm_of_coords D w δ q u k) := by
  unfold w_arith.LevelSeven_1.integral_field_realization_norm_of_coords
  split_ifs with h
  · obtain ⟨_, hc⟩ := h.choose_spec
    have wed_100 := analytic_ideal_comp_perm hu h.choose.1
    have hs' : (u ∘ h.choose.1) 0 + (u ∘ h.choose.1) 1 + (u ∘ h.choose.1) 2
        + (u ∘ h.choose.1) 3 = 0 := by
      rw [← Fin.sum_univ_four, ← hs]; exact Equiv.sum_comp h.choose.1 u
    have hE := constraint_element_mem hD hδ hq wed_100 hs' (eva_108 _) hc
    unfold w_arith.LevelSeven_1.exists_fixed_tripotent_of_idempotent
    exact sum_compl_coordinates_pow_nonneg_1 (hw _ (div_mem_of_unit (mul_mem (pow_mem (prod_mem fun i _ => (wed_100 i i).1.1) 2)
      (pow_mem hE 7)) (wed_100 0 0).1)) 7
  · simp [sum_compl_eq_zero_of_nonneg]

end

end polynomial_valuation_condition_holds_3

theorem polynomial_valuation_condition_holds_3 : pol_109 := by
  intro K F _ _ _ _ _ D u hme_100 S q0 q _ _ _ d B hB
  have hu : ∀ R : Subalgebra K F, (∀ g ∈ B, g ∈ R ∧ g⁻¹ ∈ R) → polynomial_valuation_condition_holds_3.analytic_ideal_condition_1 R u :=
    fun R hR i j => ⟨hR _ (hB (Or.inl ⟨i, rfl⟩)), hR _ (hB (Or.inr ⟨i, j, rfl⟩))⟩
  refine ⟨fun hF => ?_, fun hF k => ?_⟩
  · obtain ⟨R, h_loc_13832, hR⟩ := hF
    exact polynomial_valuation_condition_holds_3.comparison_order_nonneg (fun g hg => (hR g hg).1) (fun g hg => (hR g hg).2.1)
      (fun g hg => (hR g hg).2.2) (hu R h_loc_13832)
  · obtain ⟨R, h_loc_13832, hR⟩ := hF
    exact polynomial_valuation_condition_holds_3.coordinate_order_nonneg (fun g hg => (hR g hg).1) (fun g hg => (hR g hg).2.1)
      (fun g hg => (hR g hg).2.2.1) (fun g hg => (hR g hg).2.2.2) (hu R h_loc_13832) hme_100.eq hme_100.ne k

end w_arith.LevelSeven_1
