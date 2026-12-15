import P.PolynomialLogHeightBound_M33156

noncomputable section
namespace w_arith.FieldPointFunctor.fueter_polya_assertion
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open AbcStatement_1 (tower_1)

private theorem double_exp_succ (h x : ℕ) : tower_1 (h + 1) x = 2 ^ tower_1 h x := rfl

private theorem tower_monotone : ∀ h : ℕ, Monotone (tower_1 h)
  | 0 => fun _ _ hab => hab
  | h + 1 => fun a b hab => by
    rw [double_exp_succ, double_exp_succ]
    exact Nat.pow_le_pow_right (by norm_num) (tower_monotone h hab)

private theorem self_le_tower : ∀ h x : ℕ, x ≤ tower_1 h x
  | 0, _ => le_rfl
  | h + 1, x => by
    rw [double_exp_succ]
    exact (self_le_tower h x).trans (Nat.lt_two_pow_self).le

private theorem four_mul_tower_add_one_le {x : ℕ} (hx : 1 ≤ x) : 4 * (tower_1 3 x + 1) ≤ tower_1 3 (x + 1) := by
  have h3 : tower_1 3 (x + 1) = 2 ^ (tower_1 2 x) ^ 2 := by
    show 2 ^ 2 ^ 2 ^ (x + 1) = 2 ^ (2 ^ 2 ^ x) ^ 2
    rw [pow_succ 2 x, pow_mul]
  have h2 : tower_1 3 x = 2 ^ tower_1 2 x := rfl
  have hx2 : 2 ≤ 2 ^ x := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx
  have hT : 4 ≤ tower_1 2 x := by
    show 4 ≤ 2 ^ 2 ^ x
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx2
  have hsq : tower_1 2 x + 3 ≤ tower_1 2 x ^ 2 := by nlinarith
  have ten_101 : 2 ^ (tower_1 2 x + 3) ≤ 2 ^ tower_1 2 x ^ 2 := Nat.pow_le_pow_right (by norm_num) hsq
  have h1 : 1 ≤ 2 ^ tower_1 2 x := Nat.one_le_two_pow
  rw [pow_add] at ten_101
  rw [h3, h2]
  norm_num at ten_101
  linarith

private theorem cube_add_one_le {u v : ℕ} (h : u ≤ 5 * v) (wed_100 : 1 ≤ v) : u ^ 3 + 1 ≤ 126 * v ^ 3 := by
  have h1 : u ^ 3 ≤ (5 * v) ^ 3 := Nat.pow_le_pow_left h 3
  have h2 : 1 ≤ v ^ 3 := Nat.one_le_pow _ _ wed_100
  nlinarith

private theorem scaled_add_one_le {p q : ℕ} (h : p ≤ 126 ^ 5 * q) (hq : 1 ≤ q) :
    10 ^ 15 * p + 1 ≤ 10 ^ 26 * q := by
  nlinarith

private theorem genus_polynomial_add_one_le (g : ℕ) :
    10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 + 1 ≤ 10 ^ 26 * (g + 1) ^ 30 := by
  have wed_100 : 1 ≤ (g + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have ha : (g + 2) ^ 2 + 1 ≤ 5 * (g + 1) ^ 2 := by nlinarith
  have hb := cube_add_one_le ha wed_100
  have hc : (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 ≤ 126 ^ 5 * (g + 1) ^ 30 := by
    calc (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 ≤ (126 * ((g + 1) ^ 2) ^ 3) ^ 5 := Nat.pow_le_pow_left hb 5
      _ = 126 ^ 5 * (g + 1) ^ 30 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  exact scaled_add_one_le hc (Nat.one_le_pow _ _ (by omega))

private theorem genus_le_polynomial (g : ℕ) : g ≤ 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := by
  calc g ≤ (g + 2) ^ 2 + 1 := by nlinarith
    _ ≤ ((g + 2) ^ 2 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    _ ≤ ((g + 2) ^ 2 + 1) ^ 3 + 1 := Nat.le_succ _
    _ ≤ (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
    _ ≤ 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := Nat.le_mul_of_pos_left _ (by norm_num)

theorem tower_growth_bound (g : ℕ) :
    4 * (tower_1 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1) ≤ tower_1 3 (10 ^ 26 * (g + 1) ^ 30) := by
  have hx : 1 ≤ 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := by
    have : 0 < 10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5 := by positivity
    exact this
  exact (four_mul_tower_add_one_le hx).trans (tower_monotone 3 (genus_polynomial_add_one_le g))

private theorem recursive_complexity_mono_and_growth (hS : number_field_extension_condition_5) (F : Type) [Field F] [NumberField F] :
    (∀ B : ℕ, (B : ℝ) ≤ recursive_complexity_bound B F) ∧ (∀ B B' : ℕ, B ≤ B' → recursive_complexity_bound B F ≤ recursive_complexity_bound B' F) ∧
      ∀ B : ℕ, 4 * recursive_complexity_bound B F ≤ recursive_complexity_bound (4 * B) F := by
  obtain ⟨-, hL⟩ := hS F
  refine ⟨fun B => ?_, fun B B' hB => ?_, fun B => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hL B
    rw [h2]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1
  · obtain ⟨h1, h2, h3⟩ := hL B
    obtain ⟨-, h2', -⟩ := hL B'
    rw [h2, h2']
    exact mul_le_mul (by exact_mod_cast hB) (h3 B' hB) (by linarith) (Nat.cast_nonneg _)
  · obtain ⟨-, h2, h3⟩ := hL B
    obtain ⟨-, h2', -⟩ := hL (4 * B)
    rw [h2, h2']
    push_cast
    have := mul_le_mul_of_nonneg_left (h3 (4 * B) (by omega)) (by positivity : (0 : ℝ) ≤ 4 * B)
    linarith

private theorem log_add_complexity_le (hS : number_field_extension_condition_5) {n c C : ℕ} (hc : n + 1 ≤ c) (hC : 4 * c ≤ C) (F : Type)
    [Field F] [NumberField F] : 2 * Real.log (n + 1) + 2 * recursive_complexity_bound c F ≤ recursive_complexity_bound C F := by
  obtain ⟨homogeneous_component_eq_self_1, hmono, hmul⟩ := recursive_complexity_mono_and_growth hS F
  have exh_100 : Real.log (n + 1) ≤ n + 1 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h1 : ((n : ℝ) + 1) ≤ c := by exact_mod_cast hc
  have h2 := homogeneous_component_eq_self_1 c
  have h3 := hmul c
  have h4 := hmono _ _ hC
  linarith

theorem tower_complexity_bound (hS : number_field_extension_condition_5) {g n : ℕ} (hn : n ≤ g) (F : Type) [Field F]
    [NumberField F] :
    2 * Real.log (n + 1) + 2 * recursive_complexity_bound (tower_1 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1) F ≤
      recursive_complexity_bound (tower_1 3 (10 ^ 26 * (g + 1) ^ 30)) F :=
  log_add_complexity_le hS (Nat.add_le_add_right (hn.trans ((genus_le_polynomial g).trans (self_le_tower 3 _))) 1)
    (tower_growth_bound g) F

end w_arith.FieldPointFunctor.fueter_polya_assertion
