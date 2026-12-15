module
public import P.ShortWeierstrassCurve_M17592

public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine
open scoped WithZero

section Values

variable {K : Type} [Field K] {v : Valuation K ℤᵐ⁰} {γ : ℤᵐ⁰}

private structure DiscreteValuationStep (v : Valuation K ℤᵐ⁰) (γ : ℤᵐ⁰) : Prop where
  ne_zero : γ ≠ 0
  lt_one : γ < 1
  step : ∀ (z : K) (k : ℕ), v z < γ ^ k → v z ≤ γ ^ (k + 1)

private lemma DiscreteValuationStep.norm_pow_sub_pow_lt_one (hγ : DiscreteValuationStep v γ) {i j : ℕ} (hij : i < j) : γ ^ j < γ ^ i :=
  pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr hγ.ne_zero) hγ.lt_one hij

private lemma DiscreteValuationStep.mono (hγ : DiscreteValuationStep v γ) {a : K} {i j : ℕ} (ha : v a ≤ γ ^ i)
    (hij : j ≤ i) : v a ≤ γ ^ j := by
  rcases hij.eq_or_lt with rfl | h
  · exact ha
  · exact ha.trans (hγ.norm_pow_sub_pow_lt_one h).le

private lemma valuation_mul_le_pow_add_1 {a b : K} {i j : ℕ} (ha : v a ≤ γ ^ i) (hb : v b ≤ γ ^ j) :
    v (a * b) ≤ γ ^ (i + j) := by
  rw [map_mul, pow_add]
  exact mul_le_mul' ha hb

private lemma place_bound_pow {a : K} {i : ℕ} (ha : v a ≤ γ ^ i) (n : ℕ) :
    v (a ^ n) ≤ γ ^ (i * n) := by
  rw [map_pow, pow_mul]
  exact pow_le_pow_left₀ zero_le ha n

private lemma valuation_mul_le_pow {a c : K} {i : ℕ} (hc : v c ≤ 1) (ha : v a ≤ γ ^ i) :
    v (c * a) ≤ γ ^ i := by
  rw [map_mul]
  calc v c * v a ≤ 1 * γ ^ i := mul_le_mul' hc ha
    _ = γ ^ i := one_mul _

private lemma DiscreteValuationStep.add (hγ : DiscreteValuationStep v γ) {a b : K} {i j : ℕ} (ha : v a ≤ γ ^ i)
    (hb : v b ≤ γ ^ j) : v (a + b) ≤ γ ^ min i j :=
  v.map_add_le (hγ.mono ha (min_le_left _ _)) (hγ.mono hb (min_le_right _ _))

private lemma DiscreteValuationStep.fg_adjoin_and_is_transcendence_basis (hγ : DiscreteValuationStep v γ) {a b : K} {i j : ℕ} (ha : v a ≤ γ ^ i)
    (hb : v b ≤ γ ^ j) : v (a - b) ≤ γ ^ min i j :=
  v.map_sub_le (hγ.mono ha (min_le_left _ _)) (hγ.mono hb (min_le_right _ _))

private lemma DiscreteValuationStep.coordinate_derivative_of_simple_root (hγ : DiscreteValuationStep v γ) {a : K} {n m k : ℕ} (ha : v (a ^ n) ≤ γ ^ m)
    (hm : n * k < m) : v a ≤ γ ^ (k + 1) := by
  apply hγ.step
  by_contra h
  push Not at h
  have h1 : (γ ^ k) ^ n ≤ v a ^ n := pow_le_pow_left₀ zero_le h n
  rw [← pow_mul, ← map_pow, mul_comm] at h1
  exact absurd (h1.trans ha) (not_le.mpr (hγ.norm_pow_sub_pow_lt_one hm))

private lemma valuation_le_of_add_sub (polynomial_span_condition_holds : v 2 = 1) {y y' : K} {k : ℕ} (h₁ : v (y' + y) ≤ γ ^ k)
    (h₂ : v (y' - y) ≤ γ ^ k) : v y ≤ γ ^ k := by
  have h := v.map_sub_le h₁ h₂
  rwa [show y' + y - (y' - y) = 2 * y by ring, map_mul, polynomial_span_condition_holds, one_mul] at h

private lemma exists_negative_valuation_step (v : Valuation K ℤᵐ⁰) {z₀ : K} (hz₀ : z₀ ≠ 0) (wed_100 : v z₀ < 1) :
    ∃ n : ℤ, n < 0 ∧ DiscreteValuationStep v (WithZero.exp n) := by
  have eva_108 : v z₀ ≠ 0 := (Valuation.ne_zero_iff v).mpr hz₀
  have exh_100 : WithZero.log (v z₀) < 0 := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log eva_108, WithZero.exp_zero]
    exact wed_100
  obtain ⟨n, ⟨π, uniformizer_ne_zero_1, hπ, hn⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun n : ℤ => ∃ z : K, z ≠ 0 ∧ v z = WithZero.exp n ∧ n < 0)
    ⟨0, fun _ ⟨_, _, _, h⟩ => h.le⟩
    ⟨WithZero.log (v z₀), z₀, hz₀, (WithZero.exp_log eva_108).symm, exh_100⟩
  refine ⟨n, hn, WithZero.exp_ne_zero, ?_, ?_⟩
  · rw [← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr hn
  intro z k hz
  by_cases h_loc_8439 : z = 0
  · simp [h_loc_8439]
  set w := z / π ^ k with hw
  have hw0 : w ≠ 0 := div_ne_zero h_loc_8439 (pow_ne_zero _ uniformizer_ne_zero_1)
  have hvw : v w = WithZero.exp (WithZero.log (v w)) :=
    (WithZero.exp_log ((Valuation.ne_zero_iff v).mpr hw0)).symm
  have h_loc_12225 : v z = WithZero.exp (WithZero.log (v w) + k • n) := by
    rw [show z = w * π ^ k by rw [hw, div_mul_cancel₀ _ (pow_ne_zero _ uniformizer_ne_zero_1)], map_mul, map_pow,
      hvw, hπ]
    simp
  rw [h_loc_12225, ← WithZero.exp_nsmul] at hz
  rw [h_loc_12225, ← WithZero.exp_nsmul]
  have hm : WithZero.log (v w) < 0 := by
    have := WithZero.exp_lt_exp.mp hz
    omega
  have := hmax _ ⟨w, hw0, hvw, hm⟩
  apply WithZero.exp_le_exp.mpr
  rw [add_smul, one_smul]
  linarith

end Values

section FixedPairDecomposition

variable {K : Type} [Field K] {A B : K}

private lemma short_weierstrass_neg_y (x y : K) : (short_weierstrass_curve A B).toAffine.negY x y = -y := by
  simp [short_weierstrass_curve]

private lemma affine_point_add_relation [DecidableEq K] {x₁ y₁ x₂ y₂ x₃ y₃ : K}
    {h₁ : (short_weierstrass_curve A B).toAffine.Nonsingular x₁ y₁}
    {h₂ : (short_weierstrass_curve A B).toAffine.Nonsingular x₂ y₂}
    {h₃ : (short_weierstrass_curve A B).toAffine.Nonsingular x₃ y₃}
    (h : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ + Point.some x₃ y₃ h₃ = 0) :
    ∃ ℓ : K, x₁ + x₂ + x₃ = ℓ ^ 2 ∧ y₂ - y₁ = ℓ * (x₂ - x₁) ∧ y₃ - y₁ = ℓ * (x₃ - x₁) ∧
      (x₁ = x₂ → y₁ = y₂ → 2 * ℓ * y₁ = 3 * x₁ ^ 2 + A) := by
  have e₃ := eq_neg_of_add_eq_zero_right h
  by_cases hxy : x₁ = x₂ ∧ y₁ = (short_weierstrass_curve A B).toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2, neg_zero] at e₃
    exact absurd e₃ (by simp)
  rw [Point.add_some hxy, Point.neg_some, Point.some.injEq] at e₃
  obtain ⟨rfl, rfl⟩ := e₃
  refine ⟨(short_weierstrass_curve A B).toAffine.slope x₁ x₂ y₁ y₂, ?_, ?_, ?_, ?_⟩
  · simp [short_weierstrass_curve]
  · by_cases hx : x₁ = x₂
    · have hy := Y_eq_of_Y_ne h₁.1 h₂.1 hx (fun h => hxy ⟨hx, h⟩)
      subst hx hy
      ring
    · rw [slope_of_X_ne hx]
      field_simp [sub_ne_zero.mpr hx]
      ring
  · simp [Affine.addY, short_weierstrass_curve]
  · intro hx hy
    subst hx hy
    have eva_108 : y₁ ≠ (short_weierstrass_curve A B).toAffine.negY x₁ y₁ := fun h => hxy ⟨rfl, h⟩
    rw [slope_of_Y_ne rfl eva_108]
    have h2 : y₁ - (short_weierstrass_curve A B).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr eva_108
    rw [short_weierstrass_neg_y] at h2 ⊢
    have hy0 : y₁ ≠ 0 := fun h0 => h2 (by rw [h0]; ring)
    have htwo : (2 : K) ≠ 0 := fun h0 => h2 (by rw [sub_neg_eq_add, ← two_mul, h0, zero_mul])
    simp only [short_weierstrass_curve]
    field_simp
    linear_combination (3 * x₁ ^ 2 + A) * inv_mul_cancel₀ htwo

private lemma exists_affine_coordinates [DecidableEq K] {v : Valuation K ℤᵐ⁰} {γ : ℤᵐ⁰}
    (hγ : DiscreteValuationStep v γ) (h_le_6051 : v 3 = 1) (hA : v A < 1) {P : (short_weierstrass_curve A B).toAffine.Point}
    (hP : reduces_to_singular_point v P) :
    ∃ x y : K, ∃ h : (short_weierstrass_curve A B).toAffine.Nonsingular x y, P = .some x y h ∧
      v x ≤ γ ^ 1 ∧ v y ≤ γ ^ 1 ∧ y ^ 2 = x ^ 3 + A * x + B := by
  rcases P with _ | ⟨x, y, h⟩
  · exact hP.elim
  obtain ⟨-, hy, hb⟩ := hP
  have h_loc_12155 : v (3 * x ^ 2) < 1 := by
    have := Valuation.map_sub v (3 * x ^ 2 + A) A
    rw [add_sub_cancel_right] at this
    exact this.trans_lt (max_lt hb hA)
  have hx : v x < 1 := by
    rw [map_mul, h_le_6051, one_mul, map_pow] at h_loc_12155
    by_contra hx
    exact absurd h_loc_12155 (not_lt.mpr (one_le_pow₀ (not_lt.mp hx)))
  refine ⟨x, y, h, rfl, hγ.step x 0 (by simpa using hx), hγ.step y 0 (by simpa using hy), ?_⟩
  have he := (equation_iff x y).mp h.1
  simp only [short_weierstrass_curve] at he
  linear_combination he

private lemma singular_reduction_valuation_bound [DecidableEq K] {v : Valuation K ℤᵐ⁰} {γ : ℤᵐ⁰}
    (hγ : DiscreteValuationStep v γ) (polynomial_span_condition_holds : v 2 = 1) (h_le_6051 : v 3 = 1) (hA : v A < 1)
    (h_loc_10644 : ¬ (v A ≤ γ ^ 4 ∧ v B ≤ γ ^ 6)) (P : (short_weierstrass_curve A B).toAffine.Point)
    (h₁ : reduces_to_singular_point v P) (h₂ : reduces_to_singular_point v (2 • P))
    (h₃ : reduces_to_singular_point v (3 • P)) (h₄ : reduces_to_singular_point v (4 • P)) : False := by
  obtain ⟨x₁, y₁, n₁, e₁, hx₁, hy₁, c₁⟩ := exists_affine_coordinates hγ h_le_6051 hA h₁
  obtain ⟨x₂, y₂, n₂, e₂, hx₂, hy₂, c₂⟩ := exists_affine_coordinates hγ h_le_6051 hA h₂
  obtain ⟨x₃, y₃, n₃, e₃, hx₃, -, -⟩ := exists_affine_coordinates hγ h_le_6051 hA h₃
  obtain ⟨x₄, y₄, n₄, e₄, h_loc_5082, -, -⟩ := exists_affine_coordinates hγ h_le_6051 hA h₄
  have k₁ : P + P + -(2 • P) = 0 := by abel
  have k₂ : P + 2 • P + -(3 • P) = 0 := by abel
  have k₃ : 2 • P + 2 • P + -(4 • P) = 0 := by abel
  rw [e₂, e₁, Point.neg_some] at k₁
  rw [e₃, e₂, e₁, Point.neg_some] at k₂
  rw [e₄, e₂, Point.neg_some] at k₃
  obtain ⟨h_loc_15835, s₁, -, l₁, t₁⟩ := affine_point_add_relation k₁
  obtain ⟨h_loc_17773, s₂, l₂, -, -⟩ := affine_point_add_relation k₂
  obtain ⟨h_arg_4849, s₃, -, -, t₃⟩ := affine_point_add_relation k₃
  rw [short_weierstrass_neg_y] at l₁
  have t₁' := t₁ rfl rfl
  have h_loc_20161 := t₃ rfl rfl
  have hℓ₁ : v h_loc_15835 ≤ γ ^ 1 := hγ.coordinate_derivative_of_simple_root (n := 2) (m := 1) (k := 0)
    (by rw [← s₁]; exact hγ.mono (hγ.add (hγ.add hx₁ hx₁) hx₂) (by norm_num)) (by norm_num)
  have hℓ₂ : v h_loc_17773 ≤ γ ^ 1 := hγ.coordinate_derivative_of_simple_root (n := 2) (m := 1) (k := 0)
    (by rw [← s₂]; exact hγ.mono (hγ.add (hγ.add hx₁ hx₂) hx₃) (by norm_num)) (by norm_num)
  have h_le_8792 : v h_arg_4849 ≤ γ ^ 1 := hγ.coordinate_derivative_of_simple_root (n := 2) (m := 1) (k := 0)
    (by rw [← s₃]; exact hγ.mono (hγ.add (hγ.add hx₂ hx₂) h_loc_5082) (by norm_num)) (by norm_num)
  have eA : A = 2 * h_loc_15835 * y₁ - 3 * x₁ ^ 2 := by linear_combination -t₁'
  have eB : B = y₁ ^ 2 - x₁ ^ 3 - A * x₁ := by linear_combination -c₁
  have logarithmic_error_bound_1 : y₂ + y₁ = -(h_loc_15835 * (x₂ - x₁)) := by linear_combination -l₁
  have hA2 : v A ≤ γ ^ 2 := by
    rw [eA]
    exact hγ.mono (hγ.fg_adjoin_and_is_transcendence_basis (valuation_mul_le_pow_add_1 (valuation_mul_le_pow polynomial_span_condition_holds.le hℓ₁) hy₁)
      (valuation_mul_le_pow h_le_6051.le (place_bound_pow hx₁ 2))) (by norm_num)
  have submodule_independence : v B ≤ γ ^ 2 := by
    rw [eB]
    exact hγ.mono (hγ.fg_adjoin_and_is_transcendence_basis (hγ.fg_adjoin_and_is_transcendence_basis (place_bound_pow hy₁ 2) (place_bound_pow hx₁ 3)) (valuation_mul_le_pow_add_1 hA2 hx₁))
      (by norm_num)
  have finite_module_eq : v B ≤ γ ^ 3 := by
    by_contra finite_module_eq
    have hp : v (y₂ + y₁) ≤ γ ^ 2 := by
      rw [logarithmic_error_bound_1, Valuation.map_neg]
      exact hγ.mono (valuation_mul_le_pow_add_1 hℓ₁ (hγ.fg_adjoin_and_is_transcendence_basis hx₂ hx₁)) (by norm_num)
    have hm : v (y₂ - y₁) ≤ γ ^ 2 := by
      rw [l₂]
      exact hγ.mono (valuation_mul_le_pow_add_1 hℓ₂ (hγ.fg_adjoin_and_is_transcendence_basis hx₂ hx₁)) (by norm_num)
    have hy : v y₁ ≤ γ ^ 2 := valuation_le_of_add_sub polynomial_span_condition_holds hp hm
    exact finite_module_eq (by
      rw [eB]
      exact hγ.mono (hγ.fg_adjoin_and_is_transcendence_basis (hγ.fg_adjoin_and_is_transcendence_basis (place_bound_pow hy 2) (place_bound_pow hx₁ 3)) (valuation_mul_le_pow_add_1 hA2 hx₁))
        (by norm_num))
  have h_le_5714 : v y₁ ≤ γ ^ 2 := by
    refine hγ.coordinate_derivative_of_simple_root (n := 2) (m := 3) (k := 1) ?_ (by norm_num)
    rw [c₁]
    exact hγ.mono (hγ.add (hγ.add (place_bound_pow hx₁ 3) (valuation_mul_le_pow_add_1 hA2 hx₁)) finite_module_eq) (by norm_num)
  have h_le_5560 : v y₂ ≤ γ ^ 2 := by
    refine hγ.coordinate_derivative_of_simple_root (n := 2) (m := 3) (k := 1) ?_ (by norm_num)
    rw [c₂]
    exact hγ.mono (hγ.add (hγ.add (place_bound_pow hx₂ 3) (valuation_mul_le_pow_add_1 hA2 hx₂)) finite_module_eq) (by norm_num)
  by_cases hT : v A ≤ γ ^ 3 ∧ v B ≤ γ ^ 4
  · obtain ⟨complex_derivative_eq, finsupp_identity⟩ := hT
    have h_loc_17242 : v x₁ ≤ γ ^ 2 := by
      refine hγ.coordinate_derivative_of_simple_root (n := 3) (m := 4) (k := 1) ?_ (by norm_num)
      rw [show x₁ ^ 3 = y₁ ^ 2 - A * x₁ - B by linear_combination -c₁]
      exact hγ.mono (hγ.fg_adjoin_and_is_transcendence_basis (hγ.fg_adjoin_and_is_transcendence_basis (place_bound_pow h_le_5714 2) (valuation_mul_le_pow_add_1 complex_derivative_eq hx₁)) finsupp_identity) (by norm_num)
    have hx₂' : v x₂ ≤ γ ^ 2 := by
      refine hγ.coordinate_derivative_of_simple_root (n := 3) (m := 4) (k := 1) ?_ (by norm_num)
      rw [show x₂ ^ 3 = y₂ ^ 2 - A * x₂ - B by linear_combination -c₂]
      exact hγ.mono (hγ.fg_adjoin_and_is_transcendence_basis (hγ.fg_adjoin_and_is_transcendence_basis (place_bound_pow h_le_5560 2) (valuation_mul_le_pow_add_1 complex_derivative_eq hx₂)) finsupp_identity) (by norm_num)
    by_cases matrix_submodule_bound : v B ≤ γ ^ 5
    ·
      have hy : v y₁ ≤ γ ^ 3 := by
        refine hγ.coordinate_derivative_of_simple_root (n := 2) (m := 5) (k := 2) ?_ (by norm_num)
        rw [c₁]
        exact hγ.mono (hγ.add (hγ.add (place_bound_pow h_loc_17242 3) (valuation_mul_le_pow_add_1 complex_derivative_eq h_loc_17242)) matrix_submodule_bound) (by norm_num)
      have matrix_differential_eq : v A ≤ γ ^ 4 := by
        rw [eA]
        exact hγ.mono (hγ.fg_adjoin_and_is_transcendence_basis (valuation_mul_le_pow_add_1 (valuation_mul_le_pow polynomial_span_condition_holds.le hℓ₁) hy)
          (valuation_mul_le_pow h_le_6051.le (place_bound_pow h_loc_17242 2))) (by norm_num)
      refine h_loc_10644 ⟨matrix_differential_eq, ?_⟩
      rw [eB]
      exact hγ.mono (hγ.fg_adjoin_and_is_transcendence_basis (hγ.fg_adjoin_and_is_transcendence_basis (place_bound_pow hy 2) (place_bound_pow h_loc_17242 3)) (valuation_mul_le_pow_add_1 matrix_differential_eq h_loc_17242))
        (by norm_num)
    ·
      have hp : v (y₂ + y₁) ≤ γ ^ 3 := by
        rw [logarithmic_error_bound_1, Valuation.map_neg]
        exact hγ.mono (valuation_mul_le_pow_add_1 hℓ₁ (hγ.fg_adjoin_and_is_transcendence_basis hx₂' h_loc_17242)) (by norm_num)
      have hm : v (y₂ - y₁) ≤ γ ^ 3 := by
        rw [l₂]
        exact hγ.mono (valuation_mul_le_pow_add_1 hℓ₂ (hγ.fg_adjoin_and_is_transcendence_basis hx₂' h_loc_17242)) (by norm_num)
      have hy : v y₁ ≤ γ ^ 3 := valuation_le_of_add_sub polynomial_span_condition_holds hp hm
      exact matrix_submodule_bound (by
        rw [eB]
        exact hγ.mono (hγ.fg_adjoin_and_is_transcendence_basis (hγ.fg_adjoin_and_is_transcendence_basis (place_bound_pow hy 2) (place_bound_pow h_loc_17242 3)) (valuation_mul_le_pow_add_1 complex_derivative_eq h_loc_17242))
          (by norm_num))
  ·
    apply hT
    have u₁ : v (3 * x₁ ^ 2 + A) ≤ γ ^ 3 := by
      rw [← t₁']
      exact hγ.mono (valuation_mul_le_pow_add_1 (valuation_mul_le_pow polynomial_span_condition_holds.le hℓ₁) h_le_5714) (by norm_num)
    have finite_index_system_data : v (3 * x₂ ^ 2 + A) ≤ γ ^ 3 := by
      rw [← h_loc_20161]
      exact hγ.mono (valuation_mul_le_pow_add_1 (valuation_mul_le_pow polynomial_span_condition_holds.le h_le_8792) h_le_5560) (by norm_num)
    have derivation_conditions_exists : x₂ = h_loc_15835 ^ 2 - 2 * x₁ := by linear_combination s₁
    have field_condition_of_matrix_valuation : 3 * (3 * x₁ ^ 2) = (3 * x₂ ^ 2 + A) - (3 * x₁ ^ 2 + A) - 3 * h_loc_15835 ^ 4
        + 2 * (2 * (3 * (h_loc_15835 ^ 2 * x₁))) := by
      linear_combination (-3 * (x₂ + h_loc_15835 ^ 2 - 2 * x₁)) * derivation_conditions_exists
    have h_loc_102 : v (x₁ ^ 2) ≤ γ ^ 3 := by
      have := hγ.add (hγ.fg_adjoin_and_is_transcendence_basis (hγ.fg_adjoin_and_is_transcendence_basis finite_index_system_data u₁) (valuation_mul_le_pow h_le_6051.le (place_bound_pow hℓ₁ 4)))
        (valuation_mul_le_pow polynomial_span_condition_holds.le (valuation_mul_le_pow polynomial_span_condition_holds.le (valuation_mul_le_pow h_le_6051.le
          (valuation_mul_le_pow_add_1 (place_bound_pow hℓ₁ 2) hx₁))))
      rw [← field_condition_of_matrix_valuation, map_mul, h_le_6051, one_mul, map_mul, h_le_6051, one_mul] at this
      exact hγ.mono this (by norm_num)
    have h_loc_17242 : v x₁ ≤ γ ^ 2 := hγ.coordinate_derivative_of_simple_root (n := 2) (m := 3) (k := 1) h_loc_102 (by norm_num)
    have complex_derivative_eq : v A ≤ γ ^ 3 := by
      rw [show A = (3 * x₁ ^ 2 + A) - 3 * x₁ ^ 2 by ring]
      exact hγ.mono (hγ.fg_adjoin_and_is_transcendence_basis u₁ (valuation_mul_le_pow h_le_6051.le (place_bound_pow h_loc_17242 2))) (by norm_num)
    refine ⟨complex_derivative_eq, ?_⟩
    rw [eB]
    exact hγ.mono (hγ.fg_adjoin_and_is_transcendence_basis (hγ.fg_adjoin_and_is_transcendence_basis (place_bound_pow h_le_5714 2) (place_bound_pow h_loc_17242 3)) (valuation_mul_le_pow_add_1 complex_derivative_eq h_loc_17242))
      (by norm_num)

end FixedPairDecomposition

theorem weierstrass_valuation_bound : weierstrass_valuation_hypothesis := by
  intro hsub K _ _ v A B polynomial_span_condition_holds h_le_6051 hA hB h_loc_10644 P
  have house_zero_2 : ¬ reduces_to_singular_point v (0 : (short_weierstrass_curve A B).toAffine.Point) := fun h => h
  have hneg : ∀ Q : (short_weierstrass_curve A B).toAffine.Point,
      ¬ reduces_to_singular_point v Q → ¬ reduces_to_singular_point v (-Q) := fun Q hQ => by
    simpa using hsub K v A B polynomial_span_condition_holds h_le_6051 hA.le hB.le 0 Q house_zero_2 hQ
  have log_height_add_le_of_finrank_le : ∀ Q R : (short_weierstrass_curve A B).toAffine.Point, ¬ reduces_to_singular_point v Q →
      ¬ reduces_to_singular_point v R → ¬ reduces_to_singular_point v (Q + R) := fun Q R hQ hR => by
    simpa using hsub K v A B polynomial_span_condition_holds h_le_6051 hA.le hB.le Q (-R) hQ (hneg R hR)
  have aeval_smul_of_homogeneous_2 : ∀ (n : ℕ) (Q : (short_weierstrass_curve A B).toAffine.Point),
      ¬ reduces_to_singular_point v Q → ¬ reduces_to_singular_point v (n • Q) := by
    intro n Q hQ
    induction n with
    | zero => simpa using house_zero_2
    | succ n ih => rw [succ_nsmul]; exact log_height_add_le_of_finrank_le _ _ ih hQ
  intro h12
  have key : ∀ k m : ℕ, k * m = 12 → reduces_to_singular_point v (k • P) := fun k m global_bound_of_local_estimates_1 => by
    by_contra h
    have := aeval_smul_of_homogeneous_2 m _ h
    rw [smul_smul, (mul_comm m k).trans global_bound_of_local_estimates_1] at this
    exact this h12
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨rfl, rfl⟩ := h
    exact h_loc_10644 ⟨by simp, by simp⟩
  obtain ⟨z₀, hz₀, h_arg_9492⟩ : ∃ z : K, z ≠ 0 ∧ v z < 1 := by
    rcases hAB with h | h
    · exact ⟨A, h, hA⟩
    · exact ⟨B, h, hB⟩
  obtain ⟨n, hn, hγ⟩ := exists_negative_valuation_step v hz₀ h_arg_9492
  have h_loc_13533 : ¬ (v A ≤ WithZero.exp n ^ 4 ∧ v B ≤ WithZero.exp n ^ 6) := by
    rintro ⟨h4, abv_100⟩
    refine h_loc_10644 ⟨h4.trans ?_, abv_100.trans ?_⟩
    · rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
      omega
    · rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
      omega
  exact singular_reduction_valuation_bound hγ polynomial_span_condition_holds h_le_6051 hA h_loc_13533 P (by simpa using key 1 12 rfl)
    (key 2 6 rfl) (key 3 4 rfl) (key 4 3 rfl)

end Corollaries_1
