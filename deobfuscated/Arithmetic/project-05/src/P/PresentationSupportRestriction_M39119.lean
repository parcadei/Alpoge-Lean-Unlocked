import Mathlib.Algebra.Order.Star.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Valuation.LocalSubring

namespace NumberFieldEmbeddings_1

variable {G A : Type} [AddCommGroup G] [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A]
    {f : G → A}

private theorem presentation_support_restriction {n : ℕ} (n₀ : n ≠ 0) {a b : A} (h : n • a = n • b) : a = b :=
  nsmul_right_injective n₀ h

private theorem period_derivative_zero (h : ∀ x y, f (x + y) + f (x - y) = 2 • f x + 2 • f y) : f 0 = 0 := by
  have e := h 0 0
  rw [add_zero, sub_zero] at e
  exact presentation_support_restriction two_ne_zero (by linear_combination (norm := module) -e)

private theorem modular_function_neg_matrix (h : ∀ x y, f (x + y) + f (x - y) = 2 • f x + 2 • f y) (x : G) :
    f (-x) = f x := by
  have e := h 0 x
  rw [zero_add, zero_sub, period_derivative_zero h] at e
  linear_combination (norm := module) e

private theorem polarization_add_left_1 (h : ∀ x y, f (x + y) + f (x - y) = 2 • f x + 2 • f y) (x x' y : G) :
    f (x + x' + y) - f (x + x') - f y = f (x + y) - f x - f y + (f (x' + y) - f x' - f y) := by
  have e₁ := h (x + y) x'
  have e₂ := h (x - y) x'
  have e₃ := h (x' + y) x
  have e₄ := h (x' - y) x
  rw [add_right_comm x y x'] at e₁
  rw [show x - y + x' = x + x' - y by abel] at e₂
  rw [show x' + y + x = x + x' + y by
    abel, show x' + y - x = -(x - y - x') by abel, modular_function_neg_matrix h] at e₃
  rw [show x' - y + x = x + x' - y by
    abel, show x' - y - x = -(x + y - x') by abel, modular_function_neg_matrix h] at e₄
  exact presentation_support_restriction (n := 4) (by norm_num) (by
    linear_combination (norm := module) e₁ - e₂ + e₃ - e₄ + 2 • h (x + x') y - 2 • h x y - 2 • h x'
      y)

private def regular_away_from_pole_criterion (h : ∀ x y, f (x + y) + f (x - y) = 2 • f x + 2 • f y) : G →+ G →+ A :=
  .mk' (fun x => .mk' (fun y => f (x + y) - f x - f y) fun y y' => by
    rw [add_comm x, add_comm x, add_comm x, sub_right_comm, polarization_add_left_1 h,
      sub_right_comm (f (y + x)),
      sub_right_comm (f (y' + x))]) fun x x' => AddMonoidHom.ext (polarization_add_left_1 h x x')

private theorem polarization_eq_sub (h : ∀ x y, f (x + y) + f (x - y) = 2 • f x + 2 • f y) (x y : G) :
    regular_away_from_pole_criterion h x y = f (x + y) - f x - f y := rfl

private theorem polarization_smul_smul (h : ∀ x y, f (x + y) + f (x - y) = 2 • f x + 2 • f y) (i j : ℤ)
    (x y : G) :
    regular_away_from_pole_criterion h (i • x) (j • y) = (i * j) • regular_away_from_pole_criterion h x y := by
  rw [map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply, smul_smul, mul_comm]

private theorem quadratic_map_zsmul (h : ∀ x y, f (x + y) + f (x - y) = 2 • f x + 2 • f y) (i : ℤ) (x : G) :
    f (i • x) = i ^ 2 • f x := by
  have self (z : G) : regular_away_from_pole_criterion h z z = 2 • f z := by
    have e := h z z
    rw [sub_self, period_derivative_zero h] at e
    rw [polarization_eq_sub]
    linear_combination (norm := module) e
  have e := polarization_smul_smul h i i x x
  rw [self, self] at e
  exact presentation_support_restriction two_ne_zero (by linear_combination (norm := module) e)

theorem quadratic_form_nat_linear_combination (h : ∀ x y, f (x + y) + f (x - y) = 2 • f x + 2 • f y) (i j : ℤ)
    (x y : G) :
    f (i • x + j • y) = i ^ 2 • f x + (i * j) • (f (x + y) - f x - f y) + j ^ 2 • f y := by
  have e := polarization_smul_smul h i j x y
  rw [polarization_eq_sub, polarization_eq_sub, quadratic_map_zsmul h, quadratic_map_zsmul h] at e
  linear_combination (norm := module) e

theorem reflection_scaling_inequality (h : ∀ x y, f (x + y) + f (x - y) = 2 • f x + 2 • f y) {β : G →+ G}
    {n u m : ℕ} (n₀ : n ≠ 0)
    (square : ∀ x, β (β x) = n • β x) (reflect : ∀ x, f (n • x - 2 • β x) ≤ n ^ 2 • f x)
      (hm : n + m = u) (x : G) :
    n • f (u • x - 2 • β x) + (4 * m) • f (β x) = (n * u ^ 2) • f x := by
  have expand (k : ℕ) : f (k • x - 2 • β x) =
      k ^ 2 • f x - (2 * k) • (f (x + β x) - f x - f (β x)) + 4 • f (β x) := by
    have e := quadratic_form_nat_linear_combination h k (-2) x (β x)
    rw [show (k : ℤ) • x + (-2 : ℤ) • β x = k • x - 2 • β x by module] at e
    linear_combination (norm := module) e
  have exists_equal_valuation_of_sum_eq_zero := reflect (n • x - 2 • β x)
  rw [map_sub, map_nsmul, map_nsmul, square,
    show n • (n • x - 2 • β x) - 2 • (n • β x - 2 • n • β x) =
    ((n : ℤ) ^ 2) • x by
      module, quadratic_map_zsmul h, show ((n : ℤ) ^ 2) ^ 2 • f x = n ^ 2 • n ^ 2 • f x by module] at exists_equal_valuation_of_sum_eq_zero
  have equal : f (n • x - 2 • β x) = n ^ 2 • f x :=
    presentation_support_restriction (pow_ne_zero 2 n₀) ((nsmul_le_nsmul_right (reflect x) _).antisymm exists_equal_valuation_of_sum_eq_zero)
  rw [expand] at equal
  subst hm
  rw [expand]
  linear_combination (norm := module) (n + m) • equal

private theorem is_unit_iff_finite_place_eq_one {F S : Type} [Field F] [SetLike S F] [SubringClass S F] {R : S} {x : R} :
    IsUnit x ↔ (x : F) ≠ 0 ∧ (x : F)⁻¹ ∈ R := by
  refine ⟨fun h => ?_, fun h => .of_mul_eq_one ⟨_, h.2⟩ (Subtype.ext (mul_inv_cancel₀ h.1))⟩
  obtain ⟨y, e⟩ := h.exists_right_inv
  have e' : (x : F) * y = 1 := congrArg Subtype.val e
  exact ⟨left_ne_zero_of_mul_eq_one e', (eq_inv_of_mul_eq_one_right e') ▸ y.2⟩

theorem exists_compatible_valuation {F : Type} [Field F] (R : Subring F) [IsLocalRing R] :
    ∃ V : ValuationSubring F, R ≤ V.toSubring ∧ ∀ x ∈ R, x⁻¹ ∈ V → x⁻¹ ∈ R := by
  obtain ⟨V, le, hom⟩ := (LocalSubring.mk R).exists_le_valuationSubring
  refine ⟨V, le, fun x hx inv => ?_⟩
  rcases eq_or_ne x 0 with rfl | ne
  · simp
  exact (is_unit_iff_finite_place_eq_one.1 (hom.map_nonunit ⟨x, hx⟩ (is_unit_iff_finite_place_eq_one.2 ⟨ne, inv⟩))).2

theorem exists_nonzero_period_term {F ι : Type} [Field F] [Fintype ι] {R : Subring F} [IsLocalRing R] {c x : ι →
    F}
    (hc : ∀ i, c i ∈ R) (hx : ∀ i, x i ∈ R) (ne : ∑ i, c i * x i ≠ 0) (inv : (∑ i,
      c i * x i)⁻¹ ∈ R) :
    ∃ i, x i ≠ 0 ∧ (x i)⁻¹ ∈ R := by
  have unit : IsUnit (∑ i, (⟨c i, hc i⟩ * ⟨x i, hx i⟩ : R)) :=
    is_unit_iff_finite_place_eq_one.2 (by simpa using ⟨ne, inv⟩)
  obtain ⟨i, -, hi⟩ := IsLocalRing.exists_of_isUnit_sum unit
  exact ⟨i, is_unit_iff_finite_place_eq_one.1 (isUnit_of_mul_isUnit_right hi)⟩

end NumberFieldEmbeddings_1
