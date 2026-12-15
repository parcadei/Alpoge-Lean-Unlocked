import P.ExistsConjugateCompanionOfTraceZero_M97494

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.bounded_directional_polynomial_tests
open Polynomial NumberFieldPolynomials_7.dedekind_domain_field_condition_2

section Defs
variable {L : Type} [Field L] [CharZero L]

def local_power_series_bound (w : AbsoluteValue L ℝ) (n : ℕ) (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ dedekind_domain_field_condition_2.recursive_coefficients n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (witt_coordinate s) ≤ 1

def power_series_polynomial_bound (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ)
    (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ dedekind_domain_field_condition_2.recursive_coefficients n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧
      w (witt_coordinate s - ρ * e) < 1

def absolute_value_bound_2 (w : AbsoluteValue L ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → local_power_series_bound w n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → w (witt_coordinate x) ≤ B

def absolute_value_power_condition (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → local_power_series_bound w n g →
    power_series_polynomial_bound w q ρ n g → ∀ x, g.eval x = 0 → x ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 x) = (q : ℝ) ^ (-(e : ℝ)) ∧ w (witt_coordinate x - ρ * e) < 1

end Defs

def polynomial_norm_condition_2 : Prop := ∀ (L : Type) [Field L] (g : (PowerSeries L)[X]) (a y : PowerSeries L),
  g.eval (a + y) = 0 → PowerSeries.coeff 0 y ≠ 0 →
  (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) →
  (∑ k ∈ Finset.range (g.natDegree + 1),
    PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k = 0) ∧
        (∑ k ∈ Finset.range (g.natDegree + 1), (k : L) * (PowerSeries.coeff 0
            ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)) * witt_coordinate y +
      ∑ k ∈ Finset.range (g.natDegree + 1),
        PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k * witt_coordinate
            ((hasseDeriv k g).eval a) = 0

def absolute_polynomial_estimate : Prop := ∀ (L : Type) [Field L] (P : (PowerSeries L)[X]) (y : PowerSeries L),
  P.Monic → (∀ k, PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0) → P.eval y = 0 → y ≠ 0 →
      PowerSeries.coeff 0 y ≠ 0

def polynomial_absolute_value_condition_4 : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (g : L[X]) (x a : L),
  g.eval x = 0 → a ≠ x → (∀ b, (derivative g).eval b = 0 → w (x - a) ≤ w (x - b)) →
  (g.comp (C a + C (x - a) * X)).eval 1 = 0 ∧
    (derivative (g.comp (C a + C (x - a) * X))).eval 1 = (x - a) * (derivative g).eval x ∧
    (derivative g).eval x ≠ 0 ∧ (∀ b, (derivative (g.comp (C a + C (x - a) * X))).eval b = 0 → 1 ≤
        w (b - 1)) ∧
    ∀ k, (g.comp (C a + C (x - a) * X)).coeff k = (hasseDeriv k g).eval a * (x - a) ^ k

def absolute_value_polynomial_condition_3 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), g.Monic → g.natDegree = n + 1 →
  (∀ s ∈ dedekind_domain_field_condition_2.recursive_coefficients (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) → g.eval x = 0 →
  ∃ a : PowerSeries L, (a = 0 ∨ (indexed_polynomial_transform_1 n g).eval a = 0) ∧
    (x - a = 0 ∨ PowerSeries.coeff 0 (x - a) ≠ 0) ∧
    w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x) ∧
    (∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x - b)) ∧
    (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) ∧
    (a ≠ 0 → ∀ k ≤ n, (polynomial_transform n k g).eval ((hasseDeriv k g).eval a) = 0)

def inv_factorial_bound_mono : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ)
  (m d : ℕ), m ≤ d → max 1 (w (m.factorial : L))⁻¹ ≤ max 1 (w (d.factorial : L))⁻¹

def absolute_polynomial_condition : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q N : ℕ) (c : ℕ → L)
  (e : ℕ → ℚ) (y : L), q.Prime → N < q → IsNonarchimedean w → y ≠ 0 → c N ≠ 0 →
      ∑ k ∈ Finset.range (N + 1), c k * y ^ k = 0 →
  (∀ k ≤ N, c k ≠ 0 → ¬ q ∣ (e k).den ∧ w (c k) = (q : ℝ) ^ (-(e k : ℝ))) →
  ∃ f : ℚ, ¬ q ∣ f.den ∧ w y = (q : ℝ) ^ (-(f : ℝ))

def zero_case_polynomial_absolute_value_condition : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ) (q N : ℕ)
    (ρ j : L) (z automorphy_factor_norm_bounds : ℕ → L)
  (e : ℕ → ℚ) (f : ℚ), q.Prime → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      ¬ q ∣ f.den →
  ∑ i ∈ Finset.range (N + 1), z i = 0 → ∑ i ∈ Finset.range (N + 1), (i : L) * z i ≠ 0 →
  (∀ k ≤ N, w (z k) ≤ w (∑ i ∈ Finset.range (N + 1), (i : L) * z i)) →
  (∀ k ≤ N, z k ≠ 0 → ¬ q ∣ (e k).den ∧ w (z k) = (q : ℝ) ^ (-((e k + k * f : ℚ) : ℝ)) ∧
    w (automorphy_factor_norm_bounds k - ρ * (e k : L)) < 1) →
  (∑ i ∈ Finset.range (N + 1), (i : L) * z i) * j + ∑ i ∈ Finset.range (N + 1), z i * automorphy_factor_norm_bounds i = 0 →
  w (j - ρ * (f : L)) < 1

def absolute_polynomial_growth_condition : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
  (d n : ℕ), n + 1 ≤ d → absolute_value_bound_2 w n ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n) →
    absolute_value_bound_2 w (n + 1) ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ (n + 1))

def absolute_polynomial_lift_condition : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
  (d n : ℕ), n + 1 ≤ d → IsNonarchimedean w → w (d.factorial : L) = 1 → absolute_value_bound_2 w n 1 →
      absolute_value_bound_2 w (n + 1) 1

def absolute_polynomial_root_condition : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
  (q n : ℕ) (ρ : L), q.Prime → n + 1 < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
    absolute_value_power_condition w q ρ n → absolute_value_power_condition w q ρ (n + 1)

def polynomial_abs_value_bound : Prop := absolute_value_polynomial_bound_3 → absolute_value_polynomial_condition_1 → absolute_polynomial_estimate → absolute_value_polynomial_condition_3
def univariate_abs_bound : Prop := coefficient_absolute_value_bound → absolute_polynomial_estimate → polynomial_norm_condition_2 → polynomial_absolute_value_condition_4 → absolute_value_polynomial_condition_3 →
    inv_factorial_bound_mono → absolute_polynomial_growth_condition
def polynomial_absolute_value_bound_3 : Prop := coefficient_absolute_value_bound → absolute_polynomial_estimate → polynomial_norm_condition_2 → polynomial_absolute_value_condition_4 → absolute_value_polynomial_condition_3 →
    absolute_polynomial_lift_condition
def absolute_polynomial_root_criterion : Prop :=
  coefficient_absolute_value_bound → absolute_polynomial_estimate → polynomial_norm_condition_2 → polynomial_absolute_value_condition_4 → absolute_value_polynomial_condition_3 → absolute_polynomial_condition → zero_case_polynomial_absolute_value_condition →
      absolute_polynomial_root_condition

section PoleBoundData
variable {L : Type} [Field L] [CharZero L]

private theorem absolute_value_condition_zero (w : AbsoluteValue L ℝ) (B : ℝ) : absolute_value_bound_2 w 0 B := by
  intro g hg hd _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero

private theorem power_series_bound_zero (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) :
    absolute_value_power_condition w q ρ 0 := by
  intro g hg hd _ _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero

end PoleBoundData

theorem absolute_value_of_polynomial_bounds (h₁ : polynomial_norm_condition_2) (h₂ : absolute_polynomial_estimate) (h₃ : polynomial_absolute_value_condition_4)
    (h₄ : polynomial_abs_value_bound)
    (h₅ : inv_factorial_bound_mono) (h₆ : absolute_polynomial_condition) (h₇ : zero_case_polynomial_absolute_value_condition) (h₈ : univariate_abs_bound) (h₉ : polynomial_absolute_value_bound_3)
    (h₁₀ : absolute_polynomial_root_criterion) :
    absolute_value_condition_74 := by
  intro hC hS hB
  have cp := h₄ hS hC h₂
  have bs := h₈ hB h₂ h₁ h₃ cp h₅
  have residue_approximation_of_discrete_norm := h₉ hB h₂ h₁ h₃ cp
  have cs := h₁₀ hB h₂ h₁ h₃ cp h₆ h₇
  refine ⟨?_, ?_⟩
  · intro L _ _ _ w d n g x hn hg exists_weighted_homogeneous_monic_relation hx hx0 hsym
    have bound : ∀ m ≤ d, absolute_value_bound_2 w m
        ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ m) := by
      intro m
      induction m with
      | zero => intro _; exact absolute_value_condition_zero w _
      | succ m ih => intro hm; exact bs L w d m hm (ih (by omega))
    have symplectic_phase_eq : ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ →
        w ρ ≤ 1 → ∀ m ≤ d, absolute_value_power_condition w q ρ m := by
      intro q ρ hq hdi_100 hna hwq hρ m
      induction m with
      | zero => intro _; exact power_series_bound_zero w q ρ
      | succ m ih => intro hm; exact cs L w q m ρ hq (by omega) hna hwq hρ (ih (by omega))
    refine ⟨bound n hn g hg exists_weighted_homogeneous_monic_relation hsym x hx hx0, ?_⟩
    intro q ρ hq hdi_100 hna hwq hρ hcong
    exact symplectic_phase_eq q ρ hq hdi_100 hna hwq hρ n hn g hg exists_weighted_homogeneous_monic_relation hsym hcong x hx hx0
  · intro L _ _ _ w d n g x hn hg exists_weighted_homogeneous_monic_relation hx hna hd hsym
    have inertia_action_of_finite_order : ∀ m ≤ d, absolute_value_bound_2 w m 1 := by
      intro m
      induction m with
      | zero => intro _; exact absolute_value_condition_zero w _
      | succ m ih => intro hm; exact residue_approximation_of_discrete_norm L w d m hm hna hd (ih (by omega))
    by_cases hx0 : x = 0
    · subst hx0; simp [witt_coordinate]
    · exact inertia_action_of_finite_order n hn g hg exists_weighted_homogeneous_monic_relation hsym x hx hx0

end ExplicitBounds_1.NumberFieldPolynomials_7.bounded_directional_polynomial_tests
