import P.SharpInequalityAt_M24050
import P.Core_M26219
import P.HeightMulLe_M47796

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.derivation_iterate_bound.four_term_bounds
open w_arith Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial _root_.NumberField Module _root_.AbcStatement_1
  Height V V.EffectiveForm_1
open Fintype (card)

section number_field_zeta_condition
variable {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ}

private theorem ht_nonneg_4 (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem height_pow_le (x : F) (m : ℕ) : ht (x ^ m) ≤ m * ht x := by
  induction m with
  | zero => simp [AbcStatement_1.ht]
  | succ m ih =>
    rw [pow_succ]
    have := height_bound_with_error.is_adapted_family.height_mul_le_2 (x ^ m) x
    push_cast
    linarith

private theorem hei_108 {ι : Type} (s : Finset ι) (y : ι → F) :
    ht (∑ i ∈ s, y i) ≤ ∑ i ∈ s, (Real.log 2 + ht (y i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [height_bound_with_error.is_adapted_family.height_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := height_bound_with_error.is_adapted_family.ht_add_le (y a) (∑ i ∈ s, y i)
    linarith

private theorem height_eval_nested_le (hQ : w_arith.V.EffectiveForm_1.quot_of_size_height_bound G) {γ ι : Type} [Fintype γ]
    [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded_1 g P) (c : γ → F) (x : ι → F) :
    ht (eval_sum_vars c x P) ≤ G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) := by
  have h1 : Bounded_1 g (1 : MvPolynomial (γ ⊕ ι) ℤ) := ⟨by simp, by simp [Nat.one_le_two_pow]⟩
  have h := hQ g F (γ ⊕ ι) (Sum.elim c x) (eval_sum_vars c x P) ⟨P, 1, hP, h1, by simp, by
    rw [map_one, one_mul]; rfl⟩
  simpa [Fintype.sum_sum_type] using h

private theorem height_eval_nested_polynomial_le (hQ : w_arith.V.EffectiveForm_1.quot_of_size_height_bound G) {γ ι : Type} [Fintype γ]
    [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : height_polynomial_bound g P) (c : γ → F) (x : ι → F)
    (ϑ : F) : ht (eval_parameter_polynomial c x ϑ P) ≤
      (g + 1) * (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
  unfold eval_parameter_polynomial
  rw [Polynomial.eval₂_eq_sum_range]
  refine (hei_108 _ _).trans ?_
  have theta_pos_1 := ht_nonneg_4 ϑ
  have hS : 0 ≤ ∑ j, ht (c j) + ∑ l, ht (x l) :=
    add_nonneg (Finset.sum_nonneg fun j _ => ht_nonneg_4 _)
        (Finset.sum_nonneg fun l _ => ht_nonneg_4 _)
  have exh_100 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX : 0 ≤ Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ := by
    positivity
  calc ∑ i ∈ Finset.range (P.natDegree + 1),
        (Real.log 2 + ht (eval_sum_vars c x (P.coeff i) * ϑ ^ i))
      ≤ ∑ _i ∈ Finset.range (P.natDegree + 1),
          (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := height_bound_with_error.is_adapted_family.height_mul_le_2 (eval_sum_vars c x (P.coeff i)) (ϑ ^ i)
        have h2 := height_eval_nested_le hQ (hP.2 i) c x
        have h3 := height_pow_le ϑ i
        have hi' : (i : ℝ) ≤ g := by
          have := Finset.mem_range.1 hi
          have := hP.1
          exact_mod_cast (by omega : i ≤ g)
        have h4 : (i : ℝ) * ht ϑ ≤ g * ht ϑ := mul_le_mul_of_nonneg_right hi' theta_pos_1
        linarith
    _ = (P.natDegree + 1 : ℕ) * (Real.log 2 + G g *
        (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hX
        have := hP.1
        push_cast
        exact_mod_cast (by omega : P.natDegree + 1 ≤ g + 1)

end number_field_zeta_condition

def height_growth_bound_1 (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  (g + 1) * (1 + G g * (1 + g + g * g) + g * g) + G g * (1 + g + g * g)

theorem bounded_polynomial_height_estimate {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ}
    (hQ : w_arith.V.EffectiveForm_1.quot_of_size_height_bound G)
    {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ} {D : MvPolynomial (γ ⊕ ι) ℤ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hD : Bounded_1 g D) (hP : height_polynomial_bound g P)
    (hγ : card γ ≤ g) (hι : card ι ≤ g) (c : γ → F) (x : ι → F) (ϑ : F) (J : ℝ) (blo_104 : 1 ≤ J)
    (hc : ∀ j, ht (c j) ≤ J) (hx : ∀ l, ht (x l) ≤ g * J) (theta_pos_1 : ht ϑ ≤ g * J) :
    ht (eval_parameter_polynomial c x ϑ P / eval_sum_vars c x D) ≤ height_growth_bound_1 G g * J := by
  have h_loc_16021 : 0 ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hγ' : (card γ : ℝ) ≤ g := by exact_mod_cast hγ
  have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
  have hSc : ∑ j, ht (c j) ≤ g * J := by
    calc ∑ j, ht (c j) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * J := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * J := mul_le_mul_of_nonneg_right hγ' h_loc_16021
  have h_le_2334 : ∑ l, ht (x l) ≤ g * (g * J) := by
    calc ∑ l, ht (x l) ≤ ∑ _l : ι, (g : ℝ) * J := Finset.sum_le_sum fun l _ => hx l
      _ = card ι * (g * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * (g * J) := mul_le_mul_of_nonneg_right hι' (by positivity)
  have hA : 1 + (∑ j, ht (c j) + ∑ l, ht (x l)) ≤ (1 + g + g * g) * J := by nlinarith
  have hne_106 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have h_mem_251 := mul_le_mul_of_nonneg_left hA hne_106
  have hD' := height_eval_nested_le hQ hD c x
  have hR := height_eval_nested_polynomial_le hQ hP c x ϑ
  have exh_100 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_loc_2994 : (g : ℝ) * ht ϑ ≤ g * (g * J) := mul_le_mul_of_nonneg_left theta_pos_1 hg0
  have combine_arithmetic_bounds : Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ ≤
      (1 + G g * (1 + g + g * g) + g * g) * J := by nlinarith
  have hR' :
      ht (eval_parameter_polynomial c x ϑ P) ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) :=
    hR.trans (mul_le_mul_of_nonneg_left combine_arithmetic_bounds (by positivity))
  calc ht (eval_parameter_polynomial c x ϑ P / eval_sum_vars c x D)
        ≤ ht (eval_parameter_polynomial c x ϑ P) + ht (eval_sum_vars c x D) :=
        height_bound_with_error.is_adapted_family.height_div_le_2 _ _
    _ ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) + G g * ((1 + g + g * g) * J) :=
        add_le_add hR' (hD'.trans h_mem_251)
    _ = height_growth_bound_1 G g * J := by unfold height_growth_bound_1; push_cast; ring

end ExplicitBounds_1.NumberFieldPolynomials_7.derivation_iterate_bound.four_term_bounds
