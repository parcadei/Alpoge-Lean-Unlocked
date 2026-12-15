module
public import P.SumNatAbsCoeffAddLe_M98327
import P.FinitePlaceIntCastLeOne_M75433
import P.PadicCoordinateEvalMap_M10793
import P.NumberFieldLogProductFormula_M08182

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel Corollaries_1.Curves_1

private lemma cast_shifted_coordinates (x y : ℤ) (i : Fin 4) :
    rational_coordinate_tuple x y ((![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) i) =
      ((![x, y, x + 1, y + 1] i : ℤ) : ℚ) := by
  fin_cases i <;> simp [rational_coordinate_tuple]

private lemma four_coordinate_specialization (n : ℕ) (φ : ℤ[X]) (x y : ℤ)
    (h_loc_10489 : ((padic_coordinate_eval (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0) (i : Fin 4) :
    coordinate_minor (rational_coordinate_tuple x y) (rational_polynomial_row n φ x y)
        (fun _ => (![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) i) =
      1 / ((padic_coordinate_eval (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) *
        ![((padic_coordinate_eval (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / x, -((padic_coordinate_eval (n - 1) (derivative φ) x y : ℤ) : ℚ) / y,
      ((padic_coordinate_eval (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / (x + 1),
      -((padic_coordinate_eval (n - 1) (derivative φ) x y : ℤ) : ℚ) / (y + 1)] i := by
  fin_cases i <;> simp [coordinate_minor, Matrix.det_unique, rational_coordinate_tuple, rational_polynomial_row] at h_loc_10489 ⊢ <;> field_simp

theorem homogeneous_derivative_estimate {n : ℕ} (hn : 1 ≤ n) {φ : ℤ[X]} {m x y R : ℤ} {B E : ℝ} (hm : m ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (heq : padic_coordinate_eval n φ x y = m)
    (h_loc_10489 : padic_coordinate_eval (n - 1) (n • φ - X * derivative φ) x y ≠ 0) (hR : R ≠ 0)
    (height_ratio_le : ∀ q : ℤ, q ∣ padic_coordinate_eval (n - 1) (derivative φ) x y → q ∣ padic_coordinate_eval (n - 1) (n • φ - X * derivative φ) x y → q ∣ R)
    (h_loc_14348 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |((padic_coordinate_eval (n - 1) (derivative φ) x y : ℤ) : ℝ)|
      |((padic_coordinate_eval (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℝ)|)
    (h_loc_18716 : projective_integrality_at (coefficient_vector n φ m) (rational_coordinate_tuple x y) (rational_polynomial_row n φ x y) E) :
    ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B - Real.log |(R : ℝ)| ≤ E := by
  classical
  have h_loc_7119 : x * padic_coordinate_eval (n - 1) (derivative φ) x y + y * padic_coordinate_eval (n - 1) (n • φ - X * derivative φ) x y =
      (n : ℤ) * m := by
    rw [padic_coordinate_euler_identity hn, heq]
  obtain ⟨a, b, ha, hb, hunit, hle⟩ := integer_pair_bound_of_common_divisor hn hx hy hR h_loc_7119 height_ratio_le h_loc_14348
  have h_loc_15774 : ((padic_coordinate_eval (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h_loc_10489
  have hc : 1 / ((padic_coordinate_eval (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0 := one_div_ne_zero h_loc_15774
  have blo_104 := h_loc_18716 (fun v _ => (![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) (a v))
    (fun w _ => (![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) (b w))
    (fun v => by rw [four_coordinate_specialization n φ x y h_loc_15774]; exact mul_ne_zero hc (ha v))
    (fun w => by rw [four_coordinate_specialization n φ x y h_loc_15774]; exact mul_ne_zero hc (hb w))
  have hfin : ∀ w : FinitePlace ℚ, ¬ ((∀ j, coefficient_vector n φ m j ≠ 0 → w (coefficient_vector n φ m j) = 1) ∧
      ∃ _ : Unit, w (rational_coordinate_tuple x y ((![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) (b w))) ≠ 1) := by
    rintro w ⟨szp_100, -, hs⟩
    apply hs
    rw [cast_shifted_coordinates]
    refine hunit w ?_
    have hm1 : w (m : ℚ) = 1 := by simpa [coefficient_vector] using szp_100 (.inr 0) (by simpa [coefficient_vector] using hm)
    have hn1 : w (n : ℚ) = 1 := by
      simpa [coefficient_vector] using szp_100 (.inr 1) (by simp [coefficient_vector]; omega)
    push_cast
    rw [map_mul, hn1, hm1, one_mul]
  simp only [hfin, four_coordinate_specialization n φ x y h_loc_15774, ite_false, sub_zero] at blo_104
  have hrange : (Set.range fun w : FinitePlace ℚ => ![((padic_coordinate_eval (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / x, -((padic_coordinate_eval (n - 1) (derivative φ) x y : ℤ) : ℚ) / y,
      ((padic_coordinate_eval (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / (x + 1),
      -((padic_coordinate_eval (n - 1) (derivative φ) x y : ℤ) : ℚ) / (y + 1)] (b w)).Finite :=
    (Set.finite_range _).subset (by rintro _ ⟨w, rfl⟩; exact ⟨b w, rfl⟩)
  have hsum := finite_log_scale_identity hc _ _ ha hb hrange
  rw [adelic_height_sum, Module.finrank_self, Nat.cast_one, div_one] at hsum
  linarith

end Corollaries_1.Integral
