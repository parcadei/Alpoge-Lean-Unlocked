module
public import P.DerivationConstraintOfEtale_M56876
public import P.ExceptionalMono_M91777

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights
open AbcStatement_1 NumberField Height Module MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_1

namespace ArithmeticPolynomials_1

theorem linear_bound_of_coupled_inequalities {X Y A t m R : ℝ} (E : ℝ) (hA : 0 < A) (ht : 0 ≤ t) (h1 : X ≤ A * (1 + Y))
    (h2 : Y ≤ m * t + 1 / (2 * A) * X + R) (hE : 2 * A * m ≤ E) : X ≤ E * t + 2 * A * (1 + R) := by
  have h3 : A * Y ≤ A * (m * t) + X / 2 + A * R := by
    have := mul_le_mul_of_nonneg_left h2 hA.le
    have e : A * (m * t + 1 / (2 * A) * X + R) = A * (m * t) + X / 2 + A * R := by field_simp
    linarith
  have h4 : 2 * A * m * t ≤ E * t := mul_le_mul_of_nonneg_right hE ht
  nlinarith

theorem pair_height_nonneg (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.projective_height_1 y := by
  unfold Pair.projective_height_1
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

theorem log_abs_discr_nonneg_2 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem exists_polynomial_of_independent_ratios {G : ℕ → ℕ} (hS : Lang_1.prime_power_specialization_condition G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} {m : ℕ} {f : Fin (P.n + 1) → P.K} (hf : height_pair_condition_1 g P T m 0 f)
    (hind : AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) :
    ∃ (p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
      (∀ i, Bounded_1 (G (2 * g)) (p i) ∧ q * f i = aeval P.x (p i)) ∧
      ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises_1 P.x y →
        Exceptional_1 (G (2 * g)) (y ∘ T) ∨
          logHeight y / finrank ℚ F ≤
            G (2 * g) * (1 + (logHeight fun i => aeval y (p i)) / finrank ℚ F) := by
  obtain ⟨p, q, hpq, hy⟩ := hS (2 * g) P T f (pair_bound_mono (by omega) hf.1) hind
    (fun i => quot_of_size_div_of_common_denom (jacobian_ne_zero_of_comparison_some hf.1) hf.2.2 i 0)
  refine ⟨p, q, hpq, ?_⟩
  intro F _ _ y hy'
  refine (hy F y hy').imp id fun h => ?_
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hd]
  calc logHeight y ≤ (G (2 * g) : ℝ) * ((finrank ℚ F : ℝ) + logHeight fun i => aeval y (p i)) := h
    _ = (G (2 * g) : ℝ) * (1 + (logHeight fun i => aeval y (p i)) / finrank ℚ F) * finrank ℚ F := by
      field_simp

theorem exists_bounded_polynomial_parameter {G : ℕ → ℕ} (hG : Num_100 G) (g : ℕ) :
    ∃ g', g' + 1 = 2 * G (2 * g) ∧ g ≤ g' ∧ G (2 * g) ≤ g' := by
  have h1 := prime_power_window_sq hG (2 * g)
  have h2 := three_mul_le_prime_power_window hG (2 * g)
  exact ⟨2 * G (2 * g) - 1, by omega, by omega, by omega⟩

theorem bombieri_lang_height_of_valuation_bound {G G' : ℕ → ℕ} (hL : Lift G G') (hS : Lang_1.prime_power_specialization_condition G)
    (hV : height_comparison_principle G) : bombieri_lang_height_condition_5 G' := by
  intro g P T m f h_le_6850 h_le_5518 hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := exists_polynomial_of_independent_ratios hS h_le_6850 hind
  obtain ⟨g', hg', hgg', h_le_8053⟩ := exists_bounded_polynomial_parameter hL.1 g
  have exists_homogeneous_specialization : m ≤ g := by have := h_le_6850.2.1; omega
  obtain ⟨e1, e2, -, -, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq⟩ := large_degree_power_bounds (d := finrank ℚ F) hL exists_homogeneous_specialization hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (exceptional_mono_1 e1 hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (height_pair_condition_mono hgg' h_le_6850) (matrix_norm_convexity_mono hgg' h_le_5518)
      (fun i => effective_form_bound_mono h_le_8053 (hpq i).1) (fun i => (hpq i).2) F y hy with hE | hY
  · exact Or.inl (exceptional_mono_1 e2 hE)
  right
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G (2 * g) : ℝ) := by exact_mod_cast hg'
  simp only [Nat.cast_zero, zero_add, hc] at hY
  have hA : (0 : ℝ) < G (2 * g) := by
    have := prime_power_window_sq hL.1 (2 * g)
    exact_mod_cast (show 0 < G (2 * g) by omega)
  refine (linear_bound_of_coupled_inequalities (G' g) hA (pair_height_nonneg P y) hX hY (by exact_mod_cast integral_polynomial_hypothesis_of_aux_conditions)).trans ?_
  have h_lt_325 := log_abs_discr_nonneg_2 F
  have h_loc_10774 : (2 * G (2 * g) * (1 + G (g' + finrank ℚ F)) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast eval_zero_combination_eq_sq
  have h7 := mul_le_mul_of_nonneg_right h_loc_10774 (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
  have h_loc_9582 : (0 : ℝ) ≤ G (2 * g) * Real.log |(discr F : ℝ)| := mul_nonneg hA.le h_lt_325
  nlinarith

theorem valuation_bound_of_degree_height_1 {G G' : ℕ → ℕ} (hL : Lift G G') (hS : Lang_1.prime_power_specialization_condition G)
    (hV : degree_height_condition_1 G) : bombieri_lang_height_condition_1 G' := by
  intro g P T m f h_le_6850 h_le_5518 hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := exists_polynomial_of_independent_ratios hS h_le_6850 hind
  obtain ⟨g', hg', hgg', h_le_8053⟩ := exists_bounded_polynomial_parameter hL.1 g
  have exists_homogeneous_specialization : m ≤ g := by have := h_le_6850.2.1; omega
  obtain ⟨-, -, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq⟩ := large_degree_power_bounds (d := finrank ℚ F) hL exists_homogeneous_specialization hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (exceptional_mono_1 (show G (2 * g) ≤ faltings_coset_bound G' g (finrank ℚ F) from spe_100) hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (height_pair_condition_mono hgg' h_le_6850) (matrix_norm_convexity_mono hgg' h_le_5518)
      (fun i => effective_form_bound_mono h_le_8053 (hpq i).1) (fun i => (hpq i).2) F y hy with hE | hY
  · exact Or.inl
      (exceptional_mono_1 (show faltings_coset_bound G g' (finrank ℚ F) ≤ faltings_coset_bound G' g (finrank ℚ F) from finite_prime_condition_of_max_valuation_diff) hE)
  right
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G (2 * g) : ℝ) := by exact_mod_cast hg'
  simp only [Nat.cast_zero, zero_add, hc] at hY
  have hA : (0 : ℝ) < G (2 * g) := by
    have := prime_power_window_sq hL.1 (2 * g)
    exact_mod_cast (show 0 < G (2 * g) by omega)
  refine (linear_bound_of_coupled_inequalities (G' g) hA (pair_height_nonneg P y) hX hY (by exact_mod_cast integral_polynomial_hypothesis_of_aux_conditions)).trans ?_
  have hd : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| / finrank ℚ F :=
    div_nonneg (log_abs_discr_nonneg_2 F) (Nat.cast_nonneg _)
  have h_loc_1147 : (2 * G (2 * g) * m : ℝ) ≤ G' g := by exact_mod_cast integral_polynomial_hypothesis_of_aux_conditions
  have h_loc_10774 : (2 * G (2 * g) * (1 + G (g' + finrank ℚ F)) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast eval_zero_combination_eq_sq
  have h7 := mul_le_mul_of_nonneg_right h_loc_1147 hd
  nlinarith

end ArithmeticPolynomials_1

open ArithmeticPolynomials_1

theorem number_field_mv_polynomial_property : lifted_basis_valuation_bound := fun _ _ hL hS => ⟨bombieri_lang_height_of_valuation_bound hL hS, valuation_bound_of_degree_height_1 hL hS⟩

end w_arith.NumberFieldProjectiveHeights
