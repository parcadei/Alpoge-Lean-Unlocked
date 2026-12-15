import P.NumberFieldPolynomialCondition_M01500

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open NumberField

private lemma house_le_of_forall_norm_le {F : Type} [Field F] [NumberField F] (y : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ y‖ ≤ B) : house y ≤ B := by
  rw [house_eq_sup']
  have : Finset.univ.sup' Finset.univ_nonempty (fun φ : F →+* ℂ => ‖φ y‖₊) ≤ ⟨B, hB⟩ :=
    Finset.sup'_le _ _ fun φ _ => (NNReal.coe_le_coe (r₂ := ⟨B, hB⟩)).mp (h φ)
  exact_mod_cast this

private lemma abs_norm_eq_prod_infinite_places {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
  push_cast
  rfl

private lemma abs_integral_norm_le {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ) (hc : 1 ≤ twice_degree_sq_mul_exp_log_discriminant F * c)
    (hx : integer_size_condition x c) :
    (twice_degree_sq_mul_exp_log_discriminant F * c) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| ∧
      |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ (3 * twice_degree_sq_mul_exp_log_discriminant F * c) ^ Module.finrank ℚ F := by
  rw [abs_norm_eq_prod_infinite_places, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow_eq_pow_sum]
  refine ⟨Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_,
    Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_⟩
  · exact pow_le_pow_left₀ (by linarith) (hx w).1 _
  · exact pow_le_pow_left₀ (by positivity) (hx w).2 _

theorem logarithmic_height_theorem : arithmetic_polynomial_condition_9 := by
  intro F _ _ x c hc hx
  have hB : (0 : ℝ) ≤ 3 * twice_degree_sq_mul_exp_log_discriminant F * c := by linarith
  have hconj : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ 3 * twice_degree_sq_mul_exp_log_discriminant F * c := fun φ => by
    rw [← InfinitePlace.apply]
    exact (hx _).2
  have h_loc_2879 : house (x : F) ≤ 3 * twice_degree_sq_mul_exp_log_discriminant F * c := house_le_of_forall_norm_le _ hB hconj
  obtain ⟨hlo, hhi⟩ := abs_integral_norm_le x c hc hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hN1 : 1 ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := le_trans (one_le_pow₀ hc) hlo
  have mul_map_div_of_fixed : w_arith.derivation_finset_prod (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    simp only [w_arith.derivation_finset_prod, max_eq_right hN1]
  refine ⟨fun φ => ?_, h_loc_2879, ?_, ?_⟩
  · refine h_loc_2879.trans ?_
    have := (hx (InfinitePlace.mk φ)).1
    rw [InfinitePlace.apply] at this
    linarith
  · rw [w_arith.AllDegreesForm_1.log_residue_norm, mul_map_div_of_fixed, le_div_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hlo
  · rw [w_arith.AllDegreesForm_1.log_residue_norm, mul_map_div_of_fixed, div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hhi

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
