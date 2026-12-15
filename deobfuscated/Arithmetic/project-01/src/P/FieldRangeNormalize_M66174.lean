import P.ExplicitInequalities_M86570
import P.ExistsUniformModelThreshold_M15100

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.field_bound_of_weighted_order

open ComplexArithmetic.K

variable {g M N c : ℕ}

def scale_relation_witnesses (c₀ : 0 < c) (h : c * M = N) (b : FiniteRelationWitnesses (Fin g) M) : FiniteRelationWitnesses (Fin g) N :=
  (fun i => ⟨c * b.1 i, h ▸ Nat.mul_lt_mul_of_pos_left (b.1 i).2 c₀⟩,
    fun i => ⟨c * b.2 i, h ▸ Nat.mul_lt_mul_of_pos_left (b.2 i).2 c₀⟩)

theorem field_range_normalize (c₀ : 0 < c) (h : c * M = N) (b : FiniteRelationWitnesses (Fin g) M) : field_range_le_of_ratios_generate (scale_relation_witnesses c₀ h b) = field_range_le_of_ratios_generate b := by
  subst h
  have c₁ : (c : ℝ) ≠ 0 := by exact_mod_cast c₀.ne'
  ext i <;> simp only [field_range_le_of_ratios_generate, scale_relation_witnesses, Nat.cast_mul] <;> rw [mul_div_mul_left _ _ c₁]

theorem theta_summand_smul (c₀ : 0 < c) (h : c * M = N) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : FiniteRelationWitnesses (Fin g) M)
    (x : V (Fin g)) : theta_series_summand M Ω b ((c : ℝ) • x) = theta_series_summand N Ω (scale_relation_witnesses c₀ h b) x := by
  have e : (M : ℝ) • (c : ℝ) • x = (N : ℝ) • x := by rw [smul_smul, ← h]; push_cast; ring_nf
  simp only [theta_series_summand, exi_109, valuation_comparison_of_linear_forms, Matrix.of_apply, field_range_normalize, e]

theorem coefficient_eq_generic_point_value (c₀ : 0 < c) (h : c * 8 = N) {Ω : Matrix (Fin g) (Fin g) ℂ} (h_mem_2487 : Ω.IsSymm)
    (b : FiniteRelationWitnesses (Fin g) 8) : theta_coefficient 8 Ω b = exi_109 N Ω 0 (scale_relation_witnesses c₀ h b) := by
  simp [theta_coefficient, exi_109, valuation_comparison_of_linear_forms, field_range_normalize, sym, glued_value_none h_mem_2487, AdjointGeneratingTriple.ex_zero_2]

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.field_bound_of_weighted_order
