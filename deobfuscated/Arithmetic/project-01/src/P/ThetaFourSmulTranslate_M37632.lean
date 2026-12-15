import P.MemAndValuationLtOneOfSpecialization_M09867

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.dedekind_arithmetic_condition_71

open ComplexArithmetic.K is_dependent_over_set Eff_100

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem theta_four_smul_translate (h : Adj_101 Ω) (a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    exi_110 4 Ω (4 • (a + exists_kernel_vector_or_bounded_multiplier l)) = ex (256 * sym a (exists_kernel_vector_or_bounded_multiplier l)) • exi_110 4 Ω (4 • a) := by
  have e1 : 4 • exists_kernel_vector_or_bounded_multiplier l = exists_kernel_vector_or_bounded_multiplier (4 • l) := by
    ext i <;> simp [exists_kernel_vector_or_bounded_multiplier]
  have e2 : ∀ x : V (Fin g), 4 • x = (4 : ℝ) • x := fun x => by
    rw [← Nat.cast_smul_eq_nsmul ℝ]; norm_num
  rw [smul_add, e1, h.even_theta_lattice_translate (m := 4) (by decide) (4 • a) (4 • l), ← e1, e2 a, e2 (exists_kernel_vector_or_bounded_multiplier l),
    sym_smul_left_2, sym_smul_right]
  congr 2
  push_cast; ring

theorem theta_four_smul_differentiable (h : Adj_101 Ω) (b : FiniteRelationWitnesses (Fin g) 4) : DifferentiablePointGerm Ω 256 fun a => exi_110 4 Ω (4 • a) b := by
  obtain ⟨f, hf, e⟩ := h.integral_of_derivation_valuation_bounds.trdeg_of_independent_coordinate_polynomials h (field_range_le_of_ratios_generate b)
  refine ⟨fun z => f ((16 : ℂ) • z), by fun_prop, fun a => ?_⟩
  have h_loc_7607 : ((4 : ℕ) : ℝ) • (4 • a) = (16 : ℝ) • a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  simp only [exi_110]
  rw [h_loc_7607, e, Prod.smul_fst, valuation_estimate_smul, scale_estimate_real_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  congr 2
  push_cast; ring

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.dedekind_arithmetic_condition_71
