import P.CutOutInWeight_M09808
import P.ResidueCongrMul_M50120

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair

open Module

namespace SubmoduleFinsuppBasis

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem mul_le_divisor_space_add (hL : Bou_101) (A B : CartierDivisor k F) : galois_double_theta_translate k A * galois_double_theta_translate k B ≤ galois_double_theta_translate k (A + B) := by
  rw [Submodule.mul_le]
  intro f hf g hg
  rw [hL.algebraic_extension_condition_1 k F] at hf hg ⊢
  intro P
  have h := P.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 (hf P) (hg P)
  exact P.place_order_antitone (by simp only [Finsupp.add_apply]; omega) h

omit [IsCurveFunctionField k F] in
theorem submodule_pow_eq_npow (M : Submodule k F) (n : ℕ) : M ^ n = @NPow.npow (Submodule k F) Monoid.toNPow n M := by
  induction n with
  | zero => rw [Submodule.pow_zero]; exact (pow_zero M).symm
  | succ n ih => rw [Submodule.pow_succ, ih]; exact (pow_succ M n).symm

theorem pow_le_divisor_space_nsmul (hL : Bou_101) (A : CartierDivisor k F) (n : ℕ) :
    @NPow.npow (Submodule k F) Monoid.toNPow n (galois_double_theta_translate k A) ≤ galois_double_theta_translate k (n • A) := by
  rw [← submodule_pow_eq_npow]
  induction n with
  | zero =>
    rw [Submodule.pow_zero, zero_smul, Submodule.one_le]
    simpa using constant_mem_zero_divisor_space (k := k) (F := F) hL.algebraic_extension_condition_1 hL.field_algebra_condition 1
  | succ n ih =>
    rw [Submodule.pow_succ, succ_nsmul]
    exact (mul_le_mul' ih le_rfl).trans (mul_le_divisor_space_add hL _ _)

theorem finite_submodule_pow_mul_pow (hL : Bou_101) (X : Frame k F) (U U₁ : Submodule k F) (hU : U ≤ X.R 2 0)
    (h₁ : U₁ ≤ U) : Module.Finite k (U₁ ^ 95 * U ^ 5 : Submodule k F) := by
  have hA : U ≤ galois_double_theta_translate k ((2 : ℤ) • X.K + 0) := hU
  have hle : U₁ ^ 95 * U ^ 5 ≤ galois_double_theta_translate k (95 • ((2 : ℤ) • X.K + 0) + 5 • ((2 : ℤ) • X.K + 0)) :=
    (mul_le_mul' ((pow_le_pow_left' (h₁.trans hA) 95).trans (pow_le_divisor_space_nsmul hL _ 95))
      ((pow_le_pow_left' hA 5).trans (pow_le_divisor_space_nsmul hL _ 5))).trans (mul_le_divisor_space_add hL _ _)
  have := hL.field_algebra_condition_18 k F (95 • ((2 : ℤ) • X.K + 0) + 5 • ((2 : ℤ) • X.K + 0))
  exact Submodule.finiteDimensional_of_le hle

end SubmoduleFinsuppBasis

open SubmoduleFinsuppBasis in
theorem submodule_intermediate_field_property : valuation_base_change_of_differential_model := by
  intro hL h_loc_6384 h_arg_11641 h_loc_8193 k F _ _ _ _ X U U₁ c E hU h₁ hdim hg hme_109 h2 hlo hhi
  obtain ⟨s, hs, s', hs', Γ, hs0, h_ne_zero_1008, hcard, hΓ⟩ := h_loc_6384 k F U₁ E X.K hme_109 h2
  obtain ⟨W, h_mem_1588, h_finite_114, h_le_5489, h_loc_13454⟩ := h_arg_11641 k F X U c Γ hU hdim hg (by omega)
    fun P hP => (hΓ P hP).1
  have hT := h_loc_8193 k F s s' Γ W 95 hs0 h_ne_zero_1008 (fun P hP => (hΓ P hP).2) h_finite_114 h_loc_13454
  have hlo_136 : Submodule.span k {s, s'} ≤ U₁ := by
    rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hs
    · exact hs'
  have hle : (Submodule.span k {s, s'} ^ 95 * W : Submodule k F) ≤ U₁ ^ 95 * U ^ 5 :=
    mul_le_mul' (pow_le_pow_left' hlo_136 95) h_mem_1588
  have := finite_submodule_pow_mul_pow hL X U U₁ hU h₁
  have e := submodule_pow_eq_npow (Submodule.span k {s, s'}) 95
  replace hT := e ▸ hT
  have key : (95 + 1) * finrank k W ≤ finrank k (U₁ ^ 95 * U ^ 5 : Submodule k F) :=
    le_trans hT (Submodule.finrank_mono hle)
  generalize finrank k (U₁ ^ 95 * U ^ 5 : Submodule k F) = b at key ⊢
  generalize finrank k W = a at key h_le_5489
  omega

end w_arith.IntermediateFieldIndependence_2.Pair
