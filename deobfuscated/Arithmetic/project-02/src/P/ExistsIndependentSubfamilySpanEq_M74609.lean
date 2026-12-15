import P.OrdDiv_M74670

noncomputable section
namespace w_arith.UniformTestBounds.ValuationSubmodules
open has_bounded_polynomial_representation.V Module

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k] [Mie_100 k F]

def mat_100 (E : Isr_100 k F) (S : Finset (PadicComplexValuation k F)) : Isr_100 k F := E - 2 • ∑ P ∈ S, field_range_le_of_ratios_generate P

omit [IsAlgClosed k] [CharZero k] [Mie_100 k F] in
theorem local_correction_apply (E : Isr_100 k F) (S : Finset (PadicComplexValuation k F)) (P : PadicComplexValuation k F) :
    mat_100 E S P = if P ∈ S then E P - 2 else E P := by
  simp only [mat_100, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq']
  split_ifs <;> simp

omit [IsAlgClosed k] [CharZero k] [Mie_100 k F] in
theorem path_subspace_le_sup (E : Isr_100 k F) (S : Finset (PadicComplexValuation k F)) : mat_100 E S ≤ E := fun P => by
  rw [local_correction_apply]; split_ifs <;> omega

omit [IsAlgClosed k] [CharZero k] [Mie_100 k F] in
theorem degree_sub_twice_place_sum (E : Isr_100 k F) (S : Finset (PadicComplexValuation k F)) : (mat_100 E S).degree = E.degree - 2 * S.card := by
  simp [mat_100, map_sub, map_nsmul, map_sum, Finsupp.degree_single]

theorem divisor_space_le_of_sub_place (blo_104 : UniformTestBounds.NormalizedMomentBounds) {E E' : Isr_100 k F} {P : PadicComplexValuation k F} (hE : E' P = E P)
    (hd : 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) ≤ E'.degree) : ¬ galois_double_theta_translate E' ≤ galois_double_theta_translate (E - field_range_le_of_ratios_generate P) := fun h => by
  have e : galois_double_theta_translate (E' - field_range_le_of_ratios_generate P) = galois_double_theta_translate E' := le_antisymm (theta_translate_mono (sub_le_self _ (by simp))) fun x hx => by
    refine mem_divisor_space_iff.2 fun Q => ?_
    rcases eq_or_ne Q P with rfl | q
    · simpa [Finsupp.sub_apply, hE] using mem_divisor_space_iff.1 (h hx) Q
    · simpa [Finsupp.sub_apply, Finsupp.single_eq_of_ne q] using mem_divisor_space_iff.1 hx Q
  have r1 := (blo_104 k F).1 E' (by omega)
  have r2 := (blo_104 k F).1 (E' - field_range_le_of_ratios_generate P) (by rw [map_sub, Finsupp.degree_single]; omega)
  have e' : lie_residual_commutes (E' - field_range_le_of_ratios_generate P) = lie_residual_commutes E' := congrArg (fun V : Submodule k F => finrank k V) e
  rw [e', map_sub, Finsupp.degree_single] at r2
  omega

theorem exists_section_avoiding_finite_set {E : Isr_100 k F} {S T : Finset (PadicComplexValuation k F)} {x : F} (hx : x ∈ galois_double_theta_translate E)
    (hS : ∀ P ∈ S, P.1 x = WithZero.exp (E P)) (hT : ∀ P ∈ T, P ∉ S → ¬ galois_double_theta_translate (mat_100 E S) ≤ galois_double_theta_translate (E - field_range_le_of_ratios_generate P)) :
    ∃ y ∈ galois_double_theta_translate E, (∀ P ∈ S ∪ T, P.1 y = WithZero.exp (E P)) ∧
      ∀ P ∈ S, P.1 (y - x) ≤ WithZero.exp (E P - 2) := by
  classical
  set W := (k ∙ x) ⊔ galois_double_theta_translate (mat_100 E S)
  have hW : W ≤ galois_double_theta_translate E := sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hx) (theta_translate_mono (path_subspace_le_sup E S))
  have lie_span_square_zero : ∀ P ∈ S, galois_double_theta_translate (mat_100 E S) ≤ galois_double_theta_translate (E - field_range_le_of_ratios_generate P) := fun P hP => theta_translate_mono fun Q => by
    rw [local_correction_apply, Finsupp.sub_apply, Finsupp.single_apply]
    by_cases h : P = Q
    · subst h; simp only [hP, if_true]; omega
    · simp only [h, if_false, sub_zero]; split_ifs <;> omega
  obtain ⟨f, hf, hfe⟩ := exists_simultaneous_exact_valuations hW (S ∪ T) fun P hP c => by
    by_cases h : P ∈ S
    · exact (mem_section_diff_iff_valuation_eq hx).2 (hS P h) (c (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)))
    · exact hT P ((Finset.mem_union.1 hP).resolve_left h) h (le_sup_right.trans c)
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hy
  by_cases s0 : s = 0
  · subst s0
    refine ⟨_, hW hf, hfe, fun P hP => absurd (lie_span_square_zero P hP hz) ?_⟩
    have := (mem_section_diff_iff_valuation_eq (hW hf)).2 (hfe P (Finset.mem_union_left _ hP))
    simpa using this
  refine ⟨s⁻¹ • (s • x + z), Submodule.smul_mem _ _ (hW hf), fun P hP => ?_, fun P hP => ?_⟩
  · rw [Algebra.smul_def, map_mul, P.2.2 _ (inv_ne_zero s0), one_mul]
    exact hfe P hP
  · rw [smul_add, smul_smul, inv_mul_cancel₀ s0, one_smul, add_sub_cancel_left, Algebra.smul_def, map_mul,
      P.2.2 _ (inv_ne_zero s0), one_mul]
    have := mem_divisor_space_iff.1 hz P
    rwa [local_correction_apply, ite_eq_left_iff.mpr (fun h => absurd hP h)] at this

theorem exists_independent_subfamily_span_eq (blo_104 : UniformTestBounds.NormalizedMomentBounds) {E : Isr_100 k F} {S : Finset (PadicComplexValuation k F)} {τ : PadicComplexValuation k F → F}
    (hτ : ∀ P ∈ S, P.1 (τ P) = WithZero.exp (E P)) (hE : 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) + 2 * S.card + 1 ≤ E.degree) :
    ∃ y₀ ∈ galois_double_theta_translate E, ∃ y₁ ∈ galois_double_theta_translate E, y₀ ≠ 0 ∧ (∀ P, P.1 y₀ = WithZero.exp (E P) ∨ P.1 y₁ = WithZero.exp (E P)) ∧
      ∀ P ∈ S, P.1 (y₀ - τ P) ≤ WithZero.exp (E P - 2) ∧
        P.1 (y₁ - τ P * (1 + P.u)) ≤ WithZero.exp (E P - 2) := by
  have hd : 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) ≤ (mat_100 E S).degree := by rw [degree_sub_twice_place_sum]; omega
  have h_le_1072 : ∀ P, P ∉ S → ¬ galois_double_theta_translate (mat_100 E S) ≤ galois_double_theta_translate (E - field_range_le_of_ratios_generate P) := fun P hP =>
    divisor_space_le_of_sub_place blo_104 (by rw [local_correction_apply, if_neg hP]) hd
  have lt : ∀ P : PadicComplexValuation k F, WithZero.exp (E P - 2) < WithZero.exp (E P) := fun P => WithZero.exp_lt_exp.2 (by omega)
  have exists_glued_residue_data : ∀ a : PadicComplexValuation k F → F, (∀ P ∈ S, P.1 (a P) ≤ WithZero.exp (E P)) →
      ∃ x ∈ galois_double_theta_translate E, ∀ P ∈ S, P.1 (x - a P) ≤ WithZero.exp (E P - 2) := by
    intro a ha
    have hα : (fun P => if P ∈ S then a P else 0) ∈ period_map_absolute_value_bound E := fun P => by
      by_cases h : P ∈ S
      · simpa [h] using ha P h
      · simp [h]
    obtain ⟨x, hx, h⟩ := (blo_104 k F).2 E (mat_100 E S) (path_subspace_le_sup E S) (by omega) _ hα
    refine ⟨x, hx, fun P hP => ?_⟩
    have h' : P.1 ((fun P => if P ∈ S then a P else 0) P - x) ≤ WithZero.exp (mat_100 E S P) := h P
    rw [Valuation.map_sub_swap]
    simpa [hP, local_correction_apply] using h'
  have u1 : ∀ P : PadicComplexValuation k F, P.1 (1 + P.u) = 1 := fun P =>
    Valuation.map_one_add_of_lt _ (by rw [P.uniformizer_spec.1, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by omega))
  obtain ⟨x₀, hx₀, j₀⟩ := exists_glued_residue_data τ fun P hP => (hτ P hP).le
  obtain ⟨x₁, hx₁, j₁⟩ := exists_glued_residue_data (fun P => τ P * (1 + P.u)) fun P hP => by rw [map_mul, u1, mul_one, hτ P hP]
  have e₀ : ∀ P ∈ S, P.1 x₀ = WithZero.exp (E P) := fun P hP => by
    rw [← hτ P hP]; exact Valuation.map_eq_of_sub_lt _ ((j₀ P hP).trans_lt (by rw [hτ P hP]; exact lt P))
  have e₁ : ∀ P ∈ S, P.1 x₁ = WithZero.exp (E P) := fun P hP => by
    have : P.1 (τ P * (1 + P.u)) = WithZero.exp (E P) := by rw [map_mul, u1, mul_one, hτ P hP]
    rw [← this]; exact Valuation.map_eq_of_sub_lt _ ((j₁ P hP).trans_lt (by rw [this]; exact lt P))
  obtain ⟨P₀, hP₀⟩ := Infinite.exists_notMem_finset S
  obtain ⟨y₀, hy₀, f₀, g₀⟩ := exists_section_avoiding_finite_set (T := {P₀}) hx₀ e₀ fun P hP h => by
    rw [Finset.mem_singleton] at hP; subst hP; exact h_le_1072 _ h
  have frame_residual : y₀ ≠ 0 := ne_zero_of_valuation_eq_exp (f₀ P₀ (by simp))
  have h_loc_2979 : {P : PadicComplexValuation k F | P.1 y₀ ≠ WithZero.exp (E P)}.Finite := ((finite_valuation_ne_one frame_residual).union E.support.finite_toSet).subset
    fun P h => by
      by_contra c
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not, Finset.mem_coe, Finsupp.mem_support_iff] at c
      exact h (by rw [c.1, c.2, WithZero.exp_zero])
  obtain ⟨y₁, hy₁, f₁, g₁⟩ := exists_section_avoiding_finite_set (T := h_loc_2979.toFinset) hx₁ e₁ fun P _ h => h_le_1072 P h
  refine ⟨y₀, hy₀, y₁, hy₁, frame_residual, fun P => ?_, fun P hP => ⟨?_, ?_⟩⟩
  · by_cases h : P.1 y₀ = WithZero.exp (E P)
    · exact .inl h
    · exact .inr (f₁ P (Finset.mem_union_right _ (by simpa using h)))
  · rw [show y₀ - τ P = (y₀ - x₀) + (x₀ - τ P) by ring]
    exact Valuation.map_add_le _ (g₀ P hP) (j₀ P hP)
  · rw [show y₁ - τ P * (1 + P.u) = (y₁ - x₁) + (x₁ - τ P * (1 + P.u)) by ring]
    exact Valuation.map_add_le _ (g₁ P hP) (j₁ P hP)

end w_arith.UniformTestBounds.ValuationSubmodules
