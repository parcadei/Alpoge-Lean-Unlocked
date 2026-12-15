module
public import P.UniformBasisBound_M84485

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1 NumberField Polynomial has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

private theorem prime_power_window_self_pow : Num_100 fun b => (b + 2) ^ (b + 2) :=
  ⟨fun _ _ hab => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)),
    fun _ => le_rfl⟩

theorem family_approximation_bound {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)]
    [∀ o, NumberField (F o)] {H : Ω → ℝ} {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]
    {x y w : ∀ o, K o} {n : ℕ} (h : ∀ o, algebraic_approximation_bound (F o) (H o) (x o) (y o) n (w o)) :
    w ∈ pair_generated_subring F H x y := by
  choose P Q hP hQ eva_108 hw using h
  obtain ⟨p, hp, -⟩ := compatible_sections_filtration.exists_common_pairing_cone prime_power_window_self_pow (i := 0) (b := n) P hP
  obtain ⟨q, hq, -⟩ := compatible_sections_filtration.exists_common_pairing_cone prime_power_window_self_pow (i := 0) (b := n) Q hQ
  refine ⟨p, q, fun o => ?_⟩
  rw [eval_section_eq_aeval_aeval, eval_section_eq_aeval_aeval, hp o, hq o]
  exact ⟨eva_108 o, hw o⟩

theorem small_section_family_bound {g d c k n : ℕ} {Ω : Type} {X : Ω → ApproximateRootTranslations g d} {J : Ω → ℝ}
    {e : ∀ o, Fin (dimension_degree_bound g d) → (X o).K} {la : Fin 3 → Fin (dimension_degree_bound g d) → Fin (c + 1)}
    {t : ∀ o, (X o).K} (h : ∀ o, (X o).SmallSectionCondition (J o) (e o) la k n (t o)) :
    BoundedNormalizedSections X J e la k t :=
  ⟨fun o => (h o).mem, family_approximation_bound fun o => (h o).small⟩

end w_arith.scalar_extension_condition_1
