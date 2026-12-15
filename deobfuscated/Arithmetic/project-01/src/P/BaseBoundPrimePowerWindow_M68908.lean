import P.IterateUpperBound_M49271

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open w_arith.V w_arith.AllDegreesForm_1 NumberField

namespace iterate_field_degree_condition

theorem arithmetic_polynomial_bound_mono {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ] {n s k Q Q₁ : ℕ}
    {J : ℝ} (h : arithmetic_polynomial_bound_condition_1 F ι κ n s k Q J) (hQ : Q ≤ Q₁) : arithmetic_polynomial_bound_condition_1 F ι κ n s k Q₁ J := by
  intro z ρ u g τ γ M h1 h2 h3 h4 h5
  refine h z ρ u g τ γ M h1 (fun i => ⟨⟨(h2 i).1.1, fun a => ?_⟩, (h2 i).2⟩) h3 h4 h5
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (translated_modular_norm.integer_invariant_nonneg _)).trans ((h2 i).1.2 a)

theorem base_bound_prime_power_window (B : ℕ → ℕ) : EffectiveForm_1.Num_100 (baseBound_1 B) := by
  refine ⟨fun a b hab => ?_, fun b => Nat.le_add_right _ _⟩
  unfold baseBound_1
  refine Nat.add_le_add ?_ (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem block_product_le_base_bound_1 (B : ℕ → ℕ) (k : ℕ) : B k ≤ baseBound_1 B k := by
  unfold baseBound_1
  exact (Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ k)).trans
    (Nat.le_add_left _ _)

end iterate_field_degree_condition

open iterate_field_degree_condition in
theorem section_field_1 : iterate_field_degree_condition := by
  intro hL B hB
  refine ⟨base_bound_prime_power_window B, ?_⟩
  intro F _ _ ι κ _ _ n s k J h1 h2 h3 h4 h5 blo_104
  have hk := block_product_le_base_bound_1 B k
  exact arithmetic_polynomial_bound_mono (hB F ι κ n s k J h1 h2 h3 h4 h5 (((hL F).2.1 _ _ hk).trans blo_104)) hk

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
