import P.NumberFieldCoordinateConditions_M69038
import P.LocalCongruenceOfIntertwining_M38533

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.FiniteFieldExtension
open Submodule Set
theorem differential_span_of_derivation_stability : UniformBounds_1.absolute_value_bound_statement := by
  intro Ω R _ _ _ _ _ κ _ _ y D exists_valuation_comparison_family M x θ e N dyadic_quadratic_valuation_bound τ _ δ V m ρ hδ fg m0
  have o : 1 ∈ map_aeval_eq_zero_of_ker_le Ω x := subset_span (dyadic_quadratic_valuation_bound.mem (.inl rfl))
  have tez_100 : 1 ∈ directional_polynomial_function_condition Ω (D ·) x := by
    have : ∀ b : Option κ, ∃ i, x i = b.elim 1 y := fun b => dyadic_quadratic_valuation_bound.mem (by
      cases b
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    choose J blo_104 using this
    exact subset_span ⟨J, bordered_matrix_identity (D ·) (x ∘ J) (blo_104 none) (fun a => (D a).map_one_eq_zero) fun a b => (congrArg (D a) (blo_104 (some b))).trans (exists_valuation_comparison_family.dual a b)⟩
  obtain ⟨c, d, d0, d1, h⟩ := specializes_of_normalized_monomials x rfl o dyadic_quadratic_valuation_bound.top dyadic_quadratic_valuation_bound.ne δ hδ fg
  obtain ⟨l, hl⟩ : ∃ l, l = ρ * (Fintype.card κ + 1) + 3 * c * ρ := ⟨_, rfl⟩
  have b : ∀ i ≤ ρ, c * (3 * (ρ - i)) + 3 * c * i ≤ m * l - i * m * (Fintype.card κ + 1) := fun i hi => by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' m0
    rw [Nat.add_sub_cancel_left, hl]
    refine Nat.le_sub_of_add_le (Nat.le.intro (k := (m + 1) * t * (Fintype.card κ + 1) + m * (3 * c * (i + t))) ?_)
    ring
  refine ⟨l, fun i => (map_aeval_eq_zero_of_ker_le Ω x ^ (3 * c * i)).map (LinearMap.mulLeft Ω (θ ^ (m * l) * d ^ (3 * (ρ - i)))), hl ▸ Nat.le_add_right _ _, ?_, ?_,
    d ^ (3 * (ρ - 0)), local_congruence_of_intertwining o (pm d1 _) (((Nat.le_add_right _ _).trans (b 0 (Nat.zero_le _))).trans (Nat.sub_le _ _)), pow_ne_zero _ d0, 1, def_101 o _, mul_one _⟩
  · rintro i hi v wed_100 _ ⟨u, hu, rfl⟩
    have e1 : 3 * (ρ - i) = 3 * (ρ - (i + 1)) + 3 := by omega
    have := h (m * l) (3 * (ρ - (i + 1))) (3 * c * i) v wed_100 u hu
    rw [← e1, ← Nat.mul_succ] at this
    exact this
  · rintro i hi _ ⟨u, hu, rfl⟩
    have := mul_mem_mul (mul_mem_mul (mem_span_singleton_self (R := Ω) (θ ^ (m * l))) (def_101 tez_100 (i * m))) (local_congruence_of_intertwining o (local_number_field_estimate (pm d1 (3 * (ρ - i))) hu) (b i hi))
    rw [mul_one, ← mul_assoc] at this
    exact this
end UniformBounds_1.FiniteFieldExtension
