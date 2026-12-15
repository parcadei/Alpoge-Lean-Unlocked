import P.ExplicitBounds_M91209
import P.LieWordBoundOfInjectiveSumElim_M63303
set_option autoImplicit false

namespace SmoothHypersurfaces_1
open MvPolynomial
theorem valuation_intermediate_field_property_2 : projective_height_bound_of_valuation_tests := by
  rintro K ι _ _ _ s x ψ top ⟨l₀, h₀⟩
  obtain ⟨M, D, π, E, h_loc_21154, h1, h2, h3, h4⟩ := DedekindArithmetic_10.valuation_estimate_of_local_coordinates x ψ
  have z0 : ∀ (F : Type) [Field F] [CharZero F] (y : ι → F), aeval y (π 0) = 1 := fun F _ _ y => by rw [h_loc_21154, map_one]
  have m : ∀ (F : Type) [Field F] [CharZero F] (y : ι → F) (O : ValuationSubring F), (∀ i, y i ∈ O) → ∀ b, aeval y (π b) ∈ O := fun F _ _ y O h b => by
    rcases (h1 b).2 with e | ⟨i, e⟩ <;> rw [e]
    · rw [map_one]
      exact one_mem O
    · rw [aeval_X]
      exact h i
  have e := h4 K x fun _ => id
  refine ⟨⟨M, fun b => aeval x (π b), z0 K x, fun b => (h1 b).1, eq_top_iff.2 (top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))⟩,
    ⟨1, s, fun _ l => X 0 * E l, fun _ => 1 + D, 1, fun _ => 0, one_pos, fun _ l => (isHomogeneous_X ℚ 0).mul (h3 l), fun _ => ⟨l₀, (e l₀).trans_ne h₀⟩⟩, (0 : Fin 1), π, h_loc_21154, fun _ => rfl, rfl,
    fun O exists_invariant_of_bounded_degree => (DedekindArithmetic_10.val (fun b => aeval x (π b)) O exists_invariant_of_bounded_degree (z0 K x) E h3 l₀).imp (fun ⟨a, l, q⟩ => ⟨fun i => ?_, l, (congrArg O.valuation (e l)).symm.trans q⟩)
      fun ⟨b, l, a, q, u⟩ => ⟨_, ⟨b, l, a, rfl, u⟩, q⟩,
    fun F _ _ T y k h O t _ b n _ => .inl ((h O t).2.imp fun l q => DedekindArithmetic_10.one_le_valuation_div_pow O ((congrArg O.valuation (h4 F y k l)).trans q) (m F y O (h O t).1 b) n (1 + D)),
    fun F _ _ y N is_compatible_lie_extension k h => DedekindArithmetic_10.lie_102 is_compatible_lie_extension _ fun w u => DedekindArithmetic_10.reduction_of_canonical_height_hypotheses (D := 1 + D) (fun b => aeval y (π b)) (z0 F y) (fun l => aeval (fun b => aeval y (π b)) (X 0 * E l))
      (fun O u => ⟨m F y O (h O u).1, (h O u).2.imp fun l q => (congrArg O.valuation (h4 F y k l)).trans q⟩) w (Exists.elim u fun _ q => q.1)⟩
  · rintro _ ⟨i, rfl⟩
    rcases h2 i with z | z
    · rw [z]
      exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ z
  · rcases h2 i with z | ⟨b, z⟩
    · rw [z]
      exact zero_mem O
    · rw [← z]
      exact a b
end SmoothHypersurfaces_1
