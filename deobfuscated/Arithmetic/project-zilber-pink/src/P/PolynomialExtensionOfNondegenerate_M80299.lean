import P.ExistsBalancingAutomorphism_M31208

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem polynomial_extension_of_nondegenerate (l1 : coefficientNorm_1) (h1 : block_coordinate_linearity_and_recovery) (h3 : exists_action_period_matrix_bound) (h5 : analytic_continuity_condition_1) (hp : annihilator_analytic_continuation) (sl : SL) : stabilizer_index_and_conjugate_bounds := by
  have key : ∀ g r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → ∃ 𝔭 T₀, T₀ ∈ theta_coordinate_value_pow_four_transform g r ∧ bounded_doubled_coordinates g 𝔲 ≤ 𝔭 ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r, SmallRangeSequence 𝔭 T := by
    intro g r 𝔲 hs
    obtain ⟨𝔭, p1, p2⟩ := (h5 g r).2.1
    obtain ⟨τ, hτ⟩ := (l1 g).2.2.2
    refine ⟨𝔭, _, ((h3 g r).2.1 τ hτ 0 0 isSymm_zero).1, fun A hA => (p1 A).2 ?_, fun T hT => (p2 T hT).1⟩
    obtain ⟨S, hS, e⟩ := ((h1 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨x, y⟩ := ((h1 g r).2.1 ℚ A 0).2 ⟨0, 0, S, by simp [PlaceSpecialization], hs S hS, e⟩
    exact ⟨x, _, y⟩
  intro g r M 𝔲 V _ hs
  refine ⟨fun _ _ => trivial, ?_, fun 𝔮 h_arg_10996 𝔟 T a _ _ _ b c d => ?_, fun n h_arg_533 hu => ?_⟩
  · obtain ⟨𝔭, T, a, b, c⟩ := key g r 𝔲 hs
    exact ⟨𝔭, T, c T a, b, fun x hx => mem_orbit_closure_of_mem _ ((c T a).mem_auxiliary_sequence_of_small_range.2 (c x hx.2)), trivial⟩
  · obtain ⟨h_arg_4013, admissible_subobject, -, s, -⟩ := sl g r h_arg_10996 𝔟 𝔲 T a b c d
    exact ⟨h_arg_4013, admissible_subobject, s, trivial⟩
  · obtain ⟨𝔭, T, a, b, c⟩ := key g (r + n) h_arg_533 fun S' h => by
      obtain ⟨S, hS, rfl⟩ := (hu S').1 h
      have e : Sᵀ = S := hs S hS
      simp only [Matrix.IsSymm, transpose_mul, transpose_transpose, e, Matrix.mul_assoc]
    refine ⟨𝔭, T, c T a, b, trivial, fun x hx => ⟨1, one_mem _, fun w => c _ ?_⟩⟩
    have m := ((hp g r (r + n) (adjoin_right_coordinate_eq_one r n)).1 x hx.2).1
    obtain ⟨-, mixed_anticommutator_eq_scaled_delta, -, y2⟩ := (h3 g (r + n)).1 _ m
    rw [one_matrix_action, exists_map_of_aeval_eq_zero_iff, y2]
    exact ((h3 g (r + n)).2.1 _ m.2 _ _ (mixed_anticommutator_eq_scaled_delta.add (isSymm_diagonal _))).1

end is_admissible_matrix
