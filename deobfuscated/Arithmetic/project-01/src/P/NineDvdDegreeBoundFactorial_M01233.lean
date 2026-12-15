import P.FiberCountRigidity_M76561
import P.FieldConditionOfComputable_M11722

namespace NumberFieldEmbeddings_1.denominator_number_field_valuation_condition

open Eff_100 NumberField Module

theorem frame_index_condition.exists_uniform_eval_bound {β n S : ℕ} (s : frame_index_condition β n S) : Bounded_1 β n S := by
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : Alg_100 →+* ℂ := (IsAlgClosed.lift : Alg_100 →ₐ[ℚ] ℂ)
  have key (K : Equ_100) [NumberField K] (A : Abe_100 K) (hd : finrank ℚ K ≤ min β n) (scaled_ball_mean_le_integral : (discr K).natAbs ≤ n)
      (good : abelian_variety_bound β n A) (F : Com_100 A e (dim A)) :=
    have ⟨d₁, d₃⟩ := le_min_iff.1 hd
    have ⟨χ, hχ⟩ := (residue_matrix_bound_1 K).1
    have ⟨_, hE, inv⟩ := s.polarization_single_add_sub K A e _ F d₁ good.1 ⟨d₃, scaled_ball_mean_le_integral⟩ good.2 χ hχ
    show ∃ X, F.Isc_100 X ∧ _ from (F.uniform_bound_on_compact_flats hχ hE (Nat.factorial_ne_zero _) inv).imp fun X cover => ⟨cover,
      s.exists_uniform_level_constants (field_count_bound β (field_degree_bound_1 β S).factorial) K A e _ F d₁ good.1 ⟨d₃, scaled_ball_mean_le_integral⟩ good.2 _
        (field_count_bound (dim A) (field_degree_bound_1 β S).factorial) X (by unfold field_count_bound polynomial_level_bound; positivity)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (polynomial_level_bound_mono (by positivity) good.1)))
        ((dvd_mul_right _ _).mul_right _) cover⟩
  refine ⟨s.polarization_single_add_sub, fun K _ A hd scaled_ball_mean_le_integral good => ?_, fun K _ A hn hd scaled_ball_mean_le_integral good => ?_, s.fiber_count_rigidity⟩
  all_goals
    obtain ⟨F⟩ := ((residue_matrix_bound_1 K).2 A e).1
    obtain ⟨X, cover, c, ω, c₀, h, low⟩ := key K A hd scaled_ball_mean_le_integral good F
  · unfold field_degree_bound_2
    exact cover.period_bound_of_frames residue_matrix_bound_1 number_field_matrix_spec good.1 (le_min_iff.1 hd).2 c₀ h low
  · obtain ⟨m, C, p, q, u, -⟩ := exists_bounded_abelian_variety_data residue_matrix_bound_1 number_field_matrix_spec number_field_extension_condition_holds_15 submodule_group_property cover good.1 hn
      (le_min_iff.1 hd).2 ((number_field_prime_condition_holds_1 K n).2 fun p _ lt q => lt.not_ge ((Nat.le_of_dvd
        (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans scaled_ball_mean_le_integral)) ⟨le_rfl, good.2⟩ c₀ h low rfl rfl
    simp only [field_degree_bound_3]
    exact ⟨m, C, p, q, u⟩

theorem nine_dvd_degree_bound_factorial (b S : ℕ) : 9 ∣ (field_degree_bound_1 b S).factorial := by
  unfold field_degree_bound_1 field_degree_bound factorial_field_degree_bound
  generalize field_degree_bound_4 _ + _ = t
  have : 0 < (16 ^ t) ^ t := by positivity
  exact Nat.dvd_factorial (by decide) (le_trans (by omega) ((Nat.self_le_factorial _).trans
    (Nat.le_mul_of_pos_left _ (by positivity))))

theorem bounded_field_complexity_of_integrality_bound : number_field_integrality_condition_11 := fun e _ h _ _ _ p =>
  (matrix_condition_of_level_bound (polynomial_growth_of_scale h) (dimension_dvd_scale e) p).exists_uniform_eval_bound

end NumberFieldEmbeddings_1.denominator_number_field_valuation_condition
