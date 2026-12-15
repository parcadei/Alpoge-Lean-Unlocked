import P.ThetaTableReduction_M25865
import P.ExistsCommonHomogeneousDenominator_M98608

namespace NumberFieldEmbeddings_1

open Module NumberField Eff_100

theorem field_coordinate_relations.det_imaginary_part_transform {β : ℕ → ℕ} (h : field_coordinate_relations β) (r : ℕ) : ∃ H : ℕ → ℕ, Computable H ∧ (∀ n, r ≤ H n) ∧
    ∀ n, uniformization_principle (β n) n fun {_ _ _ g} F => ∃ X : SeparatingFormFamily g (H n).factorial _ _, F.Isc_100 X := by
  obtain ⟨H, hH, h⟩ := h
  refine ⟨fun n => H n + r, int_106.val_166.add hH (.const r), fun _ => le_add_self, fun n K _ A e g F a b c d => ?_⟩
  obtain ⟨X, hX⟩ := h n K A e g F a b c d
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial (Nat.le_add_right (H n) r)
  exact ⟨{ X with
    ne_zero := Nat.factorial_ne_zero _
    exponent := fun l => by rw [hq, mul_nsmul, map_nsmul, X.exponent, nsmul_zero] }, hX⟩

attribute [local irreducible] Computable in
theorem number_field_condition_of_submodule {β : ℕ → ℕ} (hβ : Computable β) (frames : complex_uniformization_condition) (linear : arithmetic_geometry_condition)
    (covers : field_coordinate_relations β) (exists_uniform_level_constants : computable_algebraic_torsion_value_bound β) (le_of_half_gap_bound : number_field_extension_condition_59) (aeval_unramified_of_derivations_eq_zero : intermediate_number_field_condition_1)
    (residue_orbit_step : lattice_theta_function_mem_span) : normalized_theta_table_existence β := by
  obtain ⟨k, hk, log_height_ratio_le, covers⟩ := covers.det_imaginary_part_transform 6
  obtain ⟨B, hB, exists_uniform_level_constants⟩ := exists_uniform_level_constants
  have h₁ : Computable fun n => field_count_bound (β n) (k n).factorial := by
    unfold field_count_bound polynomial_level_bound
    fun_prop
  have h₂ : Computable fun n => B n (field_count_bound (β n) (k n).factorial) := hB.comp .id h₁
  obtain ⟨D, hD, eq⟩ : ∃ D : ℕ → ℕ, Computable D ∧ ∀ n, finite_height_bound (β n) n (k n).factorial
      (B n (field_count_bound (β n) (k n).factorial)) + n * B n (field_count_bound (β n) (k n).factorial) *
        (2 * field_count_bound (β n) (k n).factorial ^ 2) + B n (field_count_bound (β n) (k n).factorial) = D n :=
    ⟨_, int_106.val_166.add (int_106.val_166.add (computable_finite_height_bound hβ (by fun_prop) h₂) (int_106.val_166.mul (int_106.val_166.mul .id h₂)
      (int_106.val_166.mul (.const 2) (int_106.val_166.pow h₁ (.const 2))))) h₂, fun _ => rfl⟩
  obtain ⟨H, hH, eq'⟩ : ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, 3 ^ (D n * D n) = H n := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => (H n * H n) ^ H n * 2 ^ H n * H n ^ H n + H n + ((k n).factorial + D n + D n), by fun_prop,
    fun K _ n A hn hd scaled_ball_mean_le_integral ⟨d₂, good⟩ => ?_⟩
  have d₁ := hd.trans (min_le_left _ _)
  have hK := And.intro (hd.trans (min_le_right _ _)) scaled_ball_mean_le_integral
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : Alg_100 →+* ℂ := (IsAlgClosed.lift : Alg_100 →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((frames K).2 A e).1
  obtain ⟨X, cover⟩ := covers n K A e _ F d₁ d₂ hK good
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := exists_uniform_level_constants n (field_count_bound (β n) (k n).factorial) K A e _ F d₁ d₂ hK good _
    (field_count_bound (dim A) (k n).factorial) X (by unfold field_count_bound polynomial_level_bound; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (polynomial_level_bound_mono (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  obtain ⟨m, C, p, q, r, -⟩ := exists_bounded_abelian_variety_data frames linear le_of_half_gap_bound residue_orbit_step cover d₂ hn hK.1
    ((aeval_unramified_of_derivations_eq_zero K n).2 fun p _ lt q => lt.not_ge
      ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans scaled_ball_mean_le_integral))
    ⟨le_rfl, good⟩ c₀ h low (eq n) (eq' n)
  exact ⟨_, m, C, .trans (by decide) (Nat.factorial_dvd_factorial (log_height_ratio_le n)), p, q, r⟩

end NumberFieldEmbeddings_1
