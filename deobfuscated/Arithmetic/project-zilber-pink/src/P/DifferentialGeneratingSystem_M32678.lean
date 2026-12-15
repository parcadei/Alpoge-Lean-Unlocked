import P.FieldHeightConstantLeSum_M42450
import P.StageBoundMono_M44305
import P.DifferentialGeneratingSystem_M06210
import P.ExistsExponentialCountingParameters_M18742

set_option autoImplicit false
namespace ArithmeticAlgebra.J
open finite_scale_index ArithmeticMatrix
open PolynomialMethods (GradedFractionGenerators FixedFieldGeneratorBounds mem_succ_of_bounded_iteration)
open PolynomialMethods.J (MonotoneSubadditiveFunctional B)
abbrev DifferentialGeneratingSystem := PolynomialMethods.J.DifferentialGeneratingSystem
variable {m i : ℕ} {S : DerivationEmbeddingInvariance} {X Y : (ℕ → ℕ) → Prop}
theorem up (h : DifferentialGeneratingSystem m i X) (m' i' : ℕ) (a : m ≤ m' := by decide) (b : i ≤ i' := by decide) : DifferentialGeneratingSystem m' i' X := fun _ g l => PolynomialMethods.J.DifferentialGeneratingSystem.at h g l i' a b
theorem ana_103 (h : DifferentialGeneratingSystem m i X) (h' : DifferentialGeneratingSystem m i Y) : DifferentialGeneratingSystem m i fun F => X F ∧ Y F := fun F g l => ⟨h F g l, h' F g l⟩
theorem optional_place_transition (j : ∀ F, GradedFractionGenerators F → X F → Y (mem_succ_of_bounded_iteration F)) (h : DifferentialGeneratingSystem m i X) : DifferentialGeneratingSystem m (1 + i) Y := PolynomialMethods.J.DifferentialGeneratingSystem.exists_bounded_homogeneous_matrix fun F g l => j _ (PolynomialMethods.J.graded_fraction_generators_iterate g i) (h F g l)
theorem bound_succ_of_transfer {X Y : (ℕ → ℕ) → DerivationEmbeddingInvariance → Prop} (j : point_direction_relation X Y) (p : DifferentialGeneratingSystem m i (LocalScaleSystem · S)) (h : DifferentialGeneratingSystem m i (X · S)) : DifferentialGeneratingSystem m (1 + i) (Y · S) :=
  PolynomialMethods.J.DifferentialGeneratingSystem.exists_bounded_homogeneous_matrix fun F g l => j _ S (p F g l) (h F g l)
theorem lo (M : MonotoneSubadditiveFunctional Y) (k n : ℕ) (j : ∀ F, GradedFractionGenerators F → X F → Y (mem_succ_of_bounded_iteration^[k] (PolynomialMethods.derivation_finset_prod (mem_succ_of_bounded_iteration^[n] F)))) (h : DifferentialGeneratingSystem m i X) (a : 6 ≤ m := by decide)
    (b : n + i ≤ 999 := by decide) : DifferentialGeneratingSystem (m + 1) k Y :=
  PolynomialMethods.J.DifferentialGeneratingSystem.derivation_finset_prod M k (i := n + i) (fun g => by rw [Function.iterate_add_apply]; exact j _ (PolynomialMethods.J.graded_fraction_generators_iterate g i) (h _ g le_rfl)) a b
theorem polynomial_expression_bound_mono : MonotoneSubadditiveFunctional (number_field_matrix_condition_6 · S) := fun F G l h D R s y k _ ξ t p w => by
  have := h D R s y k ξ t p w
  have z : 0 ≤ is_admissible_matrix.galois_equivariant_correspondence_growth.ht ξ := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have t0 : 0 ≤ t := nonneg_of_mul_nonneg_left (by simpa using w ∅ (by simp)) (Nat.cast_pos.2 (Module.finrank_pos (R := ℚ) (M := k)))
  have tendsto_inv_pow_at_top_zero : 0 ≤ is_admissible_matrix.galois_equivariant_correspondence_growth.field_height_constant k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)
  exact this.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (l R)) (by positivity))
theorem monotone_subadditive_height : MonotoneSubadditiveFunctional (scale_dominates_or_differential_height_bound · S) := fun F G l h D R s A a y y' k₀ k _ _ b c d => (h D R s A a y y' k₀ k b c d).imp
  (fun ⟨U, N, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, h_loc_20248⟩ => ⟨U, N, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4.trans (pow_le_pow_right₀ (by linarith) (l R)), h_loc_20248⟩) fun w T t =>
    (w T t).trans (mul_le_mul_of_nonneg_right (add_le_add_right (pow_le_pow_right₀
      (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]) (l R)) _) (Nat.cast_nonneg _))
theorem monotone_subadditive_number_field_functional : MonotoneSubadditiveFunctional (square_corner_number_field_condition · S) := fun F G l h D R s A a y y' k _ ξ b c => (h D R s A a y y' k ξ b c).imp
  (fun ⟨U, N, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, h_loc_20248⟩ => ⟨U, N, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, h_loc_20248.trans (pow_le_pow_right₀ (by linarith) (l R))⟩) fun w T t =>
    (w T t).trans (mul_le_mul_of_nonneg_right (add_le_add_right (pow_le_pow_right₀ (by linarith) (l R)) _) (Nat.cast_nonneg _))
theorem integral_lattice_functional_subadditive (h0 : is_admissible_matrix.galois_equivariant_correspondence_growth.integral_differential_tensor_lattice) : MonotoneSubadditiveFunctional (square_corner_polynomial_hypothesis_1 · S) := fun F G l h g M lv a f R exists_common_period_mod_ideal μ b 𝒢 c x d H e =>
  let ⟨ω, u, v⟩ := h g M lv a f R exists_common_period_mod_ideal μ b 𝒢 c x d H e
  ⟨ω, u.trans (pow_le_pow_right₀ (by linarith [(differentiable_function_integral_estimate.P.conjugate_integral_order_spec h0 e).2.2, Nat.cast_nonneg (α := ℝ) d]) (l R)), v⟩
theorem matrix_functional_monotone_subadditive : MonotoneSubadditiveFunctional (even_theta_growth_condition · S) := fun F G l h g r M R b lv exists_common_period_mod_ideal s δ V c =>
  let ⟨u, v, w⟩ := h g r M R b lv exists_common_period_mod_ideal s δ V c
  ⟨u, v.trans (l _), fun W o i => let ⟨P, p1, ⟨⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩, p2⟩, projection_eq_of_bracket_eq_zero⟩ := w W o i; ⟨P, p1, ⟨⟨k, shifted_commutator_sandwich_eq_zero.trans (l _), mul_106⟩, p2⟩, projection_eq_of_bracket_eq_zero⟩⟩
end ArithmeticAlgebra.J
