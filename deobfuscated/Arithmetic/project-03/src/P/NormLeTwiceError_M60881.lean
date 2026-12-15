import P.UniformSectionFrameBounds_M41807
import P.PackingBoundLePowTwo_M98374
import P.ArithmeticPolynomialPrinciple_M18308
import P.NumberFieldPolynomialConditionHolds_M47933
import P.LogHeightIntLeOfAbsLe_M59062
import P.NumberFieldPolynomialConditionOfLift_M26454
import P.CoeffNormSumRename_M81183
import P.EffectiveFormBoundMono_M08154
import P.StableLiftIterateMono_M10893
import P.ProjectivePointConditionMono_M87741

namespace w_arith.NatBounds.ArithmeticEstimates
open w_arith.AbelianHeights_1 w_arith.AbelianHeights_1.GradedOperatorExpansion w_arith.AbelianHeights_1.PolynomialRelations_11 w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.NatBounds.CommonModulusApproximation_1 w_arith.NatBounds.FiniteEnumeration_12 NumberFieldEmbeddings_1

theorem degree_height_bound_mono_2 {e e' : ℕ → ℕ} (h : degree_height_bound_condition e e) (le : ∀ g, e g ≤ e' g) : degree_height_bound_condition e' e' :=
  fun g σ ν _ _ _ _ ρ h₁ h₂ F _ _ h₃ x v h₄ => (h g σ ν ρ h₁ h₂ F h₃ x v h₄).imp
    (fun ⟨H, h₀, hB, hH⟩ => ⟨H, h₀, ⟨hB.1.trans (le g), hB.2.trans (Nat.pow_le_pow_right two_pos (le g))⟩, hH⟩)
    fun k a b ha hb => (k a b ha hb).trans (add_le_add le_rfl (Nat.cast_le.2 (le g)))

theorem arithmetic_dimension_le_iterate {K : ℕ → ℕ} (h : Num_100 K) (g : ℕ) : V.number_field_polynomial_2.arithmetic_dimension_bound g ≤ K^[99 ^ 1] g :=
  have a : 10 ^ 8 * (g + 1) ^ 3 ≤ K^[5] g := h.mat_101 (h.up ((by norm_num : 10 ^ 8 ≤ 10 ^ 9).trans (h.third_iterate_lower_bound g))
    (by omega)) (h.pow_le_span_bounded_monomials (h.lev_100 (h.le_iterate_of_growth 2 g) (parameter_expression_le_pow h (by omega) le_rfl))
      (parameter_expression_le_pow h (by omega) (by omega)))
  h.up (h.two_pow_succ_le_of_scale_separation (h.two_pow_succ_le_of_scale_separation (h.two_pow_succ_le_of_scale_separation (h.two_pow_succ_le_of_scale_separation (h.two_pow_succ_le_of_scale_separation a))))) (by omega)

theorem stable_lift_of_prime_power_window {K : ℕ → ℕ} (h : Num_100 K) : StableLiftFamily (jump_1 K) nat_function_growth_condition_1 := fun G hG =>
  have L : ∀ i, Lift K^[99 ^ i] K^[99 ^ (i + 1)] := fun i => h.lift_iterate_of_prime_power_window i fun _ => le_rfl
  Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1.field_computability_of_mono Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1.degree_bound_condition_mono V.ValuationIntegralityCriterion.number_field_polynomial_condition_holds_11 _ _
    (h.lift_iterate_of_prime_power_window 2 fun b => (h.iterate_pow_le_jump (by norm_num) b).trans (hG b))
    (Moc_101.arithmetic_polynomial_condition_holds_8 _ _ (L 1) (effective_faltings_coset_bound_holds _ _ (L 0)) (degree_height_bound_mono_2 V.number_field_polynomial_2.arithmetic_polynomial_principle.1 (arithmetic_dimension_le_iterate h)))
    (GeometricAuxiliaryHypotheses.number_field_polynomial_condition_of_lift_2 _ _ (L 1)) (GeometricAuxiliaryHypotheses.number_field_polynomial_condition_holds_1 _ _ (L 1))

theorem norm_le_twice_error {m : ℕ} (hm : 4 ≤ m) (t : ℕ) : ack m (t + 5) ≤ (ack (m + 1))^[5] t :=
  have h := prime_power_window_ack hm
  ackermann_iterate_absorption hm (growth_of_pointwise_le h (fun t => Function.id_le_iterate_of_id_le (fun s => (lt_ack_right m s).le) 4 (ack m t))
    (h.lev_100 (h.le_iterate_of_growth 2 t) (parameter_expression_le_pow h (by omega) le_rfl))) (by omega)

theorem uniform_frame_bounds_ackermann : UniformSectionFrameBounds (ack 13)^[5] := by
  have h := prime_power_window_ack (show 4 ≤ 12 by omega)
  have submodule_dimension_bound_of_span : ∀ {F : ℕ → ℕ} {m : ℕ} (b : ℕ), m ≤ 12 → (∀ t, F t ≤ (ack m)^[5] t) → growth_condition_for_two_sequences (ack 12)^[5] b 4 F :=
    fun b hm hF _ _ hx => h.up (growth_of_pointwise_le h (fun t => (hF t).trans (iterate_ack_mono hm 5 t)) hx) (by omega)
  have le : ∀ {t b : ℕ}, t ≤ b → t ≤ ((ack 12)^[5])^[0] b := id
  refine ⟨prime_power_window_ack (by omega), fun G hG => stable_lift_of_prime_power_window h G fun b =>
    (jump_le_iterate_ack (by omega) (fun _ => le_rfl) b).trans
      (hG b), fun b => (integral_bound_le_iterated_ackermann b).trans (iterate_ack_mono (by omega) 5 b), fun i j k => ?_, fun g n M => ?_,
    fun i j k => ?_⟩
  · exact ackermann_iterate_absorption (by omega) (primitive_recursive_iterate_bound h (submodule_dimension_bound_of_span _ (by omega) packing_bound_le_pow_two)
      (submodule_dimension_bound_of_span _ (by omega) integral_bound_le_iterated_ackermann)
      (submodule_dimension_bound_of_span _ (by omega) (jump_le_iterate_ack (m := 11) (by omega) (jump_le_iterate_ack (by omega) integral_bound_le_iterated_ackermann)))
      (submodule_dimension_bound_of_span _ (by omega) integral_bound_le_iterated_ackermann) (le (by omega)) (le (by omega)) (le (by omega))) (by omega)
  · exact ackermann_iterate_absorption (by omega) (ternary_bound_le_iterate h (n := 2 + 1) (h.up (le (by omega)) (by omega))
      (h.up (le (by omega)) (by omega))
      (h.lev_100 (h.up (le (by omega)) (by omega)) (parameter_expression_le_pow h (by omega) le_rfl))) (by omega)
  · exact ackermann_iterate_absorption (by omega) (slope_bound_le_iterate h (fun _ _ _ hx hy => h.up (matrix_differential_le_iterate h hx hy) (by omega))
      (le (by omega))) (by omega)

theorem iterate_jump_le_ack_1 {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (i b : ℕ) :
    jump_1^[i] G b ≤ (ack (m + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih => rw [Function.iterate_succ_apply']; exact jump_le_iterate_ack (m := m + i) (by omega) ih b

theorem ackermann_matrix_bound (S : GradedOperatorExpansion.ModelLiftingPrinciples) {M₃ : ℕ → ℕ → ℕ}
    (hA : theta_locus_degree_and_height_conditions M₃) : uniform_matrix_bound (derived_family_bound M₃) fun g n M d => ack 23 (g + n + M + d + 5) := fun g n => by
  have h := matrix_bound_of_iterated_jump uniform_frame_bounds_ackermann S hA g n
  refine ⟨h.1, fun M hM hd τ hτ L _ _ i y hy => (h.2 M hM hd τ hτ L i y hy).trans (add_le_add le_rfl (Nat.cast_le.2 ?_))⟩
  beta_reduce
  rw [Nat.add_comm _ 5]
  exact (iterate_jump_le_ack_1 (m := 16) (by omega) (iterate_jump_le_ack_1 (m := 13) (by omega) (fun _ => le_rfl) 3) 6 _).trans
    (iterate_ack_le_succ 22 5 _)

theorem generator_bound_le_iterate {H : ℕ → ℕ} (h : Num_100 H) {M₃ : ℕ → ℕ → ℕ} (hM : ∀ g n, M₃ g n ≤ H (g + n)) (g n : ℕ) :
    derived_family_bound M₃ g n ≤ H^[2000] (g + n) := by
  have m : ∀ {k x y : ℕ}, x ≤ H^[k] (g + n) → y ≤ H^[k] (g + n) → M₃ x y ≤ H^[k + 1 + 1] (g + n) := fun hx hy =>
    (hM _ _).trans (h.apply_le_iterate_succ (h.lev_100 hx hy))
  have hg : max g 2 ≤ H^[2] (g + n) := max_le (h.up (i := 0) (Nat.le_add_right g n) (by omega))
    (parameter_expression_le_pow h (by omega) le_rfl)
  have hn : n ≤ H^[0] (g + n) := Nat.le_add_left n g
  unfold derived_family_bound GradedOperatorExpansion.generator_index arithmetic_degree_bound_1 height_margin_inequality
  generalize max g 2 = k at hg
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply m
    | apply signed_level_le_iterate h | apply genus_bound_le_iterate h | apply h.lev_100 | apply h.mat_101 | apply h.pow_le_span_bounded_monomials

theorem arithmetic_bound_le_ack {M₃ : ℕ → ℕ → ℕ} (hM : ∀ g n, M₃ g n ≤ ack 6 (g + n + 5)) (g n : ℕ) :
    derived_family_bound M₃ g n ≤ ack 9 (g + n + 5) := by
  rw [Nat.add_comm _ 5]
  exact (ackermann_iterate_absorption (m := 7) (by omega) (generator_bound_le_iterate (prime_power_window_ack (by omega))
    (fun g n => (hM g n).trans (norm_le_twice_error (m := 6) (by omega) _)) g n) (by omega)).trans (iterate_ack_le_succ 8 5 _)

end w_arith.NatBounds.ArithmeticEstimates
