module
public import P.Value_M15303

@[expose] public section

noncomputable section
namespace Corollaries_1.PolynomialAdjoin.is_adapted_family
open NumberField Height Real Module Polynomial IntermediateField w_arith.V.EffectiveForm_1 w_arith.quadratic_field_conjugate_height_bound Corollaries_1.Curves_1

def integral_pair_condition (P : ℚ[X][X]) (J : ℝ) (T : Finset (ℚ × ℚ)) : Prop :=
  ∀ z ∈ T, logHeight₁ z.1 ≤ J ∧ logHeight₁ z.2 ≤ J ∧ P.evalEval z.1 z.2 = 0

def uniform_bivariate_bound_1 (Q : ℚ[X][X] → Prop) (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (J : ℝ) (K : Type) [Field K] [Algebra ℚ K]
  (P : ℚ[X][X]) (x y : K) (T : Finset (ℚ × ℚ)), 0 ≤ J → IsCurveFunctionField ℚ K → 1 ≤ prime_matrix_condition_of_siegel_geometry ℚ K → IntegralProjectiveFamily P x y → DegreeLe_1 P n →
    P.IsPrimitive → Q P → integral_pair_condition P J T → (T.card : ℝ) ≤ G n * exp (J / (n + 1))

def intermediate_field_bound_condition_4 (G : ℕ → ℕ) : Prop := uniform_bivariate_bound_1 (fun _ => True) G

def rational_pair_condition {k : Type} [Field k] (S : k → Prop) (d n : ℕ) (T : Finset (ℚ × ℚ)) : Prop :=
  ∃ (A A' : k[X][X]) (B : k[X]) (e : Fin 3 → k) (E : Finset ℚ), represents_fraction S d n A B ∧ represents_fraction S d n A' B ∧
    (∀ c, A ≠ C (C c * B)) ∧ Function.Injective e ∧ (∀ a, S (e a)) ∧ E.card ≤ n ∧ ∀ z ∈ T, z.1 ∉ E →
      B.eval (z.1 : k) ≠ 0 ∧ (A'.evalEval (z.1 : k) (z.2 : k) / B.eval (z.1 : k)) ^ 2 =
        ∏ a, (A.evalEval (z.1 : k) (z.2 : k) / B.eval (z.1 : k) - e a)

def rational_generator_criterion_eq_zero : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (s : K), IsCurveFunctionField ℚ K → ℚ⟮s⟯ = ⊤ → prime_matrix_condition_of_siegel_geometry ℚ K = 0

def unit_discriminant_reduction : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ) (n : ℕ) (J : ℝ)
  (T : Finset (ℚ × ℚ)), P.Monic → IntegralProjectiveFamily P x y → prime_matrix_condition_of_siegel_geometry ℚ K = 1 → DegreeLe_1 P n → P.evalEval x₀ y₀ = 0 →
    (derivative P).evalEval x₀ y₀ ≠ 0 → integral_pair_condition P J T →
      rational_pair_condition (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T

def binary_lattice_criterion (G : ℕ → ℕ) : Prop := ∀ (d n : ℕ) (J : ℝ) (T : Finset (ℚ × ℚ)), d ≤ n → 1 ≤ J →
  (∀ z ∈ T, logHeight₁ z.1 ≤ J ∧ logHeight₁ z.2 ≤ J) → rational_pair_condition (k := AlgebraicClosure ℚ) (fun _ => True) d n T →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F), bounded_polynomial_relation_over_extension (G n) (G n * J) F ∧
      rational_pair_condition (k := F) (fun c => logHeight₁ c ≤ G n * J) d (2 * n) T

def dedekind_uniform_bound_2 : Prop := ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (P : ℚ[X][X]) (H : k[X][X]), P.Monic →
  Irreducible P → DegreeLe_1 P n → H ≠ 0 → H.natDegree < P.natDegree → (∀ i, (H.coeff i).natDegree ≤ n) →
    {z : ℚ × ℚ | P.evalEval z.1 z.2 = 0 ∧ H.evalEval (z.1 : k) (z.2 : k) = 0}.encard ≤ (16 * n ^ 3 : ℕ)

def exponent_pair_criterion (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (ℚ × ℚ)) (F : Type) [Field F]
  [NumberField F], 1 ≤ J → P.Monic → Irreducible P → DegreeLe_1 P n → integral_pair_condition P J T → bounded_polynomial_relation_over_extension n J F →
    rational_pair_condition (k := F) (fun c => logHeight₁ c ≤ J) P.natDegree n T → (T.card : ℝ) ≤ G n * exp (J / (n + 1))

structure ModelLiftingPrinciples : Prop where
  line : sharp_uniform_mordell_condition → rational_generator_criterion_eq_zero
  model : has_ideal_factorization_1 → dedekind_extension_condition_12 → field_algebra_condition_11 → bounded_rational_representation → rational_generator_criterion_eq_zero → unit_discriminant_reduction
  adapted_family_of_lift : ∀ G G', Lift G G' → bombieri_lang_growth_condition G → binary_lattice_criterion G'
  common : dedekind_uniform_bound_2
  polynomial_condition_of_lift : dedekind_uniform_bound_2 → exceptional_prime_weight_bound_of_power_ratio → ∀ G G', Lift G G' → tuple_card_bound_of_prime_support G → exponent_pair_criterion G'
  monic : unit_discriminant_reduction → dedekind_uniform_bound_2 → ∀ G G', Lift G G' → nat_function_growth_condition_2 G → binary_lattice_criterion G → exponent_pair_criterion G →
    uniform_bivariate_bound_1 Monic G'
  finite_polynomial_system_estimate : ∀ G G', Lift G G' → uniform_bivariate_bound_1 Monic G → intermediate_field_bound_condition_4 G'

theorem ModelLiftingPrinciples.stable_lift_count_estimate (s : ModelLiftingPrinciples) (local_section_differential : sharp_uniform_mordell_condition) (branch : has_ideal_factorization_1) (evaluation_at_injective_places : dedekind_extension_condition_12)
    (cubic_coeff_nonneg : field_algebra_condition_11) (fraction : bounded_rational_representation) (meet : exceptional_prime_weight_bound_of_power_ratio) {G : ℕ → ℕ} (h : Num_100 G) (zero : bombieri_lang_growth_condition G)
    (count : tuple_card_bound_of_prime_support G) (high : StableLiftFamily G nat_function_growth_condition_2) : StableLiftFamily (jump_1^[3] G) intermediate_field_bound_condition_4 := by
  have up : ∀ i {G'}, (∀ b, jump_1^[i + 1] G b ≤ G' b) → Lift (jump_1^[i] G) G' := fun i _ hG => theta_locus_at.lift (i := 0)
    ⟨h.prime_power_window_iterate_jump_1 i, fun b => by rw [Function.iterate_one, ← Function.iterate_succ_apply' jump_1]; exact hG b⟩
  have u₁ := up 0 (h.iterate_jump_le_add 1 0)
  exact fun _ hG => s.finite_polynomial_system_estimate _ _ (up 2 hG) (s.monic (s.model branch evaluation_at_injective_places cubic_coeff_nonneg fraction (s.line local_section_differential))
    s.common _ _ (up 1 (h.iterate_jump_le_add 2 0)) (high _ (h.iterate_jump_le_add 0 1)) (s.adapted_family_of_lift _ _ u₁ zero)
      (s.polynomial_condition_of_lift s.common meet _ _ u₁ count))

end Corollaries_1.PolynomialAdjoin.is_adapted_family
