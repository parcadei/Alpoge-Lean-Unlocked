import P.ExistsFiniteFiberOffExceptionalSet_M60383

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

def prime_distribution_condition : Prop :=
  ∀ (A : MaskedCoefficientBounds) (q : Nat.Primes) (g : configuration_permutation_subgroup) (n : A.X q),
      (∀ T, A.GeneratedSublattice T → A.projective_residue_value q (g • n) (A.exists_bounded_metric_extension g T) = A.projective_residue_value q n T) ∧
    ∀ y, A.type_a_weight_parity_condition y → A.prime_local_weight_1 q (g • n) (g • y) = A.prime_local_weight_1 q n y

def prime_norm_condition_2 : Prop :=
  ∀ (A : MaskedCoefficientBounds) (q : Nat.Primes) (n n' : A.X q), (A.exi_101 q).compact_chart_density_gluing n = 0 → (A.exi_101 q).compact_chart_density_gluing n' = 0 →
    (∀ T, |A.projective_residue_value q n T - A.projective_residue_value q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |A.prime_local_weight_1 q n y - A.prime_local_weight_1 q n' y| ≤ Real.log q * (isi_100 y.exists_maximal_ideal_of_valuation * dist n n')) ∧
    ∀ S T : A.M.Sub Unit, |A.B.local_subspace_mass q S n - A.B.local_subspace_mass q T n| ≤ √(Con_101.is_term_conditional_prod S T) * dist n ProjectiveKobayashiChain.o

def scaled_residue_weight_identity : Prop :=
  ∀ (A : MaskedCoefficientBounds) (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (x : ℝ≥0), (A.exi_101 q).compact_chart_density_gluing n = 0 →
    A.prime_local_weight_1 q n (x • Mri_100.algebraic_independent_of_adjoin_eq_top T) = -(x * A.projective_residue_value q n T)

def arithmetic_prime_condition_2 : Prop :=
  ∀ (A : MaskedCoefficientBounds) (q : Nat.Primes) (n : A.X q) (y z : A.M.F) (R : ℕ), (A.exi_101 q).compact_chart_density_gluing n = 0 → 1 ≤ R →
      A.type_a_weight_parity_condition y →
    A.type_a_weight_parity_condition z → weighted_atlas_transform.is_bounded_integral_filtration y R → weighted_atlas_transform.is_bounded_integral_filtration z R →
    A.prime_local_weight_1 q n (y ⊞₂ z) ≤ A.prime_local_weight_1 q n y + A.prime_local_weight_1 q n z + 2000 * R * Real.log (2 * R)

def residue_value_join_meet_inequality : Prop :=
  ∀ (A : MaskedCoefficientBounds) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.GeneratedSublattice S → A.GeneratedSublattice T → 0 ≤
      A.B.prime_local_pairing q S T ∧
    A.projective_residue_value q n S + A.projective_residue_value q n T + A.B.prime_local_pairing q S T ≤ A.projective_residue_value q n (S ⊔ T) + A.projective_residue_value q n (S ⊓ T) + 4

def arithmetic_prime_bound_1 : Prop :=
  ∀ (A : MaskedCoefficientBounds) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ), (A.exi_101 q).compact_chart_density_gluing n = 0 →
      A.type_a_weight_parity_condition y →
    weighted_atlas_transform.is_bounded_integral_filtration y R → 0 < L → A.ProbabilityAction (R + L) (A.D y) (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y) ∧
    isi_100 (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).exists_maximal_ideal_of_valuation ≤ isi_100 y.exists_maximal_ideal_of_valuation ∧
    (∀ P, A.map_105 P (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y) =
        number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) (A.map_105 P y)) ∧
    ∃ l : ℤ, a < l ∧ l ≤ a + L ∧
      A.prime_local_weight_1 q n (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y) - A.prime_local_weight_1 q n y ≤ L * A.projective_residue_value q n (y.step l)

def prime_counting_condition_2 : Prop :=
  ∀ (A : MaskedCoefficientBounds) (q : Nat.Primes) (x Θ T : A.M.F), (A.exi_101 q).b T ((A.exi_101 q).exists_fixed_tripotent_of_idempotent x) + matrix_family_bilinear_form T.exists_maximal_ideal_of_valuation Θ.exists_maximal_ideal_of_valuation -
    isi_100 T.exists_maximal_ideal_of_valuation * √(2 * A.B.prime_place_weight q Θ x) ≤ (A.exi_101 q).b T ((A.exi_101 q).exists_fixed_tripotent_of_idempotent (x ⊞₂ Θ))

def arithmetic_prime_selection : Prop :=
  ∀ (A : MaskedCoefficientBounds) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.type_a_weight_parity_condition w → A.type_a_weight_parity_condition Θ →
      weighted_atlas_transform.is_bounded_integral_filtration w R →
    weighted_atlas_transform.is_bounded_integral_filtration Θ R → 0 < N →
    A.B.prime_place_weight q (m • Θ) (m • w) ≤ m *
        (A.B.homogeneous_gradient_estimate q ((N : ℝ≥0) • w) Θ + m * isi_100 Θ.exists_maximal_ideal_of_valuation ^ 2 / (2 * N))

end w_arith.AllDegreesForm_1.EquivariantRadialContraction
