import P.ExistsFiniteFiberOffExceptionalSet_M60383

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

def prime_pair_weight_bound_1 : Prop :=
  ∀ (A : MaskedCoefficientBounds) (q : Nat.Primes) (a : A.Pol_101) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.prime_pair_weight_2 q a U U' ∧ A.B.prime_pair_weight_2 q a U U' ≤ log_residue_norm a * Con_101.rel U U'

def prime_pair_weight_triangle : Prop :=
  ∀ (A : MaskedCoefficientBounds) (q : Nat.Primes) (a : A.Pol_101) (U U' h_arg_1029 : A.M.Sub Unit), a ≠ 0 →
    A.B.prime_pair_weight_2 q a U h_arg_1029 ≤ A.B.prime_pair_weight_2 q a U U' + A.B.prime_pair_weight_2 q a U' h_arg_1029

def number_field_prime_hypothesis_2 : Prop :=
  ∀ (A : MaskedCoefficientBounds) (q : Nat.Primes) (a : A.Pol_101) (U U' V : A.M.Sub Unit), a ≠ 0 → A.GeneratedSublattice U → A.GeneratedSublattice U' →
    A.B.prime_pair_weight_2 q a (U ⊔ U') V ≤ A.B.prime_pair_weight_2 q a U V + A.B.prime_pair_weight_2 q a U' V + A.B.prime_local_pairing q U U' ∧
    A.B.prime_pair_weight_2 q a V (U ⊓ U') ≤ A.B.prime_pair_weight_2 q a V U + A.B.prime_pair_weight_2 q a V U' + A.B.prime_local_pairing q U U' ∧
    prime_integral_weight q a * Con_101.rel U U' - A.B.prime_pair_weight_2 q a U U' ≤ A.B.prime_local_pairing q U U'

end w_arith.AllDegreesForm_1.EquivariantRadialContraction

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

def bounded_integer_labels_data_nonempty : Prop :=
  ∀ (A : MaskedCoefficientBounds) (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F), Function.Injective N →
      (∀ v, |N v| ≤ H) → 1 ≤ H →
    (∀ v, A.type_a_weight_parity_condition (z v) ∧ weighted_atlas_transform.is_bounded_integral_filtration (z v) R) → Nonempty (A.FixedPairDecomposition k R H N z)

def ideal_counting_bound : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.FixedPairDecomposition k R H N z) (s : A.Pol_101),
      (∀ v, s ≠ N v) →
    A.ProbabilityAction (k * R) (∑ v, A.D (z v) + 4 * (k * R : ℝ) ^ 2 * lie_hom_of_commutator s + 2 * (k * R) * number_field_prime_constant A.F +
      prime_counting_scale 2000 k R H) (C.exi_113 s)

def prime_condition_over_number_fields_1 : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.FixedPairDecomposition k R H N z),
    ∃ (f : A.IntegralFieldRealization → ℝ) (g : Nat.Primes → ℝ), A.rooted_direction_relation f g ∧
    prime_weight_threshold_condition g (2 * (k * R) * (∑ v, A.D (z v) + prime_counting_scale 2000 k R H)) ∧ ∀ (P : A.IntegralFieldRealization) (s : A.Pol_101),
        2 * H < (P.1 : ℕ) →
      (∀ v, IsUnit (P.2 s - (N v : witt_vector_ring P.1))) → dist (A.map_105 P (C.exi_113 s))
        (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) (fun v => A.map_105 P (z v))
                 (witt_to_projective_point (P.2 s))) ^ 2 ≤
          4 * (k * R) * f P

def finite_prime_family_condition : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.FixedPairDecomposition k R H N z)
      (u : ℕ), 0 < u →
    (∀ v, N v < 0) → A.D (C.exi_113 u) ≤ ∑ v, A.D (z v) +
      Real.log u * (isi_100 (C.exi_113 u).exists_maximal_ideal_of_valuation * (∑ v, isi_100 (z v).exists_maximal_ideal_of_valuation - isi_100 (C.exi_113 u).exists_maximal_ideal_of_valuation)) +
          (k + 1) * prime_measure_bound 2000 k R H

def prime_distribution_hypothesis_1 : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.FixedPairDecomposition k R H N z), 2 ≤ k →
      (∀ v, N v < 0) →
    ∃ g : Nat.Primes → ℝ,
    prime_weight_threshold_condition g (∑ v, A.D (z v) + prime_counting_scale 2000 k R H) ∧ ∀ (q : Nat.Primes) (m : ℕ),
      dist ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.exi_113 0))
        ((A.exi_101 q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.exi_113 ((q : ℕ) ^ m))) ≤
        2 * m + √(m ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * g q / k)

def prime_counting_condition : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.FixedPairDecomposition k R H N z)
      (q : Nat.Primes) (s u : A.Pol_101)
    (G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 → u ∣ s → (∀ v, N v ≠ 0) → (∀ v, s ≠ N v) → 0 < L →
    ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * A.B.prime_pair_weight_2 q (u ^ G) ((C.exi_113 0).step a) ((C.exi_113 s).step ((a : ℝ) - G * k)) ≤
        ∑ v, A.D (z v) - A.D (C.exi_113 0) + prime_counting_scale 2000 k R H

end w_arith.AllDegreesForm_1.EquivariantRadialContraction

end

end
