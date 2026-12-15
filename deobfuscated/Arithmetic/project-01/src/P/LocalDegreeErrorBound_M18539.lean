import P.HasAnalyticBound_M12227

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 Ari_102.number_field_zeta_condition NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

def exists_injective_reduction : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.FixedPairDecomposition k R H N z) (π : A.IntegralFieldRealization),
    2 * H < (π.1 : ℕ) → (∃ E' : weighted_atlas_transform.Data_1 (A.A₀.res π.1).M k, C.E.IsValuationRingSpecialization π E') ∧
      Function.Injective (fun v => (N v : ZMod π.1))

def local_degree_error_bound : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (P : Nat.Primes) (s : Finset (A.Pol_101 →+* witt_vector_ring P))
    (E' : (A.Pol_101 →+* witt_vector_ring P) → weighted_atlas_transform.Data_1 (A.A₀.res P).M k) (e : ℕ), (∀ τ ∈ s, E.IsValuationRingSpecialization ⟨P, τ⟩ (E' τ)) →
    (∀ τ ∈ s, Fin_101.eta_100 (E.map_111 e) ≤ Fin_101.eta_100 ((E' τ).map_111 e)) ∧
    ∑ τ ∈ s, (Fin_101.eta_100 ((E' τ).map_111 e) - Fin_101.eta_100 (E.map_111 e)) ≤
      A.dim * (A.B.local_matrix_error P (PrimeMatrixMethods.residue_basis_lifts_of_injective_matrix (PrimeMatrixMethods.co E.exists_factorial_unit_threshold_of_std E.R e))
        ((⊤ : A.M.Sub (Fin e)).sum_index_submodule (PrimeMatrixMethods.lam E.z E.R))).toReal

def is_totally_split : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k) (π : A.IntegralFieldRealization) (E' : weighted_atlas_transform.Data_1 (A.A₀.res π.1).M k) (s : A.Pol_101), E.IsValuationRingSpecialization π E' →
    E'.uniform_polynomial_criterion (Pair.exists_residue_specialization π s, 1) →
    dist (A.map_105 π (E.exi_113 ((s : A.F), 1))) (E'.exi_113 (Pair.exists_residue_specialization π s, 1)) ^ 2 ≤
      4 * E.arithmetic_compatibility_of_three_comparisons * ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (Fin_101.eta_100 ((E'.map_111 (j + 1))) - Fin_101.eta_100 (E.map_111 (j + 1)))

def reduction_evaluation_identity_1 : Prop :=
  ∀ (A : MaskedCoefficientBounds) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.FixedPairDecomposition k R H N z) (π : A.IntegralFieldRealization)
    (E' : weighted_atlas_transform.Data_1 (A.A₀.res π.1).M k) (s : A.Pol_101), C.E.IsValuationRingSpecialization π E' → Function.Injective (fun v => (N v : ZMod π.1)) →
    E'.uniform_polynomial_criterion (Pair.exists_residue_specialization π s, 1) →
    perfect_field_interpolant π.1 (fun v => residue_point_over_closure (N v : ZMod π.1)) (fun v => A.map_105 π (z v)) (witt_to_projective_point (π.2 s)) =
      E'.exi_113 (Pair.exists_residue_specialization π s, 1)

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
