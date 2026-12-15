module
public import P.UpZero_M08839
public import P.OnePointFactorNeZero_M36251

@[expose] public section

noncomputable section

open scoped NNReal

namespace com_125.Field.Quantitative_1.subspace_bound_condition.PrimeWeights_1

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125.Field.subspace_bound_condition

variable {P : Nat.Primes} {M : Fin_101.{0} (prime_field_alg_closure P)} (j : ℕ)

theorem frobenius_scaling_of_admissible {ξ : TranscendentalParameter (residue_backward_orbit P) M} (hξ : ξ.transcendental_parameter_condition) :
    ((TranscendentalParameter.frobenius_scaling_of_pow_mem_subring (Λ := residue_backward_orbit P) (M := M))^[j] ξ).transcendental_parameter_condition := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact frobenius_scaling_transcendental (K := prime_field_alg_closure P) (p := (P : ℕ)) j hξ

theorem exi_113 (ξ : TranscendentalParameter (residue_backward_orbit P) M) (s : OnePoint (prime_field_alg_closure P)) :
    ((TranscendentalParameter.frobenius_scaling_of_pow_mem_subring (Λ := residue_backward_orbit P) (M := M))^[j] ξ).exi_113 s = ξ.exi_113 ((residue_backward_orbit P).up j s) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact period_pair_map_eq (K := prime_field_alg_closure P) (p := (P : ℕ)) j ξ s

theorem witt_matrix_residue_comparison (ξ : TranscendentalParameter (residue_backward_orbit P) M) : isi_100 ((TranscendentalParameter.frobenius_scaling_of_pow_mem_subring (Λ := residue_backward_orbit P) (M := M))^[j] ξ) = isi_100 ξ := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact frobenius_local_integrality (K := prime_field_alg_closure P) (p := (P : ℕ)) j ξ

theorem specialization_character_cast (ξ : TranscendentalParameter (residue_backward_orbit P) M) (y : M.F) :
    matrix_family_bilinear_form ((TranscendentalParameter.frobenius_scaling_of_pow_mem_subring (Λ := residue_backward_orbit P) (M := M))^[j] ξ) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (residue_backward_orbit P) y) = matrix_family_bilinear_form ξ (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (residue_backward_orbit P) y) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact frobenius_bilinear_form (K := prime_field_alg_closure P) (p := (P : ℕ)) j ξ y

theorem local_weight_eq_mul_of_rank_eq (ξ : TranscendentalParameter (residue_backward_orbit P) M) (s : OnePoint (prime_field_alg_closure P)) (z : M.F) (r : ℝ≥0) :
    TranscendentalParameter.estimate_of_single_depth_weight s (r • z) ((TranscendentalParameter.frobenius_scaling_of_pow_mem_subring (Λ := residue_backward_orbit P) (M := M))^[j] ξ) =
      (P : ℝ) ^ j * TranscendentalParameter.estimate_of_single_depth_weight ((residue_backward_orbit P).up j s) ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z) ξ := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hP : (((P : ℕ) ^ j : ℕ) : ℝ≥0) ≠ 0 := by
    have := P.2.pos
    positivity
  have hr : r • z = (((P : ℕ) ^ j : ℕ) : ℝ≥0) • ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z) := by
    rw [← mul_smul, mul_div_cancel₀ _ hP]
  rw [hr]
  have h := frobenius_iterate_smul_pairing (K := prime_field_alg_closure P) (p := (P : ℕ)) j ξ s ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z)
  rw [backward_orbit_frobenius_prime] at h
  exact h

theorem up_zero : (residue_backward_orbit P).up j ((0 : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) = ((0 : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h := frobenius_up_coe (K := prime_field_alg_closure P) (p := (P : ℕ)) j (0 : prime_field_alg_closure P)
  rw [zero_pow (pow_ne_zero _ P.2.ne_zero)] at h
  exact h

theorem field_range_map_eq (a : prime_field_alg_closure P) :
    (residue_backward_orbit P).up j (a : OnePoint (prime_field_alg_closure P)) = ((a ^ ((P : ℕ) ^ j) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact frobenius_up_coe (K := prime_field_alg_closure P) (p := (P : ℕ)) j a

theorem backward_orbit_infty : (residue_backward_orbit P).up j (OnePoint.infty : OnePoint (prime_field_alg_closure P)) = OnePoint.infty := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact frobenius_up_infty (K := prime_field_alg_closure P) (p := (P : ℕ)) j

theorem valuation_control_of_series_evaluation {ξ : TranscendentalParameter (residue_backward_orbit P) M} (hξ : ξ.transcendental_parameter_condition) :
    ((TranscendentalParameter.frobenius_scaling_of_pow_mem_subring (Λ := residue_backward_orbit P) (M := M))^[j] ξ).coefficient_bound_of_algebraic_independence = (P : ℝ) ^ j * ξ.coefficient_bound_of_algebraic_independence := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h := pull_invariants_and_degree (K := prime_field_alg_closure P) (p := (P : ℕ)) j hξ
  rw [backward_orbit_frobenius_prime] at h
  exact h

end com_125.Field.Quantitative_1.subspace_bound_condition.PrimeWeights_1
