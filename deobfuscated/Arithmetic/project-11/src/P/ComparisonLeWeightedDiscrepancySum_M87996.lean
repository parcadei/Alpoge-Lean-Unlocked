import P.PrimeLipschitzCriteria_M12104
import P.DegreeBoundOfCoordinatesMem_M44989
import P.MaskedCoefficientBot_M86432
import P.TransformMemOfMem_M65676
import P.IntegralFactorOfCommutingTransform_M78307
import P.MeasureSpanEq_M21700
import P.SumLogPrimeMono_M22911

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.PrimeCounting_1
open Ari_102 Ari_102.DenseRationalPlaceSystem MetricCone
open Ari_102.number_field_zeta_condition.ResidueDerivationData (ultrametric_theta_torsion_criterion)

private theorem sum_local_discrepancy_le {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (q : Nat.Primes)
    {U U' : A.M.Sub Unit} (hU : A.GeneratedSublattice U) (hU' : A.GeneratedSublattice U') {s : Finset Nat.Primes} (hs : q ∉ s) :
    ∑ ℓ ∈ s, Real.log ℓ * A.prime_local_discrepancy ℓ U U' ≤ local_subspace_distance_1 A q U U' := by
  have h : ∑ ℓ ∈ insert q s, Real.log ℓ * A.prime_local_discrepancy ℓ U U' ≤ PrimeIndexedFamilies.rational_place_distance A U U' :=
    (FinitePrimeBounds_1.summable_log_prime_discrepancy d hU hU').sum_le_tsum _ fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hs] at h
  unfold local_subspace_distance_1
  linarith

private theorem not_mem_prime_support_of_not_dvd {q : Nat.Primes} {m : ℕ} (h : ¬ (q : ℕ) ∣ m) : q ∉ ultrametric_theta_torsion_criterion m :=
  fun hq => h (Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hq))

private theorem comparison_le_weighted_discrepancy_sum {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ)
    {U U' : A.M.Sub Unit} (hU : A.GeneratedSublattice U) (hU' : A.GeneratedSublattice U') :
    Real.log m * φ * Con_101.rel U U' - PrimeIndexedFamilies.local_pair_weight_1 A m φ U U' ≤
      ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ * A.prime_local_discrepancy ℓ U U' := by
  rw [sub_le_iff_le_add', PrimeIndexedFamilies.prime_factor_log_sum]
  simp only [PrimeIndexedFamilies.local_pair_weight_1, ← Finset.sum_add_distrib, ← mul_add]
  exact PrimeIndexedFamilies.sum_log_prime_mono fun ℓ =>
    FinitePrimeBounds_1.mul_rel_le_pair_weight_add_discrepancy ℓ d (PrimeIndexedFamilies.factorization_mul_nonneg hφ ℓ) hU hU'

theorem natural_prime_criterion : residue_value_join_meet_inequality := by
  intro A d q n S T hS hT
  refine ⟨by simpa using sum_local_discrepancy_le d q hS hT (Finset.notMem_empty q), ?_⟩
  have exists_weighted_homogeneous_monic_relation := d.generated_sup_and_bound hS hT
  have hb := mul_le_mul_of_nonneg_left (DenseRationalPlaceSystem.local_mass_supermodular q d hS hT n) (Real.log_natCast_nonneg q)
  simp only [Fintype.card_unit, Nat.cast_one] at exists_weighted_homogeneous_monic_relation
  unfold masked_submodule_weight local_subspace_distance_1 PrimeIndexedFamilies.rational_place_distance
  linarith

theorem prime_parameter_estimate : prime_local_integrality_condition := by
  intro A d q U U' hU hU'
  refine ⟨fun m φ φ' hφ hle => ?_, fun m φ V hφ hq => ?_, fun ι _ m φ hφ hq hcop => ?_⟩
  · exact PrimeIndexedFamilies.sum_log_prime_mono fun ℓ =>
      have h_loc_21450 := PrimeIndexedFamilies.factorization_mul_nonneg hφ ℓ
      have hle' : φ * _ ≤ φ' * _ := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
      ENNReal.toReal_mono (FinitePrimeBounds_1.relative_measure_ne_top_1 (A.prime_congruence_1 ℓ U).1.2.1 (h_loc_21450.trans hle') _)
        ((A.pl ℓ).T.rel_antitone_right_1 _ (FiniteMatrixBounds_1.group_factorization_monotone hle' _))
  · have hs := sum_local_discrepancy_le d q hU hU' (not_mem_prime_support_of_not_dvd hq)
    have h_loc_21450 := PrimeIndexedFamilies.factorization_mul_nonneg (m := m) hφ
    have hsup : PrimeIndexedFamilies.local_pair_weight_1 A m φ (U ⊔ U') V ≤ PrimeIndexedFamilies.local_pair_weight_1 A m φ U V +
        PrimeIndexedFamilies.local_pair_weight_1 A m φ U' V +
        ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ * A.prime_local_discrepancy ℓ U U' := by
      simp only [PrimeIndexedFamilies.local_pair_weight_1, ← Finset.sum_add_distrib, ← mul_add]
      exact PrimeIndexedFamilies.sum_log_prime_mono
          fun ℓ => FinitePrimeBounds_1.pair_weight_sup_left_le ℓ d (h_loc_21450 ℓ) hU hU' V
    have hinf : PrimeIndexedFamilies.local_pair_weight_1 A m φ V (U ⊓ U') ≤ PrimeIndexedFamilies.local_pair_weight_1 A m φ V U +
        PrimeIndexedFamilies.local_pair_weight_1 A m φ V U' +
        ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ * A.prime_local_discrepancy ℓ U U' := by
      simp only [PrimeIndexedFamilies.local_pair_weight_1, ← Finset.sum_add_distrib, ← mul_add]
      exact PrimeIndexedFamilies.sum_log_prime_mono
          fun ℓ => FinitePrimeBounds_1.pair_weight_inf_right_le ℓ d (h_loc_21450 ℓ) hU hU' V
    exact ⟨by linarith, by linarith⟩
  · classical
    have disjoint_span_image_1 : Set.PairwiseDisjoint (Finset.univ : Finset ι) fun f => ultrametric_theta_torsion_criterion (m f) :=
      fun f _ f' _ ne => Finset.disjoint_left.2 fun ℓ hℓ h_le_4752 =>
        Finset.disjoint_left.1 (hcop ne).disjoint_primeFactors (Finset.mem_subtype.1 hℓ)
          (Finset.mem_subtype.1 h_le_4752)
    have hq' : q ∉ Finset.univ.biUnion fun f => ultrametric_theta_torsion_criterion (m f) := by
      simpa using fun f => not_mem_prime_support_of_not_dvd (hq f)
    refine (Finset.sum_le_sum fun f _ => comparison_le_weighted_discrepancy_sum d (hφ f) hU hU').trans ?_
    rw [← Finset.sum_biUnion disjoint_span_image_1]
    exact sum_local_discrepancy_le d q hU hU' hq'

end ExplicitBounds_1.PrimeCounting_1
