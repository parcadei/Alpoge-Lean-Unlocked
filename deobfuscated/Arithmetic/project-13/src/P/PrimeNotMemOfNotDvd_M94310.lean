import P.AdjointGeneratingTriple_M27980
import P.MapBilinearExpression_M28245
import P.TransformMemOfMem_M65676
import P.IntegralFactorOfCommutingTransform_M78307

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.E.BlockNormalForm
open Ari_102 Ari_102.DenseRationalPlaceSystem MetricCone Con_101
open Ari_102.number_field_zeta_condition.ResidueDerivationData (ultrametric_theta_torsion_criterion)

theorem subspace_mono {A : DenseRationalPlaceSystem} (ℓ : Nat.Primes) {φ φ' : ℝ} (hφ : 0 ≤ φ) (h : φ ≤ φ')
    (U U' : A.M.Sub Unit) : FinitePrimeBounds_1.subspace_pair_weight ℓ φ U U' ≤ FinitePrimeBounds_1.subspace_pair_weight ℓ φ' U U' :=
  ENNReal.toReal_mono (FinitePrimeBounds_1.relative_measure_ne_top_1 (A.prime_congruence_1 ℓ U).1.2.1 (hφ.trans h) _)
    ((A.pl ℓ).T.rel_antitone_right_1 _ (FiniteMatrixBounds_1.group_factorization_monotone h _))

theorem prime_not_mem_of_not_dvd {q : Nat.Primes} {m : ℕ} (h : ¬ (q : ℕ) ∣ m) : q ∉ ultrametric_theta_torsion_criterion m := fun hq =>
  h (Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hq))

theorem discrepancy_sum_le_prime_pairing {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (q : Nat.Primes) {U U' : A.M.Sub Unit}
    (hU : A.GeneratedSublattice U)
    (hU' : A.GeneratedSublattice U') {s : Finset Nat.Primes} (hs : q ∉ s) :
    ∑ ℓ ∈ s, Real.log ℓ * A.prime_local_discrepancy ℓ U U' ≤ prime_local_pairing A q U U' := by
  have h : Real.log q * A.prime_local_discrepancy q U U' + ∑ ℓ ∈ s, Real.log ℓ * A.prime_local_discrepancy ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_local_discrepancy ℓ U U' := by
    have h' := (FinitePrimeBounds_1.summable_log_prime_discrepancy d hU hU').sum_le_tsum (insert q s) fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_insert hs] at h'
    exact h'
  unfold prime_local_pairing ArithmeticHypotheses.subspace_pair_measure
  linarith

theorem comparison_le_weighted_discrepancy_sum {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ)
    {U U' : A.M.Sub Unit}
    (hU : A.GeneratedSublattice U) (hU' : A.GeneratedSublattice U') :
    Real.log m * φ * rel U U' - ArithmeticHypotheses.subobject_comparison_value A m φ U U' ≤ ∑ ℓ ∈ ultrametric_theta_torsion_criterion m,
        Real.log ℓ * A.prime_local_discrepancy ℓ U U' := by
  rw [sub_le_iff_le_add', ArithmeticHypotheses.PrimeSupport_1.sum_log_prime_factorization]
  simp only [ArithmeticHypotheses.subobject_comparison_value, ← Finset.sum_add_distrib, ← mul_add]
  exact ArithmeticHypotheses.PrimeSupport_1.sum_log_block_bounds_le fun ℓ =>
    FinitePrimeBounds_1.mul_rel_le_pair_weight_add_discrepancy ℓ d (ArithmeticHypotheses.PrimeSupport_1.mul_factorization_nonneg hφ ℓ) hU hU'

theorem subobject_comparison_mono_and_pairing_bounds : prime_local_pairing_lower_bounds := by
  intro A d q U U' hU hU'
  refine ⟨fun m φ φ' hφ hle => ?_, fun m φ V hφ hq => ?_, fun ι _ m φ hφ hq hcop => ?_⟩
  · unfold ArithmeticHypotheses.subobject_comparison_value
    exact ArithmeticHypotheses.PrimeSupport_1.sum_log_block_bounds_le fun ℓ => subspace_mono ℓ (ArithmeticHypotheses.PrimeSupport_1.mul_factorization_nonneg hφ ℓ)
      (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) U U'
  · have hs := discrepancy_sum_le_prime_pairing d q hU hU' (prime_not_mem_of_not_dvd hq)
    have hsup : ArithmeticHypotheses.subobject_comparison_value A m φ (U ⊔ U') V ≤
        ArithmeticHypotheses.subobject_comparison_value A m φ U V + ArithmeticHypotheses.subobject_comparison_value A m φ U' V + ∑ ℓ ∈ ultrametric_theta_torsion_criterion m,
            Real.log ℓ * A.prime_local_discrepancy ℓ U U' := by
      simp only [ArithmeticHypotheses.subobject_comparison_value, ← Finset.sum_add_distrib, ← mul_add]
      exact ArithmeticHypotheses.PrimeSupport_1.sum_log_block_bounds_le fun ℓ =>
        FinitePrimeBounds_1.pair_weight_sup_left_le ℓ d (ArithmeticHypotheses.PrimeSupport_1.mul_factorization_nonneg hφ ℓ) hU hU' V
    have hinf : ArithmeticHypotheses.subobject_comparison_value A m φ V (U ⊓ U') ≤
        ArithmeticHypotheses.subobject_comparison_value A m φ V U + ArithmeticHypotheses.subobject_comparison_value A m φ V U' + ∑ ℓ ∈ ultrametric_theta_torsion_criterion m,
            Real.log ℓ * A.prime_local_discrepancy ℓ U U' := by
      simp only [ArithmeticHypotheses.subobject_comparison_value, ← Finset.sum_add_distrib, ← mul_add]
      exact ArithmeticHypotheses.PrimeSupport_1.sum_log_block_bounds_le fun ℓ =>
        FinitePrimeBounds_1.pair_weight_inf_right_le ℓ d (ArithmeticHypotheses.PrimeSupport_1.mul_factorization_nonneg hφ ℓ) hU hU' V
    exact ⟨by linarith, by linarith⟩
  · classical
    have disjoint_span_image_1 : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => ultrametric_theta_torsion_criterion (m f) :=
        fun f _ f' _ ne =>
      Finset.disjoint_left.2 fun ℓ hℓ h_le_4752 => Finset.disjoint_left.1 (hcop ne).disjoint_primeFactors
        (Finset.mem_subtype.1 hℓ) (Finset.mem_subtype.1 h_le_4752)
    have hq' : q ∉ Finset.univ.biUnion fun f => ultrametric_theta_torsion_criterion (m f) := by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
      exact fun f => prime_not_mem_of_not_dvd (hq f)
    refine (Finset.sum_le_sum fun f _ => comparison_le_weighted_discrepancy_sum d (hφ f) hU hU').trans ?_
    rw [← Finset.sum_biUnion disjoint_span_image_1]
    exact discrepancy_sum_le_prime_pairing d q hU hU' hq'

end w_arith.E.BlockNormalForm
