module

public import P.ModelPairSubobject_M62985
public import P.SumReverseProgression_M56832
public import P.FiniteRankMeasureMono_M35802
public import P.ExistsEqOfMixedMoments_M78848

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

namespace IntegralNodeData

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

theorem aeval_ne_zero_of_invariant_specialization (v : Fin k) : F.scaled_ball_mean_le_integral v ≠ 0 := by
  unfold scaled_ball_mean_le_integral indexed_int_polynomial
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem log_nat_abs_eq_sum_valuations (v : Fin k) :
    F.CompatibleLieEmbedding v = ∑ ℓ ∈ IntegralMatrices.finite_place_sum_bound (F.scaled_ball_mean_le_integral v).natAbs,
      Real.log ℓ * (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ) := by
  have hu : (F.scaled_ball_mean_le_integral v).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (F.aeval_ne_zero_of_invariant_specialization v)
  have h := IntegralMatrices.sum_log_prime_mul_valuation_eq_log hu
  have e1 : ∀ ℓ : Nat.Primes, padicValInt ℓ (((F.scaled_ball_mean_le_integral v).natAbs : ℕ) : ℤ) = padicValInt ℓ (F.scaled_ball_mean_le_integral v) :=
    fun ℓ => by rw [padicValInt.of_nat]; rfl
  simp only [e1] at h
  rw [CompatibleLieEmbedding, h, Nat.cast_natAbs, Int.cast_abs]

theorem valuation_eq_zero_of_not_dvd {v : Fin k} {ℓ : Nat.Primes}
    (h : ℓ ∉ IntegralMatrices.finite_place_sum_bound (F.scaled_ball_mean_le_integral v).natAbs) : padicValInt ℓ (F.scaled_ball_mean_le_integral v) = 0 := by
  have hu : (F.scaled_ball_mean_le_integral v).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (F.aeval_ne_zero_of_invariant_specialization v)
  rw [IntegralMatrices.mem_bad_places_iff hu] at h
  exact padicValNat.eq_zero_of_not_dvd h

theorem delta_nonneg (b : ℕ) (B : ℕ → SaturatedSiegelFamilyData A.M) (v : Fin k) : 0 ≤ F.delta b B v := by
  unfold delta model_sequence_weight_1
  exact sub_nonneg.mpr (Fin_101.ratio_multiplier_mono inf_le_left)

theorem generated_sublattice_of_family : A.GeneratedSublattice F.S :=
  DenseRationalPlaceSystem.generated_sublattice_weighted_product_1 fun v => by
    unfold weighted_atlas_transform.exists_common_integral_basis
    exact DenseRationalPlaceSystem.generated_sublattice_product fun i => (F.E.fin v).2 _

theorem degree_weighted_valuation_bound (d : SubspaceDegree A) (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_mem_1178 : b ∣ 2 * F.local_pair_relation)
    {B : ℕ → SaturatedSiegelFamilyData A.M} (hB : Antitone B) (hfin : ∀ i, (B i).polynomial_measure_principle) :
    1 / 2 * model_sequence_weight F.local_pair_relation b B * ∑ v, (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ) ≤
      A.prime_subspace_weight ℓ F.lie_coordinate_transform F.S + ∑ v, F.prime_coordinate_weight_2 ℓ v * F.delta b B v +
        ∑ v, F.prime_coordinate_weight_2 ℓ v * ∑ i ∈ pair_prime_index_set F.local_pair_relation b, com_125.valuation_pow_degree_le_of_total_degree_le ℓ (B i) (F.node v : ZMod ℓ) b := by
  have h1 := F.local_pair_valuation_bound ℓ hb h_mem_1178 hB hfin
  have h2 := F.local_matrix_error_additive_bound ℓ hb h_mem_1178 hB hfin
  have eva_108 : A.local_matrix_error ℓ F.lie_coordinate_transform F.S ≠ ⊤ := DenseRationalPlaceSystem.prime_bound_sum_ne_top (ℓ := ℓ) (d.summable F.lie_coordinate_transform F.S F.generated_sublattice_of_family)
  have he : ∀ v, 0 ≤ F.prime_coordinate_weight_2 ℓ v := fun v => by unfold prime_coordinate_weight_2; positivity
  have analytic_polynomial_condition_of_special_linear : 0 ≤ ∑ v, F.prime_coordinate_weight_2 ℓ v * F.delta b B v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (he v) (F.delta_nonneg b B v)
  have hc0 : 0 ≤ ∑ v, F.prime_coordinate_weight_2 ℓ v * ∑ i ∈ pair_prime_index_set F.local_pair_relation b, com_125.valuation_pow_degree_le_of_total_degree_le ℓ (B i) (F.node v : ZMod ℓ) b :=
    Finset.sum_nonneg fun v _ =>
      mul_nonneg (he v) (Finset.sum_nonneg fun i _ => com_125.valuation_exponent_nonneg ℓ (hfin i) _ _)
  have h3 := h1.trans (add_le_add h2 le_rfl)
  rw [← ENNReal.ofReal_toReal eva_108, ← ENNReal.ofReal_add ENNReal.toReal_nonneg analytic_polynomial_condition_of_special_linear,
    ← ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg analytic_polynomial_condition_of_special_linear) hc0,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg ENNReal.toReal_nonneg analytic_polynomial_condition_of_special_linear) hc0)] at h3
  rw [DenseRationalPlaceSystem.matrix_weight_eq_to_real (ℓ := ℓ)]
  exact h3

theorem embedding_sum_lower_bound (d : SubspaceDegree A) {b : ℕ} (hb : 1 ≤ b) (h_mem_1178 : b ∣ 2 * F.local_pair_relation) {B : ℕ → SaturatedSiegelFamilyData A.M}
    (hB : Antitone B) (hfin : ∀ i, (B i).polynomial_measure_principle) :
    1 / 2 * model_sequence_weight F.local_pair_relation b B * ∑ v, F.CompatibleLieEmbedding v - 2 * (2 * F.local_pair_relation : ℕ) * ∑ v, F.CompatibleLieEmbedding v * F.delta b B v -
        2 * (2 * F.local_pair_relation : ℕ) * ∑ v, ∑ ℓ ∈ IntegralMatrices.finite_place_sum_bound (F.scaled_ball_mean_le_integral v).natAbs,
          F.padic_order_mul_log_prime v ℓ * ∑ i ∈ pair_prime_index_set F.local_pair_relation b, com_125.valuation_pow_degree_le_of_total_degree_le ℓ (B i) (F.node v : ZMod ℓ) b ≤
      A.local_component_lifting F.lie_coordinate_transform F.S := by
  classical
  set T : Finset Nat.Primes := Finset.univ.biUnion fun v => IntegralMatrices.finite_place_sum_bound (F.scaled_ball_mean_le_integral v).natAbs
  have hsub : ∀ v, IntegralMatrices.finite_place_sum_bound (F.scaled_ball_mean_le_integral v).natAbs ⊆ T := fun v =>
    Finset.subset_biUnion_of_mem (fun v => IntegralMatrices.finite_place_sum_bound (F.scaled_ball_mean_le_integral v).natAbs) (Finset.mem_univ v)
  have exh_100 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log (ℓ : ℝ) := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  let G : Fin k → Nat.Primes → ℝ := fun v ℓ => Real.log ℓ * (1 / 2 * model_sequence_weight F.local_pair_relation b B -
      2 * ((2 * F.local_pair_relation : ℕ) : ℝ) * F.delta b B v -
      2 * ((2 * F.local_pair_relation : ℕ) : ℝ) * ∑ i ∈ pair_prime_index_set F.local_pair_relation b, com_125.valuation_pow_degree_le_of_total_degree_le ℓ (B i) (F.node v : ZMod ℓ) b)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ ℓ : Nat.Primes, Real.log ℓ * (1 / 2 * model_sequence_weight F.local_pair_relation b B * ∑ v, (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ) -
      ∑ v, F.prime_coordinate_weight_2 ℓ v * F.delta b B v -
      ∑ v, F.prime_coordinate_weight_2 ℓ v * ∑ i ∈ pair_prime_index_set F.local_pair_relation b, com_125.valuation_pow_degree_le_of_total_degree_le ℓ (B i) (F.node v : ZMod ℓ) b) =
      ∑ v, (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ) * G v ℓ := by
    intro ℓ
    have e : ∀ v ∈ (Finset.univ : Finset (Fin k)), (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ) * G v ℓ =
        Real.log ℓ * (1 / 2 * model_sequence_weight F.local_pair_relation b B) * (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ) -
        Real.log ℓ * (F.prime_coordinate_weight_2 ℓ v * F.delta b B v) -
        Real.log ℓ * (F.prime_coordinate_weight_2 ℓ v * ∑ i ∈ pair_prime_index_set F.local_pair_relation b, com_125.valuation_pow_degree_le_of_total_degree_le ℓ (B i) (F.node v : ZMod ℓ) b) := by
      intro v _
      simp only [G, prime_coordinate_weight_2]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hcomm : ∑ ℓ ∈ T, ∑ v, (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ) * G v ℓ =
      ∑ v, ∑ ℓ ∈ IntegralMatrices.finite_place_sum_bound (F.scaled_ball_mean_le_integral v).natAbs, (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ) * G v ℓ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => (Finset.sum_subset (hsub v) fun ℓ _ hℓ => ?_).symm
    rw [F.valuation_eq_zero_of_not_dvd hℓ]
    simp
  have ind_103 : ∀ v, ∑ ℓ ∈ IntegralMatrices.finite_place_sum_bound (F.scaled_ball_mean_le_integral v).natAbs, (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ) * G v ℓ =
      1 / 2 * model_sequence_weight F.local_pair_relation b B * F.CompatibleLieEmbedding v - 2 * ((2 * F.local_pair_relation : ℕ) : ℝ) * (F.CompatibleLieEmbedding v * F.delta b B v) -
        2 * ((2 * F.local_pair_relation : ℕ) : ℝ) * ∑ ℓ ∈ IntegralMatrices.finite_place_sum_bound (F.scaled_ball_mean_le_integral v).natAbs,
          F.padic_order_mul_log_prime v ℓ * ∑ i ∈ pair_prime_index_set F.local_pair_relation b, com_125.valuation_pow_degree_le_of_total_degree_le ℓ (B i) (F.node v : ZMod ℓ) b := by
    intro v
    have e : ∀ ℓ ∈ IntegralMatrices.finite_place_sum_bound (F.scaled_ball_mean_le_integral v).natAbs, (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ) * G v ℓ =
        (1 / 2 * model_sequence_weight F.local_pair_relation b B - 2 * ((2 * F.local_pair_relation : ℕ) : ℝ) * F.delta b B v) *
          (Real.log ℓ * (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ)) -
        2 * ((2 * F.local_pair_relation : ℕ) : ℝ) *
          (F.padic_order_mul_log_prime v ℓ * ∑ i ∈ pair_prime_index_set F.local_pair_relation b, com_125.valuation_pow_degree_le_of_total_degree_le ℓ (B i) (F.node v : ZMod ℓ) b) := by
      intro ℓ _
      simp only [G, padic_order_mul_log_prime]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← F.log_nat_abs_eq_sum_valuations v]
    ring
  have hsum := DenseRationalPlaceSystem.summable_log_prime_matrix_measure (d.summable F.lie_coordinate_transform F.S F.generated_sublattice_of_family)
  calc _ = ∑ v, (1 / 2 * model_sequence_weight F.local_pair_relation b B * F.CompatibleLieEmbedding v -
          2 * ((2 * F.local_pair_relation : ℕ) : ℝ) * (F.CompatibleLieEmbedding v * F.delta b B v) -
          2 * ((2 * F.local_pair_relation : ℕ) : ℝ) * ∑ ℓ ∈ IntegralMatrices.finite_place_sum_bound (F.scaled_ball_mean_le_integral v).natAbs,
            F.padic_order_mul_log_prime v ℓ * ∑ i ∈ pair_prime_index_set F.local_pair_relation b, com_125.valuation_pow_degree_le_of_total_degree_le ℓ (B i) (F.node v : ZMod ℓ) b) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum]
    _ = ∑ ℓ ∈ T, Real.log ℓ * (1 / 2 * model_sequence_weight F.local_pair_relation b B * ∑ v, (padicValInt ℓ (F.scaled_ball_mean_le_integral v) : ℝ) -
          ∑ v, F.prime_coordinate_weight_2 ℓ v * F.delta b B v -
          ∑ v, F.prime_coordinate_weight_2 ℓ v * ∑ i ∈ pair_prime_index_set F.local_pair_relation b, com_125.valuation_pow_degree_le_of_total_degree_le ℓ (B i) (F.node v : ZMod ℓ) b) := by
        rw [Finset.sum_congr rfl fun ℓ _ => exists_ad_nilpotent_eigenvector_of_row_pairings ℓ, hcomm]
        exact Finset.sum_congr rfl fun v _ => (ind_103 v).symm
    _ ≤ ∑ ℓ ∈ T, Real.log ℓ * A.prime_subspace_weight ℓ F.lie_coordinate_transform F.S :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
          (by linarith [F.degree_weighted_valuation_bound d ℓ hb h_mem_1178 hB hfin]) (exh_100 ℓ)
    _ ≤ A.local_component_lifting F.lie_coordinate_transform F.S := hsum.sum_le_tsum T fun ℓ _ => mul_nonneg (exh_100 ℓ) ENNReal.toReal_nonneg

end IntegralNodeData

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
