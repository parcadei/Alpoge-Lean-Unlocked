module

public import P.PolynomialDivisibilityEstimate_M52812

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound

open com_125 Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Ari_102.PrimeLocalAnalysis MetricCone

theorem node_product_eq {A : DenseRationalPlaceSystem} {k : ℕ} (F : AdicLiftingConditions.IntegralNodeData A k) (v : Fin k) :
    F.scaled_ball_mean_le_integral v = ∏ w ∈ Finset.univ.erase v, (F.node v - F.node w) := by
  simp [AdicLiftingConditions.IntegralNodeData.scaled_ball_mean_le_integral, AdicLiftingConditions.IntegralNodeData.indexed_int_polynomial, Polynomial.eval_prod]

theorem aeval_ne_zero_of_invariant_specialization {A : DenseRationalPlaceSystem} {k : ℕ} (F : AdicLiftingConditions.IntegralNodeData A k) (v : Fin k) : F.scaled_ball_mean_le_integral v ≠ 0 := by
  rw [node_product_eq]
  refine Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr fun h => ?_
  exact (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem node_value_nonneg {A : DenseRationalPlaceSystem} {k : ℕ} (F : AdicLiftingConditions.IntegralNodeData A k) (v : Fin k) : 0 ≤ F.CompatibleLieEmbedding v := by
  unfold AdicLiftingConditions.IntegralNodeData.CompatibleLieEmbedding
  apply Real.log_nonneg
  have h := aeval_ne_zero_of_invariant_specialization F v
  have : (1 : ℤ) ≤ |F.scaled_ball_mean_le_integral v| := Int.one_le_abs h
  exact_mod_cast this

theorem bounded_basis_of_large_gap {A : DenseRationalPlaceSystem} {k : ℕ} (F : AdicLiftingConditions.IntegralNodeData A k) (H : ℕ) (hH : 1 ≤ H)
    (ind_103 : ∀ v, |F.node v| ≤ H) (v : Fin k) : F.CompatibleLieEmbedding v ≤ k * Real.log (2 * H) := by
  have hL : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith)
  unfold AdicLiftingConditions.IntegralNodeData.CompatibleLieEmbedding
  rw [node_product_eq]
  push_cast
  rw [Finset.abs_prod, Real.log_prod]
  · calc ∑ w ∈ Finset.univ.erase v, Real.log |(F.node v : ℝ) - F.node w|
        ≤ ∑ w ∈ Finset.univ.erase v, Real.log (2 * H) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have eva_108 : (F.node v : ℝ) - F.node w ≠ 0 := by
            have : F.node v - F.node w ≠ 0 := sub_ne_zero.mpr fun h =>
              (Finset.ne_of_mem_erase hw) (F.inj h).symm
            exact_mod_cast this
          apply Real.log_le_log (abs_pos.mpr eva_108)
          have h1 : |(F.node v : ℝ)| ≤ H := by exact_mod_cast ind_103 v
          have h2 : |(F.node w : ℝ)| ≤ H := by exact_mod_cast ind_103 w
          calc |(F.node v : ℝ) - F.node w| ≤ |(F.node v : ℝ)| + |(F.node w : ℝ)| := abs_sub _ _
            _ ≤ 2 * H := by linarith
      _ = ((Finset.univ.erase v).card : ℝ) * Real.log (2 * H) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * Real.log (2 * H) := by
          apply mul_le_mul_of_nonneg_right _ hL
          have : (Finset.univ.erase v).card ≤ k := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
            omega
          exact_mod_cast this
  · intro w hw
    have : F.node v - F.node w ≠ 0 := sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm
    exact abs_ne_zero.mpr (by exact_mod_cast this)

theorem sum_lie_embedding_le_log_height {A : DenseRationalPlaceSystem} {k : ℕ} (F : AdicLiftingConditions.IntegralNodeData A k) (H : ℕ) (hH : 1 ≤ H)
    (ind_103 : ∀ v, |F.node v| ≤ H) : ∑ v, F.CompatibleLieEmbedding v ≤ k ^ 2 * Real.log (2 * H) := by
  calc ∑ v, F.CompatibleLieEmbedding v ≤ ∑ _v : Fin k, (k : ℝ) * Real.log (2 * H) :=
        Finset.sum_le_sum fun v _ => bounded_basis_of_large_gap F H hH ind_103 v
    _ = k ^ 2 * Real.log (2 * H) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem local_prime_weight_nonneg {A : DenseRationalPlaceSystem} {k : ℕ} (F : AdicLiftingConditions.IntegralNodeData A k) (v : Fin k) (ℓ : Nat.Primes) :
    0 ≤ F.padic_order_mul_log_prime v ℓ := by
  unfold AdicLiftingConditions.IntegralNodeData.padic_order_mul_log_prime
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

theorem sum_prime_weights_eq_embedding {A : DenseRationalPlaceSystem} {k : ℕ} (F : AdicLiftingConditions.IntegralNodeData A k) (v : Fin k) :
    ∑ ℓ ∈ IntegralMatrices.finite_place_sum_bound (F.scaled_ball_mean_le_integral v).natAbs, F.padic_order_mul_log_prime v ℓ = F.CompatibleLieEmbedding v := by
  set n := (F.scaled_ball_mean_le_integral v).natAbs with hn
  have habs : |(F.scaled_ball_mean_le_integral v : ℝ)| = (n : ℝ) := by rw [hn, Nat.cast_natAbs, Int.cast_abs]
  unfold AdicLiftingConditions.IntegralNodeData.CompatibleLieEmbedding
  rw [habs, Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  symm
  calc ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p
      = ∑ p ∈ n.primeFactors.filter Nat.Prime, (n.factorization p : ℝ) * Real.log p := by
        rw [Finset.filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp]
    _ = ∑ p ∈ (n.primeFactors.subtype Nat.Prime).map (Function.Embedding.subtype _),
          (n.factorization p : ℝ) * Real.log p := by rw [Finset.subtype_map]
    _ = ∑ ℓ ∈ n.primeFactors.subtype Nat.Prime, (n.factorization ℓ : ℝ) * Real.log ℓ :=
        Finset.sum_map _ _ _
    _ = _ := Finset.sum_congr rfl fun ℓ _ => by
        unfold AdicLiftingConditions.IntegralNodeData.padic_order_mul_log_prime
        rw [Nat.factorization_def _ ℓ.2]
        rfl

theorem neighborhood_condition_transfer {k' : ℕ} {A : DenseRationalPlaceSystem} (D' : weighted_atlas_transform.Data_1 A.M k') (ℓ : Nat.Primes) (x : ZMod ℓ) (q : ℕ) :
    0 ≤ com_125.valuation_neighborhood_condition ℓ D'.exi_107 x q := by
  unfold com_125.valuation_neighborhood_condition
  exact MeasureTheory.integral_nonneg fun a => com_125.valuation_exponent_nonneg ℓ (D'.exi_107.deg a) x q

theorem exists_uniform_node_constant : ∃ C : ℝ, ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (k : ℕ) (F : AdicLiftingConditions.IntegralNodeData A k) (a H k' : ℕ)
    (D' : weighted_atlas_transform.Data_1 A.M k') (b : ℕ) (err derivation_eq_on_transcendence_basis : ℝ),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) → 2 ≤ k' → 1 ≤ b → b ∣ 2 * F.local_pair_relation →
    (∀ v, D'.uniform_polynomial_criterion (matrix_coordinate_pair (F.E.g v))) → 0 ≤ derivation_eq_on_transcendence_basis → 0 ≤ err →
    (∀ v, dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.exi_107.exi_113 (matrix_coordinate_pair (F.E.g v))) ≤ derivation_eq_on_transcendence_basis) →
    (∀ (ℓ : Nat.Primes) (q : ℕ), ∑ v : ZMod ℓ, com_125.valuation_neighborhood_condition ℓ D'.exi_107 v q ≤ err) →
    ∃ w : Fin k, d.D (F.E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a w))) ≤
      ∑ v, d.D (F.E.z v) + Real.log a * F.monodromy_comparison_condition +
        12 * F.local_pair_relation * k ^ 2 * Real.log (2 * H) * (2 * derivation_eq_on_transcendence_basis + b) +
        4 * F.local_pair_relation * k ^ 2 * Real.log (2 * H) * err / ((k' : ℝ) * b) +
        C * k * (2 * F.local_pair_relation : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
        C * k ^ 2 * (2 * F.local_pair_relation : ℕ) * Real.log (2 * a * H * k * (2 * F.local_pair_relation : ℕ)) := by
  obtain ⟨C, hC⟩ := AdicLiftingConditions.IntegralNodeData.polynomial_divisor_estimate
  refine ⟨C, ?_⟩
  intro A d k F a H k' D' b err derivation_eq_on_transcendence_basis ha hH ind_103 hu hk' hb h_mem_1178 hoff h_lt_573 hlo_101 hdist h_loc_11950
  have h_loc_21451 := hC A d k F a H k' D' b ha hH ind_103 hu hk' hb h_mem_1178 hoff
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by
    have := F.two_le
    exact_mod_cast (by omega : 0 < k)
  obtain ⟨w, -, hw⟩ := Finset.exists_le_of_sum_le (s := Finset.univ)
    (f := fun w => d.D (F.E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a w))))
    (g := fun _ => (1 / k : ℝ) * ∑ w, d.D (F.E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a w))))
    ⟨⟨0, by have := F.two_le; omega⟩, Finset.mem_univ _⟩
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        mul_one_div_cancel matrix_comparison_of_local_data.ne', one_mul])
  have hw' : d.D (F.E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a w))) ≤ (1 / k : ℝ) * ∑ w, d.D (F.E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a w))) := hw
  refine ⟨w, ?_⟩
  have hS := sum_lie_embedding_le_log_height F H hH ind_103
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hA : 6 * ((2 * F.local_pair_relation : ℕ) : ℝ) * ∑ v, F.CompatibleLieEmbedding v *
      (2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.exi_107.exi_113 (matrix_coordinate_pair (F.E.g v))) + b) ≤
      12 * F.local_pair_relation * k ^ 2 * Real.log (2 * H) * (2 * derivation_eq_on_transcendence_basis + b) := by
    have h1 : ∑ v, F.CompatibleLieEmbedding v *
        (2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.exi_107.exi_113 (matrix_coordinate_pair (F.E.g v))) + b) ≤
        (∑ v, F.CompatibleLieEmbedding v) * (2 * derivation_eq_on_transcendence_basis + b) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (by linarith [hdist v]) (node_value_nonneg F v)
    have h2 : (∑ v, F.CompatibleLieEmbedding v) * (2 * derivation_eq_on_transcendence_basis + b) ≤ (k ^ 2 * Real.log (2 * H)) * (2 * derivation_eq_on_transcendence_basis + b) :=
      mul_le_mul_of_nonneg_right hS (by linarith)
    have hR : (0 : ℝ) ≤ 6 * ((2 * F.local_pair_relation : ℕ) : ℝ) := by positivity
    calc _ ≤ 6 * ((2 * F.local_pair_relation : ℕ) : ℝ) * ((k ^ 2 * Real.log (2 * H)) * (2 * derivation_eq_on_transcendence_basis + b)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hR
      _ = _ := by push_cast; ring
  have hB : 2 * ((2 * F.local_pair_relation : ℕ) : ℝ) / ((k' : ℝ) * b) * ∑ v, ∑ ℓ ∈ IntegralMatrices.finite_place_sum_bound (F.scaled_ball_mean_le_integral v).natAbs,
      F.padic_order_mul_log_prime v ℓ * com_125.valuation_neighborhood_condition ℓ D'.exi_107 (F.node v : ZMod ℓ) b ≤
      4 * F.local_pair_relation * k ^ 2 * Real.log (2 * H) * err / ((k' : ℝ) * b) := by
    have h1 : ∀ v, ∑ ℓ ∈ IntegralMatrices.finite_place_sum_bound (F.scaled_ball_mean_le_integral v).natAbs,
        F.padic_order_mul_log_prime v ℓ * com_125.valuation_neighborhood_condition ℓ D'.exi_107 (F.node v : ZMod ℓ) b ≤ F.CompatibleLieEmbedding v * err := by
      intro v
      rw [← sum_prime_weights_eq_embedding F v, Finset.sum_mul]
      refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (local_prime_weight_nonneg F v ℓ)
      exact le_trans (Finset.single_le_sum (f := fun x => com_125.valuation_neighborhood_condition ℓ D'.exi_107 x b)
        (fun x _ => neighborhood_condition_transfer D' ℓ x b) (Finset.mem_univ (F.node v : ZMod ℓ))) (h_loc_11950 ℓ b)
    have h2 : ∑ v, ∑ ℓ ∈ IntegralMatrices.finite_place_sum_bound (F.scaled_ball_mean_le_integral v).natAbs,
        F.padic_order_mul_log_prime v ℓ * com_125.valuation_neighborhood_condition ℓ D'.exi_107 (F.node v : ZMod ℓ) b ≤ (k ^ 2 * Real.log (2 * H)) * err :=
      calc _ ≤ ∑ v, F.CompatibleLieEmbedding v * err := Finset.sum_le_sum fun v _ => h1 v
        _ = (∑ v, F.CompatibleLieEmbedding v) * err := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hS hlo_101
    have hc : (0 : ℝ) ≤ 2 * ((2 * F.local_pair_relation : ℕ) : ℝ) / ((k' : ℝ) * b) := by positivity
    calc _ ≤ 2 * ((2 * F.local_pair_relation : ℕ) : ℝ) / ((k' : ℝ) * b) * ((k ^ 2 * Real.log (2 * H)) * err) :=
          mul_le_mul_of_nonneg_left h2 hc
      _ = _ := by push_cast; ring
  linarith [h_loc_21451, hw', hA, hB]

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound
