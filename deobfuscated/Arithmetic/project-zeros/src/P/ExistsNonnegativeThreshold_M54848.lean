module

public import P.FixedPairPhaseEstimate_M53358
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M47837
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.reindexed_weighted_element

open Ari_102 Ari_102.weighted_atlas_transform

theorem exists_nonnegative_threshold {A : DenseRationalPlaceSystem} (c : FixedPairDecomposition A.M) {κ : ℝ} (hκ : 0 < κ) {b : ℕ} (hb : 1 ≤ b) (local_pair_relation : ℕ)
    {k : ℕ} (node : Fin k → ℤ) (w : Fin k → Nat.Primes → ℝ) (hw : ∀ v ℓ, 0 ≤ w v ℓ)
    (s : Fin k → Finset Nat.Primes) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < b ∧
      ∑ v, ∑ ℓ ∈ s v, w v ℓ * ∑ i ∈ pair_prime_index_set local_pair_relation b, com_125.valuation_pow_degree_le_of_total_degree_le ℓ (satisfying_model_sequence c κ local_pair_relation θ i) (node v : ZMod ℓ) b ≤
        (∑ v, ∑ ℓ ∈ s v, w v ℓ * com_125.valuation_neighborhood_condition ℓ c (node v : ZMod ℓ) b) / (κ * b) := by
  classical
  have h_loc_8506 : κ ≠ 0 := hκ.ne'
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) < b := by exact_mod_cast hb
  have hfi : ∀ (v : Fin k) (ℓ : Nat.Primes),
      MeasureTheory.Integrable fun a => com_125.valuation_pow_degree_le_of_total_degree_le ℓ (c.step a) (node v : ZMod ℓ) b :=
    fun v ℓ => com_125.integrable_step_valuation ℓ c _ b
  have eq_zero_of_rat_mul_integral : ∀ (v : Fin k) (ℓ : Nat.Primes) (a : ℝ), 0 ≤ com_125.valuation_pow_degree_le_of_total_degree_le ℓ (c.step a) (node v : ZMod ℓ) b :=
    fun v ℓ a => com_125.valuation_exponent_nonneg ℓ (c.deg a) _ b
  have hcomp : ∀ (v : Fin k) (ℓ : Nat.Primes) (i : ℕ), MeasureTheory.Integrable
      (fun θ : ℝ => com_125.valuation_pow_degree_le_of_total_degree_le ℓ (c.step (κ * ((i : ℝ) - local_pair_relation - θ))) (node v : ZMod ℓ) b) := by
    intro v ℓ i
    have h1 := (hfi v ℓ).comp_add_left (κ * ((i : ℝ) - local_pair_relation))
    have h2 := h1.comp_mul_left' (R := -κ) (neg_ne_zero.2 h_loc_8506)
    refine h2.congr (Filter.Eventually.of_forall fun θ => ?_)
    show com_125.valuation_pow_degree_le_of_total_degree_le ℓ (c.step _) _ b = com_125.valuation_pow_degree_le_of_total_degree_le ℓ (c.step _) _ b
    congr 2
    ring
  have hA : ∀ (v : Fin k) (ℓ : Nat.Primes) (i : ℕ),
      ∫ θ in Set.Ico (0 : ℝ) b, com_125.valuation_pow_degree_le_of_total_degree_le ℓ (c.step (κ * ((i : ℝ) - local_pair_relation - θ))) (node v : ZMod ℓ) b =
        κ⁻¹ * ∫ a in Set.Ioc (κ * ((i : ℝ) - local_pair_relation) - κ * b) (κ * ((i : ℝ) - local_pair_relation)),
          com_125.valuation_pow_degree_le_of_total_degree_le ℓ (c.step a) (node v : ZMod ℓ) b := by
    intro v ℓ i
    rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le analytic_polynomial_condition_of_special_linear.le]
    have e : (fun θ : ℝ => com_125.valuation_pow_degree_le_of_total_degree_le ℓ (c.step (κ * ((i : ℝ) - local_pair_relation - θ))) (node v : ZMod ℓ) b) =
        fun x => (fun a => com_125.valuation_pow_degree_le_of_total_degree_le ℓ (c.step a) (node v : ZMod ℓ) b) (κ * ((i : ℝ) - local_pair_relation) - κ * x) := by
      funext θ
      show com_125.valuation_pow_degree_le_of_total_degree_le ℓ (c.step _) _ b = com_125.valuation_pow_degree_le_of_total_degree_le ℓ (c.step _) _ b
      congr 2
      ring
    have hc := intervalIntegral.integral_comp_sub_mul
      (f := fun a => com_125.valuation_pow_degree_le_of_total_degree_le ℓ (c.step a) (node v : ZMod ℓ) b) (a := 0) (b := (b : ℝ)) h_loc_8506 (κ * ((i : ℝ) - local_pair_relation))
    rw [e, hc, mul_zero, sub_zero, intervalIntegral.integral_of_le (by nlinarith), smul_eq_mul]
  have hB : ∀ (v : Fin k) (ℓ : Nat.Primes),
      ∑ i ∈ pair_prime_index_set local_pair_relation b, ∫ a in Set.Ioc (κ * ((i : ℝ) - local_pair_relation) - κ * b) (κ * ((i : ℝ) - local_pair_relation)),
          com_125.valuation_pow_degree_le_of_total_degree_le ℓ (c.step a) (node v : ZMod ℓ) b ≤ com_125.valuation_neighborhood_condition ℓ c (node v : ZMod ℓ) b := by
    intro v ℓ
    have hmem : ∀ i ∈ pair_prime_index_set local_pair_relation b, ∃ t : ℕ, i = t * b := fun i hi => by
      unfold pair_prime_index_set at hi
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hi
      exact ⟨t, rfl⟩
    rw [← MeasureTheory.integral_biUnion_finset (pair_prime_index_set local_pair_relation b) (fun i _ => measurableSet_Ioc) ?_
      (fun i _ => (hfi v ℓ).integrableOn)]
    · exact MeasureTheory.setIntegral_le_integral (hfi v ℓ) (Filter.Eventually.of_forall (eq_zero_of_rat_mul_integral v ℓ))
    · intro i hi j hj hij
      obtain ⟨t1, rfl⟩ := hmem i (Finset.mem_coe.1 hi)
      obtain ⟨t2, rfl⟩ := hmem j (Finset.mem_coe.1 hj)
      have ht : t1 ≠ t2 := fun h => hij (by rw [h])
      show Disjoint (Set.Ioc _ _) (Set.Ioc _ _)
      rw [Set.Ioc_disjoint_Ioc]
      rcases Nat.lt_or_gt_of_ne ht with h | h
      · have h' : ((t1 * b : ℕ) : ℝ) + b ≤ ((t2 * b : ℕ) : ℝ) := by
          have : t1 * b + b ≤ t2 * b := by nlinarith
          exact_mod_cast this
        refine min_le_of_left_le (le_max_of_le_right ?_)
        have := mul_le_mul_of_nonneg_left (show ((t1 * b : ℕ) : ℝ) - local_pair_relation ≤ ((t2 * b : ℕ) : ℝ) - local_pair_relation - b by linarith) hκ.le
        linarith
      · have h' : ((t2 * b : ℕ) : ℝ) + b ≤ ((t1 * b : ℕ) : ℝ) := by
          have : t2 * b + b ≤ t1 * b := by nlinarith
          exact_mod_cast this
        refine min_le_of_right_le (le_max_of_le_left ?_)
        have := mul_le_mul_of_nonneg_left (show ((t2 * b : ℕ) : ℝ) - local_pair_relation ≤ ((t1 * b : ℕ) : ℝ) - local_pair_relation - b by linarith) hκ.le
        linarith
  have h_ne_zero_631 : MeasureTheory.Integrable fun θ : ℝ => ∑ v, ∑ ℓ ∈ s v, w v ℓ *
      ∑ i ∈ pair_prime_index_set local_pair_relation b, com_125.valuation_pow_degree_le_of_total_degree_le ℓ (c.step (κ * ((i : ℝ) - local_pair_relation - θ))) (node v : ZMod ℓ) b :=
    MeasureTheory.integrable_finset_sum _ fun v _ => MeasureTheory.integrable_finset_sum _ fun ℓ _ =>
      (MeasureTheory.integrable_finset_sum _ fun i _ => hcomp v ℓ i).const_mul (w v ℓ)
  have hint : ∫ θ in Set.Ico (0 : ℝ) b, (∑ v, ∑ ℓ ∈ s v, w v ℓ *
      ∑ i ∈ pair_prime_index_set local_pair_relation b, com_125.valuation_pow_degree_le_of_total_degree_le ℓ (c.step (κ * ((i : ℝ) - local_pair_relation - θ))) (node v : ZMod ℓ) b) ≤
      κ⁻¹ * ∑ v, ∑ ℓ ∈ s v, w v ℓ * com_125.valuation_neighborhood_condition ℓ c (node v : ZMod ℓ) b := by
    rw [MeasureTheory.integral_finset_sum _ fun v _ => (MeasureTheory.integrable_finset_sum _ fun ℓ _ =>
      (MeasureTheory.integrable_finset_sum _ fun i _ => hcomp v ℓ i).const_mul (w v ℓ)).integrableOn]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [MeasureTheory.integral_finset_sum _ fun ℓ _ =>
      ((MeasureTheory.integrable_finset_sum _ fun i _ => hcomp v ℓ i).const_mul (w v ℓ)).integrableOn]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finset_sum _ fun i _ => (hcomp v ℓ i).integrableOn]
    simp_rw [hA v ℓ]
    rw [← Finset.mul_sum]
    have h1 := hB v ℓ
    have hw0 := hw v ℓ
    have h_le_1973 : 0 ≤ κ⁻¹ := inv_nonneg.2 hκ.le
    calc w v ℓ * (κ⁻¹ * ∑ i ∈ pair_prime_index_set local_pair_relation b, ∫ a in Set.Ioc (κ * ((i : ℝ) - local_pair_relation) - κ * b) (κ * ((i : ℝ) - local_pair_relation)),
          com_125.valuation_pow_degree_le_of_total_degree_le ℓ (c.step a) (node v : ZMod ℓ) b)
        ≤ w v ℓ * (κ⁻¹ * com_125.valuation_neighborhood_condition ℓ c (node v : ZMod ℓ) b) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h_le_1973) hw0
      _ = κ⁻¹ * (w v ℓ * com_125.valuation_neighborhood_condition ℓ c (node v : ZMod ℓ) b) := by ring
  have hμ : MeasureTheory.volume (Set.Ico (0 : ℝ) b) ≠ 0 := by
    rw [Real.volume_Ico]
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hμ₁ : MeasureTheory.volume (Set.Ico (0 : ℝ) b) ≠ ⊤ := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  obtain ⟨θ, hθs, hθ⟩ := MeasureTheory.exists_le_setAverage hμ hμ₁ h_ne_zero_631.integrableOn
  refine ⟨θ, hθs.1, hθs.2, ?_⟩
  rw [MeasureTheory.setAverage_eq, Real.volume_real_Ico_of_le analytic_polynomial_condition_of_special_linear.le, sub_zero, smul_eq_mul] at hθ
  have pri_105 : 0 ≤ (b : ℝ)⁻¹ := inv_nonneg.2 analytic_polynomial_condition_of_special_linear.le
  have h2 := mul_le_mul_of_nonneg_left hint pri_105
  have e : (b : ℝ)⁻¹ * (κ⁻¹ * ∑ v, ∑ ℓ ∈ s v, w v ℓ * com_125.valuation_neighborhood_condition ℓ c (node v : ZMod ℓ) b) =
      (∑ v, ∑ ℓ ∈ s v, w v ℓ * com_125.valuation_neighborhood_condition ℓ c (node v : ZMod ℓ) b) / (κ * b) := by
    field_simp
  show (∑ v, ∑ ℓ ∈ s v, w v ℓ *
      ∑ i ∈ pair_prime_index_set local_pair_relation b, com_125.valuation_pow_degree_le_of_total_degree_le ℓ (c.step (κ * ((i : ℝ) - local_pair_relation - θ))) (node v : ZMod ℓ) b) ≤ _
  linarith

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.reindexed_weighted_element
