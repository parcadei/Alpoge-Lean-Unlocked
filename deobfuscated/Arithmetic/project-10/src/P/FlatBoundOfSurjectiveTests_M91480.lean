module

public import P.FinitePolynomialSystemEstimate_M61676
import P.MemBoxOfWeightGap_M66599

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace Ari_102.number_field_zeta_condition.FiniteMeasureSpaces

section projective_valuation_matrix_condition
variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]

theorem measure_error_comp {p : Measure α} {q : Measure β} {r : Measure γ} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] {f : α → β} {g : β → γ} {ε ε' : ℝ}
    (h : valuation_bound_weighted_family (p.map f) q ≤ ε) (h' : valuation_bound_weighted_family (q.map g) r ≤ ε') : valuation_bound_weighted_family (p.map fun x => g (f x)) r ≤ ε + ε' := by
  have h₁ := weight_distance_map_le (p.map f) q g
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h₁
  exact (valuation_bound_triangle _ (q.map g) _).trans (add_le_add (h₁.trans h) h')

theorem uniform_on_map_injective {A : Set α} (hA : A.Finite) {f : α → β} (hf : Set.InjOn f A) :
    (uniformOn A).map f = uniformOn (f '' A) := by
  ext S hS
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, map_measureReal_apply (Measurable.of_discrete) hS, uniform_on_real_eq_div hA,
    uniform_on_real_eq_div (hA.image f), ← Set.image_inter_preimage, (hf.mono Set.inter_subset_left).ncard_image,
    hf.ncard_image]

variable [Countable α] [Countable β] [Countable γ]

omit [Countable γ] in
theorem weighted_bound_prod_left_le (p : Measure α) (p' : Measure γ) (q : Measure β) [IsProbabilityMeasure p]
    [IsProbabilityMeasure p'] [IsProbabilityMeasure q] (f : α → γ) :
    valuation_bound_weighted_family ((p.prod q).map (Prod.map f id)) (p'.prod q) ≤ valuation_bound_weighted_family (p.map f) p' := by
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
  simpa using measure_distance_prod_le (p.map f) p' q q

theorem weighted_bound_prod_right_le (p : Measure α) (q : Measure β) (q' : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure q'] (f : β → γ) :
    valuation_bound_weighted_family ((p.prod q).map (Prod.map id f)) (p.prod q') ≤ valuation_bound_weighted_family (q.map f) q' := by
  rw [← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id]
  simpa using measure_distance_prod_le p p (q.map f) q'

theorem prod_map_swap_last (p : Measure α) (q : Measure β) (r : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] :
    (p.prod (q.prod r)).map (fun v => ((v.1, v.2.2), v.2.1)) = (p.prod r).prod q := by
  refine Measure.ext_of_singleton fun c => ?_
  have e : (fun v : α × β × γ => ((v.1, v.2.2), v.2.1)) ⁻¹' {c} = {c.1.1} ×ˢ {c.2} ×ˢ {c.1.2} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Prod.ext_iff]
    tauto
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, e, ← Set.singleton_prod_singleton,
    ← Set.singleton_prod_singleton]
  simp only [Measure.prod_prod]
  ring
end projective_valuation_matrix_condition

theorem map_affine_mod_measure {Q a : ℤ} (hQ : 1 ≤ Q) (ha : IsCoprime Q a) (m : ℤ) :
    (integer_measure Q).map (fun r => (a * r + m) % Q) = integer_measure Q := by
  have h_ne_zero_368 : 0 < Q := hQ
  have hinj : Set.InjOn (fun r => (a * r + m) % Q) (Set.Ico 0 Q) := fun r hr s hs h => by
    have h₁ : Q ∣ a * (s - r) := by
      have := Int.ModEq.dvd h
      rwa [add_sub_add_right_eq_sub, ← mul_sub] at this
    have h₂ : r ≡ s [ZMOD Q] := Int.modEq_iff_dvd.2 (ha.dvd_of_dvd_mul_left h₁)
    rwa [Int.ModEq, Int.emod_eq_of_lt hr.1 hr.2, Int.emod_eq_of_lt hs.1 hs.2] at h₂
  have hmaps : Set.MapsTo (fun r => (a * r + m) % Q) (Set.Ico 0 Q) (Set.Ico 0 Q) := fun r _ =>
    ⟨Int.emod_nonneg _ h_ne_zero_368.ne', Int.emod_lt_of_pos _ h_ne_zero_368⟩
  rw [integer_measure, uniform_on_map_injective (Set.finite_Ico _ _) hinj,
    (((Set.finite_Ico _ _).injOn_iff_bijOn_of_mapsTo hmaps).1 hinj).image_eq]

theorem mod_reflection_discrepancy_le (p : Measure ℤ) [IsProbabilityMeasure p] {Q : ℤ} (hQ : 1 ≤ Q) (m : ℤ) :
    valuation_bound_weighted_family (p.map fun x => (m - x) % Q) (integer_measure Q) ≤ valuation_bound_weighted_family (p.map fun x => x % Q) (integer_measure Q) := by
  have := is_probability_measure_of_one_le hQ
  have h := measure_error_comp (p := p) (f := fun x => x % Q) le_rfl
    ((congrArg (valuation_bound_weighted_family · _) (map_affine_mod_measure hQ (a := -1) isCoprime_one_right.neg_right m)).trans (weighted_family_self _)).le
  rw [add_zero] at h
  convert h using 3
  funext x
  rw [neg_one_mul, neg_add_eq_sub, Int.sub_emod_emod]

theorem mod_shear_discrepancy_le (p q : Measure ℤ) [IsProbabilityMeasure p] [IsProbabilityMeasure q] {Q Q' : ℤ} (hQ : 1 ≤ Q)
    (hQ' : 1 ≤ Q') (g : ℤ → ℤ) :
    valuation_bound_weighted_family ((p.prod q).map fun v => (v.1 % Q, (g v.1 - v.2) % Q')) ((integer_measure Q).prod (integer_measure Q')) ≤
      valuation_bound_weighted_family (p.map fun x => x % Q) (integer_measure Q) + valuation_bound_weighted_family (q.map fun x => x % Q') (integer_measure Q') := by
  have := is_probability_measure_of_one_le hQ
  have := is_probability_measure_of_one_le hQ'
  have h₀ : valuation_bound_weighted_family ((p.prod q).map Prod.swap) (q.prod p) ≤ 0 := by rw [Measure.prod_swap, weighted_family_self]
  have h₁ := probability_comparison_bound q (integer_measure Q') p (fun v x => (g v - x) % Q') ∅ (measure_weight_nonneg_1 _ _)
    fun v _ => mod_reflection_discrepancy_le q hQ' (g v)
  have h₂ : valuation_bound_weighted_family (((integer_measure Q').prod p).map Prod.swap) (p.prod (integer_measure Q')) ≤ 0 := by rw [Measure.prod_swap, weighted_family_self]
  have h := measure_error_comp (measure_error_comp (measure_error_comp h₀ h₁) h₂) (weighted_bound_prod_left_le p (integer_measure Q) (integer_measure Q') fun x => x % Q)
  rw [measureReal_empty, zero_add, add_zero, add_zero, add_comm] at h
  exact h

private theorem abs_int_div_le_exp_add_one {y : ℝ} {a c : ℕ} (hc : 1 ≤ c) {v : ℤ} (wed_100 : |(v : ℝ)| ≤ Real.exp y) :
    |((a * v / c : ℤ) : ℝ)| ≤ a * Real.exp y / c + 1 := by
  have hc0 : (0 : ℤ) < c := by exact_mod_cast hc
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h₁ : (c : ℝ) * (a * v / c : ℤ) + (a * v % c : ℤ) = a * v := by exact_mod_cast Int.mul_ediv_add_emod (a * v) c
  have h₂ : (0 : ℝ) ≤ (a * v % c : ℤ) := by exact_mod_cast Int.emod_nonneg _ hc0.ne'
  have h₃ : ((a * v % c : ℤ) : ℝ) ≤ c := by exact_mod_cast (Int.emod_lt_of_pos _ hc0).le
  have h₄ : |(a : ℝ) * v| ≤ a * Real.exp y := by
    rw [abs_mul, Nat.abs_cast]
    gcongr
  obtain ⟨h₅, h₆⟩ := abs_le.1 h₄
  rw [div_add_one hc'.ne', le_div_iff₀ hc', ← abs_of_pos hc', ← abs_mul, abs_of_pos hc', abs_le]
  constructor <;> linarith

theorem affine_measure_comparison (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    valuation_bound_weighted_family (((exists_threshold_for_log_bound x).prod (exists_threshold_for_log_bound y)).map fun v => ((c : ℤ) * v.1 + a * v.2, v.2 / (c : ℤ)))
      ((exists_threshold_for_log_bound (x + Real.log c)).prod (exists_threshold_for_log_bound (y - Real.log c))) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have hc1 : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have := is_probability_measure_of_one_le hc1
  have h₁ := probability_comparison_bound (exists_threshold_for_log_bound x) (exists_threshold_for_log_bound x) (exists_threshold_for_log_bound y) (fun v t => t + a * v / (c : ℤ))
    {v | Real.exp y < |(v : ℝ)|} (ε := 2 * (a * Real.exp y / c + 1) / Real.exp x) (by positivity) fun v wed_100 =>
      (translation_distance_le_exp_ratio x _).trans (by gcongr; exact abs_int_div_le_exp_add_one hc (not_lt.1 wed_100))
  rw [measureReal_def, valuation_extension_hypothesis_4.tail_mass_eq_zero, ENNReal.toReal_zero, add_zero] at h₁
  have h₂ := (weighted_bound_prod_right_le (exists_threshold_for_log_bound x) (exists_threshold_for_log_bound y) (integer_pair_measure y c) _).trans (quotient_remainder_measure_bound y hc)
  have h₃ : valuation_bound_weighted_family (((exists_threshold_for_log_bound x).prod (integer_pair_measure y c)).map (Prod.map id (Prod.map id fun r => (a * r + 0) % (c : ℤ))))
      ((exists_threshold_for_log_bound x).prod (integer_pair_measure y c)) ≤ 0 := by
    refine (weighted_bound_prod_right_le _ _ _ _).trans ((weighted_bound_prod_right_le _ _ _ _).trans ?_)
    rw [map_affine_mod_measure hc1 (Nat.isCoprime_iff_coprime.2 hac.symm), weighted_family_self]
  have h₄ : valuation_bound_weighted_family (((exists_threshold_for_log_bound x).prod (integer_pair_measure y c)).map fun v => ((v.1, v.2.2), v.2.1))
      ((integer_pair_measure (x + Real.log c) c).prod (exists_threshold_for_log_bound (y - Real.log c))) ≤ 0 := by
    rw [prod_map_swap_last, integer_pair_measure, add_sub_cancel_right, weighted_family_self]
  have h₅ := (weighted_bound_prod_left_le _ _ (exists_threshold_for_log_bound (y - Real.log c)) _).trans (mapped_measure_error_le (x + Real.log c) hc)
  have h := measure_error_comp (measure_error_comp (measure_error_comp (measure_error_comp h₁ h₂) h₃) h₄) h₅
  rw [add_zero, add_zero] at h
  convert h using 3
  funext v
  have e := Int.mul_ediv_add_emod (a * v.2) c
  have e' : a * (v.2 % c) % (c : ℤ) = a * v.2 % c := (Int.mod_modEq v.2 c).mul_left a
  simp only [Prod.map, id, add_zero, e', Prod.mk.injEq, and_true]
  linarith

theorem exponential_threshold_estimate (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    valuation_bound_weighted_family (((exists_threshold_for_log_bound x).prod (exists_threshold_for_log_bound y)).map fun v => (c : ℤ) * v.1 + a * v.2) (exists_threshold_for_log_bound (x + Real.log c)) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have h₁ : valuation_bound_weighted_family (((exists_threshold_for_log_bound (x + Real.log c)).prod (exists_threshold_for_log_bound (y - Real.log c))).map Prod.fst)
      (exists_threshold_for_log_bound (x + Real.log c)) ≤ 0 := by rw [Measure.map_fst_prod, measure_univ, one_smul, weighted_family_self]
  simpa only [add_zero] using measure_error_comp (affine_measure_comparison x y hc hac) h₁

theorem residue_pair_measure_bound (x y : ℝ) {u : ℕ} (hu : 1 ≤ u) {Q Q' : ℤ} (hQ : 1 ≤ Q) (hQ' : 1 ≤ Q') :
    valuation_bound_weighted_family (((exists_threshold_for_log_bound x).prod (exists_threshold_for_log_bound y)).map fun v => ((u * v.1 + v.2) % Q, v.1 % Q')) ((integer_measure Q).prod (integer_measure Q')) ≤
      (2 * ((1 : ℕ) * Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 * u / Real.exp (x + Real.log u)) +
        (valuation_bound_weighted_family ((exists_threshold_for_log_bound (x + Real.log u)).map fun t => t % Q) (integer_measure Q) +
          valuation_bound_weighted_family ((exists_threshold_for_log_bound (y - Real.log u)).map fun t => t % Q') (integer_measure Q')) := by
  have := is_probability_measure_of_one_le hQ
  have := is_probability_measure_of_one_le hQ'
  have h := measure_error_comp (affine_measure_comparison x y hu (Nat.coprime_one_left u)) (mod_shear_discrepancy_le _ _ hQ hQ' fun t => t / (u : ℤ))
  convert h using 3
  funext v
  have hu0 : (u : ℤ) ≠ 0 := by omega
  simp only [Nat.cast_one, one_mul]
  rw [add_comm (u * v.1), Int.add_mul_ediv_left _ _ hu0, add_sub_cancel_left]

section PoleBoundData
variable {κ τ : Type} [Fintype κ] [Fintype τ]

def flat_bound_of_surjective_tests (c : (κ → ℤ × ℤ) × (τ → ℤ)) : κ ⊕ κ ⊕ τ → ℤ :=
  Sum.elim (fun k => (c.1 k).1) (Sum.elim (fun k => (c.1 k).2) c.2)

theorem prod_pi_measure_reindex (μ : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] :
    ((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      flat_bound_of_surjective_tests = Measure.pi μ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have e : flat_bound_of_surjective_tests ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun k => s (.inl k) ×ˢ s (.inr (.inl k))) ×ˢ Set.univ.pi fun β => s (.inr (.inr β)) := by
    ext c
    simp [flat_bound_of_surjective_tests, Sum.forall, forall_and, and_assoc]
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, e, Measure.prod_prod, Measure.pi_pi,
    Measure.pi_pi, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Measure.prod_prod, Finset.prod_mul_distrib, mul_assoc]

theorem product_measure_pushforward (μ ν : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] [∀ s, IsProbabilityMeasure (ν s)]
    (φ : κ → ℤ × ℤ → ℤ × ℤ) (ψ : τ → ℤ → ℤ) :
    valuation_bound_weighted_family ((Measure.pi μ).map fun v =>
             flat_bound_of_surjective_tests (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))) (Measure.pi ν) ≤
      ∑ k, valuation_bound_weighted_family (((μ (.inl k)).prod (μ (.inr (.inl k)))).map (φ k)) ((ν (.inl k)).prod (ν (.inr (.inl k)))) +
        ∑ β, valuation_bound_weighted_family ((μ (.inr (.inr β))).map (ψ β)) (ν (.inr (.inr β))) := by
  have h := weight_distance_map_le
    (((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      (Prod.map (fun p k => φ k (p k)) fun w β => ψ β (w β)))
    ((Measure.pi fun k => (ν (.inl k)).prod (ν (.inr (.inl k)))).prod (Measure.pi fun β => ν (.inr (.inr β)))) flat_bound_of_surjective_tests
  rw [prod_pi_measure_reindex, Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  rw [← prod_pi_measure_reindex μ, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  refine le_trans h ?_
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete,
    Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable,
    Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable]
  exact (measure_distance_prod_le _ _ _ _).trans (add_le_add (product_measure_bound_le_sum _ _) (product_measure_bound_le_sum _ _))
end PoleBoundData

end Ari_102.number_field_zeta_condition.FiniteMeasureSpaces
