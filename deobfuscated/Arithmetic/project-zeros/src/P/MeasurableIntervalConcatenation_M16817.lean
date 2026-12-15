module

public import P.CommuteOrBoundedCommonMultiple_M97925

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.local_sum_add_base_le_bound.FiniteExponentialSum

open ExtendedRiemannHypothesis_1 ExtendedRiemannHypothesis_1.DiscreteScaleBounds

private theorem measurable_interval_concatenation (P : RootEnumerationCertificate) (h η : ℝ) (j : ℕ) : Measurable (RootEnumerationCertificate.concatenate_intervals P h η j) := by
  unfold RootEnumerationCertificate.concatenate_intervals
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_from_top (f := fun z : ℤ => P j (z - 1))).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

private theorem refined_approximation_weight_le_one (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation g) h η j μ ≤ 1 := by
  unfold RootEnumerationCertificate.concatenate_intervals RootEnumerationCertificate.exists_refined_invariant_approximation
  split_ifs <;> simp

private theorem integrable_on_positive_ray_1 {φ : ℝ → ℝ≥0} (hφ : Measurable φ) {C : ℝ≥0} (hC : ∀ μ, φ μ ≤ C)
    (a b : ℝ) : MeasureTheory.IntegrableOn (fun μ => (φ μ : ℝ)) (Set.Ioc a b) := by
  refine MeasureTheory.Integrable.mono' (g := fun _ => (C : ℝ))
    (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (measurable_coe_nnreal_real.comp hφ).aestronglyMeasurable (MeasureTheory.ae_of_all _ fun μ => ?_)
  rw [Real.norm_eq_abs, NNReal.abs_eq]
  exact_mod_cast hC μ

private theorem measurable_slice {D : ℕ} {Θ : ℝ} {a : ℕ → ℝ → ℝ≥0} {j : ℕ} (ha : Measurable (a j)) (α : ℕ) :
    Measurable (slice D Θ a α j) := by
  show Measurable fun μ => min 1 (Real.toNNReal ((D : ℝ) * a j μ / Θ - α))
  exact measurable_const.min
    (((measurable_const.mul (measurable_coe_nnreal_real.comp ha)).div_const Θ).sub_const _).real_toNNReal

private theorem slice_le_one {D : ℕ} {Θ : ℝ} (a : ℕ → ℝ → ℝ≥0) (α j : ℕ) (μ : ℝ) : slice D Θ a α j μ ≤ 1 :=
  min_le_left _ _

private theorem indexed_sign_order_apply {N n M : ℕ} (f : Fin N → ℤ → ℕ) (η : ℝ) (r : ℕ) (β : Fin N × Fin n × Fin M)
    (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    indexed_sign_order (n := n) f 1 η r 1 β i j μ = (∑ k' : Fin n, coordinate_weight_family f 1 η (β.1, k', β.2.2) j μ) +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * 1)) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i).toNNReal * coordinate_weight_family f 1 η β j μ := by
  simp only [indexed_sign_order, sign_order_of_profiles, local_weight_1, coordinate_weight_family, Finset.sum_apply]

private theorem measurable_indexed_sign_order {N n M : ℕ} (f : Fin N → ℤ → ℕ) (η : ℝ) (r : ℕ) (β : Fin N × Fin n × Fin M)
    (i : Fin (r + 1)) (j : ℕ) : Measurable (indexed_sign_order (n := n) f 1 η r 1 β i j) := by
  rw [show indexed_sign_order (n := n) f 1 η r 1 β i j = fun μ => (∑ k' : Fin n, coordinate_weight_family f 1 η (β.1, k', β.2.2) j μ) +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * 1)) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i).toNNReal * coordinate_weight_family f 1 η β j μ from
    funext (indexed_sign_order_apply f η r β i j)]
  refine (Finset.measurable_sum _ fun k' _ => measurable_interval_concatenation _ _ _ _).add
    (Measurable.mul ?_ (measurable_interval_concatenation _ _ _ _))
  exact (measurable_const.add ((measurable_const.sub ((measurable_id.const_mul 2).div_const _)).mul_const
    _)).real_toNNReal

private theorem exp_le_three_halves {β₀ : ℝ} (h_loc_4690 : β₀ ≤ 1 / 100) : Real.exp β₀ ≤ 3 / 2 := by
  have h1 : (1 : ℝ) / 3 ≤ Real.log (3 / 2) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    norm_num at this ⊢
    linarith
  calc Real.exp β₀ ≤ Real.exp (Real.log (3 / 2)) := Real.exp_le_exp.mpr (by linarith)
    _ = 3 / 2 := Real.exp_log (by norm_num)

private theorem coordinate_weight_support_2 {N n M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η : ℝ} (h_mem_156 : ∀ t, integer_count_condition β₀ η n (f t))
    (hη : 0 < η) (β : Fin N × Fin n × Fin M) (j : ℕ) (μ : ℝ) (h0 : coordinate_weight_family f 1 η β j μ ≠ 0) :
    0 < μ ∧ Real.log μ ≤ β₀ := by
  unfold coordinate_weight_family RootEnumerationCertificate.concatenate_intervals at h0
  by_cases hμ : 0 < μ
  · rw [if_pos hμ] at h0
    refine ⟨hμ, ?_⟩
    unfold RootEnumerationCertificate.exists_refined_invariant_approximation at h0
    by_cases hj : j < f β.1 (⌈Real.log (μ / 1) / η⌉ - 1) - β.2.1
    · have eva_108 : f β.1 (⌈Real.log (μ / 1) / η⌉ - 1) ≠ 0 := by omega
      have h2 := ((h_mem_156 β.1).2 _ eva_108).2
      have h3 : Real.log (μ / 1) / η ≤ ⌈Real.log (μ / 1) / η⌉ :=   Int.le_ceil _
      rw [div_one] at h2 h3
      rw [div_le_iff₀ hη] at h3
      push_cast at h2
      linarith
    · rw [if_neg hj] at h0
      exact absurd rfl h0
  · rw [if_neg hμ] at h0
    exact absurd rfl h0

private theorem indexed_sign_order_bound_1 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (η : ℝ) (β : Fin N × Fin n × Fin M)
    (i : Fin (commute_or_bounded_common_multiple n + 1)) (j : ℕ) {μ : ℝ} (hμ1 : 1 < μ) (h_le_8774 : μ ≤ 3 / 2) :
    (indexed_sign_order (n := n) f 1 η (commute_or_bounded_common_multiple n) 1 β i j μ : ℝ) ≤ 51 * n := by
  rw [indexed_sign_order_apply, NNReal.coe_add, NNReal.coe_sum, NNReal.coe_mul, Real.coe_toNNReal']
  have h1 : ∑ k' : Fin n, (coordinate_weight_family f 1 η (β.1, k', β.2.2) j μ : ℝ) ≤ n := by
    calc _ ≤ ∑ h_arg_11156 : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun k' _ => by exact_mod_cast refined_approximation_weight_le_one _ _ _ _ _
      _ = n := by simp
  have h2 : (coordinate_weight_family f 1 η β j μ : ℝ) ≤ 1 := by exact_mod_cast refined_approximation_weight_le_one _ _ _ _ _
  have h3 : 0 ≤ (coordinate_weight_family f 1 η β j μ : ℝ) := NNReal.coe_nonneg _
  have hρ : PrimeMeasureTheory.lie_representation_of_adjoint_generation (commute_or_bounded_common_multiple n) i ≤ (commute_or_bounded_common_multiple n : ℝ) / 2 := by
    unfold PrimeMeasureTheory.lie_representation_of_adjoint_generation
    have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have e : 2 * μ / (3 * 1) = 2 / 3 * μ := by ring
  rw [e]
  have exc_101 : 0 ≤ 1 - 2 / 3 * μ := by linarith
  have mem_base_of_mem_dvr_localizations : 1 - 2 / 3 * μ ≤ 1 := by linarith
  have hr0 : (0 : ℝ) ≤ (commute_or_bounded_common_multiple n : ℝ) / 2 := by positivity
  have hc : max ((commute_or_bounded_common_multiple n : ℝ) / 2 + (1 - 2 / 3 * μ) * PrimeMeasureTheory.lie_representation_of_adjoint_generation (commute_or_bounded_common_multiple n) i) 0 ≤ commute_or_bounded_common_multiple n := by
    refine max_le ?_ (Nat.cast_nonneg _)
    have h4 : (1 - 2 / 3 * μ) * PrimeMeasureTheory.lie_representation_of_adjoint_generation (commute_or_bounded_common_multiple n) i ≤ (1 - 2 / 3 * μ) * ((commute_or_bounded_common_multiple n : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hρ exc_101
    nlinarith
  have h_loc_5812 : (commute_or_bounded_common_multiple n : ℝ) = 50 * n := by unfold commute_or_bounded_common_multiple; push_cast; ring
  have h5 := mul_le_mul hc h2 h3 (Nat.cast_nonneg _)
  linarith

theorem sum_indexed_slices {N n M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η : ℝ} (h_mem_156 : ∀ t, integer_count_condition β₀ η n (f t))
    (hn : 1 ≤ n) (h_loc_4690 : β₀ ≤ 1 / 100) (hη : 0 < η) (D : ℕ) (β : Fin N × Fin n × Fin M) (j : ℕ) :
    ∑ i : Fin (commute_or_bounded_common_multiple n + 1), ∑ α ∈ Finset.range D,
        ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (slice D (64 * n) (indexed_sign_order (n := n) f 1 η (commute_or_bounded_common_multiple n) 1 β i) α j μ : ℝ) / 1 =
      D / (64 * n) * ((∑ i : Fin (commute_or_bounded_common_multiple n + 1), ((commute_or_bounded_common_multiple n - i : ℕ) : ℝ)) *
          (∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (coordinate_weight_family f 1 η β j μ : ℝ) / 1) +
        (commute_or_bounded_common_multiple n + 1) * ∑ k' : Fin n, ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (coordinate_weight_family f 1 η (β.1, k', β.2.2) j μ : ℝ) / 1) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have form_nonneg_of_mem : (0 : ℝ) < 64 * n := by linarith
  have hint : ∀ a : ℕ → ℝ → ℝ≥0, Measurable (a j) → (∀ μ, a j μ ≤ 1) →
      MeasureTheory.IntegrableOn (fun μ => (a j μ : ℝ) / 1) (Set.Ioc 1 (1 * Real.exp β₀)) := by
    intro a ha hb
    simp only [div_one]
    exact integrable_on_positive_ray_1 ha hb _ _
  have h_loc_14671 : ∀ β' : Fin N × Fin n × Fin M,
      MeasureTheory.IntegrableOn (fun μ => (coordinate_weight_family f 1 η β' j μ : ℝ) / 1) (Set.Ioc 1 (1 * Real.exp β₀)) :=
    fun β' => hint _ (measurable_interval_concatenation _ _ _ _) fun μ => refined_approximation_weight_le_one _ _ _ _ _
  have h_mem_2399 : ∀ (i : Fin (commute_or_bounded_common_multiple n + 1)) (α : ℕ), MeasureTheory.IntegrableOn
      (fun μ => (slice D (64 * n) (indexed_sign_order (n := n) f 1 η (commute_or_bounded_common_multiple n) 1 β i) α j μ : ℝ) / 1)
      (Set.Ioc 1 (1 * Real.exp β₀)) :=
    fun i α => hint _ (measurable_slice (measurable_indexed_sign_order f η _ β i j) α) fun μ => slice_le_one _ _ _ _
  have hsupp : ∀ j' μ, coordinate_weight_family f 1 η β j' μ ≠ 0 → μ ≤ 3 * 1 := by
    intro j' μ h0
    obtain ⟨-, h1⟩ := coordinate_weight_support_2 f h_mem_156 hη β j' μ h0
    have := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (coordinate_weight_support_2 f h_mem_156 hη β j' μ h0).1] at this
    linarith [exp_le_three_halves h_loc_4690]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : Set.EqOn
      (fun μ => ∑ i : Fin (commute_or_bounded_common_multiple n + 1), ∑ α ∈ Finset.range D,
        (slice D (64 * n) (indexed_sign_order (n := n) f 1 η (commute_or_bounded_common_multiple n) 1 β i) α j μ : ℝ) / 1)
      (fun μ => D / (64 * n) * ((∑ i : Fin (commute_or_bounded_common_multiple n + 1), ((commute_or_bounded_common_multiple n - i : ℕ) : ℝ)) * ((coordinate_weight_family f 1 η β j μ : ℝ) / 1) +
        (commute_or_bounded_common_multiple n + 1) * ∑ k' : Fin n, (coordinate_weight_family f 1 η (β.1, k', β.2.2) j μ : ℝ) / 1)) (Set.Ioc 1 (1 * Real.exp β₀)) := by
    intro μ hμ
    have hμ1 : 1 < μ := hμ.1
    have h_le_8774 : μ ≤ 3 / 2 := hμ.2.trans (by rw [one_mul]; exact exp_le_three_halves h_loc_4690)
    simp only [div_one]
    have hK : ∀ i : Fin (commute_or_bounded_common_multiple n + 1), (indexed_sign_order (n := n) f 1 η (commute_or_bounded_common_multiple n) 1 β i j μ : ℝ) ≤ 64 * n := fun i =>
      (indexed_sign_order_bound_1 f η β i j hμ1 h_le_8774).trans (by linarith)
    rw [Finset.sum_congr rfl fun i _ => sum_slice_eq form_nonneg_of_mem _ j μ (hK i), ← Finset.sum_div,
      ← Finset.mul_sum]
    have hsum : (∑ i : Fin (commute_or_bounded_common_multiple n + 1), (indexed_sign_order (n := n) f 1 η (commute_or_bounded_common_multiple n) 1 β i j μ : ℝ)) =
        (∑ i : Fin (commute_or_bounded_common_multiple n + 1), ((commute_or_bounded_common_multiple n - i : ℕ) : ℝ)) * (coordinate_weight_family f 1 η β j μ : ℝ) +
          (commute_or_bounded_common_multiple n + 1) * ∑ k' : Fin n, (coordinate_weight_family f 1 η (β.1, k', β.2.2) j μ : ℝ) := by
      rw [← NNReal.coe_sum, sum_indexed_sign_order f (commute_or_bounded_common_multiple n) one_pos β hsupp j μ, NNReal.coe_sum]
      simp only [local_section_transform_1, sign_order_of_bounds, local_weight_1, Finset.sum_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
        NNReal.coe_sum]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      simp only [coordinate_weight_family]
      push_cast
      ring
    rw [hsum]
    ring
  have e1 : ∑ i : Fin (commute_or_bounded_common_multiple n + 1), ∑ α ∈ Finset.range D,
        ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (slice D (64 * n) (indexed_sign_order (n := n) f 1 η (commute_or_bounded_common_multiple n) 1 β i) α j μ : ℝ) / 1 =
      ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), ∑ i : Fin (commute_or_bounded_common_multiple n + 1), ∑ α ∈ Finset.range D,
        (slice D (64 * n) (indexed_sign_order (n := n) f 1 η (commute_or_bounded_common_multiple n) 1 β i) α j μ : ℝ) / 1 := by
    rw [MeasureTheory.integral_finset_sum _ fun i _ =>
      MeasureTheory.integrable_finset_sum _ fun α _ => h_mem_2399 i α]
    exact Finset.sum_congr rfl fun i _ => (MeasureTheory.integral_finset_sum _ fun α _ => h_mem_2399 i α).symm
  rw [e1, MeasureTheory.setIntegral_congr_fun measurableSet_Ioc exists_ad_nilpotent_eigenvector_of_row_pairings]
  clear e1 exists_ad_nilpotent_eigenvector_of_row_pairings h_mem_2399 hint hsupp
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add ((h_loc_14671 β).const_mul _)
      ((MeasureTheory.integrable_finset_sum _ fun k' _ => h_loc_14671 _).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finset_sum _ fun k' _ => h_loc_14671 _]

theorem sum_rotate_three {ι : Type} (s : Finset ι) (t u : Finset ℕ) (F : ι → ℕ → ℕ → ℝ) :
    ∑ i ∈ s, ∑ α ∈ t, ∑ j ∈ u, F i α j = ∑ j ∈ u, ∑ i ∈ s, ∑ α ∈ t, F i α j :=
  calc ∑ i ∈ s, ∑ α ∈ t, ∑ j ∈ u, F i α j = ∑ i ∈ s, ∑ j ∈ u, ∑ α ∈ t, F i α j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j ∈ u, ∑ i ∈ s, ∑ α ∈ t, F i α j := Finset.sum_comm

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.local_sum_add_base_le_bound.FiniteExponentialSum
