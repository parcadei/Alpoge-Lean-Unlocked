module
public import P.SkolemBoundCondition_M00016

public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

theorem exists_number_field_recurrence_model (C : ℕ → ℕ → ℕ) (hCF : intermediate_field_height_condition_3) (h_ne_zero_976 : arithmetic_integrality_property_1)
    (hRS : field_generator_condition_3) (hC : uniform_polynomial_bound_condition_3 C) {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : IsSimpleRecurrence_1 k H a u) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K) (L : ℕ),
      (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧ Module.finrank ℚ K ≤ k.factorial ∧ 0 < L ∧
      L ≤ torsionBound_1 (Module.finrank ℚ K) ∧
      Real.log |(discr K : ℝ)| ≤ ((C k (Module.finrank ℚ K) * (1 + k * H) : ℕ) : ℝ) ∧
      ∀ r < L, ∃ (n : ℕ) (α e : Fin n → K), n ≤ k ∧ abc_tuple_condition α ∧
        (∀ s, e s ≠ 0) ∧ (∀ s, number_field_height (α s) ≤ positivity_search_bound k H (Module.finrank ℚ K)) ∧
        (∀ s, number_field_height (e s) ≤ positivity_search_bound k H (Module.finrank ℚ K)) ∧
        ∀ m, ((u (L * m + r) : ℤ) : ℂ) = exponential_power_sum (fun s => σ (e s)) (fun s => σ (α s)) m := by
  obtain ⟨K, h_loc_19442, iN, σ, τ, β, γ, exists_weighted_homogeneous_monic_relation, hτ, hinj, eva_108, hadj, h_le_8096, complex_function_pairing, h_loc_21541, hcf⟩ :=
    hCF k H a u hu
  obtain ⟨L, h_lt_325, h_ne_zero_1086, h_le_7039⟩ := h_ne_zero_976 K
  refine ⟨K, h_loc_19442, iN, σ, τ, L, hτ, exists_weighted_homogeneous_monic_relation, h_lt_325, h_ne_zero_1086, ?_, ?_⟩
  · refine (hC k (Module.finrank ℚ K) K rfl β hadj).trans ?_
    push_cast
    have h0 : (0 : ℝ) ≤ C k (Module.finrank ℚ K) := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (by linarith) h0
  · intro r hr
    obtain ⟨n, α, e, hnk, hnd, he, h_le_594, h_le_7546, local_valuation_transfer_of_variable_family⟩ :=
      hRS K k L H (recurrence_height_bound_1 k H) β γ hinj eva_108 h_lt_325 h_le_7039 h_le_8096 h_loc_21541 r hr
    refine ⟨n, α, e, hnk, hnd, he, fun s => ?_, fun s => ?_, fun m => ?_⟩
    · have hk : 1 ≤ k := by have := s.isLt; omega
      have hN : L * H ≤ positivity_search_bound k H (Module.finrank ℚ K) := by
        unfold positivity_search_bound
        calc L * H ≤ torsionBound_1 (Module.finrank ℚ K) * H := Nat.mul_le_mul_right _ h_ne_zero_1086
          _ ≤ recurrence_height_bound_1        k H + torsionBound_1 (Module.finrank ℚ K) * H + 1 := by omega
          _ ≤ k * (recurrence_height_bound_1   k H + torsionBound_1 (Module.finrank ℚ K) * H + 1) :=
            Nat.le_mul_of_pos_left _ hk
      refine (h_le_594 s).trans ?_
      exact_mod_cast hN
    · have hN : k * (recurrence_height_bound_1 k H + L * H + 1) ≤ positivity_search_bound k H (Module.finrank ℚ K) := by
        unfold positivity_search_bound
        exact Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_right H h_ne_zero_1086; omega)
      refine (h_le_7546 s).trans ?_
      exact_mod_cast hN
    · calc ((u (L * m + r) : ℤ) : ℂ) = σ ((u (L * m + r) : ℤ) : K) := (map_intCast σ _).symm
        _ = σ (∑ j, γ j * β j ^ (L * m + r)) := by rw [hcf]
        _ = σ (∑ s, e s * α s ^ m) := by rw [local_valuation_transfer_of_variable_family m]
        _ = exponential_power_sum (fun s => σ (e s)) (fun s => σ (α s)) m := by
          simp [exponential_power_sum, map_sum, map_mul, map_pow]

theorem embedding_tuple_injective {K : Type} [Field K] {n : ℕ} (σ : K →+* ℂ)
    {α : Fin n → K} (hα : abc_tuple_condition α) : Function.Injective fun s => σ (α s) := by
  intro i j hij
  have h : α i = α j := σ.injective hij
  by_contra eva_108
  exact hα.2 i j eva_108 1 one_pos (by rw [h, div_self (hα.1 j), one_pow])

theorem exists_max_embedding_norm {K : Type} [Field K] {n : ℕ} (σ : K →+* ℂ) (α : Fin n → K) (hn : 0 < n) :
    ∃ R : ℝ, (∃ s, ‖σ (α s)‖ = R) ∧ ∀ s, ‖σ (α s)‖ ≤ R := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s => ‖σ (α s)‖)
  exact ⟨_, ⟨s, hs.symm⟩, fun t => Finset.le_sup' (fun s => ‖σ (α s)‖) (Finset.mem_univ t)⟩

theorem positivity_threshold_of_bounds (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hCF : intermediate_field_height_condition_3) (h_ne_zero_976 : arithmetic_integrality_property_1) (hRS : field_generator_condition_3) (h_le_487 : real_moments_restrict_to_norm_shell)
    (hCS : extension_bound_spec_1 A) (h_loc_19003 : intermediate_field_dimension_condition) (hC : uniform_polynomial_bound_condition_3 C) :
    PositivityThresholdWith_1 (positivity_search_bound_1 A C) := by
  intro k H a u hu exi_115 m₀ hm₀
  obtain ⟨K, h_loc_19442, iN, σ, τ, L, hτ, exists_weighted_homogeneous_monic_relation, h_lt_325, h_ne_zero_1086, hD, h_mem_1036⟩ :=
    exists_number_field_recurrence_model C hCF h_ne_zero_976 hRS hC hu
  obtain ⟨h_arg_5418, h_loc_388⟩ := Filter.eventually_atTop.1 exi_115
  have hr : m₀ % L < L := Nat.mod_lt _ h_lt_325
  obtain ⟨n, α, e, hnk, hnd, he, h_le_594, h_le_7546, local_valuation_transfer_of_variable_family⟩ := h_mem_1036 (m₀ % L) hr
  have h_loc_20557 : L * (m₀ / L) + m₀ % L = m₀ := Nat.div_add_mod m₀ L
  have hW : ∀ m, (exponential_power_sum (fun s => σ (e s)) (fun s => σ (α s)) m).im = 0 := by
    intro m; rw [← local_valuation_transfer_of_variable_family m]; simp
  have h_loc_18822 : ∀ m, (exponential_power_sum (fun s => σ (e s)) (fun s => σ (α s)) m).re = u (L * m + m₀ % L) := by
    intro m; rw [← local_valuation_transfer_of_variable_family m]; simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h := h_loc_18822 (m₀ / L)
    simp only [exponential_power_sum, Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re] at h
    rw [← h_loc_20557]
    exact_mod_cast h.le
  obtain ⟨R, hR1, h_le_389⟩ := exists_max_embedding_norm σ α hn
  have h_lt_205 : 0 < R := by
    obtain ⟨s, hs⟩ := hR1
    rw [← hs, norm_pos_iff]
    exact (map_ne_zero σ).2 (hnd.1 s)
  have hV : ∀ m, (scaled_exponential_sum (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0 :=
    fun m => h_le_487 n _ _ (embedding_tuple_injective σ hnd) hW R m
  have h_loc_25190 := fun m hm =>
    hCS K σ τ hτ n (positivity_search_bound k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H))
      α e hnd he h_le_594 h_le_7546 hD hW R hR1 h_le_389 m hm
  have hq : skolem_iteration_bound A n (Module.finrank ℚ K) (positivity_search_bound k H (Module.finrank ℚ K))
      (C k (Module.finrank ℚ K) * (1 + k * H)) ≤ m₀ / L := by
    have h1 := Finset.le_sup (f := fun n => skolem_iteration_bound A n (Module.finrank ℚ K)
      (positivity_search_bound k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H)))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hnk))
    have h2 := Finset.le_sup (f := fun d => torsionBound_1 d * ((Finset.range (k + 1)).sup
      (fun n => skolem_iteration_bound A n d (positivity_search_bound k H d) (C k d * (1 + k * H))) + 1))
      (Finset.mem_range.2 (Nat.lt_succ_of_le exists_weighted_homogeneous_monic_relation))
    refine Nat.le_of_succ_le ((Nat.le_div_iff_mul_le h_lt_325).2 ?_)
    rw [mul_comm]
    exact (Nat.mul_le_mul h_ne_zero_1086 (Nat.succ_le_succ h1)).trans (h2.trans hm₀)
  by_contra hneg
  rw [not_le] at hneg
  have h_loc_12905 : (exponential_power_sum (fun s => σ (e s)) (fun s => σ (α s)) (m₀ / L)).re < 0 := by
    rw [h_loc_18822, h_loc_20557]; exact_mod_cast hneg
  have h_lt_693 : (scaled_exponential_sum (fun s => σ (e s)) (fun s => σ (α s)) R (m₀ / L)).re < 0 := by
    rcases (h_loc_25190 _ hq).2 with h | h
    · exact absurd h.1 (not_lt.2 h_loc_12905.le)
    · exact h.2
  obtain ⟨m', hm', h_arg_7860⟩ := h_loc_19003 n _ _ R h_lt_205 hV _ h_lt_693 (max (m₀ / L) h_arg_5418)
  have h_loc_19192 : (exponential_power_sum (fun s => σ (e s)) (fun s => σ (α s)) m').re < 0 := by
    rcases (h_loc_25190 m' (hq.trans ((le_max_left _ _).trans hm'))).2 with h | h
    · exact absurd h.2 (not_lt.2 h_arg_7860.le)
    · exact h.1
  rw [h_loc_18822] at h_loc_19192
  have h_loc_15676 : h_arg_5418 ≤ L * m' + m₀ % L := by
    have := (le_max_right _ _).trans hm'
    have := Nat.le_mul_of_pos_left m' h_lt_325
    omega
  have := h_loc_388 _ h_loc_15676
  have h' : (0 : ℝ) ≤ u (L * m' + m₀ % L) := by exact_mod_cast this
  linarith

theorem positivity_finite_of_bounds (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hCF : intermediate_field_height_condition_3) (h_ne_zero_976 : arithmetic_integrality_property_1) (hRS : field_generator_condition_3) (h_le_487 : real_moments_restrict_to_norm_shell)
    (hCS : extension_bound_spec_1 A) (h_loc_18551 : intermediate_extension_condition_5) (hC : uniform_polynomial_bound_condition_3 C) :
    PositivityFiniteWith_1 (combined_growth_bound A C) := by
  intro k H a u hu h_arg_9301 m₀
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨K, h_loc_19442, iN, σ, τ, L, hτ, exists_weighted_homogeneous_monic_relation, h_lt_325, h_ne_zero_1086, hD, h_mem_1036⟩ :=
    exists_number_field_recurrence_model C hCF h_ne_zero_976 hRS hC hu
  have hr : m₀ % L < L := Nat.mod_lt _ h_lt_325
  obtain ⟨n, α, e, hnk, hnd, he, h_le_594, h_le_7546, local_valuation_transfer_of_variable_family⟩ := h_mem_1036 (m₀ % L) hr
  have h_loc_20557 : L * (m₀ / L) + m₀ % L = m₀ := Nat.div_add_mod m₀ L
  have hW : ∀ m, (exponential_power_sum (fun s => σ (e s)) (fun s => σ (α s)) m).im = 0 := by
    intro m; rw [← local_valuation_transfer_of_variable_family m]; simp
  have h_loc_18822 : ∀ m, (exponential_power_sum (fun s => σ (e s)) (fun s => σ (α s)) m).re = u (L * m + m₀ % L) := by
    intro m; rw [← local_valuation_transfer_of_variable_family m]; simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h := h_loc_18822 (m₀ / L)
    simp only [exponential_power_sum, Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re] at h
    rw [h_loc_20557] at h
    have h' : (u m₀ : ℝ) < 0 := by exact_mod_cast hneg
    linarith
  obtain ⟨R, hR1, h_le_389⟩ := exists_max_embedding_norm σ α hn
  have hV : ∀ m, (scaled_exponential_sum (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0 :=
    fun m => h_le_487 n _ _ (embedding_tuple_injective σ hnd) hW R m
  have h_loc_25190 := fun m hm =>
    hCS K σ τ hτ n (positivity_search_bound k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H))
      α e hnd he h_le_594 h_le_7546 hD hW R hR1 h_le_389 m hm
  set T := skolem_iteration_bound A n (Module.finrank ℚ K) (positivity_search_bound k H (Module.finrank ℚ K))
      (C k (Module.finrank ℚ K) * (1 + k * H))
  set BoundedLatticePairs := dimension_degree_height_bound n (Module.finrank ℚ K) (positivity_search_bound k H (Module.finrank ℚ K))
  have hbound : L * (T + BoundedLatticePairs + 1) ≤ combined_growth_bound A C k H := by
    have h1 := Finset.le_sup (f := fun n => skolem_iteration_bound A n (Module.finrank ℚ K)
      (positivity_search_bound k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H)) +
        dimension_degree_height_bound n (Module.finrank ℚ K) (positivity_search_bound k H (Module.finrank ℚ K)))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hnk))
    have h2 := Finset.le_sup (f := fun d => torsionBound_1 d * ((Finset.range (k + 1)).sup
      (fun n => skolem_iteration_bound A n d (positivity_search_bound k H d) (C k d * (1 + k * H)) +
        dimension_degree_height_bound n d (positivity_search_bound k H d)) + 1))
      (Finset.mem_range.2 (Nat.lt_succ_of_le exists_weighted_homogeneous_monic_relation))
    exact (Nat.mul_le_mul h_ne_zero_1086 (Nat.succ_le_succ h1)).trans h2
  have h_loc_15676 : combined_growth_bound A C k H < m₀ :=
    not_le.1 fun hle => not_le.2 hneg (h_arg_9301 m₀ hle)
  have hq : T ≤ m₀ / L := by
    refine Nat.le_of_succ_le ((Nat.le_div_iff_mul_le h_lt_325).2 ?_)
    rw [mul_comm]
    exact (Nat.mul_le_mul_left L (by omega : T + 1 ≤ T + BoundedLatticePairs + 1)).trans (hbound.trans h_loc_15676.le)
  have h_loc_12905 : (exponential_power_sum (fun s => σ (e s)) (fun s => σ (α s)) (m₀ / L)).re < 0 := by
    rw [h_loc_18822, h_loc_20557]; exact_mod_cast hneg
  have h_lt_693 : (scaled_exponential_sum (fun s => σ (e s)) (fun s => σ (α s)) R (m₀ / L)).re < 0 := by
    rcases (h_loc_25190 _ hq).2 with h | h
    · exact absurd h.1 (not_lt.2 h_loc_12905.le)
    · exact h.2
  obtain ⟨m', h_le_2904, h_arg_4657, h_arg_7860⟩ :=
    h_loc_18551 K σ τ hτ n (positivity_search_bound k H (Module.finrank ℚ K)) α e R hnd.1 h_le_594 h_le_7546 hV ⟨_, h_lt_693⟩ T
  have h_loc_19192 : (exponential_power_sum (fun s => σ (e s)) (fun s => σ (α s)) m').re < 0 := by
    rcases (h_loc_25190 m' h_le_2904).2 with h | h
    · exact absurd h.2 (not_lt.2 h_arg_7860.le)
    · exact h.1
  rw [h_loc_18822] at h_loc_19192
  have h_loc_18716 : L * m' + m₀ % L ≤ combined_growth_bound A C k H := by
    have abv_100 : L * m' + m₀ % L < L * (T + BoundedLatticePairs + 1) := by
      have h7 : L * (m' + 1) ≤ L * (T + BoundedLatticePairs + 1) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at h7
      omega
    omega
  have := h_arg_9301 _ h_loc_18716
  have h' : (0 : ℝ) ≤ u (L * m' + m₀ % L) := by exact_mod_cast this
  linarith

theorem combine_number_field_bounds (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hCF : intermediate_field_height_condition_3) (h_ne_zero_976 : arithmetic_integrality_property_1) (hRS : field_generator_condition_3) (h_le_487 : real_moments_restrict_to_norm_shell)
    (h_loc_5358 : number_field_polynomial_bound_condition_2) (h_loc_23420 : num_105) (h_loc_9366 : field_extension_condition_5) (h_arg_13690 : tower_condition)
    (hTR : polynomial_root_bound_condition) (h_arg_3054 : extension_property_1) (h_loc_18551 : intermediate_extension_condition_5) :
    skolem_bound_condition A C := by
  intro hA hC
  have hCS := h_arg_13690 A h_loc_5358 h_le_487 h_loc_23420 h_loc_9366 hA
  exact ⟨positivity_threshold_of_bounds A C hCF h_ne_zero_976 hRS h_le_487 hCS (h_arg_3054 hTR) hC,
    positivity_finite_of_bounds A C hCF h_ne_zero_976 hRS h_le_487 hCS h_loc_18551 hC⟩

theorem finite_set_bound_of_intermediate_field (h_arg_9486 : field_generator_bound_condition) (h_ne_zero_976 : arithmetic_integrality_property_1)
    (h_arg_11186 : extension_degree_bound_condition) (h_loc_10339 : polynomial_height_property) (h_loc_7096 : field_polynomial_bound_condition_1) (h_loc_23420 : num_105)
    (h_loc_6248 : polynomial_bound_over_number_fields) (hKW : number_field_polynomial_condition_3) (h_arg_3292 : field_basis_bound_condition) (h_le_822 : laurent_minimum_critical_point_condition)
    (h_loc_22355 : intermediate_degree_condition_1) (h_le_2234 : generator_condition) (h_loc_20087 : extension_dimension_condition) (h_loc_8440 : nonzero_root_norm_lower_bound) :
    intermediate_extension_condition_5 :=
  h_arg_9486 h_ne_zero_976 (h_arg_11186 h_loc_10339 h_loc_7096 h_loc_23420) h_loc_6248 hKW (h_arg_3292 h_le_822 h_loc_22355 h_le_2234 h_loc_20087 h_loc_8440 h_loc_23420) h_loc_23420

theorem finite_set_bound_of_extension (hCF : intermediate_field_height_condition_3) (h_ne_zero_976 : arithmetic_integrality_property_1)
    (hRS : field_generator_condition_3) (h_le_487 : real_moments_restrict_to_norm_shell) (h_loc_5358 : number_field_polynomial_bound_condition_2) (h_loc_23420 : num_105)
    (h_loc_9366 : field_extension_condition_5) (h_arg_13690 : tower_condition) (hTR : polynomial_root_bound_condition) (h_arg_3054 : extension_property_1)
    (h_loc_18551 : intermediate_extension_condition_5) (h_loc_12429 : field_tower_condition_2) : skolem_condition := by
  rintro ⟨A, h_loc_13737, hA⟩ C h_loc_4856 hC
  obtain ⟨h1, h2⟩ := combine_number_field_bounds (fun n e d t => A (n, e, d, t)) (fun n d => C (n, d))
    hCF h_ne_zero_976 hRS h_le_487 h_loc_5358 h_loc_23420 h_loc_9366 h_arg_13690 hTR h_arg_3054 h_loc_18551 hA hC
  obtain ⟨c1, c2⟩ := h_loc_12429 A C h_loc_13737 h_loc_4856
  exact ⟨_, _, c1, c2, h1, h2⟩

end w_arith.Roth_1.Subspace_1
