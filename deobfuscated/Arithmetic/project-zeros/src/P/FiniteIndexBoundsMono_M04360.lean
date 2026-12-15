module
public import P.SumEqZeroOfMomentsEqZero_M24467
public import P.DomainWeightFiberBound_M34272

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteMeasureBounds_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.SignedPairingIdentities

theorem finite_index_bounds_mono {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {y : Inv_100 w Γ} {r r' o o' : ℝ}
    (h : FiniteIndexData.wit_102 y r o) (hr : r ≤ r') (ho : o ≤ o') : FiniteIndexData.wit_102 y r' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, filtration_level_condition.mono hu hr, hd.trans ho⟩

theorem witt_complexity_weighted_product {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {F : ∀ α, Inv_100 w (Γ α)} {r o : ℝ} (h : ∀ α, FiniteIndexData.wit_102 (F α) r o) :
    FiniteIndexData.wit_102 (Inv_100.wei_100 F) (Fintype.card σ * r) (Fintype.card σ * o) := by
  intro X hX
  have h_loc_2770 : ∀ α, siegel_uniformization_1 fun ω => X ω α := fun α => ((joint_iff_marginals_and_independence (E := fun α ω => X ω α)).mp hX).1 α
  have hl : ∀ x ∈ ((Finset.univ : Finset σ).toList.map fun α => (F α).Y fun o => X o α),
      ∃ u : w.A.M.F, filtration_level_condition u r ∧ dist u x ≤ o := by
    intro x hx
    obtain ⟨α, -, rfl⟩ := List.mem_map.mp hx
    exact h α _ (h_loc_2770 α)
  obtain ⟨u, hu, hd⟩ := ExtendedRiemannHypothesis_1.rooted_direction_relation.exists_filtered_approximate_list_sum _ hl
  have hlen : (((Finset.univ : Finset σ).toList.map fun α => (F α).Y fun o => X o α).length : ℝ) =
      Fintype.card σ := by
    simp
  rw [hlen] at hu hd
  exact ⟨u, hu, hd⟩

theorem witt_complexity_differential_height {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {y : Inv_100 w Γ} {r r' o o' : ℝ}
    (ρ : ℝ≥0) (hy : FiniteIndexData.wit_102 y r o) (hp : FiniteIndexData.wit_102 (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Γ) 1) r' o') :
    FiniteIndexData.wit_102 (FiniteIndexData.square_corner_bounds_map ρ id y) (r + ρ * r') (o + ρ * o') := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := hy X hX
  obtain ⟨u', hu', hd'⟩ := hp X hX
  refine ⟨u ⊞₂ ρ • u', hu.box (hu'.smul ρ), ?_⟩
  have h_loc_21113 : dist u' (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => id (X o)) ≤ o' := by
    have : (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Γ) 1).Y X = witt_lift_matrix_condition w.A.toNormalizedMeasureAction X := one_smul _ _
    rw [this] at hd'
    exact hd'
  have h1 : dist (ρ • u') (ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => id (X o)) ≤ ρ * o' := by
    rw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left h_loc_21113 ρ.2
  exact (MetricCone.dist_translate_scaled_sum _ _ _ _).trans (add_le_add hd h1)

theorem domain_weight_gaussian_bound {w : com_125.FlatUltrafilterModel} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)}
    (hinj : Function.Injective (domain_weight_vector 𝓔 N)) {valuation_range : ℝ} (h1 : 1 ≤ valuation_range)
    (hR : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) {σ δ : ℝ} (hσ : 1 ≤ σ)
    (h_lt_1193 : κ * (m + 1) * Real.log (3 * valuation_range) ≤ σ ^ 2) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    FiniteIndexData.wit_102 (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := EquivariantDomainMap 𝓔 N) 1) (20 * σ * (1 + Real.log (σ / δ))) δ := by
  intro X hX
  obtain ⟨y, hy, h_loc_14963, -⟩ := exists_rat_of_height_bound w.exists_bihomogeneous_coordinates (Z := X) hX.1 hσ hδ hδ₁
    ((FiniteSetMeasure_2.uniform_domain_map_estimate hinj h1 hR X hX).trans h_lt_1193)
  refine ⟨y, hy.range, ?_⟩
  have : (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := EquivariantDomainMap 𝓔 N) 1).Y X = witt_lift_matrix_condition w.A.toNormalizedMeasureAction X := one_smul _ _
  rw [this]
  exact h_loc_14963


set_option maxHeartbeats 800000 in
theorem ceil_inv_sq_scale_bound {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {c C : ℕ} (hc : 1 ≤ c) (hC : 1 ≤ C)
    {ε Θ : ℝ} {m κ N : ℕ} [NeZero N] (hε : 0 < ε) (congruent_one_pow : ε ≤ 1 / 10) (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊)
    (hm : 1 ≤ m) (h_loc_10017 : (m : ℝ) ≤ Θ) (h_loc_6687 : (κ : ℝ) ≤ Θ) (hΘ : 100 ≤ Θ) (h_loc_16224 : (C : ℝ) ≤ Θ)
    (h_arg_1663 : Θ ^ c ≤ sc.T)
    (hN : ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N) (h_le_5243 : Real.log N ≤ Θ)
    {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} (hinj : Function.Injective (domain_weight_vector 𝓔 N))
    (log_height_le_of_size_bound : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C)
    {ϖ : ℝ≥0} (hϖ : 0 < (ϖ : ℝ)) {R : ℕ} (hR1 : (ϖ : ℝ) * Θ ^ 8 ≤ R) :
    (∀ v : marked_geometric_fiber, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N))) (R / ϖ)
        (8 * Θ * (sc.T ^ 10)⁻¹)) ∧
    (∀ (v : marked_geometric_fiber) (ρ' : ℕ), (ρ' : ℝ) ≤ 4 * Θ →
        FiniteIndexData.wit_102 (FiniteIndexData.square_corner_bounds_map (ρ' : ℝ≥0) id (Inv_100.smul (bounded_weighted_family_estimate v) (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N)))) (R / ϖ)
          (8 * Θ * (sc.T ^ 10)⁻¹)) ∧
    FiniteIndexData.wit_102 (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := EquivariantDomainMap 𝓔 N) 1) (R / ϖ) (8 * Θ * (sc.T ^ 10)⁻¹) := by
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have integral_finset : (1 : ℝ) ≤ C := by exact_mod_cast (by omega : 1 ≤ C)
  have h_le_1469 : 1 ≤ κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have h_le_1329 : (1 : ℝ) ≤ κ := by exact_mod_cast h_le_1469
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_le_3811 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le h_le_1329 hm1
  have h_lt_236 : (1 : ℝ) ≤ (C : ℝ) / ε := by
    rw [le_div_iff₀ hε]; linarith
  have h_le_5949 : sc.T ≤ (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_lt_236) (one_le_pow₀ h_le_3811)
    have h3 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
    have h4 : sc.T ^ c ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c :=
      le_mul_of_one_le_left (by positivity) h1
    linarith
  have lie_103 : (0 : ℝ) < N := by linarith
  have h_loc_3903 : Real.log sc.T ≤ Θ := (Real.log_le_log adj_101 h_le_5949).trans h_le_5243
  have h_loc_6797 : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos h_le_3767
  have h_le_5446 : 0 ≤ Real.log Θ := Real.log_nonneg h_le_5806
  obtain ⟨valuation_range, h_loc_7091⟩ : ∃ r : ℝ, r = N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := ⟨_, rfl⟩
  rw [← h_loc_7091] at log_height_le_of_size_bound
  have mem_of_coeff_mem : (1 : ℝ) ≤ (C : ℝ) ^ m := one_le_pow₀ integral_finset
  have h_loc_8891 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ C := one_le_pow₀ h_le_3811
  have h_le_6029 : 1 ≤ valuation_range := by
    have : (1 : ℝ) ≤ N := by linarith
    rw [h_loc_7091]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this mem_of_coeff_mem) h_loc_8891
  have h_le_4296 : Real.log (3 * valuation_range) ≤ 2 + Θ + 3 * Θ * Real.log Θ := by
    have e1 : Real.log (3 * valuation_range) = Real.log 3 + Real.log N + m * Real.log C + C * Real.log ((κ : ℝ) * m) := by
      rw [h_loc_7091, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      ring
    have e2 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    have spe_100 : (m : ℝ) * Real.log C ≤ Θ * Real.log Θ :=
      mul_le_mul h_loc_10017 (Real.log_le_log (by linarith) h_loc_16224) (Real.log_nonneg integral_finset) h_le_3767.le
    have finite_prime_condition_of_max_valuation_diff : (C : ℝ) * Real.log ((κ : ℝ) * m) ≤ Θ * (2 * Real.log Θ) := by
      have : Real.log ((κ : ℝ) * m) ≤ 2 * Real.log Θ := by
        rw [← Real.log_rpow h_le_3767, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact Real.log_le_log (by linarith) (by nlinarith)
      exact mul_le_mul h_loc_16224 this (Real.log_nonneg h_le_3811) h_le_3767.le
    rw [e1]; nlinarith
  obtain ⟨σ, h_arg_14565⟩ : ∃ s : ℝ, s = 2 * Θ ^ 2 := ⟨_, rfl⟩
  have h_le_6533 : 0 < σ := by rw [h_arg_14565]; positivity
  have hσ : 1 ≤ σ := by rw [h_arg_14565]; nlinarith
  have h_lt_1193 : (κ : ℝ) * (m + 1) * Real.log (3 * valuation_range) ≤ σ ^ 2 := by
    have hlo_200 : 0 ≤ Real.log (3 * valuation_range) := Real.log_nonneg (by linarith)
    have shifted_commutator_sandwich_eq_zero : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul h_loc_6687 (by linarith) (by positivity) (by positivity)
    have mul_106 : Real.log (3 * valuation_range) ≤ 3 * Θ ^ 2 := by
      have bracket_quadratic_form_le : 3 * Θ * Real.log Θ ≤ 3 * Θ * (Θ - 1) := mul_le_mul_of_nonneg_left h_loc_6797 (by positivity)
      have definable_formula_exists_arrays : 3 * Θ * (Θ - 1) = 3 * Θ ^ 2 - 3 * Θ := by ring
      linarith
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (κ : ℝ) * (m + 1) * Real.log (3 * valuation_range) ≤ Θ * (Θ + 1) * (3 * Θ ^ 2) :=
      mul_le_mul shifted_commutator_sandwich_eq_zero mul_106 hlo_200 (by positivity)
    have scaled_product_le_scaled_sq : Θ * (Θ + 1) * (3 * Θ ^ 2) ≤ σ ^ 2 := by
      have bracket_quadratic_form_le : 3 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have definable_formula_exists_arrays : Θ * (Θ + 1) * (3 * Θ ^ 2) = 3 * Θ ^ 4 + 3 * Θ ^ 3 := by ring
      have eva_104 : σ ^ 2 = 4 * Θ ^ 4 := by rw [h_arg_14565]; ring
      have definable_exists_finite_coefficient_data : Θ * Θ ^ 3 = Θ ^ 4 := by ring
      linarith
    linarith
  obtain ⟨δ, h_arg_13908⟩ : ∃ d : ℝ, d = (sc.T ^ 10)⁻¹ := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [h_arg_13908]; positivity
  have hδ₁ : δ ≤ 1 := by rw [h_arg_13908]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hL : Real.log (σ / δ) ≤ 12 * Θ := by
    have : Real.log (σ / δ) = Real.log σ + 10 * Real.log sc.T := by
      rw [Real.log_div h_le_6533.ne' hδ.ne', h_arg_13908, Real.log_inv, Real.log_pow]; push_cast; ring
    rw [this]
    have hs : Real.log σ ≤ 2 * Θ := by
      rw [h_arg_14565, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      push_cast; nlinarith
    linarith only [hs, h_loc_3903]
  have h_lt_325 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hA : 20 * σ * (1 + Real.log (σ / δ)) ≤ 520 * Θ ^ 3 := by
    have : 1 + Real.log (σ / δ) ≤ 13 * Θ := by linarith
    calc 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (13 * Θ) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = 520 * Θ ^ 3 := by rw [h_arg_14565]; ring
  have h_ne_zero_861 : 0 ≤ 20 * σ * (1 + Real.log (σ / δ)) := mul_nonneg (by linarith) (by linarith)
  have h_le_864 : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ hϖ]
    linarith
  have h_loc_15676 : 4160 * Θ ^ 4 ≤ Θ ^ 8 := by
    have h4 : (4160 : ℝ) ≤ Θ ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 4]
    have : Θ ^ 8 = Θ ^ 4 * Θ ^ 4 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have h_le_4541 : 0 ≤ δ := hδ.le
  have h_loc_10960 : ∀ v : marked_geometric_fiber, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N)))
      (2080 * Θ ^ 4) (4 * Θ * δ) := by
    intro v
    have h := ExtendedRiemannHypothesis_1.rooted_direction_relation.domain_weight_fiber_bound (w := w) hinj h_le_6029 log_height_le_of_size_bound v (bounded_weighted_family_estimate v) hσ h_lt_1193 hδ hδ₁
    have h_loc_8932 : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [bounded_weighted_family_estimate]
    have h_loc_24998 : (0 : ℝ) ≤ ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) := (bounded_weighted_family_estimate v).2
    refine finite_index_bounds_mono h ?_ ?_
    · have mul_106 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (520 * Θ ^ 3) :=
        mul_le_mul h_loc_10017 hA h_ne_zero_861 h_le_3767.le
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ 4 * (Θ * (520 * Θ ^ 3)) :=
        mul_le_mul h_loc_8932 mul_106 (by positivity) (by norm_num)
      nlinarith
    · have shifted_commutator_sandwich_eq_zero : (m : ℝ) * δ ≤ Θ * δ := mul_le_mul_of_nonneg_right h_loc_10017 h_le_4541
      have : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * (m * δ) ≤ 4 * (Θ * δ) := mul_le_mul h_loc_8932 shifted_commutator_sandwich_eq_zero (by positivity) (by norm_num)
      linarith
  have h_loc_4946 : FiniteIndexData.wit_102 (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := EquivariantDomainMap 𝓔 N) 1) (520 * Θ ^ 3) δ :=
    finite_index_bounds_mono (domain_weight_gaussian_bound (w := w) hinj h_le_6029 log_height_le_of_size_bound hσ h_lt_1193 hδ hδ₁) hA le_rfl
  have h_le_597 : δ ≤ 8 * Θ * δ := by nlinarith
  rw [← h_arg_13908]
  have h_le_4227 : 0 < Θ ^ 4 := pow_pos h_le_3767 4
  refine ⟨fun v => finite_index_bounds_mono (h_loc_10960 v) (by linarith) (by nlinarith), fun v ρ' h_loc_17569 => ?_,
    finite_index_bounds_mono h_loc_4946 (by nlinarith [pow_pos h_le_3767 3]) h_le_597⟩
  have h := witt_complexity_differential_height (ρ' : ℝ≥0) (h_loc_10960 v) h_loc_4946
  have h_lt_505 : (0 : ℝ) ≤ ρ' := by positivity
  refine finite_index_bounds_mono h ?_ ?_
  · have : ((ρ' : ℝ≥0) : ℝ) * (520 * Θ ^ 3) ≤ 4 * Θ * (520 * Θ ^ 3) := by
      push_cast; exact mul_le_mul_of_nonneg_right h_loc_17569 (by positivity)
    nlinarith
  · have : ((ρ' : ℝ≥0) : ℝ) * δ ≤ 4 * Θ * δ := by
      push_cast; exact mul_le_mul_of_nonneg_right h_loc_17569 h_le_4541
    linarith

end ExtendedRiemannHypothesis_1.FiniteMeasureBounds_2
