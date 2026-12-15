module

public import P.LargeScaleUniformEstimate_M53687
public import P.ProductBoxFamily_M54296
public import P.LocalComponentLifting_M51577
public import P.BoundedFamilyComparison_M26983
public import P.ProductErrorEstimate_M17336
public import P.FiniteWeightedFiberBound_M01786
public import P.ConeOfNonnegativeFamily_M90789
public import P.MapFinsetSum_M10057
public import P.DistResidueMapLe_M30227

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeConeMeasure

open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasure_2
open ExtendedRiemannHypothesis_1.BlockNormalForm.LogarithmicBlockBounds

open Classical in
theorem exists_uniform_polynomial_threshold (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ B : characteristic_locus → Box Q, siegel_uniformization_1 B →
      w.WeightedFiberEstimate ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y B) (sc.G ^ 2) (sc.G ^ 4) (sc.T ^ c₁)⁻¹ ∧
      sc.ω.hol_101 (sc.T ^ c₁)⁻¹ fun P => ∀ (h_le_1176 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), prime_power_residue_condition_1 sc.τ E (fun α => exists_uniform_adjoint_residual_bound fun o => B o α) →
          dist (w.A.map_105 P ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y B))
            ((w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
              (fun π => sum_filtration_increments (w.sys P h_le_1176) sc.n (st (e.up π))
                  (fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω) ⊞₂
                sum_filtration_increments (w.sys P h_le_1176) sc.n (st (e.lo π)) (E (e.lo π)))
              (fun i => sum_filtration_increments (w.sys P h_le_1176) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ (sc.T ^ c₁)⁻¹ := by
  refine ⟨4 * (c₁ + 3), ?_⟩
  intro c hc w sc g hR hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu B hB
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have he0 := sc.ramification_index_pos
  have h_loc_6344 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
  have h_loc_1420 : (0 : ℝ) < sc.T ^ c := by positivity
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans hR.2.2.2.1
  have h_mem_2083 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left adj_101.le h_le_1699
  have h_le_1918 : sc.T ^ c ≤ sc.G := (pow_le_pow_left₀ adj_101.le h_mem_2083 c).trans hG
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hcard0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  obtain ⟨is_compatible_lie_extension, h_arg_1406⟩ : ∃ is_compatible_lie_extension : ℕ, is_compatible_lie_extension = Fintype.card σ + 1 := ⟨_, rfl⟩
  have h_loc_10936 : (is_compatible_lie_extension : ℝ) = Fintype.card σ + 1 := by rw [h_arg_1406]; push_cast; ring
  have h_le_7713 : (1 : ℝ) ≤ is_compatible_lie_extension := by rw [h_loc_10936]; linarith
  have h_loc_783 : (is_compatible_lie_extension : ℝ) ≤ 2 * sc.T := by rw [h_loc_10936]; linarith
  have h_le_2568 : sc.T ^ (c₁ + 8) ≤ sc.G := (pow_le_pow_right₀ pol_110 (by omega)).trans h_le_1918
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := log_growth_bounds c₁ hT h_le_2568 h_le_7713 h_loc_783
  have h_le_5387 : sc.e ≤ (sc.T ^ (c₁ + 3))⁻¹ :=
    h_loc_6344.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega)))
  have h_loc_21431 : (0 : ℝ) < (sc.T ^ (c₁ + 3))⁻¹ := by positivity
  have h_le_2209 : (sc.T ^ (c₁ + 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
  have continuous_matrix_eq : 1 ≤ sc.G := by linarith [sc.cubic_splitting_bound]
  have he1 : sc.e ≤ 1 := sc.linear_count_le_log_cube.trans (by rw [div_le_one adj_101]; exact pol_110)
  have h_loc_10555 : sc.G ≤ sc.G / sc.e := le_div_self (by linarith) he0 he1
  have hΛ := polynomial_bound_by_sixth_power.trans ((pow_le_pow_left₀ (by linarith) h_loc_10555 20).trans sc.bound_trans_eq)
  have hsum := w.finite_weighted_fiber_bound Finset.univ (N := is_compatible_lie_extension) (by rw [Finset.card_univ, h_arg_1406]; omega)
    (by rw [h_arg_1406]; omega)
    (fun α => (J α).Y fun o => e.finite_polynomial_system_estimate u (B o) α) (fun _ => (1 : ℝ≥0)) sc.ω
    (R₀ := sc.G) (B₀ := sc.G) (e₀ := (sc.T ^ (c₁ + 3))⁻¹) (e₁ := (sc.T ^ (c₁ + 3))⁻¹)
    (S := (is_compatible_lie_extension : ℝ) * (sc.G + 2))
    (fun α _ => (J α).mean _ (uniform_polynomial_coordinate e u hB α))
    (fun α _ => by
      obtain ⟨y, hy, hd⟩ := (J α).approx _ (uniform_polynomial_coordinate e u hB α)
      exact ⟨y, hy, hd.trans h_le_5387⟩)
    (fun _ _ => le_rfl) continuous_matrix_eq (by linarith) h_loc_21431 h_le_2209 h_loc_21431 rfl hΛ
  simp only [one_smul] at hsum
  have hY : (siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y B =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => (J α).Y fun o => e.finite_polynomial_system_estimate u (B o) α := rfl
  refine ⟨?_, ?_⟩
  · rw [hY]
    refine FlatUltrafilterModel.WeightedFiberEstimate.mono w hsum.1 n1 power_growth_estimate_of_le_pow ?_
    have : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := by positivity
    linarith
  obtain ⟨M, h_arg_5284⟩ : ∃ M : ℝ, M = sc.T ^ (c₁ + 2) := ⟨_, rfl⟩
  have hM1 : sc.T ≤ M := by rw [h_arg_5284]; exact le_self_pow₀ pol_110 (by omega)
  have first_period_eq : 0 < M := by linarith
  have h_loc_10337 : M ^ 4 ≤ sc.T ^ c := by
    rw [h_arg_5284, ← pow_mul]; exact pow_le_pow_right₀ pol_110 (by omega)
  have h_mem_1342 : sc.e ≤ (M ^ 4)⁻¹ := h_loc_6344.trans (inv_anti₀ (by positivity) h_loc_10337)
  have hTi : sc.T⁻¹ ≤ 1 / 100 := by
    rw [inv_le_comm₀ adj_101 (by norm_num)]; norm_num; linarith
  have h_loc_11725 : M⁻¹ ≤ sc.T⁻¹ := inv_anti₀ adj_101 hM1
  have h_le_5598 : (M ^ 4)⁻¹ ≤ M⁻¹ := inv_anti₀ first_period_eq (le_self_pow₀ (by linarith) (by norm_num))
  obtain ⟨τ', h_arg_1740⟩ : ∃ τ' : ℝ, τ' = 3 * (M ^ 4)⁻¹ := ⟨_, rfl⟩
  have h_loc_487 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le pol_110
    have h2 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one adj_101]; linarith [sc.linear_count_le_log_cube, (div_le_one adj_101).mpr (show (1:ℝ) ≤ sc.T from pol_110)]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one h0 h2 (by norm_num)
    linarith [sc.tau_eq_1]
  have hK : (0 : ℝ) < (g.β * sc.T) ^ c := by positivity
  have hKM : ((g.β * sc.T) ^ c)⁻¹ ≤ (M ^ 4)⁻¹ :=
    inv_anti₀ (by positivity) (h_loc_10337.trans (pow_le_pow_left₀ adj_101.le h_mem_2083 c))
  have h_loc_20515 : 2 * sc.τ + ((g.β * sc.T) ^ c)⁻¹ ≤ τ' := by rw [h_arg_1740]; linarith
  have hττ' : sc.τ ≤ τ' := by linarith [sc.tau_pos, inv_nonneg.2 hK.le]
  have hτ2 : 2 * τ' ≤ 1 := by rw [h_arg_1740]; linarith
  have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
  have h_loc_19448 : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
    pow_le_pow_left₀ (hP0 P hP).le (sc.exists_computable_growth_exponent P hP).2 _
  have hq : ∀ (Q' : ℕ) [NeZero Q'], 10 * sc.Y ^ sc.n ≤ sc.τ * Q' →
      ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / Q' ≤ sc.τ := by
    intro Q' _ hQ' P hP
    rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q'))]
    linarith [h_loc_19448 P hP, pow_nonneg (hP0 P hP).le sc.n]
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.exists_computable_growth_exponent P hP).2
    exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans sc.log_bound_eq
  have hW : ∀ α, ∃ J' : w.EquivariantApproximation sc.ω (Q α) sc.n (st α) sc.G sc.G (sc.e + 4 * int_to_lex_product (2 * τ') sc.T) τ' sc.e,
      J'.Y = (J α).Y := fun α =>
    FlatUltrafilterModel.EquivariantApproximation.indexed_presentation_estimate w (J α).toEquivariantApproximation (J α).concatenate_intervals (J α).le_one hττ' hτ2 (hq _ (J α).hat) hh
  choose h_finite_1 h_lt_806 using hW
  obtain ⟨κ, h_loc_12486⟩ : ∃ κ : ℝ, κ = sc.e + 4 * int_to_lex_product (2 * τ') sc.T := ⟨_, rfl⟩
  obtain ⟨FilteredSectionBounds, h_loc_10099⟩ : ∃ FilteredSectionBounds : σ → Nat.Primes → Prop, FilteredSectionBounds = fun (α : σ) (P : Nat.Primes) => ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
      modular_event_bound τ' E (exists_uniform_adjoint_residual_bound fun o => e.finite_polynomial_system_estimate u (B o) α) →
        dist (w.A.map_105 P ((J α).Y fun o => e.finite_polynomial_system_estimate u (B o) α)) (w.con_100 P sc.n (st α) E) ≤ κ := ⟨_, rfl⟩
  have h_loc_4948 : ∀ α ∈ (Finset.univ : Finset σ), sc.ω.hol_101 sc.e (FilteredSectionBounds α) := by
    intro α _
    have h := (h_finite_1 α).names _ (uniform_polynomial_coordinate e u hB α)
    rw [h_lt_806 α] at h
    rw [h_loc_10099, h_loc_12486]
    exact h
  have szp_100 := indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset sc.ω Finset.univ (fun _ => sc.e) FilteredSectionBounds h_loc_4948) hsum.2
  have h_loc_13512 : (∑ _α ∈ (Finset.univ : Finset σ), sc.e) + (sc.T ^ (c₁ + 3))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 : sc.e ≤ 3 * (sc.T ^ (c₁ + 2))⁻¹ := by
      have : sc.e ≤ (sc.T ^ (c₁ + 2))⁻¹ := h_loc_6344.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega)))
      have : (0 : ℝ) ≤ (sc.T ^ (c₁ + 2))⁻¹ := by positivity
      linarith
    have h2 : (Fintype.card σ : ℝ) * sc.e ≤ sc.T * (3 * (sc.T ^ (c₁ + 2))⁻¹) :=
      mul_le_mul hcard h1 he0.le adj_101.le
    have h3 := product_error_estimate c₁ hT
    have h4 : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ / 2 := by positivity
    linarith
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω szp_100 (le_trans le_rfl h_loc_13512) ?_
  rintro P - ⟨hnm, commute_adjoin_of_commute_pow⟩ h_le_1176 _ E hE
  have weight_difference_bound : ∀ π, H * (g.β * sc.T) ^ c * Q (e.lo π) ≤ Q (e.up π) := fun π => by
    have := hC.mul_weight_bound π
    rwa [mul_one] at this
  obtain ⟨h_le_374, h_arg_6789⟩ := separated_scale_weight_bound (m := (P : ℕ) ^ sc.n) e hK sc.tau_pos.le hu weight_difference_bound hB hE
  obtain ⟨E', hle_121⟩ : ∃ E' : σ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
      E' = fun α o => e.finite_polynomial_system_estimate (q := fun _ => (P : ℕ) ^ sc.n) u (fun β => E β o) α := ⟨_, rfl⟩
  have h_loc_10781 : siegel_uniformization_1 fun o α => E' α o := by rw [hle_121]; exact h_le_374
  have exists_normalized_moment_derivative : ∀ α, dist (w.A.map_105 P ((J α).Y fun o => e.finite_polynomial_system_estimate u (B o) α))
      (w.con_100 P sc.n (st α) (E' α)) ≤ κ := by
    intro α
    have h := hnm α (Finset.mem_univ α)
    simp only [h_loc_10099] at h
    refine h (E' α) ⟨siegel_uniformization_eval h_loc_10781 α, ?_⟩
    rw [hle_121]
    exact (h_arg_6789 α).trans h_loc_20515
  have hc : ∀ α, w.con_100 P sc.n (st α) (E' α) =
      (w.core P).exi_102 (sum_filtration_increments (w.sys P h_le_1176) sc.n (st α) (E' α)) := by
    intro α
    simp [FlatUltrafilterModel.con_100, h_le_1176]
  obtain ⟨ℒ, h_arg_13434, hmem, -, -⟩ := (w.sys P h_le_1176).exists_additive_pairing_cone_2 h_loc_10781
  have h_mem_2491 : ∀ α, sum_filtration_increments (w.sys P h_le_1176) sc.n (st α) (E' α) ∈ ℒ := fun α =>
    hmem α _ (Cone.cone_of_nonnegative_family _ (J α).concatenate_intervals)
  have height_linear_forms_le : ∀ π, E' (e.up π) =
      fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω := by
    intro π
    rw [hle_121]
    funext ω
    exact finite_polynomial_system_shift e u _ π
  have hlo : ∀ π, E' (e.lo π) = E (e.lo π) := by
    intro π
    rw [hle_121]
    funext ω
    exact e.box_update_apply_of_inactive u _ _ (not_torus_lower e π)
  have local_valuation_transfer_of_variable_family : ∀ i, E' (e (Sum.inr i)) = E (e (Sum.inr i)) := by
    intro i
    rw [hle_121]
    funext ω
    exact e.box_update_apply_of_inactive u _ _ (not_torus_inr e i)
  have h_loc_5482 : (w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
        (fun π => sum_filtration_increments (w.sys P h_le_1176) sc.n (st (e.up π))
            (fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω) ⊞₂
          sum_filtration_increments (w.sys P h_le_1176) sc.n (st (e.lo π)) (E (e.lo π)))
        (fun i => sum_filtration_increments (w.sys P h_le_1176) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i)))))) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (st α) (E' α) := by
    simp only [hc]
    rw [← map_finset_sum_2, sum_character_split_1 h_arg_13434 e _ h_mem_2491]
    simp only [height_linear_forms_le, hlo, local_valuation_transfer_of_variable_family]
  rw [h_loc_5482, hY]
  have h2 : dist (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.A.map_105 P ((J α).Y fun o => e.finite_polynomial_system_estimate u (B o) α))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (st α) (E' α)) ≤ ∑ _α ∈ (Finset.univ : Finset σ), κ :=
    (bounded_family_comparison _ _ _).trans (Finset.sum_le_sum fun α _ => exists_normalized_moment_derivative α)
  have hk := inverse_quartic_error_le hT hM1
  have matrix_comparison_of_local_data : 0 ≤ int_to_lex_product (2 * τ') sc.T := Real.sqrt_nonneg _
  have h_loc_8506 : 0 ≤ κ := by rw [h_loc_12486]; linarith
  have hκ : κ ≤ 3 * M⁻¹ := by
    have : int_to_lex_product (2 * τ') sc.T ≤ M⁻¹ / 2 := by rw [h_arg_1740]; exact hk
    rw [h_loc_12486]
    linarith
  have h3 : ∑ _α ∈ (Finset.univ : Finset σ), κ ≤ sc.T * (3 * (sc.T ^ (c₁ + 2))⁻¹) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_arg_5284]
    exact mul_le_mul hcard hκ h_loc_8506 adj_101.le
  have h4 := product_error_estimate c₁ hT
  have h_loc_16003 := dist_triangle (w.A.map_105 P (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (J α).Y fun o => e.finite_polynomial_system_estimate u (B o) α))
    (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.A.map_105 P ((J α).Y fun o => e.finite_polynomial_system_estimate u (B o) α))
    (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (st α) (E' α))
  linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeConeMeasure
