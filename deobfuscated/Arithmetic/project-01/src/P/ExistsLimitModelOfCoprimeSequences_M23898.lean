import P.UniformizationKernelComparison_M23069
import P.ExistsBoundedAbelianVarietyData_M72281
import P.RecursiveIntegralityBound_M37084

namespace NumberFieldEmbeddings_1

open Matrix NumberField Module IdealMatrices int_106 finite_place_sum finite_place_sum.ControlledFiberMap PlaneCurveParametrizationData

def bounded_period_matrix_realization (b n h : ℕ) : Prop := subgroup_bound_condition b n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
  period_subgroup_matrix_condition Λ Ω ∧ period_matrix_height_condition h Ω ∧ FlatGradedFrame (period_matrix_1 Ω) j ∧ integral_matrix_compatibility_1 j (-J _ ℤ) h

attribute [local irreducible] Computable in
theorem uniform_genus_degree_bound : ∃ H : (ℕ × ℕ) × ℕ → ℕ, Computable H ∧ ∀ M C, polynomial_growth_bounds_compatible M C → (∀ g, differential_dimension_bound g ∣ M g) →
    ∀ b m D n, number_field_degree_bound (matrix_size_bound_4 b + m) = D → (∀ g ≤ 32 * b, M g ≤ m) → (∀ g ≤ 32 * b, ∀ d ≤ D, C g d ≤ n) →
      (∀ g ≤ 32 * b, M g ^ g * M g ^ g * (M g ^ g * M g ^ g) ≤ n) → bounded_period_matrix_realization b n (H ((n, b), D)) := by
  obtain ⟨S, hS, s⟩ := witt_level_evaluation
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((integer_tuple_list ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, int_106.val_166.computable_list_sum_3 (int_106.val_166.map computable_integer_tuple_list (int_106.val_166.tuple_height .snd)), fun _ => rfl⟩
  obtain ⟨Y, hY, y⟩ : ∃ Y : (ℕ × ℕ) × ℕ → ℕ, Computable Y ∧ ∀ n b D, Y ((n, b), D) =
      towerConst_1 D * (counting_tower_bound b n * (counting_tower_bound b n).factorial + counting_tower_bound b n + 1) := by
    have matrix_reduction_of_auxiliary_bounds := computable_tower_constant
    have cp : Computable matrix_size_bound_4 := by
      unfold matrix_size_bound_4
      fun_prop
    obtain ⟨P, coordinate_field_const, p⟩ : ∃ P : ℕ × ℕ → ℕ, Computable P ∧ ∀ n b, counting_tower_bound b n = P (n, b) := by
      unfold counting_tower_bound
      generalize towerConst_1 = τ, matrix_size_bound_4 = d at matrix_reduction_of_auxiliary_bounds cp ⊢
      exact ⟨fun x => d x.2 + x.1 + 3 ^ (τ (d x.2) * (x.1 * x.1.factorial + x.1 + 1)), by fun_prop, fun _ _ => rfl⟩
    simp only [p]
    generalize towerConst_1 = τ at matrix_reduction_of_auxiliary_bounds ⊢
    exact ⟨fun x => τ x.2 * (P x.1 * (P x.1).factorial + P x.1 + 1), by fun_prop, fun _ _ _ => rfl⟩
  refine ⟨fun x => S ((W (3 ^ (x.1.1 * (1 + Y x) + x.2)) + 1) ^ x.1.1 + 16 * x.1.2) + 3 ^ (x.1.1 * (1 + Y x) + x.2),
    by fun_prop, fun M C h level b m D n hD hm hc he K _ A σ U t u hb hA hK good x => ?_⟩
  specialize y n b D
  dsimp only
  generalize Y ((n, b), D) = Y at y ⊢
  have g₁ : 8 * Eff_100.dim A ≤ 32 * b := by omega
  have g₄ : 8 * Eff_100.dim A * 4 ≤ 32 * b := by omega
  obtain ⟨Ω, factor, own, k⟩ := exists_arithmetic_period_data b n K A σ U t u hb hA hK good x
  obtain ⟨j, eve_101, pr⟩ := exists_flat_frame_of_orbit_approximation factor.1
  refine ⟨Ω, j, factor, ?_, eve_101, ?_⟩
  · obtain ⟨M₀, h_loc_9582, θ⟩ := h (8 * Eff_100.dim A)
    obtain ⟨L, _, z, rfl, deg, scaled_ball_mean_le_integral⟩ := own _ (matrix_size_bound_4 b + m) M₀ h_loc_9582
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg scaled_ball_mean_le_integral
    have le : n ≤ counting_tower_bound b n := le_add_right le_add_self
    exact (z.period_height_le_of_log_height M₀ h_loc_9582 (le_add_left deg) (θ.num_100 z (hc _ g₁ _ deg)
      (scaled_ball_mean_le_integral.trans (Nat.cast_le.2 (by rw [y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, h_loc_9582, θ⟩ := h (8 * Eff_100.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (period_locus_iff_mem_lattice (b := matrix_size_bound_4 b + m) M₀ h_loc_9582 le_self_add
    (le_add_left (hm _ g₄)))
  refine (s _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr (eve_101.exists_joint_modular_model.exists_bounded_degree_period_data
    (H := 3 ^ (n * (1 + Y) + D)) M₀ h_loc_9582 (level _) (le_add_right ?_) fun V ⟨hV, N, hN, exists_kernel_vector_or_bounded_multiplier⟩ => ?_)).mono le_self_add
  · rw [number_field_matrix_bound, ← w]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, scaled_ball_mean_le_integral⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [exists_kernel_vector_or_bounded_multiplier, ← mem_period_locus_iff, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg scaled_ball_mean_le_integral
  rw [← y] at scaled_ball_mean_le_integral
  exact ⟨L, ‹_›, z, rfl, (le_add_left deg).trans (Nat.lt_pow_self (by decide)).le,
    mul_height_le_of_log_height_le_1 (θ.num_100 z (hc _ g₄ _ deg) scaled_ball_mean_le_integral)⟩

theorem exists_limit_model_of_coprime_sequences : ∃ β : ℕ → ℕ, (∀ n, β n ≤ n) ∧ lattice_matrix_height_condition β ∧ ∀ M C, polynomial_growth_bounds_compatible M C →
    (∀ g, differential_dimension_bound g ∣ M g) → ∀ b n, b ≤ n → composite_degree_bound M C b ≤ n → b ≤ β n := by
  classical
  obtain ⟨H, hH, h⟩ := uniform_genus_degree_bound
  obtain ⟨G, hG, le⟩ := exists_computable_uniform_bound (f := fun x => ((List.range (x.1 + 1)).map fun D => H (x, D)).sum)
    (val_166.computable_list_sum_3 (val_166.map (val_166.exists_preimage_of_polynomial_relation (val_166.add .fst (.const 1))) (h := fun x D => H (x, D)) hH)) .id
  refine ⟨fun n => Nat.findGreatest (bounded_period_matrix_realization · n (G n)) n, fun n => Nat.findGreatest_le n, ⟨G, hG, fun n =>
    Nat.findGreatest_spec (P := (bounded_period_matrix_realization · n (G n))) n.zero_le fun K _ _ _ _ _ _ o => absurd o finrank_pos.not_ge⟩,
    fun M C θ level b n l p => Nat.le_findGreatest l fun K _ A σ U t u hb hA hK good x => ?_⟩
  have s {f : ℕ → ℕ} {i k : ℕ} (o : i ≤ k) : f i ≤ ∑ i ∈ .range (k + 1), f i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  have q := fun g (o : g ≤ 32 * b) => ((s o).trans le_add_self).trans p
  obtain ⟨Ω, j, a₁, a₂, a₃, a₄⟩ := h M C θ level b _ _ n rfl (fun _ => s)
    (fun g o d o' => ((s o').trans le_add_self).trans (q g o)) (fun g o => le_self_add.trans (q g o))
      K A σ U t u hb hA hK good x
  have := (le_sum_range_of_le (fun D => H ((n, b), D)) (le_self_add.trans p)).trans (le n b l)
  exact ⟨Ω, j, a₁, a₂.mono this, a₃, a₄.mono this⟩

theorem number_field_matrix_bound_4 : number_field_extension_hypothesis_4 := by
  intro _ field
  obtain ⟨β, hβ, s, fil_101⟩ := exists_limit_model_of_coprime_sequences
  obtain ⟨H, hH, complete⟩ := s.exists_bounded_abelian_variety_data hβ
  obtain ⟨R, hR, search⟩ := computable_list_property field
  have n : Computable fun x : (ℕ × ℕ) × Eff_100.Alg_100 × ℕ => x.2.2 := val_166.snd .snd
  have := hH.comp (n.pair (val_166.add (val_166.add n (val_166.exists_level_three_translate .fst)) (val_166.snd .fst)))
  refine ⟨_, polynomial_degree_condition.computable_flat_map_2 (val_166.exists_preimage_of_polynomial_relation (val_166.add (val_166.exists_level_three_translate .fst) (.const 1)))
    (hR.comp ((val_166.snd .fst).pair (Computable.snd.pair (this.comp .fst)))), fun b E α n _ h₂ =>
      ⟨fun x hx => ?_, fun e C pow_dvd_of_mem_sup_span p deg scaled_ball_mean_le_integral A good => ?_⟩⟩
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨k, m, c, valid, compatible_presentation_of_gap_basis⟩ := (search α n g _).1 x hx
    obtain ⟨A, good, h_arg_8353⟩ := field_condition_of_matrix_data number_field_extension_condition_holds_15 g k m c _ n h₂ valid
    exact ⟨A, ⟨good.1.trans (Nat.lt_succ_iff.1 (List.mem_range.1 hg)), good.2⟩, compatible_presentation_of_gap_basis A h_arg_8353⟩
  · have l := fil_101 _ _ (polynomial_growth_of_scale pow_dvd_of_mem_sup_span) (dimension_dvd_scale e) b (n + b + E) (by omega)
      (le_add_left p)
    obtain ⟨k, m, c, valid, small, h_arg_8353⟩ := complete _ n (n + b + E) A h₂ (by omega)
      (deg.trans (min_le_min_right _ l)) scaled_ball_mean_le_integral ⟨good.1.trans l, good.2⟩
    obtain ⟨x, hx, compatible_presentation_of_gap_basis⟩ := (search α n _ _).2 k m c valid small
    exact ⟨x, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hx⟩, compatible_presentation_of_gap_basis A h_arg_8353⟩

end NumberFieldEmbeddings_1
