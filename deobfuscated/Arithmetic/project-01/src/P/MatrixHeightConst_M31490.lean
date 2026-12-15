import P.LatticeMatrixCondition_M54520
import P.NumberFieldCountingEstimate_M11919
import P.DimensionDvdScale_M38581

namespace NumberFieldEmbeddings_1

open Matrix NumberField Module IdealMatrices int_106 finite_place_sum finite_place_sum.ControlledFiberMap PlaneCurveParametrizationData

variable {M β : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem matrix_height_const (h : polynomial_growth_bounds_compatible M C) (level : ∀ g, differential_dimension_bound g ∣ M g) (b : ℕ) :
    lattice_matrix_height_condition fun _ => b := exists_period_matrix_height_bound h level b

theorem exists_computable_uniform_bound {f : ℕ × ℕ → ℕ} {k : ℕ → ℕ} (hf : Computable f) (hk : Computable k) :
    ∃ m : ℕ → ℕ, Computable m ∧ ∀ n, ∀ g ≤ k n, f (n, g) ≤ m n :=
  ⟨fun n => ((List.range (k n + 1)).map fun g => f (n, g)).sum, by fun_prop, fun n _ => le_sum_range_of_le fun g => f (n, g)⟩

theorem matrix_height_id (h : NumberFieldPolynomials_2.number_field_polynomial_condition_19) : lattice_matrix_height_condition id := by
  obtain ⟨M, C, hM, hC, h, level⟩ := exists_polynomial_growth_multiple h
  obtain ⟨S, hS, s⟩ := witt_level_evaluation
  have h_loc_19366 : Computable fun n => 32 * n := by fun_prop
  obtain ⟨m, cm, hm⟩ := exists_computable_uniform_bound (hM.comp .snd) h_loc_19366
  have matrix_reduction_of_auxiliary_bounds := computable_tower_constant
  have cp : Computable matrix_size_bound_4 := by
    unfold matrix_size_bound_4
    fun_prop
  obtain ⟨D, continuous_dbar_norm_sq_sum, hD⟩ : ∃ D : ℕ → ℕ, Computable D ∧ ∀ n, number_field_degree_bound (matrix_size_bound_4 n + m n) = D n :=
    ⟨_, Computable.comp (f := number_field_degree_bound) (by unfold number_field_degree_bound; fun_prop) (int_106.val_166.add cp cm), fun _ => rfl⟩
  obtain ⟨c, cc, hc⟩ := exists_computable_uniform_bound (f := fun x => ((List.range (D x.1 + 1)).map (C x.2)).sum)
    (int_106.val_166.computable_list_sum_3 (int_106.val_166.map (by fun_prop) (hC.comp (Computable.snd.comp .fst) .snd))) h_loc_19366
  replace hc (n g) (l : g ≤ 32 * n) (d) (l' : d ≤ D n) : C g d ≤ c n := (le_sum_range_of_le _ l').trans (hc n g l)
  obtain ⟨e, ce, he⟩ := exists_computable_uniform_bound
    (f := fun x => M x.2 ^ x.2 * M x.2 ^ x.2 * (M x.2 ^ x.2 * M x.2 ^ x.2)) (by fun_prop) h_loc_19366
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((integer_tuple_list ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, int_106.val_166.computable_list_sum_3 (int_106.val_166.map computable_integer_tuple_list (int_106.val_166.tuple_height .snd)), fun _ => rfl⟩
  obtain ⟨Y, hY, y⟩ : ∃ Y : ℕ → ℕ, Computable Y ∧ ∀ n, Y n =
      towerConst_1 (D n) * (counting_tower_bound n n * (counting_tower_bound n n).factorial + counting_tower_bound n n + 1) := by
    obtain ⟨P, coordinate_field_const, p⟩ : ∃ P : ℕ → ℕ, Computable P ∧ ∀ n, counting_tower_bound n n = P n := by
      unfold counting_tower_bound
      generalize towerConst_1 = τ, matrix_size_bound_4 = d at matrix_reduction_of_auxiliary_bounds cp ⊢
      exact ⟨fun n => d n + n + 3 ^ (τ (d n) * (n * n.factorial + n + 1)), by fun_prop, fun _ => rfl⟩
    simp only [p]
    generalize towerConst_1 = τ at matrix_reduction_of_auxiliary_bounds ⊢
    exact ⟨fun n => τ (D n) * (P n * (P n).factorial + P n + 1), by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => S ((W (3 ^ (c n * (1 + Y n) + D n)) + 1) ^ e n + 16 * n) + 3 ^ (c n * (1 + Y n) + D n),
    by fun_prop, fun n K _ A σ U t u hb (hA : _ ≤ n) hK good x => ?_⟩
  specialize hm n
  specialize hD n
  specialize hc n
  specialize he n
  specialize y n
  beta_reduce
  generalize m n = m, D n = D, c n = c, e n = e, Y n = Y at hm hD hc he y ⊢
  have g₁ : 8 * Eff_100.dim A ≤ 32 * n := by omega
  have g₄ : 8 * Eff_100.dim A * 4 ≤ 32 * n := by omega
  obtain ⟨Ω, factor, own, k⟩ := exists_arithmetic_period_data n n K A σ U t u hb hA hK good x
  obtain ⟨j, eve_101, pr⟩ := exists_flat_frame_of_orbit_approximation factor.1
  refine ⟨Ω, j, factor, ?_, eve_101, ?_⟩
  · obtain ⟨M₀, h_loc_9582, θ⟩ := h (8 * Eff_100.dim A)
    obtain ⟨L, _, z, rfl, deg, scaled_ball_mean_le_integral⟩ := own _ (matrix_size_bound_4 n + m) M₀ h_loc_9582
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg scaled_ball_mean_le_integral
    have le : n ≤ counting_tower_bound n n := le_add_right le_add_self
    exact (z.period_height_le_of_log_height M₀ h_loc_9582 (le_add_left deg) (θ.num_100 z (hc _ g₁ _ deg)
      (scaled_ball_mean_le_integral.trans (Nat.cast_le.2 (by rw [y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, h_loc_9582, θ⟩ := h (8 * Eff_100.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (period_locus_iff_mem_lattice (b := matrix_size_bound_4 n + m) M₀ h_loc_9582 le_self_add
    (le_add_left (hm _ g₄)))
  refine (s _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr (eve_101.exists_joint_modular_model.exists_bounded_degree_period_data
    (H := 3 ^ (c * (1 + Y) + D)) M₀ h_loc_9582 (level _) (le_add_right ?_) fun V ⟨hV, N, hN, exists_kernel_vector_or_bounded_multiplier⟩ => ?_)).mono le_self_add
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

theorem computable_of_matrix_height_2 (hβ : Computable β) (f : algebraic_size_condition) (q : period_matrix_arithmetic_condition) (s : lattice_matrix_height_condition β) :
    arithmetic_matrix_condition_15 β := by
  obtain ⟨F, hF, f⟩ := f
  obtain ⟨Q, hQ, q⟩ := q
  obtain ⟨S, hS, s⟩ := s
  have := computable_number_field_degree_bound
  have hH : Computable fun x : ℕ × ℕ => Q (number_field_degree_bound_5 (β x.1 + 8 + x.2.factorial) + S x.1 +
      (9 * β x.1 + (F (S x.1 + 16 * β x.1 + x.2)).factorial)) := by
    generalize number_field_degree_bound_5 = p at this ⊢
    fun_prop
  refine ⟨fun n k => Q (number_field_degree_bound_5 (β n + 8 + k.factorial) + S n + (9 * β n + (F (S n + 16 * β n + k)).factorial)),
    hH, fun n k K _ A σ U t u hb hA hK good x Ω ⟨h_mem_2487, N, hN, ker, exp⟩ => ?_⟩
  obtain ⟨W, j, factor, low, eve_101, span⟩ := s n K A σ U t u hb hA hK good x
  have inside := f _ _ (S n + 16 * β n + k) _ W j Ω (by omega) factor eve_101 (span.mono (by omega))
    ⟨h_mem_2487, N, hN, ker, fun v wed_100 => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S n + 16 * β n))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v wed_100) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := approximate_translation_weight_bound K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := abelian_uniformization_of_dimension (A := commuting_span_involution_bound A) (g := Eff_100.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_mem_2487 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := frobenius_lift_bound (n := β n + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.bounded_doubled_coordinates k₀ r)
    (by omega) k₀ le_add_self fun _ => B.affine_lie_morphism_of_torsion_fixed k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside)

end NumberFieldEmbeddings_1
