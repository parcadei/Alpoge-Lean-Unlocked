import P.IntegralMatrixWitness_M04338
import P.MemBinaryPadicWeightFiltrationOfLe_M92024
import P.ExistsHomogeneousExtension_M28046
import P.GrowthDualityHypothesesOfSizeBounds_M14147

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open w_arith Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

private theorem integral_polynomial_model_property : IntegralPolynomialModel.polynomial_tower_condition := PolynomialDegreeBounds_1.growth_duality_hypotheses_of_size_bounds

private theorem witt_polynomial_denominator_bound (growth_duality_hypotheses_of_size_bounds : IntegralPolynomialModel.polynomial_tower_condition) {n : ℕ} (N : ℕ) (hn : 0 < n) (k κ a b
    : ℕ)
    (hb : b = a * (N + κ + 2 * k + 1) + 1) (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K]
    [CharP K p] [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ) (hden : den.totalDegree ≤ N)
    (hnum : ∀ l, (num l).totalDegree ≤ N) (h_loc_16210 : IntegralPolynomialModel.sum_variable_polynomial p K n (β := β) den ≠ 0)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (extended_function_family : height_bound_with_error.is_adapted_family.witt_polynomial_weight_bound p K n den num e u τ γ κ k) :
    height_bound_with_error.is_adapted_family.weighted_witt_fraction_bound p K n den num e u τ (a * γ + t₀ * (((n * N + N + 1) * 1 : ℕ) : ℝ)) a a κ
      (n * (b - 1) + n + a) (b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  classical
  obtain ⟨m, P, R, A, h, hPR, log_height_linear_family, hhom, hY⟩ := extended_function_family
  obtain ⟨h_arg_253, -, -, h_loc_8750, -⟩ := growth_duality_hypotheses_of_size_bounds p K n
  obtain ⟨T, h_arg_6821, pol_110, h_loc_24393, h_arg_1323⟩ := h_arg_253 α β den num N 1 hn one_pos hden hnum h_loc_16210
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := IntegralPolynomialModel.sum_variable_polynomial p K n (β := β) den with h_arg_1973
  set H : IntegralPolynomialModel.polynomial_coordinate_index K n (α ⊕ β) := disjoint_average_norm_dist_bounds p _ K (rename
      (fun s => Sum.inl (e s)) h) with h_arg_11003
  set filtration_height_data : IntegralPolynomialModel.polynomial_coordinate_index K n (α ⊕ β) := IntegralPolynomialModel.left_variable p K n (β := β) u with
      hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have bounded_field_representation_one : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 :=
      fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 N := height_bound_with_error.is_adapted_family.sum_coordinate_of_degree_le hn hden
  have hH : H ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := homogeneous_transform_mem (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn)
      (hhom.rename_isHomogeneous (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact mem_iff_support_weight_le.2 fun c hc => le_of_eq (mem_weighted_polynomial_subspace_iff.1 h1 c hc)
  have h_mem_234 : filtration_height_data ∈ weight_filtration_1 p
      (fun _ : α ⊕ β => n) K 1 1 := height_bound_with_error.is_adapted_family.generator_mem_weight_filtration_2 hn (Sum.inl u : α ⊕ β)
  have h_loc_21427 : ∀ x : IntegralPolynomialModel.polynomial_coordinate_index K n α, x ∈ weight_filtration_1 p _ K 1 (a * k) →
      IntegralPolynomialModel.torus_approximation_of_linear_maps p K n Sum.inl x ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 (a * k) :=
    fun x hx => (h_loc_8750 Sum.inl Sum.inl_injective).1 1 _ x hx
  have h_mem_1604 : ∀ x : IntegralPolynomialModel.polynomial_coordinate_index K n (α ⊕ β), x ∈ weight_filtration_1 p _ K 1 (a * k) → T x ∈ weight_filtration_1 p _ K 1
      k' := fun x hx =>
    height_bound_with_error.is_adapted_family.mem_binary_padic_weight_filtration_of_le (h_loc_24393 1 1 _ x zero_le_one bounded_field_representation_one hx) (by
      have h1 : a * k + (n * N + N + 1) * 1 ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith)
  let 𝒳 : Submodule K (IntegralPolynomialModel.polynomial_coordinate_index K n (α ⊕ β)) :=
      Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have h_le_1422 : ∀ c : ℕ, IntegralPolynomialModel.witt_coordinate_submodule p K n ((1 : ℕ) : ℝ) c (IntegralPolynomialModel.right_witt_coordinate_lift p K n
      den num) =
      associated_submodule_2 p K n c (IntegralPolynomialModel.right_witt_coordinate_lift p K n den num) :=
    fun c => by simp only [IntegralPolynomialModel.witt_coordinate_submodule, associated_submodule_2, Nat.cast_one]
  refine ⟨𝒳, ?_, ?_, ?_, h, log_height_linear_family, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact h_mem_1604 _ (height_bound_with_error.is_adapted_family.fin_prod_mem_weight_filtration _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact h_loc_24393 τ t₀ _ _ ht₀ hτ (height_bound_with_error.is_adapted_family.fin_prod_mem_weight_filtration _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - filtration_height_data ^ a * B) ∈
          associated_submodule_2 p K n k' (IntegralPolynomialModel.right_witt_coordinate_lift p K n den num) * weight_filtration_1 p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), h_mem_1604 _ (height_bound_with_error.is_adapted_family.fin_prod_mem_weight_filtration _
          fun j => (hPR (f j)).2.2.1), ?_⟩
      have h_mem_816 := height_bound_with_error.is_adapted_family.flag_relation_of_common_factor (den := den) (num := num) (fun j => P (f j))
          (fun j => R (f j)) filtration_height_data
        fun j => (hPR (f j)).2.2.2.2
      have exists_weighted_homogeneous_monic_relation : ∏ j, P (f j) - filtration_height_data ^ a * ∏ j, R (f j) ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (height_bound_with_error.is_adapted_family.mem_binary_padic_weight_filtration_of_le (height_bound_with_error.is_adapted_family.fin_prod_mem_weight_filtration _
            fun j => (hPR (f j)).2.1) ?_)
          (height_bound_with_error.is_adapted_family.mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_mem_234 a)
              (height_bound_with_error.is_adapted_family.fin_prod_mem_weight_filtration _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := h_arg_1323 b _ hb1 exists_weighted_homogeneous_monic_relation h_mem_816
      rw [h_le_1422] at hT
      have h_mem_380 : T (∏ j, P (f j) - filtration_height_data ^ a * ∏ j, R (f j)) =
          T (∏ j, P (f j)) - filtration_height_data ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, height_bound_with_error.is_adapted_family.left_coordinate_apply, ← map_pow, h_arg_6821]
      rw [h_mem_380] at hT
      have hmul := height_bound_with_error.is_adapted_family.mul_mem_mul_weight_filtration hT (pow_mem_weight_filtration_4 hD (n + a))
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - filtration_height_data ^ a * T (∏ j, R (f j))) * D ^ (n + a) =
          D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - filtration_height_data ^ a * T (∏ j, R (f j))) := by ring
      rw [heq] at hmul
      refine height_bound_with_error.is_adapted_family.filtration_product_le _ (by rw [hk']; omega) ?_ hmul
      have h1 : b + n * N * b + (a + n) * N ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact gen f
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨B₁, hB₁, h₁⟩ := hx
      obtain ⟨B₂, hB₂, h₂⟩ := hy
      refine ⟨B₁ + B₂, add_mem hB₁ hB₂, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (x + y - filtration_height_data ^ a * (B₁ + B₂)) =
          D ^ (n * (b - 1) + n + a) * (x - filtration_height_data ^ a * B₁) + D ^ (n * (b - 1) + n + a) *
              (y - filtration_height_data ^ a * B₂) := by ring
      rw [e]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (c • x - filtration_height_data ^ a * (c • B)) =
          c • (D ^ (n * (b - 1) + n + a) * (x - filtration_height_data ^ a * B)) := by
        simp only [Algebra.smul_def]
        ring
      rw [e]
      exact Submodule.smul_mem _ c h₁
  · set Y : IntegralPolynomialModel.polynomial_coordinate_index K n (α ⊕ β) := ∑ i, IntegralPolynomialModel.torus_approximation_of_linear_maps p K n Sum.inl (A i) * P i
      with h_loc_21456
    have h_loc_20638 : Y ^ a = ∑ f : Fin a → Fin m, IntegralPolynomialModel.torus_approximation_of_linear_maps p K n Sum.inl (∏ j, A (f j)) * ∏ j, P
        (f j) := by
      rw [h_loc_21456, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => IntegralPolynomialModel.torus_approximation_of_linear_maps p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
    have h_mem_816 : IntegralPolynomialModel.vanishes_on_witt_graph p K n den num ((D * H) ^ a - Y ^ a) :=
        height_bound_with_error.is_adapted_family.flag_vanishing_difference_pow a hY
    have h_le_4947 : Y ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => mul_mem_weight_filtration_add_2
          ((h_loc_8750 Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have exists_weighted_homogeneous_monic_relation : (D * H) ^ a - Y ^ a ∈ weight_filtration_1 p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (height_bound_with_error.is_adapted_family.mem_binary_padic_weight_filtration_of_le (pow_mem_weight_filtration_4 (mul_mem_weight_filtration_add_2 hD hH) a) ?_)
          (height_bound_with_error.is_adapted_family.mem_binary_padic_weight_filtration_of_le (pow_mem_weight_filtration_4 h_le_4947 a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := h_arg_1323 b _ hb1 exists_weighted_homogeneous_monic_relation h_mem_816
    rw [h_le_1422] at hT
    have h_loc_20087 : (D * H) ^ a = IntegralPolynomialModel.torus_approximation_of_linear_maps p K n Sum.inl
        (((IntegralPolynomialModel.witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * disjoint_average_norm_dist_bounds p _ K
            (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (h_loc_8750 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename,
          ← height_bound_with_error.is_adapted_family.sum_coordinate_data_of_denominator]
      rfl
    have h_loc_21371 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), h_loc_20087, h_arg_6821, pol_110, ← h_loc_20087]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m,
        IntegralPolynomialModel.torus_approximation_of_linear_maps p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [h_loc_20638, map_sum]
      exact Finset.sum_congr rfl fun f _ => h_arg_6821 _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) *
              (D ^ (n * (b - 1)) * IntegralPolynomialModel.torus_approximation_of_linear_maps p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, h_loc_21371, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m, D ^ (n * (b - 1)) *
          (IntegralPolynomialModel.torus_approximation_of_linear_maps p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) = ∑ f : Fin a → Fin
              m,
              T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * IntegralPolynomialModel.torus_approximation_of_linear_maps p K n Sum.inl (∏ j, A (f
                  j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        associated_submodule_2 p K n k' (IntegralPolynomialModel.right_witt_coordinate_lift p K n den num) * weight_filtration_1 p _ K 1 k' ≤
        (𝒳 ⊔ associated_submodule_2 p K n k' (IntegralPolynomialModel.right_witt_coordinate_lift p K n den num)) * _) ?_
      refine height_bound_with_error.is_adapted_family.filtration_product_le _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine height_bound_with_error.is_adapted_family.mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hD _)
          (h_loc_21427 _ (height_bound_with_error.is_adapted_family.fin_prod_mem_weight_filtration _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith

private theorem pow_le_siegel_generator_step {A : ℕ} {G G' : ℕ → ℕ} (hG : SiegelGeneratorStep A G G') (x : ℕ) :
    (A + x + 2) ^ 9 ≤ G' x := by
  have h_le_3110 : ∀ y, (A + y + 2) ^ (A + 10) ^ 2 ≤ G y := hG.1.2
  have hpos : (A + 10) ^ 2 ≠ 0 := by positivity
  have local_valuation_transfer_of_variable_family : id ≤ G := fun y =>
    (Nat.le_add_left y A).trans ((Nat.le_succ _).trans ((Nat.le_succ _).trans
      ((Nat.le_self_pow hpos _).trans (h_le_3110 y))))
  have h_loc_9582 : x ≤ G^[8] x := Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 8 x
  have h_loc_102 : G x ≤ G^[9] x := by
    rw [Function.iterate_succ_apply']
    exact hG.1.1 h_loc_9582
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 9 ≤ (A + 10) ^ 2 :=
    (by norm_num : 9 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (Nat.le_add_left 10 A) 2)
  calc (A + x + 2) ^ 9 ≤ (A + x + 2) ^ (A + 10) ^ 2 := Nat.pow_le_pow_right (by omega) parabolic_lie_automorphism_exp_of_nilpotent_ad
    _ ≤ G x := h_le_3110 x
    _ ≤ G^[9] x := h_loc_102
    _ ≤ G' x := hG.2 x

private theorem quartic_le_ninth_power {S : ℕ} (hS : 2 ≤ S) :
    4 * S ^ 4 + 5 * S ^ 3 + 10 * S ^ 2 + 4 * S + 2 ≤ S ^ 9 := by
  have h1 : 1 ≤ S := by omega
  have h2 : S ≤ S ^ 2 := by nlinarith
  have h3 : S ^ 2 ≤ S ^ 3 := by nlinarith
  have h4 : S ^ 3 ≤ S ^ 4 := by nlinarith
  have h5 : 32 ≤ S ^ 5 := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ S ^ 5 := Nat.pow_le_pow_left hS 5
  have h_loc_102 : S ^ 9 = S ^ 4 * S ^ 5 := by ring
  have h_loc_2751 : 1 ≤ S ^ 4 := by nlinarith
  rw [h_loc_102]
  nlinarith

theorem IntegralMatrixEstimates.integral_polynomial_matrix_witness : IntegralMatrixWitness ArithmeticPolynomials.weighted_witt_fraction_bound_transfer := by
  intro A G G' hG n N hn
  refine ⟨(n * N + N + 1) * 1, ?_, fun k κ a => ?_⟩
  · refine le_trans ?_ (pow_le_siegel_generator_step hG (n + N))
    have hS : 2 ≤ A + (n + N) + 2 := by omega
    have hq := quartic_le_ninth_power hS
    have hn' : n ≤ A + (n + N) + 2 := by omega
    have hN' : N ≤ A + (n + N) + 2 := by omega
    have hm : n * N ≤ (A + (n + N) + 2) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul hn' hN'
    nlinarith
  refine ⟨n * (a * (N + κ + 2 * k + 1) + 1 - 1) + n + a,
    (a * (N + κ + 2 * k + 1) + 1) + n * N * (a * (N + κ + 2 * k + 1) + 1) + (a + n) * N + a * k +
      (n * N + N + 1) * 1, ?_, fun p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum h_loc_16210 hτ extended_function_family =>
      witt_polynomial_denominator_bound integral_polynomial_model_property N hn k κ a _ rfl p K α β σ den num e u τ γ t₀ hden hnum
        h_loc_16210 hτ extended_function_family⟩
  refine le_trans ?_ (pow_le_siegel_generator_step hG (n + N + k + κ + a))
  set S := A + (n + N + k + κ + a) + 2 with h_loc_17124
  have hS : 2 ≤ S := by omega
  have hnS : n ≤ S := by omega
  have h_le_7064 : N ≤ S := by omega
  have h_mem_802 : k ≤ S := by omega
  have h_loc_18710 : κ ≤ S := by omega
  have haS : a ≤ S := by omega
  rw [Nat.add_sub_cancel]
  calc n * (a * (N + κ + 2 * k + 1)) + n + a +
        ((a * (N + κ + 2 * k + 1) + 1) + n * N * (a * (N + κ + 2 * k + 1) + 1) + (a + n) * N +
          a * k + (n * N + N + 1) * 1)
      ≤ S * (S * (S + S + 2 * S + 1)) + S + S +
        ((S * (S + S + 2 * S + 1) + 1) + S * S * (S * (S + S + 2 * S + 1) + 1) + (S + S) * S +
          S * S + (S * S + S + 1) * 1) := by gcongr
    _ = 4 * S ^ 4 + 5 * S ^ 3 + 10 * S ^ 2 + 4 * S + 2 := by ring
    _ ≤ S ^ 9 := quartic_le_ninth_power hS

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
