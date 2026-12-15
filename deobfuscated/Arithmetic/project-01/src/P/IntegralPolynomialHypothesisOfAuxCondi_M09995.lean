import P.SpecializeRenameEqAevalMap_M04844

set_option autoImplicit false
noncomputable section
namespace MatrixSubmoduleGeometry
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem congruent_iff_eq_add_smul {N : ℤ} {x y : Matrix ι ι ℤ} : congruent_at_prime N x y ↔ ∃ m : Matrix ι ι ℤ, x = y + N • m := by
  refine ⟨fun h => ?_, fun ⟨m, h⟩ i j => ⟨m i j, by simp [h]⟩⟩
  choose m hm using h
  exact ⟨of m, Matrix.ext fun i j => (sub_eq_iff_eq_add'.1 (hm i j))⟩

theorem congruent_intertwiner_mul {N : ℤ} {u v x y z : Matrix ι ι ℤ} (h : congruent_at_prime N (v * x) (y * v)) (h' : congruent_at_prime N (u * y) (z * u)) :
    congruent_at_prime N (u * v * x) (z * (u * v)) := by
  obtain ⟨m, h⟩ := congruent_iff_eq_add_smul.1 h
  obtain ⟨m', h'⟩ := congruent_iff_eq_add_smul.1 h'
  refine congruent_iff_eq_add_smul.2 ⟨u * m + m' * v, ?_⟩
  rw [mul_assoc, h, mul_add, ← mul_assoc, h', add_mul, smul_add, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
  abel

theorem integral_trace_on_closure {S : Set (Matrix ι ι ℤ)} {y : Matrix ι ι ℚ} (h : ∀ a ∈ S, ∃ z : ℤ, (y * pairing_condition_of_abs_det_le a).trace = z) :
    ∀ a ∈ AddSubgroup.closure S, ∃ z : ℤ, (y * pairing_condition_of_abs_det_le a).trace = z := by
  intro a ha
  induction ha using AddSubgroup.closure_induction with
  | mem a ha => exact h a ha
  | zero => exact ⟨0, by simp [pairing_condition_of_abs_det_le]⟩
  | add a b _ _ p q =>
    obtain ⟨z, p⟩ := p
    obtain ⟨w, q⟩ := q
    exact ⟨z + w, by rw [determinant_bound_add, mul_add, trace_add, p, q, Int.cast_add]⟩
  | neg a _ p =>
    obtain ⟨z, p⟩ := p
    exact ⟨-z, by rw [matrix_bound_neg, mul_neg, trace_neg, p, Int.cast_neg]⟩

omit [Fintype ι] in
theorem map_matrix_unit (i j : ι) : pairing_condition_of_abs_det_le (single i j 1) = single i j 1 := by
  ext a b
  simp [pairing_condition_of_abs_det_le, single]

theorem ideal_point_of_divisibility {U : Submodule ℚ (Matrix ι ι ℚ)} {q R : ℕ} (h : polynomial_ideal_point_set_condition (U : Set (Matrix ι ι ℚ)) q) (local_pair_relation : 0 < R)
    (H : ∀ x, pairing_condition_of_abs_det_le x ∈ U → (∀ y, pairing_condition_of_abs_det_le y ∈ U → (q : ℤ) ∣ (x * y).trace) → ∀ i j, (q : ℤ) ∣ R * x i j) :
    polynomial_ideal_point_set_condition (U : Set (Matrix ι ι ℚ)) R := by
  refine ⟨local_pair_relation, fun A => ?_⟩
  obtain ⟨B, hB, h2⟩ := h.2 A
  have q0 : (q : ℚ) ≠ 0 := by exact_mod_cast h.1.ne'
  choose m hm using H B hB fun y hy => ⟨(A * y).trace, by
    have := h2 _ hy
    rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, ← coordinate_map_mul_vec, ← coordinate_map_mul_vec, matrix_action_eq_arithmetic_action_2, matrix_action_eq_arithmetic_action_2, smul_eq_mul,
      sub_eq_zero] at this
    exact_mod_cast this.symm⟩
  have e : pairing_condition_of_abs_det_le (of m) = ((R : ℚ) / q) • pairing_condition_of_abs_det_le B := by
    ext i j
    have : (R : ℚ) * B i j = q * m i j := by exact_mod_cast hm i j
    simp only [pairing_condition_of_abs_det_le, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this
  refine ⟨of m, e ▸ U.smul_mem _ hB, fun Y hY => ?_⟩
  rw [e, show (R : ℚ) • pairing_condition_of_abs_det_le A = ((R : ℚ) / q) • (q : ℚ) • pairing_condition_of_abs_det_le A by rw [smul_smul, div_mul_cancel₀ _ q0], ← smul_sub,
    Matrix.smul_mul, trace_smul, h2 Y hY, smul_zero]

theorem matrix_coordinate_transfer {C : Submodule ℚ (Matrix ι ι ℚ)} {pr : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ} {δ : ℕ} {Y : ℝ}
    (δ0 : 0 < δ) (m1 : ∀ x, pr x ∈ C) (dot_product_singleton_words : ∀ x ∈ C, pr x = x)
    (number_field_polynomial_data_2 : ∀ i j a b, δ * |(pr (single i j 1) a b : ℝ)| ≤ Y)
    (H : ∀ i j a b, ∃ z : ℤ, δ * pr (single i j 1) a b = z) : projective_point_field_condition (C : Set (Matrix ι ι ℚ)) Y := by
  intro x hx
  choose z hz using H
  rw [← dot_product_singleton_words x hx, matrix_eq_sum_single x]
  simp only [map_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  rw [show single i j (x i j) = (x i j / δ) • (δ : ℚ) • single i j (1 : ℚ) by
    rw [smul_smul, div_mul_cancel₀ _ (by positivity), smul_single, smul_eq_mul, mul_one], map_smul, map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨C.smul_mem _ (m1 _), of (z i j), Matrix.ext (hz i j),
    fun a b => le_of_eq_of_le ?_ (number_field_polynomial_data_2 i j a b)⟩)
  rw [of_apply, show (z i j a b : ℝ) = δ * (pr (single i j 1) a b : ℝ) by exact_mod_cast (hz i j a b).symm,
    abs_mul, Nat.abs_cast]

theorem integral_polynomial_hypothesis_of_aux_conditions (c0 : uniformized_torsion_subgroup) (map_zeta_ratio_inv_action : rational_matrix_subspace_power_bounds) (determinant_product_equations_of_fintype : polynomial_identity_property_1) (height_one_prime_weight : number_field_subextension_property_1) (e2 : double_block_equiv) (spe_100 : indexed_polynomial_row) (finite_prime_condition_of_max_valuation_diff : finitary_prime_condition) : integral_polynomial_hypothesis := by
  intro ι _ _
  obtain ⟨a1, map_zeta_ratio_inv_action⟩ := map_zeta_ratio_inv_action ι
  obtain ⟨a2, determinant_product_equations_of_fintype⟩ := determinant_product_equations_of_fintype ι
  obtain ⟨c, height_one_prime_weight⟩ := height_one_prime_weight ι
  obtain ⟨a3, spe_100⟩ := spe_100 ι
  obtain ⟨le_one_sub_inv_mul, finite_prime_condition_of_max_valuation_diff⟩ := finite_prime_condition_of_max_valuation_diff ι
  refine ⟨(a3 + le_one_sub_inv_mul + 2) * a2 + (c.factorial + (a3 + (a3 + le_one_sub_inv_mul + 2) * a1)) * c, ?_⟩
  intro E J θ k _ η X 𝔫 q T D hE first_variable_not_mem_ideal blo_104 pf mt exi_145 G
  obtain ⟨C, env⟩ := e2 ι E J T.cont_diff_and_polynomial_of_linear_generators
  obtain ⟨pr, e, e0, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22, linear_independence_eq⟩ := finite_prime_condition_of_max_valuation_diff E J X C T.cont_diff_and_polynomial_of_linear_generators hE first_variable_not_mem_ideal blo_104 env
  have q0 := exi_145.1
  obtain ⟨𝒰, hU⟩ : ∃ 𝒰 : Set (Matrix ι ι ℤ), ∀ u, u ∈ 𝒰 ↔ (IsCoprime u.det q ∧
    integral_matrix_level_condition (𝔫 : Set (Matrix ι ι ℚ)) q u) ∧ real_matrix_level_condition J (e * (e * q)) u := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨δ, δ0, hδ, H⟩ := spe_100 E J θ k η X C (AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m)) (e * q)
    T D hE first_variable_not_mem_ideal blo_104 env (by positivity) (fun z => AddSubgroup.subset_closure (.inr ⟨z, rfl⟩))
    (AddSubgroup.subset_closure (.inl ((hU 1).2 ⟨⟨by simp [isCoprime_one_left], fun x hx =>
      ⟨x, hx, fun i j => by simp⟩⟩, fun ψ _ i j => by simp⟩))) fun σ hσ N is_compatible_lie_extension => by
      have p : 0 < e * (e * q) := by positivity
      obtain ⟨u, eventually_one_le_weighted_norm_sq, u1, mem_subfield_of_algebraic_sequence⟩ := G σ hσ (N * (e * (e * q))) (by positivity)
      have d1 : (e * (e * q) : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N, by push_cast; ring⟩
      have d2 : (q : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N * e * e, by push_cast; ring⟩
      have u0 := ((c0 ι E θ σ u _ (by positivity)).2 T.cont_diff_and_polynomial_of_linear_generators.exists_universal_support_polynomial eventually_one_le_weighted_norm_sq).of_isCoprime_of_dvd_right
        ((d2.pow two_ne_zero).mul_left 2)
      refine ⟨u, (c0 ι E θ σ u N is_compatible_lie_extension).1 _ p eventually_one_le_weighted_norm_sq, fun a ha => ?_⟩
      refine (AddSubgroup.mem_comap (f := AddMonoidHom.mulLeft u)).1 ((AddSubgroup.closure_le _).2 ?_ ha)
      rintro v (wed_100 | ⟨m, rfl⟩)
      · obtain ⟨⟨v0, v1⟩, v2⟩ := (hU v).1 wed_100
        refine AddSubgroup.subset_closure (.inl ((hU (u * v)).2 ⟨⟨det_mul u v ▸ u0.mul_left v0, fun x hx => ?_⟩,
          fun ψ h => congruent_intertwiner_mul (v2 ψ h) fun i j => d1.trans (u1 ψ h i j)⟩))
        obtain ⟨y, hy, h1⟩ := v1 x hx
        obtain ⟨z, hz, h2⟩ := mem_subfield_of_algebraic_sequence y hy
        exact ⟨z, hz, congruent_intertwiner_mul h1 fun i j => d2.trans (h2 i j)⟩
      · exact AddSubgroup.subset_closure (.inr ⟨u * m, (Matrix.mul_smul u _ m).symm⟩)
  clear spe_100 finite_prime_condition_of_max_valuation_diff G
  have K : ∀ (l : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (lᵀ * E * u).trace) →
      ∀ a ∈ AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m),
        ∃ z : ℤ, ((pr ((r : ℚ)⁻¹ • pairing_condition_of_abs_det_le l))ᵀ * pairing_condition_of_abs_det_le E * pairing_condition_of_abs_det_le a).trace = z := fun l r aeval_eq_zero_iff_of_prime_relation hl => integral_trace_on_closure fun a ha => by
    have tendsto_inv_pow_at_top_zero : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos aeval_eq_zero_iff_of_prime_relation q0).ne'
    have h_loc_7113 : (r : ℤ) ∣ q := by exact_mod_cast aeval_eq_zero_iff_of_prime_relation
    obtain ⟨b, hb, z, hz⟩ : ∃ b, pr (pairing_condition_of_abs_det_le a) = pairing_condition_of_abs_det_le b ∧ (r : ℤ) ∣ (lᵀ * E * b).trace := by
      obtain ha | ⟨m, rfl⟩ := ha
      · obtain ⟨m, hm⟩ := linear_independence_eq _ a ((hU a).1 ha).2
        refine ⟨_, hm, ?_⟩
        rw [mul_add, trace_add, Matrix.mul_smul, trace_smul]
        exact (hl a ha).add ((h_loc_7113.mul_left _).mul_right _)
      · obtain ⟨z, hz⟩ := core_condition_22 m
        refine ⟨(q : ℤ) • z, ?_, ?_⟩
        · beta_reduce
          rw [← natCast_zsmul, matrix_cast_smul, matrix_cast_smul, map_smul, ← hz, smul_smul]
          push_cast
          rw [mul_comm]
        · rw [Matrix.mul_smul, trace_smul]
          exact h_loc_7113.mul_right _
    refine ⟨z, ?_⟩
    rw [ad_cube_apply_eq_ad_apply, hb, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, show (pairing_condition_of_abs_det_le l)ᵀ = pairing_condition_of_abs_det_le lᵀ from rfl,
      ← coordinate_map_mul_vec, ← coordinate_map_mul_vec, matrix_action_eq_arithmetic_action_2, hz, smul_eq_mul]
    push_cast
    field_simp
  replace H : ∀ (x : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (u * x).trace) → ∀ y,
      ∃ z : ℤ, δ * (pairing_condition_of_abs_det_le x * pr (pairing_condition_of_abs_det_le y)).trace = r * z := fun x r aeval_eq_zero_iff_of_prime_relation hx y => by
    have tendsto_inv_pow_at_top_zero : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos aeval_eq_zero_iff_of_prime_relation q0).ne'
    have ex : (-(x * E))ᵀᵀ * E = x := by rw [transpose_transpose, neg_mul, mul_assoc, hE.1, mul_neg, mul_one, neg_neg]
    obtain ⟨z, hz⟩ := H _ (m1 _) _ (m1 _) (K (-(x * E))ᵀ r aeval_eq_zero_iff_of_prime_relation fun u hu => by
      rw [ex, trace_mul_comm]
      exact hx u hu) (K y 1 (one_dvd q) fun u _ => by simp)
    refine ⟨z, ?_⟩
    rw [ad_cube_apply_eq_ad_apply, dot_product_singleton_words _ (m1 _), transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul,
      show (pairing_condition_of_abs_det_le (-(x * E))ᵀ)ᵀ = pairing_condition_of_abs_det_le (-(x * E))ᵀᵀ from rfl, ← coordinate_map_mul_vec, ex, Nat.cast_one, inv_one, one_smul,
      smul_eq_mul] at hz
    rw [← hz]
    field_simp
  clear K
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have eta_pos := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  have elimination_ideal : X + 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  generalize Module.finrank ℚ k + η + X + 2 = p at p2 elimination_ideal hδ ⊢
  have period_series_value := matrix_coordinate_transfer (C := Subalgebra.toSubmodule C) (Y := p ^ (a3 + le_one_sub_inv_mul)) δ0 m1 dot_product_singleton_words (fun i j a b => by
      rw [pow_add]
      exact mul_le_mul hδ ((number_field_polynomial_data_2 i j a b).trans (pow_le_pow_left₀ (by linarith) elimination_ideal _)) (abs_nonneg _) (by positivity))
    fun i j a b => by
      simpa [map_matrix_unit, trace_single_mul] using H (single b a 1) 1 (one_dvd q) (fun u _ => by simp) (single i j 1)
  have self_adjoint_lie_projection_reindex : ∀ n, (p ^ (a3 + le_one_sub_inv_mul) + 2) ^ n ≤ p ^ ((a3 + le_one_sub_inv_mul + 2) * n) := fun n => by
    have : 1 ≤ p ^ (a3 + le_one_sub_inv_mul) := one_le_pow₀ (by linarith)
    rw [pow_mul, pow_add p _ 2]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (p - 2)]) n
  obtain ⟨N, bounded_relation_complexity_of_projection, hN⟩ := (map_zeta_ratio_inv_action _ _ (by positivity) period_series_value).2 env.nd
  have is_compatible_lie_extension := bounded_relation_complexity_of_projection.1
  refine ⟨(determinant_product_equations_of_fintype _ (by positivity)).1 _ _ ((self_adjoint_lie_projection_reindex a2).trans (pow_le_pow_right₀ (by linarith) (by omega))) ?_,
    (c.factorial * (δ * N)) ^ c, ideal_point_of_divisibility (U := 𝔫.toSubmodule) exi_145 (by positivity)
      (height_one_prime_weight 𝔫 q _ 𝒰 pf q0 (by positivity) (fun u hu => ((hU u).1 hu).1) fun r aeval_eq_zero_iff_of_prime_relation x hx h i j => ?_), ?_⟩
  · rw [env.exists_common_valuation_denominator]
    exact ((determinant_product_equations_of_fintype _ (by positivity)).2.2 _ ⊥ period_series_value fun x hx => hx ▸ Submodule.zero_mem _).2.2
  · obtain ⟨B, hB, h2⟩ := bounded_relation_complexity_of_projection.2 (single j i 1)
    obtain ⟨z, hz⟩ := H x r aeval_eq_zero_iff_of_prime_relation h B
    have := h2 _ (env.mt _ (mt _ hx))
    rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, map_matrix_unit, trace_single_mul, sub_eq_zero] at this
    rw [dot_product_singleton_words _ hB, trace_mul_comm, ← this] at hz
    simp only [pairing_condition_of_abs_det_le, map_apply, smul_eq_mul, one_mul, ← mul_assoc] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  · push_cast
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul, pow_add, pow_add]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (nat_cast_le_pow_of_two_le_1 p2 _) (mul_le_mul hδ (hN.trans (self_adjoint_lie_projection_reindex a1))
      (by positivity) (by positivity)) (by positivity) (by positivity)) c

end MatrixSubmoduleGeometry
