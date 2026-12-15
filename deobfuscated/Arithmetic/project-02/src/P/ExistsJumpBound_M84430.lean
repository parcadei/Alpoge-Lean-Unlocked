module
public import P.UniformBasisBound_M84485
public import P.UniformBasisBound_M24525
public import P.LeJumpOfLeIterate_M54223
public import P.ExistsJumpBound_M07362

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {G : ℕ → ℕ} {hT : FramePoleHypotheses} {s : WeightedBasisData} {d b : ℕ} {Ω : Type}

private theorem local_height_family_estimate (V : LocalHeightFamily hT s d Ω) {δ M : ℝ} {C R A : ℕ} (hδ : 0 < δ)
    (hC : ∀ o (i j : Fin s.β.r), (field_weight_filtration (V.X o).F (V.J o)).size ((V.C o).a j - (V.C o).a i) ≤ C)
    (hM : V.eventually_transfer_to_alg_closed_fields ≤ M) (hlo_118 : 0 < R)
    (h_loc_5254 : 2 * ((s.β.r * s.β.r : ℕ) : ℝ) * (d * C) * (192 * ((8 * s.σ.g - 8 : ℕ) : ℝ)) ≤ R * δ)
    (hA : 16 * ((8 * s.σ.g - 8 : ℕ) : ℝ) * M / δ ≤ A) (o : Ω)
    (hsize : (V.X o).size ≤ δ / (192 * ((8 * s.σ.g - 8 : ℕ) : ℝ)) / (d + 2) * V.J o) :
    ∃ U q : ℕ, (V.C o).LocalSeparationBounds (V.lam o) (δ * V.J o) R A U q := by
  classical
  set n : ℕ := 8 * s.σ.g - 8 with h_arg_13580
  have h_le_6519 : (8 : ℝ) ≤ n := by
    have := s.σ.two_le
    exact_mod_cast (by omega : 8 ≤ n)
  have hn : (0 : ℝ) < n := by linarith
  have hnN : 8 ≤ n := by exact_mod_cast h_le_6519
  let μ := {p : Fin s.β.r × Fin s.β.r // p.1 ≠ p.2}
  obtain ⟨D, h_arg_7868⟩ : ∃ D : ℝ, D = δ / (192 * n) := ⟨_, rfl⟩
  have hD : 0 < D := by rw [h_arg_7868]; positivity
  rw [← h_arg_7868] at hsize
  obtain ⟨K, h_arg_5142⟩ : ∃ K : ℝ, K = 2 * Fintype.card μ * (d * C) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [h_arg_5142]; positivity
  have hR : (0 : ℝ) < R := by exact_mod_cast hlo_118
  have h_loc_5254 : K ≤ R * D := by
    have hμ : (Fintype.card μ : ℝ) ≤ ((s.β.r * s.β.r : ℕ) : ℝ) := by
      exact_mod_cast (Fintype.card_subtype_le _).trans (by simp)
    rw [h_arg_5142, h_arg_7868, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc 2 * (Fintype.card μ : ℝ) * (d * C) * (192 * n)
        ≤ 2 * ((s.β.r * s.β.r : ℕ) : ℝ) * (d * C) * (192 * n) := by gcongr
      _ ≤ R * δ := h_loc_5254
  have hJ1 : 1 ≤ V.J o := V.one_le_log_norm_discr_sum o
  have homogeneous_pred := V.log_lambda_le o
  generalize h_arg_1284 : V.J o = J at *
  have h_loc_7538 : 1 ≤ D / (d + 2) * J := (V.X o).one_le_prod_max_abs_1.trans hsize
  have hd : (0 : ℝ) < d := by
    have := real_cast_finrank_rat_pos (F := (V.X o).F)
    rwa [(V.X o).finrank_eq] at this
  have h_loc_16021 : (0 : ℝ) ≤ J := by linarith
  have h2D : 2 * (D / (d + 2)) ≤ D := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [mul_nonneg hd.le hD.le]
  let y : μ → (V.X o).F := fun m => (V.C o).a m.1.2 - (V.C o).a m.1.1
  have hy0 : ∀ m, y m ≠ 0 := fun m => sub_ne_zero.mpr ((V.C o).injective.ne (Ne.symm m.2))
  have hyh : ∀ m, Height.logHeight₁ (y m) ≤ d * C * J := by
    intro m
    have h := field_size_le_iff.mp (hC o m.1.1 m.1.2)
    rw [h_arg_1284, max_eq_right hJ1] at h
    change Height.logHeight₁ (y m) / (Module.finrank ℚ (V.X o).F : ℝ) ≤ C * J at h
    rw [(V.X o).finrank_eq, div_le_iff₀ hd] at h
    linarith
  set S' := (V.X o).S.image FinitePlace.mk with h_arg_2502
  obtain ⟨U, h_loc_10578, -, hUS, h_arg_13045, h_mem_317⟩ :=
    hT.finite_pole_condition (V.X o).F μ y S' (d * (C : ℝ)) J R 1 hlo_118 one_pos hy0 hyh
  have hsum : ∑ w ∈ S', Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ d * (D / (d + 2)) * J := by
    refine (Finset.sum_image_le_of_nonneg fun _ _ => Real.log_natCast_nonneg _).trans ?_
    simp only [FinitePlace.maximalIdeal_mk]
    have hdisc : 0 ≤ Real.log |(discr (V.X o).F : ℝ)| := by
      apply Real.log_nonneg
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero (V.X o).F)
    have log_height_le_of_size_bound := hsize
    simp only [ApproximateRootTranslations.size, prime_set_weight, (V.X o).finrank_eq] at log_height_le_of_size_bound
    have hS : (∑ l ∈ (V.X o).S, Real.log (Ideal.absNorm l.asIdeal)) / d ≤ D / (d + 2) * J := by
      linarith
    rw [div_le_iff₀ hd] at hS
    linarith
  have h_le_8668 : Real.log U ≤ δ * J / (64 * n) := by
    have h1 : 2 * Fintype.card μ * (d * (C : ℝ)) * J / R ≤ D * J := by
      rw [div_le_iff₀ hR, ← h_arg_5142]
      linarith [mul_le_mul_of_nonneg_right h_loc_5254 h_loc_16021]
    have h2 : d * (D / (d + 2)) * J ≤ D * J := by
      have : d * (D / (d + 2)) ≤ D := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith
      exact mul_le_mul_of_nonneg_right this h_loc_16021
    have h3 : Real.log 3 ≤ D * J := by
      have h_loc_24669 : Real.log 3 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith [mul_le_mul_of_nonneg_right h2D h_loc_16021]
    have h4 : δ * J / (64 * n) = 3 * (D * J) := by
      rw [h_arg_7868]; field_simp; ring
    simp only [Nat.cast_one, Real.log_one] at h_mem_317
    linarith
  have h_exists_120 : 4 * ((4 * n : ℕ) : ℝ) * Real.log 2 ≤ δ * J := by
    have exc_100 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h_le_6014 : 2 ≤ D * J := by
      linarith [mul_le_mul_of_nonneg_right h2D h_loc_16021]
    have h_le_1626 : δ * J = 192 * n * (D * J) := by
      rw [h_arg_7868]; field_simp
    push_cast
    rw [h_le_1626]
    linarith [mul_le_mul_of_nonneg_left exc_100 hn.le, mul_le_mul_of_nonneg_left h_le_6014 hn.le]
  obtain ⟨q, rat_norm_inv_two_le_one, h_le_6923, h_le_2393, -⟩ := hT.pole_absolute_value.2 (4 * n) δ J (by omega) h_exists_120
  have h_loc_3603 : δ * J / (16 * n) ≤ Real.log q := by
    have := Real.log_le_log (Real.exp_pos _) h_le_6923
    rw [Real.log_exp] at this
    convert this using 2
    push_cast; ring
  refine ⟨U, q, ?_⟩
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace (V.X o).F))
  refine
    { two_le_scale_1 := ?_
      two_le_prime_pow_succ := rat_norm_inv_two_le_one
      small := fun l hl => ?_
      fil_101 := fun w i j hij => ?_
      pow_le := ?_
      bounded_basis_of_large_gap := fun i => ?_
      local_exponent_sum_sub_correction := ?_ }
  · have h := (h_arg_13045 v).1
    rw [InfinitePlace.map_natCast] at h
    have : 1 < U := by exact_mod_cast h
    omega
  · obtain ⟨h1, h2⟩ := hUS _ (Finset.mem_image_of_mem _ hl)
    exact ⟨h1, fun i j hij => h2 ⟨(i, j), hij⟩⟩
  · have h := (h_arg_13045 w).2 ⟨(i, j), hij⟩
    rwa [InfinitePlace.map_natCast] at h
  · have h : 2 * (4 * n) = 8 * (8 * s.σ.g - 8) := by omega
    rw [← h]
    exact h_le_2393
  · have hl := V.eventually_lambda_pos o i
    have tan_101 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    rw [← Real.exp_log hl, ← Real.exp_log (pow_pos tan_101 A), Real.log_pow, Real.exp_le_exp]
    have h1 : Real.log (V.lam o i) ≤ M * J :=
      (le_abs_self _).trans ((homogeneous_pred i).trans (mul_le_mul_of_nonneg_right hM (by linarith)))
    have h3 : 0 ≤ δ * J / (16 * n) := by positivity
    have h4 : M * J = 16 * n * M / δ * (δ * J / (16 * n)) := by
      field_simp
    calc Real.log (V.lam o i) ≤ M * J := h1
      _ = 16 * n * M / δ * (δ * J / (16 * n)) := h4
      _ ≤ A * Real.log q := mul_le_mul hA h_loc_3603 h3 (by positivity)
  · have h : δ * J / (32 * n) = δ * J / (16 * n) - 2 * (δ * J / (64 * n)) := by
      field_simp; ring
    linarith

theorem LocalHeightFamily.UniformBasisBound.exists_jump_bound (hG : Num_100 G) (hs : s.UniformBasisBound b) (hd : d ≤ b)
    {V : LocalHeightFamily hT s d Ω} (hV : V.UniformBasisBound b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b) :
    ∃ R A : ℕ, R ≤ jump_1 G b ∧ A ≤ jump_1 G b ∧ ∀ o, (jump_1 G b : ℕ) * (V.X o).size ≤ V.J o →
      ∃ U q : ℕ, (V.C o).LocalSeparationBounds (V.lam o) ((m : ℝ)⁻¹ * V.J o) R A U q := by
  set n : ℕ := 8 * s.σ.g - 8 with h_arg_13580
  set r : ℕ := s.β.r with h_arg_1849
  have hg2 := s.σ.two_le
  have hgb := hs.model.prime_matrix_condition_of_siegel_geometry
  have computability_principle_3 : r ≤ b := hs.branch.values
  have hb2 : b + 2 ≤ G^[2] b := hG.step_succ_le_step (hG.step_succ_le_step (hG.hei_100 0 le_rfl))
  set c : ℕ := G^[3] b with h_arg_3144
  have hc : 1000 * (b + 2) ≤ c := hG.mat_101 (hG.thousand_le_majorant b) hb2
  have h4 : c ^ 4 ≤ G^[4] b := hG.pow_le_span_bounded_monomials le_rfl (by omega)
  obtain ⟨R, h_arg_11316⟩ : ∃ R : ℕ, R = 384 * (r * r) * d * (2 * b + 1) * n * m + 1 := ⟨_, rfl⟩
  obtain ⟨A, h_arg_13123⟩ : ∃ A : ℕ, A = 16 * n * b * m := ⟨_, rfl⟩
  have h_loc_14013 : R ≤ jump_1 G b := by
    have h7 : c ^ 7 ≤ G^[4] b := hG.pow_le_span_bounded_monomials le_rfl (by omega)
    refine hG.le_jump_of_le_iterate (n := 5) (by norm_num) (h_arg_11316 ▸ hG.step_succ_le_step (h7.trans' ?_))
    calc 384 * (r * r) * d * (2 * b + 1) * n * m ≤ c * (c * c) * c * c * c * c := by
          gcongr <;> omega
      _ = c ^ 7 := by ring
  have h_loc_241 : A ≤ jump_1 G b := by
    refine hG.le_jump_of_le_iterate (n := 4) (by norm_num) (h_arg_13123 ▸ h4.trans' ?_)
    calc 16 * n * b * m ≤ c * c * c * c := by gcongr <;> omega
      _ = c ^ 4 := by ring
  have h_le_6503 : 192 * n * m * (d + 2) ≤ jump_1 G b := by
    refine hG.le_jump_of_le_iterate (n := 4) (by norm_num) (h4.trans' ?_)
    calc 192 * n * m * (d + 2) ≤ c * c * c * c := by gcongr <;> omega
      _ = c ^ 4 := by ring
  refine ⟨R, A, h_loc_14013, h_loc_241, fun o ho => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have form_nonneg_of_mem : 0 < n := by omega
  refine local_height_family_estimate V (C := b + b + 1) (M := b) (inv_pos.mpr hm0)
    (fun o i j => ((field_weight_filtration _ _).alg_of_size_sub _ _).trans
      (by have := hV.uniform_basis_bound.value o i; have := hV.uniform_basis_bound.value o j; omega))
    hV.eventually_transfer_to_alg_closed_fields (by omega) ?_ ?_ o ?_
  · rw [le_mul_inv_iff₀ hm0, h_arg_11316]
    push_cast
    linarith
  · rw [div_inv_eq_mul, h_arg_13123]
    push_cast
    exact le_of_eq (by ring)
  · have hs0 : 0 ≤ (V.X o).size := zero_le_one.trans (V.X o).one_le_prod_max_abs_1
    have h_le_1119 : 0 < 192 * n * m * (d + 2) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) form_nonneg_of_mem) hm) (by omega)
    have hN : ((192 * n * m * (d + 2) : ℕ) : ℝ) ≤ (jump_1 G b : ℕ) := by exact_mod_cast h_le_6503
    have e : (m : ℝ)⁻¹ / (192 * n) / (d + 2) * V.J o = V.J o / ((192 * n * m * (d + 2) : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [e, le_div_iff₀ (by exact_mod_cast h_le_1119)]
    linarith [mul_le_mul_of_nonneg_right hN hs0]

end w_arith.scalar_extension_condition_1
