module
public import P.EvalWeightedHomogeneousScale_M70646
public import P.MonicSpecializationBound_M73552

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {hT : FramePoleHypotheses} {s : WeightedBasisData} {d : ℕ} {Ω : Type}

theorem LocalHeightFamily.exists_jump_bound (V : LocalHeightFamily hT s d Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R A : ℕ, ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o →
      ∃ U q : ℕ, (V.C o).LocalSeparationBounds (V.lam o) (δ * V.J o) R A U q := by
  classical
  set n : ℕ := 8 * s.σ.g - 8 with h_arg_13580
  have h_le_6519 : (8 : ℝ) ≤ n := by
    have := s.σ.two_le
    exact_mod_cast (by omega : 8 ≤ n)
  have hn : (0 : ℝ) < n := by linarith
  have hnN : 8 ≤ n := by exact_mod_cast h_le_6519
  let x : Fin s.β.r × Fin s.β.r → V.dedekind_fiber := fun p =>
    ⟨_, V.weighted_phase_mem p.2⟩ - ⟨_, V.weighted_phase_mem p.1⟩
  obtain ⟨C₁, h_le_1863, hC₁⟩ := compatible_sections_subring.exists_lipschitz_remainder x
  let μ := {p : Fin s.β.r × Fin s.β.r // p.1 ≠ p.2}
  obtain ⟨D, h_arg_7868⟩ : ∃ D : ℝ, D = δ / (192 * n) := ⟨_, rfl⟩
  have hD : 0 < D := by rw [h_arg_7868]; positivity
  obtain ⟨K, h_arg_5142⟩ : ∃ K : ℝ, K = 2 * Fintype.card μ * (d * C₁) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [h_arg_5142]; positivity
  obtain ⟨R, h_arg_11316⟩ : ∃ R : ℕ, R = ⌈K / D⌉₊ + 1 := ⟨_, rfl⟩
  have hR : (0 : ℝ) < R := by rw [h_arg_11316]; positivity
  have h_loc_5254 : K ≤ R * D := by
    have h1 : K / D < R := by
      rw [h_arg_11316]; push_cast; linarith [Nat.le_ceil (K / D)]
    rw [div_lt_iff₀ hD] at h1
    linarith
  obtain ⟨M, h_arg_10869⟩ : ∃ M : ℝ, M = max V.eventually_transfer_to_alg_closed_fields 0 := ⟨_, rfl⟩
  obtain ⟨A, h_arg_13123⟩ : ∃ A : ℕ, A = ⌈16 * n * M / δ⌉₊ := ⟨_, rfl⟩
  refine ⟨R, A, D / (d + 2), by positivity, fun o hsize => ?_⟩
  have hJ1 : 1 ≤ V.J o := V.one_le_log_norm_discr_sum o
  have homogeneous_pred := V.log_lambda_le o
  generalize h_arg_1284 : V.J o = J at *
  have h_loc_7538 : 1 ≤ D / (d + 2) * J := (V.X o).one_le_prod_max_abs_1.trans hsize
  have hd : (0 : ℝ) < d := by
    have := real_cast_finrank_rat_pos (F := (V.X o).F)
    rwa [(V.X o).finrank_eq] at this
  let y : μ → (V.X o).F := fun m => (V.C o).a m.1.2 - (V.C o).a m.1.1
  have hy0 : ∀ m, y m ≠ 0 := fun m => sub_ne_zero.mpr ((V.C o).injective.ne (Ne.symm m.2))
  have hyh : ∀ m, Height.logHeight₁ (y m) ≤ d * C₁ * J := by
    intro m
    have h := hC₁ m.1 o
    rw [h_arg_1284, max_eq_right hJ1] at h
    change Height.logHeight₁ (y m) / (Module.finrank ℚ (V.X o).F : ℝ) ≤ C₁ * J at h
    rw [(V.X o).finrank_eq, div_le_iff₀ hd] at h
    linarith
  set S' := (V.X o).S.image FinitePlace.mk with h_arg_2502
  obtain ⟨U, h_loc_10578, -, hUS, h_arg_13045, h_mem_317⟩ :=
    hT.finite_pole_condition (V.X o).F μ y S' (d * C₁) J R 1 (by exact_mod_cast hR) one_pos hy0 hyh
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
    have h1 : 2 * Fintype.card μ * (d * C₁) * J / R ≤ D * J := by
      rw [div_le_iff₀ hR]
      nlinarith
    have h2 : d * (D / (d + 2)) * J ≤ D * J := by
      have : d * (D / (d + 2)) ≤ D := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith
    have h3 : Real.log 3 ≤ D * J := by
      have h_loc_24669 : Real.log 3 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      have : 2 * (D / (d + 2)) ≤ D := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith
    have h4 : δ * J / (64 * n) = 3 * (D * J) := by
      rw [h_arg_7868]; field_simp; ring
    simp only [Nat.cast_one, Real.log_one] at h_mem_317
    linarith
  have h_exists_120 : 4 * ((4 * n : ℕ) : ℝ) * Real.log 2 ≤ δ * J := by
    have exc_100 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h_le_6014 : 2 ≤ D * J := by
      have : 2 * (D / (d + 2)) ≤ D := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith
    have h_le_1626 : δ * J = 192 * n * (D * J) := by
      rw [h_arg_7868]; field_simp
    push_cast
    rw [h_le_1626]
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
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
      (le_abs_self _).trans ((homogeneous_pred i).trans
        (mul_le_mul_of_nonneg_right (h_arg_10869 ▸ le_max_left _ _) (by linarith)))
    have h2 : 16 * n * M / δ ≤ A := h_arg_13123 ▸ Nat.le_ceil _
    have h3 : 0 ≤ δ * J / (16 * n) := by positivity
    have h4 : M * J = 16 * n * M / δ * (δ * J / (16 * n)) := by
      field_simp
    have first_period_eq : 0 ≤ M := h_arg_10869 ▸ le_max_right _ _
    calc Real.log (V.lam o i) ≤ M * J := h1
      _ = 16 * n * M / δ * (δ * J / (16 * n)) := h4
      _ ≤ A * Real.log q := mul_le_mul h2 h_loc_3603 h3 (by positivity)
  · have h : δ * J / (32 * n) = δ * J / (16 * n) - 2 * (δ * J / (64 * n)) := by
      field_simp; ring
    linarith

theorem exists_bounded_difference_exponents (hT : FramePoleHypotheses) {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) {u : F} (hu0 : u ≠ 0)
    (hu : w u < 1) {a : ι → F} (ha : Function.Injective a) {R : ℕ}
    (h : ∀ i j, i ≠ j → |Real.log (w (a j - a i))| ≤ R * |Real.log (w u)|) :
    ∃ m n : ι → ι → Fin (R + 1), absolute_value_exponent_condition w u a (fun i j => m i j) fun i j => n i j := by
  have hs : 0 < w u := w.pos hu0
  have key : ∀ i j, ∃ e : ℤ, |e| ≤ R ∧ (i ≠ j →
      w u ≤ w (a j - a i) * w u ^ (-e) ∧ w (a j - a i) * w u ^ (-e) ≤ 1) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨0, by simp, fun h => (h hij).elim⟩
    · have hx : 0 < w (a j - a i) := w.pos (sub_ne_zero.mpr (ha.ne (Ne.symm hij)))
      obtain ⟨e, he, h1, h2⟩ := hT.pole_log_bound (w u) (w (a j - a i)) R hs hu hx (h i j hij)
      exact ⟨e, he, fun _ => ⟨h1, h2⟩⟩
  choose e he hsplit using key
  have hb : ∀ i j, -(R : ℤ) ≤ e i j ∧ e i j ≤ R := fun i j => abs_le.mp (he i j)
  refine ⟨fun i j => ⟨(-e i j).toNat, by have := hb i j; omega⟩,
    fun i j => ⟨(e i j).toNat, by have := hb i j; omega⟩, fun i j hij => ?_⟩
  obtain ⟨h1, h2⟩ := hsplit i j hij
  have hx : 0 < w (a j - a i) := w.pos (sub_ne_zero.mpr (ha.ne (Ne.symm hij)))
  have hw : w (two_variable_power_term (a j - a i) u (-e i j).toNat (e i j).toNat) =
      w (a j - a i) * w u ^ (-e i j) := by
    simp only [two_variable_power_term, map_div₀, map_mul, map_pow]
    rw [mul_div_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hs.ne']
    congr 2
    omega
  refine ⟨hw ▸ h2, ?_⟩
  rw [map_div₀, hw, div_le_one (by positivity)]
  exact h1

end w_arith.scalar_extension_condition_1
