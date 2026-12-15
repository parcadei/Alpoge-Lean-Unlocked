import P.NormEqThetaDerivativeNorm_M52432
import P.EvalSmulOfHomogeneousTernary_M79863

open ExplicitBounds_1.arithmetic_error_bound ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex w_arith.AbelianHeights_1 ArithmeticAnalysis Height Module

theorem exists_number_field_of_roots_of_unity {L ι : Type} [Field L] [NumberField L] [Finite ι] (i : L →+* ℂ) {φ : ι →
    ℂ} {n : ℕ}
    (hn : n ≠ 0) (h : ∀ b, φ b ^ n = 1) :
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : L →+* K) (j : K →+* ℂ)
      (η : ι → K), (∀ x, j (f x) = i x) ∧ (∀ b, j (η b) = φ b) ∧ ∀ (v : AbsoluteValue K ℝ) b,
        v (η b) = 1 := by
  let _ : Algebra L ℂ := i.toAlgebra
  have := (Set.finite_range φ).to_subtype
  have : FiniteDimensional L (IntermediateField.adjoin L (Set.range φ)) :=
    IntermediateField.finiteDimensional_adjoin fun x ⟨b, hb⟩ =>
      IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (by rw [← hb, h b]; exact isIntegral_one)
  refine ⟨IntermediateField.adjoin L (Set.range φ), inferInstance, NumberField.of_module_finite L _,
    algebraMap L _,
    (IntermediateField.adjoin L (Set.range φ)).subtype,
    fun b => ⟨φ b, IntermediateField.subset_adjoin L _ ⟨b, rfl⟩⟩, fun _ => rfl, fun _ => rfl,
      fun v b => ?_⟩
  refine (pow_eq_one_iff_of_nonneg (v.nonneg _) hn).1 ?_
  rw [← v.map_pow, ← v.map_one]
  exact congrArg v (Subtype.ext (h b))

theorem log_height_scaled_embedding {L K ι : Type} [Field L] [NumberField L] [Field K] [NumberField K]
    [Fintype ι]
    (f : L →+* K) {η : ι → K} (h : ∀ (v : AbsoluteValue K ℝ) b, v (η b) = 1) (y : ι → L) :
    logHeight (fun b => η b * f (y b)) = logHeight y / finrank ℚ L * finrank ℚ K := by
  have h2 : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  rw [← normalized_log_height_comp f, div_mul_cancel₀ _ h2]
  exact log_height_congr_abs fun v b => by rw [v.map_mul, h, one_mul]

theorem computable_field_bound_of_components :
    Computable fun p : ℕ × ℕ => exponent_bound_1 (tower_constants_binary_op p.1 p.2) 8 (4 * (p.1 + 1)) (4 ^ p.1) := by
  have h₁ : Computable period_matrix_size_bound := by
    unfold period_matrix_size_bound
    fun_prop
  have h₂ : ∀ g N : ℕ × ℕ → ℕ, Computable g → Computable N →
      Computable fun p => tower_constants_binary_op (g p) (N p) := fun g N _ _ => by
    have add := fun {u v : ℕ × ℕ → ℕ} (hu : Computable u) (wed_100 : Computable v) =>
      show Computable fun p => u p + v p by fun_prop
    unfold tower_constants_binary_op
    generalize period_matrix_size_bound = R at h₁
    refine add (add (add (add (add ?_ ?_) ?_) ?_) ?_) ?_ <;> fun_prop
  have h₃ : ∀ A g : ℕ × ℕ → ℕ, Computable A → Computable g →
      Computable fun p => exponent_bound_1 (A p) 8 (4 * (g p + 1)) (4 ^ g p) := fun A g _ _ => by
    unfold exponent_bound_1
    fun_prop
  exact h₃ _ _ (h₂ _ _ .fst .snd) .fst

theorem local_exponent_sum_sub_correction : rational_matrix_bound_3 := by
  refine ⟨fun g N => cone_polynomial_complexity_bound (exponent_bound_1 (tower_constants_binary_op g N) 8 (4 * (g + 1)) (4 ^ g)),
    computable_polynomial_complexity.comp computable_field_bound_of_components, fun g N hN h₄ => ?_⟩
  have hM : N ≠ 0 := (lt_of_lt_of_le (by unfold matrix_dimension_bound_1; positivity) hN).ne'
  obtain ⟨S, _, X, r, t, hA, hr, decay, fil_101, s, n, hX⟩ :=
    exists_complex_fibre_family hN (even_iff_two_dvd.2 (Dvd.dvd.trans (by norm_num) h₄))
  rintro L _ _ i Ω a y x w h ⟨α, -, hy⟩ ⟨β, -, hx⟩ ⟨γ, -, hw⟩
  obtain ⟨χ, hχ, ne⟩ := holomorphic_norm_ne_zero finite_matrix_principle_2 exists_congruent_automorphic_nonzero hM h₄ h
  obtain ⟨ξ, hξ, e₁, e₂, e₃⟩ := hX (Ω, period_vector Ω a) h
  obtain ⟨d, -, d₁, d₂⟩ := theta_frame_transformation (N := N) h a
  obtain ⟨K, _, _, f, j, η, hf, hη, wed_100⟩ :=
    exists_number_field_of_roots_of_unity i (n := 2 * N ^ 2) (by positivity) (relation_factor_pow_eq_one (g := g) (M := N))
  have card : Fintype.card (paired_residue_indices (Fin g) 2) + 7 * 4 ^ g = 8 * 4 ^ g := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
    omega
  have k := X.num_100 hA (decay χ hχ) fil_101 (by
    exact_mod_cast hr) card K j (fun b => η b * f (y b)) (fun b => η b * f (x b))
    ((fun I => (∏ o, η (I o)) * f (w I)) ^ 4) s ξ hξ α (d * β) (n * (d ^ (g + 1) * γ) ^ 4)
    (e₁.trans (funext fun b => by
      have e : theta_value_1 Ω (residue_period_coordinates b) = α * i (y b) := congrFun hy b
      simp only [theta_value_factorization h.1, e, Pi.smul_apply, Function.comp_apply, map_mul,
        hη, hf,
        smul_eq_mul]
      ring))
    (e₂.trans (funext fun b => by
      simp only [d₁, hx, Pi.smul_apply, Function.comp_apply, map_mul, hη, hf, smul_eq_mul]
      ring))
    (e₃.trans (funext fun I => by
      simp only [d₂, hw, Pi.smul_apply, Pi.pow_apply, Function.comp_apply, map_pow, map_mul,
        map_prod, hη, hf,
        smul_eq_mul]
      ring))
    fun o => by
      rw [e₁, theta_value_factorization h.1]
      exact mul_ne_zero (complex_phase_ne_zero _) (ne o)
  rw [logHeight_pow, log_height_scaled_embedding f wed_100, log_height_scaled_embedding f wed_100,
    log_height_scaled_embedding f fun v I => by rw [map_prod, Finset.prod_eq_one fun o _ => wed_100 v _]] at k
  have h1 : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have h2 : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  beta_reduce
  generalize cone_polynomial_complexity_bound (exponent_bound_1 (tower_constants_binary_op g N) 8 (4 * (g + 1)) (4 ^ g)) = c at *
  have h4 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have h5 : 0 ≤ logHeight y / finrank ℚ L := div_nonneg (logHeight_nonneg y) h1.le
  have abv_100 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  rw [← div_le_div_iff_of_pos_right h1, add_div, add_div, mul_div_cancel_right₀ _ h1.ne',
    mul_div_assoc]
  push_cast at k
  generalize logHeight y / finrank ℚ L = Y at *
  generalize logHeight x / finrank ℚ L = Z at *
  generalize logHeight w / finrank ℚ L = W at *
  generalize (4 : ℝ) ^ g = E at *
  have h7 : 7 * E * Y + 4 * (g + 1) * E * Z ≤ 4 * E * W + c :=
    le_of_mul_le_mul_right (by linarith) h2
  refine le_of_mul_le_mul_left ?_ (show 0 < 4 * E by linarith)
  nlinarith [mul_nonneg h5 (zero_le_one.trans h4), mul_le_mul_of_nonneg_right h4 abv_100]

end NumberFieldEmbeddings_1
