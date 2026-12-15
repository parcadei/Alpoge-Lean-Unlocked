import P.BinaryFormShearLaws_M99866

noncomputable section
namespace w_arith.ridout_form_condition
open NumberField Module w_arith.translated_modular_norm w_arith.F

section
variable {F : Type} [Field F] [NumberField F]

private lemma abs_norm_span_eq_prod_infinite_places (x : 𝓞 F) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int]
  simp [Nat.cast_natAbs, Int.cast_abs]

private lemma abs_norm_pos_of_ne_bot (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) : 0 < (Ideal.absNorm I : ℝ) := by
  have : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.pos_of_ne_zero this

private lemma prod_exp_mult_eq_exp_finrank (s : ℝ) :
    ∏ w : InfinitePlace F, Real.exp s ^ w.mult = Real.exp (finrank ℚ F * s) := by
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]

private lemma sum_infinite_places_eq_sum_embeddings_1 (c : ℝ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * c = finrank ℚ F * c := by
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

private lemma product_places_eq_exp_sum_logs (f : InfinitePlace F → ℝ) (hf : ∀ w, 0 < f w) :
    ∏ w : InfinitePlace F, f w ^ w.mult =
      Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (f w)) := by
  rw [← Real.exp_log (Finset.prod_pos fun w _ => pow_pos (hf w) _),
    Real.log_prod fun w _ => (pow_pos (hf w) _).ne']
  simp_rw [Real.log_pow]

end

theorem ideal_norm_polynomial_bound : polynomial_field_condition_of_ideal_conditions := by
  unfold polynomial_field_condition_of_ideal_conditions polynomial_field_condition
  intro h_arg_7087 h_loc_6447 F _ _ a b hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  have hwb : ∀ w : InfinitePlace F, 0 < w (b : F) := fun w => InfinitePlace.pos_iff.2 hbF
  have h_lt_1269 : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (b : F)) :=
    fun w => lt_of_lt_of_le (hwb w) (le_max_right _ _)
  obtain ⟨I, hI⟩ := (Ideal.dvd_iff_le).2
    (Ideal.span_mono (by simp) : Ideal.span {b} ≤ Ideal.span {a, b})
  have hne_101 : Ideal.span {b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_loc_5459 : I ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at hI; exact hne_101 hI
  have h_loc_4412 : Ideal.span {a, b} ≠ ⊥ := by
    intro h; rw [h, Ideal.bot_mul] at hI; exact hne_101 hI
  have h_integrable_69 : ∀ y ∈ I, ∃ z : 𝓞 F, z * b = y * a := by
    intro y hy
    have hmem : a * y ∈ Ideal.span {b} := by
      rw [hI]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    exact ⟨z, by rw [hz, mul_comm]⟩
  have h_loc_13546 := abs_norm_pos_of_ne_bot _ h_loc_4412
  have hnorm : (Ideal.absNorm I : ℝ) * Ideal.absNorm (Ideal.span {a, b}) =
      ∏ w : InfinitePlace F, w (b : F) ^ w.mult := by
    rw [← abs_norm_span_eq_prod_infinite_places, hI, map_mul, Nat.cast_mul, mul_comm]
  have hP := h_loc_6447 F a b hb
  have h_lt_1 : ∏ w : InfinitePlace F, max (w (a : F)) (w (b : F)) ^ w.mult =
      Real.exp (finrank ℚ F * AbcStatement_1.ht ((a : F) / b)) * Ideal.absNorm (Ideal.span {a, b}) := by
    rw [product_places_eq_exp_sum_logs _ h_lt_1269, ← hP, Real.exp_add, Real.exp_log h_loc_13546]
  set t : InfinitePlace F → ℝ := fun w =>
    w (b : F) * Real.exp (AbcStatement_1.ht ((a : F) / b)) / max (w (a : F)) (w (b : F)) with ht
  have h_lt_269 : ∀ w, 0 < t w := fun w => div_pos (mul_pos (hwb w) (Real.exp_pos _)) (h_lt_1269 w)
  have height_bound_prod : (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult := by
    apply le_of_eq
    simp only [ht, div_pow, mul_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    rw [prod_exp_mult_eq_exp_finrank, h_lt_1, ← hnorm]
    have := (Real.exp_pos (finrank ℚ F * AbcStatement_1.ht ((a : F) / b))).ne'
    field_simp
  obtain ⟨μ, h_le_5281, hμ0, h_lt_1292⟩ := h_arg_7087 F I h_loc_5459 t h_lt_269 height_bound_prod
  obtain ⟨a₁, ha₁⟩ := h_integrable_69 μ h_le_5281
  have h_loc_4903 : (μ : F) ≠ 0 := by exact_mod_cast hμ0
  have h_loc_10528 : ∀ w : InfinitePlace F, 0 < w (μ : F) := fun w => InfinitePlace.pos_iff.2 h_loc_4903
  have h_loc_5752 : ∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (μ : F))) ≤
      AbcStatement_1.ht ((a : F) / b) + number_field_log_bound F := by
    intro w
    have hmul : w (a₁ : F) * w (b : F) = w (μ : F) * w (a : F) := by
      have := congrArg (fun x : 𝓞 F => w (x : F)) ha₁
      simpa using this
    have h_loc_21513 : max (w (a₁ : F)) (w (μ : F)) * w (b : F) =
        w (μ : F) * max (w (a : F)) (w (b : F)) := by
      rw [max_mul_of_nonneg _ _ (hwb w).le, mul_max_of_nonneg _ _ (h_loc_10528 w).le, hmul]
    have key : max (w (a₁ : F)) (w (μ : F)) * w (b : F) ≤
        Real.exp (AbcStatement_1.ht ((a : F) / b) + number_field_log_bound F) * w (b : F) := by
      rw [h_loc_21513]
      calc w (μ : F) * max (w (a : F)) (w (b : F))
          ≤ Real.exp (number_field_log_bound F) * t w * max (w (a : F)) (w (b : F)) :=
            mul_le_mul_of_nonneg_right (h_lt_1292 w) (h_lt_1269 w).le
        _ = Real.exp (AbcStatement_1.ht ((a : F) / b) + number_field_log_bound F) * w (b : F) := by
            have := (h_lt_1269 w).ne'
            simp only [ht, Real.exp_add]
            field_simp
    have hle := le_of_mul_le_mul_right key (hwb w)
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le (h_loc_10528 w) (le_max_right _ _))]
    exact hle
  refine ⟨a₁, μ, hμ0, ha₁, h_loc_5752, ?_⟩
  have hq : (a₁ : F) / μ = (a : F) / b := by
    rw [div_eq_div_iff h_loc_4903 hbF]
    have : (a₁ : F) * b = μ * a := by exact_mod_cast ha₁
    rw [this, mul_comm]
  have hP2 := h_loc_6447 F a₁ μ hμ0
  rw [hq] at hP2
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a₁ : F)) (w (μ : F))) ≤
      finrank ℚ F * (AbcStatement_1.ht ((a : F) / b) + number_field_log_bound F) := by
    rw [← sum_infinite_places_eq_sum_embeddings_1]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h_loc_5752 w) (Nat.cast_nonneg _)
  linarith

end w_arith.ridout_form_condition
