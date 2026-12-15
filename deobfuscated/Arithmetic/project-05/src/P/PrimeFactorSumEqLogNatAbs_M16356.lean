module

public import P.IdealBoundOfNormAndFactorization_M48077

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.arithmetic_coordinate_condition
open w_arith.V.is_adapted_family NumberField Module AbcStatement_1
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)

private lemma prime_factor_sum_eq_log_nat_abs (n : ℤ) (hn : n ≠ 0) : derivation_finset_prod n = Real.log (n.natAbs : ℝ) := by
  unfold derivation_finset_prod
  have h1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
  rw [Nat.cast_natAbs, Int.cast_abs] at h1 ⊢
  rw [max_eq_right h1]

private lemma one_le_abs_norm {F : Type} [Field F] [NumberField F] {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    (1 : ℝ) ≤ (Ideal.absNorm I : ℝ) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)

private lemma sum_place_mult_eq_finrank_1 (F : Type) [Field F] [NumberField F] :
    ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

theorem number_field_ideal_condition_62 : number_field_ideal_condition_29 := by
  intro exists_bihomogeneous_coordinates witt_variable_renaming_of_polynomial_bounds d φ _
  refine ⟨2 * d ^ 2 + 2 * d + 1, ?_⟩
  intro F _ _ hd L₀ L H h_lt_952 h_loc_20087 h_arg_2290
  obtain ⟨hD1, hx⟩ := exists_bihomogeneous_coordinates F
  have h_loc_9470 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hH : 1 ≤ H := hD1.trans h_loc_20087
  set gg := Ideal.span (insert L₀ (Set.range L))
  have hle : Ideal.span {L₀} ≤ gg := Ideal.span_mono (by simp)
  obtain ⟨eva_110, h_ne_zero_489⟩ := Ideal.dvd_iff_le.mpr hle
  have h_ne_69 : Ideal.span {L₀} ≠ ⊥ := by simpa using h_lt_952
  have h_ne_235 : eva_110 ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at h_ne_zero_489; exact h_ne_69 h_ne_zero_489
  have h_ne_121 : gg ≠ ⊥ := by intro h; rw [h, Ideal.bot_mul] at h_ne_zero_489; exact h_ne_69 h_ne_zero_489
  have form_nonneg_of_mem : Algebra.norm ℤ L₀ ≠ 0 := by simpa using h_lt_952
  have hsplit : derivation_finset_prod (Algebra.norm ℤ L₀) = Real.log (Ideal.absNorm gg) + Real.log (Ideal.absNorm eva_110) := by
    rw [prime_factor_sum_eq_log_nat_abs _ form_nonneg_of_mem, ← Ideal.absNorm_span_singleton, h_ne_zero_489, map_mul, Nat.cast_mul,
      Real.log_mul (by linarith [one_le_abs_norm h_ne_121]) (by linarith [one_le_abs_norm h_ne_235])]
  have h_ne_zero_1284 : 0 ≤ Real.log (Ideal.absNorm gg) := Real.log_nonneg (one_le_abs_norm h_ne_121)
  have h_ne_zero_1104 : 0 ≤ Real.log (Ideal.absNorm eva_110) := Real.log_nonneg (one_le_abs_norm h_ne_235)
  have h_le_6353 : derivation_finset_prod (Algebra.norm ℤ L₀) ≤ d * H := by
    have := (hx L₀ L₀).2.2.2.2.2.2.1
    rw [hd] at this
    nlinarith
  set t : InfinitePlace F → ℝ := fun _ => Real.log (Ideal.absNorm eva_110) / d
  have h_loc_19716 : ∑ w : InfinitePlace F, (w.mult : ℝ) * t w = Real.log (Ideal.absNorm eva_110) := by
    simp only [t, ← Finset.sum_mul, sum_place_mult_eq_finrank_1, hd]
    field_simp
  obtain ⟨U, h_arg_3493, h_loc_10578, hUt⟩ := witt_variable_renaming_of_polynomial_bounds F eva_110 h_ne_235 t h_loc_19716.ge
  rw [hd] at hUt
  have h_le_1525 : ∀ w, t w ≤ H := fun w => by
    simp only [t]
    rw [div_le_iff₀ h_loc_9470]
    linarith
  have h_loc_18499 : (U : F) ≠ 0 := by exact_mod_cast h_loc_10578
  have h_le_7292 : lie_hom_of_commutator U ≤ (2 * d + 1) * H := by
    rw [(hx U U).2.2.2.2.2.2.2.2.1 _ (by positivity)]
    intro w
    rw [← Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr h_loc_18499)]
    have := (abs_le.mp (hUt w)).2
    nlinarith [h_le_1525 w]
  have h_loc_14545 : derivation_finset_prod (Algebra.norm ℤ U) = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (U : F)) :=
    (hx U U).2.2.2.2.2.2.2.1 h_loc_10578
  have h_loc_24697 : derivation_finset_prod (Algebra.norm ℤ U) ≤ Real.log (Ideal.absNorm eva_110) + 2 * d ^ 2 * number_field_log_bound F := by
    rw [h_loc_14545, ← h_loc_19716]
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (U : F)) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w + 2 * d * number_field_log_bound F) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hUt w)).2])
        (by positivity)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_place_mult_eq_finrank_1, hd] at this
    nlinarith
  have h_le_1262 : Real.log (Ideal.absNorm eva_110) ≤ derivation_finset_prod (Algebra.norm ℤ U) + 2 * d ^ 2 * number_field_log_bound F := by
    rw [h_loc_14545, ← h_loc_19716]
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w - 2 * d * number_field_log_bound F) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (U : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hUt w)).1])
        (by positivity)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_place_mult_eq_finrank_1, hd] at this
    nlinarith
  have hUle : Ideal.span {U} ≤ eva_110 := (Ideal.span_singleton_le_iff_mem eva_110).mpr h_arg_3493
  obtain ⟨mm, hmm⟩ := Ideal.dvd_iff_le.mpr hUle
  have h_ne_12 : Ideal.span {U} ≠ ⊥ := by simpa using h_loc_10578
  have h_ne_61 : mm ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at hmm; exact h_ne_12 hmm
  have h_ne_zero_562 : Algebra.norm ℤ U ≠ 0 := by simpa using h_loc_10578
  have h_le_4046 : Real.log (Ideal.absNorm mm) ≤ 2 * d ^ 2 * number_field_log_bound F := by
    have h_loc_11382 : derivation_finset_prod (Algebra.norm ℤ U) = Real.log (Ideal.absNorm eva_110) + Real.log (Ideal.absNorm mm) := by
      rw [prime_factor_sum_eq_log_nat_abs _ h_ne_zero_562, ← Ideal.absNorm_span_singleton, hmm, map_mul, Nat.cast_mul,
        Real.log_mul (by linarith [one_le_abs_norm h_ne_235]) (by linarith [one_le_abs_norm h_ne_61])]
    linarith
  set M : 𝓞 F := ((Ideal.absNorm mm : ℤ) : 𝓞 F)
  have h_mem_905 : M ∈ mm := by simp only [M, Int.cast_natCast]; exact Ideal.absNorm_mem mm
  have first_period_eq : M ≠ 0 := by
    simp only [M, Int.cast_natCast, ne_eq, Nat.cast_eq_zero]
    exact Ideal.absNorm_eq_zero_iff.not.mpr h_ne_61
  have h_loc_14393 : lie_hom_of_commutator M = Real.log (Ideal.absNorm mm) := by
    rw [(hx M M).2.2.2.2.2.2.2.2.2, prime_factor_sum_eq_log_nat_abs _ (by exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr h_ne_61)]
    simp
  have hmul : M * L₀ ∈ Ideal.span {U} * gg := by
    have heq : mm * Ideal.span {L₀} = Ideal.span {U} * gg := by rw [h_ne_zero_489, hmm]; ring
    rw [← heq]
    exact Ideal.mul_mem_mul h_mem_905 (Ideal.mem_span_singleton_self L₀)
  obtain ⟨x, h_arg_6688, hUx⟩ := Ideal.mem_span_singleton_mul.mp hmul
  have h_le_6620 : 0 ≤ number_field_log_bound F := by linarith
  refine ⟨U, M, x, h_loc_10578, first_period_eq, ?_, ?_, h_arg_6688, hUx.symm, ?_⟩
  · nlinarith
  · rw [h_loc_14393]; nlinarith
  · rw [hsplit]; nlinarith

end w_arith.Variants_1.height_bound_with_error.arithmetic_coordinate_condition
