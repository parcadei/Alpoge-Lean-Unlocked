import P.ExistsSmallDifferentElement_M67713

noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open NumberField Module w_arith.translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1.local_factor_prime_data_condition

variable {F : Type} [Field F] [NumberField F]

private theorem log_discriminant_nonneg_1 : 0 ≤ log_discriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem arithmetic_weight_one : lie_hom_of_commutator (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [lie_hom_of_commutator, h]

private theorem arithmetic_weight_zero : lie_hom_of_commutator (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [lie_hom_of_commutator, h]

private theorem house_le_exp_height (x : 𝓞 F) : house (x : F) ≤ Real.exp (lie_hom_of_commutator x) := by
  rw [lie_hom_of_commutator, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem log_height_le_of_house_le {a : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (a : F) ≤ B) :
    lie_hom_of_commutator a ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hB h)

private theorem exists_option_finset_embedding {ι : Type} [Fintype ι] {r : ℕ} (h : Fintype.card ι + 1 ≤ 2 ^ r) :
    ∃ e : Option ι ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option ι ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩

private theorem pow_clog_double_succ_le (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (2 * d + 1) ≤ 8 * d := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := 2 * d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (2 * d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (2 * d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < 2 * d + 1 at h
  omega

theorem number_field_bound_holds : uniformity_condition_5 := by
  intro hR h_finite_24 h_finite_46 reduced F _ _ n hn
  classical
  have hd : 1 ≤ finrank ℚ F := finrank_pos
  obtain ⟨δ, h_le_2837, prime_bound_le, h_le_7123⟩ := exists_small_different_element (F := F)
  set Δ : 𝓞 F := δ ^ n ^ 3 with h_loc_24320
  have h_ne_zero_829 : Δ ≠ 0 := pow_ne_zero _ prime_bound_le
  have h_loc_8740 : ∀ t : 𝓞 F, ring_element_condition_1 n (Δ * t) := fun t => h_finite_24 F n δ t h_le_2837
  obtain ⟨k, β, entry_bound_and_exists_pullback, h_arg_14360, h_le_8096, h_le_8613⟩ := exists_integral_family_bounded_house hR reduced n h_ne_zero_829 h_loc_8740
  set d := finrank ℚ F with h_diff_20
  set l := log_discriminant F with hl
  have hlo_200 : 0 ≤ l := log_discriminant_nonneg_1
  set K : ℝ := (d : ℝ) ^ (Nat.clog 2 d + 3) with h_loc_10744
  set H : ℝ := max 1 (house (Δ : F)) with hH
  set G : ℝ := 32 * K * Real.exp l * H with hG
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK : 1 ≤ K := one_le_pow₀ exists_normalized_moment_derivative
  have hle_101 : 1 ≤ H := le_max_left _ _
  have hE : 1 ≤ Real.exp l := Real.one_le_exp hlo_200
  have h_le_4143 : 1 ≤ K * Real.exp l * H :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hE) hle_101
  have continuous_matrix_eq : 1 ≤ G := by
    have : G = 32 * (K * Real.exp l * H) := by rw [hG]; ring
    linarith
  have hframe : 16 * d * degree_exponential_bound F * house (Δ : F) ≤ G := by
    have h3 : (d : ℝ) ^ 3 ≤ K := pow_le_pow_right₀ exists_normalized_moment_derivative (by omega)
    calc 16 * (d : ℝ) * degree_exponential_bound F * house (Δ : F) = 32 * (d : ℝ) ^ 3 * Real.exp l * house (Δ : F) := by
          rw [degree_exponential_bound]
          ring
      _ ≤ 32 * K * Real.exp l * H :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) (le_max_right _ _)
            (house_nonneg _) (by positivity)
  obtain ⟨finite_closure_of_mul_sub_mul, hbf, h_arg_12423⟩ := h_finite_46 F Δ G h_ne_zero_829 hframe
  have h_loc_13592 : ∀ i, ring_element_condition_1 n (finite_closure_of_mul_sub_mul i) := fun i => by
    obtain ⟨t, ht⟩ := h_arg_12423 i
    rw [ht]
    exact h_loc_8740 t
  set x := Real.log (2 * G) with hx
  have hx0 : 0 ≤ x := Real.log_nonneg (by linarith)
  set r := Nat.clog 2 (2 * d + 1) with hr
  obtain ⟨e, he⟩ := exists_option_finset_embedding (ι := Fin d ⊕ Fin k) (r := r) (by
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (2 * d + 1)
    have h2 : k ≤ d := entry_bound_and_exists_pullback
    simp only [Fintype.card_sum, Fintype.card_fin]
    show d + k + 1 ≤ 2 ^ Nat.clog 2 (2 * d + 1)
    omega)
  set m : Option (Fin d ⊕ Fin k) → 𝓞 F := fun o => o.elim 1 (Sum.elim finite_closure_of_mul_sub_mul β) with hm
  have h_loc_23945 : ring_element_condition_1 n (1 : 𝓞 F) := by simpa using (hR (𝓞 F) n).1 1
  have h_loc_9555 : ring_element_condition_1 n (0 : 𝓞 F) := by simpa using (hR (𝓞 F) n).1 0
  have h_loc_11104 : ∀ o, ring_element_condition_1 n (m o) := by
    rintro (_ | i | j)
    · exact h_loc_23945
    · exact h_loc_13592 i
    · exact h_arg_14360 j
  have h_le_2861 : ∀ o, lie_hom_of_commutator (m o) ≤ x := by
    rintro (_ | i | j)
    · exact arithmetic_weight_one.trans_le hx0
    · exact log_height_le_of_house_le (by linarith) (hbf.1 i)
    · refine log_height_le_of_house_le (by linarith) ((h_le_8096 j).trans ?_)
      have h_le_8571 : (k : ℝ) ^ (Nat.clog 2 k + 2) ≤ K :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast entry_bound_and_exists_pullback) _).trans
          (pow_le_pow_right₀ exists_normalized_moment_derivative (by have := Nat.clog_mono_right 2 entry_bound_and_exists_pullback; omega))
      have h1 : (k : ℝ) ^ (Nat.clog 2 k + 2) * (house (Δ : F) * Real.exp l) ≤ K * (H * Real.exp l) :=
        mul_le_mul h_le_8571 (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
          (mul_nonneg (house_nonneg _) (Real.exp_pos _).le) (by linarith)
      have h2 : 0 ≤ K * (H * Real.exp l) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (Real.exp_pos _).le)
      have h3 : 2 * G = 64 * (K * (H * Real.exp l)) := by rw [hG]; ring
      linarith
  have h_le_1026 : Real.log H ≤ (n : ℝ) ^ 3 * (3 * Real.log 2 + 2 * Real.log d + 2 * l) := by
    set B : ℝ := 8 * (d : ℝ) ^ 2 * Real.exp (2 * l) with hB
    have hB1 : 1 ≤ B := by
      have : 1 ≤ (d : ℝ) ^ 2 * Real.exp (2 * l) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ exists_normalized_moment_derivative) (Real.one_le_exp (by linarith))
      linarith
    have h_loc_22406 : house (δ : F) ≤ B := h_le_7123.trans (by
      have : 0 ≤ (d : ℝ) ^ 2 * Real.exp (2 * l) := by positivity
      linarith)
    have h_loc_6577 : house (Δ : F) ≤ B ^ (n ^ 3) := by
      have hc : ((Δ : 𝓞 F) : F) = (δ : F) ^ (n ^ 3) := by rw [h_loc_24320]; push_cast; rfl
      rw [hc]
      exact (NumberField.house_pow_le _ _).trans (pow_le_pow_left₀ (house_nonneg _) h_loc_22406 _)
    have h_le_2196 : H ≤ B ^ (n ^ 3) := max_le (one_le_pow₀ hB1) h_loc_6577
    calc Real.log H ≤ Real.log (B ^ (n ^ 3)) := Real.log_le_log (by linarith) h_le_2196
      _ = (n : ℝ) ^ 3 * (3 * Real.log 2 + 2 * Real.log d + 2 * l) := by
        rw [Real.log_pow, hB, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp,
          show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        push_cast
        ring
  refine ⟨⟨r, pow_clog_double_succ_le d hd, Function.extend e m 0, x, ?_, fun I => ?_, ⟨fun I => ?_, ?_⟩, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      exact h_loc_11104 o
    · rw [Function.extend_apply' _ _ _ h]
      exact h_loc_9555
  · by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      exact h_le_2861 o
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, arithmetic_weight_zero]
      exact hx0
  · have := auxiliary_index_card_le (d := d) hd hn hlo_200 hle_101 h_le_1026
    simpa [number_field_bound_1] using this
  · intro y z hy hyz hxz
    have hpos : 0 ≤ Real.exp (z + prime_field_constant F - x) := (Real.exp_pos _).le
    by_cases hy0 : y = 0
    · subst hy0
      refine ⟨0, by simp, fun _ => rfl, fun I => by simpa using hpos⟩
    obtain ⟨a, ha, h_loc_874⟩ := exists_integer_approximation_house continuous_matrix_eq hbf (y : F)
    set rem : 𝓞 F := y - ∑ i, (a i : 𝓞 F) * finite_closure_of_mul_sub_mul i with h_arg_1722
    have h_loc_14435 : ((rem : 𝓞 F) : F) = (y : F) - ∑ i, (a i : F) * (finite_closure_of_mul_sub_mul i : F) := by
      rw [h_arg_1722]
      push_cast
      rfl
    have h_loc_9678 : ring_element_condition_1 n rem := by
      have hyL : y ∈ integral_lattice hR n := hy
      have hs : ∑ i, (a i : 𝓞 F) * finite_closure_of_mul_sub_mul i ∈ integral_lattice hR n :=
        Submodule.sum_mem _ fun i _ => by
          rw [← zsmul_eq_mul]
          exact Submodule.smul_mem _ _ (show finite_closure_of_mul_sub_mul i ∈ integral_lattice hR n from h_loc_13592 i)
      exact (integral_lattice hR n).sub_mem hyL hs
    have h_loc_2322 : house ((rem : 𝓞 F) : F) ≤ 2 * d * G := h_loc_14435 ▸ h_loc_874
    obtain ⟨c', hc', h_loc_6741⟩ := h_le_8613 rem h_loc_9678
    set cc : Option (Fin d ⊕ Fin k) → ℤ := fun o => o.elim 0 (Sum.elim a c') with hcc
    refine ⟨Function.extend e cc 0, ?_, fun h => absurd h hy0, fun I => ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map,
        Fintype.sum_option, Fintype.sum_sum_type]
      · simp only [e.injective.extend_apply]
        change y = ((0 : ℤ) : 𝓞 F) * 1 + (∑ i, (a i : 𝓞 F) * finite_closure_of_mul_sub_mul i + ∑ j, (c' j : 𝓞 F) * β j)
        rw [← hc', h_arg_1722]
        ring
      · intro I _ hI
        have h : ¬∃ o, e o = I := fun ⟨o, ho⟩ => hI (Finset.mem_map.2 ⟨o, Finset.mem_univ _, ho⟩)
        rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Int.cast_zero, zero_mul]
    · by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        rcases o with _ | i | j
        · simpa [hcc] using hpos
        · show |(a i : ℝ)| ≤ Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G))
          exact (ha i).trans (affine_ratio_le_exp hd continuous_matrix_eq hxz
            ((house_le_exp_height y).trans (Real.exp_le_exp.2 hyz)))
        · show |(c' j : ℝ)| ≤ Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G))
          exact (h_loc_6741 j).trans (clog_power_exp_bound hd entry_bound_and_exists_pullback continuous_matrix_eq hxz (house_nonneg _) h_loc_2322)
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
