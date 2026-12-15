module
public import P.InvariantFamilyPolynomialBounds_M48614
public import P.SumInfinitePlacesEqSumEmbeddings_M30125

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open NumberField Module AbcStatement_1 Height w_arith.V.is_adapted_family
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open Fintype (card)
open w_arith.V.is_adapted_family.AbcHeights w_arith.V.is_adapted_family.NumberFieldIdeals w_arith.V.is_adapted_family.NumberFieldPlaces
  w_arith.V.is_adapted_family.IdealNorm

private theorem absolute_value_parameter_bound_1 {d k p c A h_arg_7197 H N h_le_3116 h_arg_7124 h_arg_5647 h_loc_11205 cg period_growth scaled_observable_family cF : ℝ}
    (has_matrix_derivative_at_ratio : 0 ≤ d) (matrix_comparison_of_local_data : 0 ≤ k) (hp0 : 0 ≤ p) (hc0 : 0 ≤ c) (h_ne_zero_861 : 0 ≤ A) (hle_101 : 1 ≤ H)
    (h_le_6266 : d ≤ H) (h_loc_3057 : k ≤ H) (h_loc_12330 : p ≤ H) (h_mem_1800 : c ≤ H) (h_le_1613 : A ≤ H) (h_arg_2127 : |h_arg_7197| ≤ H)
    (hN : 1000 * H ^ 5 ≤ N) (h_le_7643 : h_le_3116 = d * c + d * k * c + 2 * d)
    (h_arg_12062 : h_arg_7124 = 6 * d + 4 * A * d + 2 * d * c + 2 * p)
    (h_arg_7239 : h_arg_5647 = d * p * c + p + h_arg_7124 + A * h_le_3116 + d * c) (hcU : h_loc_11205 = h_arg_5647 + 2 * d)
    (hcg : cg = d * h_arg_5647 + |h_arg_7197|) (h_le_1868 : period_growth = 2 * d ^ 2 + 2 * d + cg + (1 + p))
    (hcM : scaled_observable_family = 2 * d ^ 2) (hcF : cF = 2 * d ^ 2 * (3 + 2 * A + A * p) + d) :
    h_le_3116 ≤ N ∧ h_arg_7124 ≤ N ∧ h_loc_11205 ≤ N ∧ cg ≤ N ∧ period_growth ≤ N ∧ scaled_observable_family ≤ N ∧ cF ≤ N := by
  have H0 : 0 ≤ H := by linarith
  have hdc := mul_le_mul h_le_6266 h_mem_1800 hc0 H0
  have hdk := mul_le_mul h_le_6266 h_loc_3057 matrix_comparison_of_local_data H0
  have h_loc_10977 := mul_le_mul hdk h_mem_1800 hc0 (mul_nonneg H0 H0)
  have factorial_smul_divided_power := mul_le_mul h_le_6266 h_loc_12330 hp0 H0
  have h_loc_4329 := mul_le_mul factorial_smul_divided_power h_mem_1800 hc0 (mul_nonneg H0 H0)
  have valuation_test_element := mul_le_mul h_le_1613 h_le_6266 has_matrix_derivative_at_ratio H0
  have h_loc_15843 := mul_le_mul h_le_1613 h_loc_12330 hp0 H0
  have h_diff_20 := mul_le_mul h_le_6266 h_le_6266 has_matrix_derivative_at_ratio H0
  have h_loc_22980 := mul_nonneg has_matrix_derivative_at_ratio hc0
  have h_loc_10857 := mul_nonneg (mul_nonneg has_matrix_derivative_at_ratio matrix_comparison_of_local_data) hc0
  have h_loc_1389 := mul_nonneg (mul_nonneg has_matrix_derivative_at_ratio hp0) hc0
  have h_loc_21718 := mul_nonneg h_ne_zero_861 has_matrix_derivative_at_ratio
  have h_le_4580 : h_le_3116 ≤ H * H + H * H * H + 2 * H := by rw [h_le_7643]; linarith
  have h_le_1347 : 0 ≤ h_le_3116 := by rw [h_le_7643]; linarith
  have h_le_8359 : 0 ≤ h_arg_7124 := by rw [h_arg_12062]; linarith
  have h_loc_15365 := mul_le_mul h_le_1613 h_le_4580 h_le_1347 H0
  have h_le_3992 : h_arg_5647 ≤ H * H * H + H + (8 * H + 6 * (H * H)) + H * (H * H + H * H * H + 2 * H) +
      H * H := by rw [h_arg_7239, h_arg_12062] at *; linarith
  have h_le_6393 : 0 ≤ h_arg_5647 := by rw [h_arg_7239]; nlinarith
  have h_loc_24259 := mul_le_mul h_le_6266 h_le_3992 h_le_6393 H0
  have hF : 3 + 2 * A + A * p ≤ 3 + 2 * H + H * H := by linarith
  have hdd' : d ^ 2 ≤ H * H := by rw [sq]; exact h_diff_20
  have h_loc_10630 := mul_le_mul hdd' hF (by positivity) (mul_nonneg H0 H0)
  have h1 : 1 ≤ H ^ 5 := one_le_pow₀ hle_101
  have h2 : H ≤ H ^ 5 := by simpa using pow_le_pow_right₀ hle_101 (show 1 ≤ 5 by norm_num)
  have h3 : H ^ 2 ≤ H ^ 5 := pow_le_pow_right₀ hle_101 (by norm_num)
  have h4 : H ^ 3 ≤ H ^ 5 := pow_le_pow_right₀ hle_101 (by norm_num)
  have h5 : H ^ 4 ≤ H ^ 5 := pow_le_pow_right₀ hle_101 (by norm_num)
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcU]; linarith
  · rw [hcg]; linarith
  · rw [h_le_1868, hcg, sq]; linarith
  · rw [hcM, sq]; linarith
  · rw [hcF]; linarith

set_option maxHeartbeats 400000 in
theorem exists_integral_representative (hH : integer_log_size_infinite_place_laws) (hP : witt_variable_renaming_condition) (hCD : bounded_common_denominator)
    {ζ φ : Type} [Fintype ζ] [Fintype φ] (d A N : ℕ) (C h_arg_7197 H : ℝ)
    (h_arg_13215 : ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : 𝓞 F) (m : ℤ),
      m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ lie_hom_of_commutator y ≤ derivation_finset_prod m + h_arg_7197 * number_field_log_bound F)
    (hle_101 : 1 ≤ H) (h_le_6266 : (d : ℝ) ≤ H) (h_loc_3502 : (card ζ : ℝ) ≤ H) (h_ne_zero_213 : (card φ : ℝ) ≤ H)
    (h_le_1613 : (A : ℝ) ≤ H) (h_loc_15655 : C ≤ H) (h_arg_2127 : |h_arg_7197| ≤ H) (hN : 1000 * H ^ 5 ≤ N) :
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    number_field_log_bound F ≤ J → (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) →
    (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) → (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ lie_hom_of_commutator (n f s) ≤ ν ∧
        ∀ i, (w f s i : F) = n f s * z f i ∧ lie_hom_of_commutator (w f s i) ≤ ν) ∧
      (∀ f, lie_hom_of_commutator (y f) ≤ ν' ∧ lie_hom_of_commutator (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧
      lie_hom_of_commutator U ≤ N * J ∧ M ≠ 0 ∧ lie_hom_of_commutator M ≤ N * number_field_log_bound F ∧ lie_hom_of_commutator μ ≤ N * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + place_selection_height β a b ≤ derivation_finset_prod (Algebra.norm ℤ U) + N * number_field_log_bound F := by
  classical
  obtain ⟨k, hk⟩ : ∃ x : ℝ, x = Fintype.card ζ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ x : ℝ, x = Fintype.card φ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ x : ℝ, x = max C 0 := ⟨_, rfl⟩
  obtain ⟨h_le_3116, h_le_7643⟩ : ∃ x : ℝ, x = d * c + d * k * c + 2 * d := ⟨_, rfl⟩
  obtain ⟨h_arg_7124, h_arg_12062⟩ : ∃ x : ℝ, x = 6 * d + 4 * A * d + 2 * d * c + 2 * p := ⟨_, rfl⟩
  obtain ⟨h_arg_5647, h_arg_7239⟩ : ∃ x : ℝ, x = d * p * c + p + h_arg_7124 + A * h_le_3116 + d * c := ⟨_, rfl⟩
  obtain ⟨h_loc_11205, hcU⟩ : ∃ x : ℝ, x = h_arg_5647 + 2 * d := ⟨_, rfl⟩
  obtain ⟨cg, hcg⟩ : ∃ x : ℝ, x = d * h_arg_5647 + |h_arg_7197| := ⟨_, rfl⟩
  obtain ⟨period_growth, h_le_1868⟩ : ∃ x : ℝ, x = 2 * d ^ 2 + 2 * d + cg + (1 + p) := ⟨_, rfl⟩
  obtain ⟨scaled_observable_family, hcM⟩ : ∃ x : ℝ, x = 2 * d ^ 2 := ⟨_, rfl⟩
  obtain ⟨cF, hcF⟩ : ∃ x : ℝ, x = 2 * d ^ 2 * (3 + 2 * A + A * p) + d := ⟨_, rfl⟩
  have h_ne_zero_173 : 0 ≤ H := by linarith
  obtain ⟨h_le_2280, h_arg_1097, h_loc_17169, h_loc_19305, h_le_5447, hNM, hNF⟩ := absolute_value_parameter_bound_1 (Nat.cast_nonneg d)
    (by rw [hk]; positivity) (by rw [hp]; positivity) (by rw [hc]; exact le_max_right _ _)
    (Nat.cast_nonneg A) hle_101 h_le_6266 (hk ▸ h_loc_3502) (hp ▸ h_ne_zero_213) (by rw [hc]; exact max_le h_loc_15655 h_ne_zero_173) h_le_1613 h_arg_2127
    hN h_le_7643 h_arg_12062 h_arg_7239 hcU hcg h_le_1868 hcM hcF
  clear hle_101 h_loc_3502 h_ne_zero_213 h_le_1613 h_loc_15655 h_arg_2127 hN h_ne_zero_173
  intro F _ _ hd J z β a b blo_104 hz hβ hzb hza
  subst hd
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h_loc_9470 : (0 : ℝ) < finrank ℚ F := by linarith
  have level_ne_one : 1 ≤ number_field_log_bound F := (hH F).1
  have hJ1 : 1 ≤ J := level_ne_one.trans blo_104
  have h_loc_16021 : 0 ≤ J := by linarith
  have hc0 : 0 ≤ c := by rw [hc]; exact le_max_right _ _
  have h_loc_4856 : C ≤ c := by rw [hc]; exact le_max_left _ _
  have matrix_comparison_of_local_data : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have : Nonempty φ := ⟨a v₀⟩
  have hp1 : 1 ≤ p := by rw [hp]; exact_mod_cast Fintype.card_pos
  have h_ne_zero_861 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  obtain ⟨δ, hδ⟩ : ∃ x : ℝ, x = 2 * finrank ℚ F * number_field_log_bound F := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ x : ℝ, x = finrank ℚ F * c * J := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ x : ℝ, x = B + finrank ℚ F * k * c * J := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = 2 * δ + 2 * A * δ + 2 * B + Real.log (2 * Fintype.card φ) :=
    ⟨_, rfl⟩
  have prime_bound_le : 0 ≤ δ := by rw [hδ]; exact mul_nonneg (by positivity) (by linarith)
  have h_le_1626 : δ ≤ 2 * finrank ℚ F * J := by
    rw [hδ]; exact mul_le_mul_of_nonneg_left blo_104 (by positivity)
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (mul_nonneg (by positivity) hc0) h_loc_16021
  have h_loc_17789 : 0 ≤ T - B := by rw [hT]; ring_nf; positivity
  have h_le_2051 : 0 ≤ Real.log (2 * Fintype.card φ) := Real.log_nonneg (by rw [← hp]; linarith)
  have h_le_4247 : Real.log (2 * Fintype.card φ) ≤ 2 * p * J := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * Fintype.card φ by rw [← hp]; linarith)
    rw [← hp] at h ⊢
    have := mul_le_mul_of_nonneg_left hJ1 (by linarith : (0 : ℝ) ≤ 2 * p)
    linarith
  have h_mem_1528 : 0 ≤ Y := by rw [hY]; positivity
  have h_loc_19600 : ∀ x : F, ht x ≤ c * J → ∀ v : InfinitePlace F, v x ≤ Real.exp B ∧ v x⁻¹ ≤ Real.exp B :=
    fun x hx v => by
      have h1 : (finrank ℚ F : ℝ) * ht x ≤ B := by
        rw [hB, mul_assoc]; exact mul_le_mul_of_nonneg_left hx (by positivity)
      exact ⟨(infinite_place_le_exp_height v x).trans (Real.exp_le_exp.mpr h1),
        (infinite_place_inv_le_exp_height v x).trans (Real.exp_le_exp.mpr h1)⟩
  have h_le_8613 : ∀ f, ht (β f) ≤ c * J := fun f => (hβ f).2.trans (mul_le_mul_of_nonneg_right h_loc_4856 h_loc_16021)
  have bounded_integral_weighted_coeff : ∀ f i, ht (z f i) ≤ c * J := fun f i =>
    (hz f i).trans (mul_le_mul_of_nonneg_right h_loc_4856 h_loc_16021)
  have h_ne_zero_795 : ∀ (v : InfinitePlace F) f, v (β f) ≤ Real.exp B := fun v f => (h_loc_19600 _ (h_le_8613 f) v).1
  have h_loc_13911 : ∀ (v : InfinitePlace F) f, v (β f)⁻¹ ≤ Real.exp B := fun v f => (h_loc_19600 _ (h_le_8613 f) v).2
  have h_loc_12225 : ∀ (v : InfinitePlace F) f i, v (z f i) ≤ Real.exp B := fun v f i =>
    (h_loc_19600 _ (bounded_integral_weighted_coeff f i) v).1
  have h_le_8303 : ∀ f, ∑ i, ht (z f i) ≤ k * (c * J) := fun f => by
    calc ∑ i, ht (z f i) ≤ ∑ _i : ζ, c * J := Finset.sum_le_sum fun i _ => bounded_integral_weighted_coeff f i
      _ = k * (c * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
  obtain ⟨E, h_arg_11541, h_loc_1940, h_loc_18753, h_loc_23431⟩ := hCD F φ (fun f => (β f)⁻¹)
  have hEF : (E : F) ≠ 0 := by exact_mod_cast h_loc_1940.ne'
  have h_loc_4406 : ∀ x : F, ht x⁻¹ = ht x := fun x => by unfold ht; rw [logHeight₁_inv]
  have h_le_1207 : Real.log E ≤ finrank ℚ F * (p * (c * J)) := by
    refine h_loc_18753.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ∑ f, ht (β f)⁻¹ ≤ ∑ _f : φ, c * J :=
          Finset.sum_le_sum fun f _ => by rw [h_loc_4406]; exact h_le_8613 f
      _ = p * (c * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
  have h_le_1489 : 0 ≤ Real.log E := Real.log_nonneg (by exact_mod_cast h_loc_1940)
  choose I hI0 h_arg_5006 hIm using fun f => exists_ideal_with_bounded_lifts hH hCD (z f)
  have h_loc_6997 : ∀ f, (1 : ℝ) ≤ Ideal.absNorm (I f) := fun f => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI0 f)
  have h_le_6562 : ∀ f, Real.log (Ideal.absNorm (I f)) ≤ finrank ℚ F * (finrank ℚ F * k * c * J) :=
    fun f => by
      calc _ ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z f i) := h_arg_5006 f
        _ ≤ (finrank ℚ F : ℝ) ^ 2 * (k * (c * J)) :=
            mul_le_mul_of_nonneg_left (h_le_8303 f) (by positivity)
        _ = _ := by ring
  have h_le_1328 : ∀ f, Real.log (Ideal.absNorm (I f)) / finrank ℚ F ≤ T - B := fun f => by
    rw [div_le_iff₀ h_loc_9470, hT]; linarith [h_le_6562 f]
  choose n' h_arg_12083 h_lt_1163 h_arg_9983 using fun f => exists_ideal_element_place_bounds hP (I f) (hI0 f)
    (fun _ => Real.log (Ideal.absNorm (I f)) / finrank ℚ F)
    (le_of_eq (by rw [sum_infinite_places_eq_sum_embeddings_1]; field_simp))
  choose m hm0 hm hmN using fun f => hIm f (n' f) (h_arg_12083 f)
  choose n hnI form_nonneg_of_mem hnb using fun f => exists_ideal_element_place_bounds hP (I f) (hI0 f)
    (fun v => if a v = f then T else T - B) (by
      calc Real.log (Ideal.absNorm (I f)) ≤ finrank ℚ F * (finrank ℚ F * k * c * J) := h_le_6562 f
        _ = ∑ v : InfinitePlace F, (v.mult : ℝ) * (T - B) := by rw [sum_infinite_places_eq_sum_embeddings_1, hT]; ring
        _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (if a v = f then T else T - B) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (by split_ifs <;> linarith)
            (Nat.cast_nonneg _))
  choose mt h_loc_1803 hmt h_arg_4481 using fun f => hIm f (n f) (hnI f)
  choose y hyI hy0 hyb using fun f => exists_ideal_element_place_bounds hP (⊤ : Ideal (𝓞 F)) top_ne_bot
    (fun v => if a v = f then Y else 0) (by
      rw [Ideal.absNorm_top, Nat.cast_one, Real.log_one]
      exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> linarith))
  have h_loc_11501 : ∀ v : InfinitePlace F, Real.exp (T - δ) ≤ v (n (a v) : F) := fun v => by
    have h := (hnb (a v) v).1; rw [← hδ] at h; simpa using h
  have h_loc_9618 : ∀ (v : InfinitePlace F) f, v (n f : F) ≤ Real.exp (T + δ) := fun v f => by
    have h := (hnb f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    split_ifs <;> linarith
  have h_loc_18913 : ∀ (v : InfinitePlace F) f, a v ≠ f → v (n f : F) ≤ Real.exp (T - B + δ) :=
      fun v f hf => by
    have h := (hnb f v).2; rw [← hδ] at h; simpa [hf] using h
  have h_loc_14805 : ∀ v : InfinitePlace F, Real.exp (Y - δ) ≤ v (y (a v) : F) := fun v => by
    have h := (hyb (a v) v).1; rw [← hδ] at h; simpa using h
  have h_loc_10677 : ∀ (v : InfinitePlace F) f, v (y f : F) ≤ Real.exp (Y + δ) := fun v f => by
    have h := (hyb f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    split_ifs <;> linarith
  have h_loc_2404 : ∀ (v : InfinitePlace F) f, f ≠ a v → v (y f : F) ≤ Real.exp δ := fun v f hf => by
    have h := (hyb f v).2; rw [← hδ] at h; simpa [Ne.symm hf] using h
  have h_loc_611 : ∀ (v : InfinitePlace F) f, v (n' f : F) ≤ Real.exp (T - B + δ) := fun v f => by
    have h := (h_arg_9983 f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    linarith [h_le_1328 f]
  obtain ⟨Θ, hΘ⟩ : ∃ x : F, x = ∑ f, (y f : F) * (n f : F) ^ A / β f := ⟨_, rfl⟩
  have h_loc_14068 : ∀ v : InfinitePlace F, 0 < v Θ ∧
      Y - δ + A * (T - δ) - Real.log 2 ≤ Real.log (v Θ) + Real.log (v (β (a v))) := fun v => by
    rw [hΘ]
    exact dominant_place_term_estimate A (fun f => (y f : F)) (fun f => (n f : F)) β v (a v) Y T δ B
      (fun f => (hβ f).1)
      (h_loc_14805 v) (h_loc_11501 v) (fun f hf => h_loc_2404 v f hf) (h_loc_9618 v) (fun f => h_ne_zero_795 v f)
      (fun f => h_loc_13911 v f) hY
  have h_le_3767 : Θ ≠ 0 := fun h => by
    have h1 := (h_loc_14068 v₀).1; rw [h, map_zero] at h1; exact lt_irrefl _ h1
  have hp0 : (0 : ℝ) < p := by linarith
  have h_loc_9850 : ∀ v : InfinitePlace F,
      v Θ ≤ Real.exp (Real.log p + (Y + δ) + A * (T + δ) + B) := fun v => by
    rw [hΘ]
    calc v (∑ f, (y f : F) * (n f : F) ^ A / β f) ≤ ∑ f, v ((y f : F) * (n f : F) ^ A / β f) :=
          v.1.sum_le _ _
      _ ≤ ∑ _f : φ, Real.exp (Y + δ) * Real.exp (T + δ) ^ A * Real.exp B :=
          Finset.sum_le_sum fun f _ => by
          rw [map_div₀, map_mul, map_pow, div_eq_mul_inv, ← map_inv₀]
          exact mul_le_mul (mul_le_mul (h_loc_10677 v f) (pow_le_pow_left₀ (apply_nonneg _ _) (h_loc_9618 v f) A)
            (pow_nonneg (apply_nonneg _ _) _) (Real.exp_pos _).le) (h_loc_13911 v f) (apply_nonneg _ _)
            (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hp]
          simp only [Real.exp_add, Real.exp_log hp0, Real.exp_nat_mul]
          ring
  have h_loc_9911 : ∀ v : InfinitePlace F,
      Real.exp (Y - δ + A * (T - δ) - Real.log 2 - B) ≤ v Θ := fun v => by
    have h := (h_loc_14068 v).2
    have h2 : Real.log (v (β (a v))) ≤ B := by
      rw [Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr (hβ (a v)).1)]; exact h_ne_zero_795 v (a v)
    rw [← Real.exp_log (h_loc_14068 v).1]
    exact Real.exp_le_exp.mpr (by linarith)
  have h_loc_22396 : ∀ f, (h_arg_11541 f : F) = E * (β f)⁻¹ := fun f => (h_loc_23431 f).1
  obtain ⟨L₀, h_lt_952⟩ : ∃ x : 𝓞 F, x = ∑ f, y f * n f ^ A * h_arg_11541 f := ⟨_, rfl⟩
  have h_loc_25160 : (L₀ : F) = E * Θ := by
    rw [h_lt_952, hΘ, Finset.mul_sum]; push_cast
    refine Finset.sum_congr rfl fun f _ => ?_
    linear_combination (y f : F) * (n f : F) ^ A * h_loc_22396 f
  obtain ⟨AffineLieMorphism, h_finite_79⟩ : ∃ x : φ → 𝓞 F, x = fun f => n' f ^ A * h_arg_11541 f := ⟨_, rfl⟩
  have h_loc_20473 : ∀ f, (AffineLieMorphism f : F) = E * (n' f : F) ^ A / β f := fun f => by
    rw [h_finite_79]; push_cast
    linear_combination (n' f : F) ^ A * h_loc_22396 f
  have h_loc_2681 : (L₀ : F) ≠ 0 := by rw [h_loc_25160]; exact mul_ne_zero hEF h_le_3767
  have h_ne_zero_556 : L₀ ≠ 0 := fun h => h_loc_2681 (by rw [h]; simp)
  obtain ⟨eva_110, h_ne_zero_1104, h_arg_13542, h_arg_3718⟩ := determinant_ideal_norm_identity L₀ AffineLieMorphism h_ne_zero_556
  have h_loc_4451 : (1 : ℝ) ≤ Ideal.absNorm eva_110 := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact h_ne_zero_1104)
  obtain ⟨h_mem_1071, htU⟩ : ∃ x : ℝ, x = Real.log (Ideal.absNorm eva_110) / finrank ℚ F := ⟨_, rfl⟩
  have h_loc_17645 : (finrank ℚ F : ℝ) * h_mem_1071 = Real.log (Ideal.absNorm eva_110) := by rw [htU]; field_simp
  have h_le_1130 : 0 ≤ h_mem_1071 := by rw [htU]; exact div_nonneg (Real.log_nonneg h_loc_4451) h_loc_9470.le
  obtain ⟨U, h_arg_3493, h_loc_10578, h_mem_1589⟩ := exists_ideal_element_place_bounds hP eva_110 h_ne_zero_1104 (fun _ => h_mem_1071)
    (le_of_eq (by rw [sum_infinite_places_eq_sum_embeddings_1, h_loc_17645]))
  obtain ⟨M, g, μ, first_period_eq, hMN, hrel⟩ := h_arg_3718 U h_arg_3493 h_loc_10578
  have h_loc_24697 : ∀ v : InfinitePlace F, v (U : F) ≤ Real.exp (h_mem_1071 + δ) := fun v => by
    have h := (h_mem_1589 v).2; rw [← hδ] at h; exact h
  have h_loc_3105 : ∀ v : InfinitePlace F, Real.exp (h_mem_1071 - δ) ≤ v (U : F) := fun v => by
    have h := (h_mem_1589 v).1; rw [← hδ] at h; exact h
  have h_loc_18499 : (U : F) ≠ 0 := by exact_mod_cast h_loc_10578
  have h_loc_7893 : ∀ v : InfinitePlace F, 0 < v (U : F) := fun v => InfinitePlace.pos_iff.mpr h_loc_18499
  have h_loc_3184 := log_norm_eq_sum_infinite_places hH h_loc_10578
  have h_le_8324 : Real.log (Ideal.absNorm eva_110) - finrank ℚ F * δ ≤ derivation_finset_prod (Algebra.norm ℤ U) := by
    rw [h_loc_3184]
    calc Real.log (Ideal.absNorm eva_110) - finrank ℚ F * δ =
          ∑ v : InfinitePlace F, (v.mult : ℝ) * (h_mem_1071 - δ) := by
          rw [sum_infinite_places_eq_sum_embeddings_1, mul_sub, h_loc_17645]
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          ((Real.le_log_iff_exp_le (h_loc_7893 v)).mpr (h_loc_3105 v)) (Nat.cast_nonneg _)
  have h_le_2907 : derivation_finset_prod (Algebra.norm ℤ U) ≤ Real.log (Ideal.absNorm eva_110) + finrank ℚ F * δ := by
    rw [h_loc_3184]
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (h_mem_1071 + δ) := Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (h_loc_7893 v)).mpr (h_loc_24697 v))
            (Nat.cast_nonneg _)
      _ = _ := by rw [sum_infinite_places_eq_sum_embeddings_1, mul_add, h_loc_17645]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast first_period_eq
  have h_loc_16013 : ∀ q : ℕ, 0 < q → derivation_finset_prod (q : ℤ) = Real.log q := fun q hq => by
    unfold derivation_finset_prod
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hq)]
  have h_le_2254 : Real.log M ≤ finrank ℚ F * δ := by
    have h1 : Real.log M + Real.log (Ideal.absNorm eva_110) = derivation_finset_prod (Algebra.norm ℤ U) := by
      rw [← Real.log_mul (by linarith) (by linarith), ← log_abs_norm_span_singleton h_loc_10578]
      congr 1; exact_mod_cast hMN
    linarith
  have h_loc_14393 : lie_hom_of_commutator (M : 𝓞 F) = Real.log M := by
    rw [← Int.cast_natCast, log_height_int_cast hH, h_loc_16013 M first_period_eq]
  obtain ⟨m', hm'⟩ : ∃ x : ℤ, x = (Ideal.absNorm (Ideal.span {L₀}) : ℤ) := ⟨_, rfl⟩
  have h_ne_zero_1144 : Ideal.absNorm (Ideal.span {L₀}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact h_ne_zero_556
  have h_ne_zero_258 : m' ≠ 0 := by rw [hm']; exact_mod_cast h_ne_zero_1144
  choose g' h_arg_448 h_arg_9493 using fun f => h_arg_13215 F rfl (g f) m' h_ne_zero_258
  choose transfer_of_algebraic_independent_images h_le_515 using h_arg_448
  obtain ⟨extension_set_of_finset, extension_size_le⟩ : L₀ ∣ (m' : 𝓞 F) := by
    rw [hm', Int.cast_natCast]; exact Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _)
  obtain ⟨μ', hμ'⟩ : ∃ x : 𝓞 F, x = μ + extension_set_of_finset * ∑ f, transfer_of_algebraic_independent_images f * AffineLieMorphism f := ⟨_, rfl⟩
  have h_loc_22248 : (M : 𝓞 F) * L₀ = U * (∑ f, g' f * AffineLieMorphism f + μ' * L₀) := by
    have hsum : ∑ f, g f * AffineLieMorphism f = ∑ f, g' f * AffineLieMorphism f + (m' : 𝓞 F) * ∑ f, transfer_of_algebraic_independent_images f * AffineLieMorphism f := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      linear_combination AffineLieMorphism f * h_le_515 f
    rw [hμ']
    linear_combination hrel + U * hsum + U * (∑ f, transfer_of_algebraic_independent_images f * AffineLieMorphism f) * extension_size_le
  have h_loc_21327 : (M : F) * L₀ = U * (∑ f, (g' f : F) * AffineLieMorphism f + μ' * L₀) := by exact_mod_cast h_loc_22248
  have h_le_7154 : Real.log p ≤ p * J := by
    have h := Real.log_le_sub_one_of_pos hp0
    have := mul_le_mul_of_nonneg_left hJ1 hp0.le
    linarith
  have h_loc_5653 : 0 ≤ T + δ := by linarith
  have h_le_7619 : 0 ≤ Y + δ := by linarith
  have h_loc_14764 : (A : ℝ) * δ ≤ A * (2 * finrank ℚ F * J) := mul_le_mul_of_nonneg_left h_le_1626 h_ne_zero_861
  have h_le_7273 : T + δ ≤ h_le_3116 * J := by rw [h_le_7643, hT, hB]; linarith [h_le_1626]
  have h_le_1671 : Y + δ ≤ h_arg_7124 * J := by rw [h_arg_12062, hY, hB]; linarith [h_le_1626, h_loc_14764, h_le_4247]
  obtain ⟨exists_add_hom_ne_zero_on_family, h_le_6593⟩ :
      ∃ x : ℝ, x = Real.log E + (Real.log p + (Y + δ) + A * (T + δ) + B) := ⟨_, rfl⟩
  have h_le_2216 : exists_add_hom_ne_zero_on_family ≤ h_arg_5647 * J := by
    have h1 : (A : ℝ) * (T + δ) ≤ A * (h_le_3116 * J) := mul_le_mul_of_nonneg_left h_le_7273 h_ne_zero_861
    rw [h_le_6593, h_arg_7239]; linarith [h_le_1207, h_le_7154, h_le_1671, h1, hB]
  have h_le_7528 : 0 ≤ exists_add_hom_ne_zero_on_family := by
    have := mul_nonneg h_ne_zero_861 h_loc_5653; rw [h_le_6593]; linarith [Real.log_nonneg hp1]
  have h_loc_24243 : ∀ v : InfinitePlace F, v (E : F) ≤ Real.exp (Real.log E) := fun v => by
    have h := infinite_place_le_exp hH v ((E : ℤ) : 𝓞 F)
    rw [log_height_int_cast hH, h_loc_16013 E h_loc_1940] at h
    simpa using h
  have h_le_6910 : lie_hom_of_commutator L₀ ≤ exists_add_hom_ne_zero_on_family := height_le_of_infinite_place_bound_1 hH L₀ h_le_7528 fun v => by
    rw [h_loc_25160, map_mul, h_le_6593, Real.exp_add]
    exact mul_le_mul (h_loc_24243 v) (h_loc_9850 v) (apply_nonneg _ _) (Real.exp_pos _).le
  have h_le_7821 : Real.log (Ideal.absNorm (Ideal.span {L₀})) ≤ finrank ℚ F * exists_add_hom_ne_zero_on_family := by
    rw [log_abs_norm_span_singleton h_ne_zero_556]
    exact (norm_height_le_finrank_mul hH L₀).trans (mul_le_mul_of_nonneg_left h_le_6910 h_loc_9470.le)
  have h_le_212 : h_mem_1071 ≤ exists_add_hom_ne_zero_on_family := by
    have h1 : Ideal.absNorm eva_110 ≤ Ideal.absNorm (Ideal.span {L₀}) :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero h_ne_zero_1144)
        ⟨Ideal.absNorm (Ideal.span (Set.range fun o : Option φ => Option.elim o L₀ AffineLieMorphism)),
          by rw [← h_arg_13542, mul_comm]⟩
    have h2 : Real.log (Ideal.absNorm eva_110) ≤ Real.log (Ideal.absNorm (Ideal.span {L₀})) :=
      Real.log_le_log (by linarith) (by exact_mod_cast h1)
    rw [htU, div_le_iff₀ h_loc_9470]; linarith
  have h_le_7292 : lie_hom_of_commutator U ≤ h_loc_11205 * J := by
    have h := height_le_of_infinite_place_bound_1 hH U (by linarith : 0 ≤ exists_add_hom_ne_zero_on_family + δ) fun v =>
      (h_loc_24697 v).trans (Real.exp_le_exp.mpr (by linarith))
    rw [hcU]; linarith [h_le_2216, h_le_1626]
  have h_loc_14525 : derivation_finset_prod m' = Real.log (Ideal.absNorm (Ideal.span {L₀})) := by
    rw [hm']; exact h_loc_16013 _ (Nat.pos_of_ne_zero h_ne_zero_1144)
  have h_le_6774 : ∀ f, lie_hom_of_commutator (g' f) ≤ cg * J := fun f => by
    have h1 := h_arg_9493 f
    have h2 : h_arg_7197 * number_field_log_bound F ≤ |h_arg_7197| * J :=
      (mul_le_mul_of_nonneg_right (le_abs_self h_arg_7197) (by linarith)).trans
      (mul_le_mul_of_nonneg_left blo_104 (abs_nonneg _))
    have h3 : (finrank ℚ F : ℝ) * exists_add_hom_ne_zero_on_family ≤ finrank ℚ F * (h_arg_5647 * J) :=
      mul_le_mul_of_nonneg_left h_le_2216 h_loc_9470.le
    rw [h_loc_14525] at h1; rw [hcg]; linarith [h_le_7821]
  have h_le_2037 : 0 ≤ cg * J := (integral_weight_nonneg hH (g' (a v₀))).trans (h_le_6774 (a v₀))
  have h_loc_12721 : ∀ (v : InfinitePlace F) f, v ((AffineLieMorphism f : F) / L₀) ≤ 1 := fun v f => by
    have h_loc_10407 := (hβ f).1
    rw [h_loc_20473, h_loc_25160]
    have e : E * (n' f : F) ^ A / β f / (E * Θ) = (n' f : F) ^ A * (β f)⁻¹ * Θ⁻¹ := by field_simp
    rw [e, map_mul, map_mul, map_pow, map_inv₀, map_inv₀]
    have h1 : v (n' f : F) ^ A ≤ Real.exp (A * (T - B + δ)) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (apply_nonneg _ _) (h_loc_611 v f) A
    have h2 : (v (β f))⁻¹ ≤ Real.exp B := by rw [← map_inv₀]; exact h_loc_13911 v f
    have h3 : (v Θ)⁻¹ ≤ Real.exp (-(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
      rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) (h_loc_9911 v)
    have h4 : A * (T - B + δ) + B + -(Y - δ + A * (T - δ) - Real.log 2 - B) ≤ 0 := by
      have exc_100 : Real.log 2 ≤ Real.log (2 * Fintype.card φ) :=
        Real.log_le_log two_pos (by rw [← hp]; linarith)
      have hAB : 0 ≤ (A : ℝ) * B := mul_nonneg h_ne_zero_861 hB0
      rw [hY]; linarith
    calc v (n' f : F) ^ A * (v (β f))⁻¹ * (v Θ)⁻¹ ≤
          Real.exp (A * (T - B + δ)) * Real.exp B *
            Real.exp (-(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
          gcongr
      _ = Real.exp (A * (T - B + δ) + B + -(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr h4
  have h_loc_14051 : (μ' : F) = (M : F) / U - ∑ f, (g' f : F) * ((AffineLieMorphism f : F) / L₀) := by
    have e : ∑ f, (g' f : F) * ((AffineLieMorphism f : F) / L₀) = (∑ f, (g' f : F) * AffineLieMorphism f) / L₀ := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun f _ => (mul_div_assoc _ _ _).symm
    rw [e]; field_simp; linear_combination -h_loc_21327
  have h_loc_5876 : ∀ v : InfinitePlace F, v (M : F) ≤ Real.exp (finrank ℚ F * δ) := fun v => by
    have h := infinite_place_le_exp hH v (M : 𝓞 F)
    rw [h_loc_14393] at h
    have h' : v (M : F) ≤ Real.exp (Real.log M) := by simpa using h
    exact h'.trans (Real.exp_le_exp.mpr h_le_2254)
  have h_loc_751 : (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J + (1 + p) * J =
      period_growth * J := by
    rw [h_le_1868]; ring
  have h_loc_20996 : ∀ v : InfinitePlace F, v (μ' : F) ≤ Real.exp (period_growth * J) := fun v => by
    rw [h_loc_14051]
    have hsub : v ((M : F) / U - ∑ f, (g' f : F) * ((AffineLieMorphism f : F) / L₀)) ≤
        v ((M : F) / U) + v (∑ f, (g' f : F) * ((AffineLieMorphism f : F) / L₀)) := by
      calc v ((M : F) / U - ∑ f, (g' f : F) * ((AffineLieMorphism f : F) / L₀)) =
            v.1 ((M : F) / U + -∑ f, (g' f : F) * ((AffineLieMorphism f : F) / L₀)) := by
            rw [InfinitePlace.coe_apply, sub_eq_add_neg]
        _ ≤ v.1 ((M : F) / U) + v.1 (-∑ f, (g' f : F) * ((AffineLieMorphism f : F) / L₀)) := v.1.add_le _ _
        _ = _ := by rw [AbsoluteValue.map_neg]; rfl
    have hMU : v ((M : F) / U) ≤ Real.exp (finrank ℚ F * δ + δ) := by
      rw [map_div₀, div_eq_mul_inv, Real.exp_add]
      have h1 : (v (U : F))⁻¹ ≤ Real.exp δ := by
        calc (v (U : F))⁻¹ ≤ (Real.exp (h_mem_1071 - δ))⁻¹ := inv_anti₀ (Real.exp_pos _) (h_loc_3105 v)
          _ = Real.exp (δ - h_mem_1071) := by rw [← Real.exp_neg]; congr 1; ring
          _ ≤ Real.exp δ := Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul (h_loc_5876 v) h1 (inv_nonneg.mpr (apply_nonneg _ _)) (Real.exp_pos _).le
    have hS : v (∑ f, (g' f : F) * ((AffineLieMorphism f : F) / L₀)) ≤ p * Real.exp (cg * J) := by
      calc v (∑ f, (g' f : F) * ((AffineLieMorphism f : F) / L₀)) ≤ ∑ f, v ((g' f : F) * ((AffineLieMorphism f : F) / L₀)) :=
            v.1.sum_le _ _
        _ ≤ ∑ _f : φ, Real.exp (cg * J) := Finset.sum_le_sum fun f _ => by
            rw [map_mul]
            calc v (g' f : F) * v ((AffineLieMorphism f : F) / L₀) ≤ Real.exp (cg * J) * 1 :=
                  mul_le_mul ((infinite_place_le_exp hH v (g' f)).trans (Real.exp_le_exp.mpr (h_le_6774 f)))
                    (h_loc_12721 v f) (apply_nonneg _ _) (Real.exp_pos _).le
              _ = _ := mul_one _
        _ = p * Real.exp (cg * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
    have tan_101 : 0 ≤ (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := by positivity
    have ha : (finrank ℚ F : ℝ) * δ + δ ≤ (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := by
      have := mul_le_mul_of_nonneg_left h_le_1626 h_loc_9470.le; linarith
    have e1 : Real.exp (finrank ℚ F * δ + δ) ≤
        Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) :=
      Real.exp_le_exp.mpr (by linarith)
    have e2 : Real.exp (cg * J) ≤
        Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) :=
      Real.exp_le_exp.mpr (by linarith)
    have spe_100 := mul_le_mul_of_nonneg_left e2 hp0.le
    have hp' : 1 + p ≤ Real.exp ((1 + p) * J) :=
      (by linarith [Real.add_one_le_exp p] : 1 + p ≤ Real.exp p).trans (Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_left hJ1 (by linarith : (0 : ℝ) ≤ 1 + p); linarith))
    calc _ ≤ v ((M : F) / U) + v (∑ f, (g' f : F) * ((AffineLieMorphism f : F) / L₀)) := hsub
      _ ≤ Real.exp (finrank ℚ F * δ + δ) + p * Real.exp (cg * J) := add_le_add hMU hS
      _ ≤ (1 + p) * Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) := by
          linarith
      _ ≤ Real.exp ((1 + p) * J) *
            Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) :=
          mul_le_mul_of_nonneg_right hp' (Real.exp_pos _).le
      _ = Real.exp (period_growth * J) := by rw [← Real.exp_add, ← h_loc_751]; congr 1; ring
  have h_le_4029 : 0 ≤ period_growth * J := by
    rw [← h_loc_751]
    have : 0 ≤ (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := by positivity
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + p) h_loc_16021
    linarith
  have h_le_3717 : ∀ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) ≤
      finrank ℚ F * δ := fun f => by
    have h_loc_20215 : (n' f : F) ≠ 0 := by exact_mod_cast h_lt_1163 f
    have h_mem_1729 : Ideal.absNorm (Ideal.span {n' f}) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact h_lt_1163 f
    have h_loc_4948 : Ideal.absNorm (Ideal.span (Set.range (m f))) ≠ 0 := fun h =>
      h_mem_1729 (by rw [← hmN f, h, zero_mul])
    have h_le_2447 : Ideal.absNorm (I f) ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI0 f
    have h1 : Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) +
        Real.log (Ideal.absNorm (I f)) =
        derivation_finset_prod (Algebra.norm ℤ (n' f)) := by
      rw [← Real.log_mul (by exact_mod_cast h_loc_4948) (by exact_mod_cast h_le_2447),
        ← log_abs_norm_span_singleton (h_lt_1163 f)]
      congr 1; exact_mod_cast hmN f
    have h2 : derivation_finset_prod (Algebra.norm ℤ (n' f)) ≤ Real.log (Ideal.absNorm (I f)) + finrank ℚ F * δ := by
      rw [log_norm_eq_sum_infinite_places hH (h_lt_1163 f)]
      calc _ ≤ ∑ v : InfinitePlace F,
            (v.mult : ℝ) * (Real.log (Ideal.absNorm (I f)) / finrank ℚ F + δ) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
              ((Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr h_loc_20215)).mpr
                (by have h := (h_arg_9983 f v).2; rw [← hδ] at h; exact h)) (Nat.cast_nonneg _)
        _ = _ := by rw [sum_infinite_places_eq_sum_embeddings_1, mul_add]; congr 1; field_simp
    linarith
  have hfin := local_integral_family_estimate A z β a b hzb (fun f => (hβ f).1) Θ E h_le_3767 hEF n' h_lt_1163 m hm0 hm
    L₀ AffineLieMorphism h_loc_25160 h_loc_20473 eva_110 h_arg_13542
  have hinf : (finrank ℚ F : ℝ) * (Y - δ + A * (T - δ) - Real.log 2) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v Θ) + Real.log (v (β (a v)))) := by
    rw [← sum_infinite_places_eq_sum_embeddings_1]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h_loc_14068 v).2 (Nat.cast_nonneg _)
  have h_loc_12456 : (A : ℝ) * ∑ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) ≤
      A * (p * (finrank ℚ F * δ)) := by
    apply mul_le_mul_of_nonneg_left _ h_ne_zero_861
    calc _ ≤ ∑ _f : φ, (finrank ℚ F : ℝ) * δ := Finset.sum_le_sum fun f _ => h_le_3717 f
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
  have hlo_102 : 3 * (finrank ℚ F : ℝ) * δ + 2 * A * finrank ℚ F * δ + A * (p * (finrank ℚ F * δ)) +
      finrank ℚ F * Real.log 2 ≤ N * number_field_log_bound F := by
    have h1 : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F * number_field_log_bound F :=
      mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos two_pos).trans (by linarith))
        h_loc_9470.le
    have h2 : cF * number_field_log_bound F ≤ N * number_field_log_bound F := mul_le_mul_of_nonneg_right hNF (by linarith)
    rw [hcF] at h2; rw [hδ]; linarith [h1, h2]
  refine ⟨fun f s => cond s (n f) (n' f), fun f s i => cond s (mt f (some i)) (m f (some i)),
    y, g', U,
    (M : 𝓞 F), μ', T + δ, Y + δ, ?_, ?_, h_le_7273.trans (mul_le_mul_of_nonneg_right h_le_2280 h_loc_16021),
    h_le_1671.trans (mul_le_mul_of_nonneg_right h_arg_1097 h_loc_16021), h_loc_10578,
    h_le_7292.trans (mul_le_mul_of_nonneg_right h_loc_17169 h_loc_16021),
    ?_, ?_, (height_le_of_infinite_place_bound_1 hH μ' h_le_4029 h_loc_20996).trans (mul_le_mul_of_nonneg_right h_le_5447 h_loc_16021),
    ?_, ?_, ?_⟩
  · intro f s
    cases s <;> simp only [Bool.cond_false, Bool.cond_true]
    · refine ⟨h_lt_1163 f, ?_, fun i => ⟨hm f i, ?_⟩⟩
      · exact height_le_of_infinite_place_bound_1 hH _ h_loc_5653 fun v =>
          (h_loc_611 v f).trans (Real.exp_le_exp.mpr (by linarith))
      · exact height_le_of_infinite_place_bound_1 hH _ h_loc_5653 fun v => by
          rw [hm f i, map_mul]
          calc v (n' f : F) * v (z f i) ≤ Real.exp (T - B + δ) * Real.exp B :=
                mul_le_mul (h_loc_611 v f) (h_loc_12225 v f i) (apply_nonneg _ _) (Real.exp_pos _).le
            _ = Real.exp (T + δ) := by rw [← Real.exp_add]; congr 1; ring
    · refine ⟨form_nonneg_of_mem f, ?_, fun i => ⟨hmt f i, ?_⟩⟩
      · exact height_le_of_infinite_place_bound_1 hH _ h_loc_5653 fun v => h_loc_9618 v f
      · exact height_le_of_infinite_place_bound_1 hH _ h_loc_5653 fun v => by
          rw [hmt f i, map_mul]
          by_cases hav : a v = f
          · calc v (n f : F) * v (z f i) ≤ Real.exp (T + δ) * 1 :=
                  mul_le_mul (h_loc_9618 v f) (by rw [← hav]; exact hza v i) (apply_nonneg _ _)
                    (Real.exp_pos _).le
              _ = _ := mul_one _
          · calc v (n f : F) * v (z f i) ≤ Real.exp (T - B + δ) * Real.exp B :=
                  mul_le_mul (h_loc_18913 v f hav) (h_loc_12225 v f i) (apply_nonneg _ _) (Real.exp_pos _).le
              _ = Real.exp (T + δ) := by rw [← Real.exp_add]; congr 1; ring
  · intro f
    exact ⟨height_le_of_infinite_place_bound_1 hH _ h_le_7619 fun v => h_loc_10677 v f,
      (h_le_6774 f).trans (mul_le_mul_of_nonneg_right h_loc_19305 h_loc_16021)⟩
  · intro h
    have h' : ((M : 𝓞 F) : F) = 0 := by rw [h]; simp
    have : (M : F) = 0 := by simpa using h'
    exact absurd this (by exact_mod_cast first_period_eq.ne')
  · rw [h_loc_14393]
    calc Real.log M ≤ finrank ℚ F * δ := h_le_2254
      _ = scaled_observable_family * number_field_log_bound F := by rw [hcM, hδ]; ring
      _ ≤ N * number_field_log_bound F := mul_le_mul_of_nonneg_right hNM (by linarith)
  · simp only [Bool.cond_true]; rw [← hΘ]; exact h_le_3767
  · simp only [Bool.cond_true, Bool.cond_false]
    rw [← hΘ]
    have h := h_loc_21327
    rw [h_loc_25160] at h
    simp only [h_loc_20473] at h
    have hs : ∑ f, (g' f : F) * (E * (n' f : F) ^ A / β f) =
        E * ∑ f, (g' f : F) * (n' f : F) ^ A / β f := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
    rw [hs] at h
    push_cast
    apply mul_left_cancel₀ hEF
    linear_combination h
  · linarith [hfin, hinf, h_loc_12456, h_le_8324, hlo_102]


end w_arith.V.EffectiveForm_1.FiniteIndexData
