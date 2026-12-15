import P.IsDedekindOrder_M64888

noncomputable section

namespace w_arith.EffectiveForm_1

open ValuedFieldExtensions_5 ValuedFieldExtensions_5.valued_extension_condition
open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 Polynomial Val
open scoped NNReal Classical

theorem dedekind_polynomial_relation : finite_place_condition_38 := by
  intro pl V hF cg definable_vector_combination lm ⟨c₁, scaled_matrix_product_expansion, hc₁⟩
  refine ⟨fun p => c₁ p.1 * (p.2 + 2), by fun_prop, fun d J => ?_⟩
  obtain ⟨A, eA, hA, hp⟩ := hc₁ d
  refine ⟨A * (J + 2), by rw [eA], by positivity, ?_⟩
  clear eA hc₁
  intro F K _ _ _ _ _ _ n C hd P X s r N g n₀ n₁ b u η B e S ν hex_100 hmo hgen hg h₀ h₁ hodd log_height_rat_cast_le_1 ⟨κ, hκ, h_arg_6368, h_loc_15533⟩ hS
  have hL := (pl.plain F).2.2.2.1
  have hB : 0 ≤ B := by simpa using h_arg_6368 ∅
  have hn : 0 ≤ ∑ l ∈ S, sum_sq_norm_inner_matrix_mul_vec_eq l := Finset.sum_nonneg fun l _ => (P.coordinate_bound_pos_and_attained l).le
  have blo_104 : 0 ≤ (J : ℝ) * (B + algebraic_dependence_over_tower F + 1) := by positivity
  have hJ' : 0 ≤ (J : ℝ) * ∑ l ∈ S, sum_sq_norm_inner_matrix_mul_vec_eq l := by positivity
  have h4 : ∃ q : F, q ≠ 0 ∧ ht (fun _ : Fin g => up q) ≤ A * (J + 2) * (B + ∑ l ∈ S, sum_sq_norm_inner_matrix_mul_vec_eq l + algebraic_dependence_over_tower F + 1) ∧
      ∀ l ∈ S, l q = l (P.π l) := by
    obtain ⟨z, hz, hz'⟩ := hp F hd Unit S (fun l _ => P.π l) sum_sq_norm_inner_matrix_mul_vec_eq fun l _ =>
      ⟨(P.coordinate_bound_pos_and_attained l).le, fun _ => (P.valuation_prime_and_root_lt_one l).le.trans (Real.one_le_exp (P.coordinate_bound_pos_and_attained l).le)⟩
    have h_loc_12379 : ht (fun x => up (z x)) ≤ A * (J + 2) * (B + ∑ l ∈ S, sum_sq_norm_inner_matrix_mul_vec_eq l + algebraic_dependence_over_tower F + 1) := by
      refine hz'.trans ?_
      rw [Finset.sum_add_distrib, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hA
    have h5 : ∀ l ∈ S, l (z ()) = l (P.π l) := fun l hl => by
      have mixed_anticommutator_eq_scaled_delta := hz l hl ()
      rw [← P.size] at mixed_anticommutator_eq_scaled_delta
      have y2 := l.add_le (z () - P.π l) (P.π l)
      have h_le_4472 := l.add_le (z ()) (P.π l - z ())
      have distinguished_value_2 : l (P.π l - z ()) = l (z () - P.π l) := l.1.map_sub _ _
      rw [sub_add_cancel, max_eq_right mixed_anticommutator_eq_scaled_delta.le] at y2
      rw [add_sub_cancel, distinguished_value_2] at h_le_4472
      exact le_antisymm y2 ((le_max_iff.1 h_le_4472).resolve_right mixed_anticommutator_eq_scaled_delta.not_ge)
    by_cases h0 : z () = 0
    · refine ⟨1, one_ne_zero, (pl.part.1 _ _ _ _ fun j => by simp).2.trans h_loc_12379, fun l hl => ?_⟩
      have := h5 l hl
      rw [h0, map_zero] at this
      exact (this.not_lt (P.localized_indicator_weight_sub_eq l)).elim
    · exact ⟨z (), h0, (pl.part.1 Unit (Fin g) (fun x => up (z x)) (fun _ => up (z ()))
        fun j => .inr (.inr ⟨(), rfl⟩)).2.trans h_loc_12379, h5⟩
  obtain ⟨q, hq, hq', hq''⟩ := h4
  have h1 : ∀ l, ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F, l ∈ S → (∀ w i j, l (c₀ w i j) ≤ Real.exp (κ l)) ∧
      ∀ c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
        (∀ w i j, l (c w i j - c₀ w i j) < Real.exp (-(κ l + (J + 1 : ℕ) * sum_sq_norm_inner_matrix_mul_vec_eq l))) →
          (∀ w ∈ homogeneous_elimination_estimate n₀ n₁, (c w).det ≠ 0) ∧ ∀ v β, UniformSectionFrameBounds v l → ⇑v = Val.hom_100 β →
            Num_100 β X b (homogeneous_elimination_estimate n₀ n₁) (aeval_preserves_congruence e c) (ν l).ν ∧ WronskianValuationBounds v X n₀ n₁ (aeval_preserves_congruence e c) (up q) (ν l).ν (ν l).m 0 := fun l => by
    by_cases hl : l ∈ S
    swap
    · exact ⟨0, fun h => (hl h).elim⟩
    obtain ⟨v, t, wed_100, ht, ev, h_loc_19040⟩ := h_loc_15533 l (hS l hl).1
    obtain ⟨G, g1, g2⟩ := (hS l hl).2
    have lift_compatibility_of_intertwining := definable_vector_combination F K n C X s N g _ b l _ G hex_100 hgen hg (fun w => elimination_indices_mem h₀ h₁) (hS l hl).1 g1
    obtain ⟨T, g1, -⟩ := g1
    obtain ⟨c₀, h, h'⟩ := lm F K n C X s g _ b l _ e G v t (κ l) hex_100.branch hgen hg (fun w => elimination_indices_mem h₀ h₁)
      (by simp [homogeneous_elimination_estimate]) log_height_rat_cast_le_1 (fun w hw => (g1 w (elimination_indices_mem h₀ h₁ hw)).2) lift_compatibility_of_intertwining wed_100 ht ev h_loc_19040
    have lq : l q < 1 := hq'' l hl ▸ P.valuation_prime_and_root_lt_one l
    refine ⟨c₀, fun _ => ⟨h, fun c hc => ?_⟩⟩
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := h' c (q ^ (J + 1)) (by rw [map_pow]; exact pow_lt_one₀ (apply_nonneg _ _) lq J.succ_ne_zero)
      fun w _ i j => (mul_le_mul_of_nonneg_right (hc w i j).le (Real.exp_pos _).le).trans_eq (by
        rw [map_pow, hq'' l hl, P.size, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring)
    refine ⟨shifted_commutator_sandwich_eq_zero, fun v β wed_100 hβ => ⟨mul_106 v β wed_100 hβ, square_corner_independence_bound wed_100.1 (b := b) ((wed_100.valuation_comparison_of_uniformizer q).2 lq).le (ν l).nat_abs_le_level_bound
      (((hF K X).1 g _ hgen hg (by omega)).2 _ (g1 _ (by omega)).1) (hβ ▸ (lift_compatibility_of_intertwining v β wed_100 hβ).mab_100 _ (by simp [homogeneous_elimination_estimate]))
      (hβ ▸ (mul_106 v β wed_100 hβ).mab_100 _ (by simp [homogeneous_elimination_estimate])) (by simpa only [map_pow] using ad_mul_vec_eq_inclusion_mul_ad_mul_projection v wed_100)
      (g2 n₀ n₁ h₀ h₁ hodd q v wed_100 lq (hq'' l hl ▸ P.top l))⟩⟩
  choose c₀ hc₀ using h1
  choose z hz hz' using fun w => hp F hd (Fin (dim g w) × Fin (dim g w)) S (fun l x => c₀ l w x.1 x.2)
    (fun l => κ l + (J + 1 : ℕ) * sum_sq_norm_inner_matrix_mul_vec_eq l) fun l hl => by
      have := mul_nonneg (J + 1).cast_nonneg (P.coordinate_bound_pos_and_attained l).le
      exact ⟨add_nonneg (hκ l) this, fun x => ((hc₀ l hl).1 w _ _).trans (Real.exp_le_exp.2 (by linarith))⟩
  have h_loc_12379 : ∀ w, ht (fun x => up (z w x)) ≤ A * (J + 2) * (B + ∑ l ∈ S, sum_sq_norm_inner_matrix_mul_vec_eq l + algebraic_dependence_over_tower F + 1) := fun w => by
    have mixed_anticommutator_eq_scaled_delta := h_arg_6368 S
    refine (hz' w).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) hA
  rcases S.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · exact ⟨fun _ _ => 1, q, ⟨hq, hq', fun _ w _ => ⟨by simp, fun i => (pl.part.1 _ _ _ _ fun j => by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]).2.trans (h_loc_12379 w)⟩⟩, by simp⟩
  have h3 := fun l hl => (hc₀ l hl).2 (fun w => .of fun i j => z w (i, j)) fun w i j => hz w l hl (i, j)
  refine ⟨fun _ w => .of fun i j => z w (i, j), q, ⟨hq, hq', fun _ w hw => ⟨(h3 l₀ hl₀).1 w hw, fun i =>
    (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨(i, j), rfl⟩)).2.trans (h_loc_12379 w)⟩⟩,
    fun l hl => ⟨hq'' l hl, fun v wed_100 k => ?_⟩⟩
  obtain ⟨β, hβ⟩ := V.valuation_compatibility_16 base_field v (nat_cast_le_one_of_nonarchimedean_1 wed_100.1)
  refine ⟨cg F K n C P X s r N g _ n₀ n₁ b u η _ q v β l hex_100 hmo (by omega) hodd wed_100 hβ hq
    (hq'' l hl ▸ P.valuation_prime_and_root_lt_one l) (fun w hw j γ hγ => ?_) ((h3 l hl).2 v β wed_100 hβ).1, ((h3 l hl).2 v β wed_100 hβ).2⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, C.map_aeval_eq_aeval_map_of_compatible, hγ, log_height_rat_cast_le_1 w hw i γ hγ]

end w_arith.EffectiveForm_1
