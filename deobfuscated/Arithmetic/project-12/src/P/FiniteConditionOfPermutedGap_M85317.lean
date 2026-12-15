import P.BaseCondition_M31026
import P.RatioMultiplierMono_M20330

namespace w_arith.LevelSeven_1
open w_arith.PolyValuations Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {w : Valuation F Γ} {δ q : F → F}
  {u : Fin 4 → F}

theorem finite_condition_of_permuted_gap (hu : ∀ i, u i ≠ 0) (σ : Equiv.Perm (Fin 4)) (h : o153732 D w (u ∘ σ) < f670928 D w u) : exists_transformed_value_lt_threshold D w u := by
  rw [o153732, pp_comp_perm_1, pp_comp_perm_1, max_lt_iff] at h
  have p : ∀ a b, (a = σ 0 ∧ b = σ 1 ∨ a = σ 1 ∧ b = σ 0) ∨ a = σ 2 ∧ b = σ 3 ∨ a = σ 3 ∧ b = σ 2 →
      pp D w u a b < f670928 D w u := by
    rintro a b ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [h.1, (pair_value_symmetric w hu _ _).trans_lt h.1, h.2, (pair_value_symmetric w hu _ _).trans_lt h.2]
  obtain ⟨i, c⟩ := (by decide : ∀ σ : Equiv.Perm (Fin 4), ∃ i : Fin 3, ∀ a b,
    a = Equiv.swap 1 i.succ 0 ∧ b = Equiv.swap 1 i.succ 1 ∨ a = Equiv.swap 1 i.succ 2 ∧ b = Equiv.swap 1 i.succ 3 →
      (a = σ 0 ∧ b = σ 1 ∨ a = σ 1 ∧ b = σ 0) ∨ a = σ 2 ∧ b = σ 3 ∨ a = σ 3 ∧ b = σ 2) σ
  exact ⟨i, by
    rw [mul_eq_map_inv_of_inv_eq, o153732, pp_comp_perm_1, pp_comp_perm_1]; exact max_lt (p _ _ (c _ _ (.inl ⟨rfl, rfl⟩))) (p _ _ (c _ _ (.inr ⟨rfl, rfl⟩)))⟩

theorem minor_lt_of_first_pair_lt (s : Com_101 D u) (analytic_at_of_local_condition : w (u 0) < n746359 w u) (l1 : w (u 1) < n746359 w u) : o153732 D w u < f670928 D w u := by
  obtain ⟨-, -, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := (four_max_cases s (w.map_add_lt analytic_at_of_local_condition l1)).resolve_left fun c => analytic_at_of_local_condition.ne c.1
  have v2 := s.ne 2; have v3 := s.ne 3
  obtain ⟨def_101, ist_100⟩ := s.sum_mul_log_deriv_ratio_eq_zero
  obtain ⟨i, j, n, -, e, n0⟩ := exists_maximal_coordinate_minor s w
  have key : ∀ (c x y f : F) k, w x ≤ w y → c * y ^ 7 = f * bounded_aeval_of_common_denominator D u k 3 3 → w f < 1 → w (c * x ^ 7) < f670928 D w u :=
    fun c x y f k h1 h2 h3 => calc
      _ ≤ w (c * y ^ 7) := by simp only [map_mul, map_pow]; gcongr
      _ ≤ w f * f670928 D w u := by rw [h2, map_mul, ← valuation_approximation_eq triple_sub_one_mul_eq_zero]; exact mul_le_mul_right (scale_weight_bound_1 _ _ _ _) _
      _ < _ := mul_lt_of_lt_one_left (zero_lt_iff.2 (by rw [e]; simpa using n0)) h3
  have cont_diff_at_smul_fderiv_apply : ∀ {a b : F}, w a < n746359 w u → w b = n746359 w u → w (a / b) < 1 := fun h c => by
    rwa [map_div₀, c, div_lt_one₀ (zero_le'.trans_lt h)]
  have dominates_ackermann_of_graded_generators : ∀ {a : F}, w a < n746359 w u → w ((a / u 2) ^ 6) < 1 := fun h => by
    rw [map_pow]; exact pow_lt_one₀ zero_le' (cont_diff_at_smul_fderiv_apply h mem_subfield_of_algebraic_sequence) (by norm_num)
  rw [o153732, valuation_approximation_eq triple_sub_one_mul_eq_zero, valuation_approximation_eq triple_sub_one_mul_eq_zero, bounded_aeval_of_common_denominator, bounded_aeval_of_common_denominator, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, def_101,
    show exists_integral_adjoint_separator D (u 2 / u 3) = -(u 0 * exists_integral_adjoint_separator D (u 0 / u 3) / u 2 + u 1 * exists_integral_adjoint_separator D (u 1 / u 3) / u 2) by
      rw [← add_div, ← neg_div, eq_div_iff v2]; linear_combination ist_100]
  refine max_lt ((le_max_iff.1 (w.map_sub _ _)).elim (fun h => key _ _ _ _ 0 h ?_ (cont_diff_at_smul_fderiv_apply l1 triple_sub_one_mul_eq_zero))
    fun h => key _ _ _ _ 1 h ?_ (cont_diff_at_smul_fderiv_apply analytic_at_of_local_condition triple_sub_one_mul_eq_zero)) ((le_max_iff.1 ((w.map_neg _).trans_le (w.map_add _ _))).elim
      (fun h => key _ _ _ _ 0 h ?_ (dominates_ackermann_of_graded_generators analytic_at_of_local_condition)) fun h => key _ _ _ _ 1 h ?_ (dominates_ackermann_of_graded_generators l1)) <;>
    unfold bounded_aeval_of_common_denominator <;> generalize exists_integral_adjoint_separator D _ = x <;> field_simp

theorem section_factor_neg_neg_error (ap : WeightedFiberEstimate 2 w δ) (power_growth_estimate_of_le_pow : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {L : Γ}
    (h2 : w (exists_integral_adjoint_separator D g) ≤ L) (h3 : w (exists_integral_adjoint_separator D h) ≤ L) : w (sec_103 D δ (-g) (-h) - sec_103 D δ g h) ≤ L := by
  have d0 : δ 0 = 0 := by simpa using ap.add 0 0
  have r : ∀ g, g ≠ 0 → w ((δ g + δ (-g)) / (2 * g)) ≤ 1 := fun g hg => by
    have := ap.add g (-g)
    rw [add_neg_cancel, d0, zero_sub, ← neg_add', w.map_neg, w.map_neg, max_self] at this
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [power_growth_estimate_of_le_pow, hg])), map_mul]; simpa using this
  rw [show sec_103 D δ (-g) (-h) - sec_103 D δ g h = (δ h + δ (-h)) / (2 * h) * exists_integral_adjoint_separator D g - (δ g + δ (-g)) / (2 * g) * exists_integral_adjoint_separator D h by
    simp only [sec_103, symbol, exists_integral_adjoint_separator, map_neg]; field_simp; ring]
  refine w.map_sub_le ?_ ?_ <;> rw [map_mul]
  exacts [(mul_le_of_le_one_left' (r h hh)).trans h2, (mul_le_of_le_one_left' (r g hg)).trans h3]

theorem valuation_gram_eq_factor_sq (fr : QuadraticValuationEstimates w δ q) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {L : Γ} (h2 : w (exists_integral_adjoint_separator D g) ≤ L)
    (h3 : w (exists_integral_adjoint_separator D h) ≤ L) (lt : L < w (sec_103 D δ g h)) : w (gram_form_eq_quadratic_of_sum D δ q g h) = w (sec_103 D δ g h) ^ 2 := by
  have b : ∀ a x, a ≠ 0 → w x ≤ L → w (q a / a ^ 2 * x ^ 2) ≤ L ^ 2 := fun a x ha hx => by
    rw [map_mul, map_pow w x]
    refine (mul_le_of_le_one_left' ?_).trans (pow_le_pow_left₀ zero_le' hx 2)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [ha])), map_pow]; exact fr.bound a
  rw [← map_pow, gram_form_eq_quadratic_of_sum, add_assoc, add_assoc]
  refine w.map_add_eq_of_lt_left (lt_of_le_of_lt (w.map_add_le (b _ _ hg h3) (w.map_add_le (b _ _ hh h2) ?_)) ?_)
  · rw [map_mul, sq]; exact mul_le_mul' h2 h3
  · rw [map_pow]; exact pow_lt_pow_left₀ lt zero_le' two_ne_zero

theorem peel {a b : F} {Y : Γ} (h : w a ≤ Y) (h' : w (a - b) ≤ Y) : w b ≤ Y := by
  simpa using w.map_sub_le h h'

theorem permuted_constraint_reduction [CharZero K] (s : Com_101 D u) (h2 : w 2 < 1) (ap : WeightedFiberEstimate 2 w δ)
    (fr : QuadraticValuationEstimates w δ q) (nz : ¬ exists_transformed_value_lt_threshold D w u) (un : ∀ i, w (u i) = n746359 w u)
    (low : ∀ (σ : Equiv.Perm (Fin 4)) E, valuation_constraint D w δ q (u ∘ σ) E → exists_fixed_tripotent_of_idempotent w (u ∘ σ) E ≤ w 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D w δ u) :
    ∃ t : F, t ≠ 0 ∧ w t ^ 98 = arithmetic_compatibility_of_three_comparisons D w δ u ∧ (∀ i j, w (exists_integral_adjoint_separator D (u i / u j)) ≤ w t) ∧ ∀ σ : Equiv.Perm (Fin 4),
      (w (exists_integral_adjoint_separator D (u (σ 0) / u (σ 1))) = w t ∨ w (exists_integral_adjoint_separator D (u (σ 2) / u (σ 3))) = w t) ∧
      w (transfer_derivation_bounds D δ q (u ∘ σ)) ≤ w 2 * w t ^ 2 ∧ size D w δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)) ≤ w t ∧
      size D w δ (-u (σ 1) / u (σ 3)) (-u (σ 2) / u (σ 3)) ≤ w t := by
  have power_growth_estimate_of_le_pow : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  have is_compatible_lie_extension : n746359 w u ≠ 0 := un 0 ▸ (w.ne_zero_iff.2 (s.ne 0))
  have tendsto_inv_pow_at_top_zero := fun i j => div_ne_zero (s.ne i) (s.ne j)
  have P : w (∏ i, u i) = n746359 w u ^ 4 := by simp [un]
  have p : ∀ i j, pp D w u i j = w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 := fun i j => by
    rw [pp, map_mul, map_mul, un, un, map_pow, ← sq, mul_div_cancel_left₀ _ (pow_ne_zero _ is_compatible_lie_extension)]
  obtain ⟨a, b, n, hn, e, n0⟩ := exists_maximal_coordinate_minor s w
  rw [← valuation_approximation_eq hn, p] at e
  have t0 : exists_integral_adjoint_separator D (u a / u b) ≠ 0 := fun z => n0 (by simp [bounded_aeval_of_common_denominator, z])
  generalize exists_integral_adjoint_separator D (u a / u b) = t at e t0
  have h_loc_19327 : 0 < w t := zero_lt_iff.2 (by simpa)
  have le : ∀ i j, w (exists_integral_adjoint_separator D (u i / u j)) ≤ w t := fun i j =>
    le_of_pow_le_pow_left₀ (n := 7) (by norm_num) zero_le' (by rw [← p, ← e]; exact scale_weight_bound_1 _ _ _ _)
  have le' : ∀ i j, w (exists_integral_adjoint_separator D (-(u i / u j))) ≤ w t := fun i j => by simpa [exists_integral_adjoint_separator, neg_div_neg_eq] using le i j
  have H : ∀ σ : Equiv.Perm (Fin 4), w (transfer_derivation_bounds D δ q (u ∘ σ)) ^ 49 ≤ w 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D w δ u := fun σ => by
    have := low σ _ (.inr ⟨fun i c => nz (finite_condition_of_permuted_gap s.ne (σ * Equiv.swap 1 i.succ)
      (c.1.trans_eq (valuation_invariant_perm w u (σ * Equiv.swap 1 i.succ)))), .inl ⟨(un _).trans (valuation_quadruple_perm w u σ).symm, rfl⟩⟩)
    rw [valuation_permuted_product, map_div₀, map_div₀, map_pow, P, Function.comp_apply, un] at this
    convert this using 1
    field_simp
  have J : ∀ σ : Equiv.Perm (Fin 4), w t < w (sec_103 D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) →
      w (transfer_derivation_bounds D δ q (u ∘ σ)) = w (sec_103 D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) ^ 2 := fun σ c => by
    have k := w.map_eq_of_sub_lt ((section_factor_neg_neg_error ap power_growth_estimate_of_le_pow (tendsto_inv_pow_at_top_zero _ _) (tendsto_inv_pow_at_top_zero _ _) (le _ _) (le _ _)).trans_lt c)
    rw [← k, ← valuation_gram_eq_factor_sq fr (neg_ne_zero.2 (tendsto_inv_pow_at_top_zero _ _)) (neg_ne_zero.2 (tendsto_inv_pow_at_top_zero _ _)) (le' _ _) (le' _ _) (c.trans_eq k.symm)]
    simp only [transfer_derivation_bounds, neg_div, Function.comp_apply]
  have X : w t ^ 98 = arithmetic_compatibility_of_three_comparisons D w δ u := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)
    have h := H (Equiv.swap 0 k)
    have j := J (Equiv.swap 0 k)
    rw [arithmetic_compatibility_of_three_comparisons, dif_neg nz, hk, e, jacobian_matrix_identity, valuation_quadruple_perm, show ∏ i, (u ∘ Equiv.swap 0 k) i = ∏ i, u i from Equiv.prod_comp _ u,
      map_mul, P, mul_div_cancel_left₀ _ (pow_ne_zero _ is_compatible_lie_extension), map_pow] at h ⊢
    simp only [Function.comp_apply] at h ⊢
    generalize w (sec_103 D δ _ _) = y at h j ⊢
    rcases le_or_gt y (w t) with c | c
    · rw [max_eq_left (pow_le_pow_left₀ zero_le' c 7), ← pow_mul]
    · rw [j c, max_eq_right (pow_le_pow_left₀ zero_le' c.le 7), ← pow_mul, ← pow_mul] at h
      exact absurd h (not_le.2 (mul_lt_of_lt_one_left (pow_pos (h_loc_19327.trans c) _) (pow_lt_one₀ zero_le' h2 (by norm_num))))
  have H2 : ∀ σ : Equiv.Perm (Fin 4), w (transfer_derivation_bounds D δ q (u ∘ σ)) ≤ w 2 * w t ^ 2 := fun σ =>
    le_of_pow_le_pow_left₀ (n := 49) (by norm_num) zero_le' (by rw [mul_pow, ← pow_mul, X]; exact H σ)
  have mutual_dependence_and_separation_1 : ∀ σ : Equiv.Perm (Fin 4), w (sec_103 D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) ≤ w t := fun σ =>
    not_lt.1 fun c => absurd ((J σ c).ge.trans (H2 σ)) (not_le.2 ((mul_le_of_le_one_left' h2.le).trans_lt
      (pow_lt_pow_left₀ c zero_le' two_ne_zero)))
  refine ⟨t, t0, X, le, fun σ => ⟨?_, H2 σ, max_le (mutual_dependence_and_separation_1 σ) (max_le (le _ _) (le _ _)), ?_⟩⟩
  · have := not_lt.1 fun c => nz (finite_condition_of_permuted_gap s.ne σ c)
    rw [o153732, pp_comp_perm_1, pp_comp_perm_1, p, p, e, le_max_iff] at this
    exact this.imp (fun c => (le _ _).antisymm (le_of_pow_le_pow_left₀ (by norm_num) zero_le' c))
      fun c => (le _ _).antisymm (le_of_pow_le_pow_left₀ (by norm_num) zero_le' c)
  · have := w.map_add_le (section_factor_neg_neg_error ap power_growth_estimate_of_le_pow (tendsto_inv_pow_at_top_zero (σ 1) (σ 3)) (tendsto_inv_pow_at_top_zero (σ 2) (σ 3)) (le _ _) (le _ _)) (mutual_dependence_and_separation_1 σ)
    rw [sub_add_cancel] at this
    rw [neg_div, neg_div]
    exact max_le this (max_le (le' _ _) (le' _ _))

theorem exists_cubic_section_at_place [IsAlgClosed K] [CharZero K] (hK : LocalGeneratingSystemBounds) (s : Com_101 D u) (h2 : w 2 < 1) (ap : WeightedFiberEstimate 2 w δ)
    (fr : QuadraticValuationEstimates w δ q) (nz : ¬ exists_transformed_value_lt_threshold D w u) (un : ∀ i, w (u i) = n746359 w u)
    (low : ∀ (σ : Equiv.Perm (Fin 4)) E, valuation_constraint D w δ q (u ∘ σ) E → exists_fixed_tripotent_of_idempotent w (u ∘ σ) E ≤ w 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D w δ u) :
    ∃ t : F, t ≠ 0 ∧ w t ^ 98 = arithmetic_compatibility_of_three_comparisons D w δ u ∧ ∀ σ : Equiv.Perm (Fin 4), w (exists_integral_adjoint_separator D (u (σ 0) / u (σ 1))) = w t ∧
      w (recursive_weight_bound D (u ∘ σ)) ≤ w 2 * w t ∧ w (transfer_derivation_bounds D δ q (u ∘ σ)) ≤ w 2 * w t ^ 2 ∧
      size D w δ (-u (σ 1) / u (σ 3)) (-u (σ 2) / u (σ 3)) ≤ w t := by
  obtain ⟨t, t0, X, le, h⟩ := permuted_constraint_reduction s h2 ap fr nz un low
  have is_compatible_lie_extension : n746359 w u ≠ 0 := un 0 ▸ (w.ne_zero_iff.2 (s.ne 0))
  have h_loc_19327 : 0 < w t := zero_lt_iff.2 (by simpa)
  have m : ∀ i (τ : Equiv.Perm (Fin 4)), w (u i ^ 2 * transfer_derivation_bounds D δ q (u ∘ τ)) ≤ w 2 * (n746359 w u * w t) ^ 2 := fun i τ => by
    rw [map_mul, map_pow, un, mul_pow, mul_left_comm]; exact mul_le_mul_right (h τ).2.1 _
  have G : ∀ σ : Equiv.Perm (Fin 4), w (exists_integral_adjoint_separator D (u (σ 2) / u (σ 3))) *
      w (exists_integral_adjoint_separator D (u (σ 0) / u (σ 1)) + exists_integral_adjoint_separator D (u (σ 2) / u (σ 3))) ≤ w t * (w 2 * w t) := fun σ => by
    have k := (hK K F D _ (s.exists_perm_iff_constant_on_classes σ) w δ q h2 ap fr ((un _).trans (valuation_quadruple_perm w u σ).symm)).2
    obtain ⟨τ, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 1 = σ 0 ∧ τ 2 = σ 2 ∧ τ 3 = σ 3 ∧
        (u ∘ σ) ∘ Equiv.swap 0 1 = u ∘ τ := ⟨σ * Equiv.swap 0 1, rfl, rfl, rfl, rfl⟩
    have a := (h τ).2.2.1
    rw [t1, t2, matrix_submodule_bound_combined] at a
    rw [integral_base_of_positive_level, recursive_weight_bound] at k
    simp only [Function.comp_apply, map_mul, un] at k
    have b : max (max (n746359 w u * size D w δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)))
        (n746359 w u * size D w δ (u (σ 0) / u (σ 3)) (u (σ 2) / u (σ 3)))) (n746359 w u * w (exists_integral_adjoint_separator D (u (σ 2) / u (σ 3)))) ≤
        n746359 w u * w t :=
      max_le (max_le (mul_le_mul_right (h σ).2.2.1 _) (mul_le_mul_right a _)) (mul_le_mul_right (le _ _) _)
    have mul_106 := peel (w.map_add_le (m (σ 1) σ) (m (σ 0) τ))
      (k.trans (mul_le_mul_right (pow_le_pow_left₀ zero_le' b 2) _))
    rw [map_mul, map_mul, map_mul, un, un, mul_assoc,
      show w 2 * (n746359 w u * w t) ^ 2 = n746359 w u * n746359 w u * (w t * (w 2 * w t)) by rw [sq]; ac_rfl] at mul_106
    exact le_of_mul_le_mul_left mul_106 (zero_lt_iff.2 (mul_ne_zero is_compatible_lie_extension is_compatible_lie_extension))
  refine ⟨t, t0, X, fun σ => ?_⟩
  have g : w (exists_integral_adjoint_separator D (u (σ 0) / u (σ 1)) + exists_integral_adjoint_separator D (u (σ 2) / u (σ 3))) ≤ w 2 * w t := by
    refine le_of_mul_le_mul_left ?_ h_loc_19327
    rcases (h σ).1 with c | c
    · obtain ⟨τ, t0, t1, t2, matrix_submodule_bound_combined⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 0 = σ 2 ∧ τ 1 = σ 3 ∧ τ 2 = σ 0 ∧ τ 3 = σ 1 :=
        ⟨σ * (Equiv.swap 0 2 * Equiv.swap 1 3), rfl, rfl, rfl, rfl⟩
      have := G τ
      rwa [t0, t1, t2, matrix_submodule_bound_combined, c, add_comm] at this
    · have := G σ
      rwa [c] at this
  refine ⟨(h σ).1.elim id fun c => (dyadic_valuation_eq ?_).trans c, g, (h σ).2.1, (h σ).2.2.2⟩
  rw [add_comm, c]; exact g.trans_lt (mul_lt_of_lt_one_left h_loc_19327 h2)

theorem sum_imaginary_smul_eq_1 : distance_configuration_condition.base_condition_1 := by
  rintro ⟨hL, -, hO, hP, -, -, -, -, -, hE⟩ hQ K F _ _ _ _ _ D u s f B hB C ⟨x0, h0⟩
  obtain ⟨⟨⟨X, hX⟩, ty⟩, definable_chart_fiber_condition⟩ := hQ K F D u s f B hB C
  have sub : ∀ δ q, valuation_monomial_lt_comparison D δ u ⊆ valuation_locus D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, FinitelyIndexedField (C.S x) t := fun x => have ⟨t, h, _⟩ := C.empty_set_condition x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, QuadraticValuationEstimates (C.S x).wei_121 (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (directional_valuation_two_lt_one _).1 (C.S x).mul_vec_projection h.1
  choose q0 hq using hq
  have low := fun x => (directional_quadratic_estimate_1 hL hE s _ (bs x) (hq x) (C.frob x) (ty x) (C.differentiable_on_fderiv_apply s hB x).some).1
  have dir : ∀ x, ¬ exists_transformed_value_lt_threshold D (C.S x).wei_121 u → ∀ d, ¬ exists_transformed_value_lt_threshold D ((C.S x).w d) u := fun x h => by
    by_cases o : pair_sum_valuation_lt_threshold (C.S x).wei_121 u
    · exact (hP K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1
    · exact ((hO K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1).1
  have out := C.eventually_transfer_to_alg_closed_fields (fun x => ¬ exists_transformed_value_lt_threshold D (C.S x).wei_121 u) (fun e e' he h ⟨i, hi⟩ => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    exact dir _ h _ ⟨i, (strict_bound_iff_change_valuation s.ne (fun g hg => (t g (sub _ _ hg)).2.2) _).2 (directional_strict_comparison_1 s.ne _ e'.2 _ hi)⟩) h0
  refine ⟨fun x d m i hm hi => ?_, ?_⟩
  · obtain ⟨σ, rfl, rfl⟩ := (by decide : ∀ m i : Fin 4, i ≠ m → ∃ σ : Equiv.Perm (Fin 4), σ 0 = m ∧ σ 1 = i) m i hi
    refine (Finset.le_sup (f := fun i => (C.S x).w d (u i)) (Finset.mem_univ _)).antisymm (not_lt.1 fun c => ?_)
    exact dir x (out x) d (finite_condition_of_permuted_gap s.ne σ ((minor_lt_of_first_pair_lt (s.exists_perm_iff_constant_on_classes σ) (hm.trans_eq (valuation_quadruple_perm _ u σ).symm)
      (c.trans_eq (valuation_quadruple_perm _ u σ).symm)).trans_eq (valuation_invariant_perm _ u σ)))
  obtain ⟨⟨-, -, hK, hU⟩, hS, hC, hN, hA, -⟩ := hL
  have all := fun x un => exists_cubic_section_at_place hK s (directional_valuation_two_lt_one (C.S x)).1 (C.S x).mul_vec_projection (hq x) (out x) un fun σ E h_loc_17204 => by
    obtain ⟨d⟩ := C.differentiable_on_fderiv_apply s hB x
    have auxiliary_polynomial_substitution_1 := hS K F D u s _ _ _ (directional_valuation_two_lt_one (C.S x)).1 (C.S x).mul_vec_projection (hq x)
    obtain ⟨τ, E', e⟩ := (hN K F D u s _ _ _ ((directional_valuation_two_lt_one _).2 d) ((C.S x).ap d) (C.frob x d)).1 (σ 0)
    have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      valuation_constraint D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := ⟨(τ, E'), e⟩
    have y := definable_chart_fiber_condition x d (σ 0)
    rw [integral_field_realization_norm_of_coords, dif_pos h', valuation_permuted_product, h'.choose_spec.1, ← valuation_permuted_product] at y
    refine (permuted_tripotent_estimate _ u σ E h'.choose.2).trans (max_le (auxiliary_polynomial_substitution_1.2.1 σ ▸ hA K F D _ (s.exists_perm_iff_constant_on_classes σ) _ _ _ (bs x) (hq x) (C.frob x) d
      (σ⁻¹ * h'.choose.1) _ _ (by simp [h'.choose_spec.1]) h_loc_17204 (by convert h'.choose_spec.2 using 1; ext; simp)) ?_)
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s (C.S x).wei_121 _ (C.S x).δ0 (q0 x)).1 fun _ _ => Iff.rfl
    have tendsto_inv_pow_at_top_zero := (hS K F D u s _ _ _ ((directional_valuation_two_lt_one _).2 d) ((C.S x).ap d) (C.frob x d)).1
    have mul_mem_both := hC K F D u s _ _ _ (bs x) (hq x) (C.frob x) d
    unfold exists_fixed_tripotent_of_idempotent at y ⊢
    rw [← map_pow] at y ⊢
    generalize (_ : F) ^ 7 = G at y ⊢
    rcases eq_or_ne G 0 with rfl | n
    · simp
    have power_growth_estimate_of_le_pow : (2 : F) ^ 49 ≠ 0 := fun z => n (by rw [← map_pow, z] at y; simpa using y)
    have l := ratio_multiplier_mono (by simpa) y
    rw [← map_pow, val_131 (by simpa using power_growth_estimate_of_le_pow) tendsto_inv_pow_at_top_zero, mul_mem_both, (C.S x).size, (C.S x).size,
      ← val_131 (by simpa using power_growth_estimate_of_le_pow) auxiliary_polynomial_substitution_1.1, g1, ← map_mul] at l
    rw [g1, ← map_pow, ← map_mul, weight_le_of_valuation_le (by simpa) (by rw [map_mul, ← g1]; exact mul_ne_zero (by simpa using power_growth_estimate_of_le_pow) auxiliary_polynomial_substitution_1.1),
      (C.S x).sum_compl_eq_zero_1, (C.S x).sum_compl_eq_zero_1]
    exact l.lt_or_eq.imp_right fun c => ⟨c, le_rfl⟩
  by_cases ex : ∃ x, ∀ i, (C.S x).wei_121 (u i) = n746359 (C.S x).wei_121 u
  swap
  · exact ⟨1, one_ne_zero, order_one_of_is_big_o, fun x un => absurd ⟨x, un⟩ ex⟩
  obtain ⟨x1, range_uncurry_const_singleton⟩ := ex
  obtain ⟨t1, n1, e1, -⟩ := all x1 range_uncurry_const_singleton
  refine ⟨(C.S x1).wei_121 t1, by simpa, (C.S x1).sum_compl_eq_zero_1 _, fun x un => ?_⟩
  obtain ⟨t, n, e, h⟩ := all x un
  rw [← (pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 (e.trans ((hX x).trans ((hX x1).symm.trans e1.symm)))]
  refine ⟨fun i j c => ?_, (h 1).2.1, fun d i j k c1 c2 curve_point_vanishing_of_fiber_hypotheses => ?_⟩
  · obtain ⟨σ, rfl, rfl⟩ := (by decide : ∀ i j : Fin 4, i ≠ j → ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j) i j c
    exact (h σ).1
  · obtain ⟨σ, rfl, rfl, rfl⟩ := (by decide : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      ∃ σ : Equiv.Perm (Fin 4), σ 1 = i ∧ σ 2 = j ∧ σ 3 = k) i j k c1 c2 curve_point_vanishing_of_fiber_hypotheses
    have a := (hU K F D u s _ _ _ (bs x) (hq x) (C.frob x) d _ _ (div_ne_zero (neg_ne_zero.2 (s.ne (σ 1))) (s.ne (σ 3)))
      (div_ne_zero (neg_ne_zero.2 (s.ne (σ 2))) (s.ne (σ 3)))).trans
      (mul_le_mul_right (pow_le_pow_left₀ zero_le' (h σ).2.2.2 2) _)
    rw [Valuation.map_sub_swap] at a
    exact (peel (h σ).2.2.1 a).trans_lt (mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.2 (by simpa)) 2) (directional_valuation_two_lt_one _).1)

end w_arith.LevelSeven_1
