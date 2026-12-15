module
public import P.EffectiveFormBoundMono_M40612
public import P.NumberFieldSpecializationCondition_M13085
public import P.LogHeightBaseChange_M06849

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_tangent_specialization_condition
open MvPolynomial w_arith.V.EffectiveForm_1 NumberField Height Module Fintype Matrix

theorem log_abs_number_field_discr_nonneg_1 (L : Type) [Field L] [NumberField L] : 0 ≤ Real.log |(discr L : ℝ)| := by
  apply Real.log_nonneg
  have := Int.one_le_abs (discr_ne_zero L)
  exact_mod_cast this

theorem pol_103 {G G' : ℕ → ℕ} (hL : Lift G G') {s s' : ℕ} (hs : s ≤ s') :
    10 * (s + 1) ^ 3 * (G (G s' + 8 * (s' + 1) ^ 3) + 1) ≤ G' s' := by
  have h := hL.1
  have h1 : s' + 1 ≤ G^[2] s' := h.up (i := 1) (by simpa using h.weight_lt_of_boundary_bound s') (by norm_num)
  have h2 : 1000 ≤ G^[2] s' := h.thousand_le_majorant s'
  have h3 : (s' + 1) ^ 3 ≤ G^[3] s' := h.pow_le_span_bounded_monomials h1 (by omega)
  have h4 : 8 * (s' + 1) ^ 3 ≤ G^[4] s' := h.mat_101 (h.up h2 (by norm_num) |>.trans' (by norm_num)) h3
  have h5 : G s' ≤ G^[4] s' := h.up (i := 1) (by simp) (by norm_num)
  have abv_100 : G s' + 8 * (s' + 1) ^ 3 ≤ G^[5] s' := h.lev_100 h5 h4
  have h7 : G (G s' + 8 * (s' + 1) ^ 3) ≤ G^[6] s' := h.apply_le_iterate_succ abv_100
  have h_loc_9582 : G (G s' + 8 * (s' + 1) ^ 3) + 1 ≤ G^[7] s' :=
    h.lev_100 h7 (h.up h2 (by norm_num) |>.trans' (by norm_num))
  have h_loc_102 : (s + 1) ^ 3 ≤ G^[6] s' :=
    le_trans (Nat.pow_le_pow_left (by omega) 3) (h.up h3 (by norm_num))
  have hlo_156 : 10 * (s + 1) ^ 3 ≤ G^[7] s' := h.mat_101 (h.up h2 (by norm_num) |>.trans' (by norm_num)) h_loc_102
  have h_loc_5274 := h.mat_101 hlo_156 h_loc_9582
  exact hL.le h_loc_5274 (by norm_num)

theorem directional_valuation_bound_of_top (hA : exists_normalized_homogeneous_opposite_maps) (hR : number_field_specialization_condition_9) (hB : number_field_polynomial_condition_153) (hC : twice_x_le_transcendence_data_bound) :
    cone_tangent_specialization_condition := by
  classical
  intro G G' hL hT h_loc_24806 h_le_6544 h_le_5658 hGE s g n b 𝒞 𝓗 L L' _ _ _ _ _ y x a₀ E₀ hS h_loc_2020 admissible_forms_criterion h_arg_1425 h_loc_21843 s' hs' T ρ
    hleft hρ h_mem_1411
  have h_loc_12222 := hL.1
  have hcard : card (𝒞.θ ⊕ 𝒞.η) ≤ s' := by have := hS.deg_101; omega
  have hx1 : x (.inl a₀) = 1 := by rw [h_loc_21843.base, h_loc_21843.one, map_one]
  have hxy : x ∘ Sum.inl = algebraMap L L' ∘ y := funext h_loc_21843.base
  have h_le_3485 : G s' ≤ G' s' := hL.le (i := 1) (by simp) (by norm_num)
  rcases hGE s' (𝒞.θ ⊕ 𝒞.η) L' T ρ x (.inl a₀) hcard hρ h_mem_1411 hx1 with hex | ⟨K, _, _, w, hind, aev_100, v, h_loc_8050⟩
  · exact .inl (exceptional_mono_1 h_le_3485 hex)
  set E : FinitelyIndexedField := FinitelyIndexedField.mk K T _ hind
  let T' : E.τ → 𝒞.θ := fun t => (t.1).getLeft (hleft _ t.2)
  have hT' : Sum.inl ∘ T' = Subtype.val := funext fun t => Sum.inl_getLeft _ _
  have h_loc_12476 : DifferentialCoordinateSystem (G s') E w (.inl a₀) (.inl ∘ T') aev_100 x v := by rw [hT']; exact h_loc_8050
  have h_loc_6446 : x ∘ Sum.inl ∘ T' = fun t : T => x t := by
    rw [← Function.comp_assoc, Function.comp_assoc x, hT']; rfl
  have he1 : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast Module.finrank_pos
  have hxe : logHeight (x ∘ Sum.inl) = finrank L L' * logHeight y := by
    rw [hxy]; exact w_arith.AnalyticHypotheses.log_height_base_change_1 y
  have hdisc := log_abs_number_field_discr_nonneg_1 L
  have hsG : s ≤ G s' := hs'.trans (h_loc_12222.weight_lt_of_boundary_bound s').le
  rcases isEmpty_or_nonempty T with hE | eva_108
  ·
    right
    have commuting_matrix_polynomial_relation : Specialises_1 w x := by
      have := specialises_comp Sum.inl h_loc_8050.derivation_minor_specialises
      exact this
    have hh := hB G h_loc_12222 hT (G s') E (𝒞.θ ⊕ 𝒞.η) L' w x hE h_loc_8050.pro_100 commuting_matrix_polynomial_relation
    have hy : logHeight y ≤ logHeight x := by
      have h1 : logHeight y ≤ logHeight (x ∘ Sum.inl) := by
        rw [hxe]; nlinarith [logHeight_nonneg y]
      exact h1.trans (logHeight_comp_le _ _)
    have hd : (finrank ℚ L' : ℝ) ≤ s := by exact_mod_cast h_loc_21843.degree
    have hN : 2 * (G^[9] (G s') * s) ≤ G' s' := by
      have a1 : G^[9] (G s') ≤ G^[10] s' := by rw [← Function.iterate_succ_apply]
      have a2 : s ≤ G^[10] s' := hsG.trans (h_loc_12222.up (i := 1) (by simp) (by norm_num))
      have a3 := h_loc_12222.mat_101 a1 a2
      have le_one_sub_inv_mul : 2 ≤ G^[11] s' := (h_loc_12222.up (h_loc_12222.thousand_le_majorant s') (by norm_num)).trans' (by norm_num)
      exact hL.le (h_loc_12222.mat_101 le_one_sub_inv_mul a3) (by norm_num)
    have hN' : (2 * (G^[9] (G s') * s) : ℝ) ≤ G' s' := by exact_mod_cast hN
    have hpos : 0 ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| := by positivity
    have rational_field_compatibility : (0 : ℝ) ≤ G^[9] (G s') := Nat.cast_nonneg _
    unfold rooted_direction_relation
    nlinarith
  ·
    obtain ⟨f₀, hf₀⟩ := h_loc_21843.ne_zero.2
    have h_loc_21935 : ∀ {e : ℕ}, e ≤ G' s' → Exceptional_1 e (x ∘ Sum.inl ∘ T') →
        Exceptional_1 (G' s') (fun t : T => x t) := fun he hx => by
      rw [h_loc_6446] at hx; exact exceptional_mono_1 he hx
    have h_loc_102 : G^[9] (G s') ≤ G' s' := by
      rw [← Function.iterate_succ_apply]; exact hL.le (i := 10) le_rfl (by norm_num)
    rcases hA G h_loc_12222 hT s (G s') g 𝒞 𝓗 E L' w a₀ T' aev_100 x v E₀ f₀ hS hsG h_loc_12476 h_loc_21843.isOpen
      h_loc_21843.ne_zero.1 hf₀ with hex | ⟨h_arg_8604, h_mem_1693, h_loc_7434, htan⟩
    · exact .inl (h_loc_21935 h_loc_102 hex)
    rcases hR G h_loc_12222 hT s (G s') g 𝒞 𝓗 E L' w a₀ T' aev_100 x v hS hsG h_loc_12476 with hex | ⟨k, col, hrw, hrx⟩
    · exact .inl (h_loc_21935 h_loc_102 hex)
    set extend_matrix_subspace := G s' + 8 * (s' + 1) ^ 3 with hsK
    have h_le_2932 : G s' ≤ extend_matrix_subspace := Nat.le_add_right _ _
    have h_le_3304 : s ≤ extend_matrix_subspace := hsG.trans h_le_2932
    have hGK : G extend_matrix_subspace ≤ G' s' := le_trans (by
      have := pol_103 hL hs'
      nlinarith [Nat.one_le_pow 3 (s + 1) (by omega)]) (pol_103 hL hs')
    have exists_weighted_homogeneous_monic_relation : finrank ℚ L' ≤ s := h_loc_21843.degree
    have h_le_2137 : finrank ℚ L ≤ finrank ℚ L' := by
      rw [← Module.finrank_mul_finrank ℚ L L']
      exact Nat.le_mul_of_pos_right _ Module.finrank_pos
    obtain ⟨hk, hP⟩ := h_loc_24806 s g (height_margin_inequality g n) k 𝒞 𝓗 E.τ L L' y x a₀ E₀ T' v col hS h_loc_2020 h_loc_21843 htan hrx
    have hK := h_le_6544 extend_matrix_subspace g b k 𝒞 𝓗 E L' w a₀ T' aev_100 x v E₀ col (sized_mono h_le_3304 hS) h_loc_2020 (by omega)
      (indexed_coordinate_data_mono h_le_3304 h_arg_1425) (exists_weighted_homogeneous_monic_relation.trans h_le_3304) (differential_coordinate_criterion h_le_2932 h_loc_12476) h_arg_8604 h_mem_1693 ⟨f₀, h_loc_7434⟩ hrw
    dsimp only at hK
    rcases hK with hex | hK
    · exact .inl (h_loc_21935 hGK hex)
    have h_loc_24413 : DifferentialCoordinateSystem extend_matrix_subspace E (w ∘ Sum.inl) a₀ T' aev_100 (algebraMap L L' ∘ y) (fun t => v t ∘ Sum.inl) := by
      rw [← hxy]; exact differential_coordinate_criterion h_le_2932 (differential_coordinate_bound_1 h_loc_12476)
    rcases h_le_5658 extend_matrix_subspace 𝒞.θ E L L' (w ∘ Sum.inl) a₀ T' aev_100 y (fun t => v t ∘ Sum.inl) ((h_le_2137.trans exists_weighted_homogeneous_monic_relation).trans h_le_3304)
      h_loc_24413 with hex | differential_eq
    · left
      have := exceptional_algebra_map (algebraMap L L') hex
      refine h_loc_21935 hGK ?_
      rw [show x ∘ Sum.inl ∘ T' = (algebraMap L L' ∘ y) ∘ T' from by rw [← hxy]; rfl]
      exact this
    right
    unfold relative_height at differential_eq
    rw [← hxy] at differential_eq
    rw [hxe] at hP hK
    have h_loc_14348 := h_loc_21843.integral_lattice_1
    have hfr := h_loc_21843.frames
    rw [hxe] at h_loc_14348 hfr
    have hc0 : (0 : ℝ) ≤ G extend_matrix_subspace := Nat.cast_nonneg _
    have h_loc_16791 : (G s : ℝ) ≤ G extend_matrix_subspace := by exact_mod_cast h_loc_12222.1 h_le_3304
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
    have hP' : 2 * logHeight (factorial_smul_alternating_expansion (fun e (q : E.τ × 𝓗.E) => 𝓗.conjugate_dual_list_criterion x a₀ (v q.1) e q.2) col) +
        (k * (card E.τ - 1 : ℝ) - 1 / (height_margin_inequality g n + 1 : ℝ)) * (finrank L L' * logHeight y) ≤
        k * logHeight (pow_dvd_of_mem_sup_span (x ∘ Sum.inl) fun t => v t ∘ Sum.inl) + G extend_matrix_subspace * finrank ℚ L' := by
      have := mul_le_mul_of_nonneg_right h_loc_16791 has_matrix_derivative_at_ratio
      have hc : ((k * (card E.τ - 1) : ℕ) : ℝ) = k * (card E.τ - 1 : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub (Fintype.card_pos)]; simp
      linarith
    have hfin := hC s extend_matrix_subspace g n k 𝒞.k₁ (card E.τ) (G extend_matrix_subspace) (finrank L L') (finrank ℚ L') (logHeight y)
      (Real.log |(discr L : ℝ)|) (Real.log |(discr L' : ℝ)|) _ _ (logHeight fun E => aeval x (𝓗.D E))
      (logHeight fun f => aeval x (𝒞.W f)) hk (by have := hS.deg_101; omega) (by omega)
      (le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 3)) (Nat.le_add_left _ _)) hc0 he1 (by exact_mod_cast exists_weighted_homogeneous_monic_relation) (logHeight_nonneg y) hdisc hP' hK differential_eq
      (by linarith [mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ s from le_rfl) has_matrix_derivative_at_ratio])
      (by linarith) (by have := h_loc_21843.discriminant; linarith)
    unfold rooted_direction_relation
    have h_le_4222 : (10 * (s + 1) ^ 3 * (G extend_matrix_subspace + 1) : ℝ) ≤ G' s' := by exact_mod_cast pol_103 hL hs'
    linarith

end w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_tangent_specialization_condition
