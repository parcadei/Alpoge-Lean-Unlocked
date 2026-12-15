module

public import P.IntegralCoefficientCondition_M03648
public import P.EffectiveFormBoundedMono_M82996
public import P.MvPolynomialMulBoundedAdd_M21302

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_10.integral_polynomial_condition

open MvPolynomial w_arith.V.EffectiveForm_1 Fintype w_arith.number_field_absolute_value_condition_33 w_arith.AbelianHeights_1.GradedOperatorExpansion.local_bound_of_relation_and_growth

private theorem kernel_of_factorial_saturation {K : Type} [Field K] [CharZero K] {ι : Type} (v : ι → K) {g : ℕ}
    (f : Fin g → MvPolynomial ι ℤ) (hf : ∀ j, f j ∈ witt_constraint_polynomials v)
    (hgen : ∀ F ∈ witt_constraint_polynomials v, ∃ a : ℕ, g.factorial ^ a • F ∈ Ideal.span (Set.range f)) :
    RingHom.ker (aeval (R := ℚ) v) = Ideal.span (Set.range fun j => map (Int.castRingHom ℚ) (f j)) := by
  apply le_antisymm
  · intro P hP
    obtain ⟨N, hN, Q, hQ⟩ := IntegralSpecialization.exists_integral_multiple_mv_polynomial P
    have h_loc_10945 : Q ∈ witt_constraint_polynomials v := by
      rw [witt_constraint_polynomials, RingHom.mem_ker]
      have h1 : aeval (R := ℚ) v (map (algebraMap ℤ ℚ) Q) = aeval v Q := aeval_map_algebraMap ℚ v Q
      rw [← h1, hQ, map_mul, RingHom.mem_ker.mp hP, mul_zero]
    obtain ⟨a, ha⟩ := hgen Q h_loc_10945
    have is_unit_of_matrix_base_change : map (Int.castRingHom ℚ) (g.factorial ^ a • Q) ∈
        Ideal.span (Set.range fun j => map (Int.castRingHom ℚ) (f j)) := by
      have h2 := Ideal.mem_map_of_mem (map (Int.castRingHom ℚ)) ha
      rw [Ideal.map_span, ← Set.range_comp] at h2
      exact h2
    have heq : map (Int.castRingHom ℚ) (g.factorial ^ a • Q) =
        C ((g.factorial ^ a * N : ℕ) : ℚ) * P := by
      rw [map_nsmul, ← algebraMap_int_eq, hQ, nsmul_eq_mul, ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ),
        ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ) N, ← mul_assoc, ← map_mul]
      push_cast; ring_nf
    have hc : ((g.factorial ^ a * N : ℕ) : ℚ) ≠ 0 := by
      have := Nat.factorial_pos g
      positivity
    have h3 := Ideal.mul_mem_left _ (C ((g.factorial ^ a * N : ℕ) : ℚ)⁻¹) is_unit_of_matrix_base_change
    rwa [heq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h3
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ← algebraMap_int_eq, aeval_map_algebraMap]
    exact hf j

private theorem aeval_ne_zero_of_independent_vars {K σ : Type} [Field K] [CharZero K] {t : σ → K}
    (ht : AlgebraicIndependent ℚ t) {D : MvPolynomial σ ℤ} (hD : D ≠ 0) : aeval t D ≠ 0 := by
  intro h
  apply hD
  have h1 : aeval (R := ℚ) t (map (algebraMap ℤ ℚ) D) = 0 := by rw [aeval_map_algebraMap]; exact h
  have h2 : map (algebraMap ℤ ℚ) D = 0 := (injective_iff_map_eq_zero _).mp ht _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem height_bound_const_of_bounded {σ : Type} {g : ℕ} {a : MvPolynomial σ ℤ} (ha : Bounded_1 g a) :
    height_polynomial_bound g (Polynomial.C a) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  · exact ha
  · exact IntegralSpecialization.bounded_zero_1 g

private theorem height_bound_const_mul_var {σ : Type} {g : ℕ} {a : MvPolynomial σ ℤ} (ha : Bounded_1 g a) (hg : 1 ≤ g) :
    height_polynomial_bound g (Polynomial.C a * Polynomial.X) := by
  refine ⟨((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans hg, fun k => ?_⟩
  rw [Polynomial.coeff_C_mul_X]
  split_ifs
  · exact ha
  · exact IntegralSpecialization.bounded_zero_1 g

private theorem height_bound_const_mul {σ : Type} {g g' : ℕ} {c : MvPolynomial σ ℤ}
    {P : Polynomial (MvPolynomial σ ℤ)} (hc : Bounded_1 g c) (hP : height_polynomial_bound g' P) :
    height_polynomial_bound (g + g') (Polynomial.C c * P) := by
  refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans (hP.1.trans (Nat.le_add_left _ _)), fun k => ?_⟩
  rw [Polynomial.coeff_C_mul]
  exact bounded_mul_of_bounded_1 hc (hP.2 k)

private theorem height_bound_var_sub_const {σ : Type} (j : σ) :
    height_polynomial_bound 1 (Polynomial.X - Polynomial.C (X j : MvPolynomial σ ℤ)) := by
  refine ⟨(Polynomial.natDegree_X_sub_C_le _), fun k => ?_⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  have hX := IntegralSpecialization.degree_coeff_bound_variable (σ := σ) j
  have h1 : Bounded_1 1 (1 : MvPolynomial σ ℤ) := by
    simpa using IntegralSpecialization.bounded_int_const (σ := σ) (g := 1) 1 (by norm_num)
  have hneg : Bounded_1 1 (-(X j : MvPolynomial σ ℤ)) := (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 (X j) 0).2.2.2.2.1 hX
  split_ifs with h₁ h₀ h₀ <;> first | omega | simpa using h1 | simpa using hneg | simpa using IntegralSpecialization.bounded_zero_1 1

theorem integral_polynomial_of_extension (h_loc_20711 : integral_coefficient_condition_9) (h_le_1259 : rat_adjoin_integrally_closed_criterion)
    (h_le_7493 : derivative_resultant_homogeneity_and_bound) : integral_extension_condition_10.integral_polynomial_condition := by
  intro _ G hG hT E s ρ n ι α β L _ _ _ _ _ _ w θ u T _ hcard _ C
  classical
  have hT' := hT
  obtain ⟨⟨⟨h_mem_1466, -⟩, -⟩, -, ⟨lattice_period_condition_holds, -, -, -, -, h_arg_7377⟩, -, -, -⟩ := hT
  obtain ⟨log_height_le_of_size_bound, h_ne_zero_193, -, -, -⟩ := C.size
  obtain ⟨hwt, hlead, -⟩ := C.ne_zero
  have hn : n + 2 ≤ s := by omega
  have hs1 : 2 * s + 1 ≤ G s := by
    have h1 := hG.2 s
    have h2 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have it : ∀ {i j : ℕ}, i ≤ j → G^[i] s ≤ G^[j] s := fun h => hG.iterate_le_size_add_mul h le_rfl
  let E' : FinitelyIndexedField := FinitelyIndexedField.mk L (Fin (n + 2)) (cone_coordinates_1 C) C.indep
  let wei_121 : Option (Fin (n + 2)) → L := fun o => o.elim C.y (cone_coordinates_1 C)
  have h_lt_369 : C.F.eval₂ (aeval (cone_coordinates_1 C)).toRingHom C.y = 0 := (C.minimal C.F).mpr dvd_rfl
  have definable_irreducible_chart_criterion : Alg_102 (2 * s + 1) (cone_coordinates_1 C) C.y :=
    IntegralSpecialization.monic_root_height_bound _ C.F C.monic h_ne_zero_193 h_lt_369
  have hw0 : E'.Inv_100 (G s) wei_121 := by
    refine ⟨?_, ?_, ?_⟩
    · show Fintype.card (Fin (n + 2)) ≤ G s
      simp only [Fintype.card_fin]; omega
    · simp only [Fintype.card_option, Fintype.card_fin]; omega
    · rintro (_ | j)
      · exact alg_111 hs1 definable_irreducible_chart_criterion
      · exact alg_111 (by omega) (alg_106 (cone_coordinates_1 C) j)
  obtain ⟨z, h_loc_4881, hz, hlo_136⟩ := h_arg_7377 E' (G s) (Option (Fin (n + 2))) wei_121 hw0
  let definable_of_reindexed_polynomials : β × α × α → L := fun q => (C.lead : L) * exists_homogeneous_tensor_poly ρ θ u (derivation_minor_term T w) q
  choose integer_index h_arg_12097 h_arg_2147 h_arg_34 using C.integral
  have h_mem_529 : ∀ x ∈ IntermediateField.adjoin (gen (cone_coordinates_1 C)) {C.y}, x ∈ gen wei_121 := by
    intro x hx
    have hx' : x ∈ IntermediateField.adjoin ℚ (Set.range (cone_coordinates_1 C) ∪ {C.y}) := by
      rw [← IntermediateField.adjoin_adjoin_left ℚ (Set.range (cone_coordinates_1 C)) {C.y},
        IntermediateField.mem_restrictScalars]
      exact hx
    refine IntermediateField.adjoin_le_iff.mpr ?_ hx'
    rintro _ (⟨j, rfl⟩ | h1)
    · exact IntermediateField.subset_adjoin _ _ ⟨some j, rfl⟩
    · rw [Set.mem_singleton_iff.mp h1]
      exact IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have h_mem_2394 : ∀ q, definable_of_reindexed_polynomials q ∈ gen wei_121 := by
    intro q
    apply h_mem_529
    have hl := C.exists_relation_nonzero_mod_residue.2
    exact mul_mem (natCast_mem _ _) (mul_mem (mul_mem (mul_mem (hl _) (hl _)) (pow_mem (hl _) _)) (hl _))
  have h_mem_342 : ∀ j, cone_coordinates_1 C j ∈ rat_adjoin_range wei_121 := fun j => Algebra.subset_adjoin ⟨some j, rfl⟩
  have hyR : C.y ∈ rat_adjoin_range wei_121 := Algebra.subset_adjoin ⟨none, rfl⟩
  have h_loc_2175 : ∀ (W : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (x : L), W.Monic →
      W.eval₂ (aeval (cone_coordinates_1 C)).toRingHom x = 0 → IsIntegral (rat_adjoin_range wei_121) x := by
    intro W x h_loc_23711 hWx
    let φ : MvPolynomial (Fin (n + 2)) ℤ →+* rat_adjoin_range wei_121 :=
      (aeval fun j => (⟨cone_coordinates_1 C j, h_mem_342 j⟩ : rat_adjoin_range wei_121)).toRingHom
    have hφ : (algebraMap (rat_adjoin_range wei_121) L).comp φ = (aeval (cone_coordinates_1 C)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [φ]
      · intro i; simp [φ]
    refine ⟨W.map φ, h_loc_23711.map φ, ?_⟩
    rw [Polynomial.eval₂_map, hφ]
    exact hWx
  let κ := (β × α × α) ⊕ Fin (G (G s))
  let x : κ → L := Sum.elim definable_of_reindexed_polynomials z
  have hκ : Fintype.card κ ≤ G^[3] s := by
    simp only [κ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have ha : card α ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
    have hb : card β ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
    have h1 : card β * card α ≤ G^[1] s := hG.mat_101 hb ha
    have h2 : card β * card α * card α ≤ G^[2] s := hG.mat_101 h1 (hG.up ha (by norm_num))
    exact hG.lev_100 (by rw [← mul_assoc]; exact h2) le_rfl
  have h13 : G s ≤ G^[3] s := it (i := 1) (by norm_num)
  have h23 : G (G s) ≤ G^[3] s := it (i := 2) (by norm_num)
  have hx : ∀ l, x l ∈ gen (fun o : Option E'.τ => o.elim C.y E'.y) ∧
      IsIntegral (rat_adjoin_range fun o : Option E'.τ => o.elim C.y E'.y) (x l) ∧ Alg_102 (G^[3] s) E'.y (x l) := by
    rintro (q | i)
    · exact ⟨h_mem_2394 q, h_loc_2175 _ _ (h_arg_12097 q) (h_arg_34 q), alg_111 ((by omega : 2 * s + 1 ≤ G s).trans h13)
        (IntegralSpecialization.monic_root_height_bound _ _ (h_arg_12097 q) (h_arg_2147 q) (h_arg_34 q))⟩
    · exact ⟨(hz i).1, (hz i).2, alg_111 h23 (h_loc_4881.2.2 i)⟩
  obtain ⟨N, P, W, lie_103, h_le_6503, h_loc_359, h_loc_19122⟩ := h_loc_20711 G hG hT' E' (G^[3] s) C.F C.y κ x
    (by show Fintype.card (Fin (n + 2)) ≤ _; rw [Fintype.card_fin]; exact hn.trans (hG.le_iterate_of_growth 3 s)) hκ
    C.monic (height_bound_mono_2 (hG.le_iterate_of_growth 3 s) h_ne_zero_193) C.minimal hx
  have h_loc_3448 : G^[40] (G^[3] s) = G^[43] s := (Function.iterate_add_apply G 40 3 s).symm
  rw [h_loc_3448] at h_le_6503 h_loc_19122
  have hP1 : ∀ l, (P l).eval₂ (aeval (cone_coordinates_1 C)).toRingHom C.y = (N : L) *
      aeval (cone_coordinates_1 C) (C.F.resultant (Polynomial.derivative C.F) C.F.natDegree (C.F.natDegree - 1)) * x l :=
    fun l => (h_loc_19122 l).2.2.2.1
  have polynomial_condition_6 : ∀ l, (W l).eval₂ (aeval (cone_coordinates_1 C)).toRingHom ((N : L) * x l) = 0 := fun l => (h_loc_19122 l).2.2.2.2
  obtain ⟨h_diff_78, hdb⟩ := h_le_7493 (Fin (n + 2)) s C.wt C.F C.monic h_ne_zero_193 C.homogeneous
  set scaled_ball_mean_le_integral := C.F.resultant (Polynomial.derivative C.F) C.F.natDegree (C.F.natDegree - 1) with h_arg_2334
  let D : MvPolynomial (Fin (n + 2)) ℤ := MvPolynomial.C (N : ℤ) * scaled_ball_mean_le_integral
  have hD0 : D ≠ 0 := mul_ne_zero (by rw [Ne, MvPolynomial.C_eq_zero]; exact_mod_cast lie_103.ne') h_loc_359
  have h_loc_14922 : D.IsHomogeneous D.totalDegree := by
    have hh : D.IsHomogeneous (0 + C.F.natDegree * (C.F.natDegree - 1) * C.wt) :=
      (isHomogeneous_C _ _).mul h_diff_78
    rw [zero_add] at hh
    rw [hh.totalDegree hD0]
    exact hh
  have has_matrix_derivative_at_ratio : C.F.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_one_of_monic_natDegree_zero C.monic h0] at h_lt_369
    simp at h_lt_369
  have h_loc_25076 : Polynomial.C D ∈ Ideal.span {C.F, Polynomial.derivative C.F} := by
    obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant C.F (Polynomial.derivative C.F)
      le_rfl (Polynomial.natDegree_derivative_le C.F) (Or.inl has_matrix_derivative_at_ratio)
    have hmem : Polynomial.C scaled_ball_mean_le_integral ∈ Ideal.span {C.F, Polynomial.derivative C.F} := by
      rw [h_arg_2334, ← hpq]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    show Polynomial.C (MvPolynomial.C (N : ℤ) * scaled_ball_mean_le_integral) ∈ _
    rw [Polynomial.C_mul]
    exact Ideal.mul_mem_left _ _ hmem
  have h_le_1732 : aeval (cone_coordinates_1 C) D = (N : L) * aeval (cone_coordinates_1 C) scaled_ball_mean_le_integral := by simp [D]
  have h_loc_14352 : aeval (cone_coordinates_1 C) D ≠ 0 := aeval_ne_zero_of_independent_vars C.indep hD0
  let integer_coefficients : Fin (n + 2) ⊕ Option κ → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
    Sum.elim (fun j => Polynomial.C (D * X j))
      (fun o => o.elim (Polynomial.C D * Polynomial.X)
        (Sum.elim (fun q => P (Sum.inl q)) (fun i => Polynomial.C (MvPolynomial.C (N : ℤ)) * P (Sum.inr i))))
  let h_loc_12029 : Fin (n + 2) ⊕ Option κ → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
    Sum.elim (fun j => Polynomial.X - Polynomial.C (X j)) (fun o => o.elim C.F (Sum.elim integer_index (fun i => W (Sum.inr i))))
  let h_loc_13751 : Fin (n + 2) ⊕ Option κ → L :=
    Sum.elim (cone_coordinates_1 C) (fun o => o.elim C.y (Sum.elim definable_of_reindexed_polynomials (fun i => (N : L) * z i)))
  have h_loc_6259 : ∀ k, eval_nested_mv_polynomial C (integer_coefficients k) = aeval (cone_coordinates_1 C) D * h_loc_13751 k := by
    rintro (j | _ | q | i)
    · simp [eval_nested_mv_polynomial, integer_coefficients, h_loc_13751]
    · simp [eval_nested_mv_polynomial, integer_coefficients, h_loc_13751]
    · change (P (Sum.inl q)).eval₂ (aeval (cone_coordinates_1 C)).toRingHom C.y = aeval (cone_coordinates_1 C) D * definable_of_reindexed_polynomials q
      rw [hP1, h_le_1732]
      rfl
    · change (Polynomial.C (MvPolynomial.C (N : ℤ)) * P (Sum.inr i)).eval₂ (aeval (cone_coordinates_1 C)).toRingHom C.y =
        aeval (cone_coordinates_1 C) D * ((N : L) * z i)
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, hP1, h_le_1732]
      have hc : (aeval (cone_coordinates_1 C)).toRingHom (MvPolynomial.C (N : ℤ)) = (N : L) := by simp
      rw [hc]
      change (N : L) * ((N : L) * aeval (cone_coordinates_1 C) scaled_ball_mean_le_integral * z i) = (N : L) * aeval (cone_coordinates_1 C) scaled_ball_mean_le_integral * ((N : L) * z i)
      ring
  have hquot : ∀ k, eval_nested_mv_polynomial C (integer_coefficients k) / aeval (cone_coordinates_1 C) D = h_loc_13751 k := fun k => by
    rw [h_loc_6259, mul_div_cancel_left₀ _ h_loc_14352]
  have height_linear_forms_le : ∀ {g : ℕ}, g ≤ G^[45] s → g ≤ G^[2000] s := fun h => h.trans (it (by norm_num))
  have h_le_2509 : Bounded_1 (G^[43] s) (MvPolynomial.C (N : ℤ) : MvPolynomial (Fin (n + 2)) ℤ) :=
    bounded_constant_polynomial_1 _ (by rw [Int.natAbs_natCast]; exact h_le_6503.trans Nat.lt_two_pow_self.le)
  have h_loc_9582 : 8 * s ^ 2 ≤ G^[43] s := by
    have h1 : 8 ≤ G^[2] s := le_trans (by norm_num) (hG.thousand_le_majorant s)
    have h2 : s ^ 2 ≤ G^[2] s := by
      rw [sq]; exact hG.up (hG.mat_101 (i := 0) le_rfl le_rfl) (by norm_num)
    exact hG.up (hG.mat_101 h1 h2) (by norm_num)
  have h_loc_20842 : Bounded_1 (G^[44] s) D :=
    effective_form_bounded_mono_1 (hG.lev_100 le_rfl h_loc_9582) (bounded_mul_of_bounded_1 h_le_2509 (effective_form_bounded_mono_1 le_rfl hdb))
  have h_le_2064 : 1 ≤ G^[44] s := le_trans (by norm_num) (hG.up (hG.thousand_le_majorant s) (by norm_num))
  have hgb : ∀ k, height_polynomial_bound (G^[45] s) (integer_coefficients k) ∧ height_polynomial_bound (G^[45] s) (h_loc_12029 k) := by
    have h_le_3210 : G^[44] s ≤ G^[45] s := it (by norm_num)
    have h_loc_24111 : G^[43] s ≤ G^[45] s := it (by norm_num)
    rintro (j | _ | q | i)
    · refine ⟨height_bound_const_of_bounded (effective_form_bounded_mono_1 (hG.lev_100 le_rfl h_le_2064) (bounded_mul_of_bounded_1 h_loc_20842 (IntegralSpecialization.degree_coeff_bound_variable j))),
        height_bound_mono_2 (h_le_2064.trans h_le_3210) (height_bound_var_sub_const j)⟩
    · exact ⟨height_bound_mono_2 h_le_3210 (height_bound_const_mul_var h_loc_20842 h_le_2064),
        height_bound_mono_2 ((hG.le_iterate_of_growth 45 s)) h_ne_zero_193⟩
    · exact ⟨height_bound_mono_2 h_loc_24111 (h_loc_19122 _).1, height_bound_mono_2 (hG.le_iterate_of_growth 45 s) (h_arg_2147 q)⟩
    · exact ⟨height_bound_mono_2 ((hG.lev_100 (i := 43) (b := s) le_rfl le_rfl).trans h_le_3210) (height_bound_const_mul h_le_2509 (h_loc_19122 _).1),
        height_bound_mono_2 h_loc_24111 (h_loc_19122 _).2.1⟩
  let e := Fintype.equivFin (Fin (n + 2) ⊕ Option κ)
  let v' : Fin (Fintype.card (Fin (n + 2) ⊕ Option κ)) → L := fun k => h_loc_13751 (e.symm k)
  have h_le_3102 : Fintype.card (Fin (n + 2) ⊕ Option κ) ≤ G^[5] s := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    have h1 : n + 2 ≤ G^[4] s := hn.trans (hG.le_iterate_of_growth 4 s)
    have h2 : Fintype.card κ + 1 ≤ G^[4] s := hG.lev_100 hκ (le_trans (by omega) (hG.le_iterate_of_growth 3 s))
    exact hG.lev_100 h1 h2
  have h_loc_7099 : ∀ i, Alg_102 (G^[45] s) E'.y ((N : L) * z i) := by
    intro i
    have h_loc_11479 : Alg_102 (G^[43] s) E'.y (z i) := alg_111 (h23.trans (it (by norm_num))) (h_loc_4881.2.2 i)
    have hc := (h_mem_1466 E' (G^[43] s) _ _ h_loc_11479 h_loc_11479).2.2.2.2.2 (N : ℤ)
      (by rw [Int.natAbs_natCast]; exact h_le_6503.trans Nat.lt_two_pow_self.le)
    have h_loc_9219 := alg_111 (hG.weight_lt_of_boundary_bound _).le h_loc_11479
    have hm := (h_mem_1466 E' (G (G^[43] s)) _ _ hc h_loc_9219).2.1
    rw [Int.cast_natCast] at hm
    refine alg_111 ?_ hm
    rw [← Function.iterate_succ_apply' G 43 s, ← Function.iterate_succ_apply' G 44 s]
  have map_product_le_add_degree_1 : E'.Inv_100 (G^[45] s) v' := by
    refine ⟨?_, ?_, ?_⟩
    · show Fintype.card (Fin (n + 2)) ≤ _
      rw [Fintype.card_fin]; exact hn.trans (hG.le_iterate_of_growth 45 s)
    · rw [Fintype.card_fin]; exact h_le_3102.trans (it (by norm_num))
    · intro k
      show Alg_102 _ (cone_coordinates_1 C) (h_loc_13751 (e.symm k))
      generalize e.symm k = m
      have h2s : 2 * s + 1 ≤ G^[45] s := hs1.trans (it (i := 1) (by norm_num))
      rcases m with j | _ | q | i
      · exact alg_111 (by omega) (alg_106 (cone_coordinates_1 C) j)
      · exact alg_111 h2s definable_irreducible_chart_criterion
      · exact alg_111 h2s (IntegralSpecialization.monic_root_height_bound _ _ (h_arg_12097 q) (h_arg_2147 q) (h_arg_34 q))
      · exact h_loc_7099 i
  obtain ⟨f, hf, hgen⟩ := lattice_period_condition_holds E' (G^[45] s) _ v' map_product_le_add_degree_1
  let rel : ℕ → MvPolynomial (Fin (Fintype.card (Fin (n + 2) ⊕ Option κ))) ℤ := fun i =>
    if h : i < G (G^[45] s) then f ⟨i, h⟩ else 0
  have h_le_5469 : G (G^[45] s) ≤ G^[2000] s := (hG.apply_le_iterate_succ le_rfl).trans (it (by norm_num))
  have h_loc_24996 : (fun k => eval_nested_mv_polynomial C (integer_coefficients (e.symm k)) / aeval (cone_coordinates_1 C) D) = v' := funext fun k => hquot _
  have h_mem_1014 : ∀ l, wei_121 l ∈ rat_adjoin_range v' := by
    rintro (_ | j)
    · exact Algebra.subset_adjoin ⟨e (Sum.inr none), by simp [v', h_loc_13751, wei_121]⟩
    · exact Algebra.subset_adjoin ⟨e (Sum.inl j), by simp [v', h_loc_13751, wei_121]⟩
  have h_mem_1743 : ∀ k, v' k ∈ gen wei_121 ∧ IsIntegral (rat_adjoin_range wei_121) (v' k) := by
    intro k
    show h_loc_13751 (e.symm k) ∈ gen wei_121 ∧ IsIntegral (rat_adjoin_range wei_121) (h_loc_13751 (e.symm k))
    generalize e.symm k = m
    rcases m with j | _ | q | i
    · exact ⟨IntermediateField.subset_adjoin _ _ ⟨some j, rfl⟩,
        isIntegral_algebraMap (x := (⟨cone_coordinates_1 C j, h_mem_342 j⟩ : rat_adjoin_range wei_121))⟩
    · exact ⟨IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩, isIntegral_algebraMap (x := (⟨C.y, hyR⟩ : rat_adjoin_range wei_121))⟩
    · exact ⟨h_mem_2394 q, h_loc_2175 _ _ (h_arg_12097 q) (h_arg_34 q)⟩
    · refine ⟨mul_mem (natCast_mem _ N) (hz i).1, ?_⟩
      have h := (isIntegral_algebraMap (R := rat_adjoin_range wei_121) (A := L) (x := (N : rat_adjoin_range wei_121))).mul (hz i).2
      simpa [h_loc_13751] using h
  have hclosed : ∀ y ∈ gen wei_121, IsIntegral (rat_adjoin_range wei_121) y → y ∈ rat_adjoin_range v' := by
    intro y hy hi
    have hle : rat_adjoin_range wei_121 ≤ rat_adjoin_range v' := Algebra.adjoin_le (Set.range_subset_iff.mpr h_mem_1014)
    have hN' : (N : L) ≠ 0 := by exact_mod_cast lie_103.ne'
    have bounded_specialize_integer_variables : ∀ i, z i ∈ rat_adjoin_range v' := by
      intro i
      have h1 : (N : L) * z i ∈ rat_adjoin_range v' :=
        Algebra.subset_adjoin ⟨e (Sum.inr (some (Sum.inr i))), by simp [v', h_loc_13751]⟩
      have h2 : z i = ((N : ℚ)⁻¹ : ℚ) • ((N : L) * z i) := by
        rw [Rat.smul_def]; push_cast; field_simp
      rw [h2]
      exact Subalgebra.smul_mem _ h1 _
    have hmem := hlo_136 y hy hi
    clear hy hi
    induction hmem using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      exact bounded_specialize_integer_variables i
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha =>
      rw [Algebra.smul_def]
      exact mul_mem (hle r.2) ha
  refine ⟨D, Fintype.card (Fin (n + 2) ⊕ Option κ), fun k => integer_coefficients (e.symm k), fun k => h_loc_12029 (e.symm k),
    fun j => e (Sum.inl j), fun q => e (Sum.inr (some (Sum.inl q))), rel,
    ⟨effective_form_bounded_mono_1 (hG.up le_rfl (by norm_num : 44 ≤ 2000)) h_loc_20842, height_linear_forms_le (h_le_3102.trans (it (by norm_num))),
      fun k => ⟨height_bound_mono_2 (height_linear_forms_le le_rfl) (hgb _).1, height_bound_mono_2 (height_linear_forms_le le_rfl) (hgb _).2⟩,
      fun i => ?_, fun i hi => ?_⟩, hD0, h_loc_14922, h_loc_25076, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    by_cases h : i < G (G^[45] s)
    · simp only [rel, dif_pos h]
      exact effective_form_bounded_mono_1 h_le_5469 (hf _).2
    · simp only [rel, dif_neg h]
      exact IntegralSpecialization.bounded_zero_1 _
  · simp only [rel, dif_neg (by omega : ¬ i < G (G^[45] s))]
  ·
    intro k
    show (h_loc_12029 (e.symm k)).Monic
    generalize e.symm k = m
    rcases m with j | _ | q | i
    · exact Polynomial.monic_X_sub_C _
    · exact C.monic
    · exact h_arg_12097 q
    · exact (h_loc_19122 _).2.2.1
  · intro j
    simp only [Equiv.symm_apply_apply]
    exact h_loc_6259 (Sum.inl j)
  · intro q
    simp only [Equiv.symm_apply_apply]
    exact h_loc_6259 (Sum.inr (some (Sum.inl q)))
  ·
    intro k
    show (h_loc_12029 (e.symm k)).eval₂ (aeval (cone_coordinates_1 C)).toRingHom (eval_nested_mv_polynomial C (integer_coefficients (e.symm k)) / aeval (cone_coordinates_1 C) D) = 0
    rw [hquot]
    generalize e.symm k = m
    rcases m with j | _ | q | i
    · change (Polynomial.X - Polynomial.C (MvPolynomial.X j) : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)).eval₂ (aeval (cone_coordinates_1 C)).toRingHom (cone_coordinates_1 C j) = 0
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
      simp
    · exact h_lt_369
    · exact h_arg_34 q
    · exact polynomial_condition_6 (Sum.inr i)
  · rw [h_loc_24996, kernel_of_factorial_saturation v' f (fun j => (hf j).1) hgen]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ⟨j.1, by simp only [rel, dif_pos j.2]⟩
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases h : i < G (G^[45] s)
      · simp only [rel, dif_pos h]
        exact Ideal.subset_span ⟨_, rfl⟩
      · simp only [rel, dif_neg h, map_zero]
        exact zero_mem _
  · rw [h_loc_24996]
    exact h_le_1259 L (Option (Fin (n + 2))) _ wei_121 v' h_mem_1014 h_mem_1743 hclosed

end w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_10.integral_polynomial_condition
