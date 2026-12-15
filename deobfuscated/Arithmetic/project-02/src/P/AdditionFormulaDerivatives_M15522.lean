import P.WittCoordinateLift_M05499

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical

namespace relative_abs_value_estimate

section Laws

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

omit [IsCurveFunctionField k F] in
theorem valuation_eq_exp_neg_order (P : Place_1 k F) : P.valuation_pow_degree_le_of_total_degree_le 0 = 0 := by
  have h : P.valuation_index 0 = 0 := by
    unfold Place_1.valuation_index
    apply Nat.sSup_of_not_bddAbove
    rintro ⟨B, hB⟩
    have : B + 1 ∈ {n : ℕ | ∃ h : (0 : F) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} :=
      ⟨P.R.zero_mem, Ideal.zero_mem _⟩
    have := hB this
    omega
  simp [Place_1.valuation_pow_degree_le_of_total_degree_le, P.R.zero_mem, h]

omit [IsCurveFunctionField k F] in
theorem place_order_antitone {P : Place_1 k F} {m n : ℤ} {a : F} (h : P.finrank_le_sum_local_contributions n a) (hmn : m ≤ n) : P.finrank_le_sum_local_contributions m a :=
  h.imp_right fun h => hmn.trans h

theorem local_bound_neg (L : Bou_101) {P : Place_1 k F} {n : ℤ} {a : F} (h : P.finrank_le_sum_local_contributions n a) : P.finrank_le_sum_local_contributions n (-a) := by
  by_cases ha : a = 0
  · left; simp [ha]
  rcases h with h | h
  · exact absurd h ha
  right
  have e : -a = algebraMap k F (-1) * a := by simp
  rw [e, L.intermediate_field_polynomial_condition_holds_6 k F P _ _ (by simp) ha, L.field_algebra_condition k F P (-1) (by norm_num)]
  simpa using h

theorem local_bound_sub (L : Bou_101) {P : Place_1 k F} {n : ℤ} {a b : F} (ha : P.finrank_le_sum_local_contributions n a) (hb : P.finrank_le_sum_local_contributions n b) :
    P.finrank_le_sum_local_contributions n (a - b) := by
  rw [sub_eq_add_neg]; exact L.to_add_valuation_1 k F P n a (-b) ha (local_bound_neg L hb)

theorem constant_regular_at_place (L : Bou_101) (P : Place_1 k F) (c : k) : P.finrank_le_sum_local_contributions 0 (algebraMap k F c) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · right; rw [L.field_algebra_condition k F P c hc]

theorem transfer_of_surjective_reindexing (L : Bou_101) {P : Place_1 k F} {a : F} {c : k}
    (h : P.finrank_le_sum_local_contributions 1 (a - algebraMap k F c)) : P.val a = c := by
  have h0 : P.finrank_le_sum_local_contributions 0 a := by
    have := L.to_add_valuation_1 k F P 0 _ _ (place_order_antitone h (by norm_num)) (constant_regular_at_place L P c)
    simpa using this
  have h2 := local_bound_sub L h (L.field_extension_condition_31 k F P a h0)
  by_contra eva_108
  have hd : P.val a - c ≠ 0 := sub_ne_zero.mpr eva_108
  have e : (a - algebraMap k F c) - (a - algebraMap k F (P.val a)) =
      algebraMap k F (P.val a - c) := by
    rw [map_sub]; ring
  rw [e] at h2
  rcases h2 with h2 | h2
  · exact hd ((algebraMap k F).injective (by simpa using h2))
  · rw [L.field_algebra_condition k F P _ hd] at h2; norm_num at h2

theorem valuation_exponent_inv_3 (L : Bou_101) (P : Place_1 k F) {a : F} (ha : a ≠ 0) : P.valuation_pow_degree_le_of_total_degree_le a⁻¹ = -P.valuation_pow_degree_le_of_total_degree_le a := by
  have h := L.intermediate_field_polynomial_condition_holds_6 k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha] at h
  have h1 : P.valuation_pow_degree_le_of_total_degree_le (1 : F) = 0 := by simpa using L.field_algebra_condition k F P 1 one_ne_zero
  omega

theorem derivation_uniformizer_ne_zero (L : Bou_101) (Φ : Frame k F) {t : F} (ht : ∀ c : k, t ≠ algebraMap k F c) :
    Φ.D t ≠ 0 := by
  obtain ⟨D', hD'⟩ := L.continuous_polynomial_eq k F t ht
  intro h0
  have e := L.field_algebra_condition_10 k F D' Φ.D t hD'
  rw [h0, zero_smul] at e
  have h := Φ.hD
  rw [e] at h
  simp at h

theorem uniformizer_ne_constant (L : Bou_101) {P : Place_1 k F} {t : F} (ht : P.valuation_pow_degree_le_of_total_degree_le t = 1) :
    ∀ c : k, t ≠ algebraMap k F c := by
  rintro c rfl
  by_cases hc : c = 0
  · subst hc; simp [valuation_eq_exp_neg_order] at ht
  · rw [L.field_algebra_condition k F P c hc] at ht; norm_num at ht

theorem uniformizer_expansion_eq_zero (L : Bou_101) (P : Place_1 k F) {t : F} (ht : P.valuation_pow_degree_le_of_total_degree_le t = 1) {i : ℤ} (hi : 1 ≤ i) :
    P.exists_nonzero_coeff_expansion t i 1 = 0 := by
  have h := (L.finite_field_data_2 k F P t 1 0 0 (i + 1) (fun j => if j = 0 then 1 else 0) ht (Or.inl rfl)
    (by omega) ?_).2 i (by simp [Finset.mem_Ico]; omega)
  · simpa [show i ≠ 0 by omega] using h
  · simp [apply_ite (algebraMap k F), ite_mul, Finset.sum_ite_eq']
    omega

end Laws


section Key

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem addition_formula_derivatives (L : Bou_101) (Φ : Frame k F) (P : Place_1 k F) (c : k) {e : ℤ} (he : 2 ≤ e)
    (hw : P.valuation_pow_degree_le_of_total_degree_le (Φ.x - algebraMap k F c) = e) : Φ.K P ≠ 0 := by
  have : CharZero k := (inferInstance : IsCurveFunctionField k F).field_identity_eq
  set w := Φ.x - algebraMap k F c with h_arg_5646
  have h_le_1648 : Φ.D w = 1 := by simp [h_arg_5646, Φ.hD]
  have hw0 : w ≠ 0 := by intro h; rw [h] at h_le_1648; simp at h_le_1648
  obtain ⟨t, ht⟩ := L.algebraic_extension_condition_3 k F P
  rw [L.field_extension_condition_11 k F Φ P t ht, neg_ne_zero]
  intro h_loc_9617
  have h_loc_7755 := derivation_uniformizer_ne_zero L Φ (uniformizer_ne_constant L ht)
  have c1 := (L.field_algebra_condition_21 k F P t (Φ.D t) ht h_loc_7755).2
  rw [h_loc_9617] at c1
  have c2 := (L.field_algebra_condition_21 k F P t w ht hw0).2
  rw [hw] at c2
  have hE := (L.field_finset_condition k F P t (Φ.D.restrictScalars ℤ) 0 ht (by intro c; simp)).2 w (e - 1)
  simp only [Derivation.restrictScalars_apply] at hE
  rw [h_le_1648, h_loc_9617, hw, uniformizer_expansion_eq_zero L P ht (by omega), show e - 1 + 1 - e = 0 by ring, Finset.Icc_self,
    Finset.sum_singleton, show e - 1 - 0 + 1 = e by ring] at hE
  have lie_bracket_eq_zero_of_ne : ((e : ℤ) : k) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  simp only [Derivation.zero_apply, zero_add] at hE
  exact mul_ne_zero (mul_ne_zero c1 lie_bracket_eq_zero_of_ne) c2 hE.symm

end Key

theorem projection_of_general_position (T : Finset base_field) : ∃ m : ℤ, (m : base_field) ∉ T := by
  have hinf : (Set.range (fun m : ℤ => (m : base_field))).Infinite :=
    Set.infinite_range_of_injective Int.cast_injective
  obtain ⟨a, ⟨m, rfl⟩, ha⟩ := hinf.exists_notMem_finset T
  exact ⟨m, ha⟩

theorem mem_specialized_roots_iff_1 (β : base_field) : β ∈ ((minpoly ℚ β).aroots base_field).toFinset := by
  have hi : IsIntegral ℚ β := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) β).isIntegral
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
  exact ⟨(minpoly.monic hi).ne_zero, minpoly.aeval ℚ β⟩

theorem lift_root_ne_zero {β a : base_field} (hβ : β ≠ 0) (ha : a ∈ ((minpoly ℚ β).aroots base_field).toFinset) :
    a ≠ 0 := by
  have hi : IsIntegral ℚ β := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) β).isIntegral
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at ha
  rintro rfl
  have h0 := minpoly.coeff_zero_ne_zero hi hβ
  apply h0
  have := Polynomial.coeff_zero_eq_aeval_zero' (A := base_field) (minpoly ℚ β)
  rw [ha.2] at this
  exact (algebraMap ℚ base_field).injective (by simpa using this)

theorem laurent_equiv_compatibility {β a : base_field} (F : Type) [Field F] [Algebra F base_field] (γ : base_field ≃ₐ[F] base_field)
    (ha : a ∈ ((minpoly ℚ β).aroots base_field).toFinset) :
    γ a ∈ ((minpoly ℚ β).aroots base_field).toFinset := by
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at ha ⊢
  refine ⟨ha.1, ?_⟩
  have := Polynomial.aeval_algHom_apply (γ.toRingEquiv.toRingHom.toRatAlgHom) a (minpoly ℚ β)
  rw [ha.2, map_zero] at this
  simpa using this

end relative_abs_value_estimate

theorem relative_abs_value_estimate : absolute_product_of_interpolation := by
  intro L _ F K _ _ _ _ _ _ n C
  obtain ⟨z, bounded_integral_weighted_coeff, hzρ⟩ : ∃ z : K, (∀ c : base_field, z ≠ algebraMap base_field K c) ∧ ∀ γ, C.ρ γ z = z := by
    by_contra hcon
    have szp_100 : ∀ i, C.z i ∈ (⊥ : IntermediateField base_field K) := by
      intro i
      by_contra hi
      exact hcon ⟨C.z i, fun c hc => hi (hc ▸ IntermediateField.algebraMap_mem _ c),
        fun γ => C.fix γ i⟩
    have htop : (⊤ : IntermediateField base_field K) ≤ ⊥ := by
      rw [← C.energy_gap_le_perturbed_norm_sq.1]
      exact IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact szp_100 i)
    obtain ⟨x, hx, _⟩ := (inferInstance : IsCurveFunctionField base_field K).group_scheme_of_fiber_conditions
    have hm : x ∈ (⊥ : IntermediateField base_field K) := htop IntermediateField.mem_top
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hm
    rw [← hc] at hx
    exact hx (isAlgebraic_algebraMap c)
  obtain ⟨padic_field_derivation, hD0⟩ := L.continuous_polynomial_eq base_field K z bounded_integral_weighted_coeff
  let h_loc_6272 : Frame base_field K := ⟨z, padic_field_derivation, hD0⟩
  obtain ⟨lam, homogeneous_pred⟩ := relative_abs_value_estimate.projection_of_general_position (h_loc_6272.K.support.image fun P => P.val z)
  obtain ⟨w, h_arg_5646⟩ : ∃ w : K, w = z - algebraMap base_field K (lam : base_field) := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := fun h => bounded_integral_weighted_coeff lam (sub_eq_zero.mp (h_arg_5646 ▸ h))
  have h_loc_23654 : ∀ P : Place_1 base_field K, P.finrank_le_sum_local_contributions (-1) w⁻¹ := by
    intro P
    right
    rw [relative_abs_value_estimate.valuation_exponent_inv_3 L P hw0]
    by_contra h
    have h2 : 2 ≤ P.valuation_pow_degree_le_of_total_degree_le w := by omega
    have hK := relative_abs_value_estimate.addition_formula_derivatives L h_loc_6272 P (lam : base_field) h2 (by rw [h_arg_5646])
    apply homogeneous_pred
    refine Finset.mem_image.mpr
      ⟨P, Finsupp.mem_support_iff.mpr hK, relative_abs_value_estimate.transfer_of_surjective_reindexing L (Or.inr ?_)⟩
    rw [← h_arg_5646]; omega
  have h_loc_7441 : ∀ c : base_field, w⁻¹ ≠ algebraMap base_field K c := by
    intro c hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hw0 (inv_eq_zero.mp (by simpa using hc))
    apply bounded_integral_weighted_coeff (c⁻¹ + lam)
    have e : w = algebraMap base_field K c⁻¹ := by rw [map_inv₀, ← hc, inv_inv]
    rw [map_add, ← e, h_arg_5646]; ring
  obtain ⟨D1, hD1⟩ := L.continuous_polynomial_eq base_field K w⁻¹ h_loc_7441
  let h_mem_619 : Frame base_field K := ⟨w⁻¹, D1, hD1⟩
  let T := h_mem_619.K.support.image fun P => P.val w⁻¹
  obtain ⟨mu, h_loc_24055⟩ := relative_abs_value_estimate.projection_of_general_position (T.image Neg.neg)
  let x : K := algebraMap base_field K (mu : base_field) + w⁻¹
  have hne_103 : D1 x = 1 := by simp [x, hD1]
  let X : Frame base_field K := ⟨x, D1, hne_103⟩
  let B := T.image fun t => (mu : base_field) + t
  let S : Finset base_field := B.biUnion (fun β => ((minpoly ℚ β).aroots base_field).toFinset) ∪ {1, 2}
  have hS0 : ∀ a ∈ S, a ≠ 0 := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨β, hβ, h_loc_16313⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hβ
      refine relative_abs_value_estimate.lift_root_ne_zero ?_ h_loc_16313
      intro h0
      exact h_loc_24055 (Finset.mem_image.mpr ⟨t, ht, by linear_combination -h0⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> norm_num
  have h_loc_13486 : ∀ γ : base_field ≃ₐ[F] base_field, ∀ a ∈ S, γ a ∈ S := by
    intro γ a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨β, hβ, h_loc_16313⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨β, hβ, relative_abs_value_estimate.laurent_equiv_compatibility F γ h_loc_16313⟩)
    · apply Finset.mem_union_right
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl
      · left; exact map_one γ
      · right; exact map_ofNat γ 2
  have hS2 : 2 ≤ S.card := by
    have e : ({1, 2} : Finset base_field).card = 2 := Finset.card_pair (by norm_num)
    rw [← e]; exact Finset.card_le_card Finset.subset_union_right
  let b : Fin S.card → base_field := fun i => (S.equivFin.symm i : base_field)
  have h_inj_158 : Function.Injective b := Subtype.val_injective.comp S.equivFin.symm.injective
  have h_le_3715 : ∀ i, b i ∈ S := fun i => (S.equivFin.symm i).2
  have h_le_6888 : ∀ a ∈ S, ∃ i, b i = a := fun a ha => ⟨S.equivFin ⟨a, ha⟩, by simp [b]⟩
  refine ⟨X, S.card, finrank_adjoin_le_card_of_galois_labels X + S.card, b,
    ⟨⟨h_inj_158, hS2, ?_, ?_⟩, ⟨h_inj_158, fun i => hS0 _ (h_le_3715 i), ?_⟩, ?_, le_refl _⟩⟩
  · intro y hy hlo_123
    refine h_le_6888 _ ?_
    have h1 : y.finrank_le_sum_local_contributions 0 w⁻¹ := by
      have := relative_abs_value_estimate.local_bound_sub L hy (relative_abs_value_estimate.constant_regular_at_place L y (mu : base_field))
      simpa [X, x] using this
    have wed_100 : y.val X.x = (mu : base_field) + y.val w⁻¹ := by
      apply relative_abs_value_estimate.transfer_of_surjective_reindexing L
      have := L.field_extension_condition_31 base_field K y w⁻¹ h1
      convert this using 1
      simp only [X, x, map_add]; ring
    have hyT : y.val w⁻¹ ∈ T := Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr hlo_123, rfl⟩
    rw [wed_100]
    exact Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨_, Finset.mem_image.mpr ⟨_, hyT, rfl⟩, relative_abs_value_estimate.mem_specialized_roots_iff_1 _⟩)
  · intro y
    exact L.to_add_valuation_1 base_field K y (-1) _ _
      (relative_abs_value_estimate.place_order_antitone (relative_abs_value_estimate.constant_regular_at_place L y _) (by norm_num)) (h_loc_23654 y)
  · intro γ i
    obtain ⟨j, hj⟩ := h_le_6888 _ (h_loc_13486 γ _ (h_le_3715 i))
    exact ⟨j, hj.symm⟩
  · intro γ _
    show C.ρ γ x = x
    simp [x, h_arg_5646, map_add, map_sub, map_inv₀, hzρ]

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem
