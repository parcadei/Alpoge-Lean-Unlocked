import P.AdmissibleHeightIndexOfAdaptedBasis_M21329

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open w_arith.MonotoneChainCompleteness w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

namespace valuation_lower_bound

private lemma projective_point_field_condition_mono_1 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (h : b ≤ b')
    (hP : projective_point_field_condition X b P) : projective_point_field_condition X b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hX h)⟩

private lemma arithmetic_scale_of_bound_le {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ}
    (h : 𝒢.ArithmeticScaleConditions a X L k) (hL : L ≤ L') (hle : L' + submodule_dimension_bound_of_span a k' ≤ L + submodule_dimension_bound_of_span a k) :
    𝒢.ArithmeticScaleConditions a X L' k' := by
  obtain ⟨hs, h_ne_zero_72, hX, hH⟩ := h
  refine ⟨hs, h_ne_zero_72.trans hL, hX, fun H h_ne_zero_173 eval2_smul_of_is_homogeneous => hH H h_ne_zero_173 (projective_point_field_condition_mono_1 (by omega) ?_ eval2_smul_of_is_homogeneous)⟩
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hle)

private lemma genus_bound_four_eq_square (a : ℕ) : submodule_dimension_bound_of_span a 4 = submodule_dimension_bound_of_span a 2 * submodule_dimension_bound_of_span a 2 := by
  unfold submodule_dimension_bound_of_span; ring

private lemma add_two_le_genus_bound (a : ℕ) : a + 2 ≤ submodule_dimension_bound_of_span a 2 := by
  unfold submodule_dimension_bound_of_span
  calc a + 2 ≤ 1000 * (a + 1) := by omega
    _ ≤ (1000 * (a + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _

private lemma equivariant_domain_map_of_scale {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} (hR : absolute_value_integral_condition)
    {a X L : ℕ} (hX : 2 ≤ X) (hr : 𝒢.ArithmeticScaleConditions a X L 4) {ι : Type} (v : ι → Derivation ℚ 𝒢.K 𝒢.K)
    (wed_100 : ∀ l i, 𝒢.EquivariantDomainMap X (L + 2 * submodule_dimension_bound_of_span a 2) (v l (𝒢.T i))) {h : 𝒢.K} (hh : 𝒢.EquivariantDomainMap X L h)
    (Λ : List ι) (hΛ : Λ.length < a) :
    𝒢.EquivariantDomainMap X (L + (Λ.length + 2) * submodule_dimension_bound_of_span a 2) (apply_derivation_list v Λ h) := by
  induction Λ with
  | nil =>
    exact (hR F 𝒢 a X L).1 _ _ _ (by omega) le_rfl (by simp) hh
  | cons l Λ ih =>
    simp only [List.length_cons] at hΛ ⊢
    have hc := add_two_le_genus_bound a
    set c := submodule_dimension_bound_of_span a 2 with h_arg_12545
    have hk : Λ.length + 3 ≤ c := by omega
    have h_le_2285 : 𝒢.ArithmeticScaleConditions a X (L + (Λ.length + 2) * c) 2 := by
      refine arithmetic_scale_of_bound_le hr (by omega) ?_
      rw [genus_bound_four_eq_square, ← h_arg_12545]
      have : (Λ.length + 3) * c ≤ c * c := Nat.mul_le_mul_right c hk
      nlinarith
    have h_ne_zero_17 : ∀ i, 𝒢.EquivariantDomainMap X (L + (Λ.length + 2) * c) (v l (𝒢.T i)) := fun i =>
      (hR F 𝒢 a X (L + 2 * c)).1 _ _ _ (by omega) le_rfl
        (by nlinarith) (wed_100 l i)
    have := (hR F 𝒢 a X (L + (Λ.length + 2) * c)).2.2.2.2.2.1 _ (v l) h_le_2285
      (ih (by omega)) h_ne_zero_17
    have heq : L + (Λ.length + 2) * c + c = L + (Λ.length + 1 + 2) * c := by ring
    rw [heq] at this
    exact this

private lemma equivariant_domain_map_reindex {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} (hR : absolute_value_integral_condition)
    (h_loc_3778 : polynomial_family_hypothesis_2) {a X L s : ℕ} (hX : 2 ≤ X) (hr : 𝒢.ArithmeticScaleConditions a X L 4) {t : Fin s → 𝒢.K}
    (ht : ∀ j, 𝒢.EquivariantDomainMap X L (t j)) (I : Fin 𝒢.s → Fin s) (l i : Fin 𝒢.s) :
    𝒢.EquivariantDomainMap X (L + 2 * submodule_dimension_bound_of_span a 2) (admissible_height_index_of_adapted_basis 𝒢.D (t ∘ I) l (𝒢.T i)) := by
  have hc := add_two_le_genus_bound a
  have rea_104 : 𝒢.ArithmeticScaleConditions a X L 2 := arithmetic_scale_of_bound_le hr le_rfl (by
    rw [genus_bound_four_eq_square]; nlinarith)
  have h_loc_5090 : 𝒢.ArithmeticScaleConditions a X (L + submodule_dimension_bound_of_span a 2) 2 := arithmetic_scale_of_bound_le hr (by omega) (by
    rw [genus_bound_four_eq_square]; nlinarith)
  have hD := ((hR F 𝒢 a X L).2.1 hX).1.2
  set M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K := Matrix.of fun b k => 𝒢.D b ((t ∘ I) k) with hM
  have h_loc_576 : ∀ b k, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 2) (M b k) := fun b k =>
    (hR F 𝒢 a X L).2.2.2.2.2.1 _ (𝒢.D b) rea_104 (ht (I k)) fun i => hD b i
  have hinv := ((h_loc_3778 F 𝒢 a X (L + submodule_dimension_bound_of_span a 2) h_loc_5090).2.1 (Fin 𝒢.s) M
    (by rw [Fintype.card_fin]; exact hr.1) h_loc_576).2.1 l i
  have com_102 : admissible_height_index_of_adapted_basis 𝒢.D (t ∘ I) l (𝒢.T i) = M⁻¹ l i := by
    rw [admissible_height_index_of_adapted_basis, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    simp only [Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, 𝒢.dual, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hM]
  rw [com_102, show L + 2 * submodule_dimension_bound_of_span a 2 = L + submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 2 by ring]
  exact hinv

private lemma period_series_relation (a : ℕ) : a + a * (a + 1) ^ (2 * a) ≤ (a + 1) ^ (2 * a + 1) := by
  have h : a ≤ (a + 1) ^ (2 * a) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · exact (Nat.le_succ a).trans (Nat.le_self_pow (by omega) _)
  rw [pow_succ]
  nlinarith

end valuation_lower_bound

open valuation_lower_bound in
theorem valuation_lower_bound_holds : valuation_lower_bound := by
  intro hR h_loc_3778 F _ _ 𝒢 a X L s t h hr hs ht hh
  classical
  have hX : 2 ≤ X := hr.2.2.1
  have hna : 𝒢.s ≤ a := hr.1
  let g : (Σ k : Fin 𝒢.s, (Fin 𝒢.s → Fin s) × (Fin k → Fin 𝒢.s)) → 𝒢.K :=
    fun p => apply_derivation_list (admissible_height_index_of_adapted_basis 𝒢.D (t ∘ p.2.1)) (List.ofFn p.2.2) h
  have hsub : shifted_coordinate_set 𝒢.D t h ⊆
      ↑(Finset.univ.image t ∪ Finset.univ.image g) := by
    rintro u (⟨j, rfl⟩ | ⟨I, Λ, hΛ, rfl⟩)
    · simp
    · refine Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨⟨⟨Λ.length, hΛ⟩, I, Λ.get⟩, Finset.mem_univ _, ?_⟩))
      simp only [g, List.ofFn_get]
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_, ?_⟩
  · refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine (Finset.card_union_le _ _).trans ?_
    refine (add_le_add Finset.card_image_le Finset.card_image_le).trans ?_
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_sigma]
    refine le_trans (add_le_add hs (Finset.sum_le_card_nsmul _ _ ((a + 1) ^ (2 * a)) ?_))
      ?_
    · intro k _
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul
        ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hna))
        ((Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) (by have := k.isLt; omega)))
    · rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact (add_le_add le_rfl (Nat.mul_le_mul_right _ hna)).trans (period_series_relation a)
  · have hc := add_two_le_genus_bound a
    rintro u (⟨j, rfl⟩ | ⟨I, Λ, hΛ, rfl⟩)
    · exact (hR F 𝒢 a X L).1 _ _ _ (by omega) le_rfl (by omega) (ht j)
    · have := equivariant_domain_map_of_scale hR hX hr _ (equivariant_domain_map_reindex hR h_loc_3778 hX hr ht I) hh Λ (by omega)
      refine (hR F 𝒢 a X _).1 _ _ _ (by omega) le_rfl ?_ this
      rw [genus_bound_four_eq_square]
      have : (Λ.length + 2) * submodule_dimension_bound_of_span a 2 ≤ submodule_dimension_bound_of_span a 2 * submodule_dimension_bound_of_span a 2 :=
        Nat.mul_le_mul_right _ (by omega)
      omega

end w_arith.V.number_field_polynomial_2
