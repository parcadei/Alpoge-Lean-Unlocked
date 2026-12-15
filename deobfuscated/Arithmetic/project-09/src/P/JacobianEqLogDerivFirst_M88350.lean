import P.ExistsUniformTraceBound_M87012

noncomputable section

namespace w_arith.SearchHeights_1.generator_valuation_comparison_condition

open MvPolynomial V.SchemeSetting_1 V.EffectiveForm_1 Module AbcStatement_1

variable {c : The_100} {N : ℕ} {T : List ℕ} {η : ℕ → ℂ} (wed_100 : c.theta_value_entry_nonvanishing N T η) (hT : ∀ i ∈ T, i < N)
  (δ : Basis (Fin T.length) (exists_bounded_conjugate_fields c N T η) (Derivation ℚ (exists_bounded_conjugate_fields c N T η) (exists_bounded_conjugate_fields c N T η)))
  (hδ : ∀ l a, δ l (conjugate_field_at wed_100 hT a) = if l = a then 1 else 0)

include wed_100 hT in
theorem exists_monic_polynomial_and_interpolator (hg : DifferentialCoordinateSystem T η) (l : Fin T.length) :
    ∃ j : Fin ((exi_114 wed_100 δ).M + 1), scalar_tower_polynomial_comparison c N T η j = conjugate_field_at wed_100 hT l := by
  have eva_108 : conjugate_field_at wed_100 hT l ≠ 0 := (algebraic_independent_conjugate_field wed_100 hT hg).ne_zero l
  rcases wed_100.2.2.2.2.1 (T.get l) (hT _ (List.get_mem _ _)) with h | ⟨j, hj, h⟩
  · exact absurd (Subtype.ext h) eva_108
  · refine ⟨⟨j, ?_⟩, Subtype.ext h.symm⟩
    show j < c.2.1.length - 1 + 1
    have := coefficient_list_length_pos wed_100
    omega

variable (T' : Fin T.length → Fin ((exi_114 wed_100 δ).M + 1)) (hT' : ∀ l, scalar_tower_polynomial_comparison c N T η (T' l) = conjugate_field_at wed_100 hT l)

include hδ hT' in
theorem jacobian_eq_log_deriv_first : (exi_114 wed_100 δ).der_117 ((exi_114 wed_100 δ).x ∘ T') = ∏ l, (conjugate_field_at wed_100 hT l)⁻¹ := by
  rw [Pair.der_117, ← Matrix.det_diagonal]
  congr 1
  ext a l
  simp only [Function.comp_apply, hT', Matrix.of_apply, Matrix.diagonal_apply]
  rw [hδ]
  by_cases h : a = l
  · subst h
    simp
  · simp [h, Ne.symm h]

include hT' in
theorem generator_quotient_size_bound (hC : ComputablePredicateClosure) (hB : bombieri_lang_height_conjecture_1) (hg : DifferentialCoordinateSystem T η) (A B : Sea_100) (m : ℕ) {g : ℕ}
    (hA : size A + T.length * m ≤ g) (hBs : size B ≤ g) :
    Quo_100 g (exi_114 wed_100 δ).x (A.val (scalar_tower_polynomial_comparison c N T η) / B.val (scalar_tower_polynomial_comparison c N T η) / (∏ l, (conjugate_field_at wed_100 hT l)⁻¹) ^ m) := by
  let vA : ℕ → MvPolynomial (Fin ((exi_114 wed_100 δ).M + 1)) ℤ := fun j =>
    if h : j < (exi_114 wed_100 δ).M + 1 then X ⟨j, h⟩ else 0
  have h_lt_65 : ∀ p : Sea_100, aeval (exi_114 wed_100 δ).x (p.val vA) = p.val (scalar_tower_polynomial_comparison c N T η) := by
    intro p
    rw [← AlgHom.coe_toRingHom, val_map_ring_hom]
    congr 1
    funext j
    by_cases h : j < (exi_114 wed_100 δ).M + 1
    · simp only [Function.comp_apply, vA, h, ↓reduceDIte, AlgHom.coe_toRingHom, aeval_X]
    · simp only [Function.comp_apply, vA, h, ↓reduceDIte, map_zero]
      have h2 : ¬ j < c.2.1.length - 1 + 1 := h
      have := coefficient_list_length_pos wed_100
      exact (comparison_zero_of_length_le c N T η (by omega)).symm
  have h_loc_24442 : ∀ k, vA k = 0 ∨ ∃ t, vA k = X t := fun k => by
    by_cases h : k < (exi_114 wed_100 δ).M + 1
    · exact Or.inr ⟨⟨k, h⟩, by simp only [vA, h, ↓reduceDIte]⟩
    · exact Or.inl (by simp only [vA, h, ↓reduceDIte])
  have eva_108 : ∀ l, conjugate_field_at wed_100 hT l ≠ 0 := (algebraic_independent_conjugate_field wed_100 hT hg).ne_zero
  by_cases hB0 : B.val (scalar_tower_polynomial_comparison c N T η) = 0
  · refine ⟨0, 1, (hB _ (Fin 1) g g 0 0).2.1, bounded_of_variable_or_constant hB g, by simp, ?_⟩
    simp [hB0]
  · refine ⟨A.val vA * ∏ l, X (T' l) ^ m, B.val vA, ?_, effective_form_bound_mono hB hBs (hC.bounded B vA h_loc_24442), ?_, ?_⟩
    · have h3 := mv_polynomial_mul_bounded_add hB (hC.bounded A vA h_loc_24442) (bounded_prod_variable_pow hB Finset.univ T' m)
      rw [Finset.card_univ, Fintype.card_fin] at h3
      exact effective_form_bound_mono hB hA h3
    · rwa [h_lt_65]
    · rw [map_mul, h_lt_65, h_lt_65, map_prod]
      simp only [map_pow, aeval_X, hT']
      rw [Finset.prod_inv_distrib, inv_pow, div_inv_eq_mul, Finset.prod_pow]
      field_simp

include hδ hT' in
theorem coordinate_quotient_of_size (hC : ComputablePredicateClosure) (hB : bombieri_lang_height_conjecture_1) (hg : DifferentialCoordinateSystem T η) {g : ℕ} (i : ℕ)
    (hA : size (c.2.2.2.2.1.getD i ([], [])).1 + T.length * c.2.2.2.1 ≤ g)
    (hBs : size (c.2.2.2.2.1.getD i ([], [])).2 ≤ g) :
    Quo_100 g (exi_114 wed_100 δ).x (conjugate_field_witness c N T η i / (exi_114 wed_100 δ).der_117 ((exi_114 wed_100 δ).x ∘ T') ^ c.2.2.2.1) := by
  rw [jacobian_eq_log_deriv_first wed_100 hT δ hδ T' hT']
  exact generator_quotient_size_bound wed_100 hT δ T' hT' hC hB hg _ _ _ hA hBs

include hT' in
theorem trace_coordinate_relation (hL : bombieri_lang_height_bound_2) (hC : ComputablePredicateClosure) (hB : bombieri_lang_height_conjecture_1) {g : ℕ} (b : Fin ((exi_114 wed_100 δ).M + 1))
    (hQ : size (c.2.2.1.getD b []) ≤ g) : Alg_102 g ((exi_114 wed_100 δ).x ∘ T') ((exi_114 wed_100 δ).x b) := by
  have hb : (b : ℕ) < c.2.1.length := by
    have h2 : (b : ℕ) < c.2.1.length - 1 + 1 := b.2
    have := coefficient_list_length_pos wed_100
    omega
  obtain ⟨-, hs0, hs1⟩ := wed_100.2.2.2.1 b hb
  let h_loc_2068 : ℕ → MvPolynomial (Option (Fin T.length)) ℤ :=
    bound_of_adjoint_spectral_condition (X none) fun k => if h : k < T.length then X (some ⟨k, h⟩) else 0
  have h_loc_18550 : ∀ k, h_loc_2068 k = 0 ∨ ∃ t, h_loc_2068 k = X t := by
    intro k
    cases k with
    | zero => exact Or.inr ⟨none, rfl⟩
    | succ k =>
      by_cases h : k < T.length
      · exact Or.inr ⟨some ⟨k, h⟩, by simp [h_loc_2068, h]⟩
      · exact Or.inl (by simp [h_loc_2068, h])
  let ψ : MvPolynomial (Option (Fin T.length)) ℤ →+* exists_bounded_conjugate_fields c N T η :=
    ((aeval fun o : Option (Fin T.length) => o.elim ((exi_114 wed_100 δ).x b) ((exi_114 wed_100 δ).x ∘ T') :
      MvPolynomial (Option (Fin T.length)) ℤ →ₐ[ℤ] exists_bounded_conjugate_fields c N T η) : _ →+* _)
  have exi_115 : ψ ∘ h_loc_2068 = bound_of_adjoint_spectral_condition (scalar_tower_polynomial_comparison c N T η b) (is_term_binary_nat wed_100 hT) := by
    funext k
    cases k with
    | zero => simp [ψ, h_loc_2068]
    | succ k =>
      by_cases h : k < T.length
      · simp [ψ, h_loc_2068, h, is_term_binary_nat, hT']
      · simp [ψ, h_loc_2068, h, is_term_binary_nat]
  let φ : MvPolynomial (Option (Fin T.length)) ℤ →+* Polynomial (exists_bounded_conjugate_fields c N T η) :=
    ((aeval fun o : Option (Fin T.length) => o.elim Polynomial.X fun l => Polynomial.C (conjugate_field_at wed_100 hT l) :
      MvPolynomial (Option (Fin T.length)) ℤ →ₐ[ℤ] Polynomial (exists_bounded_conjugate_fields c N T η)) : _ →+* _)
  have hφ : φ ∘ h_loc_2068 = bound_of_adjoint_spectral_condition Polynomial.X fun k => Polynomial.C (is_term_binary_nat wed_100 hT k) := by
    funext k
    cases k with
    | zero => simp [φ, h_loc_2068]
    | succ k =>
      by_cases h : k < T.length
      · simp [φ, h_loc_2068, h, is_term_binary_nat]
      · simp [φ, h_loc_2068, h, is_term_binary_nat]
  refine ⟨(c.2.2.1.getD b []).val h_loc_2068, fun h0 => polynomial_ne_zero_of_eval_ne_zero hL (c.2.2.1.getD b []) (scalar_tower_polynomial_comparison c N T η b) (is_term_binary_nat wed_100 hT) ?_ ?_,
    effective_form_bound_mono hB hQ (hC.bounded _ h_loc_2068 h_loc_18550), ?_⟩
  · intro e
    apply hs1
    rw [← polynomial_comparison_eval, ← initial_term_spectral_condition wed_100 hT, e, map_zero]
  · have h3 := val_map_ring_hom φ h_loc_2068 (c.2.2.1.getD b [])
    rw [h0, map_zero, hφ] at h3
    exact h3.symm
  · have h3 := val_map_ring_hom ψ h_loc_2068 (c.2.2.1.getD b [])
    rw [exi_115] at h3
    exact h3.trans (initial_term_embedding_injective c N T η ((initial_term_spectral_condition wed_100 hT _ _).trans (hs0.trans (map_zero _).symm)))

end w_arith.SearchHeights_1.generator_valuation_comparison_condition

