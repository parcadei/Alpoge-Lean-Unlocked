import P.ExistsMapOfAevalEqZeroIff_M20041

noncomputable section

namespace w_arith.SearchHeights_1.generator_valuation_comparison_condition

open MvPolynomial V.SchemeSetting_1 Module

theorem list_sum_eq_fin_sum {α M : Type} [AddCommMonoid M] (l : List α) (g : α → M) :
    (l.map g).sum = ∑ a : Fin l.length, g l[a] := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

theorem prod_map_range_eq_prod_fin {M : Type} [CommMonoid M] (m : ℕ) (h : ℕ → M) :
    ((List.range m).map h).prod = ∏ k : Fin m, h k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Fin.prod_univ_castSucc]
    simp

variable {c : The_100} {N : ℕ} {T : List ℕ} {η : ℕ → ℂ} (wed_100 : c.theta_value_entry_nonvanishing N T η) (hT : ∀ i ∈ T, i < N)

include wed_100 in
theorem coefficient_list_length_pos : 0 < c.2.1.length := by
  by_contra h
  have h1 := wed_100.2.1
  rw [generator_bound_eq_zero_of_length c N T η (by omega)] at h1
  exact zero_ne_one h1

variable (δ : Basis (Fin T.length) (exists_bounded_conjugate_fields c N T η) (Derivation ℚ (exists_bounded_conjugate_fields c N T η) (exists_bounded_conjugate_fields c N T η)))
  (hδ : ∀ l a, δ l (conjugate_field_at wed_100 hT a) = if l = a then 1 else 0)

include hδ in
theorem derivation_parameter_apply (l : Fin T.length) (k : ℕ) : δ l (is_term_binary_nat wed_100 hT k) = if k = l then 1 else 0 := by
  unfold is_term_binary_nat
  split_ifs with h1 h2 h2
  · rw [hδ]
    simp only [h2, ↓reduceIte]
  · rw [hδ]
    have h3 : ¬ (l : ℕ) = k := fun e => h2 e.symm
    simp [Fin.ext_iff, h3]
  · have := l.2
    omega
  · exact map_zero _

include hδ in
theorem embedding_derivation_generator (hL : bombieri_lang_height_bound_2) (l : Fin T.length) (j : ℕ) :
    exists_map_of_aeval_eq_zero_iff c N T η (δ l (scalar_tower_polynomial_comparison c N T η j)) = c.finsum_over_fiber_eq_base_add_ite N T η l j := by
  by_cases hj : j < c.2.1.length
  · obtain ⟨-, hs0, hs1⟩ := wed_100.2.2.2.1 j hj
    set Q := c.2.2.1.getD j []
    have hQ : Q.val (bound_of_adjoint_spectral_condition (scalar_tower_polynomial_comparison c N T η j) (is_term_binary_nat wed_100 hT)) = 0 :=
      initial_term_embedding_injective c N T η ((initial_term_spectral_condition wed_100 hT _ _).trans (hs0.trans (map_zero _).symm))
    have eva_108 : (Q.derivation_complexity_bound 0).val (bound_of_adjoint_spectral_condition (scalar_tower_polynomial_comparison c N T η j) (is_term_binary_nat wed_100 hT)) ≠ 0 := fun e =>
      hs1 (by rw [← polynomial_comparison_eval, ← initial_term_spectral_condition wed_100 hT, e, map_zero])
    have h := derivation_val_eq_sum_of_vanish_off_finset hL (δ l) (bound_of_adjoint_spectral_condition (scalar_tower_polynomial_comparison c N T η j) (is_term_binary_nat wed_100 hT)) (Finset.range (T.length + 1)) ?_ Q
    · rw [hQ, map_zero, Finset.sum_range_succ'] at h
      simp only [prepend_succ, prepend_zero_index, derivation_parameter_apply wed_100 hT δ hδ, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_range, l.2, ↓reduceIte] at h
      have e : δ l (scalar_tower_polynomial_comparison c N T η j) = 0 - (Q.derivation_complexity_bound (l + 1)).val (bound_of_adjoint_spectral_condition (scalar_tower_polynomial_comparison c N T η j) (is_term_binary_nat wed_100 hT)) /
          (Q.derivation_complexity_bound 0).val (bound_of_adjoint_spectral_condition (scalar_tower_polynomial_comparison c N T η j) (is_term_binary_nat wed_100 hT)) := by
        field_simp
        linear_combination (-1 : exists_bounded_conjugate_fields c N T η) * h
      rw [e, map_sub, map_zero, map_div₀, initial_term_spectral_condition, initial_term_spectral_condition]
      rfl
    · intro i hi
      cases i with
      | zero => simp at hi
      | succ k =>
        have hk : T.length ≤ k := by simp at hi; omega
        simp [is_term_binary_nat, not_lt.2 hk]
  · rw [comparison_zero_of_length_le c N T η (not_lt.1 hj), map_zero, map_zero]
    have h3 : c.2.1.length ≤ j := not_lt.1 hj
    rw [← wed_100.2.2.1] at h3
    simp [The_100.finsum_over_fiber_eq_base_add_ite, List.getElem?_eq_none h3]

include hδ in
theorem scaled_minor_formula (hL : bombieri_lang_height_bound_2) {b : ℕ} (hb : b < c.2.1.length) (I : List ℕ) :
    c.row_100 N T η b I = exists_map_of_aeval_eq_zero_iff c N T η
      (Matrix.of fun a l : Fin T.length => δ l (scalar_tower_polynomial_comparison c N T η (I.getD a 0) / scalar_tower_polynomial_comparison c N T η b)).det := by
  rw [RingHom.map_det]
  unfold The_100.row_100
  congr 1
  ext a l
  have analytic_polynomial_condition_of_special_linear : c.exists_geometric_bound_of_generators N T η b ≠ 0 := (wed_100.2.2.2.1 b hb).1
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Derivation.leibniz_div, smul_eq_mul,
    map_mul, map_sub, map_pow, map_inv₀, polynomial_comparison_eval, embedding_derivation_generator wed_100 hT δ hδ hL]
  field_simp

include hδ in
theorem coefficient_eq_sum_terms (hL : bombieri_lang_height_bound_2) {i : ℕ} (hi : i < T.length + 1) {b : ℕ} (hb : b < c.2.1.length) :
    conjugate_field_witness c N T η i = ∑ a : Fin ((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2.length,
      (((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) : exists_bounded_conjugate_fields c N T η) + 1)⁻¹ *
        (((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).1.val (fun j => scalar_tower_polynomial_comparison c N T η j / scalar_tower_polynomial_comparison c N T η b) *
      ∏ k : Fin c.2.2.2.1, (Matrix.of fun a' l : Fin T.length => δ l (scalar_tower_polynomial_comparison c N T η
        (((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).2.getD k []).getD a' 0) / scalar_tower_polynomial_comparison c N T η b)).det := by
  apply initial_term_embedding_injective c N T η
  have h7 := wed_100.2.2.2.2.2.2 i hi b hb
  simp only at h7
  have eva_108 : ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  have hf := (eq_inv_mul_iff_mul_eq₀ eva_108).2 h7
  have height_ratio_le : exists_map_of_aeval_eq_zero_iff c N T η ∘ (fun j => scalar_tower_polynomial_comparison c N T η j / scalar_tower_polynomial_comparison c N T η b) =
      fun j => c.exists_geometric_bound_of_generators N T η j / c.exists_geometric_bound_of_generators N T η b := by
    funext j
    simp [map_div₀]
  rw [term_eval_eq_gram_form, hf, map_sum, list_sum_eq_fin_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [prod_map_range_eq_prod_fin, map_mul, map_mul, map_inv₀, map_add, map_natCast, map_one, map_prod, val_map_ring_hom, height_ratio_le]
  simp only [scaled_minor_formula wed_100 hT δ hδ hL hb, mul_assoc]

include wed_100 hT in
theorem algebraic_independent_coordinate_ratios (hL : bombieri_lang_height_bound_2) (hg : DifferentialCoordinateSystem T η) :
    AlgebraicIndependent ℚ fun i : Fin T.length => conjugate_field_witness c N T η (i + 1) / conjugate_field_witness c N T η 0 := by
  set ρ := fun i : Fin T.length => conjugate_field_witness c N T η (i + 1) / conjugate_field_witness c N T η 0
  set S := Algebra.adjoin ℚ (Set.range ρ)
  have hb := conjugate_family_transcendence_basis wed_100 hT hL hg
  have ht : ∀ l, IsAlgebraic S (conjugate_field_at wed_100 hT l) := by
    intro l
    obtain ⟨hs0, hs1⟩ := wed_100.2.2.2.2.2.1 l l.2
    let y : ℕ → exists_bounded_conjugate_fields c N T η := exists_independent_subfamily_span_eq (List.range T.length) fun i => conjugate_field_witness c N T η (i + 1) / conjugate_field_witness c N T η 0
    have hy : exists_map_of_aeval_eq_zero_iff c N T η ∘ y =
        exists_independent_subfamily_span_eq (List.range T.length) fun i => c.gram_form_eq_quadratic_of_sum N T η (i + 1) / c.gram_form_eq_quadratic_of_sum N T η 0 := by
      rw [independent_subfamily_map_invariant _ (map_zero _)]
      congr 1
      funext i
      simp [map_div₀, term_eval_eq_gram_form]
    have ha : exists_map_of_aeval_eq_zero_iff c N T η (conjugate_field_at wed_100 hT l) = exists_independent_subfamily_span_eq T η l := by
      rw [list_coordinate_of_lt _ _ l.2]
      rfl
    have com_102 : ∀ p : Sea_100, exists_map_of_aeval_eq_zero_iff c N T η (p.val (bound_of_adjoint_spectral_condition (conjugate_field_at wed_100 hT l) y)) = p.val (bound_of_adjoint_spectral_condition (exists_independent_subfamily_span_eq T η l)
        (exists_independent_subfamily_span_eq (List.range T.length) fun i => c.gram_form_eq_quadratic_of_sum N T η (i + 1) / c.gram_form_eq_quadratic_of_sum N T η 0)) := by
      intro p
      rw [val_map_ring_hom, compose_sequence_extension, hy, ha]
    refine is_algebraic_of_derivative_ne_zero hL S (c.2.2.2.2.2.1.getD l []) _ y (fun i => ?_) ?_ ?_
    · simp only [y, range_restriction_apply]
      split_ifs with h
      · exact Algebra.subset_adjoin ⟨⟨i, h⟩, rfl⟩
      · exact zero_mem _
    · exact initial_term_embedding_injective c N T η ((com_102 _).trans (hs0.trans (map_zero _).symm))
    · intro h
      apply hs1
      rw [← com_102, h, map_zero]
  have halg : Algebra.IsAlgebraic S (exists_bounded_conjugate_fields c N T η) :=
    ⟨fun x => (hb.isAlgebraic.isAlgebraic x).adjoin_of_forall_isAlgebraic fun z hz => by
      obtain ⟨l, rfl⟩ := hz.1
      exact ht l⟩
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite (R := ℚ) ρ
    hb.cardinalMk_eq_trdeg.le).1

end w_arith.SearchHeights_1.generator_valuation_comparison_condition
