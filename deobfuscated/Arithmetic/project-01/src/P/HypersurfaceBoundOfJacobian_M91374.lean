import P.MatrixBoundsOfEntrywiseApprox_M03914

namespace ind_102

open Complex ComplexConjugate

variable [Primcodable Alg_100] [val_166.ComputableAlgebraicArithmetic] {A : Type} [Primcodable A] {e : Alg_100 →+* ℂ}

theorem exists_embedding_of_subset : ∃ e : Alg_100 →+* ℂ, BoundedCoefficientFamily e :=
  exists_embedding_bounded_coefficients

theorem BoundedCoefficientFamily.hypersurface_bound_of_jacobian (he : BoundedCoefficientFamily e) {f : A → ℂ} (h : BoundedCoefficientFamily f) {b : A → ℕ} (hb : Computable b)
    (k : ∀ a, ∃ z ∈ bounded_embedding_set (b a), e z = f a) : ∃ x : A → Alg_100, Computable x ∧ ∀ a, e (x a) = f a := by
  obtain ⟨R, r1, r2⟩ := PolynomialExtensions.exists_computable_algebraic_enumeration
  obtain ⟨x, x1, deformed_anticommutator⟩ := FieldCoordinates.exists_partrec_selector (r := fun y : A × Alg_100 =>
      ∀ z ∈ R (b y.1), z = y.2 ∨ e z ≠ f y.1)
    (FieldCoordinates.re_pred_forall_mem_list (p := fun y : (A × Alg_100) × Alg_100 => y.2 = y.1.2 ∨ e y.2 ≠ f y.1.1)
      (FieldCoordinates.re_pred_or (val_166.computable_pred_eq (by fun_prop) (by fun_prop)).to_re
        ((he.comp Computable.snd).eval_ne_zero_iff_eventually (h.comp (by fun_prop)))) (by fun_prop)) fun a => by
      obtain ⟨z, -, hz⟩ := k a
      exact ⟨z, fun y _ => or_iff_not_imp_left.2 fun hy h0 => hy (e.injective (h0.trans hz.symm))⟩
  refine ⟨x, x1, fun a => ?_⟩
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := k a
  rw [← determinant_product_equations_of_fintype, (deformed_anticommutator a z ((r2 _ _).2 map_zeta_ratio_inv_action)).resolve_right (not_not.2 determinant_product_equations_of_fintype)]

theorem exists_disjoint_reindexing (he : BoundedCoefficientFamily e) : ∃ c : Alg_100 → Alg_100, Computable c ∧ ∀ z, e (c z) = conj (e z) := by
  obtain ⟨S, s1, s2⟩ := PolynomialExtensions.exists_measurable_bounded_enclosure
  refine he.hypersurface_bound_of_jacobian he.conj (b := fun z => (S [z]).2) (by fun_prop) fun z => ?_
  obtain ⟨σ, hσ⟩ := complex_embeddings_conjugate e ((starRingEnd ℂ).comp e)
  exact ⟨σ z, val_166.aut_mem_bounded_embedding_set σ (((s2 [z]).2 z).1 ((s2 [z]).1 z (by simp))), (hσ z).symm⟩

variable {x y : A → Alg_100}

theorem computable_im_eq_zero (he : BoundedCoefficientFamily e) (hx : Computable x) : ComputablePred fun a => (e (x a)).im = 0 := by
  obtain ⟨c, c1, c2⟩ := exists_disjoint_reindexing he
  exact (val_166.computable_pred_eq (c1.comp hx) hx).of_eq fun a => by
    rw [← e.injective.eq_iff, c2, conj_eq_iff_im]

theorem computable_real_part_pos (he : BoundedCoefficientFamily e) (hx : Computable x) : ComputablePred fun a => 0 < (e (x a)).re := by
  obtain ⟨c, c1, c2⟩ := exists_disjoint_reindexing he
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨re_pred_pos_real_part (he.comp hx), (FieldCoordinates.re_pred_or
    (val_166.computable_pred_eq (val_166.computable_pointwise_add_3 hx (c1.comp hx)) (.const 0)).to_re (re_pred_pos_real_part (he.comp hx).exi_106)).of_eq fun a => ?_⟩
  rw [← e.injective.eq_iff, map_add, c2, add_conj, map_zero, ofReal_eq_zero, neg_re, not_lt]
  constructor
  · rintro (h | h) <;> linarith
  · exact fun h => h.eq_or_lt.imp (fun h => by linarith) fun h => by linarith

theorem computable_real_part_lt (he : BoundedCoefficientFamily e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => (e (x a)).re < (e (y a)).re :=
  (computable_real_part_pos he (val_166.computable_sub_1 hy hx)).of_eq fun a => by rw [map_sub, sub_re, sub_pos]

theorem computable_re_le (he : BoundedCoefficientFamily e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => (e (x a)).re ≤ (e (y a)).re :=
  (computable_real_part_lt he hy hx).not.of_eq fun _ => not_lt

theorem computable_norm_lt (he : BoundedCoefficientFamily e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => ‖e (x a)‖ < ‖e (y a)‖ := by
  obtain ⟨c, c1, c2⟩ := exists_disjoint_reindexing he
  refine (computable_real_part_lt he (val_166.normalized_inverse_mul hx (c1.comp hx)) (val_166.normalized_inverse_mul hy (c1.comp hy))).of_eq fun a => ?_
  rw [map_mul, map_mul, c2, c2, mul_conj, mul_conj, ofReal_re, ofReal_re, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]

theorem computable_norm_le (he : BoundedCoefficientFamily e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => ‖e (x a)‖ ≤ ‖e (y a)‖ :=
  (computable_norm_lt he hy hx).not.of_eq fun _ => not_lt

theorem forall_embeddings_iff_filtration (e : Alg_100 →+* ℂ) : ∃ I : List Alg_100 → List (List Alg_100), Computable I ∧
    ∀ xs (P : List ℂ → Prop), (∀ distinguished_filtration ∈ I xs, P (distinguished_filtration.map e)) ↔ ∀ e' : Alg_100 →+* ℂ, P (xs.map e') := by
  obtain ⟨J, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := PolynomialExtensions.exists_automorphism_fixing_set computable_ring_of_algebraic_arithmetic
  refine ⟨fun xs => J ([], xs), by fun_prop, fun xs P => ⟨fun h e' => ?_, fun h distinguished_filtration hy => ?_⟩⟩
  · obtain ⟨σ, hσ⟩ := complex_embeddings_conjugate e e'
    have := h _ ((deriv_eq_sub_base_value _ _ _).2 ⟨σ, by simp, rfl⟩)
    rwa [List.map_map, show (e ∘ σ : Alg_100 → ℂ) = e' from funext fun z => (hσ z).symm] at this
  · obtain ⟨σ, -, rfl⟩ := (deriv_eq_sub_base_value _ _ _).1 hy
    rw [List.map_map]
    exact h (e.comp (σ : Alg_100 →+* Alg_100))

end ind_102
