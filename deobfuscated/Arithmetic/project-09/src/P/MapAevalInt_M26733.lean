import P.ExistsBoundedCounterexampleCondition_M51607

noncomputable section

namespace w_arith.SearchHeights_1.valuation_normalization

open MvPolynomial V.SchemeSetting_1

theorem map_aeval_int {σ B B' : Type} [CommRing B] [CommRing B'] [Algebra ℤ B] [Algebra ℤ B'] (φ : B →+* B')
    (v : σ → B) (P : MvPolynomial σ ℤ) : φ (aeval v P) = aeval (φ ∘ v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

variable {N : ℕ} {η : ℕ → ℂ} {T : List ℕ}

theorem coe_aeval_aeval (p : Sea_100) (x : ℕ → embedding_subfield N η) : ((p.val x : embedding_subfield N η) : ℂ) = p.val fun k => (x k : ℂ) :=
  (val_map_ring_hom (embedding_subfield N η).val.toRingHom x p).symm

theorem embedding_coordinate_eq_1 (hT : ∀ i ∈ T, i < N) {i : ℕ} (hi : i < N) :
    (fun k => ((bound_of_adjoint_spectral_condition (indexed_embedding_element N η i) (is_term_binary_nat N η T) k : embedding_subfield N η) : ℂ)) = bound_of_adjoint_spectral_condition (η i) (exists_independent_subfamily_span_eq T η) := by
  funext k
  cases k with
  | zero => exact coe_truncated_sequence N η hi
  | succ k => exact cast_binary_term_eq_eval N η T hT k

theorem coordinate_is_algebraic (h : bombieri_lang_height_bound_2) (hT : ∀ i ∈ T, i < N) {Q : List Sea_100} (hQ : OrderedRootData N T Q η) {i : ℕ}
    (hi : i < N) : IsAlgebraic (NaturalScalarFamilyCondition N η T) (indexed_embedding_element N η i) := by
  rcases hQ i hi with h_mem_2404 | ⟨h0, h1⟩
  · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem h_mem_2404
    have hm : indexed_embedding_element N η T[l] ∈ NaturalScalarFamilyCondition N η T := Algebra.subset_adjoin ⟨⟨l, hl⟩, rfl⟩
    exact isAlgebraic_algebraMap (⟨_, hm⟩ : NaturalScalarFamilyCondition N η T)
  obtain ⟨E, hE⟩ : ∃ E, E = (Q.getD i []).val (X : ℕ → MvPolynomial ℕ ℤ) := ⟨_, rfl⟩
  have com_102 : ∀ x : ℕ → embedding_subfield N η, (Q.getD i []).val x = aeval x E := fun x => by
    rw [hE]; exact (h _ []).2.2.2.2.2.1 _ x
  have h_loc_9622 : ∀ x : ℕ → embedding_subfield N η, ((Q.getD i []).derivation_complexity_bound 0).val x = aeval x (pderiv 0 E) := fun x => by
    rw [derivation_val_eq_aeval_pderiv h, hE]
  let vA : ℕ → Polynomial (NaturalScalarFamilyCondition N η T) := bound_of_adjoint_spectral_condition Polynomial.X fun k => Polynomial.C ⟨is_term_binary_nat N η T k, parameter_mem_base_field N η T k⟩
  let vK : ℕ → Polynomial (embedding_subfield N η) := bound_of_adjoint_spectral_condition Polynomial.X fun k => Polynomial.C (is_term_binary_nat N η T k)
  have is_unit_of_matrix_base_change : Polynomial.map (algebraMap (NaturalScalarFamilyCondition N η T) (embedding_subfield N η)) (aeval vA E) = aeval vK E := by
    have : ⇑(Polynomial.mapRingHom (algebraMap (NaturalScalarFamilyCondition N η T) (embedding_subfield N η))) ∘ vA = vK := by
      funext k
      cases k with
      | zero => simp [vA, vK]
      | succ k => simp [vA, vK]
    rw [← Polynomial.coe_mapRingHom, map_aeval_int, this]
  have exi_115 : ∀ z (P : MvPolynomial ℕ ℤ), Polynomial.eval z (aeval vK P) = aeval (bound_of_adjoint_spectral_condition z (is_term_binary_nat N η T)) P := by
    intro z P
    have : ⇑(Polynomial.evalRingHom z) ∘ vK = bound_of_adjoint_spectral_condition z (is_term_binary_nat N η T) := by
      funext k
      cases k <;> simp [vK]
    rw [← Polynomial.coe_evalRingHom, map_aeval_int, this]
  have has_deriv_at_radial_eval : Polynomial.derivative (aeval vK E) = aeval vK (pderiv 0 E) := by
    have := derivation_mv_polynomial_aeval (Polynomial.derivative' : Derivation (embedding_subfield N η) _ _) vK {0} ?_ E
    · simpa [vK] using this
    · intro k hk
      cases k with
      | zero => simp at hk
      | succ k => simp [vK]
  have hK : aeval vK E ≠ 0 := by
    intro h_loc_23187
    have := congrArg (Polynomial.eval (indexed_embedding_element N η i)) (congrArg Polynomial.derivative h_loc_23187)
    rw [has_deriv_at_radial_eval, exi_115, Polynomial.derivative_zero, Polynomial.eval_zero, ← h_loc_9622] at this
    apply h1
    rw [← embedding_coordinate_eq_1 hT hi, ← coe_aeval_aeval, this, ZeroMemClass.coe_zero]
  have hp0 : aeval vA E ≠ 0 := fun hp => hK (by rw [← is_unit_of_matrix_base_change, hp, Polynomial.map_zero])
  have scaled_root_bound : (aeval vA E).eval₂ (algebraMap (NaturalScalarFamilyCondition N η T) (embedding_subfield N η)) (indexed_embedding_element N η i) = 0 := by
    rw [← Polynomial.eval_map, is_unit_of_matrix_base_change, exi_115, ← com_102]
    have : (((Q.getD i []).val (bound_of_adjoint_spectral_condition (indexed_embedding_element N η i) (is_term_binary_nat N η T)) : embedding_subfield N η) : ℂ) = 0 := by
      rw [coe_aeval_aeval, embedding_coordinate_eq_1 hT hi]
      exact h0
    exact_mod_cast this
  exact ⟨aeval vA E, hp0, scaled_root_bound⟩

theorem algebraic_and_limit_model (h : bombieri_lang_height_bound_2) (hT : ∀ i ∈ T, i < N) {Q : List Sea_100} (hQ : OrderedRootData N T Q η)
    (y : embedding_subfield N η) : IsAlgebraic (NaturalScalarFamilyCondition N η T) y ∧ SubmoduleLimitModel N η T y := by
  have hy : y ∈ IntermediateField.adjoin ℚ (Set.range fun i : Fin N => indexed_embedding_element N η i) := by
    rw [adjoin_coordinates_eq_top_3]
    exact IntermediateField.mem_top
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨coordinate_is_algebraic h hT hQ i.2, ⟨1, by simp, coordinate_polynomial_condition_6 _ _⟩⟩
  | algebraMap q =>
    have hm : algebraMap ℚ (embedding_subfield N η) q ∈ NaturalScalarFamilyCondition N η T := Subalgebra.algebraMap_mem _ q
    exact ⟨isAlgebraic_algebraMap (⟨_, hm⟩ : NaturalScalarFamilyCondition N η T), limit_model_of_mem_parameter_field hm⟩
  | add y z _ _ hy hz => exact ⟨hy.1.add hz.1, hy.2.add hz.2⟩
  | inv y _ hy => exact ⟨IsAlgebraic.inv_iff.mpr hy.1, hy.2.exi_104 hy.1⟩
  | mul y z _ _ hy hz => exact ⟨hy.1.mul hz.1, hy.2.mul hz.2⟩

theorem is_transcendence_basis_conjugate_field (h : bombieri_lang_height_bound_2) (hT : ∀ i ∈ T, i < N) (hgen : DifferentialCoordinateSystem T η) {Q : List Sea_100}
    (hQ : OrderedRootData N T Q η) : IsTranscendenceBasis ℚ (conjugate_field_at N η T) := by
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
    ⟨?_, ⟨fun y => (algebraic_and_limit_model h hT hQ y).1⟩⟩
  refine AlgebraicIndependent.of_comp (embedding_subfield N η).val ?_
  have : ((embedding_subfield N η).val ∘ conjugate_field_at N η T) = fun l => η (T.get l) := by
    funext l
    exact coe_truncated_sequence N η (hT _ (List.get_mem T l))
  rw [this]
  exact hgen

theorem exists_common_number_field_extension (h : bombieri_lang_height_bound_2) (hT : ∀ i ∈ T, i < N) {Q : List Sea_100} (hQ : OrderedRootData N T Q η) {k : ℕ}
    (y : Fin k → embedding_subfield N η) : ∃ D : MvPolynomial ℕ ℤ, aeval (is_term_binary_nat N η T) D ≠ 0 ∧ ∀ j, embedding_polynomial_condition N η T D (y j) := by
  choose D hD hP using fun j => (algebraic_and_limit_model h hT hQ (y j)).2
  refine ⟨∏ j, D j, by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ => hD j, fun j => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact (hP j).weighted_homogeneous_pair_rule (by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hD i)

end w_arith.SearchHeights_1.valuation_normalization
