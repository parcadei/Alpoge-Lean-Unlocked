import P.DerivationMvPolynomialAeval_M38695

noncomputable section

namespace w_arith.SearchHeights_1.generator_valuation_comparison_condition

open MvPolynomial V.SchemeSetting_1

section Lists

theorem list_coordinate_of_lt {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) {l : ℕ} (h : l < T.length) :
    exists_independent_subfamily_span_eq T x l = x (T.get ⟨l, h⟩) := by
  simp [exists_independent_subfamily_span_eq, List.getD_eq_getElem?_getD, h]

theorem zero_of_length_le {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) {l : ℕ} (h : T.length ≤ l) :
    exists_independent_subfamily_span_eq T x l = 0 := by
  simp [exists_independent_subfamily_span_eq, List.getD_eq_getElem?_getD, h]

theorem range_restriction_apply {R : Type} [Zero R] (N : ℕ) (x : ℕ → R) (l : ℕ) :
    exists_independent_subfamily_span_eq (List.range N) x l = if l < N then x l else 0 := by
  split_ifs with h
  · rw [list_coordinate_of_lt _ _ (by simpa using h)]
    simp
  · exact zero_of_length_le _ _ (by simpa using h)

theorem independent_subfamily_map_invariant {R S : Type} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0) (T : List ℕ) (x : ℕ → R) :
    f ∘ exists_independent_subfamily_span_eq T x = exists_independent_subfamily_span_eq T (f ∘ x) := by
  funext l
  by_cases h : l < T.length
  · simp only [Function.comp_apply, list_coordinate_of_lt _ _ h]
  · simp only [Function.comp_apply, zero_of_length_le _ _ (not_lt.1 h), hf]

theorem select_range_select {R : Type} [Zero R] {N : ℕ} {T : List ℕ} (hT : ∀ i ∈ T, i < N) (x : ℕ → R) :
    exists_independent_subfamily_span_eq T (exists_independent_subfamily_span_eq (List.range N) x) = exists_independent_subfamily_span_eq T x := by
  funext l
  by_cases h : l < T.length
  · rw [list_coordinate_of_lt _ _ h, list_coordinate_of_lt _ _ h, range_restriction_apply]
    simp only [hT _ (List.get_mem _ _), ↓reduceIte]
  · rw [zero_of_length_le _ _ (not_lt.1 h), zero_of_length_le _ _ (not_lt.1 h)]

theorem compose_sequence_extension {R S : Type} (f : R → S) (a : R) (x : ℕ → R) : f ∘ bound_of_adjoint_spectral_condition a x = bound_of_adjoint_spectral_condition (f a) (f ∘ x) := by
  funext i
  cases i <;> rfl

@[simp] theorem val_nil {R : Type} [CommRing R] (x : ℕ → R) : Sea_100.val x [] = 0 := rfl

@[simp] theorem derivation_complexity_bound_nil (l : ℕ) : Sea_100.derivation_complexity_bound l [] = [] := rfl

theorem aeval_aeval_mem_subring {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (S : Subalgebra R A) (x : ℕ → A)
    (hx : ∀ i, x i ∈ S) (p : Sea_100) : p.val x ∈ S := by
  have h := val_map_ring_hom (S.val : S →+* A) (fun i => ⟨x i, hx i⟩) p
  have e : (S.val : S →+* A) ∘ (fun i => (⟨x i, hx i⟩ : S)) = x := rfl
  rw [e] at h
  rw [← h]
  exact SetLike.coe_mem _

end Lists

variable (c : The_100) (N : ℕ) (T : List ℕ) (η : ℕ → ℂ)

theorem generator_bound_eq_zero_of_length {j : ℕ} (h : c.2.1.length ≤ j) : c.exists_geometric_bound_of_generators N T η j = 0 := by
  simp [The_100.exists_geometric_bound_of_generators, List.getElem?_eq_none h]

def exists_bounded_conjugate_fields : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range (c.exists_geometric_bound_of_generators N T η))

def exists_map_of_aeval_eq_zero_iff : exists_bounded_conjugate_fields c N T η →+* ℂ := (exists_bounded_conjugate_fields c N T η).val

theorem initial_term_embedding_injective : Function.Injective (exists_map_of_aeval_eq_zero_iff c N T η) := Subtype.val_injective

def scalar_tower_polynomial_comparison (j : ℕ) : exists_bounded_conjugate_fields c N T η := ⟨c.exists_geometric_bound_of_generators N T η j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩

@[simp] theorem polynomial_comparison_eval (j : ℕ) : exists_map_of_aeval_eq_zero_iff c N T η (scalar_tower_polynomial_comparison c N T η j) = c.exists_geometric_bound_of_generators N T η j := rfl

theorem embedding_comp_tower_generators : exists_map_of_aeval_eq_zero_iff c N T η ∘ scalar_tower_polynomial_comparison c N T η = c.exists_geometric_bound_of_generators N T η := rfl

def conjugate_field_witness (i : ℕ) : exists_bounded_conjugate_fields c N T η :=
  (c.2.2.2.2.1.getD i ([], [])).1.val (scalar_tower_polynomial_comparison c N T η) / (c.2.2.2.2.1.getD i ([], [])).2.val (scalar_tower_polynomial_comparison c N T η)

theorem term_eval_eq_gram_form (i : ℕ) : exists_map_of_aeval_eq_zero_iff c N T η (conjugate_field_witness c N T η i) = c.gram_form_eq_quadratic_of_sum N T η i := by
  rw [conjugate_field_witness, map_div₀, val_map_ring_hom, val_map_ring_hom, embedding_comp_tower_generators]
  rfl

theorem comparison_zero_of_length_le {j : ℕ} (h : c.2.1.length ≤ j) : scalar_tower_polynomial_comparison c N T η j = 0 :=
  Subtype.ext (generator_bound_eq_zero_of_length c N T η h)

theorem adjoin_parameter_range_eq_top : IntermediateField.adjoin ℚ (Set.range (scalar_tower_polynomial_comparison c N T η)) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem adjoin_tower_generators_eq_top {M : ℕ} (hM : M + 1 = c.2.1.length) :
    IntermediateField.adjoin ℚ (Set.range fun j : Fin (M + 1) => scalar_tower_polynomial_comparison c N T η j) = ⊤ := by
  rw [eq_top_iff, ← adjoin_parameter_range_eq_top c N T η, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  by_cases h : j < M + 1
  · exact IntermediateField.subset_adjoin _ _ ⟨⟨j, h⟩, rfl⟩
  · rw [comparison_zero_of_length_le c N T η (by omega)]
    exact zero_mem _

variable {c N T η} (wed_100 : c.theta_value_entry_nonvanishing N T η) (hT : ∀ i ∈ T, i < N)

include wed_100 in
theorem weight_pairing_bounds {i : ℕ} (hi : i < N) : η i ∈ exists_bounded_conjugate_fields c N T η := by
  rcases wed_100.2.2.2.2.1 i hi with h | ⟨j, -, h⟩
  · rw [h]
    exact zero_mem _
  · rw [h]
    exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩

def conjugate_field_at (l : Fin T.length) : exists_bounded_conjugate_fields c N T η := ⟨η (T.get l), weight_pairing_bounds wed_100 (hT _ (List.get_mem _ _))⟩

def is_term_binary_nat (l : ℕ) : exists_bounded_conjugate_fields c N T η := if h : l < T.length then conjugate_field_at wed_100 hT ⟨l, h⟩ else 0

theorem embedding_comp_parameters : exists_map_of_aeval_eq_zero_iff c N T η ∘ is_term_binary_nat wed_100 hT = exists_independent_subfamily_span_eq T η := by
  funext l
  unfold is_term_binary_nat
  by_cases h : l < T.length
  · simp only [Function.comp_apply, h, ↓reduceDIte, list_coordinate_of_lt _ _ h]
    rfl
  · simp only [Function.comp_apply, h, ↓reduceDIte, map_zero, zero_of_length_le _ _ (not_lt.1 h)]

theorem initial_term_spectral_condition (p : Sea_100) (a : exists_bounded_conjugate_fields c N T η) :
    exists_map_of_aeval_eq_zero_iff c N T η (p.val (bound_of_adjoint_spectral_condition a (is_term_binary_nat wed_100 hT))) = p.val (bound_of_adjoint_spectral_condition (exists_map_of_aeval_eq_zero_iff c N T η a) (exists_independent_subfamily_span_eq T η)) := by
  rw [val_map_ring_hom, compose_sequence_extension, embedding_comp_parameters]

theorem algebraic_independent_conjugate_field (hg : DifferentialCoordinateSystem T η) : AlgebraicIndependent ℚ (conjugate_field_at wed_100 hT) :=
  AlgebraicIndependent.of_comp (exists_bounded_conjugate_fields c N T η).val hg

theorem is_algebraic_tower_generator (hL : bombieri_lang_height_bound_2) (j : ℕ) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range (conjugate_field_at wed_100 hT))) (scalar_tower_polynomial_comparison c N T η j) := by
  by_cases hj : j < c.2.1.length
  · obtain ⟨-, hs0, hs1⟩ := wed_100.2.2.2.1 j hj
    refine is_algebraic_of_derivative_ne_zero hL _ (c.2.2.1.getD j []) _ (is_term_binary_nat wed_100 hT) (fun i => ?_) ?_ ?_
    · unfold is_term_binary_nat
      split_ifs
      · exact Algebra.subset_adjoin ⟨_, rfl⟩
      · exact zero_mem _
    · exact initial_term_embedding_injective c N T η ((initial_term_spectral_condition wed_100 hT _ _).trans (hs0.trans (map_zero _).symm))
    · intro h
      apply hs1
      rw [← polynomial_comparison_eval, ← initial_term_spectral_condition wed_100 hT, h, map_zero]
  · rw [comparison_zero_of_length_le c N T η (not_lt.1 hj)]
    exact isAlgebraic_zero

theorem is_algebraic_conjugate_extension (hL : bombieri_lang_height_bound_2) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (conjugate_field_at wed_100 hT))) (exists_bounded_conjugate_fields c N T η) := by
  let S := Algebra.adjoin ℚ (Set.range (conjugate_field_at wed_100 hT))
  let C : IntermediateField ℚ (exists_bounded_conjugate_fields c N T η) :=
    { (Subalgebra.algebraicClosure S (exists_bounded_conjugate_fields c N T η)).restrictScalars ℚ with
      inv_mem' := fun x hx => (IsAlgebraic.inv_iff (R := S)).2 hx }
  have h : ⊤ ≤ C := by
    rw [← adjoin_parameter_range_eq_top c N T η, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact is_algebraic_tower_generator wed_100 hT hL j
  exact ⟨fun x => h trivial⟩

theorem conjugate_family_transcendence_basis (hL : bombieri_lang_height_bound_2) (hg : DifferentialCoordinateSystem T η) : IsTranscendenceBasis ℚ (conjugate_field_at wed_100 hT) :=
  (algebraic_independent_conjugate_field wed_100 hT hg).isTranscendenceBasis_iff_isAlgebraic.2 (is_algebraic_conjugate_extension wed_100 hT hL)

end w_arith.SearchHeights_1.generator_valuation_comparison_condition
