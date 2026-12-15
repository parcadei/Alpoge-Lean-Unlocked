import P.ExistsGeometricBoundOfGenerators_M55803

noncomputable section

namespace w_arith.SearchHeights_1

open MvPolynomial V.SchemeSetting_1 V.EffectiveForm_1

namespace integral_valuation_implication

lemma val_map_ring_hom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : ℕ → R) (p : Sea_100) :
    φ (p.val x) = p.val (φ ∘ x) := by
  simp only [Sea_100.val, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  obtain ⟨b, l⟩ := m
  cases b <;> simp [map_list_prod, List.map_map]

lemma range_restriction_apply {R : Type} [Zero R] (n : ℕ) (y : ℕ → R) (j : ℕ) :
    exists_independent_subfamily_span_eq (List.range n) y j = if j < n then y j else 0 := by
  by_cases h : j < n <;> simp [exists_independent_subfamily_span_eq, List.getD_eq_getElem?_getD, h]

lemma list_coordinate_eq_if {R : Type} [Zero R] (T : List ℕ) (y : ℕ → R) (j : ℕ) :
    exists_independent_subfamily_span_eq T y j = if h : j < T.length then y (T.get ⟨j, h⟩) else 0 := by
  by_cases h : j < T.length <;> simp [exists_independent_subfamily_span_eq, List.getD_eq_getElem?_getD, h]

def map_pow_and_aeval_of_map_mul_right (N : ℕ) (U : Sea_100) : MvPolynomial (Fin N) ℤ := U.val fun j => if h : j < N then X ⟨j, h⟩ else 0

def ev (N : ℕ) (U : Sea_100) (η : ℕ → ℂ) : ℂ := U.val (exists_independent_subfamily_span_eq (List.range N) η)

lemma matrix_solution_eval {R : Type} [CommRing R] (n : ℕ) (w : Fin n → R) (U : Sea_100) :
    aeval w (map_pow_and_aeval_of_map_mul_right n U) = U.val fun j => if h : j < n then w ⟨j, h⟩ else 0 := by
  have := val_map_ring_hom (aeval w).toRingHom (fun j => if h : j < n then (X ⟨j, h⟩ : MvPolynomial (Fin n) ℤ) else 0) U
  refine this.trans (congrArg (fun y => Sea_100.val y U) (funext fun j => ?_))
  by_cases h : j < n <;> simp [h]

lemma polynomial_encoding_val (n : ℕ) (U : Sea_100) :
    rename Fin.val (map_pow_and_aeval_of_map_mul_right n U) = U.val (exists_independent_subfamily_span_eq (List.range n) (X : ℕ → MvPolynomial ℕ ℤ)) := by
  have := val_map_ring_hom (rename (R := ℤ) (Fin.val : Fin n → ℕ)).toRingHom
    (fun j => if h : j < n then (X ⟨j, h⟩ : MvPolynomial (Fin n) ℤ) else 0) U
  refine this.trans (congrArg (fun y => Sea_100.val y U) (funext fun j => ?_))
  by_cases h : j < n <;> simp [h, range_restriction_apply]

lemma eval_eq_quadratic_remainder (N : ℕ) (U : Sea_100) (η : ℕ → ℂ) : ev N U η = aeval (fun i : Fin N => η i) (map_pow_and_aeval_of_map_mul_right N U) := by
  rw [matrix_solution_eval]
  unfold ev
  congr 1
  funext j
  by_cases h : j < N <;> simp [h, range_restriction_apply]

lemma lift_preserves_vanishing {N : ℕ} {η x : ℕ → ℂ} (h : rooted_direction_relation N η x) (U : Sea_100) (hU : ev N U η = 0) : ev N U x = 0 := by
  rw [eval_eq_quadratic_remainder] at hU ⊢; exact h _ hU

lemma filtered_model_lift_trans {N : ℕ} {a b c : ℕ → ℂ} (h₁ : rooted_direction_relation N a b) (h₂ : rooted_direction_relation N b c) : rooted_direction_relation N a c :=
  fun f hf => h₂ f (h₁ f hf)

lemma map_aeval_of_commutes (σ : ℂ →+* ℂ) {N : ℕ} (w : Fin N → ℂ) (f : MvPolynomial (Fin N) ℤ) :
    σ (aeval w f) = aeval (σ ∘ w) f := by
  induction f using MvPolynomial.induction_on <;> simp_all

lemma filtered_model_lift_of_embedding {N : ℕ} {η x : ℕ → ℂ} (σ : ℂ →+* ℂ) (h : ∀ i < N, σ (η i) = x i) : rooted_direction_relation N x η := by
  intro f hf
  have h' : (σ ∘ fun i : Fin N => η i) = fun i : Fin N => x i := funext fun i => h i i.2
  rw [← h', ← map_aeval_of_commutes] at hf
  exact σ.injective (hf.trans (map_zero σ).symm)

lemma select_eq_of_eq_on_range {T : List ℕ} {N : ℕ} (hT : ∀ i ∈ T, i < N) {η η' : ℕ → ℂ} (h : ∀ i < N, η i = η' i) :
    exists_independent_subfamily_span_eq T η = exists_independent_subfamily_span_eq T η' := by
  funext l; unfold exists_independent_subfamily_span_eq; congr 1; exact List.map_congr_left fun i hi => h i (hT i hi)

lemma scheme_with_ideal_congr_1 (c : The_100) {N : ℕ} {T : List ℕ} (hT : ∀ i ∈ T, i < N) {η η' : ℕ → ℂ}
    (h : ∀ i < N, η i = η' i) (wed_100 : c.theta_value_entry_nonvanishing N T η) : c.theta_value_entry_nonvanishing N T η' := by
  have h1 := select_eq_of_eq_on_range hT h
  have h2 := select_eq_of_eq_on_range (T := List.range N) (fun i hi => List.mem_range.1 hi) h
  have hc : c.exists_geometric_bound_of_generators N T η = c.exists_geometric_bound_of_generators N T η' := by funext j; unfold The_100.exists_geometric_bound_of_generators; rw [h1, h2]
  have hs : c.finsum_over_fiber_eq_base_add_ite N T η = c.finsum_over_fiber_eq_base_add_ite N T η' := by funext l j; unfold The_100.finsum_over_fiber_eq_base_add_ite; rw [hc, h1]
  have hf : c.gram_form_eq_quadratic_of_sum N T η = c.gram_form_eq_quadratic_of_sum N T η' := by funext i; unfold The_100.gram_form_eq_quadratic_of_sum; rw [hc]
  have hm : c.row_100 N T η = c.row_100 N T η' := by funext b I; unfold The_100.row_100; rw [hs, hc]
  unfold The_100.theta_value_entry_nonvanishing at wed_100 ⊢
  rw [h1, hc, hf, hm] at wed_100
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7⟩ := wed_100
  exact ⟨a1, a2, a3, le_one_sub_inv_mul, fun i hi => by rw [← h i hi]; exact iterate_two_pow_le_ack i hi, iterate_ack_le_higher_ack, a7⟩

lemma normalized_gap_basis_map_1 (hD : ComputablePredicateRules) (hV : finite_place_uniformity_condition_1) (c : The_100) {N : ℕ} {T : List ℕ}
    (hT : ∀ i ∈ T, i < N) {η x : ℕ → ℂ} (σ : ℂ →+* ℂ) (h : ∀ i < N, σ (η i) = x i) (wed_100 : c.theta_value_entry_nonvanishing N T η) :
    c.theta_value_entry_nonvanishing N T x :=
  scheme_with_ideal_congr_1 c hT h (hD.map hV.1.1 ((N, T), c) η σ wed_100)

lemma ideal_pair_compatible_of_relation (hC : ComputablePredicateClosure) (hB : bombieri_lang_height_conjecture_1) {s : ℕ} {T : List ℕ} {x : ℕ → ℂ} (D : Sea_100)
    (hs : size D ≤ s) (h0 : D.val (exists_independent_subfamily_span_eq (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0)
    (hz : D.val (exists_independent_subfamily_span_eq T x) = 0) : ideal_pair_compatibility s T x := by
  refine ⟨map_pow_and_aeval_of_map_mul_right T.length D, fun hp => h0 ?_, (hB _ Unit _ _ _ 0).1 hs (hC.bounded D _ fun i => ?_), ?_⟩
  · rw [← polynomial_encoding_val, hp, map_zero]
  · by_cases h : i < T.length
    · exact Or.inr ⟨⟨i, h⟩, by simp [h]⟩
    · exact Or.inl (by simp [h])
  · rw [matrix_solution_eval]
    refine (congrArg (fun y => Sea_100.val y D) (funext fun j => ?_)).trans hz
    rw [list_coordinate_eq_if]

lemma exists_list_of_witnesses {α β : Type} (S : List α) (p : α → β → Prop) (h : ∀ a ∈ S, ∃ b, p a b) :
    ∃ B : List β, (∀ b ∈ B, ∃ a ∈ S, p a b) ∧ ∀ a ∈ S, ∃ b ∈ B, p a b := by
  induction S with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a S ih =>
    obtain ⟨b, hb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨B, h1, h2⟩ := ih fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    refine ⟨b :: B, fun b' hb' => ?_, fun a' ha' => ?_⟩
    · rcases List.mem_cons.1 hb' with rfl | hb'
      · exact ⟨a, List.mem_cons_self .., hb⟩
      · obtain ⟨a', ha', h'⟩ := h1 b' hb'
        exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩
    · rcases List.mem_cons.1 ha' with rfl | ha'
      · exact ⟨b, List.mem_cons_self .., hb⟩
      · obtain ⟨b', hb', h'⟩ := h2 a' ha'
        exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

end integral_valuation_implication

end w_arith.SearchHeights_1
