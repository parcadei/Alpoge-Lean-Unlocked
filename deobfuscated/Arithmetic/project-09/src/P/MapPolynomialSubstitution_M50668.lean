import P.EffectiveFormBoundMono_M06625

noncomputable section

namespace w_arith.SearchHeights_1.generator_valuation_comparison_condition

open MvPolynomial V.SchemeSetting_1 V.EffectiveForm_1 Height

theorem map_polynomial_substitution {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (w : σ → R)
    (P : MvPolynomial σ ℤ) : f (aeval w P) = aeval (f ∘ w) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

def search_procedure_polynomial_1 (T : List ℕ) (D : Sea_100) : MvPolynomial ℕ ℤ := D.val (exists_independent_subfamily_span_eq T X)

theorem aeval_selected_polynomial {E : Type} [CommRing E] (T : List ℕ) (D : Sea_100) (w : ℕ → E) :
    aeval w (search_procedure_polynomial_1 T D) = D.val (exists_independent_subfamily_span_eq T w) := by
  have hX : ((aeval w : MvPolynomial ℕ ℤ →ₐ[ℤ] E) : MvPolynomial ℕ ℤ →+* E) ∘ X = w :=
    funext fun i => aeval_X w i
  have h := val_map_ring_hom ((aeval w : MvPolynomial ℕ ℤ →ₐ[ℤ] E) : MvPolynomial ℕ ℤ →+* E) (exists_independent_subfamily_span_eq T X) D
  rw [independent_subfamily_map_invariant _ (map_zero _), hX] at h
  exact h

def combine_invariant_families {F : Type} [Zero F] {N : ℕ} (y : Fin N → F) (l : ℕ) : F := if h : l < N then y ⟨l, h⟩ else 0

theorem combine_invariant_families_range {F : Type} [Zero F] {N : ℕ} (y : Fin N → F) : exists_independent_subfamily_span_eq (List.range N) (combine_invariant_families y) = combine_invariant_families y := by
  funext l
  rw [range_restriction_apply]
  split_ifs with h
  · rfl
  · simp [combine_invariant_families, h]

variable {c : The_100} {N : ℕ} {T : List ℕ} {η x : ℕ → ℂ}

theorem comp_combined_family_eq_select {F : Type} [Field F] (i : F →+* ℂ) {y : Fin N → F} (hy : ∀ j, i (y j) = x j) :
    i ∘ combine_invariant_families y = exists_independent_subfamily_span_eq (List.range N) x := by
  funext l
  rw [Function.comp_apply, range_restriction_apply, combine_invariant_families]
  split_ifs with h
  · exact hy _
  · exact map_zero i

theorem ideal_pair_compatible_of_exceptional {e : ℕ} {F : Type} [Field F] (i : F →+* ℂ) (u : Fin T.length → F)
    (hu : ∀ l, i (u l) = x (T.get l)) (h : Exceptional_1 e u) : ideal_pair_compatibility e T x := by
  obtain ⟨H, hH, hb, h0⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have h1 := congrArg i h0
  rw [map_polynomial_substitution, map_zero] at h1
  rw [← h1]
  congr 2
  funext l
  exact (hu l).symm

theorem ideal_pair_compatible_of_gap_vanishing (hC : ComputablePredicateClosure) (hB : bombieri_lang_height_conjecture_1) (wed_100 : c.theta_value_entry_nonvanishing N T η) {e : ℕ}
    (he : size c.1 ≤ e) (hD : c.1.val (exists_independent_subfamily_span_eq T x) = 0) : ideal_pair_compatibility e T x := by
  let v : ℕ → MvPolynomial (Fin T.length) ℤ := fun k => if h : k < T.length then X ⟨k, h⟩ else 0
  have hv' : ∀ w : ℕ → ℂ, c.1.val (exists_independent_subfamily_span_eq T w) = aeval (fun l => w (T.get l)) (c.1.val v) := by
    intro w
    rw [← AlgHom.coe_toRingHom, val_map_ring_hom]
    congr 1
    funext k
    by_cases h : k < T.length
    · simp [v, h, list_coordinate_of_lt _ _ h]
    · simp [v, h, zero_of_length_le _ _ (not_lt.1 h)]
  refine ⟨c.1.val v, fun h0 => wed_100.1 ?_, effective_form_bound_mono hB he (hC.bounded c.1 v fun k => ?_), ?_⟩
  · rw [hv' η, h0, map_zero]
  · by_cases h : k < T.length
    · exact Or.inr ⟨⟨k, h⟩, by simp [v, h]⟩
    · exact Or.inl (by simp [v, h])
  · rw [← hv' x]
    exact hD

variable (wed_100 : c.theta_value_entry_nonvanishing N T η) (hT : ∀ i ∈ T, i < N) (hbelow : rooted_direction_relation N η x)
  (hD : c.1.val (exists_independent_subfamily_span_eq T x) ≠ 0) {F : Type} [Field F] (i : F →+* ℂ) {y : Fin N → F} (hy : ∀ j, i (y j) = x j)

include wed_100 hT hbelow hD hy in
theorem transfer (Φ : MvPolynomial ℕ ℤ)
    (h : aeval (bound_of_adjoint_spectral_condition (1 / c.1.val (exists_independent_subfamily_span_eq T η)) (exists_independent_subfamily_span_eq (List.range N) η)) Φ = 0) :
    aeval (bound_of_adjoint_spectral_condition (1 / c.1.val (exists_independent_subfamily_span_eq T (combine_invariant_families y))) (combine_invariant_families y)) Φ = 0 := by
  obtain ⟨k, Ψ, hΨ⟩ := exists_aeval_clear_denominators (search_procedure_polynomial_1 T c.1) Φ
  have hη : aeval (exists_independent_subfamily_span_eq (List.range N) η) (search_procedure_polynomial_1 T c.1) = c.1.val (exists_independent_subfamily_span_eq T η) := by
    rw [aeval_selected_polynomial, select_range_select hT]
  have h1 := hΨ ℂ (exists_independent_subfamily_span_eq (List.range N) η) (by rw [hη]; exact wed_100.1)
  rw [hη, ← one_div, h, zero_mul] at h1
  let h_loc_7724 : MvPolynomial (Fin N) ℤ := aeval (fun l => if h : l < N then X ⟨l, h⟩ else 0) Ψ
  have h_loc_20096 : ∀ w : ℕ → ℂ, aeval (fun j : Fin N => w j) h_loc_7724 = aeval (exists_independent_subfamily_span_eq (List.range N) w) Ψ := by
    intro w
    rw [aeval_aeval_int]
    congr 2
    funext l
    rw [range_restriction_apply]
    split_ifs <;> simp
  have h2 : aeval (exists_independent_subfamily_span_eq (List.range N) x) Ψ = 0 := by
    rw [← h_loc_20096]
    exact hbelow h_loc_7724 (by rw [h_loc_20096]; exact h1.symm)
  have hd : c.1.val (exists_independent_subfamily_span_eq T (combine_invariant_families y)) ≠ 0 := by
    intro e
    apply hD
    have h5 := congrArg i e
    rw [map_zero, val_map_ring_hom, independent_subfamily_map_invariant _ (map_zero _), comp_combined_family_eq_select i hy, select_range_select hT] at h5
    exact h5
  have h3 : aeval (combine_invariant_families y) Ψ = 0 := by
    apply i.injective
    rw [map_polynomial_substitution, comp_combined_family_eq_select i hy, h2, map_zero]
  have h_loc_10630 : aeval (combine_invariant_families y) (search_procedure_polynomial_1 T c.1) = c.1.val (exists_independent_subfamily_span_eq T (combine_invariant_families y)) := aeval_selected_polynomial _ _ _
  have h4 := hΨ F (combine_invariant_families y) (by rw [h_loc_10630]; exact hd)
  rw [h_loc_10630, h3, ← one_div] at h4
  exact (mul_eq_zero.1 h4).resolve_right (pow_ne_zero _ hd)

include wed_100 hT hbelow hD hy in
theorem aeval_inv_eq_of_specialization (Φ₁ Φ₂ : MvPolynomial ℕ ℤ)
    (h : aeval (bound_of_adjoint_spectral_condition (1 / c.1.val (exists_independent_subfamily_span_eq T η)) (exists_independent_subfamily_span_eq (List.range N) η)) Φ₁ =
      aeval (bound_of_adjoint_spectral_condition (1 / c.1.val (exists_independent_subfamily_span_eq T η)) (exists_independent_subfamily_span_eq (List.range N) η)) Φ₂) :
    aeval (bound_of_adjoint_spectral_condition (1 / c.1.val (exists_independent_subfamily_span_eq T (combine_invariant_families y))) (combine_invariant_families y)) Φ₁ = aeval (bound_of_adjoint_spectral_condition (1 / c.1.val (exists_independent_subfamily_span_eq T (combine_invariant_families y))) (combine_invariant_families y)) Φ₂ := by
  have := transfer wed_100 hT hbelow hD i hy (Φ₁ - Φ₂) (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at this

end w_arith.SearchHeights_1.generator_valuation_comparison_condition
