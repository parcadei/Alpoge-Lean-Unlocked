import P.JacobianEqLogDerivFirst_M88350

noncomputable section

namespace w_arith.SearchHeights_1

open MvPolynomial NumberField Module Height AbcStatement_1 V.SchemeSetting_1 V.EffectiveForm_1

namespace generator_valuation_comparison_condition

theorem val_174 (hL : bombieri_lang_height_bound_2) {R : Type} [CommRing R] (p : Sea_100) (z : ℕ → R) :
    p.val z = aeval z (Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) p) :=
  (hL p p).2.2.2.2.2.1 R z

theorem log_height_cons_one_le_1 {F : Type} [Field F] [NumberField F] {N M : ℕ} (y : Fin N → F)
    (y' : Fin (M + 1) → F) (h0 : y' 0 = 1) (h : ∀ k, y k = 0 ∨ ∃ j, y k = y' j) :
    logHeight (Fin.cons 1 y : Fin (N + 1) → F) ≤ logHeight y' := by
  have h1 : ∀ k, ∃ o : Fin (M + 1) ⊕ Fin 1, y k = Sum.elim y' (0 : Fin 1 → F) o := fun k =>
    (h k).elim (fun e => ⟨.inr 0, by simp [e]⟩) fun ⟨j, e⟩ => ⟨.inl j, by simp [e]⟩
  choose φ hφ using h1
  have e : (Fin.cons 1 y : Fin (N + 1) → F) =
      Sum.elim y' (0 : Fin 1 → F) ∘ (Fin.cons (Sum.inl 0) φ : Fin (N + 1) → Fin (M + 1) ⊕ Fin 1) := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp [h0]
    · simp [hφ]
  rw [e]
  exact (logHeight_comp_le _ _).trans (logHeight_sumElim_zero_eq y').le

end generator_valuation_comparison_condition

open generator_valuation_comparison_condition in
theorem valuation_comparison_holds : generator_valuation_comparison_condition := by
  intro hL hB hC h_le_8086 h_loc_16078
  refine ⟨theta_table_size, primrec_theta_table_size.to_comp, fun G hG N T c η x s hT hg wed_100 hbelow hs => ?_⟩
  have log_height_le_of_size_bound : theta_table_size (T, c) ≤ s := hs
  simp only [theta_table_size] at log_height_le_of_size_bound
  have hlen := coefficient_list_length_pos wed_100
  by_cases hD : c.1.val (exists_independent_subfamily_span_eq T x) = 0
  · exact Or.inl (ideal_pair_compatible_of_gap_vanishing hC hB wed_100 (by omega) hD)
  by_cases hR : ideal_pair_compatibility (G s + s) T x
  · exact Or.inl hR
  right
  obtain ⟨⟨δ, hδ⟩, -⟩ := h_loc_16078 (exists_bounded_conjugate_fields c N T η) T.length (conjugate_field_at wed_100 hT) (conjugate_family_transcendence_basis wed_100 hT hL hg)
  choose T' hT' using exists_monic_polynomial_and_interpolator wed_100 hT δ hg
  intro F _ _ i y hy
  let not_mem_of_residue_relations : ℕ → ℂ := bound_of_adjoint_spectral_condition (1 / c.1.val (exists_independent_subfamily_span_eq T η)) (exists_independent_subfamily_span_eq (List.range N) η)
  let irreducibility_scalar : ℕ → F := bound_of_adjoint_spectral_condition (1 / c.1.val (exists_independent_subfamily_span_eq T (combine_invariant_families y))) (combine_invariant_families y)
  have trace_bound_of_entry_bounds := aeval_inv_eq_of_specialization wed_100 hT hbelow hD i hy
  let y' : Fin ((exi_114 wed_100 δ).M + 1) → F := fun j => (c.2.1.getD j []).val irreducibility_scalar
  have h_loc_18213 : ∀ j, aeval not_mem_of_residue_relations (Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j [])) = c.exists_geometric_bound_of_generators N T η j := fun j =>
    (val_174 hL _ not_mem_of_residue_relations).symm
  have hy' : ∀ j : Fin ((exi_114 wed_100 δ).M + 1), aeval irreducibility_scalar (Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j [])) = y' j := fun j =>
    (val_174 hL _ irreducibility_scalar).symm
  have hX : ∀ k < N, aeval not_mem_of_residue_relations (X (k + 1) : MvPolynomial ℕ ℤ) = η k := fun k hk => by
    simp [not_mem_of_residue_relations, range_restriction_apply, hk]
  have h_loc_24831 : ∀ k (hk : k < N), aeval irreducibility_scalar (X (k + 1) : MvPolynomial ℕ ℤ) = y ⟨k, hk⟩ := fun k hk => by
    simp [irreducibility_scalar, combine_invariant_families, hk]
  have hQs : ∀ b : Fin ((exi_114 wed_100 δ).M + 1), size (c.2.2.1.getD b []) ≤ s := fun b =>
    (get_default_le_map_sum _ [] size rfl b).trans (by omega)
  have formHeight_1 : ∀ k : ℕ, size (c.2.2.2.2.1.getD k ([], [])).1 + size (c.2.2.2.2.1.getD k ([], [])).2 ≤
      (c.2.2.2.2.1.map fun u => size u.1 + size u.2).sum := fun k =>
    get_default_le_map_sum _ ([], []) (fun u => size u.1 + size u.2) rfl k
  have h_loc_24806 := hG s (exi_114 wed_100 δ) T' c.2.2.2.1 (fun k => conjugate_field_witness c N T η k)
    (by show c.2.1.length - 1 + 1 ≤ s; omega)
    (by convert algebraic_independent_conjugate_field wed_100 hT hg using 1; funext l; exact hT' l)
    (fun b => trace_coordinate_relation wed_100 hT δ T' hT' hL hC hB b (hQs b))
    (fun _ => bounded_of_variable_or_constant hB s)
    (by show c.2.2.2.1 + (T.length + 1) ≤ s; omega)
    (fun k => coordinate_quotient_of_size wed_100 hT δ hδ T' hT' hC hB hg k (by have := formHeight_1 k; omega)
      (by have := formHeight_1 k; omega))
    ⟨0, rfl⟩
    (fun k => regular_differential_coordinate wed_100 hT δ hδ hL h_le_8086 k.2)
    (by simpa [Fin.val_succ] using algebraic_independent_coordinate_ratios wed_100 hT hL hg)
    F y' ?_
  · rcases h_loc_24806 with hE | hH
    · refine absurd ?_ hR
      have hu : ∀ l, i ((y' ∘ T') l) = x (T.get l) := by
        intro l
        have hl : T.get l < N := hT _ (List.get_mem _ _)
        have e := trace_bound_of_entry_bounds (Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD (T' l) [])) (X (T.get l + 1))
          (by rw [h_loc_18213, hX _ hl]; exact congrArg Subtype.val (hT' l))
        rw [hy', h_loc_24831 _ hl] at e
        show i (y' (T' l)) = _
        rw [e, hy]
      obtain ⟨H, h_ne_zero_173, hb, h0⟩ := ideal_pair_compatible_of_exceptional i (y' ∘ T') hu hE
      exact ⟨H, h_ne_zero_173, effective_form_bound_mono hB (by omega) hb, h0⟩
    · have h0 : y' 0 = 1 := by
        have e := trace_bound_of_entry_bounds (Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD 0 [])) 1
          (by rw [h_loc_18213, map_one]; exact wed_100.2.1)
        rw [map_one] at e
        rw [← hy' 0]
        simp only [Fin.val_zero]
        exact e
      have hk : ∀ k, y k = 0 ∨ ∃ j, y k = y' j := by
        intro k
        rcases wed_100.2.2.2.2.1 k k.2 with h | ⟨j, hj, h⟩
        · left
          have e := trace_bound_of_entry_bounds (X (k + 1)) 0 (by rw [hX _ k.2, map_zero]; exact h)
          rw [map_zero, h_loc_24831 _ k.2] at e
          exact e
        · right
          have hj' : j < (exi_114 wed_100 δ).M + 1 := by show j < c.2.1.length - 1 + 1; omega
          refine ⟨⟨j, hj'⟩, ?_⟩
          have e := trace_bound_of_entry_bounds (X (k + 1)) (Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j []))
            (by rw [hX _ k.2, h_loc_18213]; exact h)
          rw [h_loc_24831 _ k.2] at e
          exact e.trans (hy' ⟨j, hj'⟩)
      have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
      have h3 := (div_le_iff₀ hd).1 hH
      calc logHeight (Fin.cons 1 y : Fin (N + 1) → F) ≤ logHeight y' := log_height_cons_one_le_1 y y' h0 hk
        _ ≤ G (s + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F := h3
        _ = _ := by push_cast; ring
  · intro f hf
    have h1 : aeval not_mem_of_residue_relations (aeval (fun j : Fin ((exi_114 wed_100 δ).M + 1) =>
        Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j [])) f) = 0 := by
      rw [aeval_aeval_int]
      simp only [h_loc_18213]
      have h4 := congrArg (exists_map_of_aeval_eq_zero_iff c N T η) hf
      rw [map_zero, map_polynomial_substitution] at h4
      exact h4
    have h2 := transfer wed_100 hT hbelow hD i hy _ h1
    rw [aeval_aeval_int] at h2
    convert h2 using 3
    funext j
    exact (hy' j).symm

end w_arith.SearchHeights_1

