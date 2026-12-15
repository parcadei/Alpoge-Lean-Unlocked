import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

namespace bounded_of_reduction_and_atlas

open w_arith.V.SchemeSetting_1

variable {K : Type} [Field K]

theorem two_sided_phase_product_identity {n : ℕ} (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · rw [one_smul]; exact prod_mem fun i _ => h _ _
  · rw [Units.neg_smul, one_smul]; exact neg_mem (prod_mem fun i _ => h _ _)

theorem valuation_mul_lt_one_of_mem_2 (O : ValuationSubring K) {a r : K} (ha : O.valuation a < 1) (hr : r ∈ O) :
    O.valuation (a * r) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hr)) ha

variable [Algebra ℂ K]

theorem centered_valuation_transcendence_criterion (h_le_7493 : CenteredValuation) (h_arg_13308 : sum_derivation_expression_identity) (h_arg_9662 : valuation_parameter_condition) (h_loc_5310 : GradedCoefficientSystem)
    {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K)
    (hclosed : ∀ p', p = p' + 1 → derivation_source_expression_vanishes p') (trace_bound_of_entry_bounds : HasTrdeg_1 ℂ K (p + 1))
    (exh_100 : valuation_subring_derivation_condition (gram_form_eq_quadratic_of_sum ℂ c y)) (X : ProjectiveImageCriterion ℂ K) (O : ValuationSubring K)
    (hO : projective_image_valuation_subring_condition X O) (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K)
    (hD : derivation_coordinate_condition D z) (h_mem_1253 : ∀ l, z l ∈ O) (derivation_mem_2 : ∀ a, ∀ w ∈ O, D a w ∈ O)
    (hT : (∀ i, O.valuation (z i) = 1) → (∀ a, c a ∈ O) ∧ ∀ a j, y a j ∈ O) :
    exists_common_source_indices D c y ∈ O ∧ ∀ l, derivation_array_expression D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i ∈ O := by
  classical
  obtain ⟨hconst, π, hπ⟩ := h_le_7493 ℂ K X O hO
  by_cases szp_100 : ∀ i, O.valuation (z i) = 1
  · obtain ⟨hc, hy⟩ := hT szp_100
    have hcons : ∀ r : K, r ∈ O → ∀ a, row_100 D (Fin.cons r (y a)) ∈ O := by
      intro r hr a
      unfold row_100
      refine two_sided_phase_product_identity O _ fun k j => ?_
      rw [Matrix.of_apply]
      refine derivation_mem_2 k _ ?_
      exact Fin.cases (by simpa using hr) (fun j => by simpa using hy a j) j
    refine ⟨?_, fun l => mul_mem ?_ (prod_mem fun i _ => h_mem_1253 i)⟩
    · unfold exists_common_source_indices; exact sum_mem fun a _ => hcons _ (hc a) a
    · unfold derivation_array_expression; exact sum_mem fun a _ => mul_mem (hc a) (hcons _ (h_mem_1253 l) a)
  push Not at szp_100
  obtain ⟨i, hi⟩ := szp_100
  have hilt : O.valuation (z i) < 1 :=
    lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (h_mem_1253 i)) hi
  have h_loc_20039 : D i (z i) = 1 := by simpa using hD.1 i i
  have uniformizer_ne_zero_1 : π ≠ 0 := hπ.1.1
  have uniformizer_mem_1 : π ∈ O := (O.valuation_le_one_iff _).mp ((hπ.1.2 π).mpr le_rfl).le
  have h_lt_814 : O.valuation π < 1 := (hπ.1.2 π).mpr le_rfl
  have heq : O.valuation (z i) = O.valuation π := by
    refine le_antisymm ((hπ.1.2 _).mp hilt) (not_lt.mp fun hlt => ?_)
    have hvw : O.valuation (z i / π) < 1 := by
      rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr uniformizer_ne_zero_1))]
      exact hlt
    have h_loc_8144 : z i / π ∈ O := (O.valuation_le_one_iff _).mp hvw.le
    have hzi : z i = π * (z i / π) := by rw [mul_div_cancel₀ _ uniformizer_ne_zero_1]
    have h_lt_299 : O.valuation (D i (z i)) < 1 := by
      rw [hzi, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact Valuation.map_add_lt _ (valuation_mul_lt_one_of_mem_2 O h_lt_814 (derivation_mem_2 i _ h_loc_8144))
        (valuation_mul_lt_one_of_mem_2 O hvw (derivation_mem_2 i _ uniformizer_mem_1))
    rw [h_loc_20039, map_one] at h_lt_299
    exact lt_irrefl _ h_lt_299
  have hdisc : uniformizer_condition O (z i) := by
    refine ⟨⟨fun h0 => by simp [h0] at h_loc_20039, fun a => ?_⟩, fun a ha => ?_⟩
    · rw [heq]; exact hπ.1.2 a
    · rw [heq]; exact hπ.2 a ha
  obtain ⟨hfi, hfl⟩ := h_arg_9662 ℂ K p t O D z c y i hD derivation_mem_2 hdisc (exh_100 O hconst)
  have height_bound_prod : ∀ l, derivation_array_expression D c y (z l) * ∏ k ∈ Finset.univ.erase l, z k ∈ O := by
    intro l
    by_cases hl : l = i
    · subst hl; exact mul_mem hfi (prod_mem fun k _ => h_mem_1253 k)
    · rw [← Finset.mul_prod_erase (Finset.univ.erase l) z
        (Finset.mem_erase.mpr ⟨Ne.symm hl, Finset.mem_univ _⟩), ← mul_assoc,
        mul_comm (derivation_array_expression D c y (z l)) (z i)]
      exact mul_mem (hfl l) (prod_mem fun k _ => h_mem_1253 k)
  refine ⟨?_, height_bound_prod⟩
  obtain _ | p' := p
  · rw [← h_arg_13308 ℂ K 0 t D z c y hD]
    refine sum_mem fun l _ => derivation_mem_2 l _ ?_
    rw [Subsingleton.elim (α := Fin 1) l i]; exact hfi
  · exact h_loc_5310 K X p' t O D z c y i (hclosed p' rfl) trace_bound_of_entry_bounds hO hD h_mem_1253 derivation_mem_2 hdisc.1 exh_100

end bounded_of_reduction_and_atlas

theorem bounded_of_reduction_and_atlas : ideal_height_condition_10 := by
  intro h_loc_20617 h_le_7493 h_arg_12659 h_loc_6143 h_arg_13308 h_arg_9662 h_loc_5310 K _ _ p t c y hclosed orbit_height trace_bound_of_entry_bounds exh_100
  classical
  obtain ⟨X, hX, hXm⟩ := h_loc_20617 ℂ K (p + 1)
    (Finset.univ.image c ∪ Finset.univ.image fun definable_formula_forall_of_reindex : Fin t × Fin p => y definable_formula_forall_of_reindex.1 definable_formula_forall_of_reindex.2) orbit_height trace_bound_of_entry_bounds
  refine ⟨X, hX, fun b q hq => ?_⟩
  obtain ⟨z, hz, h_lt_573, hT⟩ := hXm b q hq
  obtain ⟨D, hD, h_loc_6066⟩ := (h_loc_6143 ℂ K (p + 1) z).2 X b q trace_bound_of_entry_bounds h_lt_573
  have key : ∀ (O : ValuationSubring K) (r : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)), O ≠ ⊤ → r ≤ q →
      (O : Set K) = X.localRing_1 b r →
      exists_common_source_indices D c y ∈ O ∧ ∀ l, derivation_array_expression D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i ∈ O := by
    intro O r hO hr h_loc_14139
    have hsub : X.localRing_1 b q ⊆ O := by rw [h_loc_14139]; exact local_ring_antitone_1 hr
    refine bounded_of_reduction_and_atlas.centered_valuation_transcendence_criterion h_le_7493 h_arg_13308 h_arg_9662 h_loc_5310 c y hclosed trace_bound_of_entry_bounds exh_100 X O
      ⟨hO, b, r, h_loc_14139⟩ D z hD (fun l => hsub (hz l)) (fun a w hw => ?_) (fun h => ?_)
    · have hw' : w ∈ (O : Set K) := hw
      rw [h_loc_14139] at hw'
      have h2 := h_loc_6066 r hr a w hw'
      rw [← h_loc_14139] at h2
      exact h2
    · have h2 := hT O hsub h
      refine ⟨fun a => h2 _ (by simp), fun a j => h2 _ (Finset.mem_union_right _ ?_)⟩
      exact Finset.mem_image.mpr ⟨(a, j), Finset.mem_univ _, rfl⟩
  refine ⟨z, D, hD, fun l => ⟨hz l, h_loc_6066 q le_rfl l⟩, ?_, fun l => ?_⟩
  · exact h_arg_12659 ℂ K X (p + 1) b q _ trace_bound_of_entry_bounds hX fun O r hO hr h_loc_14139 => (key O r hO hr h_loc_14139).1
  · exact h_arg_12659 ℂ K X (p + 1) b q _ trace_bound_of_entry_bounds hX fun O r hO hr h_loc_14139 => (key O r hO hr h_loc_14139).2 l

end w_arith.uniform_bombieri_lang
