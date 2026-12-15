import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

section h_arg_14249

open scoped ENNReal

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem valuation_lt_one_of_ideal_mem {R : Set K} (O : ValuationSubring K)
    (hR : R ⊆ (O : Set K)) {ι : Type} [Fintype ι] {z : ι → K} (hz : ∀ l, O.valuation (z l) < 1)
    {w : K} (hw : w ∈ is_unit_of_specialized_block_matrix R z) : O.valuation w < 1 := by
  obtain ⟨c, hc, rfl⟩ := hw
  refine Valuation.map_sum_lt _ one_ne_zero fun l _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hR (hc l)))).trans_lt (hz l)

theorem chart_parameter_valuation_bound {X : ProjectiveImageCriterion L K} (Δ : GradedEquationFamily X) {n : ℕ}
    {b : Fin (X.M + 1)} {q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)} {z : Fin n → K}
    {ι : Fin Δ.count → Option (Fin n)} (hA : ChartParameterSystem Δ b q z ι) (O : ValuationSubring K)
    (hO : X.localRing_1 b q ⊆ (O : Set K)) (j : Fin Δ.count)
    (hj : ∃ b', (∀ i, X.x i / X.x b' ∈ O) ∧ ∀ l, O.valuation (exists_local_hypersurface_presentation Δ b' j l) < 1) :
    ∃ i, ι j = some i ∧ O.valuation (z i) < 1 := by
  obtain ⟨b', -, hb'⟩ := hj
  have heq : ∀ l, O.valuation (exists_local_hypersurface_presentation Δ b j l) < 1 := by
    intro l
    have hr : X.x b' / X.x b ∈ O := hO (mem_local_ring_of_mem_ring q (coordinate_ratio_mem_field X b b'))
    have h : exists_local_hypersurface_presentation Δ b j l = exists_local_hypersurface_presentation Δ b' j l * (X.x b' / X.x b) ^ Δ.deg j := by
      have analytic_polynomial_condition_of_special_linear := X.x_ne b
      have h_loc_513 := X.x_ne b'
      unfold exists_local_hypersurface_presentation
      rw [div_pow, div_mul_div_comm, mul_comm (X.x b' ^ _) (X.x b ^ _),
        mul_div_mul_right _ _ (pow_ne_zero _ h_loc_513)]
    rw [h, map_mul]
    refine (mul_le_of_le_one_right' ?_).trans_lt (hb' l)
    rw [map_pow]
    exact pow_le_one' ((O.valuation_le_one_iff _).2 hr) _
  have key : ∀ w, w ∈ is_unit_of_specialized_block_matrix (X.localRing_1 b q) ![(ι j).elim 1 z] → O.valuation w < 1 :=
    fun w hw => valuation_lt_one_of_ideal_mem O hO heq (by rw [hA.ideal j]; exact hw)
  cases hi : ι j with
  | none =>
    have h1 := key 1 (by rw [hi]; simpa using coordinate_mem_local_span q ![(1 : K)] 0)
    simp at h1
  | some i =>
    exact ⟨i, rfl, key (z i) (by rw [hi]; simpa using coordinate_mem_local_span q ![z i] 0)⟩

theorem valuation_condition_of_parameter {n : ℕ} {z : Fin n → K}
    {D : Fin n → Derivation L K K} (hd : derivation_coordinate_condition D z) (O : ValuationSubring K)
    (derivation_mem_2 : ∀ a, ∀ w ∈ O, D a w ∈ O) {π : K} (hπ : valuation_subring_set_parameter_condition O π) (i : Fin n)
    (hz : O.valuation (z i) < 1) : valuation_subring_set_parameter_condition O (z i) := by
  have hD1 : D i (z i) = 1 := by rw [hd.1]; simp
  have h_loc_8439 : z i ≠ 0 := by
    rintro h
    rw [h, map_zero] at hD1
    exact zero_ne_one hD1
  have hle : O.valuation (z i) ≤ O.valuation π := (hπ.2 _).1 hz
  have heq : O.valuation (z i) = O.valuation π := by
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    have uniformizer_ne_zero_1 := hπ.1
    obtain ⟨h, h_loc_9044⟩ : ∃ h, z i = π * h := ⟨z i / π, by field_simp⟩
    have hh : O.valuation h < 1 := by
      refine lt_of_not_ge fun hc => ?_
      have : O.valuation π ≤ O.valuation (z i) := by
        rw [h_loc_9044, map_mul]
        exact le_mul_of_one_le_right' hc
      exact absurd hlt (not_lt.2 this)
    have h_loc_6046 := hπ.valuation_comparison_of_uniformizer
    have hmem : ∀ w, O.valuation w < 1 → w ∈ O := fun w hw => (O.valuation_le_one_iff _).1 hw.le
    have hsum : O.valuation (π • D i h + h • D i π) < 1 := by
      refine O.valuation.map_add_lt ?_ ?_
      · rw [smul_eq_mul, map_mul]
        exact (mul_le_of_le_one_right'
          ((O.valuation_le_one_iff _).2 (derivation_mem_2 i h (hmem h hh)))).trans_lt h_loc_6046
      · rw [smul_eq_mul, map_mul]
        exact (mul_le_of_le_one_right'
          ((O.valuation_le_one_iff _).2 (derivation_mem_2 i π (hmem π h_loc_6046)))).trans_lt hh
    rw [← Derivation.leibniz, ← h_loc_9044, hD1, map_one] at hsum
    exact lt_irrefl _ hsum
  exact ⟨h_loc_8439, fun a => by rw [heq]; exact hπ.2 a⟩

theorem exists_attaining_conditional_sup {ι : Type} [Finite ι] (C : ι → Prop) (f : ι → ℝ≥0∞)
    (h : 1 < ⨆ (j) (_ : C j), f j) : ∃ j, C j ∧ f j = ⨆ (j) (_ : C j), f j := by
  obtain ⟨eventually_eq_of_equal_invariants, -⟩ := lt_iSup_iff.1 h
  have : Nonempty ι := ⟨eventually_eq_of_equal_invariants⟩
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => ⨆ (_ : C j), f j)
  by_cases hc : C j
  · exact ⟨j, hc, by rw [← hj, iSup_pos hc]⟩
  · rw [← hj, iSup_neg hc] at h
    exact absurd h not_lt_bot

end h_arg_14249

theorem prime_valuation_field_condition : number_field_tower_condition_2 := by
  intro hD L K _ _ _ _ X Δ n b q z ι D O hA hd hO hsub derivation_mem_2
  obtain ⟨-, π, hπ, -⟩ := hD L K X O hO
  unfold w_arith.ValuedFieldExtensions_1.valuation_subring_weight
  by_cases h1 : (⨆ (j) (_ : ∃ b, (∀ i, X.x i / X.x b ∈ O) ∧
      ∀ l, O.valuation (exists_local_hypersurface_presentation Δ b j l) < 1), (Δ.level : ENNReal) / Δ.weight j) ≤ 1
  · exact Or.inl (sup_eq_left.2 h1)
  obtain ⟨j, hC, h_loc_7991⟩ := exists_attaining_conditional_sup _ _ (not_le.1 h1)
  obtain ⟨i, hi, hzi⟩ := chart_parameter_valuation_bound Δ hA O hsub j hC
  exact Or.inr ⟨j, i, hi, valuation_condition_of_parameter hd O derivation_mem_2 hπ i hzi,
    by rw [sup_eq_right.2 (not_le.1 h1).le, h_loc_7991]⟩

end w_arith.ValuedFieldExtensions_1
