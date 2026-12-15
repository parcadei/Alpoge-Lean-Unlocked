import P.CommonValuationCriteria_M26430
import P.FgAdjoinAndIsTranscendenceBasis_M44677
import P.ChartComparisonOfGradedGenerators_M15710

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteWeightEstimates

open Module
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν ν' : V → ℝ≥0}

theorem exists_scaled_basis_of_equal_span {n : ℕ}
    (ih : ∀ e f : Fin n → V, valued_family_condition b ν e → valued_family_condition b ν' f →
      Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e) →
      ∃ (E : Fin n → V) (C : Fin n → Ω), Submodule.span Ω (Set.range E) = Submodule.span Ω (Set.range e) ∧
        valued_family_condition b ν E ∧ valued_family_condition b ν' fun i => C i • E i)
    (e f : Fin (n + 1) → V) (g : Fin (n + 1) → Fin (n + 1) → Ω) (he : valued_family_condition b ν e) (hf : valued_family_condition b ν' f)
    (hfg : ∀ i, f i = ∑ j, g i j • e j) (hmax : ∀ i j, b (g i j) ≤ b (g 0 0)) (h0 : g 0 0 ≠ 0) :
    ∃ (E : Fin (n + 1) → V) (C : Fin (n + 1) → Ω),
      Submodule.span Ω (Set.range E) = Submodule.span Ω (Set.range e) ∧
        valued_family_condition b ν E ∧ valued_family_condition b ν' fun i => C i • E i := by
  have analytic_polynomial_condition_of_special_linear : 0 < b (g 0 0) := (Valuation.pos_iff b).mpr h0
  have hq : ∀ i j, b (g i j / g 0 0) ≤ 1 := fun i j => by
    rw [map_div₀]
    exact div_le_one_of_le₀ (hmax i j) analytic_polynomial_condition_of_special_linear.le
  have lie_bracket_eq_zero_of_ne : valued_family_condition b ν (Fin.cons (e 0) fun j : Fin n => e j.succ : Fin (n + 1) → V) := by
    have h1 : (Fin.cons (e 0) fun j : Fin n => e j.succ : Fin (n + 1) → V) = e := Fin.cons_self_tail e
    rwa [h1]
  have hf' : valued_family_condition b ν' (Fin.cons (f 0) fun j : Fin n => f j.succ : Fin (n + 1) → V) := by
    have h1 : (Fin.cons (f 0) fun j : Fin n => f j.succ : Fin (n + 1) → V) = f := Fin.cons_self_tail f
    rwa [h1]
  set u := e 0 + ∑ j : Fin n, (g 0 j.succ / g 0 0) • e j.succ with h_arg_6372
  have pol_110 := valued_family_condition.valued_family_cons_add_sum lie_bracket_eq_zero_of_ne (t := fun j : Fin n => g 0 j.succ / g 0 0) fun j => hq 0 j.succ
  have polynomial_relation_iff := valued_family_condition.valued_family_tail_add_smul hf' (t := fun i : Fin n => -(g i.succ 0 / g 0 0)) fun i => by
    rw [Valuation.map_neg]; exact hq i.succ 0
  set fs : Fin n → V := fun i => f i.succ + -(g i.succ 0 / g 0 0) • f 0 with h_arg_5440
  set eval_sum_smul_basis : Fin n → V := fun j => e j.succ with h_arg_4558
  have hu : g 0 0 • u = f 0 := by
    rw [hfg 0, Fin.sum_univ_succ, h_arg_6372, smul_add, Finset.smul_sum]
    simp only [smul_smul, mul_div_cancel₀ _ h0]
  have hmem : ∀ i, fs i ∈ Submodule.span Ω (Set.range eval_sum_smul_basis) := by
    intro i
    have hc : g i.succ 0 • e 0 + -(g i.succ 0 / g 0 0) • (g 0 0 • e 0) = 0 := by
      rw [smul_smul, ← add_smul, neg_mul, div_mul_cancel₀ _ h0, add_neg_cancel, zero_smul]
    have hsum : ∀ c : Fin n → Ω, ∑ j : Fin n, c j • e j.succ ∈ Submodule.span Ω (Set.range eval_sum_smul_basis) := fun c =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hx : fs i = (g i.succ 0 • e 0 + -(g i.succ 0 / g 0 0) • (g 0 0 • e 0)) +
        (∑ j : Fin n, g i.succ j.succ • e j.succ + -(g i.succ 0 / g 0 0) • ∑ j : Fin n, g 0 j.succ • e j.succ) := by
      rw [h_arg_5440]
      simp only
      rw [hfg, hfg, Fin.sum_univ_succ, Fin.sum_univ_succ, smul_add]
      abel
    rw [hx, hc, zero_add]
    exact Submodule.add_mem _ (hsum _) (Submodule.smul_mem _ _ (hsum _))
  have uniform_points_of_dehomogenization : valued_family_condition b ν eval_sum_smul_basis := valued_family_condition.chart_comparison_of_graded_generators lie_bracket_eq_zero_of_ne
  have pairing_sub_left : valued_family_condition b ν' fs := valued_family_condition.chart_comparison_of_graded_generators polynomial_relation_iff
  have hlo_136 : Submodule.span Ω (Set.range fs) = Submodule.span Ω (Set.range eval_sum_smul_basis) :=
    span_eq_of_independent_of_mem pairing_sub_left.integral_extension_map uniform_points_of_dehomogenization.integral_extension_map hmem
  obtain ⟨E', C', h_ne_zero_501, h_arg_4488, h_arg_1656⟩ := ih eval_sum_smul_basis fs uniform_points_of_dehomogenization pairing_sub_left hlo_136
  have h_loc_19788 : valued_family_condition b ν (Fin.cons u E' : Fin (n + 1) → V) := valued_family_condition.valued_family_cons pol_110 h_arg_4488 h_ne_zero_501
  have hCE : (fun i => (Fin.cons (g 0 0) C' : Fin (n + 1) → Ω) i • (Fin.cons u E' : Fin (n + 1) → V) i) =
      Fin.cons (f 0) fun i => C' i • E' i := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hu
    · simp
  refine ⟨Fin.cons u E', Fin.cons (g 0 0) C', ?_, h_loc_19788, ?_⟩
  · refine span_eq_of_independent_of_mem h_loc_19788.integral_extension_map he.integral_extension_map fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, rfl⟩))
    · simp only [Fin.cons_succ]
      have h1 : E' i ∈ Submodule.span Ω (Set.range eval_sum_smul_basis) := h_ne_zero_501 ▸ Submodule.subset_span ⟨i, rfl⟩
      exact Submodule.span_mono (Set.range_comp_subset_range Fin.succ e) h1
  · rw [hCE]
    refine valued_family_condition.valued_family_cons (x := fs) polynomial_relation_iff h_arg_1656 ?_
    refine span_eq_of_independent_of_mem h_arg_1656.integral_extension_map pairing_sub_left.integral_extension_map fun i => ?_
    rw [hlo_136, ← h_ne_zero_501]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem exists_common_number_field_extension (n : ℕ) :
    ∀ e f : Fin n → V, valued_family_condition b ν e → valued_family_condition b ν' f →
      Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e) →
      ∃ (E : Fin n → V) (C : Fin n → Ω), Submodule.span Ω (Set.range E) = Submodule.span Ω (Set.range e) ∧
        valued_family_condition b ν E ∧ valued_family_condition b ν' fun i => C i • E i := by
  induction n with
  | zero =>
    intro e f he hf _
    refine ⟨e, fun _ => 0, rfl, he, ?_⟩
    have h1 : (fun i : Fin 0 => (0 : Ω) • e i) = f := funext fun i => i.elim0
    rw [h1]
    exact hf
  | succ n ih =>
    intro e f he hf hs
    have hmem : ∀ i, f i ∈ Submodule.span Ω (Set.range e) := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
    choose g hg using fun i => valued_family_condition.mem_span_of_valuation_tests (f i) (hmem i)
    obtain ⟨⟨k, l⟩, -, exists_compatible_local_transform⟩ := Finset.exists_max_image Finset.univ
      (fun p : Fin (n + 1) × Fin (n + 1) => b (g p.1 p.2)) Finset.univ_nonempty
    have h0 : g k l ≠ 0 := by
      intro h
      have hz : ∀ j, g 0 j = 0 := fun j => (Valuation.zero_iff b).mp
        (le_antisymm ((exists_compatible_local_transform (0, j) (Finset.mem_univ _)).trans (by rw [h, Valuation.map_zero])) (by positivity))
      have h1 := hf.apply 0
      rw [hg 0] at h1
      simp only [hz, zero_smul, Finset.sum_const_zero] at h1
      rw [hf.map_zero_1] at h1
      exact zero_ne_one h1
    let σ := Equiv.swap (0 : Fin (n + 1)) k
    let τ := Equiv.swap (0 : Fin (n + 1)) l
    have hrange : Set.range (e ∘ τ) = Set.range e := τ.surjective.range_comp e
    obtain ⟨E, C, hE, h_loc_19788, h_loc_10714⟩ := exists_scaled_basis_of_equal_span ih (e ∘ τ) (f ∘ σ) (fun i j => g (σ i) (τ j))
      (valued_family_condition.power_series_condition_reindex he τ) (valued_family_condition.power_series_condition_reindex hf σ)
      (fun i => by
        simp only [Function.comp_apply]
        rw [hg (σ i)]
        exact (Equiv.sum_comp τ fun j => g (σ i) j • e j).symm)
      (fun i j => by
        simp only [σ, τ, Equiv.swap_apply_left]
        exact exists_compatible_local_transform (σ i, τ j) (Finset.mem_univ _))
      (by simpa [σ, τ] using h0)
    exact ⟨E, C, hE.trans (by rw [hrange]), h_loc_19788, h_loc_10714⟩

theorem drop_eq_sum_weights {r : ℕ} {W : Submodule Ω V} {E : Fin r → V} {C : Fin r → Ω} (h_arg_13197 : valued_family_determinant_formula)
    (hE : Submodule.span Ω (Set.range E) = W) (h_loc_19788 : valued_family_condition b ν E) (h_loc_10714 : valued_family_condition b ν' fun i => C i • E i) :
    drop ν ν' W = ∑ i, eta_100 (b (C i)) := by
  have : FiniteDimensional Ω W := PeriodPairCorrespondence.finite_dimensional_of_algebraic_subextension ⟨r, E, hE, h_loc_19788⟩
  have analytic_geometry : ∀ i, C i ≠ 0 := by
    intro i hi
    have h1 := h_loc_10714.apply i
    simp only [hi, zero_smul] at h1
    rw [h_loc_10714.map_zero_1] at h1
    exact zero_ne_one h1
  let τ := finCongr (PeriodPairCorrespondence.linear_independent_smul_generator h_loc_19788 hE)
  have hle_121 : Submodule.span Ω (Set.range (E ∘ τ)) = W := by
    rw [τ.surjective.range_comp E, hE]
  have hm : ∀ i, exists_valuation_adapted_coordinates W i ∈ Submodule.span Ω (Set.range (E ∘ τ)) := fun i => by
    rw [hle_121]; exact adapted_coordinate_mem W i
  choose G' hG using fun i => valued_family_condition.mem_span_of_valuation_tests (exists_valuation_adapted_coordinates W i) (hm i)
  let G : Matrix (Fin (finrank Ω W)) (Fin (finrank Ω W)) Ω := G'
  have hv1 : compact_chart_density_gluing Ω ν (exists_valuation_adapted_coordinates W) = b G.det := by
    rw [show exists_valuation_adapted_coordinates W = fun i => ∑ j, G i j • (E ∘ τ) j from funext hG]
    exact h_arg_13197 Ω V b ν _ (E ∘ τ) G (valued_family_condition.power_series_condition_reindex h_loc_19788 τ)
  let D : Matrix (Fin (finrank Ω W)) (Fin (finrank Ω W)) Ω := Matrix.diagonal fun j => (C (τ j))⁻¹
  have polynomial_span_condition_holds : compact_chart_density_gluing Ω ν' (exists_valuation_adapted_coordinates W) = b (G * D).det := by
    have h1 : exists_valuation_adapted_coordinates W = fun i => ∑ j, (G * D) i j • ((fun i => C i • E i) ∘ τ) j := by
      funext i
      rw [hG i]
      refine Finset.sum_congr rfl fun j _ => ?_
      show G' i j • E (τ j) = (G * Matrix.diagonal fun j => (C (τ j))⁻¹) i j • (C (τ j) • E (τ j))
      rw [smul_smul, Matrix.mul_diagonal, mul_assoc, inv_mul_cancel₀ (analytic_geometry _), mul_one]
    rw [h1]
    exact h_arg_13197 Ω V b ν' _ ((fun i => C i • E i) ∘ τ) (G * D) (valued_family_condition.power_series_condition_reindex h_loc_10714 τ)
  have hne_106 : G.det ≠ 0 := by
    intro h
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    refine hw0 (funext (Fintype.linearIndependent_iff.mp (adapted_coordinates_span W).1 w ?_))
    simp_rw [hG, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := congrFun hw j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hj
    rw [hj, zero_smul]
  have hbG : b G.det ≠ 0 := (Valuation.ne_zero_iff b).mpr hne_106
  have hP : ∀ j ∈ Finset.univ, b (C (τ j))⁻¹ ≠ 0 := fun j _ =>
    (Valuation.ne_zero_iff b).mpr (inv_ne_zero (analytic_geometry _))
  unfold drop
  rw [hv1, polynomial_span_condition_holds, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_prod, val_131 hbG
    (Finset.prod_ne_zero_iff.mpr hP), log_prod_1 _ _ hP]
  simp only [map_inv₀, val_102, Finset.sum_neg_distrib, sub_add_cancel_left, neg_neg]
  exact Equiv.sum_comp τ fun i => eta_100 (b (C i))

end FiniteWeightEstimates

open FiniteWeightEstimates in
theorem differentiability_continuity_condition_1 : invariant_pair_of_radial_contraction := by
  intro _ h_arg_13197 Ω V _ _ _ b ν ν' W hν hν'
  obtain ⟨r, e, uniform_points_of_dehomogenization, h_loc_2502⟩ := hν
  obtain ⟨r', f, pairing_sub_left, h_loc_14804⟩ := hν'
  obtain rfl : r' = r := (PeriodPairCorrespondence.linear_independent_smul_generator h_loc_14804 pairing_sub_left).symm.trans (PeriodPairCorrespondence.linear_independent_smul_generator h_loc_2502 uniform_points_of_dehomogenization)
  obtain ⟨E, C, hE, h_loc_19788, h_loc_10714⟩ := exists_common_number_field_extension r' e f h_loc_2502 h_loc_14804 (pairing_sub_left.trans uniform_points_of_dehomogenization.symm)
  exact ⟨r', E, C, hE.trans uniform_points_of_dehomogenization, h_loc_19788, h_loc_10714, drop_eq_sum_weights h_arg_13197 (hE.trans uniform_points_of_dehomogenization) h_loc_19788 h_loc_10714⟩

end w_arith.IntermediateFieldIndependence_2
