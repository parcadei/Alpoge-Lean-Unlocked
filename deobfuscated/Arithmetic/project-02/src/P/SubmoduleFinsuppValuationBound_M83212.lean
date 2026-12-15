import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem submodule_finsupp_valuation_bound : integral_coefficient_condition_4 := by
  intro cl hK h_loc_4955 k F _ _ _ _ X b i hg
  have h_lt_599 : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry k F := by exact_mod_cast hg
  have : FiniteDimensional k (X.R b 0) := cl.field_algebra_condition_18 k F _
  have : Module.Free k (X.R b 0) := Module.Free.of_divisionRing _ _
  let rational_matrix_bound_of_similitude := Module.finBasis k (X.R b 0)
  let M0 : Submodule F (F ⊗[k] F) := Submodule.span F (Set.range fun m => (1 : F) ⊗ₜ[k] (rational_matrix_bound_of_similitude m : F))
  have first_period_eq : FiniteDimensional F M0 := FiniteDimensional.span_of_finite F (Set.finite_range _)
  have h_loc_20534 : ∀ q ∈ X.R b 0, (1 : F) ⊗ₜ[k] q ∈ M0 := by
    intro q hq
    have hq' : (⟨q, hq⟩ : X.R b 0) ∈ Submodule.span k (Set.range rational_matrix_bound_of_similitude) := by
      rw [rational_matrix_bound_of_similitude.span_eq]
      exact Submodule.mem_top
    have hlo_136 := Submodule.mem_map_of_mem (f := (TensorProduct.mk k F F 1).comp (X.R b 0).subtype) hq'
    rw [Submodule.map_span, ← Set.range_comp] at hlo_136
    exact Submodule.span_le_restrictScalars k F _ hlo_136
  set W : Submodule k (F ⊗[k] F) := box ⊤ (X.R b 0) ⊓ exists_computable_phase_bound X.D i with hW
  have analytic_condition_9 : ∀ e ∈ W, e ∈ M0 := by
    intro e he
    refine box_induction (p := fun e => e ∈ M0) (fun u _ q hq => ?_) (fun s t hs ht => M0.add_mem hs ht) he.1
    have : u ⊗ₜ[k] q = u • ((1 : F) ⊗ₜ[k] q) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact M0.smul_mem u (h_loc_20534 q hq)
  let N : Submodule F (F ⊗[k] F) := Submodule.span F (W : Set (F ⊗[k] F))
  have hNM : N ≤ M0 := Submodule.span_le.2 analytic_condition_9
  have : FiniteDimensional F N := Submodule.finiteDimensional_of_le hNM
  have : Module.Free F N := Module.Free.of_divisionRing _ _
  have compatible_submonoid : ∀ x ∈ N, x ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact W.zero_mem
    | add x y _ _ hx hy => exact W.add_mem hx hy
    | smul f x _ hx => exact ⟨smul_mem_box_left (fun g _ => Submodule.mem_top) hx.1, smul_mem_phase_bound f hx.2⟩
  let bN := Module.finBasis F N
  choose r u q hui h_mem_1918 h_loc_11646 h_monic_15 hsum using fun j => h_loc_4955 k F F ⊤ (X.R b 0) (bN j : F ⊗[k] F) (compatible_submonoid _ (bN j).2).1
  let inverse_matrix_relations : CartierDivisor k F := ∑ x : (Σ j, Fin (r j)), Finsupp.mapRange (fun z : ℤ => |z|) abs_zero (hol_100 k (u x.1 x.2))
  have h_loc_1940 : ∀ (x : Σ j, Fin (r j)) Q, |hol_100 k (u x.1 x.2) Q| ≤ inverse_matrix_relations Q := by
    intro x Q
    have hQ : inverse_matrix_relations Q = ∑ y : (Σ j, Fin (r j)), |hol_100 k (u y.1 y.2) Q| := by
      simp only [inverse_matrix_relations, Finsupp.finset_sum_apply, Finsupp.mapRange_apply]
    rw [hQ]
    exact Finset.single_le_sum (f := fun y : (Σ j, Fin (r j)) => |hol_100 k (u y.1 y.2) Q|)
      (fun y _ => abs_nonneg _) (Finset.mem_univ x)
  have h_loc_24553 : ∀ x : (Σ j, Fin (r j)), u x.1 x.2 ∈ galois_double_theta_translate k inverse_matrix_relations := by
    intro x
    rw [cl.algebraic_extension_condition_1]
    intro Q
    by_cases h0 : u x.1 x.2 = 0
    · rw [h0]
      exact Q.local_contribution_bound_zero _
    · refine Or.inr ?_
      have h1 := h_loc_1940 x Q
      rw [holomorphic_order_eq_valuation_exponent cl.algebraic_relation h0] at h1
      linarith [neg_abs_le (Q.valuation_pow_degree_le_of_total_degree_le (u x.1 x.2))]
  refine ⟨max 0 (inverse_matrix_relations.finrank_adjoin_le_card_of_galois_labels + prime_matrix_condition_of_siegel_geometry k F), fun a ha e he => ?_⟩
  have ha0 : 0 ≤ a := le_trans (le_max_left _ _) ha
  have harnack_imaginary_part : inverse_matrix_relations.finrank_adjoin_le_card_of_galois_labels + prime_matrix_condition_of_siegel_geometry k F ≤ a := le_trans (le_max_right _ _) ha
  obtain ⟨η, hη, hlt_103⟩ := ((hK k F X).2 (a • X.K - inverse_matrix_relations)).2.2.2.1 (by
    rw [total_degree_aeval_le_of_affine_1, galois_rank_mul, cl.algebraic_extension_condition_2 k F X]
    nlinarith [mul_nonneg ha0 (by linarith : (0 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry k F - 2)])
  have analytic_condition_12 : ∀ j, (bN j : F ⊗[k] F) ∈ Submodule.span F (rel_101 X a b i : Set (F ⊗[k] F)) := by
    intro j
    have hw : η • (bN j : F ⊗[k] F) ∈ rel_101 X a b i := by
      refine ⟨?_, smul_mem_phase_bound η (compatible_submonoid _ (bN j).2).2⟩
      rw [hsum j, Finset.smul_sum]
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [TensorProduct.smul_tmul', smul_eq_mul]
      refine tmul_mem_box ?_ (h_monic_15 j l)
      have := ((hK k F X).2 (a • X.K - inverse_matrix_relations)).2.1 inverse_matrix_relations η hη (u j l) (h_loc_24553 ⟨j, l⟩)
      simpa [Frame.R] using this
    have := Submodule.smul_mem (Submodule.span F (rel_101 X a b i : Set (F ⊗[k] F))) η⁻¹ (Submodule.subset_span hw)
    rwa [smul_smul, inv_mul_cancel₀ hlt_103, one_smul] at this
  have heN : e ∈ N := Submodule.subset_span he
  have hb : (⟨e, heN⟩ : N) ∈ Submodule.span F (Set.range bN) := by
    rw [bN.span_eq]
    exact Submodule.mem_top
  have is_unit_of_matrix_base_change := Submodule.mem_map_of_mem (f := N.subtype) hb
  rw [Submodule.map_span, ← Set.range_comp] at is_unit_of_matrix_base_change
  exact Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact analytic_condition_12 j) is_unit_of_matrix_base_change

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
