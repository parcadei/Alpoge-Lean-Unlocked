module

public import P.NumberFieldCoordinateConditions_M11853
public import P.LocalBoundMatrixImage_M12098

@[expose] public section

noncomputable section
namespace Ari_102.MatrixSubmodules
open int_102 Function Set
universe u

variable {R : Type} [CommRing R] {M : int_102.{u} R} {c : M.SubmodulePreorder} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem pull_sum_decomposition {n : ℕ} (x : Fin n → RelationTerm M) (T : M.Sub (Fin n ⊕ ι)) :
    ∃ (g : FiniteRelationPresentation M) (y : ι → RelationTerm M),
    g.n = n ∧ Injective y ∧ range y ⊆ range g.exists_bounded_degree_coefficients ∧ g.gram_form_eq_quadratic_of_sum = pull (Sum.elim x y) T ∧
      g.pre = pull x (T.map (complexity_select_option R Sum.inl)) := by
  let e := Fintype.equivFin ι
  let g : FiniteRelationPresentation M := ⟨n, _, T.exi_108 (complexity_select_option R (Sum.map id e)), x⟩
  refine ⟨g, g.exists_bounded_degree_coefficients ∘ e, rfl, g.coefficient_map_injective.comp e.injective, range_comp_subset_range _ _, ?_, ?_⟩
  · show pull _ _ = _
    rw [← pull_comp_algebra_map, Sum.elim_comp_map]
    rfl
  · show pull x ((T.exi_108 (complexity_select_option R (Sum.map id e))).map (complexity_select_option R Sum.inl)) = _
    refine congrArg (pull x) (Sub.ext fun w => ?_)
    simp only [Sub.mem_map_reindex_iff, Sub.mem_selection_preimage_iff]
    refine ⟨fun ⟨z, hz, h⟩ => ⟨_, hz, h⟩, fun ⟨z, hz, h⟩ => ⟨z ∘ Sum.map id e.symm, ?_, h⟩⟩
    simpa [comp_assoc] using hz

def binary_map_height_bound (c : M.SubmodulePreorder) {α : Type} (S : M.Sub α) : Submodule R (α → RelationTerm M →₀ R) where
  carrier := {v | PolynomialTraceRealization c (fg_adjoin_and_is_transcendence_basis v S)}
  zero_mem' := trace_realization_top.mono fun ω _ => by simp [power_series_sub_mem, finite_place_approximation]
  add_mem' h h' := (h.log_quadratic_bound h').mono fun ω ⟨h1, h2⟩ => by
    rw [power_series_sub_mem, ev_add]
    exact S.1.add_mem h1 h2
  smul_mem' r _ h := h.mono fun ω h1 => by
    rw [power_series_sub_mem, ev_algebra_map_mul]
    exact S.1.smul_mem r h1

theorem height_bound_iff_trace_realization {α : Type} {S : M.Sub α} {v : α → RelationTerm M →₀ R} :
    v ∈ binary_map_height_bound c S ↔ PolynomialTraceRealization c (fg_adjoin_and_is_transcendence_basis v S) := Iff.rfl

theorem height_bound_inf (A B : M.Sub ι) : binary_map_height_bound c (A ⊓ B) = binary_map_height_bound c A ⊓ binary_map_height_bound c B := by
  ext v
  simp only [Submodule.mem_inf, height_bound_iff_trace_realization, fg_adjoin_and_is_transcendence_basis, Sub.inf_val, Submodule.comap_inf]
  exact ⟨fun h => ⟨h.mono inf_le_left, h.mono inf_le_right⟩, fun h => h.1.log_quadratic_bound h.2⟩

theorem height_bound_comap (t : Matrix κ ι R) (B : M.Sub κ) :
    binary_map_height_bound c (B.exi_108 t) = (binary_map_height_bound c B).comap (arithmeticAction_1 (RelationTerm M →₀ R) t) := by
  ext
  simp only [Submodule.mem_comap, height_bound_iff_trace_realization, adjoin_matrix_image]

private theorem mem_block_constraint_iff {n : ℕ} (t : Matrix κ ι R) (V : Matrix κ (Fin n) R) (A : M.Sub ι)
    (z : Fin n ⊕ ι → M.W) :
    z ∈ (A.exi_108 (complexity_select_option R Sum.inr) ⊓ (⊥ : M.Sub κ).exi_108 (t * complexity_select_option R Sum.inr - V * complexity_select_option R Sum.inl)).1 ↔
      z ∘ Sum.inr ∈ A.1 ∧ arithmeticAction_1 M.W t (z ∘ Sum.inr) = arithmeticAction_1 M.W V (z ∘ Sum.inl) := by
  simp only [Sub.inf_val, Submodule.mem_inf, Sub.mem_matrix_preimage_iff, Sub.bot_val, Submodule.mem_bot, matrix_action_sub,
    action_select_eq_comp, sub_eq_zero]
  rw [← action_select_eq_comp (R := R) Sum.inr z, ← action_select_eq_comp (R := R) Sum.inl z, matrix_action_comp_1, matrix_action_comp_1]
  rfl

theorem height_bound_map (t : Matrix κ ι R) (A : M.Sub ι) :
    binary_map_height_bound c (A.map t) ≤ (binary_map_height_bound c A).map (arithmeticAction_1 (RelationTerm M →₀ R) t) ⊔ binary_map_height_bound c (⊥ : M.Sub κ) := by
  intro v wed_100
  obtain ⟨n, x, V, rfl⟩ := projective_matrix_descent v
  obtain ⟨g, y, -, -, -, complex_function_pairing, hpre⟩ := pull_sum_decomposition x
    (A.exi_108 (complexity_select_option R Sum.inr) ⊓ (⊥ : M.Sub κ).exi_108 (t * complexity_select_option R Sum.inr - V * complexity_select_option R Sum.inl))
  have hg : PolynomialTraceRealization c g.gram_form_eq_quadratic_of_sum := PolynomialTraceRealization.gram_form_eq_quadratic_of_sum <| hpre ▸ wed_100.mono fun ω hω => by
    rw [power_series_sub_mem, eval_arithmetic_action, eval_lift_change_index, Sub.variable_pow_eq_sum_iff_map] at hω
    obtain ⟨a, ha, global_bound_of_local_estimates⟩ := hω
    exact Sub.mem_map_reindex_iff.2 ⟨Sum.elim (ω ∘ x) a, (mem_block_constraint_iff t V A _).2 ⟨ha, global_bound_of_local_estimates⟩, rfl⟩
  rw [complex_function_pairing] at hg
  refine Submodule.mem_sup.2 ⟨_, ⟨lift_change_index R y, ?_, rfl⟩, _, ?_, add_sub_cancel _ _⟩
  · rw [SetLike.mem_coe, height_bound_iff_trace_realization, change_index_eq_pull]
    exact hg.mono fun ω hω => ((mem_block_constraint_iff t V A _).1 hω).1
  · refine hg.mono fun ω hω => ?_
    simpa [power_series_sub_mem, eval_aeval_sum_option, eval_arithmetic_action, eval_lift_change_index, sub_eq_zero, comp_assoc] using
      ((mem_block_constraint_iff t V A _).1 (mem_pull_iff.1 hω)).2.symm

def relation_module_realization (c : M.SubmodulePreorder) : SubmoduleRealization M (RelationTerm M →₀ R) where
  ψ := binary_map_height_bound c
  map_inf_2 := height_bound_inf
  map_matrix_comap_1 := height_bound_comap
  matrix_submodule_compatibility_2 := height_bound_map

theorem height_bound_le_iff {A B : M.Sub ι} : binary_map_height_bound c A ≤ binary_map_height_bound c B ↔ c.le A B := by
  obtain ⟨g, y, hn, hy, hyg, complex_function_pairing, hpre⟩ := pull_sum_decomposition Fin.elim0 (A.exi_108 (complexity_select_option R Sum.inr))
  have hA : pull y A = g.gram_form_eq_quadratic_of_sum := by rw [complex_function_pairing, ← pull_comp_algebra_map, Sum.elim_comp_inr]
  have hg : PolynomialTraceRealization c g.gram_form_eq_quadratic_of_sum := PolynomialTraceRealization.gram_form_eq_quadratic_of_sum <| hpre ▸ trace_realization_top.mono fun ω _ =>
    mem_pull_iff.2 (by convert Submodule.zero_mem _)
  refine ⟨fun h => Le.congr hy ?_, fun h v wed_100 => PolynomialTraceRealization.polynomial_trace_of_bound wed_100 (le_valuation_sub_of_perturbations v h)⟩
  rw [hA]
  exact PolynomialTraceRealization.exists_reciprocal_polynomial hn (evaluation_pull_of_range_subset hyg B) (change_index_eq_pull y B ▸ h (height_bound_iff_trace_realization.2 (by rwa [change_index_eq_pull, hA])))

theorem exists_surjective_order_representation (M : int_102.{u} R) (c : M.SubmodulePreorder) : ∃ (N : int_102.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  ⟨(relation_module_realization c).lifted_constraint_subspace, (relation_module_realization c).hom, fun _ _ => (relation_module_realization c).hom_app_surjective,
    fun _ _ _ _ => (relation_module_realization c).map_le_iff_image_le.trans height_bound_le_iff⟩

end Ari_102.MatrixSubmodules
