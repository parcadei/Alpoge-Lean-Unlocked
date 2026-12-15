module

public import P.NumberFieldCoordinateConditions_M11853
public import P.LocalBoundMatrixImage_M12098

@[expose] public section

noncomputable section
namespace Ari_102.MatrixSubmodules
open int_102 Function Set
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {M : int_102.{u} R} {c : M.SubmodulePreorder} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem pull_sum_decomposition {n : ℕ} (x : Fin n → RelationTerm M) (T : M.Sub (Fin n ⊕ ι)) : ∃ (g : FiniteRelationPresentation M) (y : ι → RelationTerm M),
    g.n = n ∧ Injective y ∧ range y ⊆ range g.exists_bounded_degree_coefficients ∧ g.gram_form_eq_quadratic_of_sum = pull (Sum.elim x y) T ∧
      g.pre = pull x (T.map (complexity_select_option R Sum.inl)) := by
  let e := Fintype.equivFin ι
  let g : FiniteRelationPresentation M := ⟨n, Fintype.card ι, T.exi_108 (complexity_select_option R (Sum.map id e)), x⟩
  refine ⟨g, g.exists_bounded_degree_coefficients ∘ e, rfl, g.coefficient_map_injective.comp e.injective, range_comp_subset_range _ _, ?_, ?_⟩
  · rw [FiniteRelationPresentation.gram_form_eq_quadratic_of_sum, ← pull_comp_algebra_map, Sum.elim_comp_map]
    rfl
  · have h := map_comap_selection_eq (f := Sum.map (id : Fin n → Fin n) e) (injective_id.sumMap e.injective) T
    rw [← congrArg (Sub.map (complexity_select_option R Sum.inl)) h, Sub.ring_map_comp_compatible, selection_matrix_mul_1]
    rfl

def binary_map_height_bound (c : M.SubmodulePreorder) {α : Type} (S : M.Sub α) : Submodule R (α → RelationTerm M →₀ R) where
  carrier := {v | PolynomialTraceRealization c (fg_adjoin_and_is_transcendence_basis v S)}
  zero_mem' := trace_realization_top.mono fun ω _ => power_series_sub_mem.2 (by rw [finite_place_approximation]; exact zero_mem _)
  add_mem' h h' := (PolynomialTraceRealization.log_quadratic_bound h h').mono fun ω hω => power_series_sub_mem.2 (by rw [ev_add]; exact add_mem hω.1 hω.2)
  smul_mem' r _ h := PolynomialTraceRealization.mono h fun ω hω => power_series_sub_mem.2 (by rw [ev_algebra_map_mul]; exact S.1.smul_mem r hω)

theorem height_bound_iff_trace_realization {α : Type} {S : M.Sub α} {v : α → RelationTerm M →₀ R} : v ∈ binary_map_height_bound c S ↔ PolynomialTraceRealization c (fg_adjoin_and_is_transcendence_basis v S) := Iff.rfl

theorem height_bound_inf (A B : M.Sub ι) : binary_map_height_bound c (A ⊓ B) = binary_map_height_bound c A ⊓ binary_map_height_bound c B :=
  Submodule.ext fun _ =>
    ⟨fun h => ⟨PolynomialTraceRealization.mono h fun _ hω => hω.1, PolynomialTraceRealization.mono h fun _ hω => hω.2⟩, fun h => PolynomialTraceRealization.log_quadratic_bound h.1 h.2⟩

theorem height_bound_comap (t : Matrix κ ι R) (B : M.Sub κ) :
    binary_map_height_bound c (B.exi_108 t) = (binary_map_height_bound c B).comap (arithmeticAction_1 (RelationTerm M →₀ R) t) :=
  Submodule.ext fun v => by rw [Submodule.mem_comap, height_bound_iff_trace_realization, height_bound_iff_trace_realization, adjoin_matrix_image]

theorem height_bound_map (t : Matrix κ ι R) (A : M.Sub ι) :
    binary_map_height_bound c (A.map t) ≤ (binary_map_height_bound c A).map (arithmeticAction_1 (RelationTerm M →₀ R) t) ⊔ binary_map_height_bound c (⊥ : M.Sub κ) := by
  intro v wed_100
  obtain ⟨n, x, V, rfl⟩ := projective_matrix_descent v
  let T : M.Sub (Fin n ⊕ ι) := A.exi_108 (complexity_select_option R Sum.inr) ⊓ (⊥ : M.Sub κ).exi_108 (Matrix.fromCols V (-t))
  have hT : ∀ a, a ∈ T.1 ↔ a ∘ Sum.inr ∈ A.1 ∧ arithmeticAction_1 M.W V (a ∘ Sum.inl) - arithmeticAction_1 M.W t (a ∘ Sum.inr) = 0 := fun a => by
    refine and_congr Sub.mem_selection_preimage_iff ?_
    rw [SetLike.mem_coe, Sub.mem_matrix_preimage_iff, arithmetic_action_from_cols, arithmetic_action_neg_1, sub_eq_add_neg]
    rfl
  obtain ⟨g, y, -, -, -, complex_function_pairing, hpre⟩ := pull_sum_decomposition x T
  have hg : PolynomialTraceRealization c g.pre := PolynomialTraceRealization.mono wed_100 fun ω hω => by
    rw [power_series_sub_mem, eval_arithmetic_action, eval_lift_change_index] at hω
    obtain ⟨b, hb, e⟩ := Sub.variable_pow_eq_sum_iff_map.1 hω
    rw [hpre, mem_pull_iff]
    exact Sub.mem_map_reindex_iff.2 ⟨Sum.elim (ω ∘ x) b, (hT _).2 ⟨hb, sub_eq_zero.2 e.symm⟩, rfl⟩
  have hy := complex_function_pairing ▸ hg.gram_form_eq_quadratic_of_sum
  refine Submodule.mem_sup.2 ⟨_, ⟨lift_change_index R y, hy.mono fun ω hω => ?_, rfl⟩, _, hy.mono fun ω hω => ?_,
    add_sub_cancel _ _⟩
  · rw [change_index_eq_pull]
    exact ((hT _).1 hω).1
  · rw [power_series_sub_mem, eval_aeval_sum_option, eval_arithmetic_action, eval_arithmetic_action, eval_lift_change_index, eval_lift_change_index]
    exact ((hT _).1 hω).2

def relation_module_realization (c : M.SubmodulePreorder) : SubmoduleRealization M (RelationTerm M →₀ R) where
  ψ := binary_map_height_bound c
  map_inf_2 := height_bound_inf
  map_matrix_comap_1 := height_bound_comap
  matrix_submodule_compatibility_2 := height_bound_map

theorem height_bound_le_iff {A B : M.Sub ι} : binary_map_height_bound c A ≤ binary_map_height_bound c B ↔ c.le A B := by
  refine ⟨fun h => ?_, fun h v wed_100 => PolynomialTraceRealization.polynomial_trace_of_bound wed_100 (le_valuation_sub_of_perturbations v h)⟩
  obtain ⟨g, y, hn, hy, hyg, complex_function_pairing, hpre⟩ := pull_sum_decomposition (M := M) Fin.elim0 (A.exi_108 (complexity_select_option R Sum.inr))
  have h_loc_6303 : g.gram_form_eq_quadratic_of_sum = pull y A := by rw [complex_function_pairing, ← pull_comp_algebra_map, Sum.elim_comp_inr]
  have hg : PolynomialTraceRealization c g.pre := trace_realization_top.mono fun ω _ => by
    rw [hpre, mem_pull_iff, Subsingleton.elim (ω ∘ Fin.elim0) 0]
    exact zero_mem _
  have hA : lift_change_index R y ∈ binary_map_height_bound c A := by rw [height_bound_iff_trace_realization, change_index_eq_pull, ← h_loc_6303]; exact hg.gram_form_eq_quadratic_of_sum
  have hB : PolynomialTraceRealization c (pull y B) := change_index_eq_pull y B ▸ height_bound_iff_trace_realization.1 (h hA)
  exact (h_loc_6303 ▸ hB.exists_reciprocal_polynomial hn (evaluation_pull_of_range_subset hyg B)).congr hy

theorem exists_surjective_order_representation (M : int_102.{u} R) (c : M.SubmodulePreorder) : ∃ (N : int_102.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  ⟨(relation_module_realization c).lifted_constraint_subspace, (relation_module_realization c).hom, fun _ _ => (relation_module_realization c).hom_app_surjective,
    fun _ _ _ _ => (relation_module_realization c).map_le_iff_image_le.trans height_bound_le_iff⟩

end Ari_102.MatrixSubmodules
