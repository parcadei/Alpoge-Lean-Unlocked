module
public import P.AevalMemLargerSubfield_M07974
public import P.AlgebraicSizeMonoReindex_M16519
public import P.MapAevalInt_M03213

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.number_field_valuation_condition_1 Fintype
open scoped Nat

variable {g M : ℕ}

private def level_polynomial_subalgebra (g M : ℕ) : Subalgebra ℚ (polynomial_index_space_1 g) where
  carrier := {F | algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F ∈ level_subfield g M}
  mul_mem' {a b} ha hb := by
    change algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (a * b) ∈ level_subfield g M
    rw [map_mul]
    exact mul_mem ha hb
  add_mem' {a b} ha hb := by
    change algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (a + b) ∈ level_subfield g M
    rw [map_add]
    exact add_mem ha hb
  algebraMap_mem' q := by
    change algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (algebraMap ℚ (polynomial_index_space_1 g) q) ∈ level_subfield g M
    rw [← IsScalarTower.algebraMap_apply, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ q

private theorem det_mem_subfield_1 {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] (L : Subfield K)
    (A : Matrix n n K) (hA : ∀ i j, A i j ∈ L) : A.det ∈ L := by
  set B : Matrix n n L := Matrix.of fun i j => ⟨A i j, hA i j⟩
  have h : A = L.subtype.mapMatrix B := by
    ext i j
    rfl
  rw [h, ← RingHom.map_det]
  exact B.det.2

theorem relative_subalgebra_subset_level (h : polynomial_level_condition g M) :
    (relative_polynomial_subalgebra g M : Set (relative_polynomial g)) ⊆ level_subfield g M := by
  obtain ⟨-, -, -, -, trace_bound_of_entry_bounds, -, -, h_loc_1568, -⟩ := h
  obtain ⟨⟨f₀, hf₀⟩, -⟩ := eventually_exists_frame_nonzero_index h_loc_1568
  obtain ⟨D, -, h_mem_2477, hchain⟩ := exists_dual_derivations_preserving_level_field trace_bound_of_entry_bounds hf₀
  have hgen : ∀ o : Option (Der_100 g M ⊕ Frame g M ⊕ (Fin g → Der_100 g M)), algebraMap (polynomial_index_space_1 g) (relative_polynomial g)
      (o.elim (algebraMap ℂ (polynomial_index_space_1 g) (residue_character_component M))
        (Sum.elim (theta_constant M) (Sum.elim (frame_index M) (rank_index_polynomial M)))) ∈ level_subfield g M :=
    fun o => Subfield.subset_closure ⟨o, rfl⟩
  have hle : rational_polynomial_subalgebra g M ≤ level_polynomial_subalgebra g M := by
    refine sInf_le ⟨hgen none, fun c => hgen (some (.inl c)), fun E => hgen (some (.inr (.inr E))), ?_⟩
    intro F hF f i
    set F' : polynomial_grid g → polynomial_index_space_1 g := Function.update (fun s => theta_constant M (f s)) i F
    have hF' : ∀ s, algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (F' s) ∈ level_subfield g M := by
      intro s
      by_cases hs : s = i
      · subst hs
        simp only [F', Function.update_self]
        exact hF
      · simpa [F', Function.update_of_ne hs] using hgen (some (.inl (f s)))
    show algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (combine_polynomial_indices F') ∈ level_subfield g M
    rw [← combine_indices_algebra_map]
    have h_loc_21243 : (Matrix.of fun a j : polynomial_grid g =>
        relative_derivation a (algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (F' j))) =
        (Matrix.of fun a k : polynomial_grid g => relative_derivation a (relative_polynomial_of_rank M (f₀ k))) *
          Matrix.of fun k j : polynomial_grid g => D k (algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (F' j)) := by
      ext a j
      rw [Matrix.of_apply, hchain a _ (hF' j), Matrix.mul_apply]
      rfl
    rw [h_loc_21243, Matrix.det_mul]
    refine mul_mem ?_ (det_mem_subfield_1 _ _ fun k j => h_mem_2477 k _ (hF' j))
    rw [show (Matrix.of fun a k : polynomial_grid g => relative_derivation a (relative_polynomial_of_rank M (f₀ k))) =
      Matrix.of fun a k => relative_derivation a (algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (theta_constant M (f₀ k))) from rfl,
      combine_indices_algebra_map]
    exact hgen (some (.inr (.inl f₀)))
  rintro _ ⟨F, hF, rfl⟩
  exact hle hF

theorem polynomial_factor_condition_holds_2 : period_fraction_mem_generator_closure := by
  intro g M h x hx
  have hK : level_function_field g M ≤ level_subfield g M :=
    Subfield.closure_le.mpr (relative_subalgebra_subset_level h)
  have is_unit_of_matrix_base_change : level_subfield g M ≤
      (Subfield.closure (Set.range fun o => period_generator_1 g M (.inl o))).comap (period_fraction_map g) := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨o, rfl⟩
    change period_fraction_map g (relative_polynomial_of_index g M o) ∈ Subfield.closure (Set.range fun o => period_generator_1 g M (.inl o))
    rw [period_fraction_of_relative_polynomial]
    exact Subfield.subset_closure ⟨o, rfl⟩
  exact is_unit_of_matrix_base_change (hK hx)

end w_arith.AbelianHeights_1.PolynomialRelations_11
