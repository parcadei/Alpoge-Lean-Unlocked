module
public import P.SubmoduleSumUnit_M94478
public import P.ExistsConstantStepBounds_M81629
public import P.InfStepLeSumStep_M77897

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.weighted_atlas_transform
open MetricCone
variable {K : Type} [Field K] {M : Fin_101.{0} K}

section Res
variable (A B : M.Sub Unit) (h : B ≤ A)

theorem mem_unit_specialization_iff (S : M.Sub Unit) (x : Unit × Unit → M.W) :
    x ∈ int_102.lift_quotient_submodule A B (exists_residue_specialization A B h Unit S).1 ↔ (fun i => x (i, ())) ∈ (S ⊓ A ⊔ B).1 :=
  ((exists_subquotient_order_hom A B h).choose_spec Unit S x).trans (by rw [submodule_sum_unit, submodule_sum_unit])
theorem specialization_inf_left (S : M.Sub Unit) : exists_residue_specialization A B h Unit (S ⊓ A) = exists_residue_specialization A B h Unit S :=
  CompleteStrictRank.linear_disjointness_of_preserves_independence (int_102.Sub.ext fun x => ((mem_unit_specialization_iff A B h _ x).trans
    (by rw [inf_assoc, inf_idem])).trans (mem_unit_specialization_iff A B h S x).symm)
theorem specialization_top : exists_residue_specialization A B h Unit ⊤ = ⊤ := by rw [frame_reciprocal_identity]; exact Fin_101.interval_subspace_map_top h Unit
theorem specialization_bot : exists_residue_specialization A B h Unit ⊥ = ⊥ := by rw [frame_reciprocal_identity]; exact Fin_101.interval_map_bot h Unit
theorem expansion_step_eq_specialization (x : M.F) (a : ℝ) : (constant_coeff_mem_range_of_expansion A B h x).step a = exists_residue_specialization A B h Unit (x.step a) := IsCompleteFiltration.step_eq_1 _ a
theorem projection_preserves_bounded_filtration {x : M.F} {R : ℝ} (hx : x.BoundedFiltration R) : (constant_coeff_mem_range_of_expansion A B h x).BoundedFiltration R :=
  ⟨fun a ha => by rw [expansion_step_eq_specialization, hx.low a ha, specialization_top],
    fun a ha => by rw [expansion_step_eq_specialization, hx.high a ha, specialization_bot]⟩
end Res

section Chain
variable (C : M.DescendingFiltration)

theorem mem_filtration_subspace_iff (S : M.Sub Unit) (x : Unit × Unit × Fin C.n → M.W) :
    x ∈ int_102.lift_quotient_submodule _ _ (C.filtration_subspace_map Unit S).1 ↔
      ∀ j, (fun i => x (i, (), j)) ∈ (S ⊓ C.c j.castSucc ⊔ C.c j.succ).1 :=
  ((C.exists_filtration_transfer Unit).choose_spec.2.2 S x).trans (by simp only [int_102.Sub.pow_unit_1])
def exists_integral_span_generators (K : Type) [Field K] {n : ℕ} (j : Fin n) : Matrix (Unit × Fin n) Unit K :=
  fun q _ => if q.2 = j then 1 else 0
theorem coordinate_inclusion_apply_1 {n : ℕ} (j : Fin n) (y : Unit → M.W) (q : Unit × Fin n) :
    arithmeticAction_1 M.W (exists_integral_span_generators K j) y q = if q.2 = j then y () else 0 := by
  by_cases hq : q.2 = j <;> simp [binary_map_apply_eq_sum, exists_integral_span_generators, hq]
theorem filtration_map_le_iff_components_le : ∃ ρ : ∀ j : Fin C.n, FiniteRankMeasureHom (sq_le_sum_norm_pow_sq (C.c j.castSucc) ⊥ bot_le) C.transfer_invariant_valuation_predicate, ∀ S H,
    C.filtration_subspace_map Unit S ≤ H ↔ ∀ j, (ρ j).app Unit (exists_residue_specialization (C.c j.castSucc) ⊥ bot_le Unit S) ≤ H := by
  have hA : ∀ j : Fin C.n, (C.c j.castSucc).map (exists_integral_span_generators K j) ≤ int_102.Sub.wei_100 fun j => C.c j.castSucc := by
    rintro j _ ⟨y, hy, rfl⟩; refine int_102.Sub.mem_weighted_product_iff.2 fun j' => ?_
    by_cases hj : j' = j
    · subst hj; simpa [coordinate_inclusion_apply_1] using hy
    · simp only [coordinate_inclusion_apply_1, hj, ↓reduceIte]; exact Submodule.zero_mem _
  have hB : ∀ j : Fin C.n, (⊥ : M.Sub Unit).map (exists_integral_span_generators K j) ≤ int_102.Sub.wei_100 fun j => C.c j.succ := by
    rintro j _ ⟨y, hy, rfl⟩; obtain rfl : y = 0 := (Submodule.mem_bot K).1 hy
    rw [map_zero]; exact Submodule.zero_mem _
  choose ρ hρ using fun j => finite_rank_comparison bot_le C.weighted_product_cast_succ (exists_integral_span_generators K j) (hA j) (hB j)
  refine ⟨ρ, fun S H => ⟨fun h_loc_3168 j => le_trans (lift_quotient_submodule_le_iff.1 fun x hx => ?_) h_loc_3168, fun hH => ?_⟩⟩
  · obtain ⟨y, hy, hxy⟩ := (hρ j _ x).1 hx
    have hy' := sup_bot_eq (S ⊓ _) ▸ (mem_unit_specialization_iff _ _ _ S y).1 hy
    refine (mem_filtration_subspace_iff C S x).2 fun j' => ?_
    have hd := int_102.Sub.mem_weighted_product_iff.1 hxy j'
    by_cases hj : j' = j
    · subst hj
      have e : (fun i => x (i, (), j')) = (fun i => y (i, ())) + fun i =>
          ((fun k => x ((), k)) - arithmeticAction_1 M.W (exists_integral_span_generators K j') fun k => y ((), k)) (i, j') := by
        funext i; simp [coordinate_inclusion_apply_1]
      exact e ▸ Submodule.add_mem_sup hy' hd
    · exact Submodule.mem_sup_right (by simpa [coordinate_inclusion_apply_1, hj] using hd)
  · refine lift_quotient_submodule_le_iff.1 fun x hx => ?_
    choose a ha b hb e using fun j => Submodule.mem_sup.1 ((mem_filtration_subspace_iff C S x).1 hx j)
    have local_sq_error_cutoff_estimate : ∀ j, (fun q : Unit × Unit × Fin C.n => if q.2.2 = j then x q else 0) ∈
        int_102.lift_quotient_submodule _ _ H.1 := by
      intro j; refine lift_quotient_submodule_le_iff.2 (hH j) ((hρ j _ _).2 ⟨fun p => a j p.1,
        (mem_unit_specialization_iff _ _ _ S _).2 (Submodule.mem_sup_left (ha j)), int_102.Sub.mem_weighted_product_iff.2 fun j' => ?_⟩)
      by_cases hj : j' = j
      · subst hj
        convert hb j' using 1
        funext i; simp only [coordinate_inclusion_apply_1, Pi.sub_apply, ↓reduceIte]
        rw [← congrFun (e j') i, Pi.add_apply]; abel
      · simp only [coordinate_inclusion_apply_1, hj, ↓reduceIte, Pi.sub_apply, sub_zero]; exact Submodule.zero_mem _
    have hsum : x = ∑ j, fun q : Unit × Unit × Fin C.n => if q.2.2 = j then x q else 0 := by
      funext q; simp [Finset.sum_apply]
    exact hsum ▸ Submodule.sum_mem _ fun j _ => local_sq_error_cutoff_estimate j
end Chain

end Ari_102.weighted_atlas_transform
