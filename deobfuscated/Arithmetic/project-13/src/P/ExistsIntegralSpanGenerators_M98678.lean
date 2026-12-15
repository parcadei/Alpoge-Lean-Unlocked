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
    x ∈ int_102.lift_quotient_submodule A B (exists_residue_specialization A B h Unit S).1 ↔ (fun i => x (i, ())) ∈ (S ⊓ A ⊔ B).1 := by
  have := (exists_subquotient_order_hom A B h).choose_spec Unit S x
  rwa [submodule_sum_unit, submodule_sum_unit] at this
theorem specialization_inf_left (S : M.Sub Unit) : exists_residue_specialization A B h Unit (S ⊓ A) = exists_residue_specialization A B h Unit S := by
  refine le_antisymm ((exists_residue_specialization A B h Unit).mono inf_le_left) (lift_quotient_submodule_le_iff.1 fun x hx => ?_)
  rwa [mem_unit_specialization_iff, inf_assoc, inf_idem, ← mem_unit_specialization_iff A B h]
theorem specialization_top : exists_residue_specialization A B h Unit ⊤ = ⊤ := by
  obtain ⟨S, hS⟩ := residue_specialization_surjective_1 A B h Unit ⊤
  exact top_unique (hS ▸ (exists_residue_specialization A B h Unit).mono le_top)
theorem specialization_bot : exists_residue_specialization A B h Unit ⊥ = ⊥ :=
  CompleteValuedLattice.eq_bot_of_val_nonpos_1 (by rw [Fin_101.val_eq_ratio_multiplier, exists_restricted_matrix_bounds, bot_inf_eq, bot_inf_eq, sub_self])
theorem expansion_step_eq_specialization (x : M.F) (a : ℝ) : (constant_coeff_mem_range_of_expansion A B h x).step a = exists_residue_specialization A B h Unit (x.step a) := rfl
theorem projection_preserves_bounded_filtration {x : M.F} {R : ℝ} (hx : x.BoundedFiltration R) : (constant_coeff_mem_range_of_expansion A B h x).BoundedFiltration R :=
  ⟨fun a ha => by rw [expansion_step_eq_specialization, hx.low a ha, specialization_top], fun a ha => by rw [expansion_step_eq_specialization, hx.high a ha, specialization_bot]⟩

end Res

section Chain
variable (C : M.DescendingFiltration)

theorem mem_filtration_subspace_iff (S : M.Sub Unit) (x : Unit × Unit × Fin C.n → M.W) :
    x ∈ int_102.lift_quotient_submodule _ _ (C.filtration_subspace_map Unit S).1 ↔
      ∀ j, (fun i => x (i, (), j)) ∈ (S ⊓ C.c j.castSucc ⊔ C.c j.succ).1 := by
  refine ((C.exists_filtration_transfer Unit).choose_spec.2.2 S x).trans ?_
  simp only [int_102.Sub.pow_unit_1]

def exists_integral_span_generators (K : Type) [Field K] {n : ℕ} (j : Fin n) : Matrix (Unit × Fin n) Unit K :=
  fun q _ => if q.2 = j then 1 else 0
theorem coordinate_inclusion_apply_1 {n : ℕ} (j : Fin n) (y : Unit → M.W) (q : Unit × Fin n) :
    arithmeticAction_1 M.W (exists_integral_span_generators K j) y q = if q.2 = j then y () else 0 := by
  simp [binary_map_apply_eq_sum, exists_integral_span_generators, ite_smul]

theorem filtration_map_le_iff_components_le : ∃ ρ : ∀ j : Fin C.n, FiniteRankMeasureHom (sq_le_sum_norm_pow_sq (C.c j.castSucc) ⊥ bot_le) C.transfer_invariant_valuation_predicate, ∀ S H,
    C.filtration_subspace_map Unit S ≤ H ↔ ∀ j, (ρ j).app Unit (exists_residue_specialization (C.c j.castSucc) ⊥ bot_le Unit S) ≤ H := by
  have hA : ∀ j : Fin C.n, (C.c j.castSucc).map (exists_integral_span_generators K j) ≤ int_102.Sub.wei_100 fun j : Fin C.n => C.c j.castSucc := by
    rintro j _ ⟨y, hy, rfl⟩
    refine int_102.Sub.mem_weighted_product_iff.2 fun k => ?_
    simp only [coordinate_inclusion_apply_1]
    split_ifs with hk
    exacts [hk ▸ hy, Submodule.zero_mem _]
  choose ρ hρ using fun j => finite_rank_comparison bot_le C.weighted_product_cast_succ (exists_integral_span_generators K j) (hA j) (by simp)
  refine ⟨ρ, fun S H => ⟨fun h j => le_trans (lift_quotient_submodule_le_iff.1 fun x hx => ?_) h,
    fun h => lift_quotient_submodule_le_iff.1 fun x hx => ?_⟩⟩
  · obtain ⟨y, hy, hx⟩ := (hρ j _ x).1 hx
    rw [mem_unit_specialization_iff, sup_bot_eq] at hy
    refine (mem_filtration_subspace_iff C S x).2 fun k => Submodule.mem_sup.2
      ⟨fun _ => arithmeticAction_1 M.W (exists_integral_span_generators K j) (fun u => y ((), u)) ((), k), ?_, _, int_102.Sub.mem_weighted_product_iff.1 hx k, ?_⟩
    · simp only [coordinate_inclusion_apply_1]
      split_ifs with hk
      exacts [hk ▸ hy, Submodule.zero_mem _]
    · funext i
      simp
  · choose a ha b hb e using fun j => Submodule.mem_sup.1 ((mem_filtration_subspace_iff C S x).1 hx j)
    have sum : x = ∑ j, fun q => arithmeticAction_1 M.W (exists_integral_span_generators K j) (a j + b j) q.2 := by
      funext q
      simp [coordinate_inclusion_apply_1, e]
    rw [sum]
    refine Submodule.sum_mem _ fun j _ => lift_quotient_submodule_le_iff.2 (h j) ((hρ j _ _).2
      ⟨fun q => a j q.1, (mem_unit_specialization_iff _ ⊥ bot_le S _).2 (Submodule.mem_sup_left (ha j)), ?_⟩)
    refine int_102.Sub.mem_weighted_product_iff.2 fun k => ?_
    simp only [Pi.sub_apply, coordinate_inclusion_apply_1]
    split_ifs with hk
    · simpa [hk] using hb j
    · rw [sub_self]
      exact Submodule.zero_mem _
end Chain

end Ari_102.weighted_atlas_transform
