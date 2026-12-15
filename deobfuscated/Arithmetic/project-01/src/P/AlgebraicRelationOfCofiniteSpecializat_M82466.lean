module

public import P.SquareCornerBounds_M57330
import P.RelLeControlledProduct_M15565
import P.ValLeVal_M50206

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

namespace IterateGrowthBounds
theorem exists_lub (S : Set (IterateGrowthBounds Λ M)) : ∃ b, IsLUB S b := AsymptoticScales.exists_lub_mem_of_bounded S
instance : SupSet (IterateGrowthBounds Λ M) := ⟨fun S => (exists_lub S).choose⟩
instance : CompleteLattice (IterateGrowthBounds Λ M) := completeLatticeOfSup _ fun S => (exists_lub S).choose_spec
theorem model_invariant_add (x y : IterateGrowthBounds Λ M) : exi_111 (x ⊔ y) + exi_111 (x ⊓ y) = exi_111 x + exi_111 y :=
  AsymptoticScales.model_invariant_add isLUB_pair isGLB_pair
set_option linter.unusedSectionVars false in
theorem strict_mono_growth_value : StrictMono (exi_111 : IterateGrowthBounds Λ M → ℝ) := AsymptoticScales.strict_mono_growth_value
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem tendsto_minor_invariant (a : ℕ → IterateGrowthBounds Λ M) (h : Monotone a) (hb : BddAbove (Set.range fun n => exi_111 (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => exi_111 (a n)) atTop (𝓝 (exi_111 b)) := AsymptoticScales.tendsto_minor_invariant a h
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem tendsto_minor_invariant_1 (a : ℕ → IterateGrowthBounds Λ M) (h : Antitone a) (hb : BddBelow (Set.range fun n => exi_111 (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => exi_111 (a n)) atTop (𝓝 (exi_111 b)) := AsymptoticScales.tendsto_minor_invariant_1 a h
private theorem bot_growth_bounds_apply (s : OnePoint K) : (⊥ : IterateGrowthBounds Λ M).1 s = ⊥ :=
  le_bot_iff.1 ((bot_le : (⊥ : IterateGrowthBounds Λ M) ≤ ⟨_, AsymptoticScales.measure_condition_constant ⊥⟩) s)
theorem minor_rank_bot : exi_111 (⊥ : IterateGrowthBounds Λ M) = 0 := by rw [exi_111, bot_growth_bounds_apply, Fin_101.bottom_weight_eq_zero]
instance : CompleteValuedLattice (IterateGrowthBounds Λ M) where
  val := exi_111
  sym_101 := model_invariant_add
  strict := strict_mono_growth_value
  up := tendsto_minor_invariant
  down := tendsto_minor_invariant_1
  val_bot := minor_rank_bot

theorem eval_aeval_eq (s : OnePoint K) (x : IterateGrowthBounds Λ M) : val (x.1 s) = val x := AsymptoticScales.eval_aeval_eq x s
theorem top_filtration_apply (s : OnePoint K) : (⊤ : IterateGrowthBounds Λ M).1 s = ⊤ :=
  top_le_iff.1 (le_top (α := IterateGrowthBounds Λ M) (a := ⟨_, AsymptoticScales.measure_condition_constant ⊤⟩) s)
theorem bot_apply_1 (s : OnePoint K) : (⊥ : IterateGrowthBounds Λ M).1 s = ⊥ := bot_growth_bounds_apply s
theorem weight_integral_eq_double_sum : paired_integrals_eq_diagonal (IterateGrowthBounds Λ M) = M.paired_integrals_eq_diagonal := congrArg Fin_101.eta_100 (top_filtration_apply OnePoint.infty)
def ev (s : OnePoint K) : IterateGrowthBounds Λ M →o M.Sub Unit := ⟨fun x => x.1 s, fun _ _ h => h s⟩
theorem tendsto_inf_1 (x y : IterateGrowthBounds Λ M) : Tendsto (fun s => val (x.1 s ⊓ y.1 s)) cofinite (𝓝 (val (x ⊓ y))) :=
  AsymptoticScales.tendsto_val_cofinite (AsymptoticScales.tendsto_model_inf_error_zero isGLB_pair)
theorem product_bound_iff (x y : IterateGrowthBounds Λ M) (ε : ℝ) : Con_101.is_term_conditional_prod x y ≤ ε ↔ ∀ s, Con_101.is_term_conditional_prod (x.1 s) (y.1 s) ≤ ε := by
  refine ⟨fun h s => (Con_101.controlled_product_le_of_monotone_val_preserving (ev s).monotone (eval_aeval_eq s) x y).trans h, fun h => ?_⟩
  simp only [Con_101.distance_eq_val_sub_meet, eval_aeval_eq] at h ⊢
  exact le_of_tendsto' (((tendsto_inf_1 x y).const_mul 2).const_sub (val x + val y)) h
theorem column_weight_eq_exp (f : ℕ) (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) : val (gen Λ f 𝔟 h) = 𝔟.exi_111 := AsymptoticScales.model_value_at_point 𝔟 f _
theorem gen_eq_inf (f : ℕ) {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) (h' : h_loc_9128.polynomial_measure_principle) :
    gen Λ f (𝔟.log_quadratic_bound h_loc_9128) (h.log_quadratic_bound h') = gen Λ f 𝔟 h ⊓ gen Λ f h_loc_9128 h' :=
  IsGLB.unique (AsymptoticScales.is_glb_of_inf_error_tendsto_zero (x := gen Λ f 𝔟 h) (y := gen Λ f h_loc_9128 h') (AsymptoticScales.tendsto_inf_error_zero h h' f)) isGLB_pair
theorem gen_union_eq_sup (f : ℕ) {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) (h' : h_loc_9128.polynomial_measure_principle) :
    gen Λ f (𝔟.polynomial_matrix_induction_step h_loc_9128) (h.polynomial_matrix_induction_step h') = gen Λ f 𝔟 h ⊔ gen Λ f h_loc_9128 h' :=
  IsLUB.unique (AsymptoticScales.is_lub_of_sup_error_tendsto_zero (x := gen Λ f 𝔟 h) (y := gen Λ f h_loc_9128 h') (AsymptoticScales.tendsto_sup_error_zero h h' f)) isLUB_pair
set_option linter.unusedSectionVars false in
theorem gen_pull_succ (f : ℕ) {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) :
    gen Λ (f + 1) (𝔟.pull Λ) ((𝔟.pull_invariants_and_degree Λ).2.1.2 h) = gen Λ f 𝔟 h := Subtype.ext (AsymptoticScales.pull_at_succ 𝔟 f)
set_option linter.unusedSectionVars false in
theorem measure_condition_constant (S : M.Sub Unit) : projective_family_condition_1 Λ fun _ => S := AsymptoticScales.measure_condition_constant S
def algebraic_relation_of_cofinite_specializations (Λ : ThresholdIndexedPath K) (S : M.Sub Unit) : IterateGrowthBounds Λ M := ⟨_, measure_condition_constant S⟩
theorem specialization_inf (S T : M.Sub Unit) : algebraic_relation_of_cofinite_specializations Λ (S ⊓ T) = algebraic_relation_of_cofinite_specializations Λ S ⊓ algebraic_relation_of_cofinite_specializations Λ T :=
  (AsymptoticScales.is_glb_of_inf_error_tendsto_zero (by simp [algebraic_relation_of_cofinite_specializations, Con_101.controlled_product_self])).unique isGLB_pair
theorem specialization_sup (S T : M.Sub Unit) : algebraic_relation_of_cofinite_specializations Λ (S ⊔ T) = algebraic_relation_of_cofinite_specializations Λ S ⊔ algebraic_relation_of_cofinite_specializations Λ T :=
  (AsymptoticScales.is_lub_of_sup_error_tendsto_zero (by simp [algebraic_relation_of_cofinite_specializations, Con_101.controlled_product_self])).unique isLUB_pair
theorem map_top_unit : algebraic_relation_of_cofinite_specializations Λ (⊤ : M.Sub Unit) = ⊤ := ext fun s => (top_filtration_apply s).symm
theorem relation_bot_eq_bot : algebraic_relation_of_cofinite_specializations Λ (⊥ : M.Sub Unit) = ⊥ := ext fun s => (bot_apply_1 s).symm
def iterate_growth_lattice_hom (Λ : ThresholdIndexedPath K) (M : Fin_101.{0} K) : BoundedLatticeHom (M.Sub Unit) (IterateGrowthBounds Λ M) where
  toFun := algebraic_relation_of_cofinite_specializations Λ
  map_sup' := specialization_sup
  map_inf' := specialization_inf
  map_top' := map_top_unit
  map_bot' := relation_bot_eq_bot

theorem le_of_cofinite_error {x y : IterateGrowthBounds Λ M} (h : Tendsto (fun s => Con_101.rel (x.1 s) (y.1 s)) cofinite (𝓝 0)) :
    x ≤ y := AsymptoticScales.le_of_cofinite_error h fun _ => le_rfl
theorem exists_generic_evaluation {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : IterateGrowthBounds Λ M, ∀ᶠ s in cofinite, Con_101.is_term_conditional_prod (c.1 s) (g s) ≤ ε) :
    ∃ c : IterateGrowthBounds Λ M, Tendsto (fun s => Con_101.is_term_conditional_prod (c.1 s) (g s)) cofinite (𝓝 0) := AsymptoticScales.exists_generic_evaluation h
theorem exists_simultaneous_small_products (x y : IterateGrowthBounds Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ f 𝔞 𝔟 ha hb,
    Con_101.is_term_conditional_prod x (gen Λ f 𝔞 ha) ≤ ε ∧ Con_101.is_term_conditional_prod y (gen Λ f 𝔟 hb) ≤ ε := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := AsymptoticScales.exists_common_corner_approximation x y hε
  exact ⟨f, 𝔞, 𝔟, ha.1, hb.1, (product_bound_iff ..).2 ha.2, (product_bound_iff ..).2 hb.2⟩

end IterateGrowthBounds
end weighted_atlas_transform
end Ari_102
