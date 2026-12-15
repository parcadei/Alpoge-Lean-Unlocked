module
public import P.ProjectiveImageCriterion_M17294
public import P.GeneralPosition_M90956
import P.SumDistributionEqMapAdd_M23182
import P.MapPreservesBilinearForm_M69934
import P.SquareCornerBounds_M24769
import P.Core_M38654

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {R : Type} [CommRing R]

structure int_102.Closed_1 {M : int_102.{u} R} (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ 𝒲 ι
  inf : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊓ B ∈ 𝒲 ι
  sup : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊔ B ∈ 𝒲 ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ 𝒲 ι, A.map t ∈ 𝒲 κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ B ∈ 𝒲 κ, B.exi_108 t ∈ 𝒲 ι
theorem int_102.generated_sublattice_closed {M : int_102.{u} R} (𝒰 : Set (M.Sub Unit)) :
    int_102.Closed_1 fun ι _ => {S | int_102.GeneratedSublattice 𝒰 ι S} :=
  ⟨fun ι _ => int_102.GeneratedSublattice.bot ι, fun _ a _ b => int_102.GeneratedSublattice.inf a b, fun _ a _ b => int_102.GeneratedSublattice.sup a b,
    fun t _ a => int_102.GeneratedSublattice.map t a, fun t _ b => int_102.GeneratedSublattice.comap t b⟩
theorem Fin_101.closed_subspace_divisor_family {M : Fin_101.{u} R} (𝒰 : Set (M.Sub Unit)) : int_102.Closed_1 fun ι _ => M.SubspaceDivisorData 𝒰 ι := by
  have r : ∀ {ι : Type} [Fintype ι] {A : M.Sub ι}, A ∈ M.SubspaceDivisorData 𝒰 ι ↔ ∃ B, (M.generated_measure_inclusion 𝒰).app ι B = A :=
    (M.mem_inclusion_range_iff 𝒰).symm
  refine ⟨fun ι _ => r.2 ⟨⊥, (M.generated_measure_inclusion 𝒰).app_bot⟩, fun _ a _ b => ?_, fun _ a _ b => ?_,
    fun t _ a => ?_, fun t _ b => ?_⟩
  · obtain ⟨A, rfl⟩ := r.1 a
    obtain ⟨B, rfl⟩ := r.1 b
    exact r.2 ⟨_, (M.generated_measure_inclusion 𝒰).app_inf A B⟩
  · obtain ⟨A, rfl⟩ := r.1 a
    obtain ⟨B, rfl⟩ := r.1 b
    exact r.2 ⟨_, (M.generated_measure_inclusion 𝒰).app_sup A B⟩
  · obtain ⟨A, rfl⟩ := r.1 a
    exact r.2 ⟨_, (M.generated_measure_inclusion 𝒰).map_polynomial_action t A⟩
  · obtain ⟨B, rfl⟩ := r.1 b
    exact r.2 ⟨_, (M.generated_measure_inclusion 𝒰).matrix_identity_2 t B⟩

namespace int_102.Closed_1
variable {M : int_102.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : int_102.Closed_1 𝒲)
include c
private theorem top_mem_family (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix Unit ι R) ⊥ (c.bot Unit)
private theorem weighted_product_mem_1 {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι}
    (h : ∀ j, A j ∈ 𝒲 ι) :
    int_102.Sub.wei_100 A ∈ 𝒲 (ι × J) := by
  rw [int_102.Sub.coordinate_product_eq_inf]
  exact Finset.inf_induction (p := (· ∈ 𝒲 (ι × J))) (top_mem_family c _) (fun _ a _ b => c.inf _ a _ b)
    fun j _ => c.comap _ _ (h j)
private def dis_101 : Sublattice (M.Sub Unit) :=
  ⟨𝒲 Unit, fun _ a _ b => c.sup _ a _ b, fun _ a _ b => c.inf _ a _ b⟩
end int_102.Closed_1

namespace int_102.Sub
variable {M : int_102.{u} R} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
open Classical in
private theorem swap_matrix_eq_selector {α β : Type} :
    (fun (p : β × α) (q : α × β) => if p = q.swap then (1 : R) else 0) = complexity_select_option R Prod.swap :=
  funext fun p => funext fun q => by
    by_cases e : q = p.swap
    · subst e
      simp [complexity_select_option]
    · simp [complexity_select_option, e, show ¬p = q.swap from fun h => e (by rw [h, Prod.swap_swap])]
open Classical in
private theorem unit_pair_selection_matrix :
    (fun (i : ι) (p : ι × Unit) => if i = p.1 then (1 : R) else 0) = complexity_select_option R fun i => (i, ()) :=
  funext fun i => funext fun p => by
    by_cases e : p = (i, ())
    · subst e
      simp [complexity_select_option]
    · simp [complexity_select_option, e, show ¬i = p.1 from fun h => e (Prod.ext h.symm rfl)]
private theorem mem_product_iff_columns_rows {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.sum_bilinear_columns_mul_transpose T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  have e : S.sum_bilinear_columns_mul_transpose T = wei_100 (fun _ : κ => S) ⊓ (wei_100 fun _ : ι => T).exi_108 (complexity_select_option R Prod.swap) := by
    rw [sum_bilinear_columns_mul_transpose, swap_matrix_eq_selector]
  exact (Iff.of_eq (congrArg (fun A : M.Sub (ι × κ) => x ∈ A.1) e)).trans
    (Submodule.mem_inf.trans (and_congr mem_weighted_product_iff (mem_selection_preimage_iff.trans mem_weighted_product_iff)))
private theorem product_inf_eq_inf_pow (V : κ → M.Sub Unit) (U : M.Sub Unit) :
    (wei_100 fun i => V i ⊓ U) = wei_100 V ⊓ U.pow (Unit × κ) := by
  rw [weighted_product_inf V fun _ => U]
  congr 1
  refine Sub.ext fun x => (mem_weighted_product_iff.trans ?_).trans aeval_mem_submodule_pow.symm
  exact ⟨fun h p => h p.2, fun h j => h ((), j)⟩
open Classical in
theorem tensor_swap_matrix (S : M.Sub ι) (T : M.Sub κ) :
    T.sum_bilinear_columns_mul_transpose S = (S.sum_bilinear_columns_mul_transpose T).exi_108 fun (p : ι × κ) (q : κ × ι) => if p = q.swap then 1 else 0 := by
  rw [swap_matrix_eq_selector]
  exact Sub.ext fun x =>
    mem_product_iff_columns_rows.trans (and_comm.trans ((mem_selection_preimage_iff (f := Prod.swap)).trans mem_product_iff_columns_rows).symm)
open Classical in
theorem inf_pow_eq_matrix_image (S : M.Sub ι) (U : M.Sub Unit) :
    S.sum_bilinear_columns_mul_transpose U = (S ⊓ U.pow ι).exi_108 fun (i : ι) (p : ι × Unit) => if i = p.1 then 1 else 0 := by
  rw [unit_pair_selection_matrix]
  refine Sub.ext fun x => mem_product_iff_columns_rows.trans (Iff.trans ?_
    (mem_selection_preimage_iff.trans (Submodule.mem_inf.trans (and_congr Iff.rfl aeval_mem_submodule_pow))).symm)
  exact ⟨fun h => ⟨h.1 (), fun i => h.2 i⟩, fun h => ⟨fun _ => h.1, fun i => h.2 i⟩⟩

end int_102.Sub

namespace Fin_101
variable {M : Fin_101.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem subspace_reindex_bound (e : κ ≃ ι) (X : M.Sub κ) :
    eta_100 (M := M) (X.exi_108 (complexity_select_option R e)) = eta_100 X := by
  classical
  have a : complexity_select_option R e.symm * complexity_select_option R e = 1 := by rw [selection_matrix_mul_1, e.self_comp_symm, selection_complexity_id]
  have b : complexity_select_option R e * complexity_select_option R e.symm = 1 := by rw [selection_matrix_mul_1, e.symm_comp_self, selection_complexity_id]
  rw [← int_102.Sub.map_eq_comap_of_inverse_2 a b]
  refine le_antisymm (map_size_le _ X) ?_
  calc eta_100 X = eta_100 ((X.map (complexity_select_option R e.symm)).map (complexity_select_option R e)) := by rw [int_102.Sub.ring_map_comp_compatible, b, int_102.Sub.map_one_1]
    _ ≤ _ := map_size_le _ _
private theorem submodule_pair_multiplier (S : M.Sub ι) (T : M.Sub κ) :
    eta_100 (M := M) (T.sum_bilinear_columns_mul_transpose S) = eta_100 (M := M) (S.sum_bilinear_columns_mul_transpose T) := by
  rw [int_102.Sub.tensor_swap_matrix, int_102.Sub.swap_matrix_eq_selector]
  exact subspace_reindex_bound (Equiv.prodComm ι κ) _
private theorem inf_power_comparison (S : M.Sub ι) (U : M.Sub Unit) :
    eta_100 (M := M) (S.sum_bilinear_columns_mul_transpose U) = eta_100 (M := M) (S ⊓ U.pow ι) := by
  rw [int_102.Sub.inf_pow_eq_matrix_image, int_102.Sub.unit_pair_selection_matrix]
  exact subspace_reindex_bound (Equiv.prodPUnit ι).symm _
end Fin_101

def Fin_101.Indep (M : Fin_101.{u} R) (𝒲 h_arg_9097 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ], ∀ S ∈ 𝒲 ι, ∀ T ∈ h_arg_9097 κ,
    Fin_101.eta_100 (M := M) (S.sum_bilinear_columns_mul_transpose T) = Fin_101.eta_100 S * Fin_101.eta_100 T

namespace Fin_101.Indep
variable {M : Fin_101.{u} R} {𝒲 h_arg_9097 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} {ι ι' κ : Type}
  [Fintype ι] [Fintype ι'] [Fintype κ]
theorem symm (h : M.Indep 𝒲 h_arg_9097) : M.Indep h_arg_9097 𝒲 := by
  intro ι κ _ _ S hS T hT
  rw [← submodule_pair_multiplier, h T hT S hS, mul_comm]
variable (h : M.Indep 𝒲 h_arg_9097) (c : int_102.Closed_1 𝒲) (c' : int_102.Closed_1 h_arg_9097)
include h c c'
theorem exists_ratio_multiplier_of_finite_rank {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ h_arg_9097 Unit) :
    Fin_101.eta_100 (M := M) (S ⊓ U.pow ι) = Fin_101.eta_100 S * Fin_101.eta_100 U := by
  rw [← inf_power_comparison]
  exact h S hS U hU
private theorem map_inf_power {μ : Type} [Fintype μ] {A : M.Sub μ} (hA : A ∈ 𝒲 μ) {U : M.Sub Unit}
    (hU : U ∈ h_arg_9097 Unit) (t : Matrix ι μ R) : (A ⊓ U.pow μ).map t = A.map t ⊓ U.pow ι := by
  have le : (A ⊓ U.pow μ).map t ≤ A.map t ⊓ U.pow ι := by
    refine le_inf (int_102.Sub.map_monomial_1 t inf_le_left) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
    have hx' := int_102.Sub.aeval_mem_submodule_pow.1 (Submodule.mem_inf.1 hx).2
    refine int_102.Sub.aeval_mem_submodule_pow.2 fun j => ?_
    have := U.1.sum_mem (t := Finset.univ) (f := fun m => t j m • fun _ : Unit => x m)
      fun m _ => U.1.smul_mem _ (hx' m)
    convert this using 1
    funext
    simp [binary_map_apply_eq_sum, Finset.sum_apply]
  refine eq_of_le_of_rank_ge le (le_of_eq ?_)
  have e1 := weight_eq_map_add_inf_ker t (A ⊓ U.pow μ)
  have e2 := weight_eq_map_add_inf_ker t A
  rw [inf_right_comm, exists_ratio_multiplier_of_finite_rank h c c' (c.inf A hA _ (c.comap t ⊥ (c.bot ι))) hU,
    exists_ratio_multiplier_of_finite_rank h c c' hA hU] at e1
  rw [exists_ratio_multiplier_of_finite_rank h c c' (c.map t A hA) hU]
  linear_combination e1 - Fin_101.eta_100 U * e2
private theorem bounded_sublattice_pair_of_integer_coordinates : BoundedSublatticePair (int_102.Closed_1.dis_101 c) (int_102.Closed_1.dis_101 c') := by
  refine ⟨c.bot Unit, int_102.Closed_1.top_mem_family c Unit, c'.bot Unit, int_102.Closed_1.top_mem_family c' Unit,
    fun U hU V hV => ?_⟩
  have e : V.pow Unit = V :=
    int_102.Sub.ext fun x => int_102.Sub.aeval_mem_submodule_pow.trans ⟨fun hx => hx (), fun hx _ => hx⟩
  simpa only [e, Fin_101.val_eq_ratio_multiplier] using exists_ratio_multiplier_of_finite_rank h c c' hU hV
theorem subspace_product_inf (v : Matrix ι κ R) {V : κ → M.Sub Unit} (hV : ∀ i, V i ∈ 𝒲 Unit) {U : M.Sub Unit}
    (hU : U ∈ h_arg_9097 Unit) : int_102.Sub.is_unit_of_specialized_block_matrix v (fun i => V i ⊓ U) = int_102.Sub.is_unit_of_specialized_block_matrix v V ⊓ U.pow ι := by
  rw [int_102.Sub.block_subspace_eq_map_product, int_102.Sub.block_subspace_eq_map_product, int_102.Sub.product_inf_eq_inf_pow]
  exact map_inf_power h c c' (int_102.Closed_1.weighted_product_mem_1 c hV) hU _
variable {y y' z z' : M.F} (hm : M.paired_integrals_eq_diagonal = 1) (hy : ∀ a, y.step a ∈ 𝒲 Unit)
  (hz : ∀ a, z.step a ∈ h_arg_9097 Unit)
include hm hy hz
theorem sum_distribution_eq_map_add (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ h_arg_9097 Unit) :
    Mri_100.theta_add_two_smul (y ⊞₂ z) (y' ⊞₂ z') = ((Mri_100.theta_add_two_smul y y').prod (Mri_100.theta_add_two_smul z z')).map fun p => p.1 + p.2 :=
  (bounded_sublattice_pair_of_integer_coordinates h c c').sum_distribution_eq_map_add hy hz hy' hz'
theorem dist_orthogonal_sum_sq (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ h_arg_9097 Unit)
    (h0 : y.mul_volume_ball_le_lintegral_of_circle_average = y'.mul_volume_ball_le_lintegral_of_circle_average) : dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 :=
  (bounded_sublattice_pair_of_integer_coordinates h c c').dist_orthogonal_sum_sq hy hz hy' hz' hm h0
end Fin_101.Indep

theorem configuration_measure_condition_1.alg_100 {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {K : Type} [Field K]
    {M : Fin_101.{u} K} {Q : configuration_space N → Prop} {F : configuration_space N → M.F} (h : configuration_measure_condition_1 Q F)
    {I I' : Finset N} (hd : Disjoint I I') :
    M.Indep (fun ι _ => {S | int_102.GeneratedSublattice (configuration_subspaces Q F I) ι S})
      fun ι _ => {S | int_102.GeneratedSublattice (configuration_subspaces Q F I') ι S} := by
  intro ι κ _ _ S hS T hT
  exact h I I' hd S T hS hT

end Ari_102
