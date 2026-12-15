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
theorem int_102.generated_sublattice_closed {M : int_102.{u} R} (𝒰 : Set (M.Sub Unit)) : int_102.Closed_1 fun ι _ => {S | int_102.GeneratedSublattice 𝒰 ι S} :=
  ⟨fun ι _ => .bot ι, fun _ hA _ hB => .inf hA hB, fun _ hA _ hB => .sup hA hB, fun t _ h => .map t h,
    fun t _ h => .comap t h⟩
theorem Fin_101.closed_subspace_divisor_family {M : Fin_101.{u} R} (𝒰 : Set (M.Sub Unit)) : int_102.Closed_1 fun ι _ => M.SubspaceDivisorData 𝒰 ι := by
  have lift : ∀ {ι : Type} [Fintype ι] {A : M.Sub ι}, A ∈ M.SubspaceDivisorData 𝒰 ι ↔ ∃ B, (M.generated_measure_inclusion 𝒰).app ι B = A :=
    (M.mem_inclusion_range_iff 𝒰).symm
  refine ⟨fun ι _ => lift.2 ⟨⊥, int_102.Hom.app_bot _⟩, fun _ hA _ hB => ?_, fun _ hA _ hB => ?_, fun t _ hA => ?_,
    fun t _ hA => ?_⟩ <;> obtain ⟨A, rfl⟩ := lift.1 hA
  · obtain ⟨B, rfl⟩ := lift.1 hB
    exact lift.2 ⟨_, int_102.Hom.app_inf _ A B⟩
  · obtain ⟨B, rfl⟩ := lift.1 hB
    exact lift.2 ⟨_, int_102.Hom.app_sup _ A B⟩
  · exact lift.2 ⟨_, int_102.Hom.map_polynomial_action _ t A⟩
  · exact lift.2 ⟨_, int_102.Hom.matrix_identity_2 _ t A⟩

namespace int_102.Closed_1
variable {M : int_102.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : int_102.Closed_1 𝒲)
include c
private theorem top (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix ι ι R) _ (c.bot ι)
private theorem wei_100 {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι} (h : ∀ j, A j ∈ 𝒲 ι) :
    int_102.Sub.wei_100 A ∈ 𝒲 (ι × J) := by
  rw [int_102.Sub.coordinate_product_eq_inf]
  exact Finset.inf_induction (c.top _) c.inf fun j _ => c.comap _ _ (h j)
private def dis_101 : Sublattice (M.Sub Unit) := ⟨𝒲 Unit, fun _ a _ b => c.sup _ a _ b, fun _ a _ b => c.inf _ a _ b⟩
end int_102.Closed_1

namespace int_102.Sub
variable {M : int_102.{u} R} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
private theorem mem_product_iff_columns_rows {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.sum_bilinear_columns_mul_transpose T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr mem_weighted_product_iff (mem_matrix_preimage_iff.trans ?_)
  rw [matrix_action_eq_reindex Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact mem_weighted_product_iff
open Classical in
theorem tensor_swap_matrix (S : M.Sub ι) (T : M.Sub κ) :
    T.sum_bilinear_columns_mul_transpose S = (S.sum_bilinear_columns_mul_transpose T).exi_108 fun (p : ι × κ) (q : κ × ι) => if p = q.swap then 1 else 0 :=
  ext_apply_of_mem fun x => by
    refine Iff.trans ?_ mem_matrix_preimage_iff.symm
    rw [matrix_action_eq_reindex Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
    exact mem_product_iff_columns_rows.trans (and_comm.trans (mem_product_iff_columns_rows (x := fun k => x k.swap)).symm)
open Classical in
theorem inf_pow_eq_matrix_image (S : M.Sub ι) (U : M.Sub Unit) :
    S.sum_bilinear_columns_mul_transpose U = (S ⊓ U.pow ι).exi_108 fun (i : ι) (p : ι × Unit) => if i = p.1 then 1 else 0 :=
  ext_apply_of_mem fun x => by
    refine Iff.trans ?_ mem_matrix_preimage_iff.symm
    rw [matrix_action_eq_reindex (fun i => (i, ())) _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
    exact mem_product_iff_columns_rows.trans (and_congr ⟨fun h => h (), fun h _ => h⟩ (aeval_mem_submodule_pow (x := fun i => x (i, ()))).symm)

private theorem product_inf_eq_inf_pow (V : κ → M.Sub Unit) (U : M.Sub Unit) :
    (wei_100 fun i => V i ⊓ U) = wei_100 V ⊓ U.pow (Unit × κ) :=
  ext_apply_of_mem fun x => by
    simp only [mem_inf_iff_1, mem_weighted_product_iff, aeval_mem_submodule_pow, forall_and, Prod.forall]
    exact and_congr Iff.rfl ⟨fun h _ => h, fun h => h ()⟩
end int_102.Sub

namespace Fin_101
variable {M : Fin_101.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem subspace_reindex_of_indicator (e : κ ≃ ι) (t : Matrix κ ι R) (h₁ : ∀ k, t k (e k) = 1)
    (h₀ : ∀ k i, i ≠ e k → t k i = 0) (X : M.Sub κ) : eta_100 (M := M) (X.exi_108 t) = eta_100 X := by
  have exists_theta_mem_mul_with_smul_identity : (X.exi_108 t).map t = X := int_102.Sub.ext_apply_of_mem fun y => by
    simp only [int_102.Sub.variable_pow_eq_sum_iff_map, int_102.Sub.mem_matrix_preimage_iff, matrix_action_eq_reindex e t h₁ h₀]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa using hy, by simp⟩⟩
  have ker : X.exi_108 t ⊓ int_102.Sub.exi_108 t ⊥ = ⊥ := bot_unique fun x hx => int_102.Sub.mem_bot_of_empty_variables.2 <| by
    have := int_102.Sub.mem_bot_of_empty_variables.1 (int_102.Sub.mem_matrix_preimage_iff.1 hx.2)
    rw [matrix_action_eq_reindex e t h₁ h₀] at this
    exact funext fun i => by simpa using congrFun this (e.symm i)
  rw [weight_eq_map_add_inf_ker t, exists_theta_mem_mul_with_smul_identity, ker, bottom_weight_eq_zero, add_zero]
open Classical in
private theorem submodule_pair_multiplier (S : M.Sub ι) (T : M.Sub κ) : eta_100 (M := M) (T.sum_bilinear_columns_mul_transpose S) = eta_100 (M := M) (S.sum_bilinear_columns_mul_transpose T) := by
  rw [int_102.Sub.tensor_swap_matrix]
  exact subspace_reindex_of_indicator (Equiv.prodComm ι κ) _ (fun k => by simp) (fun k i h => ite_eq_right fun e => h (by simp [e])) _
open Classical in
private theorem inf_power_comparison (S : M.Sub ι) (U : M.Sub Unit) :
    eta_100 (M := M) (S.sum_bilinear_columns_mul_transpose U) = eta_100 (M := M) (S ⊓ U.pow ι) := by
  rw [int_102.Sub.inf_pow_eq_matrix_image]
  exact subspace_reindex_of_indicator (Equiv.prodPUnit ι).symm _ (fun k => by simp)
    (fun k i h => ite_eq_right fun e => h (by simp [e])) _

end Fin_101

def Fin_101.Indep (M : Fin_101.{u} R) (𝒲 h_arg_9097 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ], ∀ S ∈ 𝒲 ι, ∀ T ∈ h_arg_9097 κ,
    Fin_101.eta_100 (M := M) (S.sum_bilinear_columns_mul_transpose T) = Fin_101.eta_100 S * Fin_101.eta_100 T

namespace Fin_101.Indep
variable {M : Fin_101.{u} R} {𝒲 h_arg_9097 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} {ι ι' κ : Type} [Fintype ι]
  [Fintype ι'] [Fintype κ]
theorem symm (h : M.Indep 𝒲 h_arg_9097) : M.Indep h_arg_9097 𝒲 := fun T hT S hS => by
  rw [submodule_pair_multiplier, h S hS T hT, mul_comm]
variable (h : M.Indep 𝒲 h_arg_9097) (c : int_102.Closed_1 𝒲) (c' : int_102.Closed_1 h_arg_9097)
include h c c'
theorem exists_ratio_multiplier_of_finite_rank {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ h_arg_9097 Unit) :
    Fin_101.eta_100 (M := M) (S ⊓ U.pow ι) = Fin_101.eta_100 S * Fin_101.eta_100 U := by
  rw [← inf_power_comparison, h S hS U hU]
theorem subspace_product_inf (v : Matrix ι κ R) {V : κ → M.Sub Unit} (hV : ∀ i, V i ∈ 𝒲 Unit) {U : M.Sub Unit}
    (hU : U ∈ h_arg_9097 Unit) : int_102.Sub.is_unit_of_specialized_block_matrix v (fun i => V i ⊓ U) = int_102.Sub.is_unit_of_specialized_block_matrix v V ⊓ U.pow ι := by
  rw [int_102.Sub.block_subspace_eq_map_product, int_102.Sub.block_subspace_eq_map_product, int_102.Sub.product_inf_eq_inf_pow]
  generalize (fun j (p : Unit × κ) => v j p.2 : Matrix ι (Unit × κ) R) = t
  have hS := c.wei_100 hV
  refine eq_of_le_of_rank_ge (le_inf (int_102.Sub.map_monomial_1 t inf_le_left)
    ((int_102.Sub.map_monomial_1 t inf_le_right).trans (int_102.Sub.map_pow_le_pow_1 t U))) ?_
  have h₁ := weight_eq_map_add_inf_ker (M := M) t (int_102.Sub.wei_100 V ⊓ U.pow _)
  rw [inf_right_comm, h.exists_ratio_multiplier_of_finite_rank c c' hS hU, h.exists_ratio_multiplier_of_finite_rank c c' (c.inf _ hS _ (c.comap t _ (c.bot ι))) hU,
    weight_eq_map_add_inf_ker t (int_102.Sub.wei_100 V)] at h₁
  rw [h.exists_ratio_multiplier_of_finite_rank c c' (c.map t _ hS) hU]
  linarith
private theorem bounded_sublattice_pair_of_integer_coordinates : BoundedSublatticePair (L := M.Sub Unit) c.dis_101 c'.dis_101 :=
  ⟨c.bot _, c.top _, c'.bot _, c'.top _, fun U hU V hV => by
    simpa only [int_102.Sub.pow_unit_1, val_eq_ratio_multiplier] using h.exists_ratio_multiplier_of_finite_rank c c' hU hV⟩
variable {y y' z z' : M.F} (hm : M.paired_integrals_eq_diagonal = 1) (hy : ∀ a, y.step a ∈ 𝒲 Unit) (hz : ∀ a, z.step a ∈ h_arg_9097 Unit)
include hm hy hz
theorem sum_distribution_eq_map_add (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ h_arg_9097 Unit) :
    Mri_100.theta_add_two_smul (y ⊞₂ z) (y' ⊞₂ z') = ((Mri_100.theta_add_two_smul y y').prod (Mri_100.theta_add_two_smul z z')).map fun p => p.1 + p.2 :=
  (h.bounded_sublattice_pair_of_integer_coordinates c c').sum_distribution_eq_map_add hy hz hy' hz'
theorem dist_orthogonal_sum_sq (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ h_arg_9097 Unit)
    (h0 : y.mul_volume_ball_le_lintegral_of_circle_average = y'.mul_volume_ball_le_lintegral_of_circle_average) : dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 :=
  (h.bounded_sublattice_pair_of_integer_coordinates c c').dist_orthogonal_sum_sq hy hz hy' hz' hm h0
end Fin_101.Indep

theorem configuration_measure_condition_1.alg_100 {N : Type} [SizedAtLeastTwo N] [DecidableEq N] {K : Type} [Field K] {M : Fin_101.{u} K}
    {Q : configuration_space N → Prop} {F : configuration_space N → M.F} (h : configuration_measure_condition_1 Q F) {I I' : Finset N} (hd : Disjoint I I') :
    M.Indep (fun ι _ => {S | int_102.GeneratedSublattice (configuration_subspaces Q F I) ι S}) fun ι _ => {S | int_102.GeneratedSublattice (configuration_subspaces Q F I') ι S} :=
  fun S hS T hT => h I I' hd S T hS hT

end Ari_102
