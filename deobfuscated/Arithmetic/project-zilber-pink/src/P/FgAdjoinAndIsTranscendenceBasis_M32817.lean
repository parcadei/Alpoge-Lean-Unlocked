module

public import P.Core_M84332
import P.IntegralDifferentialBasis_M87291
import P.ExistsMultipleOfEigenvalueMem_M10939

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102

variable {K : Type} [Field K] {M : Fin_101.{0} K}

structure MonodromySubspaceConditions (M : Fin_101.{0} K) (ι : Type) where
  π : ι →₀ M.toint_102.admissible_endomorphisms
  idem : ∀ i, π i * π i = π i
  ske_100 : ∀ i i', i ≠ i' → π i * π i' = 0
  total : π.sum (fun _ f => f) = 1

namespace MonodromySubspaceConditions
variable {ι : Type} (G : MonodromySubspaceConditions M ι)
open Classical in
def thi_100 (s : Set ι) : M.toint_102.admissible_endomorphisms := G.π.sum fun i f => if i ∈ s then f else 0
def fg_adjoin_and_is_transcendence_basis (s : Set ι) : M.Sub Unit := Sub.transform_submodule (G.thi_100 s) ⊤
def GradedWittAction (S : M.Sub Unit) : Prop := ∀ i, S.transform_submodule (G.π i) ≤ S

open Classical in
private theorem field_realization_eq_coordinates (s : Set ι) : G.thi_100 s = ∑ i ∈ G.π.support, if i ∈ s then G.π i else 0 := rfl
open Classical in
private theorem projection_sum_mul_projection (s : Set ι) (i : ι) : G.thi_100 s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [field_realization_eq_coordinates, Finset.sum_mul]
  by_cases hi : i ∈ G.π.support
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [G.ske_100 j i hj]) (absurd hi)]
    simp [G.idem]
  · simp [Finsupp.notMem_support_iff.1 hi]
theorem frame_matrix_singleton (i : ι) : G.thi_100 {i} = G.π i := by
  classical
  simp [MonodromySubspaceConditions.thi_100, Finsupp.sum, eq_comm]
theorem frame_matrix_mul (s s' : Set ι) : G.thi_100 s * G.thi_100 s' = G.thi_100 (s ∩ s') := by
  classical
  rw [field_realization_eq_coordinates G s', Finset.mul_sum, field_realization_eq_coordinates G (s ∩ s')]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_ite, mul_zero, projection_sum_mul_projection]
  split_ifs <;> simp_all
theorem frame_measure_univ : G.thi_100 Set.univ = 1 := by
  simpa [thi_100] using G.total
theorem frame_matrix_disjoint_union {s s' : Set ι} (h : Disjoint s s') : G.thi_100 (s ∪ s') = G.thi_100 s + G.thi_100 s' := by
  classical
  simp only [field_realization_eq_coordinates, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hs : i ∈ s <;> simp [hs, Set.disjoint_left.1 h]
private theorem frame_matrix_comp_eq_inter (s s' : Set ι) (w : M.toint_102.W) :
    (G.thi_100 s).1 ((G.thi_100 s').1 w) = (G.thi_100 (s ∩ s')).1 w := by
  rw [← G.frame_matrix_mul]; rfl
private theorem power_series_sub_mem {s : Set ι} {x : Unit → M.toint_102.W} :
    x ∈ (G.fg_adjoin_and_is_transcendence_basis s).1 ↔ (G.thi_100 s).1 (x ()) = x () := by
  refine ⟨?_, fun h => ⟨x, trivial, funext fun _ => h⟩⟩
  rintro ⟨y, -, rfl⟩
  exact (G.frame_matrix_comp_eq_inter s s _).trans (by rw [Set.inter_self]; rfl)
private theorem frame_image_le_of_projections {s : Set ι} {A S : M.Sub Unit} (h : ∀ i ∈ s, A.transform_submodule (G.π i) ≤ S) :
    A.transform_submodule (G.thi_100 s) ≤ S := by
  classical
  rw [field_realization_eq_coordinates]
  refine Finset.sum_induction _ (fun f => A.transform_submodule f ≤ S)
    (fun f g hf hg => (Sub.transform_add_le_sup f g A).trans (sup_le hf hg))
    (by simp [Sub.transform_zero]) fun i _ => ?_
  split_ifs <;> simp_all [Sub.transform_zero]
private theorem frame_submodule_singleton (i : ι) : G.fg_adjoin_and_is_transcendence_basis {i} = Sub.transform_submodule (G.π i) ⊤ := by
  rw [fg_adjoin_and_is_transcendence_basis, G.frame_matrix_singleton]
private theorem transform_frame_mul_le (s : Set ι) (f : M.toint_102.admissible_endomorphisms) (A : M.Sub Unit) :
    A.transform_submodule (G.thi_100 s * f) ≤ G.fg_adjoin_and_is_transcendence_basis s := by
  exact (Sub.transform_submodule_mul _ _ _).trans_le ((Sub.transform_submodule_galois_connection _).monotone_l le_top)
theorem span_mono_of_nonzero_mem {s s' : Set ι} (h : ∀ i ∈ s, G.π i ≠ 0 → i ∈ s') : G.fg_adjoin_and_is_transcendence_basis s ≤ G.fg_adjoin_and_is_transcendence_basis s' := by
  refine G.frame_image_le_of_projections fun i hi => ?_
  by_cases h0 : G.π i = 0
  · simp [h0, Sub.transform_zero]
  · simpa [G.projection_sum_mul_projection, h i hi h0] using G.transform_frame_mul_le s' (G.π i) ⊤
theorem coordinate_subspace_univ : G.fg_adjoin_and_is_transcendence_basis Set.univ = ⊤ := by
  rw [fg_adjoin_and_is_transcendence_basis, frame_measure_univ, Sub.transform_submodule_one]
theorem generated_empty_eq_bot : G.fg_adjoin_and_is_transcendence_basis ∅ = ⊥ := by
  simp [fg_adjoin_and_is_transcendence_basis, thi_100, Finsupp.sum, Sub.transform_zero]
theorem subspace_intersection_formula (s s' : Set ι) : G.fg_adjoin_and_is_transcendence_basis (s ∩ s') = G.fg_adjoin_and_is_transcendence_basis s ⊓ G.fg_adjoin_and_is_transcendence_basis s' := by
  refine le_antisymm (le_inf (G.span_mono_of_nonzero_mem fun i hi _ => hi.1) (G.span_mono_of_nonzero_mem fun i hi _ => hi.2))
    fun x ⟨h₁, h₂⟩ => G.power_series_sub_mem.2 ?_
  rw [← G.frame_matrix_comp_eq_inter, G.power_series_sub_mem.1 h₂, G.power_series_sub_mem.1 h₁]
theorem functional_sub_le_of_replacement {s : Set ι} {S : M.Sub Unit} (h : ∀ i ∈ s, G.fg_adjoin_and_is_transcendence_basis {i} ≤ S) : G.fg_adjoin_and_is_transcendence_basis s ≤ S := by
  exact G.frame_image_le_of_projections fun i hi => (G.frame_submodule_singleton i).symm.trans_le (h i hi)
theorem transform_le_of_singletons {s : Set ι} {S : M.Sub Unit} {f : M.toint_102.admissible_endomorphisms}
    (h : ∀ i ∈ s, (G.fg_adjoin_and_is_transcendence_basis {i}).transform_submodule f ≤ S) :
    (G.fg_adjoin_and_is_transcendence_basis s).transform_submodule f ≤ S := by
  exact (Sub.transform_submodule_galois_connection f).l_le (G.functional_sub_le_of_replacement fun i hi => (Sub.transform_submodule_galois_connection f).le_u (h i hi))
theorem map_adjoin_le_adjoin_image {f : M.toint_102.admissible_endomorphisms} {φ : ι → ι}
    (h : ∀ i, f * G.π i = G.π (φ i) * f * G.π i)
    (s : Set ι) : (G.fg_adjoin_and_is_transcendence_basis s).transform_submodule f ≤ G.fg_adjoin_and_is_transcendence_basis (φ '' s) := by
  refine G.transform_le_of_singletons fun i hi => ?_
  rw [G.frame_submodule_singleton, ← Sub.transform_submodule_mul, h, ← G.frame_matrix_singleton (φ i), mul_assoc]
  exact (G.transform_frame_mul_le _ _ _).trans (G.span_mono_of_nonzero_mem fun j hj _ => ⟨i, hi, hj.symm⟩)
theorem graded_witt_action_of_intertwining {f : M.toint_102.admissible_endomorphisms} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) :
    G.GradedWittAction (Sub.transform_submodule_2 f ⊥) := by
  refine fun i => (Sub.transform_submodule_galois_connection f).le_u ?_
  rw [← Sub.transform_submodule_mul, h, Sub.transform_submodule_mul, le_bot_iff.1 ((Sub.transform_submodule_galois_connection f).l_u_le ⊥)]
  exact (Sub.transform_submodule_galois_connection _).l_bot.le
private theorem GradedWittAction.inf_coordinate_union_eq_sup {G : MonodromySubspaceConditions M ι} {S : M.Sub Unit} (h : G.GradedWittAction S) {s s' : Set ι}
    (hs : Disjoint s s') : S ⊓ G.fg_adjoin_and_is_transcendence_basis (s ∪ s') = S ⊓ G.fg_adjoin_and_is_transcendence_basis s ⊔ S ⊓ G.fg_adjoin_and_is_transcendence_basis s' := by
  refine le_antisymm (fun x ⟨hS, hu⟩ => ?_)
    (sup_le (inf_le_inf_left _ (G.span_mono_of_nonzero_mem fun i hi _ => .inl hi))
    (inf_le_inf_left _ (G.span_mono_of_nonzero_mem fun i hi _ => .inr hi)))
  have part t : (fun _ => (G.thi_100 t).1 (x ())) ∈ (S ⊓ G.fg_adjoin_and_is_transcendence_basis t).1 :=
    ⟨G.frame_image_le_of_projections (fun i _ => h i) ⟨x, hS, rfl⟩, (Sub.transform_submodule_galois_connection _).monotone_l le_top ⟨x, hS, rfl⟩⟩
  convert Submodule.add_mem_sup (part s) (part s') using 1
  exact funext fun _ => (G.power_series_sub_mem.1 hu).symm.trans (congrArg (fun f => f.1 (x ())) (G.frame_matrix_disjoint_union hs))
private theorem GradedWittAction.coordinate_union_dimension_formula {G : MonodromySubspaceConditions M ι} {S : M.Sub Unit} (h : G.GradedWittAction S) {s s' : Set ι}
    (hs : Disjoint s s') : eta_100 (S ⊓ G.fg_adjoin_and_is_transcendence_basis (s ∪ s')) = eta_100 (S ⊓ G.fg_adjoin_and_is_transcendence_basis s) + eta_100 (S ⊓ G.fg_adjoin_and_is_transcendence_basis s') := by
  have e : G.fg_adjoin_and_is_transcendence_basis s ⊓ G.fg_adjoin_and_is_transcendence_basis s' = ⊥ := by rw [← G.subspace_intersection_formula, hs.inter_eq, G.generated_empty_eq_bot]
  rw [h.inf_coordinate_union_eq_sup hs, ← weight_sup_add_weight_inf,
    le_bot_iff.1 ((inf_le_inf inf_le_right inf_le_right).trans e.le), bottom_weight_eq_zero, add_zero]
theorem GradedWittAction.intersection_multiplier_eq_sum {G : MonodromySubspaceConditions M ι} {S : M.Sub Unit} (h : G.GradedWittAction S) {κ : Type} (t : Finset κ)
    (s : κ → Set ι) (hs : (t : Set κ).PairwiseDisjoint s) :
    eta_100 (S ⊓ G.fg_adjoin_and_is_transcendence_basis (⋃ k ∈ t, s k)) = ∑ k ∈ t, eta_100 (S ⊓ G.fg_adjoin_and_is_transcendence_basis (s k)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [G.generated_empty_eq_bot, bottom_weight_eq_zero]
  | insert k t hk ih =>
    rw [Finset.sum_insert hk, Finset.set_biUnion_insert, h.coordinate_union_dimension_formula, ih (hs.subset (by simp))]
    exact Set.disjoint_iUnion₂_right.2 fun j hj => hs (by simp) (by simp [hj])
      fun e => hk (e ▸ hj)
end MonodromySubspaceConditions

section h_arg_2071
variable {ι : Type} [Fintype ι]
theorem submodule_eq_span_tensors (b : Submodule K (ι → K)) (U : M.Sub Unit) : ∃ S : M.Sub ι,
    S.1 = Submodule.span K
      {x | ∃ v ∈ b, ∃ w : M.toint_102.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w} := by
  obtain ⟨t, s, h⟩ := MatrixSpan_1.exists_lifted_field_basis b
  exact ⟨_, h.map_power_eq_induced_submodule U⟩
def sum_bilinear_columns_mul_transpose (b : Submodule K (ι → K)) (U : M.Sub Unit) : M.Sub ι := (submodule_eq_span_tensors b U).choose
private theorem transpose_image_eq_induced_submodule (b : Submodule K (ι → K)) (U : M.Sub Unit) :
    (sum_bilinear_columns_mul_transpose b U).1 = MatrixSpan_1.induced_coordinate_submodule b U := by
  exact (submodule_eq_span_tensors b U).choose_spec
theorem exists_multiplier_of_le_of_subset {b : Submodule K (ι → K)} {U : M.Sub Unit} {S : M.Sub ι} :
    sum_bilinear_columns_mul_transpose b U ≤ S ↔ ∀ v ∈ b, U.homogeneous_gradient_estimate v ≤ S := by
  show (sum_bilinear_columns_mul_transpose b U).1 ≤ S.1 ↔ _
  rw [transpose_image_eq_induced_submodule, Submodule.span_le]
  constructor
  · intro hS v wed_100 x hx
    obtain ⟨w, hw, rfl⟩ := Sub.mem_scalar_family_iff.1 hx
    exact hS ⟨v, wed_100, w, hw, rfl⟩
  · rintro hS _ ⟨v, wed_100, w, hw, rfl⟩
    exact hS v wed_100 (Sub.mem_scalar_family_iff.2 ⟨w, hw, rfl⟩)
theorem bilinear_columns_submodule_sup (b b' : Submodule K (ι → K)) (U : M.Sub Unit) :
    sum_bilinear_columns_mul_transpose (b ⊔ b') U = sum_bilinear_columns_mul_transpose b U ⊔ sum_bilinear_columns_mul_transpose b' U := by
  refine le_antisymm (exists_multiplier_of_le_of_subset.2 fun v wed_100 x hx => ?_)
    (sup_le (exists_multiplier_of_le_of_subset.2 fun v wed_100 => exists_multiplier_of_le_of_subset.1 le_rfl v (Submodule.mem_sup_left wed_100))
      (exists_multiplier_of_le_of_subset.2 fun v wed_100 => exists_multiplier_of_le_of_subset.1 le_rfl v (Submodule.mem_sup_right wed_100)))
  obtain ⟨c, hc, c', hc', rfl⟩ := Submodule.mem_sup.1 wed_100
  obtain ⟨w, hw, rfl⟩ := Sub.mem_scalar_family_iff.1 hx
  simp only [Pi.add_apply, add_smul]
  exact Submodule.add_mem_sup (exists_multiplier_of_le_of_subset.1 le_rfl c hc (Sub.mem_scalar_family_iff.2 ⟨w, hw, rfl⟩))
    (exists_multiplier_of_le_of_subset.1 le_rfl c' hc' (Sub.mem_scalar_family_iff.2 ⟨w, hw, rfl⟩))
theorem bilinear_columns_submodule_inf (b b' : Submodule K (ι → K)) (U : M.Sub Unit) :
    sum_bilinear_columns_mul_transpose (b ⊓ b') U = sum_bilinear_columns_mul_transpose b U ⊓ sum_bilinear_columns_mul_transpose b' U := by
  ext x
  simp [transpose_image_eq_induced_submodule, MatrixSpan_1.mem_induced_coordinate_submodule_iff, forall_and] <;> tauto
theorem column_weight_eq_finrank_mul (b : Submodule K (ι → K)) (U : M.Sub Unit) :
    eta_100 (sum_bilinear_columns_mul_transpose b U) = Module.finrank K b * eta_100 U := by
  obtain ⟨t, s, h⟩ := MatrixSpan_1.exists_lifted_field_basis b
  exact (congrArg eta_100 (Subtype.ext ((transpose_image_eq_induced_submodule b U).trans (h.map_power_eq_induced_submodule U).symm))).trans
    (h.dimension_map_lifted_basis U)
end h_arg_2071

section IteratedIdealBounds
variable {κ : Type} [Fintype κ] {A B : M.Sub κ}
theorem exists_induced_quotient_map (hBA : B ≤ A) (t : Matrix κ κ M.toint_102.admissible_endomorphisms) (hA : A.matrix_image_submodule t ≤ A)
    (hB : B.matrix_image_submodule t ≤ B) :
    ∃ g : (M.toCompleteStrictRank.sq_le_sum_norm_pow_sq A B hBA (rel_ne_top_of_generic_fiberwise _ _)).toint_102.admissible_endomorphisms, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨endomorphism_matrix_action t x.1, hA ⟨x.1, x.2, rfl⟩⟩ := by
  exact MatrixSpan_1.exists_induced_quotient_map hBA t hA hB
def relative_endomorphism_algebra (b a : M.Sub Unit) : Subalgebra K M.toint_102.admissible_endomorphisms where
  carrier := {f | a.transform_submodule f ≤ a ∧ b.transform_submodule f ≤ b}
  mul_mem' {f g} hf hg :=
    ⟨(Sub.transform_submodule_mul f g a).trans_le (((Sub.transform_submodule_galois_connection f).monotone_l hg.1).trans hf.1),
    (Sub.transform_submodule_mul f g b).trans_le (((Sub.transform_submodule_galois_connection f).monotone_l hg.2).trans hf.2)⟩
  add_mem' {f g} hf hg := ⟨(Sub.transform_add_le_sup f g a).trans (sup_le hf.1 hg.1),
    (Sub.transform_add_le_sup f g b).trans (sup_le hf.2 hg.2)⟩
  algebraMap_mem' r := by
    constructor <;> rintro _ ⟨x, hx, rfl⟩ <;> exact Submodule.smul_mem _ r hx
theorem exists_interval_subspace_map {b a : M.Sub Unit} (h : b ≤ a) :
    ∃ ψ : relative_endomorphism_algebra b a →ₐ[K] (M.interval_rank_measure b a h).toint_102.admissible_endomorphisms,
      (∀ f (S : M.Sub Unit), S ≤ a →
        (interval_subspace_map h Unit S).transform_submodule (ψ f) = interval_subspace_map h Unit (S.transform_submodule f.1)) ∧
    ∀ f, ψ f = 0 ↔ a.transform_submodule f.1 ≤ b := by
  have ha (f : relative_endomorphism_algebra b a) : a.transform_submodule f.1 ≤ a := f.2.1
  choose g hg using fun f : relative_endomorphism_algebra b a => MatrixSpan_1.exists_compatible_endomorphism_1 h f.1 f.2.1 f.2.2
  have e := MatrixSpan_1.compatible_endomorphisms_algebra_map h (R := K)
  refine ⟨{
      toFun := g
      map_one' := (hg 1).plane_interpolation_bound (by simpa using e 1) (ha 1)
      map_mul' := fun f f' => (hg _).plane_interpolation_bound ((hg f).mul (hg f') f'.2.1) (ha _)
      map_zero' := (hg 0).plane_interpolation_bound (by simpa using e 0) (ha 0)
      map_add' := fun f f' => (hg _).plane_interpolation_bound ((hg f).add (hg f') f.2.1 f'.2.1) (ha _)
      commutes' := fun r => (hg _).plane_interpolation_bound (e r) (ha _) },
    fun f S hS => (hg f).interval_map_transform_eq f.2.1 hS, fun f => (hg f).valuation_bound_zero_iff f.2.1⟩
end IteratedIdealBounds

end Ari_102.Pri_101.prime_power_bound_condition
