module

public import P.OneLeValuationOfIntegralRatios_M29954

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone int_102 int_102.Sub
namespace weighted_atlas_transform.FiniteMatrixSums_1
variable {K : Type} [Field K] {M : Fin_101.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

def local_sq_error_cutoff_estimate (z z' : M.F) (m : ℤ) (S : M.Sub ι) : M.Sub ι :=
  ((S ⊓ deriv_eq_sum_of_weighted_sum fun _ => z.step m) ⊔ deriv_eq_sum_of_weighted_sum fun _ => z.step (m + 1)) ⊓ deriv_eq_sum_of_weighted_sum fun _ => z'.step (-m)
def transfer_invariant_valuation_predicate (z z' : M.F) (S : M.Sub ι) : M.Sub ι := ⨆ m : ℤ, local_sq_error_cutoff_estimate z z' m S

variable {z z' : M.F} {R : ℕ} {e : ℤ → M.toint_102.admissible_endomorphisms}

theorem mem_graded_fraction_generators_mono : Monotone (transfer_invariant_valuation_predicate z z' : M.Sub ι → M.Sub ι) := fun _ _ h =>
  iSup_mono fun _ => inf_le_inf_right _ (sup_le_sup_right (inf_le_inf_right _ h) _)

theorem local_error_le_transfer (m : ℤ) (S : M.Sub ι) : local_sq_error_cutoff_estimate z z' m S ≤ transfer_invariant_valuation_predicate z z' S := le_iSup (fun m => local_sq_error_cutoff_estimate z z' m S) m

theorem submodule_sum_unit (U : M.Sub Unit) : (deriv_eq_sum_of_weighted_sum fun _ : Unit => U) = U :=
  Sub.ext fun x => (mem_coordinate_product_iff _ x).trans ⟨fun h => h (), fun h _ => h⟩

theorem endomorphism_mul_apply {f g k : M.toint_102.admissible_endomorphisms} (h : f * g = k) (w : M.W) : f.1 (g.1 w) = k.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val h) w

theorem successive_difference_apply (m : ℤ) (w : M.W) : (one_le_valuation_of_integral_ratios e m).1 w = (e m).1 w - (e (m + 1)).1 w := rfl

namespace ValuedChartConditions
variable (c : ValuedChartConditions z z' R e)
include c

theorem aeval_mem_submodule_pow {m : ℤ} {x : ι → M.W} : x ∈ (deriv_eq_sum_of_weighted_sum fun _ : ι => z.step m).1 ↔ ∀ i, (e m).1 (x i) = x i := by
  simp only [mem_coordinate_product_iff, ← c.prime_degree_bounds_map_cast_int_matrix, mem_idempotent_image_iff_fixed (c.idem m), forall_const]

theorem mem_step_iff_projection_fixed {m : ℤ} {x : ι → M.W} :
    x ∈ (deriv_eq_sum_of_weighted_sum fun _ : ι => z.step (m + 1)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = x i := by
  rw [← c.aeval_mem_submodule_pow, Int.cast_add, Int.cast_one]

theorem mem_opposite_step_iff_projection_zero {m : ℤ} {x : ι → M.W} : x ∈ (deriv_eq_sum_of_weighted_sum fun _ : ι => z'.step (-m)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = 0 := by
  simp only [mem_coordinate_product_iff, ← c.complement_projector_image_eq_step, mem_idempotent_image_iff_fixed (c.one_sub_idempotent _), forall_const]
  exact forall_congr' fun i => sub_eq_self

omit [Fintype ι] in
theorem sum_projection_eq (x : ι → M.W) : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, (fun i => (one_le_valuation_of_integral_ratios e m).1 (x i)) = x := by
  funext i
  have h := LinearMap.congr_fun (congrArg Subtype.val c.sum_over_fibers_1) (x i)
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply] at h
  rw [Finset.sum_apply]
  exact h

theorem compare_dominated_families (m : ℤ) (S : M.Sub ι) : local_sq_error_cutoff_estimate z z' m S = (S ⊓ deriv_eq_sum_of_weighted_sum fun _ => z.step m).transform_submodule (one_le_valuation_of_integral_ratios e m) := by
  refine le_antisymm ?_ (transform_submodule_le_iff.2 fun s hs => ⟨mem_adjoin_inv_iff_mul_pow_mem.2 ⟨s, hs, fun i => -(e (m + 1)).1 (s i), ?_, ?_⟩, ?_⟩)
  · rintro x ⟨hx, hx'⟩
    obtain ⟨s, hs, t, ht, rfl⟩ := mem_adjoin_inv_iff_mul_pow_mem.1 hx
    refine ⟨s, hs, funext fun i => ?_⟩
    have := c.mem_opposite_step_iff_projection_zero.1 hx' i
    rw [Pi.add_apply, map_add, c.mem_step_iff_projection_fixed.1 ht i] at this
    change (one_le_valuation_of_integral_ratios e m).1 (s i) = s i + t i
    rw [successive_difference_apply, c.aeval_mem_submodule_pow.1 hs.2 i, sub_eq_add_neg, eq_neg_of_add_eq_zero_right this]
  · exact c.mem_step_iff_projection_fixed.2 fun i => by rw [map_neg, endomorphism_mul_apply (c.idem _)]
  · funext i
    rw [Pi.add_apply, successive_difference_apply, c.aeval_mem_submodule_pow.1 hs.2 i, sub_eq_add_neg]
  · exact c.mem_opposite_step_iff_projection_zero.2 fun i => endomorphism_mul_apply (c.ordered_product_eq_zero (by omega)) _

theorem mem_fixed_image_iff {m : ℤ} {S : M.Sub ι} {x : ι → M.W} : x ∈ (local_sq_error_cutoff_estimate z z' m S).1 ↔
    ∃ s ∈ S.1, (∀ i, (e m).1 (s i) = s i) ∧ (fun i => (one_le_valuation_of_integral_ratios e m).1 (s i)) = x := by
  rw [c.compare_dominated_families, mem_transform_submodule_iff]
  simp only [mem_inf_iff_1, c.aeval_mem_submodule_pow, and_assoc]

theorem projection_mem_transfer {S : M.Sub ι} {x : ι → M.W} :
    x ∈ (transfer_invariant_valuation_predicate z z' S).1 ↔ ∀ m, (fun i => (one_le_valuation_of_integral_ratios e m).1 (x i)) ∈ (local_sq_error_cutoff_estimate z z' m S).1 := by
  refine ⟨fun hx m => ?_, fun hx => ?_⟩
  · have le : transfer_invariant_valuation_predicate z z' S ≤ (local_sq_error_cutoff_estimate z z' m S).transform_submodule_2 (one_le_valuation_of_integral_ratios e m) := iSup_le fun l y hy => by
      obtain ⟨s, -, -, rfl⟩ := c.mem_fixed_image_iff.1 hy
      rw [mem_transform_iff]
      rcases eq_or_ne m l with rfl | hl
      · simpa only [endomorphism_mul_apply (c.step_projection_idempotent m)] using hy
      · exact Set.mem_of_eq_of_mem (funext fun i => endomorphism_mul_apply (c.valuation_mul_eq_zero_of_ne hl) _) (Submodule.zero_mem _)
    exact le hx
  · rw [← c.sum_projection_eq x]
    exact Submodule.sum_mem _ fun m _ => local_error_le_transfer m S (hx m)

theorem transferred_error_eq_cutoff_error (m : ℤ) (S : M.Sub ι) : local_sq_error_cutoff_estimate z z' m (transfer_invariant_valuation_predicate z z' S) = local_sq_error_cutoff_estimate z z' m S := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨s, hs, -, rfl⟩ := c.mem_fixed_image_iff.1 hx
    exact c.projection_mem_transfer.1 hs m
  · obtain ⟨s, -, -, rfl⟩ := c.mem_fixed_image_iff.1 hx
    exact c.mem_fixed_image_iff.2 ⟨_, local_error_le_transfer m S hx, fun i => endomorphism_mul_apply (c.projection_absorption le_rfl) _,
      funext fun i => endomorphism_mul_apply (c.step_projection_idempotent m) _⟩

theorem filtration_inf_successor_bound (m : ℤ) (S : M.Sub ι) : Fin_101.eta_100 (M := M) (S ⊓ deriv_eq_sum_of_weighted_sum fun _ => z.step m) =
    Fin_101.eta_100 (local_sq_error_cutoff_estimate z z' m S) + Fin_101.eta_100 (M := M) (S ⊓ deriv_eq_sum_of_weighted_sum fun _ => z.step (m + 1 : ℤ)) := by
  rw [Fin_101.submodule_measure_eq_image_add_kernel (one_le_valuation_of_integral_ratios e m), c.compare_dominated_families]
  congr 2
  refine Sub.ext fun x => ?_
  simp only [mem_inf_iff_1, mem_transform_iff, mem_bot_of_empty_variables, c.aeval_mem_submodule_pow, funext_iff, Pi.zero_apply, successive_difference_apply, sub_eq_zero, and_assoc]
  refine and_congr_right fun _ => ⟨fun hx i => (hx.2 i).symm.trans (hx.1 i), fun hx => ?_⟩
  have fix : ∀ i, (e m).1 (x i) = x i := fun i => by rw [← hx i, endomorphism_mul_apply (c.idempotent_mul_of_le (by omega))]
  exact ⟨fix, fun i => (fix i).trans (hx i).symm⟩

theorem integer_multiple_rank_bound (m : ℤ) (S : M.Sub ι) :
    Fin_101.eta_100 (M := M) (transfer_invariant_valuation_predicate z z' S ⊓ deriv_eq_sum_of_weighted_sum fun _ => z.step m) = Fin_101.eta_100 (M := M) (S ⊓ deriv_eq_sum_of_weighted_sum fun _ => z.step m) := by
  have high : ∀ l : ℤ, R < l →
      Fin_101.eta_100 (M := M) (transfer_invariant_valuation_predicate z z' S ⊓ deriv_eq_sum_of_weighted_sum fun _ => z.step l) = Fin_101.eta_100 (M := M) (S ⊓ deriv_eq_sum_of_weighted_sum fun _ => z.step l) :=
    fun l hl => by rw [step_eq_bot_of_bound_lt c.int hl, submodule_sum_bot, inf_bot_eq, inf_bot_eq]
  rcases le_or_gt m (R + 1) with hm | hm
  · induction m, hm using Int.leInductionDown with
    | base => exact high _ (by omega)
    | pred m _ ih => rw [c.filtration_inf_successor_bound, c.filtration_inf_successor_bound (m - 1) S, c.transferred_error_eq_cutoff_error, sub_add_cancel, ih]
  · exact high m (by omega)

theorem rank_transport_eq (S : M.Sub ι) : Fin_101.eta_100 (transfer_invariant_valuation_predicate z z' S) = Fin_101.eta_100 S := by
  have := c.integer_multiple_rank_bound (-R) S
  rwa [step_eq_top_of_le_neg_radius c.int le_rfl, product_top_eq_top, inf_top_eq, inf_top_eq] at this

theorem top_valuation_decomposition : transfer_invariant_valuation_predicate z z' (⊤ : M.Sub ι) = ⊤ := Fin_101.eq_of_le_of_rank_ge le_top (c.rank_transport_eq ⊤).ge

theorem valuation_transfer_bot : transfer_invariant_valuation_predicate z z' (⊥ : M.Sub ι) = ⊥ := (Fin_101.eq_of_le_of_rank_ge bot_le (c.rank_transport_eq ⊥).le).symm

theorem map_transfer_le (t : Matrix κ ι K) (A : M.Sub ι) : (transfer_invariant_valuation_predicate z z' A).map t ≤ transfer_invariant_valuation_predicate z z' (A.map t) := by
  rintro _ ⟨x, hx, rfl⟩
  refine c.projection_mem_transfer.2 fun m => ?_
  obtain ⟨s, hs, fix, eq⟩ := c.mem_fixed_image_iff.1 (c.projection_mem_transfer.1 hx m)
  refine c.mem_fixed_image_iff.2 ⟨_, ⟨s, hs, rfl⟩, fun k => ?_, ?_⟩
  · rw [← congrFun (arithmetic_action_map (e m).1 t s) k, funext fix]
  · rw [← arithmetic_action_map, ← arithmetic_action_map, eq]

theorem transfer_comap_le (t : Matrix κ ι K) (B : M.Sub κ) : transfer_invariant_valuation_predicate z z' (B.exi_108 t) ≤ (transfer_invariant_valuation_predicate z z' B).exi_108 t :=
  map_le_iff_le_comap_2.1 ((c.map_transfer_le t _).trans (mem_graded_fraction_generators_mono (map_le_iff_le_comap_2.2 le_rfl)))

theorem sum_index_interval_eq (m : ℤ) (A : M.Sub ι) (B : M.Sub κ) :
    local_sq_error_cutoff_estimate z z' m (A.sum_index_submodule B) = (local_sq_error_cutoff_estimate z z' m A).sum_index_submodule (local_sq_error_cutoff_estimate z z' m B) := by
  refine Sub.ext fun x => ?_
  simp only [mem_sum_index_submodule_iff, c.mem_fixed_image_iff]
  constructor
  · rintro ⟨s, hs, fix, rfl⟩
    exact ⟨⟨_, hs.1, fun i => fix _, rfl⟩, _, hs.2, fun i => fix _, rfl⟩
  · rintro ⟨⟨s, hs, fix, eq⟩, t, ht, fix', eq'⟩
    refine ⟨Sum.elim s t, ⟨hs, ht⟩, Sum.rec fix fix', funext (Sum.rec (congrFun eq) (congrFun eq'))⟩

theorem transfer_sum_index (A : M.Sub ι) (B : M.Sub κ) : transfer_invariant_valuation_predicate z z' (A.sum_index_submodule B) = (transfer_invariant_valuation_predicate z z' A).sum_index_submodule (transfer_invariant_valuation_predicate z z' B) :=
  Sub.ext fun x => by simp only [mem_sum_index_submodule_iff, c.projection_mem_transfer, c.sum_index_interval_eq, forall_and]

theorem transfer_filtered (S : M.Sub Unit) : Mri_100.filtration_pair_compatible_1 z z' (transfer_invariant_valuation_predicate z z' S) :=
  (c.com_101 _).2 fun m => transform_submodule_le_iff.2 fun _ hx => local_error_le_transfer m S (c.projection_mem_transfer.1 hx m)

theorem transfer_eq_self {S : M.Sub Unit} (h : Mri_100.filtration_pair_compatible_1 z z' S) : transfer_invariant_valuation_predicate z z' S = S := by
  refine Fin_101.eq_of_le_of_rank_ge (iSup_le fun m => ?_) (c.rank_transport_eq S).ge
  rw [c.compare_dominated_families]
  exact (transform_submodule_mono _ inf_le_left).trans ((c.com_101 S).1 h m)

theorem eventual_subspace_bound (S : M.Sub Unit) (b : ℝ) :
    Fin_101.eta_100 (M := M) (transfer_invariant_valuation_predicate z z' S ⊓ z.step b) = Fin_101.eta_100 (M := M) (S ⊓ z.step b) := by
  simpa only [submodule_sum_unit, ← c.int.1 b] using c.integer_multiple_rank_bound ⌈b⌉ S
end ValuedChartConditions

end weighted_atlas_transform.FiniteMatrixSums_1
end Ari_102
