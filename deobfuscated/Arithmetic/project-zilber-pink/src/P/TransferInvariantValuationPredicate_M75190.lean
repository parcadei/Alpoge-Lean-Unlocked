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

theorem local_error_le_transfer (m : ℤ) (S : M.Sub ι) : local_sq_error_cutoff_estimate z z' m S ≤ transfer_invariant_valuation_predicate z z' S := le_iSup (local_sq_error_cutoff_estimate z z' · S) m

theorem submodule_sum_unit (U : M.Sub Unit) : (deriv_eq_sum_of_weighted_sum fun _ : Unit => U) = U :=
  int_102.Sub.ext fun x => (mem_coordinate_product_iff _ x).trans ⟨fun h => h (), fun h _ => h⟩

theorem endomorphism_mul_apply {f g k : M.toint_102.admissible_endomorphisms} (h : f * g = k) (w : M.W) : f.1 (g.1 w) = k.1 w := by
  subst h; rfl

theorem successive_difference_apply (m : ℤ) (w : M.W) : (one_le_valuation_of_integral_ratios e m).1 w = (e m).1 w - (e (m + 1)).1 w := rfl

namespace ValuedChartConditions
variable (c : ValuedChartConditions z z' R e)
include c

theorem aeval_mem_submodule_pow {m : ℤ} {x : ι → M.W} : x ∈ (deriv_eq_sum_of_weighted_sum fun _ : ι => z.step m).1 ↔ ∀ i, (e m).1 (x i) = x i := by
  simp only [mem_coordinate_product_iff, ← c.prime_degree_bounds_map_cast_int_matrix m, mem_idempotent_image_iff_fixed (c.idem m)]
  exact forall_congr' fun _ => ⟨fun h => h (), fun h _ => h⟩

theorem mem_step_iff_projection_fixed {m : ℤ} {x : ι → M.W} :
    x ∈ (deriv_eq_sum_of_weighted_sum fun _ : ι => z.step (m + 1)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = x i := by
  simpa using c.aeval_mem_submodule_pow (m := m + 1)

theorem mem_opposite_step_iff_projection_zero {m : ℤ} {x : ι → M.W} : x ∈ (deriv_eq_sum_of_weighted_sum fun _ : ι => z'.step (-m)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = 0 := by
  simp only [mem_coordinate_product_iff, ← c.complement_projector_image_eq_step m, mem_idempotent_image_iff_fixed (c.one_sub_idempotent (m + 1))]
  exact forall_congr' fun _ => ⟨fun h => by simpa using h (), fun h _ => by simp [h]⟩

private theorem weighted_transform_eq_inf (m : ℤ) : (deriv_eq_sum_of_weighted_sum fun _ : ι => z.step m) = (⊤ : M.Sub ι).transform_submodule (e m) :=
  int_102.Sub.ext fun _ => c.aeval_mem_submodule_pow.trans (mem_idempotent_image_iff_fixed (c.idem m)).symm

omit [Fintype ι] in
theorem sum_projection_eq (x : ι → M.W) : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, (fun i => (one_le_valuation_of_integral_ratios e m).1 (x i)) = x := by
  funext i
  rw [Finset.sum_apply, ← LinearMap.sum_apply, ← AddSubmonoidClass.coe_finsetSum, c.sum_over_fibers_1]
  rfl

theorem mem_fixed_image_iff {m : ℤ} {S : M.Sub ι} {x : ι → M.W} : x ∈ (local_sq_error_cutoff_estimate z z' m S).1 ↔
    ∃ s ∈ S.1, (∀ i, (e m).1 (s i) = s i) ∧ (fun i => (one_le_valuation_of_integral_ratios e m).1 (s i)) = x := by
  have idem := endomorphism_mul_apply (c.idem (m + 1))
  simp only [local_sq_error_cutoff_estimate, mem_inf_iff_1, mem_adjoin_inv_iff_mul_pow_mem, c.aeval_mem_submodule_pow, c.mem_step_iff_projection_fixed, c.mem_opposite_step_iff_projection_zero]
  constructor
  · rintro ⟨⟨s, ⟨hs, fix⟩, d, hd, rfl⟩, kill⟩
    refine ⟨s, hs, fix, funext fun i => ?_⟩
    have := kill i
    rw [Pi.add_apply, map_add, hd i] at this
    rw [successive_difference_apply, fix i, Pi.add_apply, eq_neg_of_add_eq_zero_left this, sub_eq_add_neg, neg_neg]
  · rintro ⟨s, hs, fix, rfl⟩
    exact ⟨⟨s, ⟨hs, fix⟩, fun i => -(e (m + 1)).1 (s i), fun i => by simp [idem],
      funext fun i => by simp [successive_difference_apply, fix, sub_eq_add_neg]⟩, fun i => by simp [successive_difference_apply, fix, idem]⟩

theorem compare_dominated_families (m : ℤ) (S : M.Sub ι) : local_sq_error_cutoff_estimate z z' m S = (S ⊓ deriv_eq_sum_of_weighted_sum fun _ => z.step m).transform_submodule (one_le_valuation_of_integral_ratios e m) :=
  int_102.Sub.ext fun _ => c.mem_fixed_image_iff.trans (by simp only [Sub.mem_transform_submodule_iff, mem_inf_iff_1, c.aeval_mem_submodule_pow, and_assoc])

theorem projection_mem_transfer {S : M.Sub ι} {x : ι → M.W} :
    x ∈ (transfer_invariant_valuation_predicate z z' S).1 ↔ ∀ m, (fun i => (one_le_valuation_of_integral_ratios e m).1 (x i)) ∈ (local_sq_error_cutoff_estimate z z' m S).1 := by
  refine ⟨fun hx m =>
    (iSup_le fun l => ?_ : transfer_invariant_valuation_predicate z z' S ≤ (local_sq_error_cutoff_estimate z z' m S).transform_submodule_2 (one_le_valuation_of_integral_ratios e m)) hx, fun h => ?_⟩
  · intro _ hy
    obtain ⟨s, hs, fix, rfl⟩ := c.mem_fixed_image_iff.1 hy
    obtain rfl | hl := eq_or_ne l m
    · exact c.mem_fixed_image_iff.2 ⟨s, hs, fix, funext fun i => (endomorphism_mul_apply (c.step_projection_idempotent l) _).symm⟩
    · simp only [Sub.mem_transform_iff, endomorphism_mul_apply (c.valuation_mul_eq_zero_of_ne hl.symm)]
      exact zero_mem _
  · rw [← c.sum_projection_eq x]
    exact (transfer_invariant_valuation_predicate z z' S).1.sum_mem fun m _ => local_error_le_transfer m S (h m)

theorem transferred_error_eq_cutoff_error (m : ℤ) (S : M.Sub ι) : local_sq_error_cutoff_estimate z z' m (transfer_invariant_valuation_predicate z z' S) = local_sq_error_cutoff_estimate z z' m S := by
  refine int_102.Sub.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩ <;> obtain ⟨s, hs, fix, rfl⟩ := c.mem_fixed_image_iff.1 hx
  · exact c.projection_mem_transfer.1 hs m
  · exact c.mem_fixed_image_iff.2 ⟨_, local_error_le_transfer m S hx, fun i => endomorphism_mul_apply (c.projection_absorption le_rfl) _,
      funext fun i => endomorphism_mul_apply (c.step_projection_idempotent m) _⟩

theorem filtration_inf_successor_bound (m : ℤ) (S : M.Sub ι) : Fin_101.eta_100 (M := M) (S ⊓ deriv_eq_sum_of_weighted_sum fun _ => z.step m) =
    Fin_101.eta_100 (local_sq_error_cutoff_estimate z z' m S) + Fin_101.eta_100 (M := M) (S ⊓ deriv_eq_sum_of_weighted_sum fun _ => z.step (m + 1 : ℤ)) := by
  have ker : (S ⊓ deriv_eq_sum_of_weighted_sum fun _ => z.step m) ⊓ Sub.transform_submodule_2 (one_le_valuation_of_integral_ratios e m) ⊥ = S ⊓ deriv_eq_sum_of_weighted_sum fun _ => z.step (m + 1 : ℤ) := by
    refine int_102.Sub.ext fun x => ?_
    simp only [mem_inf_iff_1, Sub.mem_transform_iff, mem_bot_of_empty_variables, c.aeval_mem_submodule_pow, funext_iff, Pi.zero_apply, successive_difference_apply, sub_eq_zero]
    refine ⟨fun ⟨⟨hs, fix⟩, h⟩ => ⟨hs, fun i => (h i).symm.trans (fix i)⟩, fun ⟨hs, fix⟩ => ?_⟩
    have fix' : ∀ i, (e m).1 (x i) = x i := fun i => by
      rw [← fix i, endomorphism_mul_apply (c.idempotent_mul_of_le (le_add_of_nonneg_right zero_le_one))]
    exact ⟨⟨hs, fix'⟩, fun i => (fix' i).trans (fix i).symm⟩
  rw [c.compare_dominated_families, ← ker]
  exact Fin_101.submodule_measure_eq_image_add_kernel _ _

theorem integer_multiple_rank_bound (m : ℤ) (S : M.Sub ι) :
    Fin_101.eta_100 (M := M) (transfer_invariant_valuation_predicate z z' S ⊓ deriv_eq_sum_of_weighted_sum fun _ => z.step m) = Fin_101.eta_100 (M := M) (S ⊓ deriv_eq_sum_of_weighted_sum fun _ => z.step m) := by
  have zero : ∀ (T : M.Sub ι) (n : ℤ), (R : ℤ) < n → Fin_101.eta_100 (M := M) (T ⊓ deriv_eq_sum_of_weighted_sum fun _ => z.step n) = 0 :=
    fun T n h => by rw [step_eq_bot_of_bound_lt c.int h, submodule_sum_bot, inf_bot_eq, Fin_101.bottom_weight_eq_zero]
  obtain h | h := lt_or_ge (R : ℤ) m
  · rw [zero _ _ h, zero _ _ h]
  induction m, h using Int.leInductionDown with
  | base =>
    rw [c.filtration_inf_successor_bound _ (transfer_invariant_valuation_predicate z z' S), c.filtration_inf_successor_bound _ S, c.transferred_error_eq_cutoff_error, zero _ _ (lt_add_one _),
      zero _ _ (lt_add_one _)]
  | pred n _ ih => rw [c.filtration_inf_successor_bound _ (transfer_invariant_valuation_predicate z z' S), c.filtration_inf_successor_bound _ S, c.transferred_error_eq_cutoff_error, sub_add_cancel, ih]

theorem rank_transport_eq (S : M.Sub ι) : Fin_101.eta_100 (transfer_invariant_valuation_predicate z z' S) = Fin_101.eta_100 S := by
  have := c.integer_multiple_rank_bound (-R) S
  rwa [step_eq_top_of_le_neg_radius c.int le_rfl, product_top_eq_top, inf_top_eq, inf_top_eq] at this

theorem top_valuation_decomposition : transfer_invariant_valuation_predicate z z' (⊤ : M.Sub ι) = ⊤ := Fin_101.eq_of_le_of_rank_ge le_top (c.rank_transport_eq ⊤).ge

theorem valuation_transfer_bot : transfer_invariant_valuation_predicate z z' (⊥ : M.Sub ι) = ⊥ := (Fin_101.eq_of_le_of_rank_ge bot_le (c.rank_transport_eq ⊥).le).symm

theorem map_transfer_le (t : Matrix κ ι K) (A : M.Sub ι) : (transfer_invariant_valuation_predicate z z' A).map t ≤ transfer_invariant_valuation_predicate z z' (A.map t) := by
  rw [transfer_invariant_valuation_predicate, transfer_invariant_valuation_predicate, Fin_101.map_isup]
  refine iSup_mono fun m => ?_
  rw [c.compare_dominated_families, c.compare_dominated_families, ← Sub.transform_submodule_map]
  refine Sub.transform_submodule_mono _ ((map_inf_le_1 _ _ _).trans (inf_le_inf_left _ ?_))
  rw [c.weighted_transform_eq_inf, c.weighted_transform_eq_inf, ← Sub.transform_submodule_map]
  exact Sub.transform_submodule_mono _ le_top

theorem transfer_comap_le (t : Matrix κ ι K) (B : M.Sub κ) : transfer_invariant_valuation_predicate z z' (B.exi_108 t) ≤ (transfer_invariant_valuation_predicate z z' B).exi_108 t :=
  map_le_iff_le_comap_2.1 ((c.map_transfer_le t _).trans (mem_graded_fraction_generators_mono (map_le_iff_le_comap_2.2 le_rfl)))

theorem sum_index_interval_eq (m : ℤ) (A : M.Sub ι) (B : M.Sub κ) :
    local_sq_error_cutoff_estimate z z' m (A.sum_index_submodule B) = (local_sq_error_cutoff_estimate z z' m A).sum_index_submodule (local_sq_error_cutoff_estimate z z' m B) := by
  refine int_102.Sub.ext fun x => ?_
  simp only [c.mem_fixed_image_iff, Sub.mem_sum_index_submodule_iff]
  constructor
  · rintro ⟨s, ⟨ha, hb⟩, fix, rfl⟩
    exact ⟨⟨_, ha, fun _ => fix _, rfl⟩, _, hb, fun _ => fix _, rfl⟩
  · rintro ⟨⟨a, ha, fa, complex_linear_part_basis⟩, b, hb, fb, antilinear_part_eq⟩
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, fun j => ?_, funext fun j => ?_⟩ <;> rcases j with i | k
    exacts [fa i, fb k, congrFun complex_linear_part_basis i, congrFun antilinear_part_eq k]

theorem transfer_sum_index (A : M.Sub ι) (B : M.Sub κ) : transfer_invariant_valuation_predicate z z' (A.sum_index_submodule B) = (transfer_invariant_valuation_predicate z z' A).sum_index_submodule (transfer_invariant_valuation_predicate z z' B) :=
  int_102.Sub.ext fun _ => by simp only [c.projection_mem_transfer, c.sum_index_interval_eq, Sub.mem_sum_index_submodule_iff, forall_and]

theorem transfer_filtered (S : M.Sub Unit) : Mri_100.filtration_pair_compatible_1 z z' (transfer_invariant_valuation_predicate z z' S) :=
  (c.com_101 _).2 fun m => Sub.transform_submodule_le_iff.2 fun _ hx => local_error_le_transfer m S (c.projection_mem_transfer.1 hx m)

theorem transfer_eq_self {S : M.Sub Unit} (h : Mri_100.filtration_pair_compatible_1 z z' S) : transfer_invariant_valuation_predicate z z' S = S := by
  refine Fin_101.eq_of_le_of_rank_ge (iSup_le fun m => ?_) (c.rank_transport_eq S).ge
  rw [c.compare_dominated_families]
  exact (Sub.transform_submodule_mono _ inf_le_left).trans ((c.com_101 S).1 h m)

theorem eventual_subspace_bound (S : M.Sub Unit) (b : ℝ) :
    Fin_101.eta_100 (M := M) (transfer_invariant_valuation_predicate z z' S ⊓ z.step b) = Fin_101.eta_100 (M := M) (S ⊓ z.step b) := by
  have := c.integer_multiple_rank_bound ⌈b⌉ S
  rwa [submodule_sum_unit, ← c.int.1 b] at this
end ValuedChartConditions

end weighted_atlas_transform.FiniteMatrixSums_1
end Ari_102
