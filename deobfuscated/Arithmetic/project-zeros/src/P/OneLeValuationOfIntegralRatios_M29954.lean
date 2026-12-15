module
public import P.ExistsBoundedLocalIdealExpansion_M19127
public import P.TransformSubmoduleBot_M50951

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone int_102 int_102.Sub
namespace weighted_atlas_transform.FiniteMatrixSums_1
variable {K : Type} [Field K] {M : Fin_101.{0} K} {z z' : M.F} {R : ℕ}

theorem step_eq_top_of_le_neg_radius (hz : is_bounded_integral_filtration z R) {m : ℤ} (hm : m ≤ -R) : z.step m = ⊤ :=
  top_unique (by rw [← hz.2.1]; exact z.anti (by exact_mod_cast hm))

theorem step_eq_bot_of_bound_lt (hz : is_bounded_integral_filtration z R) {m : ℤ} (hm : (R : ℤ) < m) : z.step m = ⊥ :=
  eq_bot_iff.2 (by rw [← hz.2.2]; exact z.anti (by exact_mod_cast Int.add_one_le_iff.2 hm))

theorem supremum_integral_steps (hz : is_bounded_integral_filtration z R) (a : ℝ) : ⨆ b ∈ Set.Ioi (-a), z.step b = z.step (1 - ⌈a⌉ : ℤ) := by
  refine le_antisymm (iSup₂_le fun b hb => ?_) (le_iSup₂_of_le ((1 - ⌈a⌉ : ℤ) : ℝ) ?_ le_rfl)
  · rw [hz.1 b]
    exact z.anti (Int.cast_le.2 (Int.le_ceil_iff.2 (by push_cast; linarith [Int.le_ceil a, Set.mem_Ioi.1 hb])))
  · exact Set.mem_Ioi.2 (by push_cast; linarith [Int.ceil_lt_add_one a])

theorem step_sub_half_eq_of_integral (hz : is_bounded_integral_filtration z R) (m : ℤ) : z.exists_computable_theta_level {(m : ℝ) - 1 / 2} = 0 ∧ z.step (m - 1 / 2) = z.step m := by
  have hs : z.step (m - 1 / 2) = z.step m := by
    rw [hz.1]; congr 2; exact Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  refine ⟨?_, hs⟩
  have h0 : z.exists_computable_theta_level.real (Set.Ico ((m : ℝ) - 1 / 2) m) = 0 := by
    rw [← Set.Ici_sdiff_Ici, measureReal_sdiff (Set.Ici_subset_Ici.2 (by linarith)) measurableSet_Ici,
      Mri_100.measure_ici_eq_step, Mri_100.measure_ici_eq_step, hs, sub_self]
  rw [measureReal_eq_zero_iff] at h0
  exact measure_mono_null (Set.singleton_subset_iff.2
    (show (m : ℝ) - 1 / 2 ∈ Set.Ico ((m : ℝ) - 1 / 2) m from ⟨le_rfl, by linarith⟩)) h0

private theorem eq_of_le_of_common_complement {x y c : M.Sub Unit} (hxy : x ≤ y) (hx : IsCompl x c) (hy : IsCompl y c) : x = y := by
  have v := Con_101.sym_101 x c
  have w := Con_101.sym_101 y c
  rw [hx.sup_eq_top, hx.inf_eq_bot] at v
  rw [hy.sup_eq_top, hy.inf_eq_bot] at w
  exact hxy.eq_of_not_lt fun hlt => (Con_101.strict hlt).ne (by linarith)

variable (h : Mri_100.compatible_ring_filtrations z z') (hz : is_bounded_integral_filtration z R)
include h hz

theorem is_compl_step_neg (a : ℝ) : IsCompl (z'.step a) (z.step (1 - ⌈a⌉ : ℤ)) := by
  rw [← supremum_integral_steps hz a]; exact h.symm.is_compl_step_of_compatible a

theorem opposite_steps_complementary (m : ℤ) : IsCompl (z.step m) (z'.step (1 - m : ℤ)) := by
  have := is_compl_step_neg h hz ((1 - m : ℤ) : ℝ)
  rw [Int.ceil_intCast, sub_sub_cancel] at this
  exact this.symm

theorem bounded_integral_filtration_dual : is_bounded_integral_filtration z' R := by
  refine ⟨fun a => (eq_of_le_of_common_complement (z'.anti (Int.le_ceil a))
    (by simpa using is_compl_step_neg h hz (⌈a⌉ : ℤ)) (is_compl_step_neg h hz a)).symm, ?_, ?_⟩
  · simpa [hz.2.2] using (opposite_steps_complementary h hz (R + 1)).sup_eq_top
  · simpa [hz.2.1, add_comm] using (opposite_steps_complementary h hz (-R)).inf_eq_bot

omit h hz in
structure ValuedChartConditions (z z' : M.F) (R : ℕ) (e : ℤ → M.toint_102.admissible_endomorphisms) : Prop where
  adj_100 : Mri_100.compatible_ring_filtrations z z'
  int : is_bounded_integral_filtration z R
  idem : ∀ m, e m * e m = e m
  prime_degree_bounds_map_cast_int_matrix : ∀ m : ℤ, transform_submodule (e m) ⊤ = z.step m
  ker : ∀ m : ℤ, transform_submodule (1 - e m) ⊤ = z'.step (1 - m : ℤ)

theorem exists_valued_chart : ∃ e, ValuedChartConditions z z' R e := by
  choose e he using fun m : ℤ => int_102.exists_complementary_projection (opposite_steps_complementary h hz m)
  exact ⟨e, h, hz, fun m => (he m).1, fun m => (he m).2.1, fun m => (he m).2.2⟩

omit h hz
def one_le_valuation_of_integral_ratios (e : ℤ → M.toint_102.admissible_endomorphisms) (m : ℤ) : M.toint_102.admissible_endomorphisms := e m - e (m + 1)

private theorem sum_sub_succ_icc (e : ℤ → M.toint_102.admissible_endomorphisms) (a : ℤ) :
    ∀ n : ℕ, ∑ m ∈ Finset.Icc a (a + n), one_le_valuation_of_integral_ratios e m = e a - e (a + n + 1)
  | 0 => by simp [one_le_valuation_of_integral_ratios]
  | n + 1 => by
    rw [Nat.cast_succ, ← add_assoc, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
      Finset.sum_insert (by simp), sum_sub_succ_icc e a n, one_le_valuation_of_integral_ratios]
    abel

namespace ValuedChartConditions
variable {e : ℤ → M.toint_102.admissible_endomorphisms} (c : ValuedChartConditions z z' R e)
include c

theorem one_sub_idempotent (m : ℤ) : (1 - e m) * (1 - e m) = 1 - e m := IsIdempotentElem.one_sub (c.idem m)

theorem complement_projector_image_eq_step (m : ℤ) : transform_submodule (1 - e (m + 1)) ⊤ = z'.step (-m) := by
  rw [c.ker]; congr 1; push_cast; ring

theorem idempotent_mul_of_le {l m : ℤ} (hl : l ≤ m) : e l * e m = e m :=
  (int_102.Sub.mem_projector_image_iff_fixed (c.idem l)).1 (by rw [c.prime_degree_bounds_map_cast_int_matrix, c.prime_degree_bounds_map_cast_int_matrix]; exact z.anti (Int.cast_le.2 hl))

theorem ordered_projection_product {l m : ℤ} (hl : l ≤ m) : e m * e l = e m := by
  have H := (int_102.Sub.mem_projector_image_iff_fixed (f := 1 - e l) (c.one_sub_idempotent m)).1
    (by rw [c.ker, c.ker]; exact z'.anti (Int.cast_le.2 (by omega)))
  calc _ = (1 - e m) * (1 - e l) - (1 - e m - e l) := by noncomm_ring
    _ = e m := by rw [H]; abel

theorem integral_frame_root_estimate {m : ℤ} (hm : (R : ℤ) < m) : e m = 0 :=
  int_102.Sub.transform_top_eq_bot_iff.1 (by rw [c.prime_degree_bounds_map_cast_int_matrix]; exact step_eq_bot_of_bound_lt c.int hm)

theorem eq_one_of_frame_mul_eq {m : ℤ} (hm : m ≤ -R) : e m = 1 :=
  (sub_eq_zero.1 (int_102.Sub.transform_top_eq_bot_iff.1
    (by rw [c.ker]; exact step_eq_bot_of_bound_lt (bounded_integral_filtration_dual c.adj_100 c.int) (by omega)))).symm

theorem projection_absorption {l m : ℤ} (hl : l ≤ m) : e l * one_le_valuation_of_integral_ratios e m = one_le_valuation_of_integral_ratios e m := by
  rw [one_le_valuation_of_integral_ratios, mul_sub, c.idempotent_mul_of_le hl, c.idempotent_mul_of_le (by omega : l ≤ m + 1)]

theorem ordered_product_eq_zero {l m : ℤ} (hl : m < l) : e l * one_le_valuation_of_integral_ratios e m = 0 := by
  rw [one_le_valuation_of_integral_ratios, mul_sub, c.ordered_projection_product hl.le, c.ordered_projection_product (by omega : m + 1 ≤ l), sub_self]

theorem projection_mul_of_le {l m : ℤ} (hl : l ≤ m) : one_le_valuation_of_integral_ratios e m * e l = one_le_valuation_of_integral_ratios e m := by
  rw [one_le_valuation_of_integral_ratios, sub_mul, c.ordered_projection_product hl, c.ordered_projection_product (by omega : l ≤ m + 1)]

theorem projection_mul_of_lt {l m : ℤ} (hl : m < l) : one_le_valuation_of_integral_ratios e m * e l = 0 := by
  rw [one_le_valuation_of_integral_ratios, sub_mul, c.idempotent_mul_of_le hl.le, c.idempotent_mul_of_le (by omega : m + 1 ≤ l), sub_self]

theorem step_projection_idempotent (m : ℤ) : one_le_valuation_of_integral_ratios e m * one_le_valuation_of_integral_ratios e m = one_le_valuation_of_integral_ratios e m := by
  nth_rw 1 [one_le_valuation_of_integral_ratios]
  rw [sub_mul, c.projection_absorption le_rfl, c.ordered_product_eq_zero (lt_add_one m), sub_zero]

theorem valuation_mul_eq_zero_of_ne {l m : ℤ} (hl : l ≠ m) : one_le_valuation_of_integral_ratios e l * one_le_valuation_of_integral_ratios e m = 0 := by
  rw [one_le_valuation_of_integral_ratios, sub_mul]
  rcases hl.lt_or_gt with hl | hl
  · rw [c.projection_absorption hl.le, c.projection_absorption (by omega), sub_self]
  · rw [c.ordered_product_eq_zero hl, c.ordered_product_eq_zero (by omega), sub_zero]

theorem sum_over_fibers_1 : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, one_le_valuation_of_integral_ratios e m = 1 := by
  have := sum_sub_succ_icc e (-R) (2 * R)
  rw [show -(R : ℤ) + ((2 * R : ℕ) : ℤ) = R by push_cast; ring] at this
  rw [this, c.eq_one_of_frame_mul_eq le_rfl, c.integral_frame_root_estimate (by omega), sub_zero]

theorem transform_top_eq_inf_steps (m : ℤ) : transform_submodule (one_le_valuation_of_integral_ratios e m) ⊤ = z.step m ⊓ z'.step (-m) := by
  have h1 : one_le_valuation_of_integral_ratios e m = e m * (1 - e (m + 1)) := by
    rw [one_le_valuation_of_integral_ratios, mul_sub, mul_one, c.idempotent_mul_of_le (by omega)]
  rw [← c.prime_degree_bounds_map_cast_int_matrix m, ← c.complement_projector_image_eq_step m, int_102.Sub.transform_top_inf (c.idem m) (c.one_sub_idempotent (m + 1)) ?_, ← h1]
  rw [mul_sub, sub_mul, mul_one, one_mul, c.idempotent_mul_of_le (by omega : m ≤ m + 1), c.ordered_projection_product (by omega : m ≤ m + 1)]

theorem endomorphism_image_eq_sup {f : M.toint_102.admissible_endomorphisms} {p : ℤ → Prop} (hf : ∀ i, ¬ p i → one_le_valuation_of_integral_ratios e i * f = 0) :
    transform_submodule f (⊤ : M.Sub Unit) ≤ ⨆ i, ⨆ _ : p i, (transform_submodule (one_le_valuation_of_integral_ratios e i) ⊤ : M.Sub Unit) := by
  rw [← one_mul f, ← c.sum_over_fibers_1, Finset.sum_mul]
  refine int_102.Sub.transform_sum_le fun i _ => ?_
  by_cases hp : p i
  · exact le_iSup₂_of_le i hp (int_102.Sub.transform_mul_le_transform _ _)
  · rw [hf i hp, int_102.Sub.transform_zero]; exact bot_le

theorem step_eq_sup_ge (m : ℤ) : z.step m = ⨆ i ≥ m, (transform_submodule (one_le_valuation_of_integral_ratios e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.prime_degree_bounds_map_cast_int_matrix m]; exact c.endomorphism_image_eq_sup fun i hi => c.projection_mul_of_lt (not_le.1 hi)
  · rw [c.transform_top_eq_inf_steps]; exact inf_le_left.trans (z.anti (Int.cast_le.2 hi))

theorem opposite_step_eq_sup_le (m : ℤ) : z'.step (-m) = ⨆ i ≤ m, (transform_submodule (one_le_valuation_of_integral_ratios e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.complement_projector_image_eq_step m]
    exact c.endomorphism_image_eq_sup fun i hi => by rw [mul_sub, mul_one, c.projection_mul_of_le (by omega), sub_self]
  · rw [c.transform_top_eq_inf_steps]; exact inf_le_right.trans (z'.anti (neg_le_neg (Int.cast_le.2 hi)))

theorem filtration_compatible_iff_stable (S : M.Sub Unit) : Mri_100.filtration_pair_compatible_1 z z' S ↔ ∀ m, S.transform_submodule (e m) ≤ S := by
  have h' := bounded_integral_filtration_dual c.adj_100 c.int
  have key : ∀ m : ℤ, S.transform_submodule (e m) ≤ S ↔ S = S ⊓ z.step m ⊔ S ⊓ z'.step (1 - m : ℤ) := fun m => by
    rw [int_102.invariant_iff_inf_sup_complement (c.idem m), c.prime_degree_bounds_map_cast_int_matrix, c.ker]
  simp only [key, c.adj_100.com_101]
  refine ⟨fun H m => ?_, fun H a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)⟩
  · obtain ⟨h0, hs⟩ := step_sub_half_eq_of_integral c.int m
    have := H _ h0
    rwa [hs, h'.1, show ⌈-((m : ℝ) - 1 / 2)⌉ = 1 - m from
      Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩] at this
  · have := (H (1 - ⌈-a⌉)).le
    rw [sub_sub_cancel, ← h'.1] at this
    exact this.trans (sup_le_sup_right (inf_le_inf_left _
      (z.anti (by push_cast; linarith [Int.ceil_lt_add_one (-a)]))) _)

theorem com_101 (S : M.Sub Unit) : Mri_100.filtration_pair_compatible_1 z z' S ↔ ∀ m, S.transform_submodule (one_le_valuation_of_integral_ratios e m) ≤ S := by
  rw [c.filtration_compatible_iff_stable]
  refine ⟨fun H m => (int_102.Sub.transform_le_of_singletons (e m) (e (m + 1)) S).trans (sup_le (H m) (H (m + 1))), fun H m => ?_⟩
  rw [← mul_one (e m), ← c.sum_over_fibers_1, Finset.mul_sum]
  refine int_102.Sub.transform_sum_le fun i _ => ?_
  rcases le_or_gt m i with hi | hi
  · rw [c.projection_absorption hi]; exact H i
  · rw [c.ordered_product_eq_zero hi, int_102.Sub.transform_zero]; exact bot_le
end ValuedChartConditions

end weighted_atlas_transform.FiniteMatrixSums_1
end Ari_102
