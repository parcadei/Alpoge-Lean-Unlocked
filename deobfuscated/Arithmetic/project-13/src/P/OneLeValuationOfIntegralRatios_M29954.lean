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
  top_le_iff.1 (hz.2.1.ge.trans (z.anti (by exact_mod_cast hm)))

theorem step_eq_bot_of_bound_lt (hz : is_bounded_integral_filtration z R) {m : ℤ} (hm : (R : ℤ) < m) : z.step m = ⊥ :=
  le_bot_iff.1 ((z.anti (by exact_mod_cast hm)).trans hz.2.2.le)

theorem supremum_integral_steps (hz : is_bounded_integral_filtration z R) (a : ℝ) : ⨆ b ∈ Set.Ioi (-a), z.step b = z.step (1 - ⌈a⌉ : ℤ) := by
  refine le_antisymm (iSup₂_le fun b hb => ?_) (le_iSup₂_of_le ((1 - ⌈a⌉ : ℤ) : ℝ) ?_ le_rfl)
  · rw [hz.1 b]
    refine z.anti (Int.cast_le.2 ?_)
    have : -⌈a⌉ < ⌈b⌉ := Int.lt_ceil.2 (by push_cast; linarith [Int.le_ceil a, Set.mem_Ioi.1 hb])
    omega
  · rw [Set.mem_Ioi]
    push_cast
    linarith [Int.ceil_lt_add_one a]

theorem step_sub_half_eq_of_integral (hz : is_bounded_integral_filtration z R) (m : ℤ) : z.exists_computable_theta_level {(m : ℝ) - 1 / 2} = 0 ∧ z.step (m - 1 / 2) = z.step m := by
  have ceil : ⌈(m : ℝ) - 1 / 2⌉ = m := Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  have step : z.step (m - 1 / 2) = z.step m := by rw [hz.1, ceil]
  refine ⟨measure_mono_null (t := Set.Ici ((m : ℝ) - 1 / 2) \ Set.Ici m) ?_ ?_, step⟩
  · rintro _ rfl
    exact ⟨le_rfl, by simp⟩
  · rw [← measureReal_eq_zero_iff, measureReal_sdiff (Set.Ici_subset_Ici.2 (by linarith)) measurableSet_Ici,
      Mri_100.measure_ici_eq_step, Mri_100.measure_ici_eq_step, step, sub_self]

variable (h : Mri_100.compatible_ring_filtrations z z') (hz : is_bounded_integral_filtration z R)
include h hz

theorem is_compl_step_neg (a : ℝ) : IsCompl (z'.step a) (z.step (1 - ⌈a⌉ : ℤ)) :=
  supremum_integral_steps hz a ▸ h.symm.is_compl_step_of_compatible a

theorem bounded_integral_filtration_dual : is_bounded_integral_filtration z' R := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have h₁ := Fin_101.add_of_is_compl (is_compl_step_neg h hz a)
    have h₂ := Fin_101.add_of_is_compl (is_compl_step_neg h hz (⌈a⌉ : ℤ))
    rw [Int.ceil_intCast] at h₂
    exact (Con_101.eq_of_le_of_val_ge (z'.anti (Int.le_ceil a)) (by rw [Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier]; linarith)).symm
  · have := is_compl_step_neg h hz (-R : ℤ)
    rw [Int.ceil_intCast, step_eq_bot_of_bound_lt hz (by omega)] at this
    simpa using eq_top_of_isCompl_bot this
  · have := is_compl_step_neg h hz (R + 1 : ℤ)
    rw [Int.ceil_intCast, step_eq_top_of_le_neg_radius hz (by omega)] at this
    simpa using eq_bot_of_isCompl_top this

theorem opposite_steps_complementary (m : ℤ) : IsCompl (z.step m) (z'.step (1 - m : ℤ)) := by
  have := is_compl_step_neg h hz (1 - m : ℤ)
  rw [Int.ceil_intCast, sub_sub_cancel] at this
  exact this.symm

omit h hz in
structure ValuedChartConditions (z z' : M.F) (R : ℕ) (e : ℤ → M.toint_102.admissible_endomorphisms) : Prop where
  adj_100 : Mri_100.compatible_ring_filtrations z z'
  int : is_bounded_integral_filtration z R
  idem : ∀ m, e m * e m = e m
  prime_degree_bounds_map_cast_int_matrix : ∀ m : ℤ, transform_submodule (e m) ⊤ = z.step m
  ker : ∀ m : ℤ, transform_submodule (1 - e m) ⊤ = z'.step (1 - m : ℤ)

theorem exists_valued_chart : ∃ e, ValuedChartConditions z z' R e := by
  choose e idem prime_degree_bounds_map_cast_int_matrix ker using fun m => exists_complementary_projection (opposite_steps_complementary h hz m)
  exact ⟨e, h, hz, idem, prime_degree_bounds_map_cast_int_matrix, ker⟩

omit h hz
def one_le_valuation_of_integral_ratios (e : ℤ → M.toint_102.admissible_endomorphisms) (m : ℤ) : M.toint_102.admissible_endomorphisms := e m - e (m + 1)

namespace ValuedChartConditions
variable {e : ℤ → M.toint_102.admissible_endomorphisms} (c : ValuedChartConditions z z' R e)
include c

theorem one_sub_idempotent (m : ℤ) : (1 - e m) * (1 - e m) = 1 - e m := IsIdempotentElem.one_sub (c.idem m)

theorem complement_projector_image_eq_step (m : ℤ) : transform_submodule (1 - e (m + 1)) ⊤ = z'.step (-m) := by
  rw [c.ker]; congr 1; push_cast; ring

theorem idempotent_mul_of_le {l m : ℤ} (hl : l ≤ m) : e l * e m = e m :=
  (mem_projector_image_iff_fixed (c.idem l)).1 (by rw [c.prime_degree_bounds_map_cast_int_matrix, c.prime_degree_bounds_map_cast_int_matrix]; exact z.anti (Int.cast_le.2 hl))

theorem ordered_projection_product {l m : ℤ} (hl : l ≤ m) : e m * e l = e m := by
  have := (mem_projector_image_iff_fixed (f := 1 - e l) (c.one_sub_idempotent m)).1
    (by rw [c.ker, c.ker]; exact z'.anti (Int.cast_le.2 (by omega)))
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, sub_eq_zero] at this
  exact this.symm

theorem integral_frame_root_estimate {m : ℤ} (hm : (R : ℤ) < m) : e m = 0 :=
  transform_top_eq_bot_iff.1 ((c.prime_degree_bounds_map_cast_int_matrix m).trans (step_eq_bot_of_bound_lt c.int hm))

theorem eq_one_of_frame_mul_eq {m : ℤ} (hm : m ≤ -R) : e m = 1 :=
  (sub_eq_zero.1 (transform_top_eq_bot_iff.1 ((c.ker m).trans (step_eq_bot_of_bound_lt (bounded_integral_filtration_dual c.adj_100 c.int) (by omega))))).symm

theorem projection_absorption {l m : ℤ} (hl : l ≤ m) : e l * one_le_valuation_of_integral_ratios e m = one_le_valuation_of_integral_ratios e m := by
  rw [one_le_valuation_of_integral_ratios, mul_sub, c.idempotent_mul_of_le hl, c.idempotent_mul_of_le (by omega)]

theorem ordered_product_eq_zero {l m : ℤ} (hl : m < l) : e l * one_le_valuation_of_integral_ratios e m = 0 := by
  rw [one_le_valuation_of_integral_ratios, mul_sub, c.ordered_projection_product hl.le, c.ordered_projection_product (by omega), sub_self]

theorem projection_mul_of_le {l m : ℤ} (hl : l ≤ m) : one_le_valuation_of_integral_ratios e m * e l = one_le_valuation_of_integral_ratios e m := by
  rw [one_le_valuation_of_integral_ratios, sub_mul, c.ordered_projection_product hl, c.ordered_projection_product (by omega)]

theorem projection_mul_of_lt {l m : ℤ} (hl : m < l) : one_le_valuation_of_integral_ratios e m * e l = 0 := by
  rw [one_le_valuation_of_integral_ratios, sub_mul, c.idempotent_mul_of_le hl.le, c.idempotent_mul_of_le (by omega), sub_self]

theorem step_projection_idempotent (m : ℤ) : one_le_valuation_of_integral_ratios e m * one_le_valuation_of_integral_ratios e m = one_le_valuation_of_integral_ratios e m := by
  rw [one_le_valuation_of_integral_ratios.eq_1 e m, sub_mul, ← one_le_valuation_of_integral_ratios, c.projection_absorption le_rfl, c.ordered_product_eq_zero (by omega), sub_zero]

theorem valuation_mul_eq_zero_of_ne {l m : ℤ} (hl : l ≠ m) : one_le_valuation_of_integral_ratios e l * one_le_valuation_of_integral_ratios e m = 0 := by
  rw [one_le_valuation_of_integral_ratios.eq_1 e l, sub_mul]
  rcases hl.lt_or_gt with hl | hl
  · rw [c.projection_absorption hl.le, c.projection_absorption (by omega), sub_self]
  · rw [c.ordered_product_eq_zero hl, c.ordered_product_eq_zero (by omega), sub_self]

theorem sum_over_fibers_1 : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, one_le_valuation_of_integral_ratios e m = 1 := by
  have valuation_sub_le_of_successive_bounds : ∀ n : ℤ, -(R : ℤ) - 1 ≤ n → ∑ m ∈ Finset.Icc (-(R : ℤ)) n, one_le_valuation_of_integral_ratios e m = 1 - e (n + 1) := by
    intro n hn
    induction n, hn using Int.leInduction with
    | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, c.eq_one_of_frame_mul_eq (by omega), sub_self]
    | succ n hn ih =>
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp), ih, one_le_valuation_of_integral_ratios]
      abel
  rw [valuation_sub_le_of_successive_bounds R (by omega), c.integral_frame_root_estimate (by omega), sub_zero]

theorem transform_top_eq_inf_steps (m : ℤ) : transform_submodule (one_le_valuation_of_integral_ratios e m) ⊤ = z.step m ⊓ z'.step (-m) := by
  have orbit_coordinates_of_affine_relation : e m * (1 - e (m + 1)) = one_le_valuation_of_integral_ratios e m := by rw [mul_sub, mul_one, c.idempotent_mul_of_le (by omega), one_le_valuation_of_integral_ratios]
  rw [← c.prime_degree_bounds_map_cast_int_matrix, ← c.complement_projector_image_eq_step, transform_top_inf (c.idem m) (c.one_sub_idempotent _), orbit_coordinates_of_affine_relation]
  rw [orbit_coordinates_of_affine_relation, sub_mul, one_mul, c.ordered_projection_product (by omega), one_le_valuation_of_integral_ratios]

theorem endomorphism_image_eq_sup {f : M.toint_102.admissible_endomorphisms} {p : ℤ → Prop} (hf : ∀ i, ¬ p i → one_le_valuation_of_integral_ratios e i * f = 0) :
    transform_submodule f (⊤ : M.Sub Unit) ≤ ⨆ i, ⨆ _ : p i, (transform_submodule (one_le_valuation_of_integral_ratios e i) ⊤ : M.Sub Unit) := by
  rw [← one_mul f, ← c.sum_over_fibers_1, Finset.sum_mul]
  refine transform_sum_le fun i _ => ?_
  by_cases hi : p i
  · exact (transform_mul_le_transform _ _).trans (le_iSup₂_of_le i hi le_rfl)
  · rw [hf i hi, transform_zero]
    exact bot_le

theorem step_eq_sup_ge (m : ℤ) : z.step m = ⨆ i ≥ m, (transform_submodule (one_le_valuation_of_integral_ratios e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.prime_degree_bounds_map_cast_int_matrix]
    exact c.endomorphism_image_eq_sup fun i hi => c.projection_mul_of_lt (not_le.1 hi)
  · rw [c.transform_top_eq_inf_steps]
    exact inf_le_left.trans (z.anti (Int.cast_le.2 hi))

theorem opposite_step_eq_sup_le (m : ℤ) : z'.step (-m) = ⨆ i ≤ m, (transform_submodule (one_le_valuation_of_integral_ratios e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.complement_projector_image_eq_step]
    exact c.endomorphism_image_eq_sup fun i hi => by rw [mul_sub, mul_one, c.projection_mul_of_le (by omega), sub_self]
  · rw [c.transform_top_eq_inf_steps]
    exact inf_le_right.trans (z'.anti (neg_le_neg (Int.cast_le.2 hi)))

theorem filtration_compatible_iff_stable (S : M.Sub Unit) : Mri_100.filtration_pair_compatible_1 z z' S ↔ ∀ m, S.transform_submodule (e m) ≤ S := by
  simp only [c.adj_100.com_101, invariant_iff_inf_sup_complement (c.idem _), c.prime_degree_bounds_map_cast_int_matrix, c.ker]
  refine ⟨fun hS m => ?_, fun hS a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)⟩
  · have := hS _ (step_sub_half_eq_of_integral c.int m).1
    have mat_110 := (step_sub_half_eq_of_integral (bounded_integral_filtration_dual c.adj_100 c.int) (1 - m)).2
    rwa [(step_sub_half_eq_of_integral c.int m).2, show -((m : ℝ) - 1 / 2) = (1 - m : ℤ) - 1 / 2 by push_cast; ring, mat_110] at this
  · refine (hS ⌈a⌉).le.trans (sup_le_sup (c.int.1 a ▸ le_rfl) (inf_le_inf_left S (z'.anti ?_)))
    push_cast
    linarith [Int.ceil_lt_add_one a]

theorem com_101 (S : M.Sub Unit) : Mri_100.filtration_pair_compatible_1 z z' S ↔ ∀ m, S.transform_submodule (one_le_valuation_of_integral_ratios e m) ≤ S := by
  rw [c.filtration_compatible_iff_stable]
  refine ⟨fun hS m => (transform_le_of_singletons _ _ S).trans (sup_le (hS _) (hS _)), fun hS m => ?_⟩
  rw [← mul_one (e m), ← c.sum_over_fibers_1, Finset.mul_sum]
  refine transform_sum_le fun i _ => ?_
  rcases le_or_gt m i with hi | hi
  · rw [c.projection_absorption hi]
    exact hS i
  · rw [c.ordered_product_eq_zero hi, transform_zero]
    exact bot_le
end ValuedChartConditions

end weighted_atlas_transform.FiniteMatrixSums_1
end Ari_102
