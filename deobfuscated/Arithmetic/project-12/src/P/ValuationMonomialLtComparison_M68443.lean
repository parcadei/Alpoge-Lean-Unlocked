module

public import P.ExistsLubMemOfBounded_M42445
import P.NonposOfMidpointConvexZeroEndpoints_M82397

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Ari_102.valuation_descent
open Closed_1
variable {T : Closed_1} {ι : Type} [Fintype ι] {A : ℝ → T.Sub ι}

def valuation_monomial_lt_comparison (A : ℝ → T.Sub ι) (a c : ℝ) : Set (T.Sub ι) :=
  insert (T.exists_uniform_valuation_bound_of_is_algebraic (-a) (T.o.pow ι)) ((fun b => T.exists_uniform_valuation_bound_of_is_algebraic (-b) (A b)) '' Set.Iic c)

theorem exists_common_span_bound {a c : ℝ} {U : T.Sub ι} :
    U ∈ upperBounds (valuation_monomial_lt_comparison A a c) ↔ T.exists_uniform_valuation_bound_of_is_algebraic (-a) (T.o.pow ι) ≤ U ∧ ∀ b ≤ c, T.exists_uniform_valuation_bound_of_is_algebraic (-b) (A b) ≤ U := by
  simp only [valuation_monomial_lt_comparison, mem_upperBounds, Set.forall_mem_insert, Set.forall_mem_image, Set.mem_Iic]

theorem filtration_value_mem_upper_bounds (hA : ∀ b, T.PrincipalPartBasis (A b)) {a c d : ℝ} (ha : a ≤ d) (hc : c ≤ d) :
    T.exists_uniform_valuation_bound_of_is_algebraic (-d) (T.o.pow ι) ∈ upperBounds (valuation_monomial_lt_comparison A a c) :=
  exists_common_span_bound.2 ⟨span_power_bound_antitone_1 (neg_le_neg ha) origin_mem_unit_cone_1, fun b hb =>
    ((transform_le_transform_iff _ (hA b).1 origin_mem_unit_cone_1).2 (hA b).2.1).trans (span_power_bound_antitone_1 (neg_le_neg (hb.trans hc)) origin_mem_unit_cone_1)⟩

theorem exists_lub_valuation_monomials (hA : ∀ b, T.PrincipalPartBasis (A b)) (a c : ℝ) : ∃ N ∈ T.L ι, IsLUB (valuation_monomial_lt_comparison A a c) N := by
  refine exists_lub_mem_of_bounded ?_ (Set.mem_insert _ _) (transform_mem_of_mem _ (T.mem_valuation_subring_of_is_integral_2 ι))
    (filtration_value_mem_upper_bounds hA (le_max_left a c) (le_max_right a c))
  rintro _ (rfl | ⟨b, -, rfl⟩)
  exacts [scaled_power_mem _, T.iterate_mem_ratio_closure _ _ (hA b).1]

section Window
variable {a : ℝ} {N : ℝ → T.Sub ι}

theorem monotone_of_is_lub (hN : ∀ c, IsLUB (valuation_monomial_lt_comparison A a c) (N c)) : Monotone N := fun _ y h =>
  (hN _).mono (hN y) (Set.insert_subset_insert (Set.image_mono (Set.Iic_subset_Iic.2 h)))

theorem relation_lower_bound (hA : ∀ b, T.PrincipalPartBasis (A b)) (hN : ∀ c, IsLUB (valuation_monomial_lt_comparison A a c) (N c)) {x y : ℝ} (hx : a ≤ x)
    (h : x ≤ y) : ENNReal.ofReal ((y - x) * T.exi_111 (A y)) ≤ T.rel (N y) (N x) := by
  rw [← principal_part_measure_formula (hA y) (sub_nonneg.2 h), ← rel_shift_eq (hA y) (sub_nonneg.2 h),
    ← rel_transform_eq (-y) (hA y).1 (scaled_power_mem _), scale_scale_pow, show -y + (y - x) = -x by ring]
  exact (T.rel_monotone_left ((exists_common_span_bound.1 (hN y).1).2 y le_rfl) _).trans
    (T.rel_antitone_right_1 _ ((hN x).2 (filtration_value_mem_upper_bounds hA hx le_rfl)))

theorem relation_upper_bound (hA : ∀ b, T.PrincipalPartBasis (A b)) (anti : Antitone A) (hN : ∀ c, IsLUB (valuation_monomial_lt_comparison A a c) (N c)) {x y : ℝ}
    (h : x ≤ y) : T.rel (N y) (N x) ≤ ENNReal.ofReal ((y - x) * T.exi_111 (A x)) := by
  obtain ⟨h₁, h₂⟩ := exists_common_span_bound.1 (hN x).1
  have le : N y ≤ N x ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-y) (A x) := by
    refine (hN y).2 (exists_common_span_bound.2 ⟨le_sup_of_le_left h₁, fun b hb => ?_⟩)
    rcases le_total b x with hbx | hbx
    · exact le_sup_of_le_left (h₂ b hbx)
    · exact le_sup_of_le_right
        (((transform_le_transform_iff _ (hA b).1 (hA x).1).2 (anti hbx)).trans (span_power_bound_antitone_1 (neg_le_neg hb) (hA x).1))
  rw [← principal_part_measure_formula (hA x) (sub_nonneg.2 h), ← rel_transform_eq (-y) (hA x).1 (T.iterate_mem_ratio_closure _ _ (hA x).1),
    ← matrix_pow_prod_add_single _ _ (hA x).1, show -y + (y - x) = -x by ring]
  exact (T.rel_monotone_left le _).trans ((T.rel_sup_left _ _).trans_le (T.rel_antitone_right_1 _ (h₂ x le_rfl)))

theorem antitone_of_antitone_basis (hA : ∀ b, T.PrincipalPartBasis (A b)) (anti : Antitone A) : Antitone fun b => T.exi_111 (A b) :=
  fun x _ h => scale_transform_mono (hA x).2.1 (anti h) zero_le_one

theorem density_eq_integral_add_constant (hA : ∀ b, T.PrincipalPartBasis (A b)) (anti : Antitone A) (hL : ∀ c, N c ∈ T.L ι)
    (hN : ∀ c, IsLUB (valuation_monomial_lt_comparison A a c) (N c)) {c : ℝ} (hc : a ≤ c) :
    T.toCommensurableSublatticeFamily.compact_chart_density_gluing (N c) = a * Fintype.card ι + ∫ b in a..c, T.exi_111 (A b) := by
  have start : N a = T.exists_uniform_valuation_bound_of_is_algebraic (-a) (T.o.pow ι) :=
    le_antisymm ((hN a).2 (filtration_value_mem_upper_bounds hA le_rfl le_rfl)) ((hN a).1 (Set.mem_insert _ _))
  have main := sub_eq_integral_of_increment_bounds (V := fun c => T.toCommensurableSublatticeFamily.compact_chart_density_gluing (N c)) (antitone_of_antitone_basis hA anti) hc
    fun x y hx h => by
      have h₁ := relation_lower_bound hA hN hx h
      have h₂ := relation_upper_bound hA anti hN h
      rw [relative_measure_eq_density_sub (hL y) (hL x) (monotone_of_is_lub hN h)] at h₁ h₂
      exact ⟨(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (chart_density_mono_1 (hL y) (hL x) (monotone_of_is_lub hN h)))).1 h₁,
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 h) ENNReal.toReal_nonneg)).1 h₂⟩
  rw [start, chart_density_shift _ (T.mem_valuation_subring_of_is_integral_2 ι), CommensurableSublatticeFamily.map_origin_eq_zero] at main
  linarith
end Window

theorem integral_step_eq_sum_1 {a c m : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c) (anti : Antitone fun b : ℝ => if b < 0 then m else 0) :
    ∫ b in a..c, (if b < 0 then m else 0) = -a * m := by
  have h₁ : ∫ b in a..0, (if b < 0 then m else 0) = ∫ _ in a..0, m :=
    intervalIntegral.integral_congr_ae ((Measure.ae_ne volume (0 : ℝ)).mono fun b hb hb' => by
      rw [Set.uIoc_of_le ha] at hb'
      exact ite_eq_left (lt_of_le_of_ne hb'.2 hb))
  have h₂ : ∫ b in (0 : ℝ)..c, (if b < 0 then m else 0) = ∫ _ in (0 : ℝ)..c, (0 : ℝ) :=
    intervalIntegral.integral_congr fun b hb => by
      rw [Set.uIcc_of_le hc] at hb
      exact ite_eq_right hb.1.not_gt
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) anti.intervalIntegrable anti.intervalIntegrable,
    h₁, h₂]
  simp

theorem exists_lub_of_nonpositive_shift (hA : ∀ b, T.PrincipalPartBasis (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.exi_111 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) {a : ℝ} (ha : a ≤ 0) :
    ∃ M ∈ T.L ι, IsLUB (insert (T.exists_uniform_valuation_bound_of_is_algebraic (-a) (T.o.pow ι)) (Set.range fun b => T.exists_uniform_valuation_bound_of_is_algebraic (-b) (A b))) M ∧
      T.toCommensurableSublatticeFamily.compact_chart_density_gluing M = ∫ b in Set.Ioi a, (T.exi_111 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose N hL hN using exists_lub_valuation_monomials hA a
  have step : Antitone fun b : ℝ => if b < 0 then (Fintype.card ι : ℝ) else 0 := fun x y h => by
    by_cases hy : y < 0
    · simp [hy, h.trans_lt hy]
    · simp only [hy, ite_false]
      positivity
  have lim := intervalIntegral_tendsto_integral_Ioi a int.integrableOn tendsto_natCast_atTop_atTop
  obtain ⟨M, hM, lub, compact_chart_density_gluing⟩ := exists_lub_with_prescribed_value (a := fun j : ℕ => N j) (fun j => hL j)
    ((monotone_of_is_lub hN).comp Nat.mono_cast) (lim.congr fun j => by
      rw [density_eq_integral_add_constant hA anti hL hN (ha.trans j.cast_nonneg), intervalIntegral.integral_sub
        (antitone_of_antitone_basis hA anti).intervalIntegrable step.intervalIntegrable, integral_step_eq_sum_1 ha j.cast_nonneg step]
      ring)
  refine ⟨M, hM, ⟨?_, fun U hU => lub.2 (Set.forall_mem_range.2 fun j => (hN j).2
    (upperBounds_mono_set (Set.insert_subset_insert (Set.image_subset_range _ _)) hU))⟩, compact_chart_density_gluing⟩
  rintro _ (rfl | ⟨b, rfl⟩)
  · exact ((hN (0 : ℕ)).1 (Set.mem_insert _ _)).trans (lub.1 ⟨0, rfl⟩)
  · exact ((exists_common_span_bound.1 (hN ⌈b⌉₊).1).2 b (Nat.le_ceil b)).trans (lub.1 ⟨_, rfl⟩)

theorem exists_shifted_subobject_family (hA : ∀ b, T.PrincipalPartBasis (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.exi_111 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.subobject_family_condition (Set.range fun b => T.exists_uniform_valuation_bound_of_is_algebraic (-b) (A b)) n ∧
      T.toCommensurableSublatticeFamily.compact_chart_density_gluing n = ∫ b, (T.exi_111 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose M hL hM compact_chart_density_gluing using fun k : ℕ => exists_lub_of_nonpositive_shift hA anti int (neg_nonpos.2 k.cast_nonneg)
  simp only [neg_neg] at hM
  have up : ∀ k b, T.exists_uniform_valuation_bound_of_is_algebraic (-b) (A b) ≤ M k := fun k b => (hM k).1 (Set.mem_insert_of_mem _ ⟨b, rfl⟩)
  have h_loc_13151 : Antitone M := fun k k' h => (hM k').2 <| by
    rintro _ (rfl | ⟨b, rfl⟩)
    exacts [(span_power_bound_antitone_1 (Nat.cast_le.2 h) origin_mem_unit_cone_1).trans ((hM k).1 (Set.mem_insert _ _)), up k b]
  have lim := (aecover_Ioi (μ := volume) (tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).integral_tendsto_of_countably_generated int
  obtain ⟨n, hn, analytic_matrix_criterion_1, h_arg_2227⟩ := exists_glb_of_value_tendsto hL h_loc_13151 (lim.congr fun k => (compact_chart_density_gluing k).symm)
  refine ⟨n, hn, ⟨T.matrix_card_le ι hn, Set.forall_mem_range.2 fun b => analytic_matrix_criterion_1.2 (Set.forall_mem_range.2 fun k => up k b),
    fun B hB le => le_of_forall_le_sup (T.matrix_card_le ι hn) hB fun k => (analytic_matrix_criterion_1.1 ⟨k, rfl⟩).trans ((hM k).2 ?_)⟩, h_arg_2227⟩
  rintro _ (rfl | hb)
  exacts [le_sup_right, le_sup_of_le_left (le _ hb)]

end Ari_102.valuation_descent
