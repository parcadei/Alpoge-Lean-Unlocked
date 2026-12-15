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
  simp [valuation_monomial_lt_comparison, upperBounds_insert, mem_upperBounds]

theorem filtration_value_mem_upper_bounds (hA : ∀ b, T.PrincipalPartBasis (A b)) {a c d : ℝ} (ha : a ≤ d) (hc : c ≤ d) :
    T.exists_uniform_valuation_bound_of_is_algebraic (-d) (T.o.pow ι) ∈ upperBounds (valuation_monomial_lt_comparison A a c) :=
  exists_common_span_bound.2 ⟨span_power_bound_antitone_1 (neg_le_neg ha) origin_mem_unit_cone_1, fun b hb =>
    ((transform_le_transform_iff _ (hA b).1 origin_mem_unit_cone_1).2 (hA b).2.1).trans (span_power_bound_antitone_1 (neg_le_neg (hb.trans hc)) origin_mem_unit_cone_1)⟩

theorem exists_lub_valuation_monomials (hA : ∀ b, T.PrincipalPartBasis (A b)) (a c : ℝ) : ∃ N ∈ T.L ι, IsLUB (valuation_monomial_lt_comparison A a c) N := by
  refine exists_lub_mem_of_bounded (φ := -a) ?_ (Set.mem_insert _ _) (transform_mem_of_mem _ (T.mem_valuation_subring_of_is_integral_2 ι))
    (filtration_value_mem_upper_bounds hA (le_max_left a c) (le_max_right a c))
  rintro _ (rfl | ⟨b, -, rfl⟩)
  exacts [scaled_power_mem _, T.iterate_mem_ratio_closure _ _ (hA b).1]

section Window
variable {a : ℝ} {N : ℝ → T.Sub ι}

theorem monotone_of_is_lub (hN : ∀ c, IsLUB (valuation_monomial_lt_comparison A a c) (N c)) : Monotone N := fun _ _ h =>
  (hN _).mono (hN _) (Set.insert_subset_insert (Set.image_mono (Set.Iic_subset_Iic.2 h)))

theorem relation_lower_bound (hA : ∀ b, T.PrincipalPartBasis (A b)) (hN : ∀ c, IsLUB (valuation_monomial_lt_comparison A a c) (N c)) {x y : ℝ} (hx : a ≤ x)
    (h : x ≤ y) : ENNReal.ofReal ((y - x) * T.exi_111 (A y)) ≤ T.rel (N y) (N x) := by
  have e : T.exists_uniform_valuation_bound_of_is_algebraic (-x) (T.o.pow ι) = T.exists_uniform_valuation_bound_of_is_algebraic (-y) (T.exists_uniform_valuation_bound_of_is_algebraic (y - x) (T.o.pow ι)) := by rw [scale_scale_pow]; ring_nf
  calc ENNReal.ofReal ((y - x) * T.exi_111 (A y)) = T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-y) (A y)) (T.exists_uniform_valuation_bound_of_is_algebraic (-x) (T.o.pow ι)) := by
        rw [e, rel_transform_eq _ (hA y).1 (scaled_power_mem _), rel_shift_eq (hA y) (sub_nonneg.2 h),
          principal_part_measure_formula (hA y) (sub_nonneg.2 h)]
    _ ≤ T.rel (N y) (N x) := (T.rel_monotone_left ((hN y).1 (Set.mem_insert_of_mem _ ⟨y, le_rfl, rfl⟩)) _).trans
        (T.rel_antitone_right_1 _ ((hN x).2 (filtration_value_mem_upper_bounds hA hx le_rfl)))

theorem relation_upper_bound (hA : ∀ b, T.PrincipalPartBasis (A b)) (anti : Antitone A) (hN : ∀ c, IsLUB (valuation_monomial_lt_comparison A a c) (N c)) {x y : ℝ}
    (h : x ≤ y) : T.rel (N y) (N x) ≤ ENNReal.ofReal ((y - x) * T.exi_111 (A x)) := by
  have term : ∀ b ≤ x, T.exists_uniform_valuation_bound_of_is_algebraic (-b) (A b) ≤ N x := fun b hb => (hN x).1 (Set.mem_insert_of_mem _ ⟨b, hb, rfl⟩)
  have up : N y ≤ N x ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-y) (A x) := (hN y).2 <| exists_common_span_bound.2
    ⟨((hN x).1 (Set.mem_insert _ _)).trans le_sup_left, fun b hb => (le_or_gt b x).elim
      (fun hbx => (term b hbx).trans le_sup_left) fun hxb => le_sup_of_le_right <|
        ((transform_le_transform_iff _ (hA b).1 (hA x).1).2 (anti hxb.le)).trans (span_power_bound_antitone_1 (neg_le_neg hb) (hA x).1)⟩
  have e : T.exists_uniform_valuation_bound_of_is_algebraic (-x) (A x) = T.exists_uniform_valuation_bound_of_is_algebraic (-y) (T.exists_uniform_valuation_bound_of_is_algebraic (y - x) (A x)) := by rw [← matrix_pow_prod_add_single _ _ (hA x).1]; ring_nf
  calc T.rel (N y) (N x) ≤ T.rel (N x ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-y) (A x)) (N x) := T.rel_monotone_left up _
    _ = T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-y) (A x)) (N x) := T.rel_sup_left _ _
    _ ≤ T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-y) (A x)) (T.exists_uniform_valuation_bound_of_is_algebraic (-x) (A x)) := T.rel_antitone_right_1 _ (term x le_rfl)
    _ = _ := by rw [e, rel_transform_eq _ (hA x).1 (T.iterate_mem_ratio_closure _ _ (hA x).1), principal_part_measure_formula (hA x) (sub_nonneg.2 h)]

theorem antitone_of_antitone_basis (hA : ∀ b, T.PrincipalPartBasis (A b)) (anti : Antitone A) : Antitone fun b => T.exi_111 (A b) := fun b _ h =>
  ENNReal.toReal_mono (rel_pow_ne_top (hA b).2.1 zero_le_one) (T.rel_monotone_left (anti h) _)

theorem density_eq_integral_add_constant (hA : ∀ b, T.PrincipalPartBasis (A b)) (anti : Antitone A) (hL : ∀ c, N c ∈ T.L ι)
    (hN : ∀ c, IsLUB (valuation_monomial_lt_comparison A a c) (N c)) {c : ℝ} (hc : a ≤ c) :
    T.toCommensurableSublatticeFamily.compact_chart_density_gluing (N c) = a * Fintype.card ι + ∫ b in a..c, T.exi_111 (A b) := by
  have h_loc_24857 : N a = T.exists_uniform_valuation_bound_of_is_algebraic (-a) (T.o.pow ι) :=
    (hN a).unique (IsGreatest.isLUB ⟨Set.mem_insert _ _, filtration_value_mem_upper_bounds hA le_rfl le_rfl⟩)
  have key : T.toCommensurableSublatticeFamily.compact_chart_density_gluing (N c) - T.toCommensurableSublatticeFamily.compact_chart_density_gluing (N a) = _ :=
    sub_eq_integral_of_increment_bounds (antitone_of_antitone_basis hA anti) hc fun x y hx h => by
      have l₁ := relation_lower_bound hA hN hx h
      have l₂ := relation_upper_bound hA anti hN h
      rw [relative_measure_eq_density_sub (hL y) (hL x) (monotone_of_is_lub hN h)] at l₁ l₂
      exact ⟨(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (chart_density_mono_1 (hL y) (hL x) (monotone_of_is_lub hN h)))).1 l₁,
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 h) ENNReal.toReal_nonneg)).1 l₂⟩
  rw [h_loc_24857, chart_density_shift _ (T.mem_valuation_subring_of_is_integral_2 ι), CommensurableSublatticeFamily.map_origin_eq_zero] at key
  linarith
end Window

theorem integral_step_eq_sum_1 {a c m : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c) (anti : Antitone fun b : ℝ => if b < 0 then m else 0) :
    ∫ b in a..c, (if b < 0 then m else 0) = -a * m := by
  have h₁ : ∫ b in (0 : ℝ)..c, (if b < 0 then m else 0) = ∫ b in (0 : ℝ)..c, 0 :=
    intervalIntegral.integral_congr fun x hx => by simp [(Set.uIcc_of_le hc ▸ hx).1]
  rw [← intervalIntegral.integral_add_adjacent_intervals anti.intervalIntegrable anti.intervalIntegrable, h₁,
    intervalIntegral.integral_of_le ha, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun (g := fun _ => m) measurableSet_Ioo fun x hx => by simp [hx.2]]
  simp [ha]

theorem exists_lub_of_nonpositive_shift (hA : ∀ b, T.PrincipalPartBasis (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.exi_111 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) {a : ℝ} (ha : a ≤ 0) :
    ∃ M ∈ T.L ι, IsLUB (insert (T.exists_uniform_valuation_bound_of_is_algebraic (-a) (T.o.pow ι)) (Set.range fun b => T.exists_uniform_valuation_bound_of_is_algebraic (-b) (A b))) M ∧
      T.toCommensurableSublatticeFamily.compact_chart_density_gluing M = ∫ b in Set.Ioi a, (T.exi_111 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose N hL hN using exists_lub_valuation_monomials hA a
  have step : Antitone fun b : ℝ => if b < 0 then (Fintype.card ι : ℝ) else 0 := fun b b' h => by
    dsimp only; split_ifs <;> first | exact le_rfl | positivity | linarith
  obtain ⟨M, hM, lub, compact_chart_density_gluing⟩ := exists_lub_with_prescribed_value (fun n : ℕ => hL n) (fun _ _ h => monotone_of_is_lub hN (Nat.cast_le.2 h))
    ((intervalIntegral_tendsto_integral_Ioi a int.integrableOn tendsto_natCast_atTop_atTop).congr fun n => by
      rw [intervalIntegral.integral_sub (antitone_of_antitone_basis hA anti).intervalIntegrable step.intervalIntegrable,
        integral_step_eq_sum_1 ha n.cast_nonneg step, density_eq_integral_add_constant hA anti hL hN (ha.trans n.cast_nonneg)]
      ring)
  have ub : upperBounds (Set.range fun n : ℕ => N n) =
      upperBounds (insert (T.exists_uniform_valuation_bound_of_is_algebraic (-a) (T.o.pow ι)) (Set.range fun b => T.exists_uniform_valuation_bound_of_is_algebraic (-b) (A b))) := by
    ext U; refine ⟨fun hU => ?_, fun hU => ?_⟩
    · rintro _ (rfl | ⟨b, rfl⟩)
      exacts [((hN 0).1 (Set.mem_insert _ _)).trans (by simpa using hU (Set.mem_range_self 0)),
        ((hN _).1 (Set.mem_insert_of_mem _ ⟨b, Nat.le_ceil b, rfl⟩)).trans (hU (Set.mem_range_self _))]
    · rintro _ ⟨n, rfl⟩
      exact (hN n).2 fun x hx => hU (Set.insert_subset_insert (Set.image_subset_range _ _) hx)
  exact ⟨M, hM, by unfold IsLUB; rw [← ub]; exact lub, compact_chart_density_gluing⟩

theorem exists_shifted_subobject_family (hA : ∀ b, T.PrincipalPartBasis (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.exi_111 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.subobject_family_condition (Set.range fun b => T.exists_uniform_valuation_bound_of_is_algebraic (-b) (A b)) n ∧
      T.toCommensurableSublatticeFamily.compact_chart_density_gluing n = ∫ b, (T.exi_111 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose M hM lub compact_chart_density_gluing using fun k : ℕ => exists_lub_of_nonpositive_shift hA anti int (neg_nonpos.2 k.cast_nonneg)
  have h_loc_16169 : Antitone M := fun k k' h => (lub k').2 <| by
    rintro _ (rfl | hx)
    exacts [(span_power_bound_antitone_1 (by simpa using h) origin_mem_unit_cone_1).trans ((lub k).1 (Set.mem_insert _ _)),
      (lub k).1 (Set.mem_insert_of_mem _ hx)]
  have U : (⋃ k : ℕ, Set.Ioi (-(k : ℝ))) = Set.univ :=
    Set.iUnion_eq_univ_iff.2 fun x => (exists_nat_gt (-x)).imp fun n hn => by simp; linarith
  have lim := tendsto_setIntegral_of_monotone (s := fun k : ℕ => Set.Ioi (-(k : ℝ))) (fun _ => measurableSet_Ioi)
    (fun _ _ h => Set.Ioi_subset_Ioi (by simpa using h)) int.integrableOn
  rw [U, setIntegral_univ] at lim
  obtain ⟨n, hn, analytic_matrix_criterion_1, h_arg_10395⟩ := exists_glb_of_value_tendsto hM h_loc_16169 (lim.congr fun k => (compact_chart_density_gluing k).symm)
  refine ⟨n, hn, ⟨T.matrix_card_le ι hn, ?_, fun B hB ub => le_of_forall_le_sup (T.matrix_card_le ι hn) hB fun k => ?_⟩, h_arg_10395⟩
  · rintro _ ⟨b, rfl⟩
    exact analytic_matrix_criterion_1.2 (by rintro _ ⟨k, rfl⟩; exact (lub k).1 (Set.mem_insert_of_mem _ ⟨b, rfl⟩))
  refine (analytic_matrix_criterion_1.1 ⟨k, rfl⟩).trans ((lub k).2 ?_)
  rintro _ (rfl | hx)
  exacts [by rw [neg_neg]; exact le_sup_right, (ub _ hx).trans le_sup_left]

end Ari_102.valuation_descent
