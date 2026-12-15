import P.BaseHypothesis_M47023
import P.BranchIndexType_M76839
import P.IsSmoothForm_M22210
import P.FinitePlaceApplyIntegerLeOne_M34101
import P.WeightedOrderBound_M03171
import P.ModelLiftingPrinciples_M65371

noncomputable section
namespace w_arith.SmoothCurve_1
open PolynomialLinearAlgebra_1 PolynomialLinearAlgebra_1.Field PolynomialLinearAlgebra_1.is_local_equation_pair Genus_1 Genus_1.OppositeUnipotentFactorization Module NumberField IsDedekindDomain
open scoped LaurentSeries

variable {F : Type} [Field F] [NumberField F]

theorem sum_log_norm_maximal_ideals (S : Finset (FinitePlace F)) : finite_place_set_weight (S : Set (FinitePlace F)) =
    ∑ l ∈ S.map FinitePlace.equivHeightOneSpectrum.toEmbedding, Real.log (Ideal.absNorm l.asIdeal) := by
  rw [finite_place_set_weight, finsum_mem_coe_finset, Finset.sum_map]
  rfl

theorem GeometricAuxiliaryHypotheses.integral_iff_local_conditions (T : GeometricAuxiliaryHypotheses) (C : SmoothCurve_1 F) (S : Finset (FinitePlace F)) :
    C.uniform_mordell_bound_1 (S.map FinitePlace.equivHeightOneSpectrum.toEmbedding) ↔
      ∀ w ∉ S, residue_specialization_preserving_finrank C.field C.prime_matrix_condition_of_siegel_geometry w.1 := by
  refine (FinitePlace.equivHeightOneSpectrum.forall_congr fun w => imp_congr ?_ ?_).symm
  · exact not_congr (Finset.mem_map' FinitePlace.equivHeightOneSpectrum.toEmbedding).symm
  exact (T.tate_normal_form_coordinates F C w _ fun a => by simpa using T.valuation_subring_of_subalgebra F w.maximalIdeal a).symm

theorem GeometricAuxiliaryHypotheses.adjoin_generator_comparison (T : GeometricAuxiliaryHypotheses) (back : IntegralFieldExtensions_1.exists_function_field_with_good_reduction_bound) {g : ℕ} (pos : 0 < g) {A : Subalgebra F F⸨X⸩}
    (h : laurent_genus_condition g A) : ∃ (C : SmoothCurve_1 F) (x : C.FieldValuedPoint) (j : C.field →ₐ[F] F⸨X⸩), C.prime_matrix_condition_of_siegel_geometry = g ∧
      is_local_expansion x j ∧ regular_away_from_pole_algebra j = A ∧ ∀ w : FinitePlace F, GoodReduction_1 g A w.1 → residue_specialization_preserving_finrank C.field g w.1 := by
  obtain ⟨K, _, _, j, gen, ⟨t, ht⟩, rfl, red⟩ := back F g A pos h
  obtain ⟨C, ⟨e⟩⟩ := T.number_field_matrix_result F K (((T.dedekind_field_condition_verified F K).1 g).1 gen).1
  obtain ⟨up, h_loc_18091, off⟩ := T.transport F _ K e g
  obtain ⟨x, hx⟩ := (T.punctured_curve_sections_hold F C).2.1 (j.comp (e : _ →ₐ[F] K)) ⟨e.symm t, by simpa using ht⟩
  refine ⟨C, x, _, ?_, hx, off j, fun w hw => h_loc_18091 _ (red w hw)⟩
  exact (((T.dedekind_field_condition_verified F _).1 _).1 (T.differential_membership_iff F C).2.2.1).2.symm.trans (((T.dedekind_field_condition_verified F _).1 g).1 (up gen)).2

theorem geometric_auxiliary_bound (T : GeometricAuxiliaryHypotheses) (back : IntegralFieldExtensions_1.exists_function_field_with_good_reduction_bound) {g r : ℕ} {a b B : ℝ} (pos : 0 < g)
    (h : uniform_bound_with_two_nat_three_real_params g r a b B) : genus_rank_bound g r a b B := by
  intro F E _ _ _ _ _ hr A S has_100 good m hm
  obtain ⟨C, x, j, rfl, hx, rfl, red⟩ := T.adjoin_generator_comparison back pos has_100
  exact sum_log_norm_maximal_ideals S ▸ h F E C x j _ hr rfl hx ((T.integral_iff_local_conditions C S).2 fun w hw => red w (good w hw)) m hm

theorem height_one_bound_of_finset_bound_1 (T : GeometricAuxiliaryHypotheses) (exists_filtered_section_of_degree_zero : SchemeSetting_1) {g r : ℕ} {a b B : ℝ} (pos : 0 < g) (h0 : 0 ≤ a)
    (h : genus_rank_bound g r a b B) : uniform_bound_with_two_nat_three_real_params g r a b (B + a * (r * small g)) := by
  classical
  rintro F E _ _ _ _ _ C x j S hr rfl hx good m hm η θ h₁ h₂ h₃
  obtain ⟨S, rfl⟩ := FinitePlace.equivHeightOneSpectrum.finsetCongr.surjective S
  obtain ⟨has_100, reduce⟩ := exists_filtered_section_of_degree_zero F _ _ j pos (T.differential_membership_iff F C).2.2.1 hx.1
  have hpos : 0 < small C.prime_matrix_condition_of_siegel_geometry := by unfold small; positivity
  have hT : {w : FinitePlace F | w (small C.prime_matrix_condition_of_siegel_geometry) ≠ 1}.Finite :=
    FinitePlace.hasFiniteMulSupport (K := F) (Nat.cast_ne_zero.mpr hpos.ne')
  refine (h F E hr _ (S ∪ hT.toFinset) has_100 (fun w hw => ?_) m hm η θ h₁ h₂ h₃).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset] at hw
    exact reduce w (not_not.mp hw.2) ((T.integral_iff_local_conditions C S).1 good w hw.1)
  have hu := finsum_mem_union_inter (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))
    S.finite_toSet hT
  have hi : 0 ≤ finite_place_set_weight (S ∩ {w : FinitePlace F | w (small C.prime_matrix_condition_of_siegel_geometry) ≠ 1}) :=
    finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hb := weighted_order_bound.exceptional_places_bound.finite_place_weight_le_log (small C.prime_matrix_condition_of_siegel_geometry) hpos hT
  have hl : (finrank ℚ F : ℝ) * Real.log (small C.prime_matrix_condition_of_siegel_geometry) ≤ r * small C.prime_matrix_condition_of_siegel_geometry :=
    mul_le_mul (Nat.cast_le.mpr hr) (Real.log_le_self (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  rw [Equiv.finsetCongr_apply, ← sum_log_norm_maximal_ideals, Finset.coe_union, Set.Finite.coe_toFinset]
  unfold finite_place_set_weight at hi hb ⊢
  nlinarith

theorem sharp_abc_reduction (T : GeometricAuxiliaryHypotheses) (back : IntegralFieldExtensions_1.exists_function_field_with_good_reduction_bound) (h : base_hypothesis_1 ∧ not_genus_rank_bound_of_lt_one_1) : weighted_order_bound :=
  ⟨fun n pos a ha b B hB => h.1 n pos a ha b B
      (geometric_auxiliary_bound T back (by have := Nat.gcd_le_left 4 pos; omega) hB),
    fun g r two hr b hb a B hB => h.2 g r two hr b hb a B (geometric_auxiliary_bound T back (by omega) hB)⟩

theorem branch_condition_of_linear_algebra (T : GeometricAuxiliaryHypotheses) (back : IntegralFieldExtensions_1.exists_function_field_with_good_reduction_bound) (good : iterated_derivative_bounds_outside_finite_set) (h : PolynomialLinearAlgebra_1.branch_index_type) : branch_index_type := by
  intro F _ _ g pos
  obtain ⟨A, -, -, has_100, -⟩ := h F g pos
  obtain ⟨C, x, j, rfl, -, -, red⟩ := T.adjoin_generator_comparison back pos has_100
  exact ⟨C, _, rfl, ⟨x⟩, (T.integral_iff_local_conditions C (good F _ A pos has_100).toFinset).2 fun w hw => red w (by simpa using hw)⟩

end w_arith.SmoothCurve_1
