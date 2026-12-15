import P.AtlasReductionPrinciple_M28501
import P.ExistsGeometricBoundOfGenerators_M57831

noncomputable section

open NumberField Height Real Module SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1.HeightOnePrimes w_arith ProjectiveVarieties_1.B

namespace ProjectiveVarieties_1.D

open NumberFieldPlaces_3 in
theorem absolute_value_condition_of_matrix_bound : ReductionAndAtlasHypotheses → dyadic_derivation_condition.Fra_100 → dedekind_number_field_condition_10 → valuation_bounds_for_polynomial_derivations → polynomial_derivation_value_compatibility := by
  intro o subspace_discrepancy _ trace_mul_nilpotent_eq_zero E ι _ _ _ s p m x ψ τ f top ind pair_eq_code_of_equality fr r₀
  classical
  obtain ⟨K, _, _, j, t, rfl, hj⟩ := fg_adjoin_and_is_transcendence_basis τ
  obtain ⟨sum_vanishes_iff_on_uniqueness_sets, d, δ, du, hd⟩ := exists_valuation_adapted_coordinates o.smooth_hypersurface_condition_1 j t ind fun y => (hj _).2 ⟨y, rfl⟩
  obtain ⟨c, M₀, u, J, T, T₁, FreeGradedGenerators, affine_lie_morphism_of_torsion_fixed, blo_104, h_le_7708, hb⟩ := trace_mul_nilpotent_eq_zero E ι s p m x ψ _ f top ind pair_eq_code_of_equality fr δ du
  choose u₀ hu using fun a i => (hj _).1 ((blo_104 a).2.2 i)
  have u1 : ∀ a i, u a i ≠ 0 := fun a => homogeneous_gradient_estimate (fun b => δ b) (u a) ((blo_104 a).1.symm.trans_ne (blo_104 a).2.1)
  have on : ∀ a, j (tendsto_of_flat_valuation_transfer t a) = tendsto_of_flat_valuation_transfer (j ∘ t) a := Fin.cases (map_one j) fun _ => rfl
  have def_101 : ∀ a, tendsto_of_flat_valuation_transfer (j ∘ t) a ≠ 0 := Fin.cases one_ne_zero ind.ne_zero
  let P : AbcStatement_1.Pair :=
    { K := K, M := p, x := tendsto_of_flat_valuation_transfer t, x_zero := rfl, x_ne := fun a e => def_101 a (by rw [← on, e, map_zero]), integral_comparison_eq := sum_vanishes_iff_on_uniqueness_sets
      n := p, aev_100 := d, r := 1, g := fun _ => 1, deg := fun _ => 0
      homogeneous := fun _ => MvPolynomial.isHomogeneous_one _ _, proper := ⟨0, by simp⟩ }
  have h_loc_17283 : ∀ a, j (P.der_117 (u₀ a)) = J a := fun a =>
    (exists_section_derivative_matrix j (fun b => d b) (fun b => δ b) hd (u₀ a)).trans (by simp only [hu]; exact (blo_104 a).1.symm)
  obtain ⟨G, hG⟩ := subspace_discrepancy P (Fin c) u₀ (fun a i e => u1 a i ((hu a i).symm.trans ((congrArg j e).trans (map_zero j))))
    (fun a e => (blo_104 a).2.1 ((h_loc_17283 a).symm.trans ((congrArg j e).trans (map_zero j)))) (1 / (2 * (m + 1))) (by positivity)
  choose C hC using fun n => hG n (Set.mem_univ n)
  have lo : ∀ y, wit_100 (j ∘ t) (j y) := fun y =>
    isAlgebraic_algebraMap (⟨j y, (hj _).2 ⟨y, rfl⟩⟩ : IntermediateField.adjoin ℚ (Set.range (j ∘ t)))
  obtain ⟨T₀, analytic_at_of_local_condition, exists_uniform_adjoint_residual_bound, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102, dominates_ackermann_of_graded_generators⟩ := lie_word_functional_of_card_bound (wit_100 (j ∘ t)) (fun _ h => IsAlgebraic.inv h) (a := tendsto_of_flat_valuation_transfer (j ∘ t)) (b := J)
    (c := u) (G := Finset.image (fun y : K => j y) G) affine_lie_morphism_of_torsion_fixed (fun a => on a ▸ lo _) (fun a => h_loc_17283 a ▸ lo _) (fun a i => hu a i ▸ lo _) h_le_7708
    fun y h => by
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 h
      exact lo z
  refine ⟨T₀, T₁, 2 * (m * ∑ n ∈ Finset.range (r₀ + 1), |C n| + r₀ * (m + 2) * (1 + log M₀)), analytic_at_of_local_condition,
    fun F _ _ M B ev hr M0 integer_matrix_family_condition ⟨φ, h⟩ good a₀ => ?_⟩
  have n0 : ∀ y ∈ T₀, y ≠ 0 → ev y ≠ 0 := fun y k => nz h (integer_matrix_family_condition k) (integer_matrix_family_condition (exists_uniform_adjoint_residual_bound y k))
  have h_loc_5401 : (T : Set E) ⊆ B := fun y k => integer_matrix_family_condition (s1 k)
  obtain ⟨a, b, tt, S, ht, hS, k⟩ := eventually_plane_integral_estimate (m := m) (τ := fun a => ev (tendsto_of_flat_valuation_transfer (j ∘ t) a)) (u := fun a i => ev (u a i))
    (J := fun a => ev (J a)) M0 FreeGradedGenerators (n0 f mul_vec_eq_zero_of_det_ne_zero pair_eq_code_of_equality) (fun a => n0 _ (determinant_product_equations_of_pos a) (def_101 a)) (fun a => n0 _ (det_102 a) (blo_104 a).2.1)
    (fun a i => n0 _ (dominates_ackermann_of_graded_generators a i) (u1 a i)) (fun w => (hb B F ev w.1 h_loc_5401 ⟨φ, h⟩).1
      fun q => (w.map_ratCast q).trans (by rw [← Rat.norm_cast_real, Real.norm_eq_abs]))
    (fun w => ((hb B F ev w.1 h_loc_5401 ⟨φ, h⟩).2 w.add_le).1) fun w tez_100 twm_100 => by
      obtain ⟨B', eval_sum_eq_zero_map, h', bounded_polynomial_projection, integral_projection_criterion, mixed_anticommutator_eq_scaled_delta, y2⟩ := good w tez_100
      have q := ((hb B' F eval_sum_eq_zero_map w.1 (fun y k => (integral_projection_criterion y (s1 k)).1) h').2 w.add_le).2 bounded_polynomial_projection twm_100 mixed_anticommutator_eq_scaled_delta y2
      simp only [(integral_projection_criterion _ mul_vec_eq_zero_of_det_ne_zero).2, fun a => (integral_projection_criterion _ (determinant_product_equations_of_pos a)).2, fun a => (integral_projection_criterion _ (det_102 a)).2, fun a i => (integral_projection_criterion _ (dominates_ackermann_of_graded_generators a i)).2] at q
      exact q
  obtain ⟨A, χ, hA, hq, hχ⟩ := minimal_prime_eq_ker_aeval h j
  let z : V.FieldValuedPoint K F := ⟨A, χ⟩
  have mixed_monomial_coordinate : ∀ (y : K) {y' : E}, j y = y' → y' ∈ T₀ → z.val y = ev y' := fun y y' e k => by
    subst e
    exact (dif_pos (hA y (integer_matrix_family_condition k))).trans (hχ ⟨y, hA y (integer_matrix_family_condition k)⟩)
  have main : V.adelic_height (fun β => z.val (P.der_117 (u₀ β))) (fun β i => z.val (u₀ β i)) a b ≤
      1 / (2 * (m + 1)) * logHeight (fun i => z.val (tendsto_of_flat_valuation_transfer t i)) + C (finrank ℚ F) * (1 + log |(discr F : ℝ)|) :=
    hC _ F rfl z (fun g k => hA g (integer_matrix_family_condition (s2 (Finset.mem_image_of_mem _ k)))) hq a b
  rw [funext fun β => mixed_monomial_coordinate _ (h_loc_17283 β) (det_102 β), funext₂ fun β i => mixed_monomial_coordinate _ (hu β i) (dominates_ackermann_of_graded_generators β i), funext fun i => mixed_monomial_coordinate _ (on i) (determinant_product_equations_of_pos i)] at main
  have fs : ∑ w : InfinitePlace F, w.mult * log (w (ev (J (a w)))) + ∑ w ∈ S, (log (w (ev (J (b w)))) - tt w) ≤
      V.adelic_height (fun β => ev (J β)) (fun β i => ev (u β i)) a b := by
    rw [V.adelic_height, finsum_eq_sum_of_support_subset (s := S) _ fun w q => by
      by_contra r
      refine q ?_
      have r2 : w (ev (J (b w))) = 1 := (hS w r (b w)).1
      have add_le_mul_add_div : ∀ i, w (ev (u (b w) i)) = 1 := (hS w r (b w)).2
      simp only [r2, add_le_mul_add_div, log_one, ne_eq, not_true, exists_false, if_false, sub_zero]]
    refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => sub_le_sub_left ?_ _)
    split_ifs with q
    · obtain e | ⟨-, e⟩ := ht w
      · exact e.ge
      · exact q.elim fun i n => (n (e i)).elim
    · obtain e | ⟨e, -⟩ := ht w
      · exact e ▸ factorial_exp_bound_nonneg w
      · exact e.ge
  exact (exists_geometric_bound_of_generators (τ := fun a => ev (tendsto_of_flat_valuation_transfer (j ∘ t) a)) ((h 1).trans (map_one φ)) a₀.succ).trans
    (NumberFieldPlaces_3.exists_exponential_counting_parameters k (fs.trans main) (Finset.single_le_sum (f := fun n => |C n|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hr))) (logHeight_nonneg _) (Nat.cast_le.2 hr) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (algebraic_dependence_over_tower F) (log_natCast_nonneg _) (log_natCast_nonneg _))

end ProjectiveVarieties_1.D
