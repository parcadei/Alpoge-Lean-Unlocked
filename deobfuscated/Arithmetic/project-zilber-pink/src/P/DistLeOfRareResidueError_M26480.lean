import P.TrdegOfIndependentCoordinatePolynomial_M23844
import P.IsIntegralOfPrimeLocalTests_M93023

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticDifferentiation_6
open finite_scale_index finite_scale_index.lie_matrix_subgroup.Int_100 Matrix Complex Metric Function
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition)
open finite_scale_index.N.AnalyticDerivatives (theta_conjugation_relation local_section_family_1 analytic_at_subalgebra sum_root_multiplicity_eq_degree)

def growth_subalgebra {X : Type} (S : Set X) (b : X → ℝ) (h : ∀ z ∈ S, 2 ≤ b z) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | ∃ k : ℕ, ∀ z ∈ S, ‖f z‖ ≤ b z ^ k}
  mul_mem' := fun ⟨k, a⟩ ⟨l, c⟩ => ⟨k + l, fun z u => (norm_mul _ _).trans_le
    ((mul_le_mul (a z u) (c z u) (norm_nonneg _) ((norm_nonneg _).trans (a z u))).trans_eq (pow_add _ _ _).symm)⟩
  add_mem' := fun ⟨k, a⟩ ⟨l, c⟩ => ⟨k + l + 1, fun z u =>
    have p := one_le_two.trans (h z u)
    (norm_add_le _ _).trans ((add_le_add ((a z u).trans (pow_le_pow_right₀ p le_self_add)) ((c z u).trans
      (pow_le_pow_right₀ p le_add_self))).trans ((mul_two _).ge.trans ((mul_le_mul_of_nonneg_left (h z u)
        (pow_nonneg (zero_le_one.trans p) _)).trans_eq (pow_succ _ _).symm)))⟩
  algebraMap_mem' t := (pow_unbounded_of_one_lt ‖t‖ one_lt_two).imp fun k a z u => a.le.trans (pow_le_pow_left₀ zero_le_two (h z u) k)
theorem dist_le_of_rare_residue_error {a : ℕ} {Y : Type} [Zero Y] {m : V a → Y} (p : ∀ z ∈ WeightedColumnData (3 / 4) a, ∀ j, m (z + Pi.single j 1) = m z) {z} (u : z ∈ WeightedColumnData (3 / 4) a) :
    ∃ z' : V a, (∀ j, (z' j).im = (z j).im ∧ |(z' j).re| ≤ 1) ∧ m z' = m z := by
  have valuation_bound_polynomial_eval : ∀ j, Periodic ((WeightedColumnData (3 / 4) a).indicator m) (Pi.single j 1) := fun j z => by
    have e : z + Pi.single j 1 ∈ WeightedColumnData (3 / 4) a ↔ z ∈ WeightedColumnData (3 / 4) a := forall_congr' fun l => by
      rw [Pi.add_apply, Pi.single_apply]; split_ifs <;> simp
    by_cases h : z ∈ WeightedColumnData (3 / 4) a
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (e.2 h), p z h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt e.1 h)]
  have exists_integral_regular_representation := Finset.sum_induction (s := Finset.univ) (fun j => (-round (z j).re) • (Pi.single j 1 : V a)) (Periodic _)
    (fun _ _ => Periodic.add_period) (periodic_with_period_zero _) (fun j _ => (valuation_bound_polynomial_eval j).zsmul _) z
  rw [show z + _ = fun j => z j - round (z j).re from funext fun j => by simp [Finset.sum_apply, Pi.single_apply, sub_eq_add_neg],
    Set.indicator_of_mem u, Set.indicator_of_mem (show _ ∈ WeightedColumnData (3 / 4) a from fun j => by simpa using u j)] at exists_integral_regular_representation
  exact ⟨_, fun j => ⟨by simp, by simpa using (abs_sub_round (z j).re).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩, exists_integral_regular_representation⟩

theorem not_adjoint_spectral_of_saturation (H : IrreducibleChartCriterion) : intermediate_field_place_condition_5 := by
  intro D M R R' a q y T N G G' S₀ S₁ exists_iterate_stable_prime_subset eve_101 b nil eT dyadic_quadratic_valuation_bound fl
  have c0 : ∀ j, ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (N j))) = (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (N j)) := fun j =>
    (congrArg (ad D.L ℂ) (funext fun _ => ofReal_ratCast _)).trans (finite_family_element.map_matrix_ad D.L (Rat.castHom ℂ) (N j)).symm
  have unit_equation_ratio_height_le : ∀ u v w, ad D.L ℂ (complex_linear_combination_1 N u) * ad D.L ℂ (complex_linear_combination_1 N v) * ad D.L ℂ (complex_linear_combination_1 N w) = 0 := fun u v w => by
    simp only [complex_linear_combination_1, L.ad_sum_1, L.ad_smul_of_comm_ring, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, c0, ← map_mul, (nil.2.2 _ _ _).2, map_zero,
      smul_zero, Finset.sum_const_zero]
  have integral_and_residue_independent : ∀ j ζ, complex_linear_combination_1 N (Pi.single j ζ) = ζ • block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (N j)) := fun j ζ => by simp [complex_linear_combination_1, Pi.single_apply]
  have add_le_mul_add_div : ∀ Z u, block_mem_lie_algebra_iff Z = complex_linear_combination_1 N u → ad D.L ℝ Z ^ 3 = 0 := fun Z u e => Matrix.map_injective ofReal_injective
    (show ofRealHom.mapMatrix _ = ofRealHom.mapMatrix _ by
      rw [map_zero, map_pow, pow_three', show ofRealHom.mapMatrix _ = _ from (L.ad_complexification Z).symm, e, unit_equation_ratio_height_le])
  obtain ⟨g, eg⟩ : ∃ g : V a → transform_compatible D.n ℂ, ∀ u, D.e2 (complex_linear_combination_1 N u) = g u := ⟨_, fun _ => rfl⟩
  have ga : ∀ u v X, g u * (g v * X) = g (u + v) * X := fun u v X => by
    rw [← eg, ← eg, ← eg, ← mul_assoc, ← truncated_exp_add ?_ (unit_equation_ratio_height_le _ _ _) (unit_equation_ratio_height_le _ _ _)]
    · simp only [complex_linear_combination_1, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    simp only [complex_linear_combination_1, L.ad_sum_1, L.ad_smul_of_comm_ring, c0]
    exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ((Commute.map (sub_eq_zero.1 ((L.ad_mul_vec_eq_commutator _ _).symm.trans
      ((congrArg _ (nil.2.2 i j i).1).trans L.ad_zero_2))) _).smul_left _).smul_right _
  have symmetric_shear_conjugation : g 0 = 1 := by rw [← eg, ← frame_endpoint_sub_ne_zero (D := D)]; simp [complex_linear_combination_1]
  have weighted_projectors_mul_inverse : ∀ u, ProductFieldAutomorphism D (g u) := fun u => eg u ▸ (H.weighted_projectors_mul_inverse D).1 _ ((pow_three' _).trans (unit_equation_ratio_height_le _ _ _))
  have function_subring_on : ∀ 𝓡 : Subalgebra ℂ (V a → ℂ), (∀ j, (· j) ∈ 𝓡) → (∀ i k, (G · i k) ∈ 𝓡) → ∀ u, theta_conjugation_relation 𝓡 fun z => g u * (g (-z) * (G z * S₁)) :=
    fun 𝓡 h h' u => (theta_conjugation_relation.const _).mul (theta_conjugation_relation.mul (by simp only [← eg]; exact (local_section_family_1.exists_equivariant_coordinate_algebra (local_section_family_1.exi_106 h) _).e2)
      fun i k => sum_root_multiplicity_eq_degree (h' i) fun l => 𝓡.algebraMap_mem (S₁ l k))
  obtain ⟨m, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ : ∃ m : V a → transform_compatible D.n ℂ, (∀ z ∈ WeightedColumnData (3 / 4) a, ∀ j, m (z + Pi.single j 1) = m z) ∧ (∀ z ∈ WeightedColumnData (3 / 4) a,
      (∀ u, theta_conjugation_relation (analytic_at_subalgebra z) fun z => g u * m z) ∧ m z * D.exi_101 D.y₀ = m z ∧ GermExpressionBound (g z * m z) (y z)) ∧ ∀ u, ∃ k : ℕ, ∀ z ∈ WeightedColumnData (3 / 4) a,
        (∀ j, |(z j).re| ≤ 1) → ∀ i j, ‖(g u * m z) i j‖ ≤ Real.exp (1 + ∑ j, ((z j).im + 1)) ^ k := by
    refine ⟨fun z => g (-z) * (G z * S₁), fun z u j => ?_, fun z u => ⟨function_subring_on _ (fun j => analyticAt_pi_iff.1 analyticAt_id j) fun i k =>
      (dyadic_quadratic_valuation_bound.ana_103 i k).1 z u, by rw [mul_assoc, Matrix.mul_assoc, (fl z u).1], ?_⟩, fun u => ?_⟩
    · beta_reduce
      rw [((dyadic_quadratic_valuation_bound.eve_101 z u).2 j).1, eT, ← one_smul ℂ (block_mem_lie_algebra_iff _), ← integral_and_residue_independent, eg, Matrix.mul_assoc, ga, neg_add, neg_add_cancel_right]
    · have hy := eve_101.2.1 (show z ∈ WeightedColumnData 1 a from fun j => lt_trans (by norm_num) (u j))
      choose c hc using fun j => ((fl z u).2.1 (D.exi_101 (y z) *ᵥ Pi.single j 1)).1 (by rw [mulVec_mulVec, analytic_on_complex_ball.P.projection_projection_eq_inter hy])
      rw [ga, add_neg_cancel, symmetric_shear_conjugation, one_mul]
      exact ⟨hy, ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans (((fl z u).2.1 _).2 ⟨v, rfl⟩), of fun i j => c j i,
        Matrix.ext fun i j => (congrFun (hc j) i).trans (by simp)⟩
    have s0 : ∀ z ∈ WeightedColumnData (3 / 4) a, ∀ j ∈ Finset.univ, 0 ≤ (z j).im + 1 := fun z u j _ => by linarith [u j]
    have s1 : ∀ z ∈ {z ∈ WeightedColumnData (3 / 4) a | ∀ j, |(z j).re| ≤ 1}, 2 ≤ Real.exp (1 + ∑ j, ((z j).im + 1)) := fun z u =>
      le_trans (by linarith [Finset.sum_nonneg (s0 z u.1)]) (Real.add_one_le_exp _)
    choose k hk using function_subring_on (growth_subalgebra _ _ s1) (fun j => ⟨1, fun z u => (norm_le_abs_re_add_abs_im _).trans (le_trans (by
      have := Finset.single_le_sum (s0 z u.1) (Finset.mem_univ j)
      linarith [u.2 j, show |(z j).im| ≤ 1 + ∑ j, ((z j).im + 1) from abs_le.2 ⟨by linarith [u.1 j], by linarith⟩])
        ((Real.add_one_le_exp _).trans_eq (pow_one _).symm))⟩) (fun i l => ⟨R' + R', fun z u => (dyadic_quadratic_valuation_bound.transfer_invariant_valuation_predicate z u.1 u.2 i l).1.trans (by
      rw [pow_add, Real.exp_nat_mul]
      exact mul_le_mul (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (s1 z u) _))
        (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (le_add_of_nonneg_left zero_le_one)) _) (by positivity) (by positivity))⟩) u
    exact ⟨Finset.univ.sup (uncurry k), fun z v w i j => (hk i j z ⟨v, w⟩).trans (pow_le_pow_right₀ (one_le_two.trans (s1 z ⟨v, w⟩))
      (Finset.le_sup (f := uncurry k) (Finset.mem_univ (i, j))))⟩
  clear function_subring_on fl dyadic_quadratic_valuation_bound eT G G' S₀ S₁
  have up : ∀ z ∈ WeightedColumnData (3 / 4) a, ∀ j, ∀ ζ ∈ bounded_field_representation, update z j ζ ∈ WeightedColumnData (3 / 4) a := fun z u j ζ v =>
    (forall_update_iff z fun _ w => -(3 / 4) < w.im).2 ⟨v, fun l _ => u l⟩
  have st : ∀ (S : Finset (Fin a)) j, j ∉ S → (∀ z ∈ WeightedColumnData (3 / 4) a, ∃ x, GermExpressionBound (g (S.piecewise 0 z) * m z) x) → ∀ z ∈ WeightedColumnData (3 / 4) a,
      AlgebraicCoordinateData (cartier_operator_of_perfect_field (N j)) ∧ ∃ β : ℂ → complex_coordinate_condition D.n ℝ, Set.MapsTo β block_fractional_action D.X ∧ AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) block_fractional_action ∧
        ∀ ζ ∈ bounded_field_representation, GermExpressionBound (g ((insert j S).piecewise 0 z) * m (update z j ζ)) (β (Periodic.qParam 1 ζ)) := fun S j n h z u => by
    obtain ⟨k, hk⟩ := ad_cube_apply_eq_ad_apply ((insert j S).piecewise 0 z)
    refine periodic_germ_estimate H (add_le_mul_add_div _ _ ((one_smul ℂ _).symm.trans (integral_and_residue_independent j 1).symm)) (k := k)
      (C := Real.exp (2 + ∑ l ∈ Finset.univ \ {j}, ((z l).im + 1)) ^ k) (fun ζ v => ⟨fun i l => ?_, ?_,
        by rw [mul_assoc, (dot_product_singleton_words _ (up z u j ζ v)).2.1], ?_⟩) fun ζ v i l => ?_
    · exact (AnalyticAt.differentiableAt ((dot_product_singleton_words _ (up z u j ζ v)).1 _ i l)).comp ζ (hasDerivAt_update z j ζ).differentiableAt
    · rw [← m1 _ (up z u j ζ v) j, show update z j (ζ + 1) = update z j ζ + Pi.single j 1 from funext fun l => by
        by_cases c : l = j <;> simp [c]]
    · rw [← integral_and_residue_independent, eg, ga, show Pi.single j ζ + _ = S.piecewise 0 (update z j ζ) from funext fun l => by
        by_cases c : l = j <;> by_cases d : l ∈ S <;> simp [c, d, n]]
      exact h _ (up z u j ζ v)
    · have w := up z u j ζ (lt_trans (by norm_num) v)
      obtain ⟨z', e1, e2⟩ := dist_le_of_rare_residue_error m1 w
      rw [← e2, Real.exp_nat_mul, ← mul_pow, ← Real.exp_add]
      refine (hk z' (fun l => (w l).trans_eq (e1 l).1.symm) (fun l => (e1 l).2) i l).trans_eq (congrArg (Real.exp · ^ k) ?_)
      simp only [(e1 _).1, apply_update (fun _ (w : ℂ) => w.im + 1), Finset.sum_update_of_mem (Finset.mem_univ j)]
      ring
  have cs : ∀ S : Finset (Fin a), ∀ z ∈ WeightedColumnData (3 / 4) a, ∃ x, GermExpressionBound (g (S.piecewise 0 z) * m z) x := fun S => S.induction_on
    (fun z u => ⟨y z, by rw [Finset.piecewise_empty]; exact (dot_product_singleton_words z u).2.2⟩) fun j S n h z u => (st S j n h z u).2.elim fun β w =>
      ⟨_, by simpa only [update_eq_self] using w.2.2 _ (u j)⟩
  have al := fun j => st _ j (Finset.notMem_erase j Finset.univ) (cs _)
  have c1 := cs Finset.univ
  have contract_wedge : ∀ (j : Fin a) (z : V a), (insert j (Finset.univ.erase j)).piecewise (0 : V a) z = (0 : V a) := fun j z => funext fun l =>
    Finset.piecewise_eq_of_mem _ _ _ (Finset.subset_insert_iff.2 subset_rfl (Finset.mem_univ l))
  simp only [contract_wedge, Finset.piecewise_univ, symmetric_shear_conjugation, one_mul] at al c1
  choose! x hx using c1
  have h0 : ∀ z : V a, (∀ j, 0 ≤ (z j).im) → z ∈ WeightedColumnData (3 / 4) a := fun z u j => lt_of_lt_of_le (by norm_num) (u j)
  refine ⟨fun j => (al j 0 (h0 0 fun _ => le_rfl)).1, fun z u => ?_⟩
  let s : V a := fun j => (z j).re
  have ch : ∀ S : Finset (Fin a), finite_scale_index.H.Eqv D ((2 ^ R * 2 ^ R) ^ S.card) (x s) (x (S.piecewise z s)) := fun S => S.induction_on
    (by rw [Finset.piecewise_empty, Finset.card_empty, pow_zero]; exact equiv_one_refl) fun j S n h => by
      have p : ∀ l, 0 ≤ (S.piecewise z s l).im := fun l => S.piecewise_cases (p := fun w : ℂ => 0 ≤ w.im) z s (u l).2 le_rfl
      obtain ⟨β, evr_100, blm_100, def_100⟩ := (al j _ (h0 _ p)).2
      have l : ball (0 : ℂ) 2 ⊆ block_fractional_action := ball_subset_ball (le_trans (by linarith [Real.two_le_pi]) (Real.add_one_le_exp _))
      have k : ∀ ζ : ℂ, 0 ≤ ζ.im → x (update (S.piecewise z s) j ζ) = β (Periodic.qParam 1 ζ) ∧ ‖Periodic.qParam 1 ζ - 0‖ ≤ 2 / 2 := fun ζ v =>
        have w : ζ ∈ bounded_field_representation := lt_of_lt_of_le (by norm_num) v
        ⟨(def_100 ζ w).eq H (hx _ (up _ (h0 _ p) j ζ w)), by simpa [Periodic.qParam] using (conjugate_diagonal_quadratic_le (w := 0)).2 v⟩
      rw [Finset.card_insert_of_notMem n, pow_succ, Finset.piecewise_insert, (k _ (u j).2).1]
      refine equiv_trans_1 (by positivity) (by positivity) h ?_
      rw [← update_eq_self j (S.piecewise z s), (k _ (p j)).1]
      exact exists_rescaled_parameter_bounds exists_iterate_stable_prime_subset two_pos (evr_100.mono_left l) (blm_100.mono l) (k _ (p j)).2 (k _ (u j).2).2
  have c2 := ch Finset.univ
  rw [Finset.piecewise_univ, Finset.card_univ, Fintype.card_fin] at c2
  have eZ : block_mem_lie_algebra_iff (∑ j, (z j).re • cartier_operator_of_perfect_field (N j)) = complex_linear_combination_1 N s := funext fun i => by simp [complex_linear_combination_1, block_mem_lie_algebra_iff, s, Finset.sum_apply]
  have t := fun w v => (hx w v).trdeg_of_independent_coordinate_polynomials (weighted_projectors_mul_inverse s) (eg s ▸ eZ ▸ logarithmic_size_estimate H (add_le_mul_add_div _ _ eZ) (hx w v).1)
  have curve_point_vanishing_of_fiber_hypotheses := eqv_mul_vec (L.exp_ad_preserves_locus D (∑ j, (z j).re • cartier_operator_of_perfect_field (N j))).1 c2
  have us := h0 s fun _ => le_rfl
  have valuation_map_eq_one_1 := h0 z fun j => (u j).2
  rw [(dot_product_singleton_words s us).2.2.eq H (t s us)] at curve_point_vanishing_of_fiber_hypotheses
  have ln : Set.MapsTo (fun ζ : ℂ => ζ • s) (ball (1 / 2) 1) (WeightedColumnData 1 a) := fun ζ v j => by
    have : |ζ.im| < 1 := by simpa using (abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 v)
    simpa [s] using neg_lt_of_abs_lt ((abs_mul ζ.im (z j).re).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) this (u j).1))
  have integer_ring_criterion_of_saturation := exists_rescaled_parameter_bounds exists_iterate_stable_prime_subset (β := fun ζ => y (ζ • s)) (t := 0) (t' := 1) one_pos (eve_101.2.1.comp ln) (fun ζ v =>
    (eve_101.2.2.1 _ (ln v)).comp (f := fun ζ : ℂ => ζ • s) (analyticAt_id.smul analyticAt_const)) (by norm_num) (by norm_num)
  rw [zero_smul, one_smul] at integer_ring_criterion_of_saturation
  have r : 4 ≤ R := le_trans (by norm_num) exists_iterate_stable_prime_subset.cont_diff_at_smul_fderiv_apply.1
  have o : (1 : ℝ) ≤ 2 ^ R * 2 ^ R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two)
  refine ⟨_, (t z valuation_map_eq_one_1).1, (isi_100 exists_iterate_stable_prime_subset.cont_diff_at_smul_fderiv_apply.2 (by omega) (dot_product_singleton_words 0 (h0 0 fun _ => le_rfl)).2.2.1 (t z valuation_map_eq_one_1).1 b (one_le_mul_of_one_le_of_one_le o
    (one_le_pow₀ o)) (equiv_trans_1 (by positivity) (by positivity) integer_ring_criterion_of_saturation curve_point_vanishing_of_fiber_hypotheses)).trans (le_trans (mul_le_mul_of_nonneg_right ((pow_succ' _ _).ge.trans
      (pow_le_pow_right₀ o (Nat.succ_le_succ nil.1))) (by positivity)) (by exact_mod_cast exists_exponential_counting_parameters r)), (t z valuation_map_eq_one_1).to (eg _ ▸ weighted_projectors_mul_inverse _) ?_⟩
  rw [eg, ga, show _ + s = z from funext fun j => (add_comm _ _).trans ((congrArg _ (mul_comm _ _)).trans (re_add_im (z j)))]
  exact (dot_product_singleton_words z valuation_map_eq_one_1).2.2
end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticDifferentiation_6
