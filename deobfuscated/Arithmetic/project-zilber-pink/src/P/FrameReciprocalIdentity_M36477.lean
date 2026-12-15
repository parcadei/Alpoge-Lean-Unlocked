import P.ExistsValuationAdaptedCoordinates_M04946
import P.ExistsResidueSpecialization_M35742

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.differential_field_condition_11
open Matrix finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField IsLocalRing
open valuation_matrix_subring (cocharacter_continuation_condition)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {W : LocalEvaluationField D C s K} {l N p M : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l} {v : PadicComplexValuation p}
  {y y' : complex_coordinate_condition D.n ℝ} {a b : W.F}
theorem frame_reciprocal_identity {z z' : v.V} : residue v.V z = residue v.V z' ↔ v.V.valuation (z - z' : ℂ) < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, v.V.valuation_lt_one_iff]; rfl
theorem prime_cast_residue_eq_zero : residue v.V p = 0 := (residue_eq_zero_iff _).2 ((v.V.valuation_lt_one_iff _).2 v.lt)
variable (W v) in
def rational_matrix_point_condition (m : y ∈ D.X) (m' : y' ∈ D.X) : Subring W.F where
  carrier := {a | ∃ z z' : v.V, W.IntegralMatrixHypotheses y a z ∧ W.IntegralMatrixHypotheses y' a z' ∧ residue v.V z = residue v.V z'}
  one_mem' := ⟨1, 1, valuation_degree_bound_aux m, valuation_degree_bound_aux m', rfl⟩
  zero_mem' := ⟨0, 0, finite_place_approximation m, finite_place_approximation m', rfl⟩
  neg_mem' := fun ⟨z, z', a, b, c⟩ => ⟨-z, -z', a.exi_106, b.exi_106, by rw [map_neg, map_neg, c]⟩
  mul_mem' := fun ⟨z, z', a, b, c⟩ ⟨w, w', a', b', c'⟩ => ⟨z * w, z' * w', a.mul a', b.mul b', by rw [map_mul, map_mul, c, c']⟩
  add_mem' := fun ⟨z, z', a, b, c⟩ ⟨w, w', a', b', c'⟩ => ⟨z + w, z' + w', a.add a', b.add b', by rw [map_add, map_add, c, c']⟩
theorem cartier_operator_inverse {F : Type} [Field F] {U : Subring F} {x : F} (i : IsIntegral U x) (m : x⁻¹ ∈ U) : x ∈ U := by
  rcases eq_or_ne x 0 with rfl | x0
  · exact zero_mem _
  obtain ⟨f, local_congruence_of_intertwining, z⟩ := i
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, local_congruence_of_intertwining.coeff_natDegree, map_one, one_mul, add_eq_zero_iff_neg_eq] at z
  refine (congrArg (· ∈ U) (mul_right_cancel₀ (pow_ne_zero f.natDegree x0) ?_)).mpr (neg_mem (sum_mem (t := Finset.range f.natDegree)
    fun i _ => mul_mem (f.coeff i).2 (pow_mem m (f.natDegree - (i + 1)))))
  rw [neg_mul, Finset.sum_mul]
  refine (congrArg (x * ·) z.symm).trans ?_
  beta_reduce
  rw [mul_neg, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i a => ?_)
  rw [inv_pow, pow_sub₀ _ x0 (Finset.mem_range.1 a), mul_inv, inv_inv, mul_assoc, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ x0),
    one_mul, pow_succ', mul_left_comm]
  rfl
variable (A : W.LocalArithmeticCompatibility H N) {m : y ∈ D.X} {m' : y' ∈ D.X}
include A
theorem inv_mem_rational_points (h : a ∈ rational_matrix_point_condition W v m m') (n : a ≠ 0) (i : a⁻¹ ∈ W.NormalizedMultiplicativeWeight y v.V.toSubring) : a⁻¹ ∈ rational_matrix_point_condition W v m m' := by
  obtain ⟨z, z', e, e', c⟩ := h
  obtain ⟨w, u, f⟩ := (mem_normalized_weight_iff m).1 i
  have o : z * ⟨w, u⟩ = 1 := Subtype.ext ((e.mul f).lift_unique_of_jacobian ((mul_inv_cancel₀ n).symm ▸ valuation_degree_bound_aux m))
  have r := (residue_ne_zero_iff_isUnit z).2 (.of_mul_eq_one _ o)
  obtain ⟨w', o'⟩ := ((residue_ne_zero_iff_isUnit z').1 (c ▸ r)).exists_right_inv
  have o₁ : (z' : ℂ) * w' = 1 := congrArg Subtype.val o'
  exact ⟨⟨w, u⟩, w', f, eq_inv_of_mul_eq_one_right o₁ ▸ A.exi_104 e' (left_ne_zero_of_mul_eq_one o₁),
    mul_left_cancel₀ r (by rw [← map_mul, o, c, ← map_mul, o'])⟩
theorem specialization_le_matrix_condition : algebraic_relation_of_cofinite_specializations W.F v.V.toSubring ≤ rational_matrix_point_condition W v m m' := weighted_sum_bound_1 fun c u => ⟨⟨_, u⟩, ⟨_, u⟩, A.eval_rational_period_map m c, A.eval_rational_period_map m' c, rfl⟩
theorem lower_bound_of_germ (V : W.GoodReductionPrime N v) {j S} (L : W.EtaleChartExtension v.V M j S) {ε : S →+* v.V} (t : W.WittCoordinateLift y (valuation_nat_eq_one_of_comap_eq v ε)) (h : GermExpressionBound v C M 0 y y') :
    S ≤ rational_matrix_point_condition W v m m' := by
  obtain ⟨i, c, c', q⟩ := h
  obtain ⟨lv, sl, h, h1, h0, h2, h3⟩ := L.exists_finite_valuation_neighborhood
  have c₀ := A.exi_103 (ε := ε.comp (Subring.inclusion L.le)) (t.exists_residue_specialization L.le)
  have sum_imaginary_smul_eq := ((A.reg y m i).1 c.2.1).1
  have k : W.B v.V.toSubring M i ≤ rational_matrix_point_condition W v m m' := fun b u => by
    obtain ⟨g, g1, g2⟩ := V.norm_correction_le_tenth M i lv b u
    refine ⟨⟨_, g1.1 y c⟩, ⟨_, g1.1 y' c'⟩, g2 y m c.2.1, g2 y' m' c'.2.1, frame_reciprocal_identity.2 (q g (by simpa using g1) fun γ w x n z => ?_)⟩
    have e := A.integral_hypotheses_action w.1 u.1 (g2 x n z)
    have f := (((A.val 1 _ (exists_intertwining_congruence_element w.1) i i).2 x n).2 z).1
    rw [A.zeta_eq_one_value_of_level_three (generated_le_of_subset lv.2 w.1), div_self sum_imaginary_smul_eq, matrix_action_eq_arithmetic_action] at f
    exact (g2 _ e.1 fun o => by simpa [o] using f.lift_unique_of_jacobian (valuation_degree_bound_aux n)).lift_unique_of_jacobian e
  have fb := A.integral_piece_le_bounded_piece lv.2 (coordinate_mem_chart (O := v.V.toSubring) (i := i) (W.i j))
  have pair_eq_code_of_equality : W.f i (W.i j) ≠ 0 := div_ne_zero (A.ne_zero_of_order_eq_one j) sum_imaginary_smul_eq
  have k₀ : W.B v.V.toSubring M (W.i j) ≤ rational_matrix_point_condition W v m m' := fun b u => localize_at_element_le fb pair_eq_code_of_equality k (inv_mem_rational_points A (k fb) pair_eq_code_of_equality ((mem_normalized_weight_iff m).2
    ⟨_, c₀.2.2.1 i, (congrArg (W.IntegralMatrixHypotheses y · _) (inv_div (W.ζ 1 (W.i j)) (W.ζ 1 i))).mpr (A.integral_matrix_of_theta_ratio m c₀.2.1 i)⟩)) ((homogeneous_relations_change_basis u.2 i).imp fun n w => ⟨mul_mem (pow_mem fb.1 n) u.1, w⟩)
  have hb : h ∈ W.B v.V.toSubring M (W.i j) := ⟨h1, (h3 1 (one_mem _)).elim fun n w => .of_pow n.succ_pos (mul_one (h ^ (n + 1)) ▸ w :)⟩
  have eigenvalue_valuation_eq_of_integral_left_mul : rational_matrix_point_condition W v m m' ≤ W.NormalizedMultiplicativeWeight y v.V.toSubring := fun _ ⟨z, _, e, _⟩ => (mem_normalized_weight_iff m).2 ⟨_, z.2, e⟩
  exact fun b u => localize_at_element_le hb h0 k₀ (inv_mem_rational_points A (k₀ hb) h0 (cartier_operator_inverse (is_integral_of_subalgebra_inclusion (sup_le (fun x w => (mem_normalized_weight_iff m).2 ⟨_, (ε ⟨x, w⟩).2, t ⟨x, w⟩⟩)
    ((specialization_le_matrix_condition A).trans eigenvalue_valuation_eq_of_integral_left_mul)) h2) ((inv_inv h).symm ▸ eigenvalue_valuation_eq_of_integral_left_mul (k₀ hb)))) ((h3 b u).elim fun n w => ⟨_, mul_mem (pow_mem h1 _) (sl u), w⟩)
theorem lie_chart_closed_under_commutator (V : W.GoodReductionPrime N v) {j S} (L : W.EtaleChartExtension v.V M j S) (c : M.Coprime p) (h : S ≤ rational_matrix_point_condition W v m m') : GermExpressionBound v C M 0 y y' := by
  have k := sup_le (L.le.trans h) (L.full.trans (sup_le h (specialization_le_matrix_condition A)))
  choose z z' e e' q using k
  obtain ⟨ε, t⟩ := exists_valuation_ring_lift v fun x w => ⟨_, (z w).2, e w⟩
  obtain ⟨ε', t'⟩ := exists_valuation_ring_lift v fun x w => ⟨_, (z' w).2, e' w⟩
  refine ⟨_, A.exi_103 (ε := ε.comp (Subring.inclusion le_sup_left)) (t.exists_residue_specialization _), A.exi_103 (ε := ε'.comp (Subring.inclusion le_sup_left)) (t'.exists_residue_specialization _),
    fun f u _ => ?_⟩
  obtain ⟨n, a, b, w⟩ := V.norm_bound_high_imaginary M j f L.exists_finite_valuation_neighborhood.1 c (by simpa using u)
  have := frame_reciprocal_identity.1 (show residue v.V (∑ i, a i * ε (b i)) = residue v.V (∑ i, a i * ε' (b i)) by
    simp only [map_sum, map_mul, fun x => show ε x = z x.2 from Subtype.ext ((t x).lift_unique_of_jacobian (e x.2)),
      fun x => show ε' x = z' x.2 from Subtype.ext ((t' x).lift_unique_of_jacobian (e' x.2)), q])
  rw [w y _ t, w y' _ t']
  simpa using this
omit A

theorem is_adic_complete_of_cauchy_limits (de : coordinate_ratio_analyticity_and_matrix_ode) (specialize_integer_variables : specialization_differential_valuation) (cl : modular_matrix_condition_9) (he : differential_valuation_condition_2) (pt : ThetaDivisionTower) (co : cocharacter_continuation_condition) : valuation_height_condition_6 := by
  intro D C s K W l H N A p _ v V M R _ δ R' _ ι c
  obtain ⟨-, _, -, exists_unique_adic_variable_lift, ex, has_deriv_at_linear_exp_action, un⟩ := (cl p _ _ _ Fact.out δ.transfer_invariant_valuation_predicate).2 _ ι c
  obtain ⟨d, a₀, b⟩ := exists_valuation_adapted_coordinates δ de co A
  choose d' hd using fun i => has_deriv_at_linear_exp_action (d i)
  have dt : ∀ i j, d' i (ι (δ.φ ((W.P δ.j).t j))) = if i = j then 1 else 0 := fun i j =>
    (hd i _).trans ((congrArg ι (b.du.1 i j)).trans (by simp [apply_ite ι]))
  have cn := fun i => (b.cn ι (d' i) (ι ∘ a₀ i)).2 (by simp only [dt]; simp)
  obtain ⟨-, shifted_commutator_sandwich_eq_zero, mul_106⟩ := co s _ _ _ _ (A.exists_unique_adic_variable_lift δ.j).2.1 (period_isogeny_map_1 (ι.comp δ.φ) (A.exists_unique_adic_variable_lift δ.j).2.2.1) _ (integral_extension_map_1 ι δ.iso.1)
  have projection_eq_of_bracket_eq_zero := fun ε => (pt D C s K W l H N A δ.j).2.2 v.V M δ.S ε δ.mul_mem_both
  have hs := c.2.1.toIsHausdorff
  refine ⟨⟨R', c.2.1, c.1, _, exists_unique_adic_variable_lift, d', dt, _, fun i j => congrFun (shifted_commutator_sandwich_eq_zero _ _ _ _ (cn i) (cn j) fun r => sub_eq_zero.1 (DFunLike.congr_fun
      (un R' (((d' i).toLinearMap ∘ₗ (d' j).toLinearMap - (d' j).toLinearMap ∘ₗ (d' i).toLinearMap).toAddMonoidHom) hs fun r => by
        simp [hd, b.du.2 i j]) r)), mul_106 d' _ cn
      ((congrArg (fun m : transform_compatible s.m R' => IsUnit m.det) (Matrix.ext dt : (of fun i j => d' i (ι (δ.φ ((W.P δ.j).t j)))) = 1)).mpr (by simp)),
    fun x y E => δ.EtaleSolution (x.comp ι) y ∧ E = δ.g.map (valuation_nat_eq_one_of_comap_eq v (x.comp ι)) * W.E δ.j y, fun x x' y E ⟨t, _⟩ e => ?_, ?_, ?_⟩,
    .refl _, c, fun i => ⟨rfl, cn i⟩, fun _ _ _ => Iff.rfl⟩
  · haveI := (valuation_nat_eq_one_of_comap_eq v x).charZero
    haveI : CharZero W.F := algebraRat.charZero _
    refine ((projection_eq_of_bracket_eq_zero _).1 fun r z u => (congrArg Subtype.val (e _ fun i => uniform_matrix_estimate_of_arithmetic _ ?_)).trans ((t r).lift_unique_of_jacobian (u ▸ A.eval_rational_period_map t.pow_mul_mem_of_span_mul_le z))).imp
      fun y' t' => ⟨_, t', rfl⟩
    exact ((isAlgebraic_algHom_iff δ.S.subtype.toIntAlgHom δ.S.subtype_injective).1 (u ▸ (((IsFractionRing.isAlgebraic_iff ℤ ℚ _).2
      (Algebra.IsAlgebraic.isAlgebraic z)).algHom (algebraMap Alg_100 W.F).toIntAlgHom) :)).algHom (ι.comp δ.lam).toIntAlgHom
  · rintro x y _ ⟨t, rfl⟩
    obtain ⟨-, f1, f2⟩ := A.fr δ.j y ((valuation_nat_eq_one_of_comap_eq v (x.comp ι)).comp δ.φ) fun r => t ⟨r, δ.mul_mem_both.le r.2⟩
    refine ⟨⟨_, A.exi_103 (ε := (x.comp ι).comp δ.φ) (t.exists_residue_specialization δ.mul_mem_both.le)⟩, (f1 _ (ordered_family_iso_map (valuation_nat_eq_one_of_comap_eq v (x.comp ι)) δ.iso)).1, fun y' E' => ⟨fun ⟨t', e⟩ =>
      (((projection_eq_of_bracket_eq_zero _).2 y y' t).1 t').imp fun γ u => ⟨u.1, u.2, by rw [e, u.2, Matrix.mul_assoc, f2 γ (generated_le_of_subset δ.mul_mem_both.exists_finite_valuation_neighborhood.1.2 u.1)]⟩,
      fun ⟨γ, u, e, e'⟩ => ⟨((projection_eq_of_bracket_eq_zero _).2 y y' t).2 ⟨γ, u, e⟩, ?_⟩⟩⟩
    rw [← f2 γ (generated_le_of_subset δ.mul_mem_both.exists_finite_valuation_neighborhood.1.2 u), ← e, ← Matrix.mul_assoc] at e'
    have := congrArg (· * γ⁻¹.1.map (Int.cast : ℤ → ℂ)) e'
    simpa only [Matrix.mul_assoc, show γ.1.map (Int.cast : ℤ → ℂ) * γ⁻¹.1.map Int.cast = 1 from (L.lift_mul_inv_and_inv_mul γ).1, Matrix.mul_one]
      using this
  · rintro x y _ ⟨t, -⟩ y'
    refine ⟨fun h => ?_, fun ⟨x', ⟨⟨_, t', _⟩, q⟩, _⟩ => lie_chart_closed_under_commutator A (m := t.pow_mul_mem_of_span_mul_le) (m' := t'.pow_mul_mem_of_span_mul_le) V δ.mul_mem_both δ.eventually_distance_bound_of_rationality fun r u =>
      ⟨_, _, t ⟨r, u⟩, t' ⟨r, u⟩, frame_reciprocal_identity.2 (q _)⟩⟩
    choose z z' e e' q using lower_bound_of_germ A (m := t.pow_mul_mem_of_span_mul_le) (m' := h.choose_spec.2.1.1) V δ.mul_mem_both (ε := (x.comp ι).comp δ.lam) t h
    obtain ⟨ε, t'⟩ := exists_valuation_ring_lift v fun x w => ⟨_, (z' w).2, e' w⟩
    obtain ⟨x₀, ⟨rfl, r⟩, u⟩ := (he _ _ _ (ModularDivisibilityData.exists_unique_adic_variable_lift specialize_integer_variables A δ).2.1).1 v.V ε ((residue v.V).comp (x.comp ι)) (RingHom.ext fun r =>
      (congrArg _ (Subtype.ext ((t r).lift_unique_of_jacobian (e r.2)))).trans ((q r.2).trans (congrArg _ (Subtype.ext ((e' r.2).lift_unique_of_jacobian (t' r))))))
    obtain ⟨x', rfl, u'⟩ := ex _ x₀ V.pr.2.2.1
    refine ⟨x', ⟨⟨_, t', rfl⟩, fun f => frame_reciprocal_identity.1 ?_⟩, fun x'' ⟨⟨_, t'', _⟩, q⟩ => u' _ (u _ ⟨RingHom.ext fun r =>
      Subtype.ext ((t'' r).lift_unique_of_jacobian (t' r)), RingHom.ext fun r => (frame_reciprocal_identity.2 (q _)).symm⟩)⟩
    obtain ⟨f₀, w, o⟩ := c.2.2.1 f
    rw [eq_add_of_sub_eq o]
    simp only [map_add, map_mul, map_natCast x, map_natCast x', prime_cast_residue_eq_zero, zero_mul]
    exact congrArg _ (DFunLike.congr_fun r f₀).symm

end finite_scale_index.extended_lie_algebra.differential_field_condition_11
