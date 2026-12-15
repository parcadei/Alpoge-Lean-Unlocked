import P.PrimeTransformCondition_M19091
import P.WeightedIrreducibilityBounds_M35247
import P.AnalyticAtOfLocalCondition_M64508
import P.ContDiffAndPolynomialOfLinearGenerator_M90223
import P.DifferentialGeneratingSystem_M06210

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.number_field_polynomial_bound
open finite_scale_index NumberFieldPolynomials_5 Matrix
variable {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} {D : IsHypersurfacePresentation} {R R' a b i j : ℕ}
theorem iterate_mono_3 (g : GradedFractionGenerators F) (i x : ℕ) : A (9 * i) x ≤ F^[i] x := by
  induction i with
  | zero => exact le_rfl
  | succ i h => rw [Function.iterate_succ_apply', mul_add, add_comm, ← iterate_bound_add]; exact (g.le _).trans (g.mono h)
theorem st' (g : GradedFractionGenerators F) (i k : ℕ) (h : a ≤ A j (F^[i] R)) (l : j + 9 * i ≤ 9 * k := by decide) : a ≤ F^[k] R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show i ≤ k by omega)
  exact h.trans ((level_bound_mono (by omega)).trans ((iterate_mono_3 g m _).trans_eq (Function.iterate_add_apply F m i R).symm))
theorem dependent_mono_1 {K : Type} [CommRing K] {z : K} (h : is_dependent_over_set a z) (l : a ≤ b) : is_dependent_over_set b z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (by exact_mod_cast l), h.2.2.2⟩
theorem height_growth_bounds_mono_1 (h : HeightGrowthBounds D a) (l : a ≤ b) : HeightGrowthBounds D b :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j => dependent_mono_1 (h.2.2 j) l⟩
theorem polynomial_expression_estimate (h : HeightGrowthBounds D R) : NumberFieldPolynomials_5.PolynomialExpressionBound D R := ⟨h.2.1.1, fun i k m => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h.2.1.2 i k m))⟩
theorem eventually_ring_hom_theta (g : GradedFractionGenerators F) (nm : ExplicitInequalities_1 F S) {y} (sd : HeightGrowthBounds D R) (cm : AdjointGeneratingTriple.FilteredCoefficientConditions D R y) : AdjointGeneratingTriple.EventuallyRingHom (A 5 (F R)) ((S.C D).θ 3 y) := by
  have definable_vector_combination : ContainsSpecialLinear_1 (F R) := sd.1.trans ((polynomial_sum_range_bound le_rfl).trans (g.le R))
  have lv : Ari_100 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) sd.1⟩
  have add_le_mul_add_div := (nm.nm D 3 R sd lv).r
  have h := nm.transfer_invariant_valuation_predicate D D 0 y 3 3 R sd sd lv lv (fun _ _ => ⟨Polynomial.X, Polynomial.X_ne_zero, by simpa using le_trans (by decide) sd.1,
    fun i => by
      have : (1 : ℤ) ≤ R := by exact_mod_cast le_trans (by decide) sd.1
      rw [Polynomial.coeff_X]; split_ifs <;> simp [this], by simp⟩) cm.2 ⟨fun x => by simp, ⟨by simp [exists_positive_trace_ratio], cm.1.2⟩, fun x _ => by
        simpa [exists_positive_trace_ratio] using cm.1.1⟩
  have c0 : smooth_transition_chain_rule ℂ Unit = 0 := Fintype.card_empty
  have c1 : smooth_transition_chain_rule ℂ ((Fin ((S.C D).r 3) → ℂ) × (Fin ((S.C D).r 3) → ℂ)) ≤ A 1 (F R) :=
    (show Fintype.card ((Fin _ × Unit) ⊕ (Fin _ × Unit)) = _ by simp).trans_le (NumberFieldPolynomials_5.ad (j := 0) definable_vector_combination add_le_mul_add_div add_le_mul_add_div)
  have c2 : smooth_transition_chain_rule ℂ (Unit × (Fin ((S.C D).r 3) → ℂ) × (Fin ((S.C D).r 3) → ℂ)) ≤ A 1 (F R) :=
    (show Fintype.card (Empty ⊕ (Fin _ × Unit) ⊕ (Fin _ × Unit)) = _ by simp).trans_le (NumberFieldPolynomials_5.ad (j := 0) definable_vector_combination add_le_mul_add_div add_le_mul_add_div)
  have d := (K.box_parametrization_principle.cont_diff_and_polynomial_of_linear_generators ℂ _ _ _ (exi_138 (j := 1) definable_vector_combination) c2 c1).2.2.2.2.2.2 period_point_functional _ _ (K.box_parametrization_principle.cont_diff_and_polynomial_of_linear_generators ℂ _ _ _ (exi_138 (j := 1) definable_vector_combination) (c0.trans_le (Nat.zero_le _)) c1).2.2.1
    (fun w a w' a' e => h w a w' a' fun P Q p q => e P Q ⟨polynomial_sum_range_bound p.1, fun m => exists_uniform_power_bound_1 (p.2 m) (polynomial_sum_range_bound le_rfl)⟩ ⟨polynomial_sum_range_bound q.1, fun m => exists_uniform_power_bound_1 (q.2 m) (polynomial_sum_range_bound le_rfl)⟩)
  obtain ⟨b, ⟨x, -, s, s', -, s0, e⟩, definable_coordinate_bounds⟩ := (K.box_parametrization_principle.polynomial_methods_valuation_extension_principle _ _ _ (exi_138 (j := 1) (exi_138 (j := 1) definable_vector_combination)) (c0.trans_le (Nat.zero_le _)) (polynomial_sum_range_bound c1) _ d () ()
    (_, _) ⟨D.y₀, mem_connectedComponentIn D.mem, 1, 1, one_ne_zero, one_ne_zero, rfl⟩).1
  have a := K.box_parametrization_principle.weighted_vanishing_transfer.1 _ _ _ (exi_138 (j := 2) (exi_138 (j := 1) (exi_138 (j := 1) definable_vector_combination))) (c0.trans_le (Nat.zero_le _)) (polynomial_sum_range_bound (polynomial_sum_range_bound c1)) () b (fun j => j.elim) definable_coordinate_bounds
  subst e
  refine ⟨((S.C D).base 3 three_pos dvd_rfl).1.model.ne y cm.1.1, s', s0, fun i => ?_⟩
  have := a (.inr (i, ()))
  simp only [exists_positive_trace_ratio, iterate_bound_add, Matrix.map_zero _ Rat.cast_zero, zero_mulVec, zero_add] at this
  exact this
theorem factorial_mul_bounded_algebraic_integer (definable_vector_combination : ContainsSpecialLinear_1 b) {z : ℂ} (h : is_dependent_over_set b z) : W.BoundedAlgebraicInteger (A 2 b : ℕ) (b.factorial * z) := ⟨(K.box_parametrization_principle.arithmetic_valuation_condition_holds b z h).2.2.2.2.1, fun σ => by
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (K.box_parametrization_principle.arithmetic_valuation_condition_holds b _ ((K.box_parametrization_principle.arithmetic_valuation_condition_holds b z h).2.2.2.1 σ)).1 (Nat.cast_nonneg _)).trans
    (le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  exact_mod_cast exists_bounded_conjugate_cocharacter definable_vector_combination (trace_mul_nilpotent_eq_zero (j := 0) definable_vector_combination le_rfl) (NumberFieldPolynomials_5.ad (j := 0) (b := 1) definable_vector_combination le_rfl (algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)))⟩
theorem bounded_family_of_germ_expression (g : GradedFractionGenerators F) (nm : ExplicitInequalities_1 F S) (sp : AdjointGeneratingTriple.theta_number_field_differential_condition F) {y} (sd : HeightGrowthBounds D R) (h : W.GermExpressionBound D R y) :
    W.bounded_complex_family (A 7 (F^[2] R) : ℕ) ((S.C D).θ 3 y) := by
  obtain ⟨γ, m, c⟩ := (sp D R y sd h).1
  have l := J.id_le_prime_power_window g R
  obtain ⟨-, s, s0, p⟩ := eventually_ring_hom_theta g nm (height_growth_bounds_mono_1 sd l) c
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨r, tendsto_inv_pow_at_top_zero, e⟩ := (b.sep y h.1.1 _ c.1.1).2 ⟨γ, m, rfl⟩
  refine ⟨b.model.ne y h.1.1, _ * (s * r), mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (A 5 (F (F R))))) (mul_ne_zero s0 tendsto_inv_pow_at_top_zero), fun i => ?_⟩
  have := factorial_mul_bounded_algebraic_integer (exi_138 ((sd.1.trans l).trans (J.id_le_prime_power_window g _))) (p i)
  rwa [e, Pi.smul_apply, smul_eq_mul, ← mul_assoc s, ← mul_assoc, iterate_bound_add] at this
theorem graded_fraction_relation_of_inequalities (g : GradedFractionGenerators F) (nm : ExplicitInequalities_1 F S) (cm : multivariate_polynomial_condition_29.complex_matrix_function_condition F) : ArithmeticLinearRelations.prime_matrix_transform S (mem_succ_of_bounded_iteration F) := fun D R b sd lb => by
  obtain ⟨y, m, c⟩ := cm D R _ sd le_rfl
  have l := J.id_le_prime_power_window g R
  have l' := J.id_le_prime_power_window g (F R)
  have definable_vector_combination : ContainsSpecialLinear_1 (A 5 (F (F R))) := exi_138 ((sd.1.trans l).trans l')
  obtain ⟨-, s, s0, p⟩ := eventually_ring_hom_theta g nm (height_growth_bounds_mono_1 sd l) ⟨⟨m.1, c.2⟩, c.1⟩
  have a : ∀ z ∈ insert ((S.C D).ζ 3) (Set.range fun i => s * (S.C D).θ 3 y i), is_dependent_over_set (A 5 (F (F R))) z :=
    Set.forall_mem_insert.2 ⟨dependent_mono_1 (nm.nm D 3 R sd ⟨three_pos, dvd_rfl, le_trans (by decide) sd.1⟩).ζ (polynomial_sum_range_bound l'), Set.forall_mem_range.2 p⟩
  obtain ⟨-, -, ζ, -, i, e, -, f⟩ := K.box_parametrization_principle.exists_bounded_conjugate_fields _ _ definable_vector_combination a
  have fd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (insert ((S.C D).ζ 3) (Set.range fun i => s * (S.C D).θ 3 y i))) :=
    e ▸ IntermediateField.adjoin.finiteDimensional i.tower_top
  have u := fun i => IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem ((S.C D).ζ 3)
    (Set.mem_range_self (f := fun i => s * (S.C D).θ 3 y i) i))
  refine ⟨y, _, ⟨m.1, fd, IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _), fun i j => mul_div_mul_left _ _ s0 ▸ div_mem (u i) (u j)⟩,
    ⟨b.cast_nonneg, _ * s, mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (A 5 (F (F R))))) s0, fun i => ?_⟩,
    (st' g 2 99 ((@f ⟨⟩).1.trans_eq iterate_bound_add)).trans lb⟩
  rw [mul_assoc]
  exact ⟨mul_mem (natCast_mem _ _) (u i), (factorial_mul_bounded_algebraic_integer definable_vector_combination (p i)).1, fun σ => ((factorial_mul_bounded_algebraic_integer definable_vector_combination (p i)).2 σ).trans
    (Real.exp_le_exp.2 (Nat.cast_le.2 ((st' g 2 99 iterate_bound_add.le).trans lb)))⟩
end PolynomialMethods.number_field_polynomial_bound
