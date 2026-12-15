import P.ExistsIntermediateFieldWithIndepGenera_M94854
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.PrimeIntegralCondition_M23623
import P.SiegelGeneratorStepCondition_M73960
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation
section
variable {n l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {Λ : growth_subalgebra.IntegralLieBracketBasis l}
end
section
variable {p n : ℕ} (e : Loc p)
variable {e} {g g' : transform_compatible n e.K}
end
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p} {P : WittCoordinateLift e}
omit [Fact p.Prime] in
theorem number_field_bound_of_reduction (grp : integral_prime_condition) (red : prime_integral_condition) (integral_prime_property_1 : prime_integrality_condition) (integral_prime_of_group_and_rationality : level_correspondence_transport_by_sigma_pow) (exists_generators_and_derivations : exists_compatible_level_operators) : siegel_generator_step_condition := fun D C g complexity_select_option => by
  obtain ⟨c1, -, grp⟩ := grp D C g complexity_select_option
  obtain ⟨c2, -, red⟩ := red D C g complexity_select_option
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, integral_prime_property_1⟩ := integral_prime_property_1 D C g complexity_select_option
  obtain ⟨integer_ring_criterion_of_saturation, -, integral_prime_of_group_and_rationality⟩ := integral_prime_of_group_and_rationality D C g complexity_select_option
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + g.s.N * g.s.N + 2, by omega, fun p _ e eg hc P b γ ⟨_, ⟨h, hW, hu, _, m0⟩, _, h_loc_13039, exists_alg_equiv_of_fixed_values, _⟩ => ?_⟩
  have gi := ((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2
  obtain ⟨r1, r2, add_le_mul_add_div⟩ := red p e eg (by omega)
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := integral_prime_property_1 p e eg (by omega)
  replace integral_prime_of_group_and_rationality := integral_prime_of_group_and_rationality p e eg (by omega) 1
  subst eg
  rw [pow_one, pow_one] at integral_prime_of_group_and_rationality
  have σ := e.hH.1
  have exists_uniform_adjoint_residual_bound : ∀ a ∈ e.eventual_transform_set, a * a⁻¹ = 1 := fun a h => mul_nonsing_inv a ((isUnit_iff_isUnit_det _).1 (gi a h).1)
  have ex : ∀ η ∈ e.eventual_transform_set, CompatibleValuationFamily (P.exists_congruent_factor η) P → ∃! j, j ∈ growth_subalgebra.G e.H ⊤ ⊤ ∧ rational_matrix_point_condition (P.exists_congruent_factor η) (P.exists_fraction_of_adjoin_eq j) := fun η a r =>
    let ⟨_, m, _⟩ := (power_growth_estimate_of_le_pow _ _ _ m0).2.2.1 η a
    ((power_growth_estimate_of_le_pow _ _ _ m).2.2.2.2.1 _ _ _ m0).2 r
  have mu : ∀ {η j η' j'}, RationalBoxApproximation P η j → RationalBoxApproximation P η' j' → RationalBoxApproximation P (η * η') (j * j') := fun a a' => ⟨(gi _ a.1).2.2 _ a'.1,
    mul_mem a.2.1 a'.2.1, witt_lift_action_mul (P := P) _ _ ▸ fraction_action_mul (P := P) _ _ ▸
      (n1 _ _ ((n1 _ _ a.2.2).2.2.1 _ a'.1)).2.1 _ (.inl ((n1 _ _ a'.2.2).2.2.2.1 _))⟩
  have un : ∀ {η j j'}, RationalBoxApproximation P η j → RationalBoxApproximation P η j' → j = j' := fun a a' => (ex _ a.1 (a.2.2.1.valuation_comparison_of_linear_forms P.E)).unique a.2 a'.2
  refine ⟨?_, fun η j s => ⟨fun η' j' s' => ⟨mu s s', fun k => un s (k ▸ s'), fun k => ?_⟩, fun k => ?_⟩,
    fun η a r => (ex η a ((r2 _ _).2 r).1).exists.imp fun _ h => ⟨a, h⟩⟩
  · obtain ⟨_, _, _, _, -, a, -, y', u, u', E, m, l, q⟩ := exists_alg_equiv_of_fixed_values
    exact ⟨h_loc_13039.1, y', u, u', E, m, l, ((r2 _ _).2 (((r2 _ _).2 (r1 _ a.2.1).1).2.1 _ (.inr ((r2 _ _).1 q)))).1⟩
  · subst k
    have h1 := (n1 _ _ ((n1 _ _ s.2.2).2.1 _ (.inl (n1 _ _ s'.2.2).1))).2.2.1 _ (gi _ s'.1).2.1
    rw [witt_lift_action_mul, witt_lift_action_mul, exists_uniform_adjoint_residual_bound _ s'.1, witt_lift_one_apply] at h1
    obtain ⟨-, c, x, a, -⟩ := m0
    have u : IsUnit (h.map e.K.subtype) := hu.map e.K.subtype.mapMatrix
    have m := (gi _ s.1).2.2 _ (gi _ s'.1).2.1
    obtain ⟨c', x', h', a'⟩ := (add_le_mul_add_div _ _ _ _ a).1 _ m
    obtain ⟨k, -, shifted_commutator_sandwich_eq_zero, mul_106⟩ := (add_le_mul_add_div _ _ _ _ a).2.2.2.2 _ m _ _ _ a'
    have u' : IsUnit h' := isUnit_of_mul_isUnit_left (mul_106 ▸ u)
    obtain ⟨_, -, α, -, -, e1, e2⟩ := (n1 _ _ h1).2.2.2.2 _ _ _ _ _ _ a' a u' (by
      rwa [mul_106, ← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u'), Matrix.one_mul])
    rw [a.local_bound_matrix_image (exists_generators_and_derivations D _ complexity_select_option e.exi_138).1 u e2, endpoint_order_one, Matrix.one_mul, show (P.exists_congruent_factor _).a = P.a * _ from rfl, ‹P.a = 1›,
      Matrix.one_mul] at e1
    rw [← Matrix.one_mul η', e1, Matrix.mul_assoc, mul_eq_one_comm.1 (exists_uniform_adjoint_residual_bound _ s'.1), Matrix.mul_one]
  · have hγ := mem_integral_set_of_level_three (e := e) h_loc_13039
    obtain ⟨h', m, k₁, b₁, rfl⟩ := (power_growth_estimate_of_le_pow _ _ _ m0).2.2.1 η s.1
    obtain ⟨e1, k₂, b₂, e2⟩ := ((power_growth_estimate_of_le_pow _ _ _ m).2.2.2.2.1 _ _ _ ((power_growth_estimate_of_le_pow _ _ _ m0).2.2.2.1 j s.2.1)).1 s.2.2
    have valuation_eval_hom_1 : j ∈ growth_subalgebra.G e.H ⊤ e.W.toSubring := by
      rw [← Matrix.mul_one j, ← (inv_mem_and_mul_inv σ hW).2.1, ← Matrix.mul_assoc, e2]
      exact mul_mem (mul_mem (mul_mem hW b₁) b₂) (inv_mem_and_mul_inv σ hW).1
    have h_loc_6749 : j.map e.σ = j := by
      have h1 := ((((integral_prime_of_group_and_rationality _).2 _ (((integral_prime_of_group_and_rationality P).2 _ exists_alg_equiv_of_fixed_values).2.1 η s.1)).1 _ _ (((integral_prime_of_group_and_rationality P).2 _ exists_alg_equiv_of_fixed_values).2.2.1 j)).2.2 s.2.2)
      have h2 := (n1 _ _ h1).2.2.1 _ (gi _ hγ).2.1
      rw [witt_lift_action_mul, witt_lift_action_mul, ← Matrix.mul_assoc, ← k, Matrix.mul_assoc, exists_uniform_adjoint_residual_bound _ hγ, Matrix.mul_one,
        show ((P.exists_congruent_factor γ).exists_fraction_of_adjoin_eq _).exists_congruent_factor γ⁻¹ = ((P.exists_congruent_factor γ).exists_congruent_factor γ⁻¹).exists_fraction_of_adjoin_eq _ from rfl, witt_lift_action_mul, exists_uniform_adjoint_residual_bound _ hγ, witt_lift_one_apply] at h2
      exact un ⟨s.1, map_mem_growth_subalgebra two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) s.2.1, h2⟩ s
    have exists_uniform_valuation_bound_of_is_algebraic : ∀ m : ℕ, RationalBoxApproximation P (η ^ (m + 1)) (j ^ (m + 1)) := fun m => by
      induction m with
      | zero => rwa [zero_add, pow_one, pow_one]
      | succ m ih => rw [pow_succ, pow_succ j]; exact mu ih s
    have I : ∀ g ∈ growth_subalgebra.G e.H ⊤ e.W.toSubring, e.I g := fun g h => growth_subalgebra.matrix_entry_mem_1 (e.exists_rescaled_parameter_bounds (by omega)) h
    obtain ⟨f, hf⟩ := e.exists_multiple_of_eigenvalue_mem e.s.N
    obtain ⟨i, i', ne, hi⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (p ^ (e.s.N * e.s.N) + 1) => f (j ^ i.1)) (by simp)
    wlog lt : i'.1 < i.1 generalizing i i'
    · exact this i' i ne.symm hi.symm (by have := Fin.val_ne_of_ne ne; omega)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt lt
    have h_loc_8457 : ∀ m : ℕ, (j ^ m).map e.σ = j ^ m := fun m => (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) h_loc_6749)
    have h3 := Loc.S.mul (I _ (inv_mem_and_mul_inv σ (pow_mem valuation_eval_hom_1 i'.1)).1) (hf _ _ ((I j valuation_eval_hom_1).pow _) ((I j valuation_eval_hom_1).pow _) (h_loc_8457 _) (h_loc_8457 _) hi)
    rw [hm, add_assoc, pow_add, Matrix.mul_sub, ← Matrix.mul_assoc, (inv_mem_and_mul_inv σ (pow_mem valuation_eval_hom_1 i'.1)).2.2, Matrix.one_mul] at h3
    refine ⟨valuation_eval_hom_1, h_loc_6749, ?_, m + 1, m.succ_pos, le_trans (show m + 1 ≤ p ^ (e.s.N * e.s.N) by have := i.2; omega) (Nat.pow_le_pow_right (by omega)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ 2))), exists_uniform_valuation_bound_of_is_algebraic m, Commute.pow_left k _, fun a a' => ?_⟩
    · rw [h_loc_6749] at e1
      exact ((congrArg (· * j) e1).trans (by rw [Matrix.mul_assoc, (inv_mem_and_mul_inv σ valuation_eval_hom_1).2.2, Matrix.mul_one])).symm
    · rw [← pow_sub_one_mul a.pos.ne']
      exact Loc.S.mul (h3.i.pow _) h3 a a'
end finite_scale_index.RankedValueSpace
