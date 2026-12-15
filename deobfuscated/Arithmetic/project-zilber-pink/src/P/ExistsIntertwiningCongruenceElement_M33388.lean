import P.ExistsBoundedConjugateFields_M32041
import P.PeriodGrowthBounds_M84981

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.admissible_weight
open finite_scale_index.fib_100 hiding k
open Matrix finite_scale_index.L finite_scale_index.fib_100.int_102 finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.dist_le_of_observable_family_close.T finite_scale_index.IntegralValuations
open finite_scale_index.integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials filtered_action_condition PadicComplexValuation admissible_real_coordinates ScaledLaurentMonomialData GermExpressionBound SublatticeShiftAndTailConditions graded_family_bound_2)
variable {T : CompatibleLevelOperators} {D D' E : IsHypersurfacePresentation} {o : ProjectiveRealization T D} {m m' : T.PadicComplexRealization} {x x' : T.X} {g : T.G} {V : ValuationSubring ℂ} {A A' : Subgroup T.G} {d M p : ℕ}

theorem conjugate_lattice_of_smul_close (a : m.WittCoordinateLift V x) {t : ℂˣ} (u : V.valuation (t.1 - 1) < 1) : m.ConjugatePeriodLattice V A (t • x) x := ⟨a.exists_adjoin_coeffs_of_valuation_cover (period_jacobian_relation V u), a, fun f b => by
  have k : ∀ j : ℕ, V.valuation (t.1 ^ j - 1) < 1 := fun j => by
    induction j with
    | zero => simp
    | succ j i => rw [pow_succ]; exact valuation_mul_sub_one_lt_one_3 V i u
  have e := eval_weight_polynomial f x 1
  rw [one_smul] at e
  rw [← e, ← eval_weight_polynomial, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
  rw [← mul_sub, map_mul, Units.val_one, one_pow]
  exact mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff _).2 (eval_mem_of_generators_mem a.1 (coeff_recursive_weight_mem b j))) zero_le (k j)⟩
theorem congruent_one_of_intertwining (le : A ≤ m.Γ) (a : g ∈ m.Γ) {s s' : ℂˣ} (c : m.ConjugatePeriodLattice V A (s • g • x) (s' • x)) : m.ConjugatePeriodLattice V A (g • s' • x) (s' • x) := by
  rw [show s • g • x = (s * s'⁻¹) • g • s' • x by rw [T.adjoint_commutator_estimate, mul_smul, inv_smul_smul]] at c
  obtain ⟨_, k, u⟩ := (witt_coordinate_lift_iff.1 c.2.1).2
  obtain ⟨i, r⟩ := ultrametric_theta_torsion_criterion k
  have e := c.2.2 _ (m.top_bound_le_subgroup_bound le (m.coordinate_mem_of_irreducible_chart V i))
  rw [eval_chart_coordinate (s * s'⁻¹), eval_smul_action a, ← sub_one_mul, map_mul, u i r, mul_one] at e
  exact ⟨c.2.1.smul a, c.2.1, fun f b => by
    simpa only [sub_sub_sub_cancel_left] using Valuation.map_sub_lt _ (c.2.2 f b) ((conjugate_lattice_of_smul_close (c.2.1.smul a) e).2.2 f b)⟩
theorem conjugate_lattice_smul_1 (i : m.OrderedFamilyIso V m' g) (exists_alg_equiv_of_fixed_values : ∀ a ∈ A, g * a * g⁻¹ ∈ A') (c : m.ConjugatePeriodLattice V A x x') : m'.ConjugatePeriodLattice V A' (g • x) (g • x') :=
  ⟨(i.2 x).2 c.1, (i.2 x').2 c.2.1, fun f b => by
    have := c.2.2 (T.ρ g⁻¹ f) (m.sum_smul_div_pow_mem.2 ⟨fun a r => by
      rw [← rho_mul_apply, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, rho_mul_apply, (m'.sum_smul_div_pow_mem.1 b).1 _ (exists_alg_equiv_of_fixed_values a r)], (m.sum_smul_div_pow_mem.1 ((i.1 _).1 (by
        rw [action_inv_apply]; exact m'.sum_smul_div_pow_mem.2 ⟨fun t r => by simp [Subgroup.mem_bot.1 r], (m'.sum_smul_div_pow_mem.1 b).2⟩))).2⟩)
    rwa [eval_action, eval_action, inv_inv] at this⟩
theorem exists_intertwining_congruence_element {α : InvolutionPreservingRepresentation D'.n D.n ℚ} {γ : matrix_transformation_group D.n} (h : WeightedPullbackData D D' d α) (a : γ ∈ D.norm_kronecker_eq_mul (M * d ^ 2)) :
    ∃ γ' ∈ D'.norm_kronecker_eq_mul M, α * pairing_condition_of_abs_det_le γ.1 = pairing_condition_of_abs_det_le γ'.1 * α := by
  obtain ⟨β, k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_inverse_pullback h
  obtain ⟨A, eA⟩ := cartier_of_prime_power_pullback h
  obtain ⟨B, eB⟩ := cartier_of_prime_power_pullback k
  choose Z int_109 using exists_entry_sub_one_eq_mul a
  have e0 : pairing_condition_of_abs_det_le γ.1 = 1 + ((M : ℚ) * d ^ 2) • pairing_condition_of_abs_det_le (of Z) := Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℚ) (int_109 i j)
    by_cases c : i = j <;> simp [c, one_apply] at this ⊢ <;> linear_combination this
  have e : pairing_condition_of_abs_det_le (1 + (M : ℤ) • (A * (of Z * B))) = α * (pairing_condition_of_abs_det_le γ.1 * β) := by
    rw [determinant_bound_add, rational_matrix_one, rational_matrix_int_smul_1, Int.cast_natCast, coordinate_map_mul_vec, coordinate_map_mul_vec, eA, eB, e0]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, mul_106, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
  obtain ⟨γ', b, c⟩ := exists_witness_of_equiv_pullbacks (M := M) (e ▸ ordered_family_iso_of_weighted_pullback (weighted_pullback_comp (weighted_pullback_comp k (exists_weighted_pullback_2 a).choose_spec).choose_spec h).choose_spec)
    fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl
  exact ⟨γ', b, by rw [c, e, Matrix.mul_assoc, Matrix.mul_assoc, shifted_commutator_sandwich_eq_zero, Matrix.mul_one]⟩
theorem conjugate_mem_of_signed_level {α : InvolutionPreservingRepresentation D'.n D.n ℚ} {β : InvolutionPreservingRepresentation E.n D.n ℚ} {δ : InvolutionPreservingRepresentation E.n D'.n ℚ} (h : β * o.mat g = δ * α) (k : WeightedPullbackData D' E d δ)
    (l : Sig_100 o α (M * d ^ 2) A) (l' : Sig_100 o β M A') : ∀ a ∈ A, g * a * g⁻¹ ∈ A' := fun a r => by
  obtain ⟨γ, b, e⟩ := (l a).1 r
  obtain ⟨γ', b', e'⟩ := exists_intertwining_congruence_element k b
  refine (l' _).2 ⟨γ', b', ?_⟩
  rw [map_mul, map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc δ, e, ← Matrix.mul_assoc δ, e', Matrix.mul_assoc _ δ,
    ← h, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
theorem valuation_bound_of_derivation_basis_1 (c2 : F.card_common_zeros_le_of_not_dvd) : residue_condition_at_prime := fun _ _ a _ b => analytic_matrix_data.PolynomialMatrixReduction.exists_embedding_transcendental_image c2 a b

theorem valuation_reduction_of_local_conditions : polynomial_valuation_lifting := by
  classical
  intro weighted_projectors_mul_inverse polynomial_continuity_condition_holds_1 affine_lie_morphism_of_torsion_fixed differential_system_pairing sg fr ta bv h2 exists_integral_commutator_expansion blm_100 local_congruence_of_intertwining exists_injective_matrix_extension valuation_int_eq_one_of_not_dvd_1 dl S D D'
  have norm_sq_mul_pow_le_sum_of_squares : ∀ D D' : IsHypersurfacePresentation, eventual_valuation_property fun p V => ∀ h d α y, WeightedPullbackData D D' d α → NaturalScalarFamilyCondition (S.C D) y → admissible_real_coordinates (p := p) ⟨V, h⟩ (S.C D) y →
      admissible_real_coordinates (p := p) ⟨V, h⟩ (S.C D') (trdeg_of_independent_coordinate_polynomials α y) := fun D D' => by
    obtain ⟨Q, q, k⟩ := dl D' (S.C D')
    refine valuation_prime_mono (valuation_property_and (valuation_int_eq_one_of_not_dvd_1 D (S.C D)) (valuation_property_and k (eventually_mem_of_pos D.n q))) fun p V _ _ ⟨a, b, c⟩ h d α y e al it => ?_
    obtain ⟨s, u⟩ := a h y al it
    have projection_eq_of_bracket_eq_zero := Nat.mul_pos three_pos (pow_pos e.1 2)
    refine b h (insert ((S.C D').ζ 3) (s ∪ scale_separation_estimates_1 (S.C D) (3 * d ^ 2) y)) _ (galois_compatibility_prime_tower weighted_projectors_mul_inverse local_congruence_of_intertwining e q (Finset.mem_insert_self _ _)
      (first_factor_comparison (fun a t => by simp [t]) (u Q c)) fun σ w f n _ => ?_)
    obtain ⟨w', n', c'⟩ := exists_galois_compatible_lattice weighted_projectors_mul_inverse projection_eq_of_bracket_eq_zero (Dvd.intro _ rfl) al fun a t => f a (by simp [t])
    exact conjugate_period_lattice_trans (conjugate_period_lattice_of_compatible_1 affine_lie_morphism_of_torsion_fixed n' n projection_eq_of_bracket_eq_zero) c'
  have lv : ∀ {T D D' o α C m}, (∃ d, WeightedPullbackData D D' d α) → Is (T := T) (D := D) (D' := D') o α C 3 m → ∀ {p} (v : PadicComplexValuation p) {N}, PairedRepresentationBounds m v.V p →
      N ∈ filtered_action_condition D'.n p → 3 ∣ N → ∃ A, Sig_100 o α N A ∧ m.Ari_100 A ∧ m.SplitInvariantFrame v.V A ∧ ∀ x x', GermExpressionBound v C N 0 (field_range_le_of_ratios_generate o α x) (field_range_le_of_ratios_generate o α x') ↔
        ∃ s s' : ℂˣ, m.ConjugatePeriodLattice v.V A (s • x) (s' • x') := fun h is p v N g_of_lefschetz_and_symmetric_operators al t =>
    let ⟨A, a, b, c⟩ := (exists_integral_commutator_expansion _ _ _ _ _ _ _ h is).2.2.2.2 N al.1 t
    have e := ta _ _ _ _ g_of_lefschetz_and_symmetric_operators A b (c p g_of_lefschetz_and_symmetric_operators.1 al)
    ⟨A, a, b, e, blm_100 _ _ _ _ _ _ _ h is p v N A g_of_lefschetz_and_symmetric_operators al.1 t a e⟩
  have t1 : eventual_valuation_property fun p V => ∀ h, ∀ M ∈ filtered_action_condition D.n p, SublatticeShiftAndTailConditions (p := p) ⟨V, h⟩ (S.C D) (3 * M) 0 := by
    obtain ⟨T, o, m, is⟩ := tower_1 differential_system_pairing (S.C D)
    obtain ⟨c1, -, curve_point_vanishing_of_fiber_hypotheses, -⟩ := exists_integral_commutator_expansion T D D o 1 _ m (val_151 D) is
    refine valuation_prime_mono (valuation_property_and (sg T m o.can.1) (eventually_mem_of_pos D.n three_pos)) fun p V _ _ ⟨g_of_lefschetz_and_symmetric_operators, a3⟩ h M al y y' sp => ?_
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    obtain ⟨A₀, l₀, -, -, k₀⟩ := lv (val_151 D) is ⟨V, h⟩ g_of_lefschetz_and_symmetric_operators a3 dvd_rfl
    obtain rfl : A₀ = m.Γ := Subgroup.ext fun g => (l₀ g).trans (is.norm_kronecker_eq_mul g).symm
    obtain ⟨A, l, n, exists_unique_adic_variable_lift, k⟩ := lv (val_151 D) is ⟨V, h⟩ g_of_lefschetz_and_symmetric_operators (dependent_mul a3 al) (Dvd.intro _ rfl)
    refine ⟨?_, fun γ a sp => ⟨?_, fun z i _ j => ⟨∑ r, integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le γ.1 - 1) j r * z r, sum_mem fun r _ => mul_mem ?_ (i r), by
      rw [pow_zero, one_mul]; rfl⟩⟩⟩
    · obtain ⟨s, s', c⟩ := (k₀ x x').1 sp
      obtain ⟨g, a, c⟩ := (fr T m V p g_of_lefschetz_and_symmetric_operators A).2 n _ _ c
      obtain ⟨γ, b, e⟩ := (is.norm_kronecker_eq_mul g).1 a
      exact ⟨γ, b, derivation_tower_empty_tail e x ▸ (k _ _).2 ⟨s, s', T.adjoint_commutator_estimate g s x ▸ c⟩⟩
    · obtain ⟨g, e⟩ := curve_point_vanishing_of_fiber_hypotheses _ _ (exists_weighted_pullback_2 a).choose_spec
      have b := (is.norm_kronecker_eq_mul g).2 ⟨γ, a, e⟩
      obtain ⟨s, s', c⟩ := (k (g • x) x).1 ((derivation_tower_empty_tail e x).symm ▸ sp)
      exact signed_level_realization_map l e ((fr T m V p g_of_lefschetz_and_symmetric_operators A).1 n.op n.le exists_unique_adic_variable_lift g b _ (congruent_one_of_intertwining n.le b c))
    · by_cases c : j = r <;> simp [c, one_apply, sub_mem]
  have t2 : eventual_valuation_property fun p V => ∀ h, ∀ y ∈ D.X, D.sd y = 0 → admissible_real_coordinates (p := p) ⟨V, h⟩ (S.C D) y := by
    obtain ⟨Q, q, k⟩ := dl D (S.C D)
    exact valuation_prime_mono (valuation_property_and k (eventually_mem_of_pos D.n q)) fun p V hp _ ⟨a, b⟩ h y i z =>
      let ⟨s, u⟩ := exists_injective_matrix_extension D (S.C D) y p ⟨V, h⟩ (((polynomial_continuity_condition_holds_1 D).2.1 y i).2 z) hp; a h s y (u Q b)
  have matrix_submodule_bound_combined : eventual_valuation_property fun p V => ∀ h d α, WeightedPullbackData D D' d α → (∀ y, admissible_real_coordinates (p := p) ⟨V, h⟩ (S.C D) y → admissible_real_coordinates (p := p) ⟨V, h⟩ (S.C D') (trdeg_of_independent_coordinate_polynomials α y)) ∧
      ∀ M ∈ filtered_action_condition D.n p, d ∈ filtered_action_condition D.n p → ∀ y y', GermExpressionBound (p := p) ⟨V, h⟩ (S.C D) (3 * M * d ^ 2) 0 y y' →
        GermExpressionBound (p := p) ⟨V, h⟩ (S.C D') (3 * M) 0 (trdeg_of_independent_coordinate_polynomials α y) (trdeg_of_independent_coordinate_polynomials α y') := by
    by_cases ex : ∃ α d, WeightedPullbackData D D' d α
    swap
    · exact eventual_valuation_of_forall fun _ _ _ d α k => absurd ⟨α, d, k⟩ ex
    obtain ⟨α₀, h₀⟩ := ex
    let P : Fin 2 → Σ E : IsHypersurfacePresentation, InvolutionPreservingRepresentation E.n D.n ℚ := ![⟨D, 1⟩, ⟨D', α₀⟩]
    obtain ⟨T, o, k⟩ := differential_system_pairing D 2 (fun i => (P i).1) (fun i => S.C _) (fun i => (P i).2) (fun _ => 3) two_pos
      (Fin.forall_fin_two.2 ⟨⟨val_151 D, three_pos, dvd_rfl⟩, h₀, three_pos, dvd_rfl⟩)
    obtain ⟨m, is⟩ : ∃ m, Is o 1 (S.C D) 3 m := k 0
    obtain ⟨m', is'⟩ : ∃ m, Is o α₀ (S.C D') 3 m := k 1
    clear k P
    obtain ⟨c1, c2, -⟩ := exists_integral_commutator_expansion T D D o 1 _ m (val_151 D) is
    obtain ⟨-, h_loc_22604, -⟩ := exists_integral_commutator_expansion T D D' o α₀ _ m' h₀ is'
    refine valuation_prime_mono (valuation_property_and (valuation_property_and (sg T m o.can.1) (sg T m' o.can.1)) (valuation_property_and (valuation_property_and (norm_sq_mul_pow_le_sum_of_squares D D') (norm_sq_mul_pow_le_sum_of_squares D' D)) (eventually_mem_of_pos D.n three_pos)))
      fun p V _ _ ⟨⟨g_of_lefschetz_and_symmetric_operators, valuation_derivation_estimate_1⟩, ⟨f, f'⟩, a3⟩ h d α k => ?_
    obtain ⟨β₀, k₀, -, j₀⟩ := exists_inverse_pullback h₀.choose_spec
    obtain ⟨β, k', j, -⟩ := exists_inverse_pullback k
    obtain ⟨g, e⟩ := (o.inj.2 _).2 (weighted_pullback_comp k k₀)
    have e1 : α₀ * o.mat g = α * (1 : transform_compatible D.n ℚ) := by rw [e, ← Matrix.mul_assoc, j₀, Matrix.one_mul, Matrix.mul_one]
    have e2 : (1 : transform_compatible D.n ℚ) * o.mat g⁻¹ = β * α₀ := by
      rw [← j, ← Matrix.mul_one α, ← e1, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
    have w := (bv T m m' V p g g_of_lefschetz_and_symmetric_operators fun x r a => ((h_loc_22604 _).2.2.2 p ⟨V, h⟩).2 ((coordinate_smul_equivariant e1 x).symm ▸ f h d α _ k ((c2 x).2.1 r)
      (((c2 x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have w' := (bv T m' m V p g⁻¹ valuation_derivation_estimate_1 fun x r a => ((c2 _).2.2.2 p ⟨V, h⟩).2 ((coordinate_smul_equivariant e2 x).symm ▸ f' h d β _ k' ((h_loc_22604 x).2.1 r)
      (((h_loc_22604 x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have q : ∀ x, (∃ s : ℂˣ, m.WittCoordinateLift V (s • x)) ↔ ∃ s : ℂˣ, m'.WittCoordinateLift V (s • g • x) := fun x =>
      ⟨fun ⟨s, a⟩ => let ⟨t, b⟩ := w _ a; ⟨t * s, by rwa [mul_smul, ← T.adjoint_commutator_estimate g s]⟩,
        fun ⟨s, a⟩ => let ⟨t, b⟩ := w' _ a; ⟨t * s, by rwa [T.adjoint_commutator_estimate, inv_smul_smul, ← mul_smul] at b⟩⟩
    refine ⟨fun y it => ?_, fun M al ad y y' sp => ?_⟩
    · obtain ⟨x, rfl, -⟩ := c1 y it.choose_spec.1
      exact coordinate_smul_equivariant e1 x ▸ ((h_loc_22604 _).2.2.2 p ⟨V, h⟩).1 ((q x).1 (((c2 x).2.2.2 p ⟨V, h⟩).2 it))
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    have n := (ordered_family_iso_of_weighted_pullback k).2.1
    obtain ⟨A, l, n1, exists_unique_adic_variable_lift, ist_101⟩ := lv (val_151 D) is ⟨V, h⟩ g_of_lefschetz_and_symmetric_operators (dependent_mul (dependent_mul a3 al) (is_dependent_over_set_pow ad 2)) ((Dvd.intro _ rfl).mul_right _)
    obtain ⟨A', l', power_growth_estimate_of_le_pow, -, ite_101⟩ := lv h₀ is' ⟨V, h⟩ valuation_derivation_estimate_1 (n ▸ dependent_mul a3 al) (Dvd.intro _ rfl)
    obtain ⟨B, l'', polynomial_bound_by_sixth_power, et', -⟩ := lv h₀ is' ⟨V, h⟩ valuation_derivation_estimate_1 (n ▸ dependent_mul a3 (is_dependent_over_set_pow ad 2)) (Dvd.intro _ rfl)
    obtain ⟨s, s', c⟩ := (ist_101 x x').1 sp
    rw [← coordinate_smul_equivariant e1, ← coordinate_smul_equivariant e1]
    refine (ite_101 _ _).2 ⟨s, s', ?_⟩
    rw [← T.adjoint_commutator_estimate, ← T.adjoint_commutator_estimate]
    exact conjugate_lattice_smul_1 (h2 T m m' V p g A B o.can.1 g_of_lefschetz_and_symmetric_operators valuation_derivation_estimate_1 n1.le polynomial_bound_by_sixth_power.le exists_unique_adic_variable_lift et' (fun a r => power_growth_estimate_of_le_pow.le (conjugate_mem_of_signed_level e1 k l l' a r))
      (by simpa only [inv_inv] using conjugate_mem_of_signed_level e2 k' l'' is.norm_kronecker_eq_mul) q) (conjugate_mem_of_signed_level e1 k l l') c
  obtain ⟨N, a, b⟩ := valuation_property_and t1 (valuation_property_and t2 matrix_submodule_bound_combined)
  refine ⟨N, a, fun p hp n v => ?_⟩
  obtain ⟨evr_100, blm_100, def_100⟩ := b p hp n v.V v.lt
  exact ⟨fun M al => ⟨evr_100 v.lt M al, fun d ad α y y' k => (def_100 v.lt d α k).2 M al ad y y'⟩, fun d α y k => (def_100 v.lt d α k).1 y, blm_100 v.lt⟩

end finite_scale_index.admissible_weight
