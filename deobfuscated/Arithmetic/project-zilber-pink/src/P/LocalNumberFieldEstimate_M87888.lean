import P.ExistsMonicDivisionDegreeBound_M76183

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.IntegralCoordinates_1
open Matrix NumberField finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField box_residue
open Subring (inclusion)

theorem eval_two_relation_of_algebraic_coefficients {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : f = g) (a : A) : f a = g a := RingHom.congr_fun h a
theorem exists_theta_addition_numerator (residue_matrix_finset_property : eq_one_of_centralizer_action) {D : IsHypersurfacePresentation} {d L : ℕ} (𝓗 : Set (transform_compatible D.n ℚ)) (h : ∀ α ∈ 𝓗, WeightedPullbackData D D d α) (l : ThresholdIndexedPath L) : ∃ (I : Type) (_ : Finite I)
    (α : I → transform_compatible D.n ℚ), (∀ i, α i ∈ 𝓗) ∧ ∀ β ∈ 𝓗, ∃ i, ∃ γ ∈ D.norm_kronecker_eq_mul L, β = pairing_condition_of_abs_det_le γ.1 * α i := by
  obtain ⟨𝒮, k⟩ := (residue_matrix_finset_property D).2.2.1 d L l
  choose α a γ b c using fun i : {β : 𝒮 // ∃ α ∈ 𝓗, ∃ γ ∈ D.norm_kronecker_eq_mul L, α = pairing_condition_of_abs_det_le γ.1 * β} => i.2
  refine ⟨_, inferInstance, α, a, fun β m => ?_⟩
  obtain ⟨β₀, u, g, w, e⟩ := k β (h β m)
  exact ⟨⟨⟨β₀, u⟩, β, m, g, w, e⟩, _, mul_mem w (inv_mem (b _)), by rw [c, ← mul_assoc, ← matrix_cast_mul_1, inv_mul_cancel_right]; exact e⟩
theorem coordinate_derivative_of_simple_root {n : ℕ} (h : n ≠ 0) (V : ValuationSubring ℂ) : ∃ (ζ : V) (ω : Alg_100), IsPrimitiveRoot ζ n ∧ ω.1 = ζ :=
  have k := Complex.isPrimitiveRoot_exp n h
  have i := k.isIntegral h.bot_lt
  ⟨⟨_, dist_le_of_observable_family_close.T.mem_valuation_subring_of_is_integral_1 (R := ℤ) i V fun n => by simp⟩, ⟨_, mem_algebraicClosure_iff'.2 i.tower_top⟩,
    .of_map_of_injective (f := V.subtype) k Subtype.val_injective, rfl⟩
theorem evaluation_condition_mul_transform {p L : ℕ} [Fact p.Prime] {v : PadicComplexValuation p} {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {a : AnalyticLocalSection v C s L} {γ x y E} (g : γ ∈ D.norm_kronecker_eq_mul L)
    (h : a.power_series_evaluation_condition x (arithmeticAction_1 γ y) E) : a.power_series_evaluation_condition x y (E * intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le γ.1)) :=
  ((a.fr _ _ _ h).2.2 _ _).2 ⟨γ⁻¹, inv_mem g, by rw [← matrix_mul_action_eq_comp_apply, inv_mul_cancel, one_matrix_action], by
    rw [← complex_matrix_eq_int_cast, Matrix.mul_assoc, ← matrix_lift_mul_2, ← matrix_cast_mul_1, mul_inv_cancel, Units.val_one, det_bound_one, transform_single_one, Matrix.mul_one]⟩
section
variable {N m : ℕ} {a b c d : transform_compatible N ℂ} {r : ℂ} {E E' : Matrix (Fin N) (Fin m) ℂ} {q : transform_compatible m ℂ}
theorem local_number_field_estimate (h : r • (a * b) = c * d) (t : E' * q = b * E) : r • (a * E' * q) = c * (d * E) := by
  rw [Matrix.mul_assoc, t, ← Matrix.mul_assoc, ← Matrix.smul_mul, h, Matrix.mul_assoc]
theorem analytic_growth_of_local_bounds (h : E.rank = N) (t : a * E = b * E) : a = b := by
  obtain ⟨X, h⟩ := exists_commuting_isometry_fixing_base h
  rw [← mul_one a, ← h, ← Matrix.mul_assoc, t, Matrix.mul_assoc, h, mul_one]
end

theorem valuation_extension_of_approximation (integral_ring_principle : valuation_derivative_bound_1) (aev_100 : coordinate_ratio_analyticity_and_matrix_ode) (etale_reduction_of_etale_coordinates : specialization_differential_valuation) (tendsto_of_completion_fixed : modular_matrix_condition_9) (residue_matrix_finset_property : eq_one_of_centralizer_action) (eventually_analytic_orbit_relation : intermediate_field_matrix_condition_2) (pt : ThetaDivisionTower) (reg : independent_multiples_small_span_bound) (commute_conj_iff : finite_place_condition_6) (polynomial_expression_le_exp_bound : exists_chart_with_integral_ratios)
    (sat : paired_representation_bounds_empty) : degree_bound_of_mem_box_1 := fun D C s K W _ H N A p _ v P _ _ M _ a ⟨R, _, δ, ι, h⟩ a' ⟨R', _, δ', ι', h'⟩ e o α₀ => by
  obtain ⟨I, _, α, hα, rep⟩ := exists_theta_addition_numerator residue_matrix_finset_property (PolynomialListBounds v D (3 * M) e o α₀) (fun _ m => m.1) δ.mul_mem_both.exists_finite_valuation_neighborhood.1
  obtain ⟨_, _, un, q, cartier_operator_of_perfect_field, exists_factorial_unit_bound⟩ := exists_chart_for_parameter_fiber A P tendsto_of_completion_fixed sat h
  obtain ⟨_, _, -, q', h_arg_4431, pn'⟩ := exists_chart_for_parameter_fiber A P tendsto_of_completion_fixed sat h'
  have cn := Nat.Coprime.mul_left cartier_operator_of_perfect_field h_arg_4431
  have n0 : q * q' ≠ 0 := fun z => P.pr.1.ne_one (by simpa [z] using cn)
  have p0 : ∀ (F : Type) [Field F] [CharZero F], IsUnit (p : F) := fun F _ _ => .mk0 _ (Nat.cast_ne_zero.2 P.pr.1.ne_zero)
  obtain ⟨ζ, ω, h_arg_8883, hω⟩ := coordinate_derivative_of_simple_root n0 v.V
  have def_101 : ω ^ (q * q') = 1 := Subtype.ext ((congrArg (· ^ _) hω).trans (congrArg Subtype.val h_arg_8883.pow_eq_one))
  obtain ⟨logarithmic_error_bound_1, hd, hW⟩ := exists_monic_division_degree_bound A aev_100 etale_reduction_of_etale_coordinates δ.mul_mem_both.exists_unique_adic_variable_lift
  obtain ⟨h_loc_13389, hd', -⟩ := exists_monic_division_degree_bound A aev_100 etale_reduction_of_etale_coordinates δ'.mul_mem_both.exists_unique_adic_variable_lift
  obtain ⟨B₀, _, pr, μ, μ', ρ, c, c', w, d₀, z, adjoin_image_eq_top_of_base_change⟩ := exists_common_pullback_ring A (fun i => (hα i).1) δ.mul_mem_both.le δ'.mul_mem_both.le (fun l a => hW l a ▸ (logarithmic_error_bound_1 l a).2) hd' n0 def_101
  have local_congruence_of_intertwining := z.derivation_compatibility_of_realizations A δ.mul_mem_both.le δ'.mul_mem_both.le fun i => (hα i).1
  have op := fun i => z.frobenius_descent_of_stable A i δ.mul_mem_both.le δ'.mul_mem_both.le reg adjoin_image_eq_top_of_base_change (hα i).1 δ.mul_mem_both.exists_finite_valuation_neighborhood δ'.mul_mem_both.exists_finite_valuation_neighborhood
  have tez_100 : w ^ (q * q') = 1 := sub_eq_zero.1 (z.inj _ fun i => by rw [map_sub, map_pow, z.monodromy_sup, ← map_pow, def_101, map_one, map_one, sub_self])
  have iterated_directional_deriv : ∀ l k, d₀ l (w ^ k) = 0 := fun l k => by
    rw [Derivation.leibniz_pow, z.inj (d₀ l w) fun i => (z.dyadic_quadratic_valuation_bound i l w).trans (derivation_root_unity_eq_zero _ n0 (by rw [← map_pow, tez_100, map_one])), smul_zero, smul_zero]
  obtain ⟨Q, _, η, β, η', e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, unflatten_column, dq⟩ := exists_common_ring_extension integral_ring_principle (ι.comp δ.lam) μ (ι'.comp δ'.lam) μ' (fun o : characteristic_locus a (q * q') ζ => o.1.1)
    (fun o => w ^ o.1.2) (fun o : characteristic_locus a' (q * q') ζ => o.1.1) fun o => w ^ o.1.2
  have u : IsUnit (p : Q) := map_natCast (β.comp ρ) p ▸ (p0 ℚ).map (β.comp ρ)
  have l1 : ∀ b, β (μ b) ∈ associated_subring p (η.range ⊔ η'.range) := fun b => le_integral_extension (le_sup_left (a := η.range) ⟨_, eval_two_relation_of_algebraic_coefficients e1 b⟩)
  have exists_square_decomposition_of_quartic : ∀ b, β (μ' b) ∈ associated_subring p (η.range ⊔ η'.range) := fun b => le_integral_extension (le_sup_right (a := η.range) ⟨_, eval_two_relation_of_algebraic_coefficients e2 b⟩)
  have exi_119 : ∀ b, β (ρ b) ∈ associated_subring p (η.range ⊔ η'.range) := fun r => by
    obtain ⟨k, n, t, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd r.den_nz p P.pr.1.ne_one
    obtain ⟨t, g⟩ := (is_unit_of_congruent_mod_prime h.cp.2.1 (mt Int.natCast_dvd_natCast.1 t) (b := n) (by simp)).exists_right_inv
    have x := congrArg (β.comp ρ) r.mul_den_eq_num
    have g := congrArg η g
    simp only [e, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, map_natCast, map_intCast, map_one, RingHom.comp_apply] at x g
    exact ⟨k, le_sup_left (a := η.range) ⟨r.num * t, by rw [map_mul, map_intCast]; linear_combination p ^ k * β (ρ r) * g - η t * x⟩⟩
  have it : ∀ b, IsIntegral (associated_subring p (η.range ⊔ η'.range)) (β b) := fun b => (zero_free_polydisc_of_bounded z.inj (P := (associated_subring p (η.range ⊔ η'.range)).comap β) fun i =>
    closure_mono_of_le (S' := .map (pr i) _) (sup_le (sup_le (b := W.pS _ _) (fun a m => le_valuation_closure ⟨_, l1 ⟨a, m⟩, eval_two_relation_of_algebraic_coefficients (z.m i) _⟩) fun _ ⟨a, m, e⟩ =>
      le_valuation_closure ⟨_, exists_square_decomposition_of_quartic ⟨a, m⟩, (eval_two_relation_of_algebraic_coefficients (z.m' i) _).trans e⟩) (le_action_of_rat_mem fun r => ⟨_, exi_119 r, eq_ratCast ((pr i).comp ρ) r⟩))
      ((op i).1 ⟨b, rfl⟩)).map_of_comp_eq ((β.comp (Subring.subtype _)).codRestrict _ fun a => a.2) β rfl
  obtain ⟨B, j, j', rfl, rfl, fin, h_loc_20493, all, h_le_1636⟩ := order u η η' (fun o : Option (_ × _) => β (o.elim c' fun x => c x.1 x.2)) (β w)
    (fun _ => it _) (IsIntegral.of_pow n0.bot_lt (by rw [← map_pow, tez_100, map_one]; exact isIntegral_one)) fun T l g t b =>
      (integral_polynomial_hypothesis_of_aux_conditions.ge.trans (sup_le (sup_le ((le_sup_left.trans le_integral_extension).trans l) fun _ ⟨b, e⟩ => e ▸ adjoin_image_eq_top_of_base_change (T.comap β) (fun a => l (l1 a))
        (fun a => l (exists_square_decomposition_of_quartic a)) (fun a => l (exi_119 a)) (fun a b => g (some (a, b))) (g none) t b) ((le_sup_right.trans le_integral_extension).trans l))) trivial
  clear l1 exists_square_decomposition_of_quartic exi_119 it integral_polynomial_hypothesis_of_aux_conditions
  have f1 : β.comp (μ.comp (inclusion δ.mul_mem_both.le)) = (B.subtype.comp j).comp (ι.comp δ.φ) := congrArg (·.comp (inclusion δ.mul_mem_both.le)) e1.symm
  have f2 : β.comp (μ'.comp (inclusion δ'.mul_mem_both.le)) = (B.subtype.comp j').comp (ι'.comp δ'.φ) := congrArg (·.comp (inclusion δ'.mul_mem_both.le)) e2.symm
  have gi := (ordered_family_iso_map (ordered_family_iso_map δ.iso ι) (B.subtype.comp j)).1
  obtain ⟨fl, li, exists_common_period_mod_ideal⟩ := valuation_matrix_subring.P.analytic_differential_condition_holds_8 s _ _ _ Q _ _ _ _ d₀ c β _ _ (period_isogeny_map_1 (A.exists_unique_adic_variable_lift _).2.2.1 (β.comp (μ.comp (inclusion δ.mul_mem_both.le)))) local_congruence_of_intertwining (f1 ▸ gi)
    (f2 ▸ (ordered_family_iso_map (ordered_family_iso_map δ'.iso ι') (B.subtype.comp j')).1)
  rw [f1, f2] at exists_common_period_mod_ideal
  obtain ⟨k, coordinate_transform, aeval_tower_eq_eval_map⟩ : ∃ (k : ℕ) (coordinate_transform : transform_compatible s.N B), coordinate_transform.map B.subtype = ((p ^ k : ℕ) : Q) • ((δ'.g.map ι').map (B.subtype.comp j') * c.map β *
      ((δ.g.map ι).map (B.subtype.comp j))⁻¹) := by
    generalize (_ : transform_compatible s.N Q) * (_ : transform_compatible s.N Q) = g
    obtain ⟨k, t⟩ := eventually_norm_sub_fderiv_le_second_variable fun x : _ × _ => all (g x.1 x.2)
    exact ⟨k, of fun a b => ⟨_, t (a, b)⟩, Matrix.ext fun a b => congrArg (· * g a b) (Nat.cast_pow p k).symm⟩
  have cm : ∀ x : Q →+* ℂ, (p : ℂ) ^ k • (δ'.g.map ((x.comp (B.subtype.comp j')).comp ι') * c.map (x.comp β)) =
      coordinate_transform.map (x.comp B.subtype) * δ.g.map ((x.comp (B.subtype.comp j)).comp ι) := fun x => by
    have := congrArg (fun g => (g * (δ.g.map ι).map (B.subtype.comp j)).map x) aeval_tower_eq_eval_map
    simp only [smul_mul_assoc, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 gi.1)] at this
    rw [Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_mul, Matrix.map_mul, map_natCast, Nat.cast_pow] at this
    exact this.symm
  have h_loc_3532 : ∀ {F : Type} [Field F] {i} {ε : (pr i).range →+* F} {x : Q →+* F}, ε.comp (pr i).rangeRestrict = x.comp β →
      ∀ (b : (pr i).range) m, ε b = x (j (ι (δ.φ ⟨b.1, m⟩))) := fun t b m => (congrArg _ (Subtype.ext (eval_two_relation_of_algebraic_coefficients (z.m _) ⟨b.1, δ.mul_mem_both.le m⟩).symm)).trans
    ((eval_two_relation_of_algebraic_coefficients t _).trans (congrArg _ (eval_two_relation_of_algebraic_coefficients f1 ⟨b.1, m⟩)))
  have al : ∀ b, (b ∈ Set.range (j' ∘ a'.t) ∨ ∃ r r', b = coordinate_transform r r') → ∀ (F : Type) [Field F] [CharZero F] (x : B →+* F),
      IsAlgebraic (x.comp j).range (x b) := fun b m F _ _ x => by
    obtain ⟨y, rfl⟩ := exists_extension_of_prime_unit u all x (p0 F)
    let y' := (algebraMap F (AlgebraicClosure F)).comp y
    let T := definable_parametric_polynomial ((y.comp B.subtype).comp j).range (AlgebraicClosure F)
    have m1 : ∀ r, y' (j r) ∈ T := fun r => (isAlgebraic_algebraMap (A := F) (((y.comp B.subtype).comp j).rangeRestrict r)).algebraMap
    obtain ⟨i, ε, t⟩ := factorial_mem_prime_of_log_norm_bound z.inj (y'.comp β)
    have dot_product_singleton_words : ∀ b, y' (β b) ∈ T := fun b => (congrArg (· ∈ T) (eval_two_relation_of_algebraic_coefficients t b)).mp (eval_mem_of_integrally_closed (op i).2 (z.fg_adjoin_and_is_transcendence_basis i).2.2
      (fun l => (z.fg_adjoin_and_is_transcendence_basis i).1 (δ.mul_mem_both.le (A.indexed_value_mem l))) ε T (fun _ => integral_element_mem_closure) (fun l => (congrArg (· ∈ T) (h_loc_3532 t ⟨_, _⟩ (A.indexed_value_mem l))).mpr (m1 _)) _)
    have ad_cube_apply_eq_ad_apply : ∀ r, y' (j' (ι' r)) ∈ T := fun r => integral_element_mem_closure (is_integral_of_bounded_theta_hom integral_ring_principle δ'.transfer_invariant_valuation_predicate.1 ((y'.comp (B.subtype.comp j')).comp ι') T
      (fun l => (congrArg (y' · ∈ T) (eval_two_relation_of_algebraic_coefficients f2 _)).mp (dot_product_singleton_words _)) r)
    refine (isAlgebraic_algebraMap_iff (algebraMap F (AlgebraicClosure F)).injective).1 (show y' b ∈ T from ?_)
    obtain ⟨l, rfl⟩ | ⟨r, r', rfl⟩ := m
    · exact (congrArg (fun r => y' (j' r) ∈ T) (h'.t l).1).mpr (ad_cube_apply_eq_ad_apply _)
    rw [← map_matrix_inv_of_unit (ordered_family_iso_map δ.iso ι).1.1] at aeval_tower_eq_eval_map
    refine (congrArg (y' · ∈ T) (congrFun₂ aeval_tower_eq_eval_map r r')).mpr (mul_mem (natCast_mem (T.toSubring.comap y') _)
      (matrix_mul_entry_mem_subring (matrix_mul_entry_mem_subring ?_ ?_) ?_ r r'))
    exacts [fun _ _ => ad_cube_apply_eq_ad_apply _, fun _ _ => dot_product_singleton_words _, fun _ _ => m1 _]
  refine ⟨B, _, j, j', ⟨_, h_loc_20493⟩, ζ, k, coordinate_transform, ⟨fin, _, cn, Subtype.ext ((map_pow β _ _).symm.trans (tez_100 ▸ map_one β)), h_arg_8883.pow_eq_one⟩,
    fun x x' Γ => ⟨?_, ?_⟩, Nat.cast_pow (α := B) p k ▸ (exists_compatible_derivation_extension aeval_tower_eq_eval_map).1 fl li, fun i => ?_, fun b m => ⟨complex_cancellation j b (al b m), al b m⟩,
    fun i₀ f co F _ _ O x mem_valuation_subring => ?_⟩
  · rintro ⟨x, finite_family_1, rfl, rfl, rfl⟩
    obtain ⟨y, hy⟩ := exists_extension_of_prime_unit u all (valuation_nat_eq_one_of_comap_eq v x) (p0 ℂ)
    obtain ⟨i, ε, t⟩ := factorial_mem_prime_of_log_norm_bound z.inj (y.comp β)
    have t1 : (y.comp β).comp μ = (valuation_nat_eq_one_of_comap_eq v ((x.comp j).comp ι)).comp δ.lam :=
      (congrArg y.comp e1.symm).trans (congrArg (RingHom.comp · (j.comp (ι.comp δ.lam))) hy)
    have t2 : (y.comp β).comp μ' = (valuation_nat_eq_one_of_comap_eq v ((x.comp j').comp ι')).comp δ'.lam :=
      (congrArg y.comp e2.symm).trans (congrArg (RingHom.comp · (j'.comp (ι'.comp δ'.lam))) hy)
    have r : ∀ (b : B) k, b.1 = β (w ^ k) → x b = ζ ^ k := fun b k t => by
      rw [← finite_family_1, ← map_pow]; exact congrArg x (Subtype.ext (t.trans (map_pow β w k)))
    obtain ⟨γ, m, y', g, g', t⟩ := z.adjoin_generator_comparison A P pt eventually_analytic_orbit_relation commute_conj_iff δ.mul_mem_both δ'.mul_mem_both δ.eventually_distance_bound_of_rationality (hα i) (op i).2 ε t
      (fun b c t => (eval_two_relation_of_algebraic_coefficients t1 b).trans (exists_factorial_unit_bound _ ζ n0 (dvd_mul_right _ _) h_arg_8883 (x.comp j) (fun o => r _ _ (spe_100 o)) b c t))
      fun b c t => (eval_two_relation_of_algebraic_coefficients t2 b).trans (pn' _ ζ n0 (dvd_mul_left _ _) h_arg_8883 (x.comp j') (fun o => r _ _ (finite_prime_condition_of_max_valuation_diff o)) b c t)
    refine ⟨γ, m, y', _, _, (h.on _ _ _).2 ⟨(t1 ▸ g :), rfl⟩, (h'.on _ _ _).2 ⟨(t2 ▸ g' :), rfl⟩, ?_⟩
    have := local_number_field_estimate (cm y) t
    rwa [← RingHom.comp_assoc, ← RingHom.comp_assoc, hy] at this
  · rintro ⟨γ, m, y, E, E', b, b', t⟩
    obtain ⟨i, γ, g, rfl⟩ := rep γ m
    rw [action_iff_mul_action, matrix_action_eq_arithmetic_action] at b'
    obtain ⟨g, e'⟩ := (h'.on _ _ _).1 (evaluation_condition_mul_transform g b')
    obtain ⟨x₀, evr_100, blm_100, def_100, par_102⟩ := z.ev A i δ.mul_mem_both.le δ'.mul_mem_both.le adjoin_image_eq_top_of_base_change (hα i).1 ((h.on _ _ _).1 b).1 g
    have r : ∀ k, (ζ ^ k).1 = x₀ (w ^ k) := fun k => by rw [map_pow, def_100, hω]; rfl
    obtain ⟨y₁, c1, rfl, c2⟩ := unflatten_column (valuation_nat_eq_one_of_comap_eq v x) x₀ (valuation_nat_eq_one_of_comap_eq v x') evr_100 blm_100 (fun τ => (congrArg _ (τ.2.2 x _ _ b)).trans (r _))
      fun τ => (congrArg _ (τ.2.2 x' _ _ b')).trans (r _)
    refine ⟨(y₁.comp B.subtype).codRestrict v.V fun r => dist_le_of_observable_family_close.T.mem_valuation_subring_of_is_integral_1 (period_coordinate_list.block_matrix_data.integral_of_prime_tests fin (y₁.comp B.subtype) v.V.toSubring
      (fun _ m => (sup_le (fun _ ⟨r, e⟩ => e ▸ (congrArg (· ∈ v.V) (eval_two_relation_of_algebraic_coefficients c1 r)).mpr (x r).2) fun _ ⟨r, e⟩ => e ▸
        (congrArg (· ∈ v.V) (eval_two_relation_of_algebraic_coefficients c2 r)).mpr (x' r).2 : j.range ⊔ j'.range ≤ v.V.toSubring.comap (y₁.comp B.subtype)) m) r) v.V fun r => r.2,
      Subtype.ext (def_100.trans hω), RingHom.ext fun r => Subtype.ext (eval_two_relation_of_algebraic_coefficients c1 r), RingHom.ext fun r => Subtype.ext (eval_two_relation_of_algebraic_coefficients c2 r), ?_⟩
    have := local_number_field_estimate (cm y₁) par_102
    rw [c1, c2] at this
    rw [matrix_lift_mul_2, ← Matrix.mul_assoc, e'] at t
    exact analytic_growth_of_local_bounds (a.fr _ _ _ b).2.1.1 (t.symm.trans (this.trans (congrArg _ ((h.on _ _ _).1 b).2.symm)))
  · have h_loc_8547 : ∀ b, d₀ i (μ (inclusion δ.mul_mem_both.le ((W.P δ.j).t b))) = if i = b then 1 else 0 := fun b => ((local_congruence_of_intertwining.ext i).1 _).trans (by
      rw [((A.exists_unique_adic_variable_lift _).2.1.dt i b).1]; split_ifs <;> simp)
    obtain ⟨d, d1, d2, d3⟩ := dq (a.d i) (d₀ i) (.mk' (fun f => ∑ l, β (d₀ i (μ' (inclusion δ'.mul_mem_both.le ((W.P δ'.j).t l)))) * j' (a'.d l f))
      fun f g => by simp [mul_add, Finset.sum_add_distrib]) (fun f g => by
        simp only [AddMonoidHom.mk'_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by simp; ring) (fun b => by
        rw [hd' _ μ' _ b, map_sum, AddMonoidHom.mk'_apply]
        exact Finset.sum_congr rfl fun l _ => (congrArg _ ((congrArg (fun r => (j' r).1) (hd'.eq (φ := ι'.comp δ'.lam)
          (fun b => (congrArg _ (h'.t b).1).symm.trans (a'.dt l b)) b)).trans (eval_two_relation_of_algebraic_coefficients e2 _))).trans (map_mul β _ _).symm)
      (fun o => ⟨derivation_root_unity_eq_zero _ n0 o.2.1, iterated_directional_deriv _ _⟩) (fun o => ⟨by simp [derivation_root_unity_eq_zero _ n0 o.2.1], iterated_directional_deriv _ _⟩)
      fun b => ⟨logarithmic_error_bound_1 i b, hd.eq (φ := ι.comp δ.lam) (fun b => (congrArg _ (h.t b).1).symm.trans (a.dt i b)) b, hd.eq h_loc_8547 b⟩
    replace d3 : ∀ f, d (j' f) = ∑ l, d (j' (a'.t l)) * j' (a'.d l f) := fun f => (d3 f).trans (by
      rw [AddMonoidHom.mk'_apply]
      exact Finset.sum_congr rfl fun l _ => congrArg (· * _) ((d2 _).symm.trans (congrArg d ((eval_two_relation_of_algebraic_coefficients f2 _).trans
        (congrArg (fun r => (j' r).1) (h'.t l).1.symm)))))
    obtain ⟨k₀, t⟩ := eventually_norm_sub_fderiv_le_second_variable fun l => all (d (j' (a'.t l)))
    obtain ⟨k₁, d', t⟩ := h_le_1636 d k₀ (fun r => d1 r ▸ mul_mem (pow_mem (natCast_mem _ p) _) (j _).2) fun r =>
      (congrArg (_ * · ∈ B) (d3 r)).mpr (by
        rw [Finset.mul_sum]; exact sum_mem fun l _ => mul_assoc (G := Q) _ _ _ ▸ mul_mem (t l) (j' _).2)
    have t' : ∀ f, (p : Q) ^ k₁ * d (j' f) = ∑ l, (d' (j' (a'.t l))).1 * j' (a'.d l f) := fun f => by
      simp only [d3 f, t, Finset.mul_sum, mul_assoc]
    refine ⟨k₁, d', fun f => Subtype.ext ((t _).trans (congrArg _ (d1 f))), fun f => Subtype.ext ((t _).trans ((t' f).trans (by
      simp [mul_comm]))), (exists_compatible_derivation_extension aeval_tower_eq_eval_map).2 d' (((p : Q) ^ k₁) • d) _ _ t ?_⟩
    convert exists_common_period_mod_ideal (((p : Q) ^ k₁) • d) _ _ (derivation_comparison_of_basis_expansion (ι := Unit) (fun _ => (h.t i).2) (c := fun _ => (p : Q) ^ k₁) fun f =>
      (congrArg _ (d1 f)).trans (Fintype.sum_unique fun _ : Unit => _).symm) (derivation_comparison_of_basis_expansion (fun l => (h'.t l).2) t') fun b => by
        simp [d2, h_loc_8547] using 4 <;> ext <;> simp
  obtain ⟨y, rfl⟩ := exists_extension_of_prime_unit u all x (p0 F)
  obtain ⟨i, ε, t⟩ := factorial_mem_prime_of_log_norm_bound z.inj (y.comp β)
  let G := fun l => (pr i).rangeRestrict (μ' (inclusion δ'.mul_mem_both.le ⟨_, A.indexed_value_mem l⟩))
  have hG : ∀ l, (G l).1 = (W.ζ (α i) (W.i δ'.j))⁻¹ * W.ζ (α i) l := fun l =>
    (eval_two_relation_of_algebraic_coefficients (z.m' i) _).trans ((A.pullback_ratio (hα i).1 _ _).trans (div_eq_inv_mul _ _))
  have r : ∀ l, ε (G l) = y (j' (ι' (δ'.φ ⟨_, A.indexed_value_mem l⟩))) := fun l => (eval_two_relation_of_algebraic_coefficients t _).trans (congrArg y (eval_two_relation_of_algebraic_coefficients f2 _))
  replace r : ∀ l, ε (G l) = (y.comp B.subtype) (j' (f l)) * ε (G i₀) := fun l => by
    rw [r, r, ← ((sat D C s K W _ H N A p v P _ _ δ' a' ι' h').2.2.1 (fun l => ⟨_, A.indexed_value_mem l⟩) fun _ => rfl).2 i₀ f co l, map_mul]
    exact map_mul y _ _
  obtain ⟨T, hT, g⟩ := polynomial_expression_le_exp_bound D C s K W _ H N A p v P δ.j _ _ _ G _ (hα i).1 (δ.mul_mem_both.le.trans (z.fg_adjoin_and_is_transcendence_basis i).1) hG F O ε
    (fun b m => h_loc_3532 t b m ▸ mem_valuation_subring _) (fun b b' m g => h_loc_3532 t b (m ▸ A.residue_mem_subring b') ▸ (O.valuation_eq_one_iff _).1
      ((un b' _ m g).map (((y.comp B.subtype).comp j).codRestrict O mem_valuation_subring))) ⟨W.i δ'.j, by
      rw [show G _ = 1 from Subtype.ext ((hG _).trans (inv_mul_cancel₀ (A.pullback_weight_ne_zero (hα i).1 (A.ne_zero_of_order_eq_one _)))), map_one]; exact one_ne_zero⟩
  refine ⟨T, hT, fun l m => ⟨left_ne_zero_of_mul (r l ▸ (g l m).1), fun l' => ?_⟩⟩
  rw [← mul_div_mul_right _ _ (right_ne_zero_of_mul (r l ▸ (g l m).1)), ← r, ← r]
  exact (g l m).2 l'

end finite_scale_index.extended_lie_algebra.IntegralCoordinates_1
