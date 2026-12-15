import P.ExistsQuarticDuplicationMatrix_M12150

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.IntegralValuations.P
open MvPowerSeries finite_scale_index.valuation_polynomial_data_1
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext

theorem completion_limit_of_lie_relations {Ω σ : Type} [Field Ω] [CharZero Ω] {K L : Subfield Ω} {w : ValuationSubring Ω} {N : ℕ} {π : Ω} (d : PolynomialGrowthFiltration K L N)
    (h : satisfies_local_ideal_condition K w π) {Θ : Ω →+* MvPowerSeries σ Ω} (c0 : ∀ y, constantCoeff (Θ y) = y) (cs : Θ π = C π)
    (k : ∀ μ, ∀ a ∈ K, a ∈ w → coeff μ (Θ a) ∈ w) (e : ∀ y ∈ L, y ∈ w → ∃ a ∈ K, w.valuation (y - a) ≤ w.valuation π)
    (μ : σ →₀ ℕ) : ∀ y ∈ L, y ∈ w → coeff μ (Θ y) ∈ w := by
  induction μ using WellFoundedLT.induction with
  | ind μ ih =>
    obtain rfl | mu_ne_zero := eq_or_ne μ 0
    · exact fun y _ b => by rwa [coeff_zero_eq_constantCoeff_apply, c0]
    obtain ⟨n, hn⟩ := derivation_coordinate_valuation Ω K L w π N d h (.mk' (fun y => coeff μ (Θ y)) fun x y => by simp only [map_add])
      (fun a x b y z u => coeff_product_leibniz c0 w.toSubring mu_ne_zero (fun ν l => ih ν l a x z) fun ν l => ih ν l b y u) (k μ)
    induction n with
    | zero => simpa using hn
    | succ n ih' =>
      refine ih' fun y a b => ?_
      obtain ⟨c, c1, c2⟩ := e y a b
      have := add_mem (mul_mem (pow_mem (mem_image_iff_mul_vec_mem h.2.2.1) n) (k μ c c1 (sub_sub_cancel y c ▸ sub_mem b (mem_image_iff_mul_vec_mem (c2.trans_lt h.2.2.1)))))
        (hn _ (div_mem (sub_mem a (d.1 c1)) (d.1 h.1)) (exists_monic_division_degree_bound c2))
      rwa [pow_succ, mul_assoc, ← mul_add, AddMonoidHom.mk'_apply, ← coeff_C_mul, ← cs, ← map_mul, mul_div_cancel₀ _ h.2.1,
        ← map_add, ← map_add, add_sub_cancel] at this

variable {T : CompatibleLevelOperators} {m m' : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p : ℕ} {w : ValuationSubring T.Ω} {Φ : T.R ≃ₐ[Alg_100] T.R}
theorem integral_image_of_integral_generators (h : ∀ i, IsIntegral (m'.A V ⊤) (Φ (m.z i))) {f : T.R} (a : f ∈ m.A V ⊤) : IsIntegral (m'.A V ⊤) (Φ f) :=
  m.generated_subring_le (S := (integralClosure (m'.A V ⊤) T.R).toSubring.comap (Φ : T.R →+* T.R)) (fun c k => show IsIntegral _ (Φ _) by
    rw [Φ.commutes]; exact isIntegral_algebraMap (x := (⟨_, m'.derivation_variable_mem_supported k⟩ : m'.A V ⊤))) h a

theorem derivation_frame_base_change (integral_field_realization_norm_of_coords : weighted_residue_transform) (le : multivariate_polynomial_condition_14) : independent_multiples_small_span_bound := by
  intro T m m' V p s g Φ ⟨⟨_, G, G', _⟩, ⟨b, _⟩, _⟩ int f hf H x I τ ⟨h, ⟨c, hc, u⟩, t⟩ h' μ
  obtain ⟨Θ, θ⟩ := exists_rational_intertwiner_of_weight_vanishing T m V p G c hc I (eva_108 u).2
  obtain ⟨N, g₀, e, -⟩ := θ.reg f μ
  obtain ⟨j, hj⟩ := ((integral_field_realization_norm_of_coords T m' V p G').2.1 (Φ.symm g₀)).1
  obtain ⟨M, hM⟩ := ((integral_field_realization_norm_of_coords T m' V p G').2.1 _).2.2 (integral_image_of_integral_generators int (transfer_derivation_mem G c I))
  have := m'.mem_valuation_subring_of_is_integral (T.ev (s • g • x) : T.R →+* ℂ) V (m'.eval_mem_of_generators_mem_1 h'.1) (((integral_field_realization_norm_of_coords T m' V p G').2.1
    (Φ.symm (transfer_derivation_bounds m c I ^ (M * j) * g₀))).2.1 fun w' u' => by
      by_cases q : w'.valuation (T.ι (Φ.symm (m.z (I 0)))) < 1
      · have := mul_mem (pow_mem (exists_monic_division_degree_bound ((map_pow _ _ M).trans_le (hM w' u' (by
          rw [transfer_derivation_bounds, mul_left_comm, map_mul, map_mul]
          exact small q (u'.int (integral_image_of_integral_generators int (mul_mem (m.mem_submonoid_of_conjugate_period_lattice V c) (relation_mem_top_algebra G I)))))))) j) (u'.int hj)
        simp only [map_mul, map_pow, map_natCast, div_pow, ← mul_assoc, pow_mul] at this ⊢
        rwa [div_mul_cancel₀ _ (pow_ne_zero j (Nat.cast_ne_zero.2 G.1.ne_zero))] at this
      obtain ⟨v, witt_linear_map, eta_100⟩ := H (bilinear_operation_bound Φ.symm w') ((symm_transport_transport (Φ := Φ.symm) (w := w')).symm ▸ u')
        ⟨_, (diagonal_exponent_le_add_one (mem_pullback_iff.2 (u'.int (int _)))).eq_of_not_lt (mt valuation_transform_lt_one_iff.1 q)⟩
      rw [← mem_pullback_iff, map_mul, ← e]
      generalize bilinear_operation_bound Φ.symm w' = w at v witt_linear_map eta_100
      have hw := fun n => (v ⟨_, pow_mem (transfer_derivation_mem G c I) n⟩).1
      obtain ⟨K, π, ⟨⟨d, q⟩, eta_100⟩, complex_function_space⟩ := le.1 T V p _ G.1 (exists_uniform_exponent_for_matrix_coefficients G) (rational_matrix_family_bounds_and (le.2 T m V p G _ (comap_conj_mem_open (m' := m') g) (adjoint_conjugate_bracket_coordinates m' Φ) (by
        rintro _ ⟨i, rfl⟩ γ q; exact fixed_of_conjugate_fixed b q (m'.mem_subgroup_space_of_mem_top i)) (Set.finite_range _)) eta_100) 1 _ _ fun _ => hf
      refine mul_mem (hw _) (mul_mem (hw _) (completion_limit_of_lie_relations d (q w v).1 θ.c0 (θ.cs π) (fun ν y mixed_anticommutator_eq_scaled_delta y2 => ?_) eta_100 μ _ (complex_function_space 0) witt_linear_map))
      have adjoin_bound_of_polynomial_relation : ∀ ν (a : m.A V ⊤), coeff ν (Θ (T.ι a.1)) ∈ w := fun ν a => by
        obtain ⟨N, g, e, q⟩ := θ.reg a ν
        exact cancel_nonzero_differentiable_factor (a := T.ι (transfer_derivation_bounds m c I ^ N)) (by
          rw [map_pow, map_pow, v.exists_adjoin_coeffs_of_valuation_cover (a := ⟨_, transfer_derivation_mem G c I⟩) fun n => (valuation_eval_lt_one_2 h.1 n).ne u, one_pow]) (e ▸ (v ⟨g, q a.2⟩).1)
      obtain ⟨a, a', evr_100, blm_100⟩ := (q w v).2 y mixed_anticommutator_eq_scaled_delta y2
      induction ν using WellFoundedLT.induction with
      | ind ν ih =>
        obtain rfl | h_loc_2383 := eq_or_ne ν 0
        · rwa [coeff_zero_eq_constantCoeff_apply, θ.c0]
        have := coeff_product_leibniz θ.c0 w.toSubring h_loc_2383 ih fun ν _ => adjoin_bound_of_polynomial_relation ν a'
        rw [blm_100] at this
        exact cancel_nonzero_differentiable_factor (v.exists_adjoin_coeffs_of_valuation_cover evr_100) (sub_sub_cancel _ (T.ι a'.1 * _) ▸ sub_mem (sub_mem (adjoin_bound_of_polynomial_relation ν a) (mul_mem y2 (adjoin_bound_of_polynomial_relation ν a'))) this))
  rw [RingHom.coe_coe, ← b, Φ.apply_symm_apply, map_mul, ← eval_mul_transformed_coeff G hc (eva_108 u).1 θ t _ _ _ _ e, ← mul_assoc] at this
  exact cancel_nonzero_differentiable_factor (by simp [u]) this

end finite_scale_index.IntegralValuations.P
namespace finite_scale_index.IntegralValuations.P
open Polynomial finite_scale_index.valuation_polynomial_data_1
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p : ℕ} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {a : m.A V ⊤} {j l : ℕ} {y y' : κ}
theorem exists_coefficient_reduction_hom (r : m.A V ⊤ →+* κ) : ∃ γ : m.A V ⊤ →+* κ[X], ∀ a n, (γ a).coeff n = r ⟨_, m.weight_coefficient_mem_algebra a.2 n⟩ := by
  have i := map_injective (m.A V ⊤).subtype Subtype.val_injective
  choose P e using fun a : m.A V ⊤ => (lifts_iff_coeff_lifts (f := (m.A V ⊤).subtype) (T.recursive_weight_bound a.1)).2 fun n => ⟨⟨_, m.weight_coefficient_mem_algebra a.2 n⟩, rfl⟩
  replace e : ∀ a, (P a).map (m.A V ⊤).subtype = T.recursive_weight_bound a.1 := e
  exact ⟨(mapRingHom r).comp ⟨⟨⟨P, i (by simp [e])⟩, fun a b => i (by simp [e])⟩, i (by simp [e]), fun a b => i (by simp [e])⟩,
    fun a n => (coeff_map _ n).trans (congrArg r (Subtype.ext ((coeff_map _ n).symm.trans (congrArg (·.coeff n) (e a)))))⟩
def exists_uniform_coefficient_exponent (r : m.A V ⊤ →+* κ) : m.A V ⊤ →+* κ[X] := (exists_coefficient_reduction_hom r).choose
theorem coeff_eq_restriction (a : m.A V ⊤) (n : ℕ) : (exists_uniform_coefficient_exponent r a).coeff n = r ⟨_, m.weight_coefficient_mem_algebra a.2 n⟩ := (exists_coefficient_reduction_hom r).choose_spec a n
theorem coefficient_eq_monomial (h : T.ideal_tuple_condition j a.1) : exists_uniform_coefficient_exponent r a = monomial j (r a) := Polynomial.ext fun n => by
  rw [coeff_eq_restriction, coeff_monomial, ← map_zero r, ← apply_ite r]
  exact congrArg r (Subtype.ext (by rw [apply_ite Subtype.val]; exact (congrArg (·.coeff n) (weight_eq_monomial h)).trans coeff_monomial))
theorem hom_eq_of_eq_on_generators {S : Type} [Ring S] {f g : m.A V ⊤ →+* S} (c : ∀ a, a.1 ∈ T.algebraic_relation_of_cofinite_specializations V ⊤ → f a = g a) (z : ∀ i, f (projective_filtration_family m V i) = g (projective_filtration_family m V i))
    (a : m.A V ⊤) : f a = g a := by
  obtain ⟨b, h, e⟩ := m.generated_subring_le (S := (f.eqLocus g).map (m.A V ⊤).subtype) (fun b k => ⟨⟨_, m.derivation_variable_mem_supported k⟩, c _ ⟨b, ⟨k, trivial⟩, rfl⟩, rfl⟩)
    (fun i => ⟨_, z i, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ h
theorem coefficient_bound_eq_zero (h : a.1 ∈ T.algebraic_relation_of_cofinite_specializations V ⊤) : T.ideal_tuple_condition 0 a.1 := h.elim fun c e => e.2 ▸ algebra_map_mem_level_zero c
theorem coefficient_polynomial_eval_one (a : m.A V ⊤) : (exists_uniform_coefficient_exponent r a).eval 1 = r a := hom_eq_of_eq_on_generators (f := (evalRingHom 1).comp (exists_uniform_coefficient_exponent r))
  (fun a h => by simp [coefficient_eq_monomial (coefficient_bound_eq_zero h)]) (fun i => by simp [coefficient_eq_monomial (a := projective_filtration_family m V i) (m.map_zeta_ratio_inv_action i)]) a
variable (R : ReductionCompatible r)
include R
theorem coefficient_exponent_congr {a b : m.A V ⊤} (h : r a = r b) : exists_uniform_coefficient_exponent r a = exists_uniform_coefficient_exponent r b := by
  have : m.map_aeval_eq_zero_of_ker_le V ⊤ ≤ RingHom.ker (exists_uniform_coefficient_exponent r) := Ideal.span_le.2 fun a ⟨c, l, e⟩ => show exists_uniform_coefficient_exponent r a = 0 by
    rw [coefficient_eq_monomial (e ▸ algebra_map_mem_level_zero c), (R.1 a).2 (PadicComplexRealization.mem_chart_of_algebra_map l a e), map_zero]
  exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans (this ((R.1 _).1 (by rw [map_sub, h, sub_self]))))
theorem monomial_coefficient_identity : bidegree_component_1 r j y ↔ ∀ a a', y * r a' = r a → exists_uniform_coefficient_exponent r a = monomial j y * exists_uniform_coefficient_exponent r a' := by
  refine ⟨fun ⟨d, b, b', h1, h2, h3, h4⟩ a a' e => mul_left_cancel₀ (a := monomial d (r b')) (by simpa) ?_, fun h => ?_⟩
  · rw [← mul_assoc, monomial_mul_monomial, mul_comm _ y, h4, ← coefficient_eq_monomial h1, ← coefficient_eq_monomial h2, ← map_mul, ← map_mul]
    exact coefficient_exponent_congr R (by rw [map_mul, map_mul, ← e, ← h4]; ring)
  · obtain ⟨a, a', z, e⟩ := exists_valuation_extension_adjoin R y
    obtain ⟨d, k⟩ := not_forall.1 (mt Polynomial.ext (show exists_uniform_coefficient_exponent r a' ≠ 0 from fun q => z (by rw [← coefficient_polynomial_eval_one, q, eval_zero])))
    exact ⟨d, ⟨_, m.weight_coefficient_mem_algebra a.2 (d + j)⟩, ⟨_, m.weight_coefficient_mem_algebra a'.2 d⟩, recursive_coeff_mem_1 _ _, recursive_coeff_mem_1 _ _, coeff_eq_restriction (r := r) a' d ▸ k, by
      rw [← coeff_eq_restriction, ← coeff_eq_restriction, h a a' e, coeff_monomial_mul]⟩
theorem bidegree_of_monomial_identity {a a'} (z : r a' ≠ 0) (e : y * r a' = r a) (h : exists_uniform_coefficient_exponent r a = monomial j y * exists_uniform_coefficient_exponent r a') : bidegree_component_1 r j y :=
  (monomial_coefficient_identity R).2 fun b b' e' => mul_left_cancel₀ (show exists_uniform_coefficient_exponent r a' ≠ 0 from fun q => z (by rw [← coefficient_polynomial_eval_one, q, eval_zero])) (by
    rw [← mul_assoc, mul_comm (exists_uniform_coefficient_exponent r a') (monomial j y), ← h, ← map_mul, ← map_mul]
    exact coefficient_exponent_congr R (by rw [map_mul, map_mul, ← e, ← e']; ring))
theorem exists_nonzero_projective_rank (G : PairedRepresentationBounds m V p) : ∃ i, r (projective_filtration_family m V i) ≠ 0 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨x, h⟩ := g.exists_bounded_eliminant_of_invariant_family
  exact (exists_coordinate_valuation_one_1 h).imp fun i e z => (valuation_eval_lt_one_2 h.1 ((R.1 _).1 z)).ne e
theorem bidegree_one_of_polynomial_relation (G : PairedRepresentationBounds m V p) {N : ℕ} (c : ℕ → m.A V ⊤) (h : ∀ i, T.ideal_tuple_condition (N - i) (c i).1) (z : ∃ i ≤ N, r (c i) ≠ 0)
    (e : ∑ i ∈ Finset.range (N + 1), r (c i) * y ^ i = 0) : bidegree_component_1 r 1 y := by
  classical
  obtain ⟨i, hi⟩ := exists_nonzero_projective_rank R G
  have : Infinite κ := .of_injective (fun n : ℕ => r (projective_filtration_family m V i ^ n)) fun a b e => by
    have := congrArg natDegree (coefficient_exponent_congr R e)
    simpa [coefficient_eq_monomial (a := projective_filtration_family m V i) (m.map_zeta_ratio_inv_action i), hi] using this
  obtain ⟨a, a', z', q⟩ := exists_valuation_extension_adjoin R y
  have entry_condition : (∑ i ∈ Finset.range (N + 1), monomial i (r (c i))) ≠ 0 := z.elim fun i k n => k.2 (by
    simpa [coeff_monomial, k.1] using congrArg (·.coeff i) n)
  have k := coefficient_exponent_congr R (a := ∑ i ∈ Finset.range (N + 1), c i * a ^ i * a' ^ (N - i)) (b := 0) (by
    rw [map_zero, ← zero_mul (r a' ^ N), ← e, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i k => ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← q, mul_pow, mul_assoc, mul_assoc, mul_assoc, pow_mul_pow_sub _ (Finset.mem_range_succ_iff.1 k)])
  have v0 : X * exists_uniform_coefficient_exponent r a' ≠ 0 := mul_ne_zero X_ne_zero fun q => z' (by rw [← coefficient_polynomial_eval_one, q, eval_zero])
  obtain ⟨ρ, -, t⟩ := Finset.prod_eq_zero_iff.1 ((mul_eq_zero.1 (Polynomial.funext (q := 0) (p := X * exists_uniform_coefficient_exponent r a' *
    ∏ ρ ∈ (∑ i ∈ Finset.range (N + 1), monomial i (r (c i))).roots.toFinset, (exists_uniform_coefficient_exponent r a - C ρ * (X * exists_uniform_coefficient_exponent r a'))) fun t => by
      rw [eval_mul, eval_zero, mul_eq_zero, or_iff_not_imp_left, eval_prod]
      refine fun n => Finset.prod_eq_zero (i := (exists_uniform_coefficient_exponent r a).eval t / (X * exists_uniform_coefficient_exponent r a').eval t) (Multiset.mem_toFinset.2
        ((mem_roots entry_condition).2 (mul_right_cancel₀ (pow_ne_zero N n) (.trans ?_ ((congrArg (eval t) k).trans (by simp))))))
        (by rw [eval_sub, eval_C_mul, div_mul_cancel₀ _ n, sub_self])
      rw [map_sum, eval_finsetSum, eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i k => ?_
      rw [← pow_mul_pow_sub _ (Finset.mem_range_succ_iff.1 k), eval_monomial, mul_assoc, ← mul_assoc (_ ^ i), ← mul_pow,
        div_mul_cancel₀ _ n]
      simp [coefficient_eq_monomial (h i)]
      ring)).resolve_left v0)
  rw [sub_eq_zero] at t
  obtain rfl : y = ρ := mul_right_cancel₀ z' (q.trans (by simpa [coefficient_polynomial_eval_one] using congrArg (eval 1) t))
  exact bidegree_of_monomial_identity R z' q (by rw [t, ← mul_assoc, C_mul_X_eq_monomial])

end finite_scale_index.IntegralValuations.P
