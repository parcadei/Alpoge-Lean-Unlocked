import P.UniformBoundOfProjectiveGenerators_M79426
import P.MatrixMulActionEqCompApply_M91764

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.E
open Matrix Complex MvPolynomial finite_scale_index.IsHypersurfacePresentation Filter Topology
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial finite_place_sum ClosedProjectiveEmbedding ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1)
open SiegelGeometry.weighted_degree_sequence_condition (Pol_100 complexify_polynomial_1 difference_eq_sum_self_pairings bounded_weighted_family_estimate rename_option_variables complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition IsFractionFieldImage exists_residue_specialization exi_101 reindex_fin_succ_apply one_analytic_and_order_zero valued_intermediate_field_condition_1)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates GermExpressionBound invariant_forms_submodule)
open SiegelGeometry.weighted_degree_sequence_condition.R (algebraic_independent_iff_monomials_1 complex_neighborhood_mul complex_neighborhood_sub tendsto_zero_of_positive_growth drop_nonpos_of_zero_direction eventually_matrix_compatible valuation_subring_ne_top valuation_apply_lt_one)
open SiegelGeometry.number_field_prime_condition_16 (ex_pow_succ_ne_zero determinant_product_equations_add)

section
variable {n : ℕ} {r : ℝ} {y : Fin n → ℂ} {u₀ : ℂ} {O : ValuationSubring ℂ} {f f' : ℂ → ℂ}
theorem neighborhood_condition_aeval {κ : Type} {F : ℂ → κ → ℂ} (h : ∀ k, complex_neighborhood_condition r y (F · k)) (P : MvPolynomial κ ℤ) :
    complex_neighborhood_condition r y fun u => aeval (F u) P := by
  refine algebraic_independent_iff_monomials_1.2 ⟨?_, fun u hu => SiegelGeometry.scalar_extension_condition_1.aeval_mem_of_integral_coeffs _ (fun k => (algebraic_independent_iff_monomials_1.1 (h k)).2 u hu) P⟩
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [aeval_C] using analyticOnNhd_const
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p k a => simp only [map_mul, aeval_X]; exact a.mul (h k).1
theorem add_int_mem (e : ℤ) {u : ℂ} (h : u ∈ matrix_point_compatibility) : u + e ∈ matrix_point_compatibility := by simpa [matrix_point_compatibility] using h
theorem neighborhood_condition_int_translate (h : complex_neighborhood_condition r y f) (e : ℤ) : complex_neighborhood_condition r y fun u => f (u + e) := algebraic_independent_iff_monomials_1.2
  ⟨fun u hu => AnalyticAt.comp (g := f) (h.1 _ (add_int_mem e hu)) (by fun_prop), fun u hu => by
    have := (algebraic_independent_iff_monomials_1.1 h).2 _ (add_int_mem e hu)
    rwa [show difference_eq_sum_self_pairings r y (u + e) = difference_eq_sum_self_pairings r y u by unfold difference_eq_sum_self_pairings; rw [SiegelGeometry.number_field_prime_condition_16.ex_eq_of_sub_even e rfl]] at this⟩
theorem eventually_ne_zero_of_rational_growth {q : ℚ} (h : rational_growth_condition f q) : ∀ᶠ u in comap im atTop, f u ≠ 0 :=
  let ⟨_, a, b⟩ := h; (b.eventually_ne a).mono fun _ k => left_ne_zero_of_mul k

variable (pu : valued_intermediate_field_condition_1) (o : valuation_neighborhood_condition r y u₀ O) (h : complex_neighborhood_condition r y f)
include pu o h
theorem valuation_lt_one_iff_limit_zero {c : ℂ} (z : Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 c)) : O.valuation (f u₀) < 1 ↔ c = 0 := by
  refine ⟨fun a => ?_, fun a => valuation_apply_lt_one pu o h (a ▸ z)⟩
  by_cases h0 : f u₀ = 0
  · exact tendsto_nhds_unique_of_eventuallyEq z tendsto_const_nhds ((drop_nonpos_of_zero_direction.eventually eventually_matrix_compatible).mono fun _ => o.2.1 f h h0 _)
  obtain ⟨q, -, b⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩
  exact tendsto_nhds_unique z (tendsto_zero_of_positive_growth b (not_le.1 fun k => a.not_ge
    ((map_one _).ge.trans ((o.2.2 _ _ _ _ (one_analytic_and_order_zero r y).1 h (one_analytic_and_order_zero r y).2 b).2 k))))
theorem eventually_ne_of_injective_fderiv (h0 : f u₀ ≠ 0) : ∀ᶠ u in comap im atTop, f u ≠ 0 := let ⟨_, _, b⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩; eventually_ne_zero_of_rational_growth b
variable (h' : complex_neighborhood_condition r y f') (h0 : f' u₀ ≠ 0)
include h' h0
theorem conv (l : O.valuation (f u₀) ≤ O.valuation (f' u₀)) :
    ∃ c, Tendsto (fun u => f u / f' u) (comap im atTop) (𝓝 c) := by
  by_cases h1 : f u₀ = 0
  · exact ⟨0, tendsto_const_nhds.congr' (eventually_matrix_compatible.mono fun u k => by simp [o.2.1 f h h1 u k])⟩
  obtain ⟨q, -, a⟩ := pu _ r y f h ⟨u₀, o.1, h1⟩
  obtain ⟨q', -, a'⟩ := pu _ r y f' h' ⟨u₀, o.1, h0⟩
  obtain ⟨s, rfl, s0⟩ : ∃ s, q = q' + s ∧ 0 ≤ s :=
    ⟨_, (add_sub_cancel _ _).symm, sub_nonneg.2 ((o.2.2 _ _ _ _ h h' a a').1 l)⟩
  obtain ⟨c, e⟩ : ∃ c, Tendsto (fun u => SiegelGeometry.ex (s * u)) (comap im atTop) (𝓝 c) := by
    rcases s0.eq_or_lt with rfl | s0
    · exact ⟨SiegelGeometry.ex 0, by simpa only [Rat.cast_zero, zero_mul] using tendsto_const_nhds⟩
    refine ⟨0, tendsto_zero_iff_norm_tendsto_zero.2 ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_comap.const_mul_atTop (r := 2 * Real.pi * s) (by positivity))).congr fun t => ?_)⟩
    simp [SiegelGeometry.number_field_prime_condition_16.automorphy_bound_of_finite_cosets, mul_assoc]
  obtain ⟨_, -, a⟩ := a
  obtain ⟨_, b, a'⟩ := a'
  refine ⟨_, ((a.mul e).div a' b).congr fun u => ?_⟩
  rw [Pi.div_apply, Rat.cast_add, add_mul, determinant_product_equations_add, ← div_div, div_mul_cancel₀ _ (ex_pow_succ_ne_zero _), div_div_div_cancel_right₀ (ex_pow_succ_ne_zero _)]
theorem valuation_lt_one_of_tendsto_zero (z : Tendsto (fun u => f u / f' u) (comap im atTop) (𝓝 0)) : O.valuation (f u₀ / f' u₀) < 1 := by
  rw [map_div₀, div_lt_one₀ (O.valuation.pos_iff.2 h0)]
  by_contra! l
  have h1 := O.valuation.pos_iff.1 ((O.valuation.pos_iff.2 h0).trans_le l)
  obtain ⟨c, a⟩ := conv pu o h' h h1 l
  have := valuation_subring_ne_top
  exact zero_ne_one ((zero_mul c).symm.trans (tendsto_nhds_unique_of_eventuallyEq (z.mul a) tendsto_const_nhds
    (((eventually_ne_of_injective_fderiv pu o h h1).and (eventually_ne_of_injective_fderiv pu o h' h0)).mono fun u k => (div_mul_div_cancel₀ k.2).trans (div_self k.1))))
omit h0 in
theorem shift (e : ℤ) : (f u₀ = 0 ↔ f (u₀ + e) = 0) ∧
    (f u₀ / f' u₀ ∈ O → O.valuation (f (u₀ + e) / f' (u₀ + e) - f u₀ / f' u₀) < 1) := by
  have z : ∀ {f}, complex_neighborhood_condition r y f → (f u₀ = 0 ↔ f (u₀ + e) = 0) := fun h => ⟨fun a => o.2.1 _ h a _ (add_int_mem e o.1),
    fun a => by simpa using o.2.1 _ (neighborhood_condition_int_translate h e) a _ (add_int_mem (-e) o.1)⟩
  refine ⟨z h, fun a => ?_⟩
  by_cases h0 : f' u₀ = 0
  · simp [h0, (z h').1 h0]
  have h1 := mt (z h').2 h0
  obtain ⟨c, b⟩ := conv pu o h h' h0 (by rwa [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.2 h0)] at a)
  have := (b.comp (show Tendsto (· + (e : ℂ)) (comap im atTop) (comap im atTop) from tendsto_comap_iff.2
    (tendsto_comap.congr fun u => by simp))).sub b
  rw [sub_self c] at this
  rw [div_sub_div _ _ h1 h0]
  refine (valuation_lt_one_of_tendsto_zero pu o (complex_neighborhood_sub (complex_neighborhood_mul (neighborhood_condition_int_translate h e) h') (complex_neighborhood_mul (neighborhood_condition_int_translate h' e) h)) (complex_neighborhood_mul (neighborhood_condition_int_translate h' e) h')
    (mul_ne_zero h1 h0) (this.congr' ?_) :)
  filter_upwards [eventually_ne_of_injective_fderiv pu o (neighborhood_condition_int_translate h' e) h1, eventually_ne_of_injective_fderiv pu o h' h0] with u k k' using div_sub_div (f (u + e)) (f u) k k'
end

theorem exists_universal_support_polynomial {n l : ℕ} (hl : l.Prime) {A : transform_compatible n ℤ} (h : IsNilpotent (A - 1)) : ∃ k, pow_100 l A ^ l ^ k = 1 := by
  obtain ⟨k, e⟩ := h.map (Int.castRingHom (ZMod l)).mapMatrix
  have := Fact.mk hl
  rcases n with _ | n
  · exact ⟨0, Subsingleton.elim _ _⟩
  replace e := pow_eq_zero_of_le (Nat.lt_pow_self hl.one_lt).le e
  rw [map_sub, map_one, sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow, sub_eq_zero] at e
  exact ⟨k, e⟩

theorem prime_field_condition_of_nondegenerate (hX : RationalBoxApproximation.analytic_differential_condition_7) (pu : valued_intermediate_field_condition_1) : intermediate_valuation_hypothesis_4 := by
  refine fun D C ζ _ m n _ => ⟨0, fun L _ _ _ I T ξ Y J g R 𝒮 Γ r y β e M γ κ u₀ O m₀ l Y' Λ v v' h B o lp eve_101 nil li => ?_⟩
  have definable_formula_forall_of_reindex := local_coordinate_neighborhood_condition hX h B Λ
  rw [show (fun j => Λ.U I.c₀ (R.pt j (exists_rational_matrix_polynomials γ.1 (β u₀)).1)) = _ from funext (valuation_refinement_equivariant h (B.2 _ o.1) γ.1)]
  intro U
  cases t : I.t
  · refine ⟨nofun, fun p => ?_⟩
    have k := eve_101 _ (add_int_mem (-e) o.1)
    rw [show u₀ + (-e : ℤ) + e = u₀ by simp] at k
    obtain ⟨E, a, b⟩ := p (Λ.ι (R.ρ false (γ * M * γ.1⁻¹))) fun P Q => by
      have F := neighborhood_condition_aeval (F := fun u => Sum.elim (β u).2 (Λ.exists_ring_maps_with_nilpotent_images (Λ.ι (R.ρ false γ))⁻¹ (Λ.U I.c₀ (R.pt false (β u).1))))
        (Sum.forall.2 ⟨complex_neighborhood_snd_apply h B, fun a => definable_formula_forall_of_reindex _ _⟩)
      have := shift pu o (F P) (F Q) (-e)
      rwa [show (β (u₀ + _)).2 = _ from (congrArg Prod.snd k).symm, show Λ.exists_ring_maps_with_nilpotent_images _ (Λ.U I.c₀ (R.pt false (β (u₀ + _)).1)) =
        Λ.exists_ring_maps_with_nilpotent_images (Λ.ι (R.ρ false (γ * M * γ.1⁻¹))) (U false) from funext fun a => .symm ((congrFun ((congrArg
          (fun q : EquivariantFiltrationFamily g (Fin m) => Λ.U I.c₀ (R.pt false q.1)) k).trans (valuation_refinement_equivariant h (B.2 _ (add_int_mem (-e) o.1)) M false)) _).trans
            (by simp [iterated_ratio_closure.exists_ring_maps_with_nilpotent_images]))] at this
    obtain ⟨k, c⟩ := exists_universal_support_polynomial lp nil
    obtain ⟨i, c⟩ := exists_pow_eq_self_of_coprime (((lp.coprime_iff_not_dvd.2 a).symm.pow_right k).coprime_dvd_right
      (orderOf_dvd_of_pow_eq_one (x := Λ.red (Λ.ι (R.ρ false (γ * M * γ.1⁻¹)))) (by
        rw [← map_pow, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, conj_pow, map_mul, map_mul, map_pow, Λ.norm_kronecker_eq_mul (R.ρ false M),
          c, mul_one, ← map_mul, mul_inv_cancel, map_one])))
    exact (congrArg (Commute · v) (c.trans (Λ.norm_kronecker_eq_mul _))).mp (b.pow_left i)
  obtain ⟨b, exi_122, evr_100, blm_100⟩ := li t
  have lm : ∀ {j b}, TwoPointTestFunction D (fun u => R.pt j (β u).1) b → C.θ 3 b I.c₀ ≠ 0 → ∀ a, Tendsto (fun t : ℝ =>
      Λ.U I.c₀ (R.pt j (β (t * Complex.I)).1) a) atTop (𝓝 (Λ.U I.c₀ b a)) := fun k z a =>
    (tendsto_along_imaginary_ray hX h B k (Λ.integral_of_derivation_valuation_bounds a)).div ((tendsto_along_imaginary_ray hX h B k ((polynomial_sum_range_bound C).integral_of_derivation_valuation_bounds _)).pow _) (pow_ne_zero _ z)
  have key : ∀ g, Bou_100 Λ U O g ↔ g = Λ.ι (R.ρ true γ * κ * (R.ρ false γ)⁻¹) := fun g => by
    refine (forall_congr' fun a => valuation_lt_one_iff_limit_zero pu o (complex_neighborhood_sub (definable_formula_forall_of_reindex false _) (definable_formula_forall_of_reindex true _))
      ((lm evr_100 exi_122 _).sub (lm blm_100 (theta_ratio_invariant κ evr_100.1 exi_122).1 _))).trans ?_
    rw [lattice_action_inverse_transform κ evr_100.1 exi_122, map_mul, map_mul, map_inv, mul_assoc, ← inv_mul_eq_iff_eq_mul, ← inv_mul_eq_iff_eq_mul, eq_comm]
    exact ⟨fun k => Subtype.ext (Equiv.ext fun ω => Λ.sep b evr_100.1 _ _ fun a => (div_left_inj' (pow_ne_zero _ exi_122)).1
      (sub_eq_zero.1 (k (a, ω)))), fun k a => sub_eq_zero.2 (congrArg (Λ.exists_ring_maps_with_nilpotent_images · (Λ.U I.c₀ b) a) k)⟩
  exact ⟨fun _ => ⟨_, (key _).2 rfl⟩, fun ⟨g, a, b⟩ => by rwa [(key g).1 a, Λ.norm_kronecker_eq_mul] at b⟩

end finite_scale_index.H.E
