import P.LieRepresentationOfAdjointGeneration_M24506
import P.ExistsComputableThetaLevel_M87292
import P.ExistsUniformTraceBound_M20678
import P.IsIntegralOfPrimeLocalTests_M87970
import P.ValuationBoundOfCanonicalData_M92083
set_option autoImplicit false
namespace Sym_100.MatrixDifferential_2
open Matrix Complex Set Filter differential_continuity_condition differential_continuity_condition.OrthogonalCoordinateConditions differential_continuity_condition.ClosedProjectiveEmbedding differential_continuity_condition.intermediate_field_matrix_condition_8 differential_continuity_condition.matrix_descent_1
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation GermExpressionBound Lie power_series_order_ideal arithmeticAction_1 exists_uniform_specialization_bounds exi_130 complex_of_rooted_direction_system finite_type_of_open_fiber_point toR exists_derivation_over_algebraic_extension)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → WittCoordinateLift g → WittCoordinateLift g} {j : G → WittCoordinateLift g → ℂ} {ν : WittCoordinateLift g → ℝ} {τ : WittCoordinateLift g}

theorem one_le_log_norm_discr_sum (τ : WittCoordinateLift g) : 1 ≤ hom_200 τ := le_add_of_nonneg_right (trace_transpose_mul_nonneg _)
theorem abs_period_entry_le (τ : WittCoordinateLift g) (p q : power_series_order_ideal g) : |complex_of_rooted_direction_system τ p q| ≤ hom_200 τ := by
  have := Finset.single_le_sum (f := fun x : power_series_order_ideal g × power_series_order_ideal g => complex_of_rooted_direction_system τ x.1 x.2 ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (p, q))
  rw [hom_200, symplectic_transform_formula, ← sq_abs] at *
  nlinarith [sq_nonneg (|complex_of_rooted_direction_system τ p q| - 1), abs_nonneg (complex_of_rooted_direction_system τ p q)]
theorem inverse_diagonal_bound (h : τ ∈ exi_130 g) (p : power_series_order_ideal g) : finite_type_of_open_fiber_point τ p p ≤ hom_200 τ ∧ (finite_type_of_open_fiber_point τ)⁻¹ p p ≤ hom_200 τ := by
  have e : (finite_type_of_open_fiber_point τ)⁻¹ = -(complex_of_rooted_direction_system τ * J (Fin g) ℝ) := Matrix.inv_eq_right_inv (by
    rw [finite_type_of_open_fiber_point, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (complex_of_rooted_direction_system _), ((SiegelGeometry.coefficient_norm_estimate g).1 _ h).1, neg_one_mul, mul_neg,
      J_squared, neg_neg])
  have b := fun p q => abs_le'.1 (abs_period_entry_le τ p q)
  rw [e, finite_type_of_open_fiber_point]
  rcases p with p | p
  · simpa [Matrix.mul_apply, J, one_apply] using And.intro (b (.inr p) (.inl p)).1 (b (.inl p) (.inr p)).2
  · simpa [Matrix.mul_apply, J, one_apply] using And.intro (b (.inl p) (.inr p)).2 (b (.inr p) (.inl p)).1
theorem chart_bound_le_of_column_choice (δ : GermExpressionBound g) (h : τ ∈ exi_130 g) (p q : power_series_order_ideal g) : |(δ.1 p q : ℝ)| ≤ 2 * (hom_200 τ * hom_200 (arithmeticAction_1 δ.1 τ)) := by
  have m := is_regular_within_at.matrix_action_mem_of_maps_le δ h
  have b := coeff_le_valuation_sum ((SiegelGeometry.coefficient_norm_estimate g).1 _ m).2.2.1 (toR (exists_derivation_over_algebraic_extension δ.1) *ᵥ Pi.single q 1) p
  rw [(quadratic_form_invariant_under_action δ).2 τ h, single_dotProduct, one_mul, mulVec_single_one (finite_type_of_open_fiber_point τ), col_apply,
    show (toR (exists_derivation_over_algebraic_extension δ.1) *ᵥ Pi.single q 1) p = δ.1 p q by simp [toR, exists_derivation_over_algebraic_extension]] at b
  nlinarith [(inverse_diagonal_bound h q).1, (inverse_diagonal_bound m p).2, one_le_log_norm_discr_sum τ, one_le_log_norm_discr_sum (arithmeticAction_1 δ.1 τ)]
theorem residue_bound_le_log_mean_abs (h : τ ∈ exi_130 g) (p q : Fin g) : ‖τ p q‖ ≤ (2 * g + 2) * hom_200 τ ^ 2 := by
  have hY := h.2
  have d : ∀ i, τ.map im i i ≤ hom_200 τ := fun i => by
    have b := (hY.inv.posSemidef.conjTranspose_mul_mul_same (τ.map re)).diag_nonneg (i := i)
    rw [show (τ.map re)ᴴ = τ.map re from h.1.map re] at b
    have c : -(-(τ.map im i i + (τ.map re * (τ.map im)⁻¹ * τ.map re) i i)) ≤ _ := (abs_le'.1 (abs_period_entry_le τ (.inl i) (.inr i))).2
    linarith
  have y : ∀ i k, |τ.map im i k| ≤ 2 * hom_200 τ := fun i k => by
    have b := coeff_le_valuation_sum hY.inv (τ.map im *ᵥ Pi.single k 1) i
    rw [nonsing_inv_nonsing_inv _ hY.det_pos.ne'.isUnit, mulVec_mulVec, nonsing_inv_mul _ hY.det_pos.ne'.isUnit,
      one_mulVec, dotProduct_single, mul_one, mulVec_single_one, col_apply, col_apply] at b
    linarith [d i, d k]
  have x : |τ.map re p q| ≤ g * (hom_200 τ * (2 * hom_200 τ)) := by
    rw [← nonsing_inv_mul_cancel_right (τ.map im) (τ.map re) hY.det_pos.ne'.isUnit, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (hom_200 τ * (2 * hom_200 τ))
      fun k _ => ?_).trans_eq (by simp))
    rw [abs_mul]
    exact mul_le_mul (abs_period_entry_le τ (.inl p) (.inl k)) (y k q) (abs_nonneg _) (zero_le_one.trans (one_le_log_norm_discr_sum τ))
  exact (norm_le_abs_re_add_abs_im _).trans ((add_le_add x (y p q)).trans (by nlinarith [one_le_log_norm_discr_sum τ]))
theorem map_coefficients_of_algebra_compatibility {h : WittCoordinateLift g → ℂ} (hh : h ∈ affine_pullback_mem 𝔥) (h0 : h τ ≠ 0) {T : Set (WittCoordinateLift g)} (hT : T.Finite) :
    τ ∉ T → ∃ f ∈ affine_pullback_mem 𝔥, f τ ≠ 0 ∧ (∀ x, h x = 0 → f x = 0) ∧ ∀ x ∈ T, f x = 0 := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨h, hh, h0, fun _ => id, nofun⟩
  | @insert y T _ _ ih =>
    intro n
    obtain ⟨f, ⟨f1, C, k, f2⟩, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed⟩ := ih fun u => n (.inr u)
    obtain ⟨p, q, b⟩ : ∃ p q, τ p q ≠ y p q := by_contra fun c =>
      n (.inl (Matrix.ext fun p q => by_contra fun z => c ⟨p, q, z⟩))
    refine ⟨fun x => (x p q - y p q) * f x, ⟨(show Differentiable ℂ fun x : Fin g → Fin g → ℂ => x p q - y p q by
      fun_prop).differentiableOn.mul f1, (2 * g + 2 + ‖y p q‖) * C, 2 + k, fun x u => ?_⟩,
      mul_ne_zero (sub_ne_zero.2 b) map_ring_bifiltration_exp_mul_exp, fun x u => mul_eq_zero_of_right _ (lie_bracket_matrix_intertwine x u),
      forall_mem_insert.2 ⟨mul_eq_zero_of_left (sub_self _) _, fun x u => mul_eq_zero_of_right _ (bracket_eq_zero_of_fixed x u)⟩⟩
    rw [norm_mul, pow_add, mul_mul_mul_comm]
    refine mul_le_mul ((norm_sub_le _ _).trans ?_) (f2 x u) (norm_nonneg _) (by positivity)
    linarith [residue_bound_le_log_mean_abs u.1 p q, le_mul_of_one_le_right (norm_nonneg (y p q)) (one_le_pow₀ (n := 2) (one_le_log_norm_discr_sum x))]

theorem size (d : ModularDivisibilityData 𝔥 a j ν) : ∃ (c : ℕ) (u : G → ℝ), Summable u ∧ ∀ γ, ∀ x ∈ exists_uniform_specialization_bounds 𝔥,
    (hom_200 x * hom_200 (a γ x))⁻¹ ^ c ≤ u γ := by
  obtain ⟨G₀, group_action_of_lie_data, up⟩ := d.up
  have mul := fun δ γ x u => (((d.mul x u).2 γ).2 δ).1
  let N : Subgroup G := ⟨⟨⟨{γ | ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, a γ τ = τ}, fun {γ δ} u v x t => by rw [mul γ δ x t, v x t, u x t]⟩,
    fun x t => (d.mul x t).1⟩, fun {γ} u x t => by
      rw [← congrArg (a γ⁻¹) (u x t), ← mul _ _ x t, inv_mul_cancel, (d.mul x t).1]⟩
  have : Finite N := d.ker.to_subtype
  have b : ∀ γ : G, ∃ δ : GermExpressionBound g, ∀ x ∈ exists_uniform_specialization_bounds 𝔥, a γ x = arithmeticAction_1 δ.1 (a ((γ⁻¹ : G) : G ⧸ G₀).out⁻¹ x) := fun γ => by
    obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul G₀ γ⁻¹
    obtain ⟨δ, -, e⟩ := up s s.2
    exact ⟨δ, fun x u => by
      rw [← e _ ((d.mul x u).2 _).1, ← mul _ _ x u, hs, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_left]⟩
  choose δ hδ using b
  choose s hs using QuotientGroup.mk_out_eq_mul N
  have b : ∀ β : G, ∃ C : ℝ, ∀ x ∈ exists_uniform_specialization_bounds 𝔥, hom_200 (a β x) ≤ C * hom_200 x := fun β => by
    obtain ⟨-, ψ, -, e⟩ := d.rat β
    exact (valuation_comparison_of_local_agreement ψ).imp fun C h x u => by rw [hom_200, e x u]; exact h _
  choose C hC using b
  obtain ⟨B, hB⟩ := (finite_range fun q : G ⧸ G₀ => C q.out⁻¹).bddAbove
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ((G ⧸ G₀) × N)
  have r : ∀ γ, 0 ≤ ∑ p : power_series_order_ideal g × power_series_order_ideal g, |((δ γ).1 p.1 p.2 : ℝ)| := fun γ => by positivity
  obtain ⟨m, hm⟩ := exists_summable_inverse_power (fun γ (i : Option (power_series_order_ideal g × power_series_order_ideal g)) => i.elim ((e ((γ⁻¹ : G), s γ) : ℕ) : ℤ)
      fun p => (δ γ).1 p.1 p.2) (fun γ γ' h => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj (e.injective (Fin.ext (Nat.cast_injective (R := ℤ) (congrFun h none))))
      have spe_100 : (δ γ).1 = (δ γ').1 := Matrix.ext fun p q => congrFun h (some (p, q))
      have finite_prime_condition_of_max_valuation_diff : (γ : G ⧸ N) = γ' := QuotientGroup.eq.2 fun x u => by
        rw [mul _ _ x u, hδ γ' x u, ← e1, ← spe_100, ← hδ γ x u, ← mul _ _ x u, inv_mul_cancel, (d.mul x u).1]
      exact mul_right_cancel ((hs γ).symm.trans (by rw [finite_prime_condition_of_max_valuation_diff, hs γ', e2])))
    (fun γ => 1 + ∑ p : power_series_order_ideal g × power_series_order_ideal g, |((δ γ).1 p.1 p.2 : ℝ)|) (k + 1) 1 (fun γ => le_add_of_nonneg_right (r γ)) (by
      rintro γ (_ | p)
      · have : ((e ((γ⁻¹ : G), s γ) : ℕ) : ℝ) ≤ k := Nat.cast_le.2 (Fin.is_lt _).le
        simp only [Option.elim, Int.cast_natCast, Nat.abs_cast]
        nlinarith [r γ, k.cast_nonneg (α := ℝ)]
      · have := Finset.single_le_sum (f := fun p : power_series_order_ideal g × power_series_order_ideal g => |((δ γ).1 p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ p)
        simp only [Option.elim]
        nlinarith [r γ, k.cast_nonneg (α := ℝ)])
  refine ⟨m, _, hm.mul_left ((1 + Fintype.card (power_series_order_ideal g × power_series_order_ideal g) * (2 * B)) ^ m), fun γ x u => ?_⟩
  have p1 := one_le_log_norm_discr_sum x
  have p2 := one_le_log_norm_discr_sum (a γ x)
  have projection_eq_of_bracket_eq_zero := r γ
  have transpose_mul_form_eq_form_mul := Finset.sum_le_card_nsmul Finset.univ (fun p : power_series_order_ideal g × power_series_order_ideal g => |((δ γ).1 p.1 p.2 : ℝ)|)
    (2 * (B * hom_200 x * hom_200 (a γ x))) fun p _ => (chart_bound_le_of_column_choice (δ γ) ((d.mul x u).2 _).1.1 p.1 p.2).trans (by
      rw [← hδ γ x u]
      have := (hC _ x u).trans (mul_le_mul_of_nonneg_right (hB ⟨(γ⁻¹ : G), rfl⟩) (zero_le_one.trans p1))
      gcongr)
  rw [Finset.card_univ, nsmul_eq_mul] at transpose_mul_form_eq_form_mul
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [one_le_mul_of_one_le_of_one_le p1 p2]
theorem exists_exponential_counting_parameters (d : ModularDivisibilityData 𝔥 a j ν) (Γ : Subgroup G) :
    FiniteScaleParameters (exists_uniform_specialization_bounds 𝔥) (fun γ : Γ => a γ) (fun γ => j γ) (fun x => √(ν x)) hom_200 := by
  obtain ⟨C, n, n0, h⟩ := d.nu
  obtain ⟨c, u, hu, h1⟩ := size d
  refine ⟨fun γ x t => ((d.mul x t).2 γ).1, fun x t => (d.mul x t).1, fun γ δ x t => ((d.mul x t).2 δ).2 γ,
    fun γ x t => ?_, fun x t => ⟨Real.sqrt_pos.2 (h x t).1, one_le_log_norm_discr_sum x⟩, ⟨C, 2 * n, by omega, fun x t => ?_⟩,
    c, _, hu.subtype _, fun γ => h1 γ⟩
  · rw [← d.exists_universal_support_polynomial γ x t, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  · rw [pow_mul, Real.sq_sqrt (h x t).1.le]
    exact (h x t).2.2

theorem closed_or_finite_span_obstruction : analytic_derivative_condition_26 := by
  intro cont_diff_at_transition g 𝔥 G _ a j ν d Γ W
  have K := exists_exponential_counting_parameters d Γ
  obtain ⟨C, n, -, hν⟩ := d.nu
  refine ⟨fun ⟨T, t, e⟩ => ⟨⟨T, fun f u => ?_, e⟩, Subset.antisymm ?_
    fun x u => ⟨1, one_mem _, x, u, (d.mul x (e.subset u).1).1.symm⟩⟩, fun ⟨h, e⟩ => ?_⟩
  · obtain ⟨k, f1, -, B, f2⟩ := t u
    refine ⟨f1, 1 + B * C ^ k, n * k, fun x v => ?_⟩
    obtain ⟨evr_100, blm_100, -⟩ := hν x v
    have def_100 := one_le_pow₀ (n := n * k) (one_le_log_norm_discr_sum x)
    have par_102 : 0 < C := pos_of_mul_pos_left (pos_of_mul_pos_left (one_pos.trans_le blm_100)
      (pow_nonneg (zero_le_one.trans (one_le_log_norm_discr_sum x)) _)) evr_100.le
    have auxiliary_height_bound := (le_mul_of_one_le_right (sq_nonneg ‖f x‖) (one_le_pow₀ (n := k) blm_100)).trans (le_of_eq_of_le (by ring)
      (mul_le_mul_of_nonneg_right (f2 x v) (show 0 ≤ C ^ k * hom_200 x ^ (n * k) by positivity)))
    nlinarith [sq_nonneg (‖f x‖ - 1), norm_nonneg (f x)]
  · rintro _ ⟨γ, u, x, v, rfl⟩
    exact e.superset ⟨((d.mul x (e.subset v).1).2 γ).1, fun f b => (t b).elim fun k c => by
      rw [c.2.1 γ u x (e.subset v).1, (e.subset v).2 f b, mul_zero]⟩
  obtain ⟨h1, h2⟩ := closed_iff_separated_by_functions.1 h
  refine closed_iff_separated_by_functions.2 ⟨h1, fun x u z => ?_⟩
  obtain ⟨h, evr_100, blm_100, def_100⟩ := h2 x u z
  obtain ⟨f, ⟨f1, f2⟩, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed⟩ := map_coefficients_of_algebra_compatibility evr_100 blm_100 (((K.fin u).image fun γ : Γ => a γ x).diff (t := {x})) fun v => v.2 rfl
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, ⟨B, mul_106⟩, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := ((K.eval_ne_zero_iff_eventually f2 u map_ring_bifiltration_exp_mul_exp fun γ v v' => bracket_eq_zero_of_fixed _ ⟨⟨γ, v, rfl⟩, v'⟩).and_eventually
    ((K.derivation_coordinate_valuation f2).and (K.exists_exponential_summability f2))).exists
  have ad : SiegelGeometry.SmallRangeSequence 𝔥 x := ⟨u.1, d.sp, u.2.elim fun Y v => (((SiegelGeometry.coefficient_norm_estimate g).1 x u.1).2.2.2.2 Y).1 v.2 ▸ v.1⟩
  refine ⟨_, ⟨k, (cont_diff_at_transition g 𝔥 x ad).2 Γ (mul_le_small_rpow (fun γ : Γ => a γ) (fun γ => j γ) k f) (fun γ => ?_) fun R => ?_,
    fun γ v y t => K.exists_computable_theta_level k ⟨γ, v⟩ t, B ^ 2, fun y t => ?_⟩, shifted_commutator_sandwich_eq_zero, fun y t => ?_⟩
  · exact (DifferentiableOn.comp (g := fun τ : Fin g → Fin g → ℂ => f (of τ)) f1 (differentiableOn_pi.2 fun p =>
      differentiableOn_pi.2 fun q => (d.integral_of_derivation_valuation_bounds γ).2 p q) fun y t => K.mem γ _ t).mul
      (((d.integral_of_derivation_valuation_bounds γ).1.pow k).inv fun y t => pow_ne_zero _ (K.derivation_criterion_of_generators γ t))
  · obtain ⟨w, tez_100, twm_100⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection R
    refine ⟨_, tez_100.mul_right (√(C * R ^ n) ^ k), fun γ y t r => ?_⟩
    obtain ⟨c1, c2, -⟩ := hν y t
    have curve_point_vanishing_of_fiber_hypotheses := zero_le_one.trans (one_le_log_norm_discr_sum y)
    have integer_ring_criterion_of_saturation : 1 ≤ √(ν y) * √(C * R ^ n) := by
      rw [← Real.sqrt_mul c1.le, Real.one_le_sqrt, ← mul_assoc, mul_comm (ν y)]
      exact c2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ curve_point_vanishing_of_fiber_hypotheses r n)
        (pos_of_mul_pos_left (one_pos.trans_le c2) (pow_nonneg curve_point_vanishing_of_fiber_hypotheses _)).le)
    refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) integer_ring_criterion_of_saturation)).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (twm_100 γ y t r) (by positivity)
  · refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (by positivity) (mul_106 y t) 2)
    rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, Real.sq_sqrt (hν y t).1.le]
    rfl
  · exact (tsum_congr fun γ : Γ => div_eq_zero_iff.2 (.inl (lie_bracket_matrix_intertwine _ (def_100 _ (e.subset ⟨γ.1, γ.2, y, t, rfl⟩))))).trans tsum_zero

end Sym_100.MatrixDifferential_2
