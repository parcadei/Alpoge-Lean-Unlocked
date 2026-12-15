import P.ExistsBoundedCounterexampleCondition_M03609

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.SeparatingLevelCoordinates
open Matrix finite_scale_index.polynomial_differential_condition_15.K
open W (BoundedAlgebraicInteger bounded_complex_family coordinate_set_bound_1 differential_anticommutes_with_action exists_auxiliary_polynomial_degree_bound)

theorem elimination_on_chart_overlap {κ : Type} {a b : κ → ℂ} {i : κ} (n : a i ≠ 0) (h : ∀ l, b l * a i = b i * a l) : a ≠ 0 ∧ ∃ s : ℂ, b = s • a :=
  ⟨fun z => n (congrFun z i), b i / a i, funext fun l => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, h]⟩

theorem lam : continuous_derivative_condition_25 := fun exists_integral_commutator_expansion pr li n => by
  obtain ⟨c₁, li⟩ := li n
  obtain ⟨c, nu⟩ := exists_exponential_counting_parameters n c₁
  refine ⟨c, fun D r M w z Δ exi_145 h_arg_13333 E r' u β Q S B constantZero_1 hβ hQ matrix_transform_bound_mono_1 valuation_int_eq_one_of_not_dvd_1 sp hS => ?_⟩
  obtain ⟨cd, ch⟩ := ex exists_integral_commutator_expansion hβ
  obtain ⟨-, M0, lie_word_functional_list, wei_121, wr'⟩ := E.pos
  have en : differential_anticommutes_with_action D ≤ n := ((Fintype.card_fin _).symm.trans_le (hβ.1.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ))).trans exi_145
  have witt_linear_map := fun J => (pr D M w r z β J M0 lie_word_functional_list E.exists_valuation_comparison_family hβ).1
  have hΔ : Δ * M ^ D.n ^ 2 * w ^ differential_anticommutes_with_action D ≤ (Δ + 1) ^ (1 + n ^ 2 + n) := by
    rw [pow_add, pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul Δ.le_succ ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right Δ.succ_pos
      (Nat.pow_le_pow_left exi_145 2)))) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right Δ.succ_pos en))
  have int_109 : (differential_anticommutes_with_action D + 1) * ((Δ + 1) ^ (1 + n ^ 2 + n) * (differential_anticommutes_with_action D + 1) ^ differential_anticommutes_with_action D * 1) ≤ adjoint_conjugate_bracket_coordinates n Δ :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right n.succ_pos en))))
  have eZ : differential_anticommutes_with_action D + 1 ≤ adjoint_conjugate_bracket_coordinates n Δ := (Nat.le_mul_of_pos_right _ (by positivity)).trans int_109
  have hermitian_coordinate_derivation : Δ + 1 ≤ adjoint_conjugate_bracket_coordinates n Δ := ((Nat.le_self_pow (by omega) _).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans
    ((mul_one _).ge.trans (Nat.le_mul_of_pos_left _ (by omega))))).trans int_109
  obtain ⟨V, complex_coordinate_admissibility, h_loc_14134, hV⟩ := nu Δ B constantZero_1
  obtain ⟨V₀, h_arg_11949, h_arg_8386, h_ne_zero_1096⟩ := nu Δ 0 le_rfl
  generalize adjoint_conjugate_bracket_coordinates n Δ = Z at int_109 eZ hermitian_coordinate_derivation complex_coordinate_admissibility h_arg_11949
  have coordinate_image : w ≤ Z := by omega
  have rZ : r ≤ Z := by omega
  have exi_122 : ∀ V : ℝ, 0 ≤ V → 0 ≤ def_100 n V := fun V h => by unfold def_100 evr_100; positivity
  have h_le_6822 : Z * (Z * Z + 1) + (Z * (Z * Z + 1) + Z * (Z * (Z * (Z * Z)))) ≤ Q := le_trans (Nat.cast_le (α := ℝ).1 (by
    have := exi_122 V₀ h_arg_8386
    rw [add_zero] at h_ne_zero_1096
    push_cast
    exact le_trans (by gcongr) ((le_add_of_nonneg_left (by positivity)).trans h_ne_zero_1096))) hQ
  have mZ : w * (differential_anticommutes_with_action D + 1) + 1 ≤ Z * Z + 1 := by gcongr
  have m0 : 0 < w * (differential_anticommutes_with_action D + 1) + 1 := Nat.succ_pos _
  have h_loc_1966 := Nat.mul_le_mul coordinate_image mZ
  have hermitian_lie_basis_element : w * Z ≤ Z * (Z * Z + 1) := Nat.mul_le_mul coordinate_image ((Nat.le_mul_self Z).trans (Nat.le_succ _))
  choose! t t0 ht using fun y m => (hS y m).1.2
  obtain ⟨I, hI⟩ := E.scalar_eq_zero_of_tangent_relation β hβ _ (analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients (D := D))
  obtain ⟨d, d1, G, g1, ⟨x, hx, g2⟩, lift_compatibility_of_intertwining⟩ := exists_bounded_integral_realization ch E matrix_transform_bound_mono_1 (fun y m => ⟨t0 y m, fun i => W.IntegralLinearIndependence.mono (ht y m i) h_loc_14134⟩) hΔ int_109 (by omega) complex_coordinate_admissibility en hI
    rZ eZ fun J => (witt_linear_map J).1.1
  have mul_ad_eq_zero_of_weights := Nat.mul_le_mul coordinate_image (Nat.mul_le_mul coordinate_image d1)
  have transform_polynomial_pair : ∀ i, D.OrthogonalTripotentDecomposition M _ (u · i) := fun i => (sp _).2 ⟨Pi.single i 1, fun y _ => (single_one_dotProduct i _).symm⟩
  have mollify_support_and_fderiv := E.dim M _ _ _ M0 transform_polynomial_pair valuation_int_eq_one_of_not_dvd_1
  have vanish_of_mul_vec_eq_zero := constantZero_1.trans h_loc_14134
  have commuting_span_involution_bound : ∀ {a : ℕ}, a ≤ Z → (a : ℝ) ≤ V := fun h => (Nat.cast_le.2 h).trans complex_coordinate_admissibility
  have half_support_integral : 1 ≤ V := Nat.cast_one.symm.trans_le (commuting_span_involution_bound (by omega))
  have mem_range_iff_mul_vec_eq : ((w * (differential_anticommutes_with_action D + 1) + 1 : ℕ) : ℝ) ≤ V * V + 1 := (Nat.cast_le.2 mZ).trans (by push_cast; gcongr)
  have eventually_weighted_matrix_condition : ((w * (w * (differential_anticommutes_with_action D + 1) + 1) : ℕ) : ℝ) ≤ V * (V * V + 1) := (Nat.cast_le.2 h_loc_1966).trans (by push_cast; gcongr)
  have h_loc_23216 : (r' : ℝ) ≤ V * V ^ n ^ 2 * (V * (V * V + 1) + 1) ^ n := (Nat.cast_le.2 mollify_support_and_fderiv).trans (by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_succ]
    exact mul_le_mul (mul_le_mul (commuting_span_involution_bound (by omega)) ((pow_le_pow_left₀ (by positivity) (commuting_span_involution_bound (by omega)) _).trans (pow_le_pow_right₀ half_support_integral
      (Nat.pow_le_pow_left exi_145 2))) (by positivity) vanish_of_mul_vec_eq_zero) ((pow_le_pow_left₀ (by positivity) (add_le_add eventually_weighted_matrix_condition le_rfl) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) en)) (by positivity) (by positivity))
  have p1 : 0 ≤ V * (V * (V * evr_100 (n + 2) V + V)) := by unfold evr_100; positivity
  have p2 : B ≤ (V * V + 1) * V := h_loc_14134.trans (le_mul_of_one_le_left vanish_of_mul_vec_eq_zero (le_add_of_nonneg_left (by positivity)))
  have L : ∀ (κ : Type) [Fintype κ] (h g : complex_coordinate_condition D.n ℝ → κ → ℂ) (k' : ℕ), (Fintype.card κ : ℝ) ≤ V ^ (n + 1) →
      w * (w * (differential_anticommutes_with_action D + 1) + 1) + w * k' ≤ Q → (∀ j, lowering_eq_inv_smul_raising M w k' S t (g · j) (def_100 n V) ∧ D.OrthogonalTripotentDecomposition M (w * (w * (differential_anticommutes_with_action D + 1) + 1)) (h · j)) →
      (∀ y ∈ D.X, ∃ i, h y i ≠ 0 ∧ ∀ l, g y l * h y i = g y i * h y l) → (∃ y ∈ D.X, ∃ i, g y i ≠ 0) → ∃ lam : ℂ, lam ≠ 0 ∧
        ∀ y ∈ S, ∀ s : ℂ, (∀ i, BoundedAlgebraicInteger B (s * u y i)) → ∀ j, BoundedAlgebraicInteger ((Δ + B + 2) ^ c) (s * (lam * h y j)) := fun κ _ h g k' a1 a2 a3 le_one_sub_inv_mul ⟨y, hy, i, iterate_two_pow_le_ack⟩ => by
    have e := (Fintype.equivFin κ).symm
    obtain ⟨lam, a, analytic_at_of_local_condition, l1, exists_square_decomposition_of_quartic⟩ := li D r M w z Δ exi_145 h_arg_13333 E _ r' _ u (fun y j => h y (e j)) (fun y j => g y (e j)) (w * k') S _ (exi_122 V vanish_of_mul_vec_eq_zero)
      ⟨matrix_transform_bound_mono_1.1, fun k l => matrix_transform_bound_mono_1.2 k (l.trans a2)⟩ transform_polynomial_pair valuation_int_eq_one_of_not_dvd_1 (fun j => ⟨(a3 _).1.1, (sp _).1 (a3 _).2⟩) (fun y hy => by
        obtain ⟨i, evr_100, blm_100⟩ := le_one_sub_inv_mul y hy
        obtain ⟨i, rfl⟩ := e.surjective i
        exact elimination_on_chart_overlap (i := i) evr_100 fun l => blm_100 _) ⟨y, hy, fun o => iterate_two_pow_le_ack ((congrArg _ (e.apply_symm_apply i)).symm.trans (congrFun o _))⟩
      fun y m => ⟨(hS y m).2.imp_right (Exists.imp fun s => And.imp_right fun k i => W.IntegralLinearIndependence.mono (k i) (p2.trans (le_add_of_nonneg_left p1))),
        fun o => ⟨o, _, pow_ne_zero k' (t0 y m), fun j => (a3 _).1.2 y m⟩⟩
    refine ⟨lam, analytic_at_of_local_condition, fun y m s hs j => ?_⟩
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [exists_square_decomposition_of_quartic y (matrix_transform_bound_mono_1.1 m) j, ← smul_eq_mul, ← dotProduct_smul]
    have := exi_122 V vanish_of_mul_vec_eq_zero
    have := commuting_span_involution_bound (a := Δ) (by omega)
    exact W.IntegralLinearIndependence.mono (dot_singleton_coordinate (l1 j) (u := s • u y) hs) (le_trans (add_le_add h_loc_23216 (add_le_add (by gcongr) h_loc_14134))
      ((le_add_of_nonneg_right (by positivity)).trans hV))
  have matrix_transform_complexity : ∀ y ∈ D.X, ∃ i, z y i ≠ 0 := fun y hy => Function.ne_iff.1 fun o => let ⟨J, blo_104⟩ := E.scalar_eq_zero_of_tangent_relation β hβ y hy
    blo_104 (det_eq_zero_of_column_eq_zero 0 fun j => congrFun o (J j))
  have finite_of_separating_valuations : ∀ i, D.OrthogonalTripotentDecomposition M (w * (w * (differential_anticommutes_with_action D + 1) + 1)) fun y => z y i ^ (w * (differential_anticommutes_with_action D + 1) + 1) := fun i => by
    rw [mul_comm w]; exact orthogonal_decomposition_pow (E.exists_valuation_comparison_family i) _
  obtain ⟨l₁, n₁, h₁⟩ := L (Fin r) (fun y i => z y i ^ (w * (differential_anticommutes_with_action D + 1) + 1)) (fun y i => z y i ^ (w * (differential_anticommutes_with_action D + 1) + 1)) (w * (differential_anticommutes_with_action D + 1) + 1)
    (by rw [Fintype.card_fin]; exact (commuting_span_involution_bound rZ).trans (le_self_pow₀ half_support_integral n.succ_ne_zero)) (by omega) (fun i => ⟨⟨finite_of_separating_valuations i, fun y m => by
      rw [← mul_pow]
      exact W.IntegralLinearIndependence.mono (W.IntegralLinearIndependence.pow (ht y m i) _) ((mul_le_mul mem_range_iff_mul_vec_eq h_loc_14134 constantZero_1 (by positivity)).trans (le_add_of_nonneg_left p1))⟩, finite_of_separating_valuations i⟩)
    (fun y hy => (matrix_transform_complexity y hy).imp fun i o => ⟨pow_ne_zero _ o, fun l => mul_comm _ _⟩) ⟨x, hx, (matrix_transform_complexity x hx).imp fun i o => pow_ne_zero _ o⟩
  obtain ⟨l₂, n₂, h₂⟩ := L (Fin (differential_anticommutes_with_action D + 1) → Fin r) (fun y J => exists_auxiliary_polynomial_degree_bound D β (fun x => z x ∘ J) y ^ w) (fun y J => G J y ^ w) (w * d) (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      exact (pow_le_pow_left₀ (by positivity) (commuting_span_involution_bound rZ) _).trans (pow_le_pow_right₀ half_support_integral (by omega))) (by omega)
    (fun J => ⟨((g1 J).pow w).mono ((mul_le_mul_of_nonneg_right (commuting_span_involution_bound coordinate_image) (by unfold evr_100; positivity)).trans
      (le_add_of_nonneg_right (by positivity))), orthogonal_decomposition_pow (witt_linear_map J) w⟩)
    (fun y hy => (E.scalar_eq_zero_of_tangent_relation β hβ y hy).imp fun J o => ⟨pow_ne_zero _ o, fun J' => by rw [← mul_pow, ← mul_pow, lift_compatibility_of_intertwining J' J y hy]⟩)
    ⟨x, hx, I, pow_ne_zero _ g2⟩
  refine ⟨l₂ / l₁, hβ, div_ne_zero n₂ n₁, S, matrix_transform_bound_mono_1, fun y m => ?_⟩
  obtain ⟨-, s, s0, hs⟩ := (hS y m).2
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (s * l₁) m0
  refine ⟨l, fun o => mul_ne_zero s0 n₁ (by rw [← hl, o, zero_pow m0.ne']), fun i => coordinate_derivative_of_simple_root m0 (by positivity) ?_, fun J => ?_⟩
  · rw [mul_pow, hl, mul_assoc]
    exact h₁ y m s hs i
  · rw [hl, mul_assoc, ← mul_assoc l₁, mul_div_cancel₀ _ n₁]
    exact h₂ y m s hs J

end finite_scale_index.polynomial_differential_condition_15.SeparatingLevelCoordinates
