import P.ReductionOfEvenThetaRelations_M01942
import P.ReductionBounds_M55320

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 3000
namespace PolynomialMethods.number_field_polynomial_bound
open finite_scale_index

theorem polynomial_group_of_period_space {S : DerivationEmbeddingInvariance} {D : IsHypersurfacePresentation} {n R : ℕ} (h : period_function_space_2 S D n R) : polynomial_group_condition S D n R := by
  obtain ⟨c, l, r, z, hz, -⟩ := h
  refine ⟨c, l, r, z, fun D ι X M a b c d e f => ?_⟩
  obtain ⟨⟨w, h1, h2, h3⟩, h4⟩ := hz D ι X M a b c d e f
  exact ⟨⟨w, h1, h2⟩, fun Ξ h_loc_23822 => let ⟨s, 𝔇, _, _, h5, _⟩ := h3 Ξ h_loc_23822; ⟨s, 𝔇, h5⟩, h4⟩
theorem iterate_ack_six_le_ack_eight {R : ℕ} (b : ContainsSpecialLinear_1 R) : (ack 6)^[T.arithmetic_function_family_of_intertwining 8] R ≤ ack 8 R := by
  have t : ∀ c, (ack 6)^[c] R ≤ ack 7 (R + c) := fun c => by
    induction c with
    | zero => exact (lt_ack_right 7 R).le
    | succ c h => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right 6 h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := R) (by unfold ContainsSpecialLinear_1 at b; omega)
  have p : T.arithmetic_function_family_of_intertwining 8 ≤ 2 ^ r := le_trans (by norm_num [T.arithmetic_function_family_of_intertwining]) (Nat.pow_le_pow_right two_pos (show 2700 ≤ r by unfold ContainsSpecialLinear_1 at b; omega))
  have q := @Nat.lt_two_pow_self r
  rw [ack_succ_succ]
  refine (t _).trans (ack_mono_right 7 (le_trans ?_ (ack_mono_left r (show 3 ≤ 7 + 1 by decide))))
  generalize T.arithmetic_function_family_of_intertwining 8 = x at p
  show _ ≤ ack 3 r
  rw [ack_three, pow_add]; omega
theorem exists_quartic_duplication_matrix (ty : indexed_polynomial_row.linearized_chart_valuation_condition) (el : indexed_polynomial_row.hypersurface_size_condition_1) (analytic_polynomial_of_matrix_bounds : E.graded_fraction_analytic_polynomial_bound) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (aut : SiegelGeometry.F.zilber_pink_height_bound_13) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (up : indexed_polynomial_row.polynomial_differentiation_condition) (exists_valuation_comparison_family : indexed_polynomial_row.differential_polynomial_condition_5)
    (fr : continuous_measure_condition) {F : ℕ → ℕ} (g : GradedFractionGenerators F) (differential_generating_system_2 : ∀ R, ack 8 R ≤ F R) {S : DerivationEmbeddingInvariance} {D D' : IsHypersurfacePresentation} {R : ℕ} (cr : polynomial_differentiation_condition_1.has_valuation_pullback_bounds D) (a : ReductionBounds D R) (b : ReductionBounds D' R)
    (exists_rational_intertwiner_of_weight_vanishing : ∀ n R', R ≤ R' → D.n ≤ n → n ≤ R' → polynomial_group_condition S D n (F R')) :
    ∃ n ≤ F R, ∀ j R', R ≤ R' → j ≤ R' → general_linear_norm_condition (mem_succ_of_bounded_iteration F R') (indexed_matrix_family D D' n j) := by
  let _ : T.Sc := ⟨ack 6, ack_mono_right 6, fun _ => le_rfl⟩
  let _ : T.Sized_1 IsHypersurfacePresentation := ⟨fun X => .reindex_bounded_family (ReductionBounds X)⟩
  have : X.ReductionBounds := ⟨fun X R (h : ∃ r ≤ R, ReductionBounds X r) => h.elim fun _ h => ⟨h.2.sz.1.trans h.1, fun i j k =>
    (Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 ((h.2.sz.2 i j k).trans h.1))⟩⟩
  have e : ∀ R', R ≤ R' → T.complex_scalar_tuple_condition (T.arithmetic_function_family_of_intertwining 8) R' ≤ F R' := fun R' l => (iterate_ack_six_le_ack_eight (le_trans a.exi_138 l)).trans (differential_generating_system_2 R')
  have i : ∀ x, x ≤ F x := fun x => (lt_ack_right 8 x).le.trans (differential_generating_system_2 x)
  obtain ⟨c₁, l, h⟩ := (finitary_prime_condition.reduction_of_even_theta_relations ty (fun X => .reindex_bounded_family (el X) fun R (h : ∃ r ≤ R, ReductionBounds X r) => h.elim fun _ h =>
      h.2.number_field_property_of_siegel.imp fun _ x => ⟨x.1.trans (h.1.trans (T.le_expanded_bound_of_level_le _ _)), x.2⟩)
    (finitary_prime_condition.Ab.finite_scale_prime_bound cn up exists_valuation_comparison_family fun n s => ⟨n * n * s + n + (n.factorial + 2 * n + (1 + n ^ 2 + 3 * n ^ 2)), (fr n).2.2.2.2 s⟩) analytic_polynomial_of_matrix_bounds lie_normalizer_reduction_1 aut S
    D D' cr).differential_elimination_bound (R := R) ⟨⟨R, le_rfl, a⟩, R, le_rfl, b⟩
  obtain ⟨c, k, r, z, w⟩ := exists_rational_intertwiner_of_weight_vanishing (max D.n c₁) (F R) (i R) (le_max_left _ _) (max_le (a.sz.1.trans (i R)) (le_trans l (e R le_rfl)))
  obtain ⟨n, l, h⟩ := (h c r z fun D ι Y M s k => w D ι Y M s (k.trans (le_max_right _ _))).differential_elimination_bound (R := R) ⟨⟨R, le_rfl, a⟩, R, le_rfl, b⟩
  refine ⟨n, le_trans l (e R le_rfl), fun j R' p q => ?_⟩
  have u := (i R').trans (i _)
  exact ((h j).differential_elimination_bound (R := F (F R')) ⟨⟨⟨⟨R, p.trans u, a⟩, R, p.trans u, b⟩, k.trans (g.mono (g.mono p))⟩, q.trans u⟩).imp fun c x =>
    ⟨le_trans x.1 ((e _ (p.trans u)).trans (Function.monotone_iterate_of_id_le i (by decide : 3 ≤ 99) R')), x.2⟩
end PolynomialMethods.number_field_polynomial_bound
