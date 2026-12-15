import P.FgAdjoinAndIsTranscendenceBasis_M97268
import P.SquareCornerBounds_M00159
import P.IntegralFieldRealization_M20682
import P.ExistsRingMapsWithNilpotentImages_M62718
import P.ThetaLevelHypotheses_M10256

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.B
attribute [local irreducible] PolynomialMatrix_4.E PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images
open Matrix finite_scale_index
open SiegelGeometry (WittCoordinateLift trace_span_of_paired_scalars congruent_at_prime)
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E Le is_bounded_polynomial_ideal con_101 valuation_comparison_of_relations up exists_alg_hom_of_relations le_expansion)
open PolynomialMatrix_4.U (A)

theorem uniform_genus_bound.mono {n : ℕ} {L : IntegralLieBracket n} {J Γ} {C C' : ℕ → ℕ} (h : uniform_genus_bound L J Γ C) (l : ∀ δ, C δ ≤ C' δ) : uniform_genus_bound L J Γ C' :=
  fun V v => ⟨(h V v).1, fun δ c => let ⟨a, b, d⟩ := (h V v).2 δ c
    ⟨a, b.trans (l δ), fun W w => let ⟨Z, ⟨T, t1, t2⟩, z⟩ := d W w
      ⟨Z, ⟨T, fun f m => (t1 f m).imp fun _ k => ⟨k.1.trans (l δ), k.2⟩, t2⟩, z⟩⟩⟩
theorem SquareCornerBounds.mono {D : IsHypersurfacePresentation} {R R' : ℕ} (h : SquareCornerBounds D R) (l : R ≤ R') : SquareCornerBounds D R' :=
  ⟨h.1.mono l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩,
    h.2.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).trans (Nat.cast_le.2 l)⟩⟩
theorem family_radius_monotone {n g m R R' : ℕ} {L : IntegralLieBracket n} {J} {c : Sym_100.SeparatingFormFamily L J g m} (h : invariant_family_height_axioms c R) (l : R ≤ R') : invariant_family_height_axioms c R' :=
  ⟨h.1.trans l, h.2.1.trans l, fun i a b => log_height_monomials_le_1 (h.2.2.1 i a b) l, fun i a b => log_height_monomials_le_1 (h.2.2.2 i a b) l⟩
theorem exists_common_coordinate_indexing {n R R' : ℕ} {L : IntegralLieBracket n} {J Γ} (h : sta_100 L J Γ R) (l : R ≤ R') : sta_100 L J Γ R' :=
  ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem exists_valuation_comparison_family {κ : Type} {a b : ℕ} {P : MvPolynomial κ ℂ} (h : PolynomialMatrix_4.CommonFormallyEtaleHypersurfaceChart Set.univ a P) (l : a ≤ b) : PolynomialMatrix_4.CommonFormallyEtaleHypersurfaceChart Set.univ b P :=
  ⟨h.1.imp fun _ k => ⟨k.1.trans l, k.2⟩, h.2⟩
theorem adjoint_intertwining_eq {m x k a : ℕ} (uniform_arithmetic_bounds : ContainsSpecialLinear_1 x) (h : A m x k a) (j : ℕ) : A m x (k + 2 * j) (E j a) := by
  induction j with
  | zero => rwa [PolynomialMatrix_4.initial_exponent]
  | succ j ih => rw [add_comm j, ← PolynomialMatrix_4.exp_iterate_add, mul_add, add_comm (2 * 1), ← add_assoc]; exact ih.decode_assignment uniform_arithmetic_bounds
theorem exists_bounded_nonvanishing_multiplier (M y : ℕ) (b : ContainsSpecialLinear_1 y) (l : M ≤ y) (n : ℕ) : A 3 y (3 * n) ((fun δ => ack 8 (δ + M + 3))^[n] y) := by
  induction n with
  | zero => exact A.measure_singleton_eq_zero le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (A.bounded_aeval_of_common_denominator b (Le.add (Le.add (Le.measure_singleton_eq_zero ih) (Le.measure_singleton_eq_zero (A.measure_singleton_eq_zero l))) Le.exists_exponential_counting_parameters)).le_succ_of_le_ack
theorem fin (x : ℕ) : ack 10 (x + 65536 + 400) ≤ ack 12 (x + 1) := by
  have a : x + 12 ≤ ack 12 x := (add_comm x 12).trans_le (add_lt_ack 12 x).le
  refine le_trans ?_ ((ack_le_ack (le_refl 11) a).trans_eq (ack_succ_succ 11 x).symm)
  refine PolynomialMatrix_4.U.ackermann_step_le 10 (y := x + 11) (le_trans ?_ (PolynomialMatrix_4.U.ackermann_step_le 10 (y := x + 10) (add_lt_ack _ _).le))
  refine le_trans ?_ (ack_le_ack (show 3 ≤ 10 by norm_num) le_rfl)
  have := Nat.lt_two_pow_self (n := x)
  rw [ack_three, show 10 + 1 + (x + 10) + 3 = x + 24 by ring, pow_add]
  omega
theorem exists_exponential_counting_parameters {s g R M N q b Δ R' δ : ℕ} (g1 : g ≤ E 8 (s + 65536)) (r : R = E 8 (s + 65536) + E 20 (PolynomialMatrix_4.norm_kronecker_eq_mul g)) (m : M ≤ E 21 R) (n : N ≤ M)
    (bracket_quadratic_form_le : q ≤ R) (evr_100 : b ≤ E 1 M) (d : Δ ≤ E 60 R) (r' : R' ≤ E 60 R) :
    E 1 (2 * q * b * ((fun δ => ack 8 (δ + M + 3))^[g ^ 2 + 2] (Δ * (2 * b * E 1 (δ + R')) + ack 8 (Δ + M + 3)) ^ (g ^ 2 + 2) + 4 ^ g) + R') ≤
      ack 12 (δ + s + 1) := by
  refine le_trans ?_ (fin (δ + s))
  have uniform_arithmetic_bounds : ContainsSpecialLinear_1 (δ + s + 65536) := Nat.le_add_left _ _
  have a0 : A 4 (δ + s + 65536) 16 (E 8 (s + 65536)) := adjoint_intertwining_eq uniform_arithmetic_bounds (A.measure_singleton_eq_zero (k := 0) (by omega)) 8
  have integral_projection_criterion : A 4 (δ + s + 65536) 16 g := g1.trans a0
  have a1 : A 4 (δ + s + 65536) 21 (PolynomialMatrix_4.norm_kronecker_eq_mul g) := A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.norm_group_error_le (Le.measure_singleton_eq_zero (A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.measure_singleton_eq_zero integral_projection_criterion) Le.exists_exponential_counting_parameters)).le_succ_of_le_ack))
  have a2 : A 4 (δ + s + 65536) 63 R := r.trans_le (A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.measure_singleton_eq_zero a0.mono) (Le.measure_singleton_eq_zero (adjoint_intertwining_eq uniform_arithmetic_bounds a1 20))))
  have a3 : A 4 (δ + s + 65536) 183 (E 60 R) := adjoint_intertwining_eq uniform_arithmetic_bounds a2 60
  have am : A 4 (δ + s + 65536) 183 M := (up m).trans a3
  have norm_bound_operator_action : A 4 (δ + s + 65536) 185 b := evr_100.trans (am.decode_assignment uniform_arithmetic_bounds)
  have le_one_sub_inv_mul : A 4 (δ + s + 65536) 186 (ack 8 (Δ + M + 3)) := (A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.add (Le.measure_singleton_eq_zero (d.trans a3)) (Le.measure_singleton_eq_zero am)) Le.exists_exponential_counting_parameters)).le_succ_of_le_ack
  have iterate_two_pow_le_ack : A 4 (δ + s + 65536) 187 (E 1 (δ + R')) := (A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.measure_singleton_eq_zero (A.measure_singleton_eq_zero (by omega))) (Le.measure_singleton_eq_zero (r'.trans a3)))).decode_assignment uniform_arithmetic_bounds
  have l : M + 65536 ≤ ack 8 (Δ + M + 3) := by
    refine le_trans ?_ (PolynomialMatrix_4.U.ackermann_step_le 7 (y := Δ + M + 2) (PolynomialMatrix_4.U.ackermann_step_le 7 (y := Δ + M + 1) (add_lt_ack _ _).le))
    refine le_trans ?_ (ack_le_ack (show 3 ≤ 7 by norm_num) (add_lt_ack _ _).le)
    have := Nat.lt_two_pow_self (n := Δ + M)
    rw [ack_three, show 7 + (7 + 1 + (Δ + M + 1)) + 3 = Δ + M + 19 by ring, pow_add _ _ 19]
    omega
  have iterate_ack_le_higher_ack : A 4 (δ + s + 65536) 189 (Δ * (2 * b * E 1 (δ + R')) + ack 8 (Δ + M + 3)) := A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.mul (Le.measure_singleton_eq_zero
    (d.trans a3.mono)) (Le.mul (Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero norm_bound_operator_action.mono)) (Le.measure_singleton_eq_zero iterate_two_pow_le_ack))) (Le.measure_singleton_eq_zero le_one_sub_inv_mul.mono))
  have i := exists_bounded_nonvanishing_multiplier M (Δ * (2 * b * E 1 (δ + R')) + ack 8 (Δ + M + 3)) (le_trans (by omega) (l.trans (Nat.le_add_left _ _)))
    (le_trans (by omega) (l.trans (Nat.le_add_left _ _))) (g ^ 2 + 2)
  have gg : ∀ k j, Le (j + 3) (ack (4 + 6) (δ + s + 65536 + (16 + k))) (g ^ 2 + 2) := fun k j =>
    Le.add (Le.pow (Le.measure_singleton_eq_zero (integral_projection_criterion.mono (Nat.le_add_right _ _))) Le.exists_exponential_counting_parameters) Le.exists_exponential_counting_parameters
  have a7 := i.trans (A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.measure_singleton_eq_zero iterate_ack_le_higher_ack) (Le.mul Le.exists_exponential_counting_parameters (gg 173 _)))).le_succ_of_le_ack
  exact ((A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.mul (Le.mul (Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero (bracket_quadratic_form_le.trans a2.mono))) (Le.measure_singleton_eq_zero norm_bound_operator_action.mono)) (Le.add (Le.pow (Le.measure_singleton_eq_zero a7)
    (gg 176 _)) (Le.pow Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero integral_projection_criterion.mono)))) (Le.measure_singleton_eq_zero (r'.trans a3.mono)))).decode_assignment uniform_arithmetic_bounds).mono

theorem top (pt : Sym_100.etale_solution_specialization_lift) (on : Sym_100.local_automorphism_compatibility_criterion) : polynomial_filtration_condition_2 := fun uniform_bounds_of_certificates bal maps_ball_of_dense_sphere den sep eval_eq_zero_of_mapped_theta_vanishing eval_extension_eq_map mul is_algebraic_of_trdeg_eq polynomial_of_dehomogenization fib h_arg_9334 integral_coordinate_specialization trace_sum_mul_of_commute analytic_pullback_of_unit_mul reindex_sigma_of_admissible good exists_quadratic_lattice_bound
    n L J₀ Γ s g₀ m₀ c₀ h₀ h₁ h₂ h₃ h₄ => by
  let D : IsHypersurfacePresentation := ⟨n, L, J₀, h₀⟩
  have n0 : SquareCornerBounds D (s + 65536) := ⟨Nat.le_add_left _ _, ⟨h₁.1.trans (Nat.le_add_right _ _), fun i j k => (h₁.2 i j k).trans
    (Nat.cast_le.2 (Nat.le_add_right _ _))⟩, h₄.imp fun _ a => ⟨a.1, fun i => (a.2 i).trans (Nat.cast_le.2 (Nat.le_add_right _ _))⟩⟩
  obtain ⟨g, m, c, q, q0, bracket_quadratic_form_le, cs, block_diagonal_adjoint⟩ := bal D g₀ m₀ c₀ _ n0 (family_radius_monotone h₃ (Nat.le_add_right _ _))
  obtain ⟨y, u, tr, -⟩ := uniform_bounds_of_certificates D _ n0
  choose! τ affine_lie_morphism_of_torsion_fixed using on g _ m _ _ c D.mem
  obtain ⟨R, hR⟩ : ∃ R, R = E 8 (s + 65536) + E 20 (PolynomialMatrix_4.norm_kronecker_eq_mul g) := ⟨_, rfl⟩
  have r1 : E 8 (s + 65536) ≤ R := (Nat.le_add_right _ _).trans_eq hR.symm
  have r2 : E 20 (PolynomialMatrix_4.norm_kronecker_eq_mul g) ≤ R := (Nat.le_add_left _ _).trans_eq hR.symm
  have n1 := n0.mono ((le_expansion 8 _).trans r1)
  have b := n1.1
  have c1 := family_radius_monotone cs r1
  have symmetric_shear_conjugation := good g _ (Nat.factorial_pos _) dvd_rfl
  have exists_finite_level_representatives : (0 : ℝ) < 1 / SiegelGeometry.N.dist_le_of_rare_residue_error g := one_div_pos.2 (by exact_mod_cast SiegelGeometry.N.residue_error_bound_pos g)
  have aeval_eq_zero_iff_of_prime_relation : (1 / SiegelGeometry.N.dist_le_of_rare_residue_error g : ℝ)⁻¹ ≤ R := by rw [one_div, inv_inv]; exact_mod_cast symmetric_shear_conjugation.red.2.2.trans r2
  have pow_100 : ∀ k, exists_uniform_period_matrix_reduction g (E k R) := fun k => ⟨_, exists_finite_level_representatives, PolynomialMatrix_4.le_iterated_bound k aeval_eq_zero_iff_of_prime_relation, fun σ h => (symmetric_shear_conjugation.red.1 σ h).imp fun _ => symmetric_shear_conjugation.red.2.1 _⟩
  obtain ⟨B, evr_100, commuting_span_involution_bound⟩ := maps_ball_of_dense_sphere D g m c R n1 c1 q τ q0 block_diagonal_adjoint affine_lie_morphism_of_torsion_fixed
  obtain ⟨N₀, d1, d2⟩ := den D g m c R n1 c1
  obtain ⟨N, is_compatible_lie_extension, exists_symplectic_action_with_shift, sp⟩ := sep D g m c R n1 c1 (PolynomialMatrix_4.initial_exponent R ▸ pow_100 0) τ affine_lie_morphism_of_torsion_fixed
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * N * PolynomialMatrix_4.norm_kronecker_eq_mul g := ⟨_, rfl⟩
  have M0 : 0 < M := (Nat.mul_pos (Nat.mul_pos three_pos is_compatible_lie_extension) (Nat.factorial_pos _)).trans_eq hM.symm
  have FreeGradedGenerators : M ≤ E 21 R := hM.trans_le (con_101 b (.mul (.mul .exists_exponential_counting_parameters (.measure_singleton_eq_zero exists_symplectic_action_with_shift)) (.measure_singleton_eq_zero (exists_alg_hom_of_relations _ ((le_expansion 20 _).trans r2)))))
  have M2 : ∀ k, E k M ≤ E (k + 21) R := fun k => (PolynomialMatrix_4.bound_mono_right k FreeGradedGenerators).trans_eq (PolynomialMatrix_4.exp_iterate_add _ _ _)
  have dyadic_quadratic_valuation_bound : PolynomialMatrix_4.norm_kronecker_eq_mul g ∣ M := by rw [hM]; exact dvd_mul_left _ _
  obtain ⟨bM, polynomial_size_bound_5⟩ := PolynomialMatrix_4.U.contains_special_linear_of_level_dvd M0 dyadic_quadratic_valuation_bound
  obtain ⟨lv, scaled_matrix_product_expansion, witt_linear_map⟩ := integral_coordinate_specialization g M M0 dyadic_quadratic_valuation_bound
  obtain ⟨combine_algebra_blocks, cg⟩ := mul g M _ lv.1
  obtain ⟨𝒥, exists_rational_intertwiner_of_weight_vanishing⟩ := eval_extension_eq_map D g _ τ B q y u commuting_span_involution_bound tr
  have fx : ∀ v : complex_coordinate_condition D.n ℝ, W.bifiltration_and_deriv_compatibility_of_over 1 *ᵥ v = v := fun v => by rw [show W.bifiltration_and_deriv_compatibility_of_over 1 = 1 from finite_scale_index.L.trace_ratio_one, one_mulVec]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (matrix_transformation_group D.n), ∀ γ, γ ∈ Λ ↔ ∃ δ ∈ trace_span_of_paired_scalars g M, ComplexPeriodPresentation τ γ δ :=
    ⟨(polynomial_differentiation_condition_1.R.IntegralFieldRealization commuting_span_involution_bound 1 ⊓ (trace_span_of_paired_scalars g M).comap (MonoidHom.snd _ _)).map (MonoidHom.fst _ _), fun γ =>
      ⟨by rintro ⟨a, ⟨m, m'⟩, rfl⟩; exact ⟨a.2, m', m.1, fun x hx => m.2.2.2 x ⟨hx, fx x⟩⟩, fun ⟨δ, m', m⟩ =>
        ⟨(γ, δ), ⟨⟨m.1, fun _ _ => one_dvd _, (mul_one _).trans (one_mul _).symm, fun x hx => m.2 x hx.1⟩, m'⟩, rfl⟩⟩⟩
  have lm : CompatibleLieEmbedding τ M Λ := ⟨hΛ, fun δ d x hx x' hx' e => by
    have exists_monic_division_degree_bound : (N : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (by rw [hM]; exact ((dvd_mul_left N 3).mul_right _).mul_left 2)
    obtain k | k := (good g M M0 dyadic_quadratic_valuation_bound).base.symplectic_phase_eq δ d
    · exact sp δ (fun i j => exists_monic_division_degree_bound.trans (k i j)) x hx x' hx' e
    have polynomial_family_relation_of_det_bound := fun x hx => differential_continuity_condition.Top.arithmetic_action_neg SiegelGeometry.nondegenerate_matrix_conditions_hold δ (affine_lie_morphism_of_torsion_fixed x hx).1.1
    obtain ⟨γ, t⟩ := sp ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => exists_monic_division_degree_bound.trans (by
      rw [← dvd_neg, ← Matrix.neg_apply, neg_sub', neg_neg]; exact k i j)) x hx x' hx' (e.trans (polynomial_family_relation_of_det_bound x hx).symm)
    exact ⟨γ, t.1, fun x hx => (t.2 x hx).trans (polynomial_family_relation_of_det_bound x hx)⟩⟩
  have ist_101 := eval_eq_zero_of_mapped_theta_vanishing D g _ τ B q (2 * M ^ 2) (E 22 R) Λ (n1.mono (le_expansion _ _)) commuting_span_involution_bound (pow_100 22) (exists_alg_hom_of_relations _ c1.1) (up evr_100) (exists_alg_hom_of_relations _ (bracket_quadratic_form_le.trans r1))
    (by positivity) (con_101 b (.mul .exists_exponential_counting_parameters (.pow (.measure_singleton_eq_zero FreeGradedGenerators) .exists_exponential_counting_parameters))) (fun γ h => ((hΛ γ).1 h).elim fun _ k => polynomial_differentiation_condition_1.R.algebraic_adjoin_of_dimension_gap k.2.1)
    fun γ δ k t => (hΛ γ).2 ⟨δ, cg δ k, t⟩
  have ad := Sym_100.B.valuation_bound_of_canonical_data SiegelGeometry.exponential_coordinate_list_holds (affine_lie_morphism_of_torsion_fixed _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients)
  obtain ⟨⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, up'⟩ := h_arg_9334 g M _ _ _ lv ad (fib g M _ _ (E 44 R) N₀ _ _ (good g M M0 dyadic_quadratic_valuation_bound) scaled_matrix_product_expansion (up (M2 20)) (M2 23)
    ((exists_quadratic_lattice_bound g _ R b c1.1 exists_finite_level_representatives aeval_eq_zero_iff_of_prime_relation).mono (PolynomialMatrix_4.le_exp_bound_of_le le_rfl)) ad d2 (up d1))
  rw [PolynomialMatrix_4.exp_iterate_add] at ist_101 map_zeta_ratio_inv_action up'
  have exi_122 : 0 < 8 * M ^ 2 * (Fintype.card (SiegelGeometry.FiniteRelationWitnesses g M)).factorial := by positivity
  have blm_100 : 8 * M ^ 2 * (Fintype.card (SiegelGeometry.FiniteRelationWitnesses g M)).factorial ≤ E 1 M := valuation_comparison_of_relations bM (.mul (.mul .exists_exponential_counting_parameters (.pow (.measure_singleton_eq_zero le_rfl) .exists_exponential_counting_parameters))
    (.norm_group_error_le (.hei_100 (by simp) (.pow (.measure_singleton_eq_zero le_rfl) (.add (.measure_singleton_eq_zero polynomial_size_bound_5) (.measure_singleton_eq_zero polynomial_size_bound_5))))))
  have ev : Even (8 * M ^ 2 * (Fintype.card (SiegelGeometry.FiniteRelationWitnesses g M)).factorial) := ((show Even 8 by decide).mul_right _).mul_right _
  generalize 8 * M ^ 2 * (Fintype.card (SiegelGeometry.FiniteRelationWitnesses g M)).factorial = β at combine_algebra_blocks exi_122 blm_100 ev
  have cm : Monotone fun δ => ack 8 (δ + M + 3) := fun _ _ h => ack_le_ack le_rfl (by omega)
  have am : Monotone fun k => E (2 + 44) R * (2 * β * k) + ack 8 (E (2 + 44) R + M + 3) := fun _ _ h => by beta_reduce; gcongr
  have matrix_submodule_bound_combined : 3 ∣ M := by rw [hM]; exact (dvd_mul_right 3 N).mul_right _
  refine uniform_genus_bound.mono (reindex_sigma_of_admissible D Λ Γ _ _ (b.E _) ist_101 (exists_common_coordinate_indexing h₂ (exists_alg_hom_of_relations _ ((Nat.le_add_right _ _).trans ((le_expansion 8 _).trans r1)))) ?_
    (analytic_pullback_of_unit_mul D g m c τ M Λ _ (fun ω => 2 * q * β * (ω + 4 ^ g)) _ affine_lie_morphism_of_torsion_fixed lv lm am
      (fun x => (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by positivity)))
      (is_algebraic_of_trdeg_eq D g m c τ M _ Λ _ β 𝒥 affine_lie_morphism_of_torsion_fixed lv.1 matrix_submodule_bound_combined lm (by omega) exi_122 ev combine_algebra_blocks exists_rational_intertwiner_of_weight_vanishing) (fun k f h => ?_) fun δ V v o =>
        trace_sum_mul_of_commute g M _ _ _ V lv cm (fun x => le_trans (by omega) (lt_ack_right 8 _).le) witt_linear_map determinant_product_equations_of_fintype.1 (((witt_linear_map _ Z map_zeta_ratio_inv_action).2.2 _ determinant_product_equations_of_fintype).imp fun _ k =>
          ⟨fun P p => exists_valuation_comparison_family (k.1 P p) (Nat.le_add_left _ _), k.2⟩) v o))
    fun δ => exists_exponential_counting_parameters cs.1 hR FreeGradedGenerators le_rfl (bracket_quadratic_form_le.trans r1) blm_100 (up le_rfl) (up le_rfl)
  · exact fun _ _ h => Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.pow_le_pow_left (cm.iterate _ (am h)) _) _)
  obtain ⟨w, tez_100, twm_100⟩ := polynomial_of_dehomogenization D g m c τ M _ Λ _ β 𝒥 affine_lie_morphism_of_torsion_fixed lv.1 matrix_submodule_bound_combined lm (by omega) exi_122 ev combine_algebra_blocks exists_rational_intertwiner_of_weight_vanishing k f h
  have e : τ '' projective_line_zero_count D f = {σ ∈ SiegelGeometry.exists_uniform_specialization_bounds c.transfer_derivation_bounds | w σ = 0} := Set.ext fun σ => ⟨by
    rintro ⟨x, hx, rfl⟩
    exact ⟨(affine_lie_morphism_of_torsion_fixed x hx.1).1, (twm_100 x hx.1).2 hx⟩, fun ⟨h1, h2⟩ => by
      obtain ⟨x, hx, o⟩ := pt g _ m _ _ c D.mem σ h1
      obtain rfl : τ x = σ := (SiegelGeometry.coefficient_norm_estimate g).2.1 (affine_lie_morphism_of_torsion_fixed x hx).1.1 h1.1 ((affine_lie_morphism_of_torsion_fixed x hx).2.trans o.2.symm)
      exact ⟨x, (twm_100 x hx).1 h2, rfl⟩⟩
  rw [e]
  exact ⟨(up' _ w tez_100).1, fun Y mixed_anticommutator_eq_scaled_delta y2 h_le_4472 => ((up' _ w tez_100).2 Y mixed_anticommutator_eq_scaled_delta y2 h_le_4472).imp fun _ k => ⟨exists_valuation_comparison_family k.1 (Nat.le_add_right _ _), k.2⟩⟩

end PolynomialMethods.B
