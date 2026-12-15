import P.TrdegOfIndependentCoordinatePolynomial_M51061
import P.EventuallyBoundedFamilyRelationOfMemAd_M40728
import P.ExistsBoundedAnnihilatorOfAeval_M58032
import P.NormalizedCoeffAutomorphism_M49642

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.K
open MvPolynomial Finset SiegelGeometry SiegelGeometry.scalar_extension_condition_1 is_admissible_matrix is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation Matrix
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E Le)
open is_admissible_matrix.galois_equivariant_correspondence_growth (tendsto_padic_of_pow_dvd_sub)
open SiegelGeometry.holds_for_admissible_forms (right_index_finset)
open differentiable_map_condition_3 (total_degree_aeval_le_sq)

variable {g r M : ℕ}

theorem exists_nonvanishing_theta (h2 : 2 ∣ M) (h : 0 < M) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (z : Fin g → ℂ) : ∃ c, tendsto_padic_of_pow_dvd_sub M τ c z ≠ 0 := by
  obtain ⟨q, rfl⟩ := h2
  obtain ⟨m, hm⟩ := is_admissible_matrix.CompatibleRealComplexCoordinates.scaled_derivative_ne_zero hτ ((((2 * q : ℕ) : ℂ))⁻¹ • number_field_prime_condition_16.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero 0) z
  rw [← is_admissible_matrix.CompatibleRealComplexCoordinates.mat_110 (by omega)] at hm
  obtain ⟨p, k, -, e⟩ := is_admissible_matrix.CompatibleRealComplexCoordinates.dist_le_of_rare_residue_error h (0 + (q : ℤ) • m)
  rw [is_admissible_matrix.CompatibleRealComplexCoordinates.filtered_prime_power_of_ratios]
  exact ⟨p, right_ne_zero_of_mul ((e τ z).symm.trans_ne hm)⟩

theorem torsion_level_bound (h4 : 4 ∣ M) (h : 0 < M) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (h0 : ∀ c, is_admissible_matrix.co M T (none, c) = number_field_evaluation_estimate M (local_component_lifting T) c)
    {N d : ℕ} (is_compatible_lie_extension : 0 < N) (hz : galois_equivariant_correspondence_growth.dou_100 M ^ N = 1) (hd : N + 4 + 2 ^ (g + g) ≤ d) {s : ℂ} (s0 : s ≠ 0)
    {S : Option (is_admissible_complex_matrix g r M) → ℂ} (S0 : S none = galois_equivariant_correspondence_growth.dou_100 M) (S1 : ∀ k, S (some k) = s * is_admissible_matrix.co M T k) (p : right_index_finset r)
    (e : p.1.1 ≠ p.1.2) : (∃ c, S (some (some p, c)) ≠ 0) ∧ ∃ t ≠ 0, ∀ c,
      ∃ A Q : MvPolynomial (Option (Fin 3 × FiniteRelationWitnesses g M)) ℤ, ClosedProjectiveEmbedding A d (2 ^ d) ∧ ClosedProjectiveEmbedding Q d (2 ^ d) ∧ aeval (S ∘ exi_200 p) A ≠ 0 ∧
        t * (S (some (some p, c)) * aeval (S ∘ exi_200 p) A) = aeval (S ∘ exi_200 p) Q := by
  have h2 : 2 ∣ M := .trans ⟨2, rfl⟩ h4
  have d0 := le_of_add_le_left hd
  have hτ : local_component_lifting T ∈ exi_130 g := hT.2
  have v0 : ∀ c, S (exi_200 p (some (0, c))) = s * number_field_evaluation_estimate M (local_component_lifting T) c := fun c => (S1 _).trans (congrArg _ (h0 c))
  have v : ∀ o c, S (some (o, c)) = s * (tendsto_padic_of_pow_dvd_sub M (local_component_lifting T) c (nonpos_of_binary_coordinates T o) * ex (coordinate_weight_eq_one T o)) := fun o c => by rw [S1, coefficient_eq_mul_exp hT.1]
  have v1 : ∀ c, S (exi_200 p (some (1, c))) = _ := v (some ⟨(p.1.1, p.1.1), le_rfl⟩)
  have v2 : ∀ c, S (exi_200 p (some (2, c))) = _ := v (some ⟨(p.1.2, p.1.2), le_rfl⟩)
  have v3 := v (some p)
  have le_mul_pow_succ_of_div_le : S (exi_200 p none) = galois_equivariant_correspondence_growth.dou_100 M := S0
  rw [show nonpos_of_binary_coordinates T (some p) = nonpos_of_binary_coordinates T (some ⟨(p.1.1, p.1.1), le_rfl⟩) + nonpos_of_binary_coordinates T (some ⟨(p.1.2, p.1.2), le_rfl⟩) by
    rw [nonpos_of_binary_coordinates, nonpos_of_binary_coordinates, nonpos_of_binary_coordinates, ← mulVec_add]
    refine congrArg _ (_root_.funext fun j => ?_)
    by_cases a : j = p.1.1
    · simp [valuation_nat_eq_one_of_comap_eq, is_admissible_matrix.exi_110, a, e]
    · simp [valuation_nat_eq_one_of_comap_eq, is_admissible_matrix.exi_110, a]] at v3
  have x := fun o => number_field_prime_condition_16.ex_pow_succ_ne_zero (coordinate_weight_eq_one T o)
  have x1 := x (some ⟨(p.1.1, p.1.1), le_rfl⟩)
  have deformed_anticommutator := x (some ⟨(p.1.2, p.1.2), le_rfl⟩)
  have cubic_parameter_bound := x (some p)
  clear x v
  generalize ex (coordinate_weight_eq_one T (some p)) = exi_119, ex (coordinate_weight_eq_one T (some ⟨(p.1.1, p.1.1), le_rfl⟩)) = l1,
    ex (coordinate_weight_eq_one T (some ⟨(p.1.2, p.1.2), le_rfl⟩)) = exists_square_decomposition_of_quartic, nonpos_of_binary_coordinates T (some ⟨(p.1.1, p.1.1), le_rfl⟩) = z,
    nonpos_of_binary_coordinates T (some ⟨(p.1.2, p.1.2), le_rfl⟩) = w at *
  obtain ⟨b, hb⟩ := exists_nonvanishing_theta h2 h hτ (z - w)
  obtain ⟨q, hq, -⟩ := is_admissible_matrix.CompatibleRealComplexCoordinates.exists_multiple_of_eigenvalue_mem h4 h hτ 0
  refine ⟨(exists_nonvanishing_theta h2 h hτ (z + w)).imp fun c a => (v3 c).trans_ne (mul_ne_zero s0 (mul_ne_zero a cubic_parameter_bound)),
    2 ^ g * tendsto_padic_of_pow_dvd_sub M (local_component_lifting T) b (z - w) * (s * l1 ^ 2 * exists_square_decomposition_of_quartic ^ 2 / exi_119), mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) hb)
      (div_ne_zero (mul_ne_zero (mul_ne_zero s0 (pow_ne_zero _ x1)) (pow_ne_zero _ deformed_anticommutator)) cubic_parameter_bound), fun c => ?_⟩
  obtain ⟨u, hu, u1⟩ := is_admissible_matrix.CompatibleRealComplexCoordinates.exists_multiple_of_eigenvalue_mem h4 h hτ (is_admissible_matrix.CompatibleRealComplexCoordinates.relation_idempotent_presentation c + is_admissible_matrix.CompatibleRealComplexCoordinates.relation_idempotent_presentation b + is_admissible_matrix.CompatibleRealComplexCoordinates.relation_idempotent_presentation q)
  obtain ⟨n, y, hy⟩ := is_admissible_matrix.CompatibleRealComplexCoordinates.complex_matrix_index_condition g M h4 h c b q u fun i => by
    have := u1 i
    simp only [Pi.add_apply, is_admissible_matrix.CompatibleRealComplexCoordinates.relation_idempotent_presentation] at this
    omega
  refine ⟨X (some (0, q)) * X (some (0, u)), ∑ η, X none ^ (n η % N) * (X (some (1, y η 0)) * X (some (1, y η 1)) *
    X (some (2, y η 2)) * X (some (2, y η 3))), ((ClosedProjectiveEmbedding.X _).mul (ClosedProjectiveEmbedding.X _)).mono (by omega) (by
      rw [mul_one]; exact one_le_pow₀ one_le_two), (ClosedProjectiveEmbedding.pol_100 univ (D := d) (B := 1) fun η _ => (((ClosedProjectiveEmbedding.X _).pow _).mul
      ((((ClosedProjectiveEmbedding.X _).mul (ClosedProjectiveEmbedding.X _)).mul (ClosedProjectiveEmbedding.X _)).mul (ClosedProjectiveEmbedding.X _))).mono (by have := Nat.mod_lt (n η) is_compatible_lie_extension; omega) (by simp)).mono
      le_rfl ?_, ?_, ?_⟩
  · rw [mul_one]
    have : (univ : Finset (power_series_order_ideal g → Fin 2)).card ≤ 2 ^ d :=
      le_trans (le_of_eq (by simp)) ((le_of_add_le_right hd).trans Nat.lt_two_pow_self.le)
    exact_mod_cast this
  · simp only [map_mul, aeval_X, Function.comp_apply, v0]
    exact mul_ne_zero (mul_ne_zero s0 hq) (mul_ne_zero s0 hu)
  · simp only [map_sum, map_mul, map_pow, aeval_X, Function.comp_apply, v0, v1, v2, v3, le_mul_pow_succ_of_div_le, ← pow_eq_pow_mod _ hz]
    have := congrArg (s ^ 4 * l1 ^ 2 * exists_square_decomposition_of_quartic ^ 2 * ·) (hy _ hτ z w)
    simp only [mul_sum] at this
    refine Eq.trans (by field_simp) (this.trans (sum_congr rfl fun η _ => by ring))

theorem twice_card_right_index (n : ℕ) : 2 * Fintype.card (right_index_finset n) = n * (n + 1) := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin n)), Sym2.card, Nat.choose_two_right, Fintype.card_fin,
    Nat.add_sub_cancel, mul_comm (n + 1), Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd]

def polynomial_derivative_condition_3 : Prop := ∀ g M b, PolynomialMatrix_4.Num_100 g M b → ∀ c₀ : FiniteRelationWitnesses g M, ∀ τ ∈ exi_130 g, number_field_evaluation_estimate M τ c₀ ≠ 0 → ∃ p ∈ exi_130 g,
  number_field_evaluation_estimate M p c₀ ≠ 0 ∧ ∃ j : right_index_finset g → FiniteRelationWitnesses g M, AlgebraicIndependent ℚ (tangent_minor_cross_identity M c₀ p ∘ j)

theorem exists_specialization_of_independent {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) (r : ℕ) : ∃ T ∈ theta_coordinate_value_pow_four_transform g r, local_component_lifting T = τ := by
  have e : local_component_lifting ((fromBlocks τ 0 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm : WittCoordinateLift (g + r)) = τ := by
    ext i j; simp [local_component_lifting]
  exact ⟨_, ⟨(IsSymm.fromBlocks h.1 transpose_zero isSymm_zero).submatrix _, (congrArg (· ∈ exi_130 g) e).mpr h⟩, e⟩

theorem polynomial_matrix_of_admissible (exists_congruent_lift_of_small_coordinates : square_corner_number_field_polynomial_condition) (cut : PolynomialMatrix_4.Q.polynomial_analytic_condition) (gp : polynomial_derivative_condition_3) (dq : weighted_degree_sequence_condition.valuation_extension_condition_22) (scaled_det_eq_of_mem_span : is_admissible_matrix.analytic_continuity_condition_1) (cl : is_admissible_matrix.intermediate_field_matrix_condition_8) (rk : is_admissible_matrix.weierstrass_rational_function_3)
    (gc : is_admissible_matrix.conjugate_lift_and_filtered_expansion) (evr_100 : is_admissible_matrix.vector_submodule_of_matrix) : finite_polynomial_family_for_frames := by
  intro g M lv r R exists_common_period_mod_ideal c₀
  classical
  have G := exists_congruent_lift_of_small_coordinates g M lv
  have period_function_space := G.pure.1.1
  by_cases h0 : ∃ T ∈ theta_coordinate_value_pow_four_transform g r, is_admissible_matrix.co M T c₀ ≠ 0
  swap
  · exact ⟨{1}, fun _ h => ⟨mem_singleton.1 h ▸ ClosedProjectiveEmbedding.tendsto_of_flat_valuation_transfer.mono (Nat.zero_le _) (one_le_pow₀ one_le_two),
      fun T a b => absurd ⟨T, a, b⟩ h0⟩, fun x h => absurd (h 1 (mem_singleton_self _)) (by simp)⟩
  obtain ⟨T₀, t1, t2⟩ := h0
  obtain ⟨𝔭, -, hp⟩ := (scaled_det_eq_of_mem_span g r).2.1
  obtain ⟨-, ⟨T, hT, c1, c2⟩, -, curve_point_vanishing_of_fiber_hypotheses⟩ := cl g r M _ _ G.good 𝔭 T₀ (hp T₀ t1).1
  rw [(hp T₀ t1).2.1] at hT c2 curve_point_vanishing_of_fiber_hypotheses
  rw [(hp T₀ t1).2.2] at c1
  have M0 := period_function_space.localized_indicator_weight_sub_eq
  have h4 : 4 ∣ M := period_function_space.field_tower_polynomial_criterion.2.1
  have is_compatible_lie_extension : 0 < 8 * M ^ 2 := by positivity
  have hz : galois_equivariant_correspondence_growth.dou_100 M ^ (8 * M ^ 2) = 1 := by
    rw [galois_equivariant_correspondence_growth.dou_100, show (8 * M ^ 2 : ℂ) = (8 * M ^ 2 : ℕ) by simp, ex, ← Complex.exp_nat_mul, mul_left_comm,
      mul_one_div_cancel (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne'), mul_one, Complex.exp_two_pi_mul_I]
  have nu : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ c, is_admissible_matrix.co M T (none, c) = number_field_evaluation_estimate M (local_component_lifting T) c := fun T a c =>
    (((evr_100 g r).1 T a).2.2.2 M (none, c)).2
  obtain ⟨s, s0, hs⟩ := exists_scaled_polynomial_relation c2 (mem_algebraicClosure_iff.2 (.of_pow is_compatible_lie_extension (hz ▸ isAlgebraic_one)) : galois_equivariant_correspondence_growth.dou_100 M ∈ F.Alg_100)
  have ind : ∀ {σ : Type} [Fintype σ] (k : is_admissible_complex_matrix g r M) (j : σ → is_admissible_complex_matrix g r M), ∀ T' ∈ theta_coordinate_value_pow_four_transform g r, is_admissible_matrix.co M T' k ≠ 0 →
      (AlgebraicIndependent ℚ fun i => is_admissible_matrix.co M T' (j i) / is_admissible_matrix.co M T' k) →
        AlgebraicIndependent ℚ fun o : Option σ => s * is_admissible_matrix.co M T (o.elim k j) := fun {σ} _ k j T' a b c => by
    obtain ⟨t, ht⟩ := exists_independent_scaled_extension c
    refine algebraic_independent_of_relations (fun f v => ?_) ht
    have := hs (rename (fun o : Option σ => some (o.elim k j)) f) (by rw [aeval_rename]; exact v) T' a (t / is_admissible_matrix.co M T' k)
    rw [aeval_rename] at this
    exact (congrArg (aeval · f) (_root_.funext fun o => by cases o <;> simp [b, div_mul_eq_mul_div, mul_div_assoc])).trans this
  obtain ⟨q, bracket_quadratic_form_le, -⟩ := is_admissible_matrix.CompatibleRealComplexCoordinates.exists_multiple_of_eigenvalue_mem h4 M0 hT.2 0
  have definable_formula_exists_arrays := (nu T hT q).trans_ne bracket_quadratic_form_le
  have eva_104 : is_admissible_matrix.co M T ≠ 0 := fun e => definable_formula_exists_arrays (congrFun e _)
  obtain ⟨j, hj⟩ := ((rk _ _ F.Alg_100 _ _ eva_104 eva_104).1 _ definable_formula_exists_arrays _).1 c1.ge
  have ist_101 := differential_continuity_condition_7.indexed_substitution_condition.card_independent_le_degree_bound (fun o : Option (is_admissible_complex_matrix g r M) => o.elim (galois_equivariant_correspondence_growth.dou_100 M) fun k => s * is_admissible_matrix.co M T k)
    (fun o : Option _ => some (o.elim (none, q) j)) (ind _ j T hT definable_formula_exists_arrays (hj.restrictScalars (algebraMap ℚ F.Alg_100).injective))
  obtain ⟨τ, p1, p2, f, hf⟩ := gp g M _ period_function_space q _ hT.2 bracket_quadratic_form_le
  obtain ⟨T', projection_eq_of_bracket_eq_zero, rfl⟩ := exists_specialization_of_independent p1 r
  have ite_101 := ind (none, q) (fun i => (none, f i)) T' projection_eq_of_bracket_eq_zero ((nu T' projection_eq_of_bracket_eq_zero q).trans_ne p2) (by simp only [nu T' projection_eq_of_bracket_eq_zero]; exact hf)
  have hR := period_function_space.exi_138.mono exists_common_period_mod_ideal.1
  have l := fun j n (h : n ≤ 65536) => Le.bounded_projection_nat_cast (j := j) (R := R) h
  have a := fun j n (h : n ≤ R) => Le.measure_singleton_eq_zero (j := j) h
  have g1 : g ≤ R := le_of_add_le_left exists_common_period_mod_ideal.2
  have r1 : r ≤ R := le_of_add_le_right exists_common_period_mod_ideal.2
  have n0 : Le 5 R (8 * M ^ 2 + 4 + 2 ^ (g + g)) := (((l 2 8 (by norm_num)).mul ((a 0 M (period_function_space.le.1.trans exists_common_period_mod_ideal.1)).pow
    (l 0 2 (by norm_num)))).add (l 3 4 (by norm_num))).add ((l 1 2 (by norm_num)).pow ((a 0 g g1).add (a 0 g g1))).mono
  have n1 := PolynomialMatrix_4.valuation_comparison_of_relations hR (((l 5 1 (by norm_num)).add n0).add n0.mono).mono
  have power_growth_estimate_of_le_pow := PolynomialMatrix_4.valuation_comparison_of_relations hR (((((a 0 r r1).mul (a 0 r r1)).add (l 1 1 (by norm_num))).mul
    (a 2 _ (period_function_space.le.2.trans exists_common_period_mod_ideal.1))).add (l 3 1 (by norm_num))).mono
  have polynomial_bound_by_sixth_power : E 5 (E 2 (E 1 R)) ≤ E 9 R := by rw [PolynomialMatrix_4.exp_iterate_add, PolynomialMatrix_4.exp_iterate_add]; exact PolynomialMatrix_4.exp_bound_mono (by norm_num) R
  have eight_mul_sq_le_add_three_cube := exists_common_period_mod_ideal.1.trans (PolynomialMatrix_4.le_expansion 1 R)
  have mixed_sum_le_cube : 65536 ≤ E 9 R := hR.E 9
  have tendsto_inv_pow_at_top_zero := period_function_space.derivation_comparison_of_transcendence_basis
  have r2 := G.rel
  obtain ⟨𝓔, e1, e2⟩ := exists_maximal_degree_family cut (fun o : Option (is_admissible_complex_matrix g r M) => o.elim (galois_equivariant_correspondence_growth.dou_100 M) fun k => s * is_admissible_matrix.co M T k) (hR.E 1) (by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_option]
    refine le_trans (Nat.succ_le_succ (Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans_eq (by simp)))
      (le_of_eq (by simp [two_mul])))) power_growth_estimate_of_le_pow) fun L _ _ _ y hy => (root_of_unity_specialization (g := g) (f := fun o : Option (right_index_finset g) => o.elim q f)
      (by convert ite_101 using 2 with o; cases o <;> rfl) is_compatible_lie_extension (by generalize 2 ^ (g + g) = t at n1; omega) hz
      (fun c => (tendsto_inv_pow_at_top_zero fun o => o.elim c fun o => o.elim q f).imp fun P v => ⟨v.1, closed_projective_embedding_mono_1 v.2.1 eight_mul_sq_le_add_three_cube, by
        simp only [Option.elim_some, nu T hT]; exact v.2.2 _ hT.2 s⟩)
      (fun o c => (r2 (fun o => o.elim q f) c).imp fun P v => ⟨v.1, closed_projective_embedding_mono_1 v.2.1 eight_mul_sq_le_add_three_cube, by
        have := v.2.2 _ hT.2 (nonpos_of_binary_coordinates T o) s (s * ex (coordinate_weight_eq_one T o))
        refine Eq.trans (congrArg (aeval · P) (_root_.funext ?_)) this
        rintro (i | i)
        · exact congrArg (s * ·) (nu T hT _)
        · exact (congrArg (s * ·) (coefficient_eq_mul_exp hT.1 o (c i))).trans ((mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _))⟩)
      n1 (torsion_level_bound h4 M0 hT (nu T hT) is_compatible_lie_extension hz le_rfl s0 rfl fun _ => rfl) hy).trans (le_trans (by
        have d1 := twice_card_right_index g
        have d2 := twice_card_right_index r
        have d3 : (g + r) * (g + r + 1) = g * (g + 1) + r * (r + 1) + 2 * (r * g) := by ring
        rw [Fintype.card_option, Fintype.card_option, Fintype.card_fin]
        omega) ist_101)
  generalize E 5 (E 2 (E 1 R)) = R', E 9 R = R'' at *
  refine ⟨insert (X (some c₀) - 1) 𝓔, forall_mem_insert _ _ _ |>.2 ⟨⟨((ClosedProjectiveEmbedding.X _).fg_adjoin_and_is_transcendence_basis (ClosedProjectiveEmbedding.tendsto_of_flat_valuation_transfer.mono (Nat.zero_le _)
    le_rfl)).mono (by omega) (by rw [one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega)),
    fun T₁ _ v => by simp [F.exists_intermediate_field_with_indep_generators, v]⟩, fun P v => ⟨closed_projective_embedding_mono_1 (e1 P v).1 polynomial_bound_by_sixth_power, fun T₁ w _ => Eq.trans (congrArg
      (fun x => aeval (fun o : Option (is_admissible_complex_matrix g r M) => o.elim (galois_equivariant_correspondence_growth.dou_100 M) x) P) (_root_.funext fun k => div_eq_inv_mul _ _))
      (hs P (e1 P v).2 T₁ w _)⟩⟩, fun x hx off => ?_⟩
  have one : x c₀ = 1 := sub_eq_zero.1 (by simpa using hx _ (mem_insert_self _ _))
  obtain ⟨T₁, w, t, -, rfl⟩ := curve_point_vanishing_of_fiber_hypotheses x off fun k P h z => by
    refine (Submodule.span_le (p := (RingHom.ker (eval x)).restrictScalars ℂ)).2 ?_
      (dq _ _ (theta_coordinate_value_pow_four_transform g r) (is_admissible_matrix.co M) (Subfield.closure {galois_equivariant_correspondence_growth.dou_100 M}) (Cardinal.mk_le_aleph0_iff.1
        ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))) (fun σ u p v =>
          (gc g r M M0 period_function_space.exists_independent_descent σ (by
            rw [SiegelGeometry.CompatibleRealComplexCoordinates.double_pair_locus_eq_fourth_power, map_pow]; exact congrArg (· ^ 4) (u _ (Subfield.subset_closure rfl))) p v).imp
            fun _ w => w.elim fun _ w => w.2) k P h z)
    rintro Q ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩
    obtain ⟨b, exi_122, P, hP⟩ := bounded_generated_family_transfer mem_subfield_of_algebraic_sequence
    refine (mul_eq_zero.1 ((hP x).symm.trans (e2 _ (fun f v => hx f (mem_insert_of_mem v)) P ?_))).resolve_left exi_122
    rw [hP]
    exact mul_eq_zero_of_right _ ((SiegelGeometry.CompatibleRealComplexCoordinates.eval_smul_of_homogeneous u1 s _).trans (mul_eq_zero_of_right _ (triple_sub_one_mul_eq_zero T hT)))
  have v : is_admissible_matrix.co M T₁ c₀ ≠ 0 := right_ne_zero_of_mul_eq_one one
  exact ⟨T₁, w, v, _root_.funext fun k => (div_eq_inv_mul _ _).trans
    (congrArg (· * _) (eq_inv_of_mul_eq_one_left one).symm)⟩

end differentiable_function_integral_estimate.K
