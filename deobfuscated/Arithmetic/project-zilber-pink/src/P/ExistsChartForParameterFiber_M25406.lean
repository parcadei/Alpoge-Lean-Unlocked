import P.HomogeneousGluingBaseChange_M09945

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.K
open Matrix MvPolynomial W W.IntegralPolynomials_2 A Filter Topology

variable {D : IsHypersurfacePresentation} {M w r Δ Y : ℕ} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {y : complex_coordinate_condition D.n ℝ} {β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ}
  {cd : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D) → ℂ} {σ : Type} {wt : σ → ℕ} {u : complex_coordinate_condition D.n ℝ → σ → ℂ} {ι : Fin r → σ}
theorem is_transcendence_basis_sum_elim (E : TaggedMatrixPreservation D M w z Δ) (k : ℕ) : ∃ ρ ≤ Δ * M ^ D.n ^ 2 * (k + 1) ^ differential_anticommutes_with_action D, ∃ x : complex_coordinate_condition D.n ℝ → Fin ρ → ℂ,
    (∀ i, D.OrthogonalTripotentDecomposition M k (x · i)) ∧ ∀ f, D.OrthogonalTripotentDecomposition M k f → ∃ a : Fin ρ → ℂ, ∀ y ∈ D.X, f y = ∑ i, a i * x y i := by
  obtain ⟨ρ, h, I, ⟨J, blo_104⟩, h1⟩ := exists_nonzero_balancing_minor (fun (y : D.X) (f : {f // D.OrthogonalTripotentDecomposition M k f}) => f.1 y) _
    fun n J => E.dim M k n _ E.pos.2.1 fun i => (J i).2
  exact ⟨ρ, h, fun y i => (J i).1 y, fun i => (J i).2, fun f hf => (h1 J blo_104 ⟨f, hf⟩).imp fun a ha y hy => ha ⟨y, hy⟩⟩
variable (c : ConvexCoordinateChart D β cd) (E : TaggedMatrixPreservation D M w z Δ)
include c E
theorem ConvexCoordinateChart.lie_word_functional_of_index_bounds [Fintype σ] (bs : absolute_value_hypothesis) (exi_145 : field_range_continuous_differential_condition) (pr : polynomial_differentiation_condition_1.minor_vanishing_differential_condition) (sd : differential_operator_continuity_condition) (S : OrthogonalMatrixSplitting M w z wt u ι) (hd : PolynomialGrowthFiltration D.X wt u (differential_anticommutes_with_action D) Y)
    (wei_121 : ∀ o, 0 < wt o) {lam : ℂ} (analytic_at_of_local_condition : lam ≠ 0) (G : (Fin (differential_anticommutes_with_action D + 1) → Fin r → ℂ) → MvPolynomial σ ℂ)
    (hG : ∀ A, IsWeightedHomogeneous wt (G A) (w * (differential_anticommutes_with_action D + 1) + 1) ∧ ∀ y ∈ D.X, eval (u y) (G A) = lam * exists_auxiliary_polynomial_degree_bound D β (coordinate_row_pairing z A) y ^ w)
    (N : ℕ) (hN : ∑ o, Y * (differential_anticommutes_with_action D + 1) ^ differential_anticommutes_with_action D * (Y * (differential_anticommutes_with_action D + 1) ^ differential_anticommutes_with_action D * (w * (differential_anticommutes_with_action D + 1) + 1)) * wt o < N)
    (hm : w * (differential_anticommutes_with_action D + 1) + 1 ≤ N) (hy : y ∈ D.X) : ∃ q : MvPolynomial (Fin (differential_anticommutes_with_action D + 1) × Fin r) ℂ, q ≠ 0 ∧
      q.totalDegree ≤ Y * (N + 1) ^ differential_anticommutes_with_action D * (w * (differential_anticommutes_with_action D + 1) + 2) ∧ ∀ A : Fin (differential_anticommutes_with_action D + 1) → Fin r → ℂ, eval A.uncurry q ≠ 0 →
        ∀ v ∈ hypersurface_coefficient_family D.X wt u, (∀ j, ∑ i, A j i * v (ι i) = coordinate_row_pairing z A y j) → eval v (G A) = 0 → ∀ i, v (ι i) = 0 := by
  obtain ⟨A, a1, a2, a3, le_one_sub_inv_mul⟩ := c.exists_coordinate_frame_separating_origin E pr sd hy
  have h0 := forall_mem_of_matrix_generators E E.pos.2.1 S a1
  let g : (Fin (differential_anticommutes_with_action D + 1) × Fin r → ℂ) → Option (Fin (differential_anticommutes_with_action D + 1)) → MvPolynomial σ ℂ := fun a o => o.elim (G a.curry) fun j =>
    C (coordinate_row_pairing z a.curry y 0) * homogeneous_gluing_base_change ι (a.curry j) - C (coordinate_row_pairing z a.curry y j) * homogeneous_gluing_base_change ι (a.curry 0)
  have hg : ∀ a o, IsWeightedHomogeneous wt (g a o) (exists_nonarchimedean_approximation (w * (differential_anticommutes_with_action D + 1) + 1) o) := fun a o => by
    cases o
    exacts [(hG _).1, ((S.homogeneous_gluing_base_change _).C_mul _).sub ((S.homogeneous_gluing_base_change _).C_mul _)]
  have hk : ∀ o : Option (Fin (differential_anticommutes_with_action D + 1)), exists_nonarchimedean_approximation (w * (differential_anticommutes_with_action D + 1) + 1) o ≤ N := fun o => by
    cases o
    exacts [hm, le_trans (Nat.le_add_left _ _) hm]
  have lie_hom_of_commutator := fun (j : Fin (differential_anticommutes_with_action D + 1)) (x : Fin r → ℂ) => linear_combination_homogeneous (Prod.mk j) x
  obtain ⟨n, n1, H, h1, h2, -, h3⟩ := c.exists_map_of_cone_preserving E S hd h0 (hG A).1
  have hp : eval (fun o : Option _ => o.elim 0 (Fin.cons 1 0 : Fin (differential_anticommutes_with_action D + 1) → ℂ)) H ≠ 0 := fun hp => by
    obtain ⟨v, v1, v2, v3⟩ := h3 _ hp
    obtain ⟨x, hx, l, rfl⟩ := c.etale_solution_iff bs exi_145 E S (S.homogeneous_gluing_base_change (A 0)) (by simpa only [eval_linear_combination, S.eq] using a3) v1
      (by rw [eval_linear_combination, v3]; exact one_ne_zero)
    have le_mul_pow_succ_of_div_le : ∀ j, l * coordinate_row_pairing z A x j = (Fin.cons 1 0 : Fin (differential_anticommutes_with_action D + 1) → ℂ) j := fun j => by
      simpa only [S.one, S.eq, pow_one, Finset.mul_sum, mul_left_comm l, Option.elim_some] using v3 j
    have integer_height_one_prime := mul_ne_zero_iff.1 ((le_mul_pow_succ_of_div_le 0).trans_ne one_ne_zero)
    refine mul_ne_zero (pow_ne_zero _ integer_height_one_prime.1) ?_ ((IntegralCoordinates_3.eval_weighted_homogeneous_scale (RingHom.id ℂ) (hG A).1 l (u x)).symm.trans v2)
    exact ((hG A).2 x hx).trans_ne (mul_ne_zero analytic_at_of_local_condition (pow_ne_zero _ (le_one_sub_inv_mul x hx (fun j =>
      (mul_eq_zero.1 (le_mul_pow_succ_of_div_le j.succ)).resolve_left integer_height_one_prime.1) integer_height_one_prime.2)))
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := exists_finite_valuation_neighborhood hd g _ hg (w * (differential_anticommutes_with_action D + 1) + 2) (fun x hx o => by
    cases o with
    | none =>
      refine ⟨C lam * (∑ J : Fin (differential_anticommutes_with_action D + 1) → Fin r, C (exists_auxiliary_polynomial_degree_bound D β (fun x => z x ∘ J) x) * ∏ j, X (j, J j)) ^ w,
        (((IsHomogeneous.sum _ _ (∑ _j : Fin (differential_anticommutes_with_action D + 1), 1) fun J _ => (IsHomogeneous.prod _ _ _ fun j _ =>
          isHomogeneous_X ℂ _).C_mul _).pow w).C_mul _).totalDegree_le.trans (by simp [mul_comm]), fun a => ?_⟩
      rw [show eval (u x) (g a none) = _ from (hG _).2 x hx, c.expand_product_linear_forms (fun i => (E.exists_valuation_comparison_family i).1.1) _ hx]
      simp [mul_comm]
    | some j => exact ⟨_, (((lie_hom_of_commutator 0 (z y)).mul (lie_hom_of_commutator j (z x))).sub ((lie_hom_of_commutator j (z y)).mul (lie_hom_of_commutator 0 (z x)))).totalDegree_le.trans (by omega),
        fun a => by simp [g, eval_linear_combination, S.eq, mul_comm]⟩) N hk A.uncurry (exists_fiber_sum_ge_div _ _ N (fun o => by
    obtain ⟨n', power_growth_estimate_of_le_pow, H', h4, h5, -⟩ := c.exists_map_of_cone_preserving E S hd h0 (isWeightedHomogeneous_X ℂ wt o)
    have := aeval_zero_of_universal_vanishing (Ideal.span (Set.range fun p => bilinear_indexed_matrix D.X wt u (g A.uncurry p))) h1 (aeval_vanishes_of_map_eq_zero _ ((h2 H).2 dvd_rfl))
      (Ideal.subset_span ⟨none, rfl⟩) (fun j => Ideal.subset_span ⟨some j.succ, by
        show bilinear_indexed_matrix D.X wt u (C (coordinate_row_pairing z A y 0) * homogeneous_gluing_base_change ι (A j.succ) - C (coordinate_row_pairing z A y j.succ) * homogeneous_gluing_base_change ι (A 0)) = _
        rw [a2]; simp⟩) hp
      (h4.exists_uniform_valuation_bound_of_is_algebraic (wei_121 o) _ _ (aeval_vanishes_of_map_eq_zero _ ((h5 H').2 dvd_rfl)))
    rw [← pow_mul] at this
    exact Ideal.pow_mem_of_pow_mem _ this (Nat.mul_le_mul power_growth_estimate_of_le_pow (Nat.mul_le_mul_right _ n1))) hN)
  refine ⟨q, fun e => bracket_quadratic_form_le (by rw [e, map_zero]), definable_formula_exists_arrays, fun B hB v v1 v2 v3 i => ?_⟩
  have h4 : IsWeightedHomogeneous wt (X (ι i) ^ N : MvPolynomial σ ℂ) N := by simpa using (S.x i).pow N
  obtain ⟨a, evr_100, blm_100⟩ := comp (hg _) h4 hk (eva_104 _ hB _ h4)
  have h5 := eval_eq_zero_of_mem_hypersurface (h4.sub (IsWeightedHomogeneous.sum Finset.univ _ _ fun p _ => Nat.sub_add_cancel (hk p) ▸
    (evr_100 p).mul (hg B.uncurry p))) (fun x hx => by rw [map_sub, blm_100 x hx]; simp) v1
  rw [map_sub, map_sum, Finset.sum_eq_zero fun p _ => ?_, sub_zero, map_pow, eval_X] at h5
  · exact eq_zero_of_pow_eq_zero h5
  · rw [map_mul]
    refine mul_eq_zero_of_right _ ?_
    cases p
    · exact v3
    · show eval v (C _ * homogeneous_gluing_base_change ι (B _) - C _ * homogeneous_gluing_base_change ι (B 0)) = 0
      rw [map_sub, map_mul, map_mul, eval_C, eval_C, eval_linear_combination, eval_linear_combination, v2, v2]
      exact sub_eq_zero.2 (mul_comm _ _)
theorem ConvexCoordinateChart.section_ne_zero_of_interpolation {A : Fin (differential_anticommutes_with_action D + 1) → Fin r → ℂ} (h : coordinate_expansion_condition z A) (hy : y ∈ D.X) : coordinate_row_pairing z A y ≠ 0 := by
  refine fun e => ne_zero_of_order_eq_one E hy (funext fun i => ?_)
  obtain ⟨n, -, H, h1, -, h2, -⟩ := c.exists_map_of_cone_preserving E (orthogonal_splitting_id E) (finrank_adjoin_le_card_of_galois_labels E E.pos.2.1 E.pos.2.2.2.1 (orthogonal_splitting_id E).exists_valuation_comparison_family le_rfl)
    (forall_mem_of_matrix_generators E E.pos.2.1 (orthogonal_splitting_id E) h) ((orthogonal_splitting_id E).x i)
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 (h1.exists_uniform_valuation_bound_of_is_algebraic one_pos _ _ ((h2 _ H h1.hom).2 dvd_rfl y hy))
  rw [e, eval_X] at ha
  exact eq_zero_of_pow_eq_zero (ha.symm.trans (by simp))
def deriv_div_sub_of_eigenvectors {R : Type} [Semiring R] (e : ℕ) (Y : R) : R :=
  Y * ((Y + Y * Y) * (Y * (e + 1) ^ e * (Y * (e + 1) ^ e * Y)) + Y + 1) ^ e * (Y + 1)
set_option maxHeartbeats 800000 in
theorem ConvexCoordinateChart.exists_invertible_matrix_of_embeddings (bs : absolute_value_hypothesis) (exi_145 : field_range_continuous_differential_condition) (pr : polynomial_differentiation_condition_1.minor_vanishing_differential_condition) (sd : differential_operator_continuity_condition) {lam : ℂ} (analytic_at_of_local_condition : lam ≠ 0) (mixed_anticommutator_eq_scaled_delta : Δ * M ^ D.n ^ 2 * w ^ differential_anticommutes_with_action D ≤ Y)
    (y2 : w * (differential_anticommutes_with_action D + 1) + 1 ≤ Y) (h_le_4472 : r ≤ Y) (distinguished_value_2 : Δ * M ^ D.n ^ 2 * (w * (w * (differential_anticommutes_with_action D + 1) + 1) + 1) ^ differential_anticommutes_with_action D ≤ Y)
    (Ξ : Finset (complex_coordinate_condition D.n ℝ)) (h_loc_23822 : ↑Ξ ⊆ D.X) : ∃ A : Fin (differential_anticommutes_with_action D + 1) → Fin r → ℕ, (∀ j i, A j i ≤ (Ξ.card + 1) * deriv_div_sub_of_eigenvectors (differential_anticommutes_with_action D) Y) ∧
      coordinate_expansion_condition z (fun j i => A j i) ∧ ∃ n ≤ Y * (differential_anticommutes_with_action D + 1) ^ differential_anticommutes_with_action D, ∃ H, MonomialPhaseOperator (w * (differential_anticommutes_with_action D + 1) + 1) n H ∧
      (∀ j F, IsWeightedHomogeneous (exists_nonarchimedean_approximation (w * (differential_anticommutes_with_action D + 1) + 1)) F j → ((∀ y ∈ D.X, eval (fun o : Option _ =>
        o.elim (lam * exists_auxiliary_polynomial_degree_bound D β (coordinate_row_pairing z fun j i => A j i) y ^ w) (coordinate_row_pairing z (fun j i => A j i) y)) F = 0) ↔ H ∣ F)) ∧
      ∀ y ∈ Ξ, eval (fun o : Option _ => o.elim 0 (coordinate_row_pairing z (fun j i => A j i) y)) H ≠ 0 := by
  obtain ⟨ρ, r1, x, x1, deformed_anticommutator⟩ := is_transcendence_basis_sum_elim E (w * (w * (differential_anticommutes_with_action D + 1) + 1))
  have S : OrthogonalMatrixSplitting M w z (Sum.elim 1 fun _ => w * (differential_anticommutes_with_action D + 1) + 1) (fun y => Sum.elim (z y) (x y)) .inl :=
    ⟨fun o => by cases o; exacts [(orthogonal_splitting_id E).exists_valuation_comparison_family _, x1 _], fun _ => rfl, fun _ _ => rfl⟩
  have hd := finrank_adjoin_le_card_of_galois_labels E E.pos.2.1 E.pos.2.2.2.1 S.exists_valuation_comparison_family mixed_anticommutator_eq_scaled_delta
  choose a ha using fun A => deformed_anticommutator _ (tripotent_decomposition_const_mul_1 lam (orthogonal_decomposition_pow (auxiliary_polynomial_derivative_bound pr E c.bs A) w))
  have hG : ∀ A, IsWeightedHomogeneous (Sum.elim 1 fun _ => w * (differential_anticommutes_with_action D + 1) + 1) (homogeneous_gluing_base_change (Sum.inr : _ → Fin r ⊕ _) (a A))
      (w * (differential_anticommutes_with_action D + 1) + 1) ∧ ∀ y ∈ D.X, eval (Sum.elim (z y) (x y)) (homogeneous_gluing_base_change .inr (a A)) = lam * exists_auxiliary_polynomial_degree_bound D β (coordinate_row_pairing z A) y ^ w := fun A =>
    ⟨IsWeightedHomogeneous.sum _ _ _ fun i _ => (isWeightedHomogeneous_X ℂ _ (Sum.inr i)).C_mul _,
      fun y hy => (eval_linear_combination _ _).trans (ha A y hy).symm⟩
  generalize hn : Y * (differential_anticommutes_with_action D + 1) ^ differential_anticommutes_with_action D = n₀
  have e1 : deriv_div_sub_of_eigenvectors (differential_anticommutes_with_action D) Y = Y * ((Y + Y * Y) * (n₀ * (n₀ * Y)) + Y + 1) ^ differential_anticommutes_with_action D * (Y + 1) := by rw [← hn]; rfl
  have pol_105 : 0 < Y := by omega
  choose! q q0 bracket_quadratic_form_le definable_formula_exists_arrays using fun y hy => c.lie_word_functional_of_index_bounds E bs exi_145 pr sd S hd (fun o => by cases o <;> simp) analytic_at_of_local_condition _ hG
    ((Y + Y * Y) * (n₀ * (n₀ * Y)) + Y) (by
      rw [← Finset.mul_sum, hn, mul_comm]
      refine lt_add_of_le_of_pos (Nat.mul_le_mul ?_ (by gcongr)) pol_105
      simpa using add_le_add h_le_4472 (Nat.mul_le_mul (r1.trans distinguished_value_2) y2)) (by omega) (y := y) hy
  obtain ⟨A₀, h0⟩ := c.exists_coordinate_expansion E
  obtain ⟨p, p0, p1, p2⟩ := c.exists_bounded_polynomial_of_expansion E mixed_anticommutator_eq_scaled_delta h0
  obtain ⟨A, a1, a2⟩ := eq_zero_of_grid_vanishing _ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun y hy => q0 y (h_loc_23822 hy))
    fun e : p = 0 => p0 (by rw [e, map_zero]))
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at a2
  have group_action_of_lie_data := p2 (fun j i => A (j, i)) a2.2
  obtain ⟨n, n1, H, h1, -, h2, h3⟩ := c.exists_map_of_cone_preserving E S hd (forall_mem_of_matrix_generators E E.pos.2.1 S group_action_of_lie_data) (hG fun j i => A (j, i)).1
  refine ⟨A.curry, fun j i => (a1 _).trans ((totalDegree_mul _ _).trans ?_), group_action_of_lie_data, n, hn ▸ n1, H, h1, fun j F hF =>
    Iff.trans (forall₂_congr fun y hy => by rw [(hG _).2 y hy]; rfl) (h2 j F hF), fun y hy h => ?_⟩
  · rw [add_mul, one_mul, e1]
    refine add_le_add ((totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun y hy => (bracket_quadratic_form_le y (h_loc_23822 hy)).trans
      (Nat.mul_le_mul_left _ (by omega)))) (p1.trans ?_)
    rw [hn]
    have := Nat.mul_le_mul (h_le_4472.trans (Nat.le_add_right Y (Y * Y)))
      ((Nat.le_mul_self n₀).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ pol_105)))
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) (by omega)
  · obtain ⟨v, v1, v2, v3⟩ := h3 _ h
    have hy' : y ∈ D.X := h_loc_23822 (Finset.mem_coe.2 hy)
    have le_mul_pow_succ_of_div_le : ∀ j, ∑ i, (A (j, i) : ℂ) * v (Sum.inl i) = coordinate_row_pairing z (fun j i => (A (j, i) : ℂ)) y j := v3
    have h4 := definable_formula_exists_arrays y hy' (fun j i => (A (j, i) : ℂ)) (a2.1 y hy) v v1 le_mul_pow_succ_of_div_le v2
    have h5 := c.section_ne_zero_of_interpolation E group_action_of_lie_data hy'
    exact h5 (funext fun j => (le_mul_pow_succ_of_div_le j).symm.trans (Finset.sum_eq_zero fun i _ => by rw [h4 i, mul_zero]))
def auxiliary_height_bound (e : ℕ) (Y L B : ℝ) : ℝ := (Y + 1) * par_102 e (Y * (e + 1) ^ e) Y (Y * ((e + 1) * (L + 2 * deriv_div_sub_of_eigenvectors e Y * Y) + B)) +
  (L + 2 * deriv_div_sub_of_eigenvectors e Y * Y) + Y * (e + 1) ^ e * Y
theorem ConvexCoordinateChart.exists_chart_for_parameter_fiber (bs : absolute_value_hypothesis) (exi_145 : field_range_continuous_differential_condition) (pr : polynomial_differentiation_condition_1.minor_vanishing_differential_condition) (sd : differential_operator_continuity_condition) (local_orbit_comparison : matrix_growth_condition_1) {lam : ℂ} {Q : ℕ} {B : ℝ} (constantZero_1 : 0 ≤ B)
    (hL : CompatibleLieEmbedding D M w z β lam Q B) (mixed_anticommutator_eq_scaled_delta : Δ * M ^ D.n ^ 2 * w ^ differential_anticommutes_with_action D ≤ Y) (y2 : w * (differential_anticommutes_with_action D + 1) + 1 ≤ Y) (h_le_4472 : r ≤ Y)
    (distinguished_value_2 : Δ * M ^ D.n ^ 2 * (w * (w * (differential_anticommutes_with_action D + 1) + 1) + 1) ^ differential_anticommutes_with_action D ≤ Y) (hQ : Y * (Y * (differential_anticommutes_with_action D + 1) ^ differential_anticommutes_with_action D * Y) ≤ Q)
    (Ξ : Finset (complex_coordinate_condition D.n ℝ)) (h_loc_23822 : ↑Ξ ⊆ D.X) {B' : ℝ} (hB : auxiliary_height_bound (differential_anticommutes_with_action D) Y (Real.log (1 + Ξ.card)) B ≤ B') :
    ∃ s 𝔇, AnalyticLocalSection D z Ξ B' s 𝔇 ∧ (∃ h, directional_polynomial_function_condition D β M w s 𝔇 h) ∧ ∃ d, d ≠ 0 ∧ BoundedAlgebraicInteger B' d ∧
      BoundedArithmeticTheta D.X B' (w * (differential_anticommutes_with_action D + 1) + 1) (fun y => d * (lam * exists_auxiliary_polynomial_degree_bound D β s y ^ w)) s := by
  classical
  obtain ⟨-, analytic_at_of_local_condition, S, s1, s2⟩ := hL
  obtain ⟨A, a1, group_action_of_lie_data, n, n1, H, h1, h2, h3⟩ := c.exists_invertible_matrix_of_embeddings E bs exi_145 pr sd analytic_at_of_local_condition mixed_anticommutator_eq_scaled_delta y2 h_le_4472 distinguished_value_2 (insert D.y₀ Ξ)
    (by rw [Finset.coe_insert]; exact Set.insert_subset analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients h_loc_23822)
  have wei_121 := E.pos.2.2.2.1
  have h_loc_11377 : w ≤ Y := (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_of_succ_le y2)
  have AnalyticPolynomials_1 : (1 : ℝ) ≤ Y := by exact_mod_cast wei_121.trans_le h_loc_11377
  have h_loc_19327 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (by simp)
  rw [auxiliary_height_bound, show deriv_div_sub_of_eigenvectors (differential_anticommutes_with_action D) (Y : ℝ) = (deriv_div_sub_of_eigenvectors (differential_anticommutes_with_action D) Y : ℕ) by simp [deriv_div_sub_of_eigenvectors], show (Y : ℝ) * (differential_anticommutes_with_action D + 1) ^ differential_anticommutes_with_action D =
    (Y * (differential_anticommutes_with_action D + 1) ^ differential_anticommutes_with_action D : ℕ) by simp] at hB
  generalize deriv_div_sub_of_eigenvectors (differential_anticommutes_with_action D) Y = δ at a1 hB
  generalize hB1 : Real.log (1 + Ξ.card) + 2 * δ * Y = B₁ at hB
  have evr_100 : 0 ≤ B₁ := by rw [← hB1]; positivity
  have a2 : ∀ j, ∑ i, |((A j i : ℤ) : ℝ)| ≤ Real.exp B₁ := fun j => by
    have : ∑ i, A j i ≤ (1 + Ξ.card) * (2 * δ * Y) :=
      calc _ ≤ r * (2 * (1 + Ξ.card) * δ) := (Finset.sum_le_card_nsmul _ _ (2 * (1 + Ξ.card) * δ) fun i _ => (a1 j i).trans
            (Nat.mul_le_mul_right _             (by have := Finset.card_insert_le D.y₀ Ξ; omega))).trans (by simp)
        _ ≤ Y * (2 * (1 + Ξ.card) * δ) := Nat.mul_le_mul_right _ h_le_4472
        _ = _ := by ring
    rw [← hB1, Real.exp_add, Real.exp_log (by positivity)]
    simp only [Int.cast_natCast, Nat.abs_cast]
    exact le_trans (by exact_mod_cast this) (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp (2 * δ * Y))) (by positivity))
  generalize submodule_independence : (Y : ℝ) * ((differential_anticommutes_with_action D + 1) * B₁ + B) = B₂ at hB
  have blm_100 : B₁ + B ≤ B₂ := by
    have : 0 ≤ differential_anticommutes_with_action D * B₁ := by positivity
    rw [← submodule_independence]
    exact le_trans (by linarith) (le_mul_of_one_le_left (by positivity) AnalyticPolynomials_1)
  set s := coordinate_row_pairing z fun j i => (A j i : ℂ) with hs
  have fs : ∀ j, D.OrthogonalTripotentDecomposition M w (s · j) := row_pairing_tripotent_decomposition E _
  have witt_linear_map : D.OrthogonalTripotentDecomposition M (w * (differential_anticommutes_with_action D + 1) + 1) (exists_auxiliary_polynomial_degree_bound D β s) := auxiliary_polynomial_derivative_bound pr E c.bs _
  have evaluate_relation_family := tripotent_decomposition_const_mul_1 lam (orthogonal_decomposition_pow witt_linear_map w)
  have cont_diff_at_smul_fderiv_apply : ∀ k a, D.OrthogonalTripotentDecomposition M (w * k) a → (∀ y ∈ S, ∀ l, (∀ i, BoundedAlgebraicInteger B (l * z y i)) → (∀ J, BoundedAlgebraicInteger B (l ^ (w * (differential_anticommutes_with_action D + 1) + 1) *
      (lam * exists_auxiliary_polynomial_degree_bound D β (fun x => z x ∘ J) y ^ w))) → BoundedAlgebraicInteger B₂ (l ^ k * a y)) → WeightedIrreducibilityBounds D.X (exists_nonarchimedean_approximation k) (fun y o => o.elim (a y) (s y)) (differential_anticommutes_with_action D) Y
        (Y * (differential_anticommutes_with_action D + 1) ^ differential_anticommutes_with_action D * Y) B₂ := fun k a ha h => by
    refine c.cont_diff_at_smul_fderiv_apply E E.pos.2.1 wei_121 (fun o => ?_) s1 ((Nat.mul_le_mul_right _ h_loc_11377).trans hQ) (fun y hy => ?_) mixed_anticommutator_eq_scaled_delta
    · cases o
      exacts [ha, (mul_one w).symm ▸ fs _]
    · obtain ⟨l, l1, exists_square_decomposition_of_quartic, exi_119⟩ := s2 y hy
      refine ⟨l, l1, fun o => ?_⟩
      cases o with
      | none => exact h y hy l exists_square_decomposition_of_quartic exi_119
      | some j =>
        have := IntegralLinearIndependence.mono (IntegralLinearIndependence.polynomial_expression_bound_map_of_monomials Finset.univ (fun i => (A j i : ℤ)) _ (fun i _ => exists_square_decomposition_of_quartic i) (a2 j)) blm_100
        simpa [hs, Finset.mul_sum, mul_left_comm] using this
  obtain ⟨d, d0, d1, d2, d3⟩ := polynomial_estimate_of_nonneg (cont_diff_at_smul_fderiv_apply _ _ evaluate_relation_family fun y hy l _ exi_119 => by
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (l ^ (w * (differential_anticommutes_with_action D + 1) + 1) * lam) wei_121
    have := IntegralLinearIndependence.pow (IntegralLinearIndependence.polynomial_expression_bound_map_of_monomials (B' := (differential_anticommutes_with_action D + 1 : ℕ) * B₁) Finset.univ (fun J : Fin (differential_anticommutes_with_action D + 1) → Fin r => ∏ j, (A j (J j) : ℤ))
      (fun J => ζ * exists_auxiliary_polynomial_degree_bound D β (fun x => z x ∘ J) y) (fun J _ => scaled_correction_lift wei_121 constantZero_1 (by rw [mul_pow, hζ, mul_assoc]; exact exi_119 J)) (by
        simp only [Int.cast_prod, Finset.abs_prod]
        rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ) fun j i => |((A j i : ℤ) : ℝ)|, Real.exp_nat_mul]
        exact (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => a2 j).trans (by simp))) w
    rw [← mul_assoc, ← hζ, ← mul_pow, hs, c.expand_product_linear_forms (fun i => (E.exists_valuation_comparison_family i).1.1) _ (s1.1 hy), Finset.mul_sum]
    refine IntegralLinearIndependence.mono (by simpa [mul_left_comm] using this) ?_
    rw [← submodule_independence]
    gcongr) (by linarith) h1 n1 y2 le_rfl h2
  have hz : ∀ i, ∃ d, d ≠ 0 ∧ BoundedAlgebraicInteger (par_102 (differential_anticommutes_with_action D) (Y * (differential_anticommutes_with_action D + 1) ^ differential_anticommutes_with_action D : ℕ) Y B₂) d ∧
      BoundedArithmeticTheta D.X (par_102 (differential_anticommutes_with_action D) (Y * (differential_anticommutes_with_action D + 1) ^ differential_anticommutes_with_action D : ℕ) Y B₂) 1 (fun y => d * z y i) s := fun i => by
    obtain ⟨n', power_growth_estimate_of_le_pow, H', h4, -, h5, -⟩ := c.exists_map_of_cone_preserving E (orthogonal_splitting_id E) (finrank_adjoin_le_card_of_galois_labels E E.pos.2.1 wei_121 (orthogonal_splitting_id E).exists_valuation_comparison_family mixed_anticommutator_eq_scaled_delta) (forall_mem_of_matrix_generators E E.pos.2.1 (orthogonal_splitting_id E) group_action_of_lie_data)
      ((orthogonal_splitting_id E).x i)
    simp only [eval_X] at h5
    obtain ⟨d, a, b, e, -⟩ := polynomial_estimate_of_nonneg (cont_diff_at_smul_fderiv_apply 1 _ ((orthogonal_splitting_id E).exists_valuation_comparison_family i) fun y _ l exists_square_decomposition_of_quartic _ => IntegralLinearIndependence.mono (by simpa using exists_square_decomposition_of_quartic i) (by linarith))
      (by linarith) h4 power_growth_estimate_of_le_pow (wei_121.trans_le h_loc_11377) le_rfl h5
    exact ⟨d, a, b, e⟩
  choose t t0 t1 t2 using hz
  have power_growth_estimate_of_le_pow : ((n * (w * (differential_anticommutes_with_action D + 1) + 1) : ℕ) : ℝ) ≤ (Y * (differential_anticommutes_with_action D + 1) ^ differential_anticommutes_with_action D : ℕ) * Y := by exact_mod_cast Nat.mul_le_mul n1 y2
  have def_100 : 0 ≤ par_102 (differential_anticommutes_with_action D) (Y * (differential_anticommutes_with_action D + 1) ^ differential_anticommutes_with_action D : ℕ) Y B₂ := by
    have : 0 ≤ B₂ := by linarith
    rw [par_102]; positivity
  generalize par_102 (differential_anticommutes_with_action D) (Y * (differential_anticommutes_with_action D + 1) ^ differential_anticommutes_with_action D : ℕ) Y B₂ = B₄ at hB d1 d2 d3 t1 t2 def_100
  have polynomial_bound_by_sixth_power := (Nat.cast_nonneg _).trans power_growth_estimate_of_le_pow
  have auxiliary_height_bound : 0 ≤ Y * B₄ := by positivity
  have matrix_submodule_bound_combined : ∀ U : Finset (Fin r), BoundedAlgebraicInteger (Y * B₄) (∏ i ∈ U, t i) := fun U => IntegralLinearIndependence.mono (IntegralLinearIndependence.witt_filtration_finset_prod U t _ fun i _ => t1 i) (by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (U.card_le_univ.trans (by simpa using h_le_4472))) def_100)
  have integral_base_of_positive_level : ∀ i, BoundedArithmeticTheta D.X B' 1 (fun y => (∏ i, t i) * z y i) s := fun i => by
    simp only [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    exact bounded_arithmetic_theta_mono (bounded_theta_mul_algebraic_integer (t2 i) (matrix_submodule_bound_combined _)) (by linarith)
  have valuation_of_lie_reduction_1 := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => t0 i
  have ev : ∀ x, eval x (C d * (optionEquivLeft ℂ _ H).coeff 0) ≠ 0 ↔ eval (fun o : Option _ => o.elim 0 x) H ≠ 0 := fun x => by
    rw [map_mul, eval_C, eval_option_coeff_zero, mul_ne_zero_iff_left d0]
  have hh := (h1.co 0).C_mul d
  have total_degree_aeval_le_sq := hh.totalDegree fun e => (ev _).2 (h3 _ (Finset.mem_insert_self _ _)) (by rw [e, map_zero])
  have h4 := (h2 _ H h1.hom).2 dvd_rfl
  refine ⟨s, C d * (optionEquivLeft ℂ _ H).coeff 0, ⟨⟨fun j i => A j i, fun j i => (Finset.single_le_sum (f := fun i =>
    |((A j i : ℤ) : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans ((a2 j).trans (Real.exp_le_exp.2 (by linarith))),
    fun y => funext fun j => Finset.sum_congr rfl fun i _ => congrArg (· * _) (Int.cast_natCast _).symm⟩, ⟨_, valuation_of_lie_reduction_1, IntegralLinearIndependence.mono (matrix_submodule_bound_combined _) (by linarith), integral_base_of_positive_level⟩,
    by rw [total_degree_aeval_le_sq]; exact power_growth_estimate_of_le_pow.trans (by linarith), total_degree_aeval_le_sq.symm ▸ hh, fun μ => ?_, fun y hy => (ev _).2 (h3 y (Finset.mem_insert_of_mem hy)),
    ?_⟩, ?_, d, d0, IntegralLinearIndependence.mono d1 (by linarith), bounded_arithmetic_theta_mono d2 (by linarith)⟩
  · rw [coeff_C_mul, optionEquivLeft_coeff_coeff]
    exact IntegralLinearIndependence.mono (d3 _) (by linarith)
  · simp only [ev]
    refine c.exists_ring_model_of_galois_rat_func local_orbit_comparison E fs (by omega) evaluate_relation_family (c.tagged_matrix_power_bound E _ lam) (fun y _ h => by simp [h, wei_121.ne']) H (fun y hy l => ?_)
      (C := Real.exp B' / ‖∏ i, t i‖) (by positivity) fun y hy => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    · refine Eq.trans (congrArg (fun x => eval x H) (funext fun o => ?_))
        ((IntegralCoordinates_3.eval_weighted_homogeneous_scale (RingHom.id ℂ) h1.hom l _).trans (mul_eq_zero_of_right _ (h4 y hy)))
      cases o <;> simp
    · obtain ⟨P, -, -, p1, p2⟩ := integral_base_of_positive_level i
      rw [div_mul_eq_mul_div, le_div_iff₀' (norm_pos_iff.2 valuation_of_lie_reduction_1), ← norm_mul, ← pow_one ‖s y‖]
      exact p2 (RingEquiv.refl ℂ) _ _ (p1 y hy)
  · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero wei_121.ne'
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h1.pos.ne'
    refine ⟨_, c.bs, ⟨_, tripotent_decomposition_mul (tripotent_decomposition_const_mul_1 (-d * lam) (orthogonal_decomposition_pow witt_linear_map w)) (tripotent_decomposition_sum (k := (w + 1) * (n * ((w + 1) * (differential_anticommutes_with_action D + 1) + 1)))
      (Finset.range (n + 1))
      (F := fun i y => eval (s y) ((optionEquivLeft ℂ _ H).coeff (i + 1)) * (lam * exists_auxiliary_polynomial_degree_bound D β s y ^ (w + 1)) ^ i) fun i hi => ?_),
      ?_⟩, fun y hy => ?_⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      convert tripotent_decomposition_mul (homogeneous_eval_tripotent_decomposition (wt := 1) (fun j => (mul_one (w + 1)).symm ▸ fs j) (h1.co (i + 1))) (orthogonal_decomposition_pow evaluate_relation_family i) using 1
      rw [show i + j + 1 - (i + 1) = j by omega]
      ring
    · rw [total_degree_aeval_le_sq, Nat.sub_zero]
      ring
    · have h5 := (opt (s y) _ H).trans (h4 y hy)
      rw [Polynomial.eval₂_eq_sum_range, h1.deg, Finset.sum_range_succ', pow_zero, mul_one] at h5
      rw [map_mul, eval_C, show eval (s y) _ = _ from eq_neg_of_add_eq_zero_right h5]
      simp only [pow_succ (lam * _), ← mul_assoc, ← Finset.sum_mul]
      show _ * -((∑ i ∈ _, eval (s y) _ * _) * _ * _) = _
      ring

def analytic_jet_coordinates {R : Type} [Semiring R] (n : ℕ) (x : R) : R := x * x ^ n ^ 2 * (x * (x * (n + 1) + 1) + 1) ^ n + (x * (n + 1) + 1)
omit c in
theorem differential_action_degree_bound {n : ℕ} (hn : D.n ≤ n) (hM : M ≤ Δ) : differential_anticommutes_with_action D ≤ n ∧ Δ * M ^ D.n ^ 2 * w ^ differential_anticommutes_with_action D ≤ analytic_jet_coordinates n Δ ∧ w * (differential_anticommutes_with_action D + 1) + 1 ≤ analytic_jet_coordinates n Δ ∧
    r ≤ analytic_jet_coordinates n Δ ∧ Δ * M ^ D.n ^ 2 * (w * (w * (differential_anticommutes_with_action D + 1) + 1) + 1) ^ differential_anticommutes_with_action D ≤ analytic_jet_coordinates n Δ := by
  have h1 : differential_anticommutes_with_action D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_width _).trans hn)
  obtain ⟨-, M0, -, wei_121, h2⟩ := E.pos
  have h3 : w ≤ Δ := by omega
  have h4 : Δ * M ^ D.n ^ 2 * (w * (w * (differential_anticommutes_with_action D + 1) + 1) + 1) ^ differential_anticommutes_with_action D ≤ analytic_jet_coordinates n Δ := le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left hM _).trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left hn _))))
    ((Nat.pow_le_pow_right (by omega) h1).trans (Nat.pow_le_pow_left (by simp only [Nat.cast_id]; gcongr) _))) (Nat.le_add_right _ _)
  have h5 : Δ * (n + 1) + 1 ≤ analytic_jet_coordinates n Δ := Nat.le_add_left _ _
  have abv_100 : Δ ≤ Δ * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨h1, le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_succ _)) _)) h4,
    le_trans (by gcongr) h5, by omega, h4⟩
omit c E in
theorem exists_chart_for_parameter_fiber : differential_continuity_condition_13 := by
  intro bs valuation_criterion_of_auxiliary_hypotheses pr exi_145 local_orbit_comparison sd n
  obtain ⟨k, hk⟩ := eventually_norm_sub_fderiv_le_second_variable (P := fun e c => (∀ x : ℝ, x ≥ 0 → |analytic_jet_coordinates n x * (analytic_jet_coordinates n x * (e + 1) ^ e * analytic_jet_coordinates n x)| ≤ (x + 2) ^ c) ∧
      ∀ x : ℝ, x ≥ 0 → |auxiliary_height_bound e (analytic_jet_coordinates n x) x x| ≤ (x + 2) ^ c) (fun e => by
    refine Eventually.and (show PadicComplexValuation _ from ?_) (show PadicComplexValuation _ from ?_) <;> simp only [auxiliary_height_bound, par_102, deriv_div_sub_of_eigenvectors, analytic_jet_coordinates] <;>
      with_reducible_and_instances repeat' first | exact PadicComplexValuation.analytic_at_matrix_of | exact PadicComplexValuation.const _ | apply PadicComplexValuation.add | apply PadicComplexValuation.mul | apply PadicComplexValuation.pow) n
  refine ⟨k, fun D r M w z Δ hn hM E β lam B constantZero_1 hL Ξ h_loc_23822 => ?_⟩
  obtain ⟨cd, c⟩ := ex valuation_criterion_of_auxiliary_hypotheses hL.1
  obtain ⟨frame_residual, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2⟩ := differential_action_degree_bound E hn hM
  have e1 : ((analytic_jet_coordinates n Δ : ℕ) : ℝ) = analytic_jet_coordinates n (Δ : ℝ) := by simp [analytic_jet_coordinates]
  have h_loc_19327 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (by simp)
  have padic_field_derivation : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  refine c.exists_chart_for_parameter_fiber E bs exi_145 pr sd local_orbit_comparison constantZero_1 hL mixed_anticommutator_eq_scaled_delta y2 h_le_4472 distinguished_value_2 ?_ Ξ h_loc_23822 (le_trans ?_ ((le_abs_self _).trans ((hk _ frame_residual).2 _ (by positivity))))
  · have := (le_abs_self _).trans ((hk _ frame_residual).1 _ padic_field_derivation)
    rw [← e1] at this
    exact_mod_cast this
  · have h1 : analytic_jet_coordinates n (Δ : ℝ) ≤ analytic_jet_coordinates n (Δ + B + Real.log (1 + Ξ.card)) := by
      simp only [analytic_jet_coordinates]
      gcongr <;> linarith
    have h2 : 0 ≤ analytic_jet_coordinates n (Δ : ℝ) := e1 ▸ Nat.cast_nonneg _
    rw [e1]
    generalize analytic_jet_coordinates n (Δ : ℝ) = a, analytic_jet_coordinates n (Δ + B + Real.log (1 + Ξ.card)) = b at h1 h2
    have h3 := h2.trans h1
    simp only [auxiliary_height_bound, par_102, deriv_div_sub_of_eigenvectors]
    gcongr <;> linarith

end finite_scale_index.polynomial_differential_condition_15.K
