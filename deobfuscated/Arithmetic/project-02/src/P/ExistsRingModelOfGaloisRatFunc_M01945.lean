import P.ExistsWittCoefficientsOfSupportBound_M25264
import P.FgAdjoinAndIsTranscendenceBasis_M69164

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.wit_100.SignedPairingIdentities

open Module IntermediateFieldIndependence_2 RingExpr IntegralZeroSetBounds Data_1

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g s M N : ℕ} {D : MarkedFrame k K g s M}

theorem sum_smul_apply_smul {I : Type} [Fintype I] {r : ℕ} (x : I → k) (α : I → Fin r → k) (p : Fin r → K) :
    ∑ l, (∑ i, x i • α i) l • p l = ∑ i, x i • ∑ l, α i l • p l := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem MarkedFrame.trilinear_map_sum_smul {I J : Type} [Fintype I] [Fintype J] (x y : I → k) (z : J → k) (α α' : I → Fin (dim g 7) → k)
    (γ : J → Fin (dim g 17) → k) : D.exists_auxiliary_polynomial_degree_bound (∑ i, x i • α i) (∑ i, y i • α' i) (∑ i, z i • γ i) =
      ∑ t : I × I × J, (x t.1 * y t.2.1 * z t.2.2) • D.exists_auxiliary_polynomial_degree_bound (α t.1) (α' t.2.1) (γ t.2.2) := by
  have h1 (a' c) : D.exists_auxiliary_polynomial_degree_bound (∑ i, x i • α i) a' c = ∑ i, x i • D.exists_auxiliary_polynomial_degree_bound (α i) a' c := by
    rw [exists_auxiliary_polynomial_degree_bound, sum_smul_apply_smul, map_sum D.X.D (fun i => x i • _), Finset.sum_mul, Finset.mul_sum _ _ (∑ i, a' i • D.p i),
      ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [exists_auxiliary_polynomial_degree_bound, Derivation.map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc]
  have h2 (a c) : D.exists_auxiliary_polynomial_degree_bound a (∑ i, y i • α' i) c = ∑ i, y i • D.exists_auxiliary_polynomial_degree_bound a (α' i) c := by
    rw [exists_auxiliary_polynomial_degree_bound, sum_smul_apply_smul, map_sum D.X.D (fun i => y i • _), Finset.mul_sum _ _ (∑ i, a i • D.p i),
      Finset.sum_mul _ _ (D.X.D _), ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [exists_auxiliary_polynomial_degree_bound, Derivation.map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc]
  have h3 (a a') : D.exists_auxiliary_polynomial_degree_bound a a' (∑ i, z i • γ i) = ∑ i, z i • D.exists_auxiliary_polynomial_degree_bound a a' (γ i) := by
    rw [exists_auxiliary_polynomial_degree_bound, sum_smul_apply_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [exists_auxiliary_polynomial_degree_bound, mul_smul_comm]
  rw [h1]
  simp only [h2]
  simp only [h3, Fintype.sum_prod_type, Finset.smul_sum, smul_smul, mul_assoc]

theorem MarkedFrame.trilinear_form_smul (x y z : k) (a a' : Fin (dim g 7) → k) (c : Fin (dim g 17) → k) :
    D.exists_auxiliary_polynomial_degree_bound (x • a) (y • a') (z • c) = (x * y * z) • D.exists_auxiliary_polynomial_degree_bound a a' c := by
  simpa using D.trilinear_map_sum_smul (fun _ : Unit => x) (fun _ => y) (fun _ : Unit => z) (fun _ => a) (fun _ => a') fun _ => c

theorem convex_combination_mem_unit_interval {X : Frame k K} {w r : ℕ} {f : Fin r → K} (h : Dua_100 X w f) (a : Fin r → k) :
    ∑ i, a i • f i ∈ X.R w 0 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Dua_100.pow_mul_mem_of_span_mul_le h i)

theorem dual_tangent_family_spans {X : Frame k K} {w r : ℕ} {f : Fin r → K} (h : Dua_100 X w f) {φ : K} (hφ : φ ∈ X.R w 0) :
    ∃ a : Fin r → k, ∑ i, a i • f i = φ := (Submodule.mem_span_range_iff_exists_fun k).mp (h.2 ▸ hφ)

variable [IsCurveFunctionField k K] (h : D.PolynomialBranchConditions N) (v : AbsoluteValue k ℝ)
include h

namespace MarkedFrame.PolynomialBranchConditions

theorem exists_nonzero_of_weight (chart_linear_comp_eq_transition : FieldPointFunctor) {w : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) (j : Fin M) :
    ∃ c, c ≠ 0 ∧ wt v D.exists_integral_matrix_of_real_roots.b D.exists_integral_matrix_of_real_roots.ξ w j = v c :=
  ((chart_linear_comp_eq_transition k K D.X s D.b h.branch N w M D.Q 0 Fin.elim0 h0 (h.exists_integral_tuple_of_valuation_bound.mono h1) h.eq_zero_of_grid_vanishing fun i => i.elim0).2.2 v).1 j

theorem local_factor_pos (chart_linear_comp_eq_transition : FieldPointFunctor) {w : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) (j : Fin M) : 0 < wt v D.exists_integral_matrix_of_real_roots.b D.exists_integral_matrix_of_real_roots.ξ w j := by
  obtain ⟨c, h2, h3⟩ := h.exists_nonzero_of_weight v chart_linear_comp_eq_transition h0 h1 j
  exact h3 ▸ v.pos h2

theorem derivation_on_valuation_witness (re : Regular_1) (a a' : Fin (dim g 7) → k) (c : Fin (dim g 17) → k) : D.exists_auxiliary_polynomial_degree_bound a a' c ∈ D.X.R (32 : ℕ) 0 :=
  (re k K D.X s D.b h.branch (2 * 7 + 1) _
    ((re k K D.X s D.b h.branch 7 _ (convex_combination_mem_unit_interval h.p a)).2.1 _ (convex_combination_mem_unit_interval h.p a'))).1 17 _ (convex_combination_mem_unit_interval h.q c)

theorem linear_combination_derivation_bound (cl : Bou_101) (re : Regular_1) {w r : ℕ} {f : Fin r → K} (hf : Dua_100 D.X w f) (a : Fin r → k)
    (j : Fin M) : BaseChangeCompatibility (D.Q j) (∑ i, a i • f i) (∑ i, a i * derivation_bound_of_polynomial_system D.Q f i j) ∧
      BaseChangeCompatibility (D.Q j) (D.X.D (∑ i, a i • f i)) (∑ i, a i * derivation_bound_of_polynomial_system D.Q (fun i => D.X.D (f i)) i j) := by
  have hj : D.Q j ∈ IntegralZeroSetBounds.eq_zero_of_grid_vanishing D.X D.b N := h.eq_zero_of_grid_vanishing ▸ ⟨j, rfl⟩
  have h1 (i) := (re k K D.X s D.b h.branch w _ (Dua_100.pow_mul_mem_of_span_mul_le hf i)).2.2.2 _ hj.1 hj.2.1
  simp only [map_sum, Derivation.map_smul]
  exact ⟨BaseChangeCompatibility.pol_100 cl _ fun i _ => BaseChangeCompatibility.smul cl ⟨(h1 i).1, rfl⟩ _, BaseChangeCompatibility.pol_100 cl _ fun i _ => BaseChangeCompatibility.smul cl ⟨(h1 i).2, rfl⟩ _⟩

theorem generator_row_base_change (cl : Bou_101) (re : Regular_1) (t : IndicatorDecomposition g M) (j : Fin M) : BaseChangeCompatibility (D.Q j) (D.gen t) (D.exists_integral_matrix_of_real_roots.row t j) := by
  simp only [RootEnumerationCertificate.row, Matrix.of_apply, lattice_coordinate_eq_sum_mul]
  exact (((h.linear_combination_derivation_bound cl re h.p _ j).1.mul cl (h.linear_combination_derivation_bound cl re h.p _ j).2).fg_adjoin_and_is_transcendence_basis cl
    ((h.linear_combination_derivation_bound cl re h.p _ j).1.mul cl (h.linear_combination_derivation_bound cl re h.p _ j).2)).mul cl (h.linear_combination_derivation_bound cl re h.q _ j).1

theorem integral_eigenvalue_bound_nonneg (chart_linear_comp_eq_transition : FieldPointFunctor) (t : IndicatorDecomposition g M) : 0 ≤ D.exists_integral_matrix_of_real_roots.exists_integral_eigenvalue_bound v t := by
  obtain ⟨_, h1, -⟩ := local_simple_root_criterion v D.exists_integral_matrix_of_real_roots.B (h.exists_nonzero_of_weight v chart_linear_comp_eq_transition (w := 7) (by omega) (by omega)) t.1
  obtain ⟨_, h2, -⟩ := local_simple_root_criterion v D.exists_integral_matrix_of_real_roots.B (h.exists_nonzero_of_weight v chart_linear_comp_eq_transition (w := 7) (by omega) (by omega)) t.2.1
  obtain ⟨_, h3, -⟩ := local_simple_root_criterion v D.exists_integral_matrix_of_real_roots.C (h.exists_nonzero_of_weight v chart_linear_comp_eq_transition (w := 17) (by omega) (by omega)) t.2.2
  rw [RootEnumerationCertificate.exists_integral_eigenvalue_bound, h1, h2, h3]
  positivity

theorem minor_bound_nonneg (chart_linear_comp_eq_transition : FieldPointFunctor) : 0 ≤ D.exists_integral_matrix_of_real_roots.exi_138 v :=
  Real.iSup_nonneg fun _ => mul_nonneg (Real.iSup_nonneg fun _ => mul_nonneg (v.nonneg _)
    (Finset.prod_nonneg fun _ _ => (h.local_factor_pos v chart_linear_comp_eq_transition (by omega) le_rfl _).le))
    (Finset.prod_nonneg fun _ _ => h.integral_eigenvalue_bound_nonneg v chart_linear_comp_eq_transition _)

variable (cl : Bou_101) (re : Regular_1) (chart_linear_comp_eq_transition : FieldPointFunctor) (transformed_chart_value : ObservableFiltrationHypotheses)
include cl re chart_linear_comp_eq_transition

theorem valuation_bound_linear_combination (wed_100 : IsNonarchimedean v) {T : Type} [Fintype T] (ι : T → IndicatorDecomposition g M) (c : Fin (dim g 32) → T → k) {t : ℝ}
    (ht : 0 ≤ t) (hc : ∀ i a, v (c i a) ≤ t * D.exists_integral_matrix_of_real_roots.exists_integral_eigenvalue_bound v (ι a)) :
    valuation_constant v (derivation_bound_of_polynomial_system D.Q fun i => ∑ a, c i a • D.gen (ι a)) (wt v D.exists_integral_matrix_of_real_roots.b D.exists_integral_matrix_of_real_roots.ξ 32) ≤ t ^ dim g 32 * D.exists_integral_matrix_of_real_roots.exi_138 v := by
  have e : (derivation_bound_of_polynomial_system D.Q fun i => ∑ a, c i a • D.gen (ι a)) = Matrix.of c * D.exists_integral_matrix_of_real_roots.row.submatrix ι id := by
    ext i j
    exact (BaseChangeCompatibility.pol_100 cl _ fun a _ => (h.generator_row_base_change cl re (ι a) j).smul cl _).2
  rw [e]
  exact weighted_sum_valuation_bound v wed_100 (h.local_factor_pos v chart_linear_comp_eq_transition (by omega) le_rfl) _ _ (fun a => D.exists_integral_matrix_of_real_roots.exists_integral_eigenvalue_bound v (ι a)) ht (h.minor_bound_nonneg v chart_linear_comp_eq_transition) hc
    fun a => le_ciSup (f := fun a : Fin (dim g 32) → IndicatorDecomposition g M => valuation_constant v (D.exists_integral_matrix_of_real_roots.row.submatrix a id)
      (wt v D.exists_integral_matrix_of_real_roots.b D.exists_integral_matrix_of_real_roots.ξ 32) * ∏ i, D.exists_integral_matrix_of_real_roots.exists_integral_eigenvalue_bound v (a i)) (Set.finite_range _).bddAbove fun i => ι (a i)

include transformed_chart_value

omit cl re in
theorem exists_ring_model_of_galois_rat_func : ∃ ι : Fin (dim g 7) × Fin (dim g 7) × Fin (dim g 17) → IndicatorDecomposition g M, (∀ t, 0 < D.exists_integral_matrix_of_real_roots.exists_integral_eigenvalue_bound v (ι t)) ∧
    ∀ a a' c, ∃ x : _ → k, D.exists_auxiliary_polynomial_degree_bound a a' c = ∑ t, x t • D.gen (ι t) ∧ (isi_100 v D.exists_integral_matrix_of_real_roots.B (wt v D.exists_integral_matrix_of_real_roots.b D.exists_integral_matrix_of_real_roots.ξ 7) a ≤ 1 →
      isi_100 v D.exists_integral_matrix_of_real_roots.B (wt v D.exists_integral_matrix_of_real_roots.b D.exists_integral_matrix_of_real_roots.ξ 7) a' ≤ 1 → isi_100 v D.exists_integral_matrix_of_real_roots.C (wt v D.exists_integral_matrix_of_real_roots.b D.exists_integral_matrix_of_real_roots.ξ 17) c ≤ 1 →
        ∀ t, v (x t) ≤ D.exists_integral_matrix_of_real_roots.exists_integral_eigenvalue_bound v (ι t)) := by
  obtain ⟨σ, p1, p2⟩ := exists_witt_coefficients_of_support_bound v D.exists_integral_matrix_of_real_roots.B transformed_chart_value (h.local_factor_pos v chart_linear_comp_eq_transition (w := 7) (by omega) (by omega))
    ((chart_linear_comp_eq_transition k K D.X s D.b h.branch N 7 M D.Q _ D.p (by omega) (h.exists_integral_tuple_of_valuation_bound.mono (by omega)) h.eq_zero_of_grid_vanishing (Dua_100.pow_mul_mem_of_span_mul_le h.p)).1 h.p.1)
  obtain ⟨σ', bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_witt_coefficients_of_support_bound v D.exists_integral_matrix_of_real_roots.C transformed_chart_value (h.local_factor_pos v chart_linear_comp_eq_transition (w := 17) (by omega) (by omega))
    ((chart_linear_comp_eq_transition k K D.X s D.b h.branch N 17 M D.Q _ D.q (by omega) (h.exists_integral_tuple_of_valuation_bound.mono (by omega)) h.eq_zero_of_grid_vanishing (Dua_100.pow_mul_mem_of_span_mul_le h.q)).1 h.q.1)
  refine ⟨fun t => ((σ, t.1), (σ, t.2.1), (σ', t.2.2)), fun t => mul_pos (mul_pos (p1 _) (p1 _)) (bracket_quadratic_form_le _),
    fun a a' c => ?_⟩
  obtain ⟨x, x1, deformed_anticommutator⟩ := p2 a
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := p2 a'
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := definable_formula_exists_arrays c
  refine ⟨fun t => x t.1 * y t.2.1 * z t.2.2, ?_, fun h1 h2 h3 t => ?_⟩
  · rw [x1, mixed_anticommutator_eq_scaled_delta, map_zeta_ratio_inv_action, trilinear_map_sum_smul]
    rfl
  · rw [map_mul, map_mul]
    exact mul_le_mul (mul_le_mul (deformed_anticommutator h1 _) (y2 h2 _) (v.nonneg _) (p1 _).le) (determinant_product_equations_of_fintype h3 _) (v.nonneg _)
      (mul_pos (p1 _) (p1 _)).le

theorem valuation_bound_of_integral_coordinates (wed_100 : IsNonarchimedean v) (φ : Fin (dim g 32) → K) (hφ : ∀ i, φ i ∈ exists_simultaneous_valuation_witness v {ψ | ∃ a a' c,
    isi_100 v D.exists_integral_matrix_of_real_roots.B (wt v D.exists_integral_matrix_of_real_roots.b D.exists_integral_matrix_of_real_roots.ξ 7) a ≤ 1 ∧ isi_100 v D.exists_integral_matrix_of_real_roots.B (wt v D.exists_integral_matrix_of_real_roots.b D.exists_integral_matrix_of_real_roots.ξ 7) a' ≤ 1 ∧
      isi_100 v D.exists_integral_matrix_of_real_roots.C (wt v D.exists_integral_matrix_of_real_roots.b D.exists_integral_matrix_of_real_roots.ξ 17) c ≤ 1 ∧ ψ = D.exists_auxiliary_polynomial_degree_bound a a' c}) :
    valuation_constant v (derivation_bound_of_polynomial_system D.Q φ) (wt v D.exists_integral_matrix_of_real_roots.b D.exists_integral_matrix_of_real_roots.ξ 32) ≤ D.exists_integral_matrix_of_real_roots.exi_138 v := by
  obtain ⟨ι, h1, h2⟩ := h.exists_ring_model_of_galois_rat_func v chart_linear_comp_eq_transition transformed_chart_value
  have key (i) : ∃ c : _ → k, (∀ a, v (c a) ≤ 1 * D.exists_integral_matrix_of_real_roots.exists_integral_eigenvalue_bound v (ι a)) ∧ φ i = ∑ a, c a • D.gen (ι a) := by
    obtain ⟨n, c, q, h3, h4⟩ := hφ i
    choose a a' c' n1 power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power e using fun l => (h3 l).1
    choose x x1 deformed_anticommutator using fun l => h2 (a l) (a' l) (c' l)
    refine ⟨fun t => ∑ l, c l * x l t, fun t => AbsoluteValueIndependence_1.bound_of_disjoint_prime_supports wed_100 _ _ (by simpa using (h1 t).le) fun l _ => ?_, ?_⟩
    · rw [map_mul]
      exact mul_le_mul (h3 l).2 (deformed_anticommutator l (n1 l) (power_growth_estimate_of_le_pow l) (polynomial_bound_by_sixth_power l) t) (v.nonneg _) zero_le_one
    · simp only [h4, e, x1, Finset.smul_sum, Finset.sum_smul, smul_smul]
      exact Finset.sum_comm
  choose c c1 c2 using key
  simpa [← c2] using h.valuation_bound_linear_combination v cl re chart_linear_comp_eq_transition wed_100 ι c zero_le_one c1

theorem minor_bound_pos (sp : IntegralZeroSetBounds.EquivariantRadialContraction) (exists_nonarchimedean_approximation : wronskian_product_span_inclusion) (wed_100 : IsNonarchimedean v) : 0 < D.exists_integral_matrix_of_real_roots.exi_138 v := by
  obtain ⟨ι, h1, h2⟩ := h.exists_ring_model_of_galois_rat_func v chart_linear_comp_eq_transition transformed_chart_value
  obtain ⟨e, he⟩ := (exists_filtered_section_pair sp D.X h.prime_matrix_condition_of_siegel_geometry h.two).2 32 (by omega)
  have key (i) : ∃ c : _ → k, ∑ a, c a • D.gen (ι a) = e i := by
    refine (Submodule.mem_span_range_iff_exists_fun k).mp (Submodule.span_le.mpr ?_
      (exists_nonarchimedean_approximation k K D.X (h.prime_matrix_condition_of_siegel_geometry ▸ h.two) (Dua_100.pow_mul_mem_of_span_mul_le he i)))
    rintro _ ⟨a, ha, a', ha', c, hc, rfl⟩
    obtain ⟨a, rfl⟩ := dual_tangent_family_spans h.p ha
    obtain ⟨a', rfl⟩ := dual_tangent_family_spans h.p ha'
    obtain ⟨c, rfl⟩ := dual_tangent_family_spans h.q hc
    obtain ⟨x, hx, -⟩ := h2 a a' c
    exact (Submodule.mem_span_range_iff_exists_fun k).mpr ⟨x, hx.symm⟩
  choose c hc using key
  obtain ⟨t, ht⟩ := (Set.finite_range fun x : _ × _ => v (c x.1 x.2) / D.exists_integral_matrix_of_real_roots.exists_integral_eigenvalue_bound v (ι x.2)).bddAbove
  have h3 := h.valuation_bound_linear_combination v cl re chart_linear_comp_eq_transition wed_100 ι c (le_max_left 0 t) fun i a =>
    (div_le_iff₀ (h1 a)).mp ((ht ⟨(i, a), rfl⟩).trans (le_max_right _ _))
  simp only [hc] at h3
  have h4 := ((transformed_chart_value k _ _ (derivation_bound_of_polynomial_system D.Q e)).2 v _ fun j => (h.local_factor_pos v chart_linear_comp_eq_transition (by omega) le_rfl j).le).2.2.2.2
    ((chart_linear_comp_eq_transition k K D.X s D.b h.branch N 32 M D.Q _ e (by omega) h.exists_integral_tuple_of_valuation_bound h.eq_zero_of_grid_vanishing (Dua_100.pow_mul_mem_of_span_mul_le he)).1 he.1)
    (h.local_factor_pos v chart_linear_comp_eq_transition (by omega) le_rfl)
  exact pos_of_mul_pos_right (h4.trans_le h3) (by positivity)

end MarkedFrame.PolynomialBranchConditions

end w_arith.ValuedFieldExtensions_5.wit_100.SignedPairingIdentities
