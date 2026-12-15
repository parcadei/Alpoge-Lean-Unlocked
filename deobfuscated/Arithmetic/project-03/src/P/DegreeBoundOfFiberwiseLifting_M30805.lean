module
public import P.MonicOfMonicSpecializations_M79378
public import P.CoeffSumBivariateEqZero_M56522

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, Mie_100 (k o) (K o)] {σ : ValuativeRankOneBounds}
  [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.FilteredRationalSection → B[X][Y]}

namespace ValuativeRankOneBounds

omit [∀ o, CharZero (k o)] in
private theorem polynomial_coordinate_expansion {R : Type} [CommRing R] (N' : σ.FilteredRationalSection → R[X][Y]) (M : Fin 2 → R[X][Y]) {d : ℕ}
    (T : Fin 2 × degree_polynomial_data d → R) :
    ∑ l : Fin 2 × degree_polynomial_data d, T l • (σ.polynomial_coordinate_value N' (σ.base l.1) d
        (monomial l.2.1.2.val (monomial l.2.1.1.val 1)) * M l.1) =
      ∑ b, σ.polynomial_coordinate_value N' (σ.base b) d (coordinate_reindex_condition fun q => T (b, q)) * M b := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coordinate_polynomial_eq_sum, polynomial_coordinate_value, polynomial_map_sum_smul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mul_assoc]
  rfl

omit [∀ o, CharZero (k o)] in
private theorem chart_coordinate_ratio_mul_eval {F L : Type} [Field F] [Field L] [Algebra F L] {x y : L}
    {G' : σ.Γ → F[X][Y]} {N' : σ.FilteredRationalSection → F[X][Y]} (h : σ.MonicFamilyConditions x y G' N') (c : σ.Γ) (j : Fin 3) :
    σ.chart_coordinate x y G' N' c j / σ.chart_coordinate x y G' N' c 0 * aevalAeval x y (N' (σ.s c 0)) =
      aevalAeval x y (N' (σ.s c j)) := by
  have h1 := h.presentation_derivative_ne_zero.2.2
  have h2 : aevalAeval x y (N' (σ.s c 0)) ≠ 0 := by
    intro e
    apply h.ne_zero c
    simp only [chart_coordinate, bivariate_polynomial_value, bivariate_eval_term, e, zero_div]
  simp only [chart_coordinate, bivariate_polynomial_value, bivariate_eval_term]
  field_simp

omit [∀ o, CharZero (k o)] in
private theorem affine_chart_sections_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {G' : σ.Γ → R[X][Y]}
    {N' : σ.FilteredRationalSection → R[X][Y]} {c : σ.Γ} {w : ℕ} {u u' : R[X][Y]} (hT : σ.AffineChartSections G' N' c w u u') :
    σ.AffineChartSections (fun c => (G' c).map (mapRingHom f)) (fun s => (N' s).map (mapRingHom f)) c w
      (u.map (mapRingHom f)) (u'.map (mapRingHom f)) := by
  have := Polynomial.map_dvd (mapRingHom f) hT
  simpa only [AffineChartSections, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, derivative_map,
    polynomial_coordinate_value_map, bivariate_polynomial_map, polynomial_family_map] using this

omit [∀ o, CharZero (k o)] [∀ o, IsAlgClosed (k o)] in
private theorem specialize_affine_chart_sections (hB : FiberwiseLinearLifting ev) {G' : σ.Γ → B[X][Y]} {N' : σ.FilteredRationalSection → B[X][Y]} {c : σ.Γ}
    {w : ℕ} {u u' : B[X][Y]} (hG : (G' σ.subfield_degree_condition_holds_1).Monic)
    (h : ∀ o, σ.AffineChartSections (fun c => (G' c).map (mapRingHom (ev o))) (fun s => (N' s).map (mapRingHom (ev o))) c
      w (u.map (mapRingHom (ev o))) (u'.map (mapRingHom (ev o)))) :
    σ.AffineChartSections G' N' c w u u' := by
  refine hB.galois_prime_set_estimate hG fun o => ?_
  have := h o
  simpa only [AffineChartSections, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, derivative_map,
    polynomial_coordinate_value_map, bivariate_polynomial_map, polynomial_family_map] using this

omit [∀ o, CharZero (k o)] in
private theorem map_indexed_bivariate_polynomial {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (a : Fin (n + 1) × Fin (n - 1)) : (indexed_bivariate_polynomial R n a).map (mapRingHom f) = indexed_bivariate_polynomial S n a := by
  simp [indexed_bivariate_polynomial]

theorem filtered_section_condition.derivative_power_expansion (h : σ.filtered_section_condition ev ξ υ G N) (hB : FiberwiseLinearLifting ev) :
    ∃ u : Fin 2 → B[X][Y], (∀ j, σ.bivariate_weight_condition ev ξ υ G 40 (u j)) ∧
      G σ.subfield_degree_condition_holds_1 ∣ N (σ.s (σ.base 1) 0) ^ 19 - (u 0 * N (σ.s σ.subfield_degree_condition_holds_1 0) ^ 9 +
        u 1 * (N (σ.s σ.subfield_degree_condition_holds_1 0) ^ 8 * derivative (G σ.subfield_degree_condition_holds_1) ^ (4 * σ.eight_times_genus_sub_one))) := by
  obtain ⟨u, hu, hdvd⟩ := h.regular_polynomial_representation hB (J := Fin 2) (w := fun _ => 40) (fun _ => by norm_num)
    (N (σ.s (σ.base 1) 0) ^ 19)
    ![N (σ.s σ.subfield_degree_condition_holds_1 0) ^ 9, N (σ.s σ.subfield_degree_condition_holds_1 0) ^ 8 * derivative (G σ.subfield_degree_condition_holds_1) ^ (4 * σ.eight_times_genus_sub_one)]
    fun o => by
      obtain ⟨α, hα, γ, hγ, e⟩ := (h o).derivative_power_expansion
      refine ⟨![α, γ], fun j => by fin_cases j <;> assumption, ?_⟩
      have hy := (h o).polynomial_data_of_core.presentation_derivative_ne_zero.2.2
      simp only [chart_coordinate, bivariate_polynomial_value, bivariate_eval_term] at e hy
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Polynomial.map_pow, Polynomial.map_mul, map_pow, map_mul, derivative_map] at e hy ⊢
      set y := aevalAeval (ξ o) (υ o) ((derivative (G σ.subfield_degree_condition_holds_1)).map (mapRingHom (ev o)))
      have e2 : aevalAeval (ξ o) (υ o) ((N (σ.s (σ.base 1) 0)).map (mapRingHom (ev o))) ^ 19 =
          (y ^ (4 * σ.eight_times_genus_sub_one)) ^ 19 * (α * (aevalAeval (ξ o) (υ o) ((N (σ.s σ.subfield_degree_condition_holds_1 0)).map
            (mapRingHom (ev o))) / y ^ (4 * σ.eight_times_genus_sub_one)) ^ 9 + γ * (aevalAeval (ξ o) (υ o)
            ((N (σ.s σ.subfield_degree_condition_holds_1 0)).map (mapRingHom (ev o))) / y ^ (4 * σ.eight_times_genus_sub_one)) ^ 8) := by
        rw [← e, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hy))]
      rw [e2]
      field_simp
      ring
  refine ⟨u, hu, ?_⟩
  convert hdvd using 2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem filtered_section_condition.degree_bound_of_fiberwise_lifting (h : σ.filtered_section_condition ev ξ υ G N) (hB : FiberwiseLinearLifting ev)
    (hN : ∀ s, bivariate_total_degree_le_1 (σ.wt s * σ.eight_times_genus_sub_one ^ 2) (N s)) (hinf : σ.finite_polynomial_family_condition G N) :
    ∃ x : σ.ChartCoefficientIndex → B, Core x ∧ exists_local_hypersurface_presentation x = G ∧ section_polynomial x = N := by
  classical
  have h_monic_17 := fun c => h.monic_of_monic_specializations hB c
  have hreg : ∀ s, σ.bivariate_weight_condition ev ξ υ G (σ.wt s) (N s) := fun s => ⟨hN s, fun o => (h o).mem s⟩
  choose h_arg_6982 h_arg_8849 using fun c s => h.exists_affine_chart_sections hB c (σ.local_factor_pos s) (hreg s)
  let four_point_parameter : ∀ c s, degree_polynomial_data (σ.wt s * σ.eight_times_genus_sub_one ^ 2) → B := fun c s =>
    if c = σ.subfield_degree_condition_holds_1 then bivariate_coeff_1 _ (N s) else h_arg_6982 c s
  have h_loc_23258 : ∀ s, coordinate_reindex_condition (four_point_parameter σ.subfield_degree_condition_holds_1 s) = N s := fun s => by
    simp only [four_point_parameter, ↓reduceIte]
    exact reconstruct_bivariate_coefficients_1 (hN s)
  have hT : ∀ c s, σ.AffineChartSections G N c (σ.wt s) (N s) (coordinate_reindex_condition (four_point_parameter c s)) := by
    intro c s
    by_cases hc : c = σ.subfield_degree_condition_holds_1
    · rw [hc, h_loc_23258]
      exact specialize_affine_chart_sections hB (h_monic_17 _).1 fun o => ((h o).polynomial_data_of_core.affine_chart_sections_iff_eval_eq σ.subfield_degree_condition_holds_1 _
        ((hN s).map _)).2 ((h o).polynomial_data_of_core.chart_eval_eq_bivariate_value _ _).symm
    · simp only [four_point_parameter, hc, ↓reduceIte]
      exact h_arg_8849 c s
  have com_102 : ∀ o c s, σ.bivariate_polynomial_value (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) (σ.wt s)
      ((N s).map (mapRingHom (ev o))) = σ.weighted_bivariate_value (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
        (fun s => (N s).map (mapRingHom (ev o))) c (σ.wt s) ((coordinate_reindex_condition (four_point_parameter c s)).map (mapRingHom (ev o))) :=
    fun o c s => ((h o).polynomial_data_of_core.affine_chart_sections_iff_eval_eq c _ ((reindex_preserves_degree_bound _).map _)).1 (affine_chart_sections_map _ (hT c s))
  have hunit : ∀ c, ∃ A : degree_polynomial_data (σ.eight_times_genus_sub_one + 8) → B, G c ∣ derivative (G c) ^ (4 * σ.eight_times_genus_sub_one + 1) -
      coordinate_reindex_condition (four_point_parameter c (σ.s c 0)) * coordinate_reindex_condition A := by
    intro c
    refine hB.polynomial_solution_of_specializations (h_monic_17 c).1 (LinearMap.mulLeft B (coordinate_reindex_condition (four_point_parameter c (σ.s c 0))))
      (fun o => LinearMap.mulLeft (k o) ((coordinate_reindex_condition (four_point_parameter c (σ.s c 0))).map (mapRingHom (ev o))))
      (fun o q => by simp [Polynomial.map_mul]) fun o => ?_
    have e1 := com_102 o c (σ.s c 0)
    have e2 := congrArg (fun w => σ.weighted_bivariate_value (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
      (fun s => (N s).map (mapRingHom (ev o))) c w ((coordinate_reindex_condition (four_point_parameter c (σ.s c 0))).map (mapRingHom (ev o))))
      (σ.weight_eq_four c 0)
    have spe_100 := congrArg (fun w => σ.bivariate_polynomial_value (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) w
      ((N (σ.s c 0)).map (mapRingHom (ev o)))) (σ.weight_eq_four c 0)
    obtain ⟨V, hV, h_loc_17015⟩ := (h o).exists_bounded_derivative_power_congruence c
      (u := (coordinate_reindex_condition (four_point_parameter c (σ.s c 0))).map (mapRingHom (ev o))) (by
        simp only [chart_coordinate]
        rw [← spe_100, e1, e2])
    refine ⟨V, hV, ?_⟩
    simpa [Polynomial.map_pow, derivative_map] using h_loc_17015
  have hirr : ∀ c, ∃ L : Fin (σ.eight_times_genus_sub_one + 1) × Fin (σ.eight_times_genus_sub_one - 1) → degree_polynomial_data (4 * σ.eight_times_genus_sub_one) → B,
      coefficient_family_condition L fun a => scalar_extension_ternary (G c) (derivative (G c)) (indexed_bivariate_polynomial B σ.eight_times_genus_sub_one a) %ₘ G c := by
    intro c
    obtain ⟨hm, -, hG, hG'⟩ := h_monic_17 c
    refine hB.specialized_polynomial_divisibility hm hG'
      (fun a => (hG.scalar_extension_ternary hG.derivative_coeff_bound (indexed_polynomial_bidegree_bound a)).mono ?_) fun o t ht => ?_
    · have := σ.eight_le_genus_bound
      omega
    · simp only [← scalar_extension_ternary_map, map_indexed_bivariate_polynomial, ← derivative_map] at ht
      exact ((h o).exists_chart_for_parameter_fiber c).energy_gap_le_perturbed_norm_sq.coefficients_zero_of_scalar_extension_dvd ((h o).natDegree_eq c) t ht
  have hnz : ∀ c, ∃ L : Unit → degree_polynomial_data (4 * σ.eight_times_genus_sub_one ^ 3) → B,
      coefficient_family_condition L fun _ => (N (σ.s c 0) * σ.bivariate_polynomial_1 G N c) %ₘ G σ.subfield_degree_condition_holds_1 := by
    intro c
    obtain ⟨hm, -, -, hG'⟩ := h_monic_17 σ.subfield_degree_condition_holds_1
    have h4 : ∀ j, bivariate_total_degree_le_1 (4 * σ.eight_times_genus_sub_one ^ 2) (N (σ.s c j)) := fun j => by
      have := hN (σ.s c j)
      rwa [σ.weight_eq_four] at this
    refine hB.specialized_polynomial_divisibility hm hG'
      (fun _ => ((h4 0).mul (bivariate_total_degree_le_1.polynomial_map_of_coefficients (h4 0) (h4 1) (h4 2) (σ.eight_times_genus_sub_one - 1)
        (derivative (G c)))).mono ?_) fun o t ht => ?_
    · obtain ⟨m, hm'⟩ : ∃ m, σ.eight_times_genus_sub_one = m + 1 := ⟨σ.eight_times_genus_sub_one - 1, by have := σ.eight_le_genus_bound; omega⟩
      rw [hm', Nat.add_sub_cancel]
      exact le_of_eq (by ring)
    · have hp := (h o).polynomial_data_of_core
      have h0 := hp.presentation_derivative_ne_zero.1.laurent_aeval_eq_zero_iff.2 ht
      simp only [Finset.univ_unique, Finset.sum_singleton, map_smul] at h0
      funext a
      rcases smul_eq_zero.1 h0 with h1 | h1
      · exact h1
      · exfalso
        apply ((h o).exists_chart_for_parameter_fiber c).eval_triple_ne_zero_of_smooth
        rw [← hp.chart_coordinate_eval_1 c]
        simp only [bivariate_polynomial_value, bivariate_eval_term, bivariate_polynomial_map, ← Polynomial.map_mul, h1, zero_div]
  have hcov : ∀ b j, ∃ T : Fin 2 × degree_polynomial_data (3 * σ.eight_times_genus_sub_one + 1) → B,
      G σ.subfield_degree_condition_holds_1 ∣ N (σ.s (σ.base b) j) ^ (4 * σ.eight_times_genus_sub_one + 1) - ∑ b', σ.polynomial_coordinate_value N (σ.base b')
        (3 * σ.eight_times_genus_sub_one + 1) (coordinate_reindex_condition fun q => T (b', q)) *
          (N (σ.s (σ.base b') 0) * σ.bivariate_polynomial_1 G N (σ.base b')) := by
    intro b j
    refine (hB.span_finrank_bound (κ := Unit) (fun _ => (h_monic_17 σ.subfield_degree_condition_holds_1).1)
      (c := fun _ => N (σ.s (σ.base b) j) ^ (4 * σ.eight_times_genus_sub_one + 1))
      (fun _ (l : Fin 2 × degree_polynomial_data (3 * σ.eight_times_genus_sub_one + 1)) => σ.polynomial_coordinate_value N (σ.base l.1) (3 * σ.eight_times_genus_sub_one + 1)
        (monomial l.2.1.2.val (monomial l.2.1.1.val 1)) *
        (N (σ.s (σ.base l.1) 0) * σ.bivariate_polynomial_1 G N (σ.base l.1))) fun o => ?_).imp fun T hT' => ?_
    · obtain ⟨A, hA, h_loc_17015⟩ := (h o).derivative_power_interpolation_identity (σ.base b) j
      refine ⟨fun l => bivariate_coeff_1 _ (A l.1) l.2, fun _ => ?_⟩
      have e := polynomial_coordinate_expansion (d := 3 * σ.eight_times_genus_sub_one + 1) (fun s => (N s).map (mapRingHom (ev o)))
        (fun b' => (N (σ.s (σ.base b') 0)).map (mapRingHom (ev o)) *
          σ.bivariate_polynomial_1 (fun c => (G c).map (mapRingHom (ev o))) (fun s => (N s).map (mapRingHom (ev o))) (σ.base b'))
        fun l => bivariate_coeff_1 _ (A l.1) l.2
      simp only [reconstruct_bivariate_coefficients_1 (hA _)] at e
      simp only [Polynomial.map_mul, Polynomial.map_pow, ← polynomial_coordinate_value_map, ← bivariate_polynomial_map, Polynomial.map_monomial,
        coe_mapRingHom, map_one]
      rw [e]
      exact h_loc_17015
    · have := hT' ()
      rwa [polynomial_coordinate_expansion N (fun b' => N (σ.s (σ.base b') 0) * σ.bivariate_polynomial_1 G N (σ.base b'))] at this
  have hbase : ∀ o, σ.MonicFamilyConditions (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
      (fun s => (N s).map (mapRingHom (ev o))) := fun o => (h o).polynomial_data_of_core
  have h_le_7290 : G σ.subfield_degree_condition_holds_1 ∣ N (σ.s σ.subfield_degree_condition_holds_1 1) - C X * N (σ.s σ.subfield_degree_condition_holds_1 0) := by
    refine hB.galois_prime_set_estimate (h_monic_17 _).1 fun o => ?_
    apply (hbase o).presentation_derivative_ne_zero.1.laurent_aeval_eq_zero_iff.1
    have e := chart_coordinate_ratio_mul_eval (hbase o) σ.subfield_degree_condition_holds_1 1
    have hx := (hbase o).inherited_polynomial_eq
    simp only [x_coord, triple_invariant] at hx
    rw [hx] at e
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_sub, map_mul, Polynomial.map_C, coe_mapRingHom,
      Polynomial.map_X, aevalAeval_X]
    rw [← e, sub_self]
  have h_loc_2453 : G σ.subfield_degree_condition_holds_1 ∣ N (σ.s σ.subfield_degree_condition_holds_1 2) - Y * N (σ.s σ.subfield_degree_condition_holds_1 0) := by
    refine hB.galois_prime_set_estimate (h_monic_17 _).1 fun o => ?_
    apply (hbase o).presentation_derivative_ne_zero.1.laurent_aeval_eq_zero_iff.1
    have e := chart_coordinate_ratio_mul_eval (hbase o) σ.subfield_degree_condition_holds_1 2
    have hy := (hbase o).polynomial_data_eq
    simp only [affine_y, ternary_expression] at hy
    rw [hy] at e
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_sub, map_mul, Polynomial.map_X, aevalAeval_Y]
    rw [← e, sub_self]
  have h_mem_1469 : ∀ c, G σ.subfield_degree_condition_holds_1 ∣ σ.polynomial_coordinate_value N c σ.eight_times_genus_sub_one (G c) := by
    intro c
    refine hB.galois_prime_set_estimate (h_monic_17 _).1 fun o => ?_
    apply (hbase o).presentation_derivative_ne_zero.1.laurent_aeval_eq_zero_iff.1
    rw [← polynomial_coordinate_value_map, aeval_bivariate_reduction (chart_coordinate_ratio_mul_eval (hbase o) c 1) (chart_coordinate_ratio_mul_eval (hbase o) c 2)
      ((h_monic_17 c).2.2.1.map _)]
    have := ((h o).exists_chart_for_parameter_fiber c).energy_gap_le_perturbed_norm_sq.aeval_eq_zero
    simp only [triple_invariant, ternary_expression] at this
    rw [this, mul_zero]
  choose U hU using hunit
  choose LieStructureConstants h_loc_11844 using hirr
  choose BranchedFiberData h_le_4045 using hnz
  choose relation_witness_compatible hme_102 using hcov
  let x : σ.ChartCoefficientIndex → B := fun v => match v with
    | .eqn c q => bivariate_coeff_1 σ.eight_times_genus_sub_one (G c) q
    | .num c s q => four_point_parameter c s q
    | .unit c q => U c q
    | .cover b j b' q => relation_witness_compatible b j (b', q)
    | .irred c a q => LieStructureConstants c a q
    | .nonzero c q => BranchedFiberData c () q
  have hE : exists_local_hypersurface_presentation x = G :=
    funext fun c => reconstruct_bivariate_coeff (h_monic_17 c).2.1 (h_monic_17 c).2.2.1
  have h_le_2509 : section_polynomial x = N := funext h_loc_23258
  have h_loc_3752 : padic_auxiliary_polynomial_1 x = G σ.subfield_degree_condition_holds_1 := congrFun hE _
  refine ⟨x, ⟨fun c => ?_, fun c => ?_, fun c => ?_, ?_, ?_, fun c => ?_, fun c s => ?_, fun b j => ?_, ?_⟩,
    hE, h_le_2509⟩
  · rw [hE]
    exact h_loc_11844 c
  · rw [hE]
    exact dvd_sub_comm.1 (hU c)
  · rw [hE, h_le_2509, h_loc_3752]
    exact h_le_4045 c
  · rw [h_le_2509, h_loc_3752]
    exact h_le_7290
  · rw [h_le_2509, h_loc_3752]
    exact h_loc_2453
  · rw [hE, h_le_2509, h_loc_3752]
    exact h_mem_1469 c
  · rw [hE, h_le_2509]
    exact hT c s
  · rw [hE, h_le_2509, h_loc_3752]
    exact hme_102 b j
  · rw [hE, h_le_2509]
    exact hinf

omit [∀ o, IsAlgClosed (k o)] [∀ o, Mie_100 (k o) (K o)] [∀ o, CharZero (k o)] in
theorem filtered_section_condition.weighted_section_degree_bound {x : σ.ChartCoefficientIndex → B} (h : σ.filtered_section_condition ev ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x))
    (hB : FiberwiseLinearLifting ev) {α : Type} [Fintype α] [DecidableEq α] {w d : ℕ} {f : α → σ.FilteredRationalSection} (hf : ∀ a, σ.wt (f a) = w)
    (hd : w * σ.eight_times_genus_sub_one ^ 2 ≤ d)
    (hind : ∀ o, LinearIndependent (k o) fun a => σ.local_binary_evaluation ev ξ υ (exists_local_hypersurface_presentation x) o w (section_polynomial x (f a))) :
    ∃ L : α → degree_polynomial_data d → B, independent_embedding_ranges x f L := by
  obtain ⟨hm, -, -, hd'⟩ := h.monic_of_monic_specializations hB σ.subfield_degree_condition_holds_1
  refine hB.specialized_polynomial_divisibility hm hd' (fun a => (auxiliary_transform_degree_bound x _ _).mono (by rw [hf a]; exact hd))
    fun o t ht => ?_
  have hp := (h o).polynomial_data_of_core.presentation_derivative_ne_zero
  have key := (hp.1.bivariate_eval_eq_iff_dvd_sub hp.2.1 σ.eight_times_genus_sub_one w
    (∑ a, t a • (section_polynomial x (f a)).map (mapRingHom (ev o))) 0).2 (by simpa using ht)
  rw [bivariate_eval_sum_smul] at key
  funext a
  refine Fintype.linearIndependent_iff.1 (hind o) t ?_ a
  simpa [local_binary_evaluation, bivariate_polynomial_value, bivariate_eval_term] using key

end ValuativeRankOneBounds

end w_arith.scalar_extension_condition_1
