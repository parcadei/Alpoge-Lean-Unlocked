import P.IntegralLieMatrixRealization_M70006
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open Matrix Complex
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100 GeneratedFunctionAlgebra arithmetic_point_condition)

def definable_relation_of_terms (n X : ℕ) : ℕ := (n + 3) * X * X
def complex_function_space (n c X : ℕ) : ℕ := c * (definable_relation_of_terms n X * (n + 4 + (X ^ c + 1) * definable_relation_of_terms n X) ^ n) + 1
def valuation_cutoff_1 (n c X : ℕ) : ℕ := (X + complex_function_space n c X) ^ c + X ^ c + X
def even_coordinate_form (n c X W N : ℕ) : ℕ := (W + N + N * W + N * W * definable_relation_of_terms n X + 2) ^ c
def arithmetic_parameter_bound_3 (n c c' X l W N : ℕ) : ℕ := N * ((n + 3) * (N * W)) + N * (even_coordinate_form n c' X W N + 1) +
  (X * (even_coordinate_form n c' X W N + X * ((n + 3) * (N * W))) + X + l) + X ^ c

theorem exists_uniform_valuation_cutoff (n c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation : ℕ) : ∃ c : ℕ, ∀ X, 2 ≤ X → ∀ l N, l ≤ valuation_cutoff_1 n c2 X ^ valuation_extension_of_approximation → N ≤ (X + l) ^ integer_ring_criterion_of_saturation →
    arithmetic_parameter_bound_3 n c2 curve_point_bound_of_auxiliary_bounds X l ((X + l) ^ curve_point_vanishing_of_fiber_hypotheses) N ≤ X ^ c := by
  have hR : Int_100 (definable_relation_of_terms n) := ((Int_100.const _).mul Int_100.analytic_at_matrix_of).mul Int_100.analytic_at_matrix_of
  have hK : Int_100 (complex_function_space n c2) := ((Int_100.const _).mul (hR.mul (((Int_100.const (n + 4)).add
    (((Int_100.analytic_at_matrix_of.pow c2).add (Int_100.const 1)).mul hR)).pow n))).add (Int_100.const 1)
  have hY : Int_100 (valuation_cutoff_1 n c2) := (((Int_100.analytic_at_matrix_of.add hK).pow c2).add (Int_100.analytic_at_matrix_of.pow c2)).add Int_100.analytic_at_matrix_of
  have hl : Int_100 fun X => valuation_cutoff_1 n c2 X ^ valuation_extension_of_approximation := hY.pow valuation_extension_of_approximation
  have hW := (Int_100.analytic_at_matrix_of.add hl).pow curve_point_vanishing_of_fiber_hypotheses
  have hN := (Int_100.analytic_at_matrix_of.add hl).pow integer_ring_criterion_of_saturation
  have hE := ((((hW.add hN).add (hN.mul hW)).add ((hN.mul hW).mul hR)).add (Int_100.const 2)).pow curve_point_bound_of_auxiliary_bounds
  have hD := (Int_100.const (n + 3)).mul (hN.mul hW)
  obtain ⟨c, hc⟩ := (((hN.mul hD).add (hN.mul (hE.add (Int_100.const 1)))).add
    (((Int_100.analytic_at_matrix_of.mul (hE.add (Int_100.analytic_at_matrix_of.mul hD))).add Int_100.analytic_at_matrix_of).add hl)).add (Int_100.analytic_at_matrix_of.pow c2)
  refine ⟨c, fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h3 : N ≤ (X + valuation_cutoff_1 n c2 X ^ valuation_extension_of_approximation) ^ integer_ring_criterion_of_saturation := h2.trans (by gcongr)
  have h4 : (X + l) ^ curve_point_vanishing_of_fiber_hypotheses ≤ (X + valuation_cutoff_1 n c2 X ^ valuation_extension_of_approximation) ^ curve_point_vanishing_of_fiber_hypotheses := by gcongr
  generalize (X + l) ^ curve_point_vanishing_of_fiber_hypotheses = W at h4
  unfold arithmetic_parameter_bound_3 even_coordinate_form
  beta_reduce
  gcongr

theorem weighted_counting_bound {n c C R N W b : ℕ} (hN : 0 < N) (hW : 0 < W)
    (h : b * (c * (R * (n + 4 + (C + 1) * R) ^ n) + 1) ≤ c * N) :
    N * W * R * b * ((n + 1) * (N * W) + 2 * N * W + (C + 1) * (N * W * R) + 1) ^ n < N * (N * W) ^ (n + 1) := by
  have padic_field_derivation : 0 < N * W := Nat.mul_pos hN hW
  have h1 : (n + 1) * (N * W) + 2 * N * W + (C + 1) * (N * W * R) + 1 ≤ N * W * (n + 4 + (C + 1) * R) := by
    have : N * W * (n + 4 + (C + 1) * R) = (n + 1) * (N * W) + 2 * N * W + (C + 1) * (N * W * R) + N * W := by ring
    omega
  have h2 : R * (n + 4 + (C + 1) * R) ^ n * b < N := by
    generalize R * (n + 4 + (C + 1) * R) ^ n = a at h ⊢
    by_contra hh
    have h3 := Nat.mul_le_mul_left c (not_lt.1 hh)
    have h4 : b * (c * a + 1) = c * (a * b) + b := by ring
    have : b = 0 := by omega
    subst this
    simp at hh
    omega
  calc _ ≤ N * W * R * b * (N * W * (n + 4 + (C + 1) * R)) ^ n := by gcongr
    _ = R * (n + 4 + (C + 1) * R) ^ n * b * (N * W) ^ (n + 1) := by rw [mul_pow (N * W), pow_succ (N * W)]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_right h2 (pow_pos padic_field_derivation _)

theorem le_div_add_of_mul_le {a X s b h : ℝ} (ha : 1 ≤ a) (hX : 1 ≤ X) (hb : 0 ≤ b) (e : a * X * s ≤ b + a * h) :
    s ≤ h / X + b := by
  have first_variable_not_mem_ideal : 0 < X := by linarith
  have h1 : 1 ≤ a * X := one_le_mul_of_one_le_of_one_le ha hX
  have h2 : a * X * (h / X + b) = a * h + a * X * b := by field_simp
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < a * X)
  rw [h2]
  nlinarith

theorem finite_conjugates_of_integral_tuple {K L : Type} [Field K] [Field L] [Algebra K L] (E : IntermediateField K L) [FiniteDimensional K E]
    (x : E) : (minpoly K (x : L)).natDegree ≤ Module.finrank K E := by
  rw [← IntermediateField.minpoly_eq]
  exact minpoly.natDegree_le x

theorem exists_quartic_duplication_matrix (h_le_5470 : scalar_extension_condition_1.uniform_valuation_power_relation_condition) (hST : scalar_extension_condition_1.binary_polynomial_valuation_condition) (h_loc_21044 : CanonicalHeights_1) (hH : bounded_intermediate_field_generators) (hD : height_bound_condition_3) (h_loc_13838 : valuation_comparison_of_small_coordinate) (h_arg_2923 : tripotent_valuation_extension_condition) (h_arg_1014 : prime_field_principle)
    (h_arg_3214 : number_field_valuation_hypothesis_10) (hP : valuation_extension_condition_17) (g M m n : ℕ) (lv : Ari_100 g M) : ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : PairedCoordinateIndices g M m) (c₀ : FiniteRelationWitnesses g M) (t : SelfAdjointLieProjection g M) (τ τ' : WittCoordinateLift g) (k : Equ_100) [NumberField k] (y : Fin m → k) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : divisor_section_space_1 T →+* ℂ) (N : ℕ) (𝔥 : Lie g) (N₀ : ℕ) (v : HomogeneousDerivationPolynomial g ℤ)
    (v' : ℕ → HomogeneousDerivationPolynomial g ℤ) (𝒬 : Finset ℕ), ModularDivisibilityData I c₀ t τ τ' (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z → y I.z ≠ 0 →
    root_coordinate_condition 𝔥 τ → HomogeneousMetricData 𝔥 N₀ v → Module.finrank ℚ k ≤ X → N₀ ≤ 2 ^ X →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → X < l →
        l ≠ p → intertwining_condition l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (bounded_doubled_coordinates l c₀ τ) (bounded_doubled_coordinates l c₀ τ') O t) →
    projective_point_field_condition τ (X ^ c) ∨
      ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / X + X ^ c := by
  classical
  obtain ⟨c2, h_loc_21044⟩ := h_loc_21044 g M m n lv
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, hH⟩ := hH g M m n lv.1 (arithmetic_family_pos lv)
  obtain ⟨integer_ring_criterion_of_saturation, hD⟩ := hD g M m n lv
  obtain ⟨curve_point_bound_of_auxiliary_bounds, h_le_5470⟩ := h_le_5470 n
  obtain ⟨valuation_extension_of_approximation, hP⟩ := hP
  obtain ⟨c, hc⟩ := exists_uniform_valuation_cutoff n c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation
  refine ⟨c, fun L _ _ _ I c₀ t τ τ' k _ y X Z T ξ ev N 𝔥 N₀ v v' 𝒬 hd int_109 hz eventually_det_norm_controls_sum hpr hk hN₀ hQ => ?_⟩
  have log_product_ratio_le_matrix_bound := hd.two
  have nor_101 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X log_product_ratio_le_matrix_bound 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases h_loc_21044 L I c₀ t τ τ' _ X Z T ξ ev N 𝔥 N₀ v (complex_function_space n c2 X) hd (nor_101.trans int_109) eventually_det_norm_controls_sum hpr hN₀ with
    h | ⟨J, ScaleDominates, blo_104, h_loc_12285, h_arg_3187, h_le_2509, hl⟩
  · exact .inl (projective_point_field_condition_mono_1 h (by exact_mod_cast nor_101))
  right
  obtain ⟨l, lp, weierstrass_coordinates, prime_exponent, height_one_prime_weight⟩ := hP (valuation_cutoff_1 n c2 X) ScaleDominates (log_product_ratio_le_matrix_bound.trans (Nat.le_add_left _ _)) h_arg_3187
    (h_le_2509.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have normalization_eq : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) weierstrass_coordinates
  obtain ⟨G, eval_sum_eq_zero_map, O, hd', ok, hto, sep, exists_invariant_of_bounded_degree, hex, hB⟩ := hl l lp height_one_prime_weight
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) weierstrass_coordinates)
  obtain ⟨B, hBc, sat, hB⟩ := hB (v' l)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ _ X Z T ξ eval_sum_eq_zero_map N l G hd'.mod log_product_ratio_le_matrix_bound odd ok
  obtain ⟨fd, hN⟩ := hD L I c₀ _ X Z T ξ eval_sum_eq_zero_map N l G hd'.mod log_product_ratio_le_matrix_bound lp.pos ok
  have hF := hc X log_product_ratio_le_matrix_bound l _ prime_exponent hN
  have is_compatible_lie_extension : 0 < Module.finrank (matrix_submodule T) (G.K T ξ) := Module.finrank_pos
  have eventually_zero_of_wronskian_eq_zero : 0 < (X + l) ^ curve_point_vanishing_of_fiber_hypotheses := pow_pos (by omega) _
  have valuation_support_condition : X ^ curve_point_vanishing_of_fiber_hypotheses ≤ (X + l) ^ curve_point_vanishing_of_fiber_hypotheses := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, psi_cast_add, hψ, h_loc_6117⟩ := h_le_5470 L T hd'.mod.basis κ x ((X + l) ^ curve_point_vanishing_of_fiber_hypotheses) (X ^ c2) _ _ _ J O (G.K T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono valuation_support_condition (pow_le_pow_right₀ one_le_two valuation_support_condition)) blo_104 h_loc_12285 sep exists_invariant_of_bounded_degree sat
    (weighted_counting_bound is_compatible_lie_extension eventually_zero_of_wronskian_eq_zero hBc)
  have exists_weighted_homogeneous_monic_relation : scalar_extension_condition_1.finrank_adjoin_le_card_of_galois_labels T (ψ : L) ≤ Module.finrank (matrix_submodule T) (G.K T ξ) := finite_conjugates_of_integral_tuple _ ψ
  generalize Module.finrank (matrix_submodule T) (G.K T ξ) = N₁ at hF is_compatible_lie_extension hψ h_loc_6117 exists_weighted_homogeneous_monic_relation
  generalize (X + l) ^ curve_point_vanishing_of_fiber_hypotheses = W at hF eventually_zero_of_wronskian_eq_zero hψ h_loc_6117
  have lie_derivation_defects : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have leibniz_defect_le_1 : N₁ * W * definable_relation_of_terms n X = X * ((n + 3) * (N₁ * W)) * X := by unfold definable_relation_of_terms; ring
  rw [lie_derivation_defects] at hψ
  change finite_place_sum T (ψ : L) _ (2 ^ even_coordinate_form n curve_point_bound_of_auxiliary_bounds X W N₁) at hψ
  rw [leibniz_defect_le_1] at h_loc_6117
  unfold arithmetic_parameter_bound_3 at hF
  have padic_field_derivation : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ h_loc_6117 padic_field_derivation
  generalize even_coordinate_form n curve_point_bound_of_auxiliary_bounds X W N₁ = E at hF hψ
  have x0 : val eval_sum_eq_zero_map (ψ : L) ≠ 0 := fun e => psi_cast_add (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ eval_sum_eq_zero_map ψ D E N₁ Z hd'.mod.indep hψ exists_weighted_homogeneous_monic_relation (by omega) (by omega) e))
  have vector_submodule_of_matrix : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := h_arg_1014 m _ L _ X Z T ξ eval_sum_eq_zero_map N ψ D _ hd'.mod vector_submodule_of_matrix hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have hz' : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  have main := h_arg_3214 k (Fin m) y (y I.z) (val eval_sum_eq_zero_map ψ) (X * D) (X * D * X) (2 ^ E * 2 ^ (X * D))
    (𝒬.filter fun p => ¬ p ∣ N * l) x0
    (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le vector_submodule_of_matrix (one_le_pow₀ one_le_two)) v2 v3 (by
      intro p hp
      obtain ⟨hp, residue_comparison_coordinate_transform⟩ := Finset.mem_filter.1 hp
      obtain ⟨pp, p2, w, wp, coordinate_exponent_2, wz, hM⟩ := hQ p hp
      refine ⟨pp, w, wp, wz, fun O' e => ?_⟩
      subst e
      have vp : O'.valuation (p : ℂ) < 1 := by simpa using (valuation_comap_lt_one_iff_map_lt_one _ O' _).1 wp
      have h_loc_20138 : ¬ p ∣ N := fun h => residue_comparison_coordinate_transform (h.mul_right _)
      have infinite_place_nat_cast_5 := valuation_nat_cast_eq_one_of_not_dvd O' vp pp h_loc_20138
      have h_loc_24906 : O'.valuation (2 * N : ℂ) = 1 := by
        have := valuation_nat_cast_eq_one_of_not_dvd O' vp pp (n := 2 * N) fun h => ((Nat.Prime.dvd_mul pp).1 h).elim
          (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 h)) h_loc_20138
        simpa using this
      have hM' := hM O' rfl l lp normalization_eq (by rintro rfl; exact residue_comparison_coordinate_transform (Dvd.intro_left _ rfl))
      refine h_arg_2923 m n L _ X Z T ξ eval_sum_eq_zero_map N I.z Q (G.K T ξ) O O' ψ _ hd'.mod hT
        (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) ψ.2 hψ.1 exists_invariant_of_bounded_degree infinite_place_nat_cast_5 coordinate_exponent_2 fun σ h1 h2 => ?_
      exact h_loc_6117 _ (hB σ h1 (h_loc_13838 g M m n lv L I c₀ t τ τ' _ X Z T ξ eval_sum_eq_zero_map N l G v (v' l) O' (exi_101 O σ) hd' lp odd ok hto
        hz' h_loc_24906 coordinate_exponent_2 hM' (evaluation_preserves_extension exists_invariant_of_bounded_degree σ) ((valuation_comap_lt_one_iff_map_lt_one _ O _).2 h1) h2 fun ht => hex ht σ h1)))
  have exists_square_decomposition_of_quartic : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have exh_100 : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) exists_square_decomposition_of_quartic
  have hb : (Module.finrank ℚ k : ℝ) * Real.log (2 ^ E * 2 ^ (X * D)) ≤ (X * (E + X * D) : ℕ) := by
    rw [Nat.cast_mul X]
    exact (mul_le_mul_of_nonneg_left exh_100 (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (Nat.cast_nonneg _))
  have s1 := le_div_add_of_mul_le (a := (X * D : ℕ)) (X := X) (b := (X * (E + X * D) : ℕ))
    (Nat.one_le_cast.2 (Nat.mul_pos (by omega) padic_field_derivation)) (Nat.one_le_cast.2 (by omega)) (Nat.cast_nonneg _)
    ((Nat.cast_mul (α := ℝ) (X * D) X ▸ main).trans (add_le_add_left hb _))
  have s2 := sum_log_block_bounds_le (𝒬.filter fun p => p ∣ N * l) (Nat.mul_pos hd'.mod.pos lp.pos) fun p hp =>
    ⟨(hQ p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩
  have mul_vec_eq_zero_of_det_ne_zero := log_le_of_le_two_pow (a := X + l) (Nat.mul_pos hd'.mod.pos lp.pos)
    (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le Nat.lt_two_pow_self.le)
  have determinant_product_equations_of_pos : ((X * (E + X * D) : ℕ) : ℝ) + (X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : X * (E + X * D) + (X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not 𝒬 fun p => p ∣ N * l]
  linarith

theorem arithmetic_reduction_of_trace_nondegeneracy : number_field_valuation_condition_20 := by
  intro h2 h_le_5470 hST h_arg_6606 h_loc_21044 hH hD h_loc_13838 h_arg_2923 h_arg_1014 h_arg_3214 hP g M m lv
  choose cn uniform_point_valuation_bound using fun n => exists_quartic_duplication_matrix h_le_5470 hST h_loc_21044 hH hD h_loc_13838 h_arg_2923 h_arg_1014 h_arg_3214 hP g M m n lv
  obtain ⟨c1, hR⟩ := h_arg_6606 g M m
  obtain ⟨C, integral_finset, hC⟩ : ∃ C, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨c1 + ∑ n ∈ Finset.range m, cn n, Nat.le_add_right _ _,
    fun n hn => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hn)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨C', h2⟩ := h2 m C
  refine ⟨C' * (C + 1), fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 hat his hz eventually_det_norm_controls_sum hpr BinaryPolynomial_1 hk hN hQ => ?_⟩
  have h0 := Height.logHeight_nonneg fun o : Option (Fin m) => o.elim 1 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) BinaryPolynomial_1 with ⟨G, Q, period_function_space, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, homogeneous_component_function, MatrixNorm_1, mod, height_ratio_le⟩
  · right
    have e' : (G : k) = y I.z * MvPolynomial.aeval y Q := by
      apply (algebraMap k ℂ).injective
      rw [map_intCast, map_mul, e]
      congr 1
      exact (MvPolynomial.comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom Q).symm
    have extend_with_witnesses : 0 < G.natAbs := Int.natAbs_pos.2 period_function_space
    have s1 := sum_log_block_bounds_le 𝒬 extend_with_witnesses fun p hp => by
      obtain ⟨pp, -, w, wp, coordinate_exponent_2, wz, -⟩ := hQ p hp
      refine ⟨pp, by_contra fun hn => ?_⟩
      have a1 := valuation_nat_cast_eq_one_of_not_dvd w wp pp hn
      have a2 : w.valuation (G : k) < 1 := by
        rw [e', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (scalar_extension_condition_1.aeval_mem_of_integral_coeffs w coordinate_exponent_2 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simp only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg, a1, lt_self_iff_false] at a2
    have s2 := log_le_of_le_two_pow (a := P ^ C') extend_with_witnesses (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have mul_vec_eq_zero_of_det_ne_zero : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have log_product_ratio_le_matrix_bound : 2 ≤ X := BinaryPolynomial_1.trans homogeneous_component_function
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left MatrixNorm_1 _)
    exact_mod_cast this
  rcases uniform_point_valuation_bound n L I c₀ t τ τ' k y X (X ^ C) T ξ ev N' 𝔥 N v v' 𝒬
    ⟨log_product_ratio_le_matrix_bound, mod, height_ratio_le, hat, hR _ L _ X _ T ξ ev N' I t mod log_product_ratio_le_matrix_bound (up _ integral_finset) (realization_map (algebraMap k ℂ) his homogeneous_component_function)⟩
    (up _ (hC n nm)) hz eventually_det_norm_controls_sum hpr (hk.trans homogeneous_component_function) (hN.trans (Nat.pow_le_pow_right two_pos homogeneous_component_function)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, coordinate_exponent_2, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, coordinate_exponent_2, wz, fun O e l lp hl => hM O e l lp (lt_of_le_of_lt homogeneous_component_function hl)⟩) with h | h
  · exact .inl (projective_point_field_condition_mono_1 h top)
  · exact .inr (h.trans (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 homogeneous_component_function)) top))
end SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
