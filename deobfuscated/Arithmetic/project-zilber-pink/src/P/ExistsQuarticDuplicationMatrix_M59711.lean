import P.ExistsQuarticDuplicationMatrix_M36957
import P.FiniteConjugatesOfIntegralTuple_M14735
import P.IsHypersurfacePresentation_M18356

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.K
open Matrix Complex SiegelGeometry SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1 MvPolynomial
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
open SiegelGeometry.weighted_degree_sequence_condition.I (polynomial_bounds_prod)
variable {g r M m : ℕ}

theorem lattice_spanning_witness_mono {𝔲 : Sub r} {Y Y' : ℝ} {B B' : ℕ} {T T' : WittCoordinateLift (g + r)} {t : coordinate_transform_condition g r M} (h : LatticeSpanningWitness 𝔲 Y B T T' t)
    (hY : Y ≤ Y') (hB : B ≤ B') : LatticeSpanningWitness 𝔲 Y' B' T T' t := by
  rcases t with a | a
  · obtain ⟨⟨q, N, h1, h2⟩, 𝔫, a1, a2, ⟨γ, evr_100, blm_100⟩, a3⟩ := h
    exact ⟨⟨q, N, h1.trans hY, h2⟩, 𝔫, a1, a2, ⟨γ, evr_100, blm_100.trans (Submodule.span_mono fun A ⟨c1, B₀, c2, curve_point_vanishing_of_fiber_hypotheses⟩ =>
      ⟨c1, B₀, fun i j => (c2 i j).trans (by exact_mod_cast hB), curve_point_vanishing_of_fiber_hypotheses⟩)⟩, a3⟩
  · obtain ⟨γ, N, h1, h2, h3⟩ := h
    exact ⟨γ, N, h1, h2.trans hY, h3⟩

theorem realization_map {E F : Type} [CommRing E] [CommRing F] (φ : E →+* F) {I : ExtendedLieSubalgebraData g r M m} {C C' X X' : ℕ}
    {ξ : Fin m → E} {t : coordinate_transform_condition g r M} (h : Is I C X ξ t) (hC : C' ≤ C) (hX : X ≤ X') :
    Is I C' X' (fun i => φ (ξ i)) t := by
  rcases t with ⟨T, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using congrArg φ h2
    · simpa using congrArg φ h3
    · simpa using congrArg φ h4
    · simpa using congrArg φ (h5 c)
  · obtain ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102, N₀, h0⟩ := h
    refine ⟨h1, h2, fun c => (h3 c).trans hX, congrArg φ h4, fun c => congrArg φ (h5 c), fun c hc => ?_,
      fun c hc => ⟨?_, ?_⟩, h_loc_9582, h_loc_102, N₀, fun c hc =>
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hC) (abs_nonneg _)).trans (h0 c hc)⟩
    · simpa using congrArg φ (abv_100 c hc)
    · simpa using congrArg φ (h7 c hc).1
    · simpa using congrArg φ (h7 c hc).2

theorem projective_image_estimate_1 (h : SiegelGeometry.weighted_degree_sequence_condition.siegel_family_number_field_valuation_condition) (g r M m : ℕ) : ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L]
    [IsAlgClosed L] (S : Fin m → ℂ) (C X Z : ℕ) (T : σ → L) ξ ev N (I : ExtendedLieSubalgebraData g r M m) t, ProjectiveImageCriterion S X Z T ξ ev N → 2 ≤ X →
    X ^ c ≤ Z → Is I C X S t → Is I C X ξ t := by
  obtain ⟨c, H⟩ := h m
  obtain ⟨c', hc⟩ := ((Int_100.analytic_at_matrix_of.add (Int_100.const (Fintype.card (is_admissible_complex_matrix g r M) + 1))).pow c)
  refine ⟨c', fun σ _ L _ _ _ S C X Z T ξ ev N I t h deformed_anticommutator int_109 => ?_⟩
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, h_le_4472⟩ : ∃ Y, Y = X + (Fintype.card (is_admissible_complex_matrix g r M) + 1) ∧ Y ^ c ≤ Z := ⟨_, rfl, (hc X deformed_anticommutator).trans int_109⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, ClosedProjectiveEmbedding f D B → ClosedProjectiveEmbedding f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) h_le_4472 _ (((p.mono d le_rfl).fg_adjoin_and_is_transcendence_basis (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := ClosedProjectiveEmbedding.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := Finset.card_le_univ T
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (polynomial_bounds_prod T I.u)) ClosedProjectiveEmbedding.tendsto_of_flat_valuation_transfer (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (polynomial_bounds_prod T I.u')) ClosedProjectiveEmbedding.tendsto_of_flat_valuation_transfer (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).fg_adjoin_and_is_transcendence_basis (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).fg_adjoin_and_is_transcendence_basis (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, h1, h2, h3, h4, q⟩
    refine ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u (none, c₁))) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (ClosedProjectiveEmbedding.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := eva_104 c
      have := eva_104 (none, c₁)
      simpa using K ((x (I.u c)).pow (a (none, c₁))) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) ClosedProjectiveEmbedding.tendsto_of_flat_valuation_transfer (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)

theorem differential_height_data_mono {k : Equ_100} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {s t : ℝ} (h : DifferentialHeightData k P s)
    (h1 : ∀ O, Q O → P O) (h2 : s ≤ t) : DifferentialHeightData k Q t := fun S hS =>
  (h S fun v wed_100 => (hS v wed_100).imp fun O a => ⟨h1 O a.1, a.2⟩).trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))

theorem differential_height_of_cover (hW : FiniteVariableFamily) {k : Equ_100} [NumberField k] {P P' Q : ValuationSubring ℂ → Prop} {s s' : ℝ} (h : DifferentialHeightData k P s)
    (h' : DifferentialHeightData k P' s') (h1 : ∀ O, Q O → ¬ P O → P' O) : DifferentialHeightData k Q (s + s') := by
  simpa using (hW k).1 Bool Finset.univ (fun b => cond b P P') (fun b => cond b s s') Q
    (fun b _ => by cases b; exacts [h', h]) fun O _ q => by
      by_cases p : P O
      exacts [⟨true, Finset.mem_univ _, p⟩, ⟨false, Finset.mem_univ _, h1 O q p⟩]

theorem ht_nonneg_of_number_field {k : Equ_100} [NumberField k] {κ : Type} [Fintype κ] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun i _ => by rw [Height.logHeight₁_eq_logHeight]; exact Height.logHeight_nonneg _)
    (Nat.cast_nonneg _)

def preserves_sum_symplectic_forms (n c X : ℕ) : ℕ := X ^ c * (definable_relation_of_terms n X * (n + 4 + (X ^ c + 1) * definable_relation_of_terms n X) ^ n) + 1
def directional_valuation (n c X : ℕ) : ℕ := (X + preserves_sum_symplectic_forms n c X) ^ c + X ^ c + X
def pol_113 (n c c' X l W N : ℕ) : ℕ := N * ((n + 3) * (N * W)) + N * (even_coordinate_form n c' X W N + 1) +
  (even_coordinate_form n c' X W N + X * ((n + 3) * (N * W)) + 2 * X + l) + X ^ c

theorem word_functional_le_pow (n c2 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation : ℕ) : ∃ c : ℕ, ∀ X, 2 ≤ X → ∀ l N, l ≤ directional_valuation n c2 X ^ valuation_extension_of_approximation → N ≤ (X + l) ^ curve_point_vanishing_of_fiber_hypotheses →
    pol_113 n c2 curve_point_bound_of_auxiliary_bounds X l ((X + l) ^ curve_point_vanishing_of_fiber_hypotheses) N ≤ X ^ c := by
  have hR : Int_100 (definable_relation_of_terms n) := ((Int_100.const _).mul Int_100.analytic_at_matrix_of).mul Int_100.analytic_at_matrix_of
  have hK : Int_100 (preserves_sum_symplectic_forms n c2) := ((Int_100.analytic_at_matrix_of.pow c2).mul (hR.mul (((Int_100.const (n + 4)).add
    (((Int_100.analytic_at_matrix_of.pow c2).add (Int_100.const 1)).mul hR)).pow n))).add (Int_100.const 1)
  have hY : Int_100 (directional_valuation n c2) := (((Int_100.analytic_at_matrix_of.add hK).pow c2).add (Int_100.analytic_at_matrix_of.pow c2)).add Int_100.analytic_at_matrix_of
  have hl : Int_100 fun X => directional_valuation n c2 X ^ valuation_extension_of_approximation := hY.pow valuation_extension_of_approximation
  have hW := (Int_100.analytic_at_matrix_of.add hl).pow curve_point_vanishing_of_fiber_hypotheses
  have hE := ((((hW.add hW).add (hW.mul hW)).add ((hW.mul hW).mul hR)).add (Int_100.const 2)).pow curve_point_bound_of_auxiliary_bounds
  have hD := (Int_100.const (n + 3)).mul (hW.mul hW)
  obtain ⟨c, hc⟩ := (((hW.mul hD).add (hW.mul (hE.add (Int_100.const 1)))).add
    (((hE.add (Int_100.analytic_at_matrix_of.mul hD)).add ((Int_100.const 2).mul Int_100.analytic_at_matrix_of)).add hl)).add (Int_100.analytic_at_matrix_of.pow c2)
  refine ⟨c, fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h4 : (X + l) ^ curve_point_vanishing_of_fiber_hypotheses ≤ (X + directional_valuation n c2 X ^ valuation_extension_of_approximation) ^ curve_point_vanishing_of_fiber_hypotheses := by gcongr
  have h3 := h2.trans h4
  generalize (X + l) ^ curve_point_vanishing_of_fiber_hypotheses = W at h4
  unfold pol_113 even_coordinate_form
  beta_reduce
  gcongr

theorem exists_quartic_duplication_matrix (h_le_5470 : scalar_extension_condition_1.uniform_valuation_power_relation_condition) (hST : scalar_extension_condition_1.binary_polynomial_valuation_condition) (h_loc_21044 : valuation_finiteness_condition_2) (hH : hypersurface_number_field_valuation_condition) (h_loc_13838 : local_field_valuation_condition) (h_arg_2923 : SiegelGeometry.weighted_degree_sequence_condition.tripotent_valuation_extension_condition) (h_arg_1014 : SiegelGeometry.weighted_degree_sequence_condition.prime_field_principle)
    (h_arg_4781 : number_field_valuation_condition_5) (hW : FiniteVariableFamily) (hP : SiegelGeometry.weighted_degree_sequence_condition.valuation_extension_condition_17) (g r M m n : ℕ) (lv : Lw g M) (M0 : 0 < M) : ∃ C c : ℕ, ∀ X : ℕ, ∃ B : ℕ,
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : ExtendedLieSubalgebraData g r M m) (c₀ : FiniteRelationWitnesses g M) (t : coordinate_transform_condition g r M)
    (T₁ T₂ : WittCoordinateLift (g + r)) (𝔲 : Sub r) (k : Equ_100) [NumberField k] (y : Fin m → k) (Z : ℕ) (T : Fin (n + 1) → L)
    (ξ : Fin m → L) (ev : divisor_section_space_1 T →+* ℂ) (N : ℕ), IsHypersurfacePresentation I C t (fun i => y i) X Z T ξ ev N → EtaleSolution I c₀ T₁ T₂ (fun i => y i) →
    X ^ c ≤ Z → M ≤ X → OrthogonalMatrixSplitting 𝔲 → Module.finrank ℚ (arithmetic_lie_lift 𝔲 T₁) = Module.finrank ℚ (arithmetic_lie_lift 𝔲 T₂) → LatticeSpanningWitness 𝔲 (X ^ c) B T₁ T₂ t ∨
    DifferentialHeightData k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → X < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → intertwining_condition (l ^ n) (period_comparison_family (l ^ n) 𝔲 T₁ T₂ t) (y I.ζ : ℂ) (y I.z : ℂ) (lattice_span_locus_mono (l ^ n) c₀ T₁)
          (lattice_span_locus_mono (l ^ n) c₀ T₂) O' t) (ht y / X + X ^ c) := by
  classical
  obtain ⟨C, c2, h_loc_21044⟩ := h_loc_21044 g r M m n lv
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, hH⟩ := hH g r M m n lv
  obtain ⟨curve_point_bound_of_auxiliary_bounds, h_le_5470⟩ := h_le_5470 n
  obtain ⟨valuation_extension_of_approximation, hP⟩ := hP
  obtain ⟨c, hc⟩ := word_functional_le_pow n c2 curve_point_vanishing_of_fiber_hypotheses curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation
  refine ⟨C, c, fun X => ?_⟩
  obtain ⟨B₀, h_loc_21044⟩ := h_loc_21044 X
  refine ⟨B₀, fun L _ _ _ I c₀ t T₁ T₂ 𝔲 k _ y Z T ξ ev N hd hat int_109 MX auxiliary_polynomial_substitution_1 rk => ?_⟩
  have log_product_ratio_le_matrix_bound := hd.two
  have nor_101 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X log_product_ratio_le_matrix_bound 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases h_loc_21044 L I c₀ t T₁ T₂ _ Z T ξ ev N 𝔲 (preserves_sum_symplectic_forms n c2 X) hd hat (nor_101.trans int_109) auxiliary_polynomial_substitution_1 rk with h | ⟨J, ScaleDominates, blo_104, h_loc_12285, h_arg_3187, h_le_2509, hl⟩
  · exact .inl (lattice_spanning_witness_mono h (by exact_mod_cast nor_101) le_rfl)
  right
  obtain ⟨l, lp, weierstrass_coordinates, prime_exponent, height_one_prime_weight⟩ := hP (directional_valuation n c2 X) ScaleDominates (log_product_ratio_le_matrix_bound.trans (Nat.le_add_left _ _)) h_arg_3187
    (h_le_2509.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have normalization_eq : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) weierstrass_coordinates
  obtain ⟨n₀, e, G, eval_sum_eq_zero_map, O, B, n0, hd', ok, hto, hU, sep, exists_invariant_of_bounded_degree, hBc, sat, hB⟩ := hl l lp height_one_prime_weight
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) weierstrass_coordinates)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, fd, hN, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ C t _ X Z T ξ eval_sum_eq_zero_map N G l hd' odd ok
  obtain ⟨-, -, h_finite_64, -, up, -⟩ := hH L I c₀ C t _ X Z T ξ eval_sum_eq_zero_map N G (l ^ n₀) hd' odd.pow ok
  replace up := up l (dvd_pow_self l n0.ne')
  have hF := hc X log_product_ratio_le_matrix_bound l _ prime_exponent hN
  have is_compatible_lie_extension : 0 < Module.finrank (matrix_submodule T) (G.K l T ξ) := Module.finrank_pos
  have eventually_zero_of_wronskian_eq_zero : 0 < (X + l) ^ curve_point_vanishing_of_fiber_hypotheses := pow_pos (by omega) _
  have valuation_support_condition : X ^ curve_point_vanishing_of_fiber_hypotheses ≤ (X + l) ^ curve_point_vanishing_of_fiber_hypotheses := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, psi_cast_add, hψ, h_loc_6117⟩ := h_le_5470 L T hd'.mod.basis κ x ((X + l) ^ curve_point_vanishing_of_fiber_hypotheses) (X ^ c2) _ _ _ J O (G.K l T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono valuation_support_condition (pow_le_pow_right₀ one_le_two valuation_support_condition)) blo_104 h_loc_12285 sep exists_invariant_of_bounded_degree sat
    (weighted_counting_bound is_compatible_lie_extension eventually_zero_of_wronskian_eq_zero hBc)
  have exists_weighted_homogeneous_monic_relation : scalar_extension_condition_1.finrank_adjoin_le_card_of_galois_labels T (ψ : L) ≤ Module.finrank (matrix_submodule T) (G.K l T ξ) := finite_conjugates_of_integral_tuple _ ψ
  generalize Module.finrank (matrix_submodule T) (G.K l T ξ) = N₁ at hF is_compatible_lie_extension hψ h_loc_6117 exists_weighted_homogeneous_monic_relation
  generalize (X + l) ^ curve_point_vanishing_of_fiber_hypotheses = W at hF eventually_zero_of_wronskian_eq_zero hψ h_loc_6117
  have lie_derivation_defects : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have leibniz_defect_le_1 : N₁ * W * definable_relation_of_terms n X = X * ((n + 3) * (N₁ * W)) * X := by unfold definable_relation_of_terms; ring
  rw [lie_derivation_defects] at hψ
  change finite_place_sum T (ψ : L) _ (2 ^ even_coordinate_form n curve_point_bound_of_auxiliary_bounds X W N₁) at hψ
  rw [leibniz_defect_le_1] at h_loc_6117
  unfold pol_113 at hF
  have padic_field_derivation : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ h_loc_6117 padic_field_derivation
  generalize even_coordinate_form n curve_point_bound_of_auxiliary_bounds X W N₁ = E at hF hψ
  have x0 : val eval_sum_eq_zero_map (ψ : L) ≠ 0 := fun e => psi_cast_add (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ eval_sum_eq_zero_map ψ D E N₁ Z hd'.mod.indep hψ exists_weighted_homogeneous_monic_relation (by omega) (by omega) e))
  have z0 : val eval_sum_eq_zero_map (T 0) ≠ 0 := fun e => MvPolynomial.X_ne_zero (R := ℤ) (0 : Fin (n + 1))
    (hd'.mod.indep _ ((ClosedProjectiveEmbedding.X 0).mono (by omega) (one_le_pow₀ one_le_two)) (by simpa using e))
  have vector_submodule_of_matrix : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := h_arg_1014 m _ L _ X Z T ξ eval_sum_eq_zero_map N ψ D _ hd'.mod vector_submodule_of_matrix hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have h_lt_183 : 0 < X * D := Nat.mul_pos (by omega) padic_field_derivation
  have p0 : 0 < M * N * l := Nat.mul_pos (Nat.mul_pos M0 hd'.mod.pos) lp.pos
  refine differential_height_data_mono (differential_height_of_cover hW ((hW k).2.1 _ p0) (h_arg_4781 k (Fin m) y (y I.z) (val eval_sum_eq_zero_map ψ) (X * D) (X * D * X)
    (2 ^ E * 2 ^ (X * D)) x0 (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le vector_submodule_of_matrix (one_le_pow₀ one_le_two)) (Nat.mul_pos h_lt_183 (by omega)) v2 v3) ?_)
    (fun _ h => h) ?_
  · rintro h_loc_21430 ⟨coordinate_exponent_2, wz, hM⟩ hn
    refine ⟨wz, fun O' e => ?_⟩
    have u : ∀ a : ℕ, a ∣ M * N * l → O'.valuation (a : ℂ) = 1 := by
      rintro a ⟨b, hb⟩
      refine ((O'.valuation_le_one_iff _).2 (natCast_mem O' a)).eq_or_lt.resolve_right fun lt => hn ?_
      have : O'.valuation (algebraMap k ℂ (M * N * l : ℕ)) < 1 := by
        rw [map_natCast, hb, Nat.cast_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O'.valuation_le_one_iff _).2 (natCast_mem O' b))) lt
      rwa [← valuation_comap_lt_one_iff_map_lt_one, e, valuation_comap_lt_one_iff_map_lt_one, map_natCast] at this
    have h_loc_16217 : ∀ i, (y i : ℂ) ∈ O' := fun i => (show y i ∈ O'.comap (algebraMap k ℂ) from e ▸ coordinate_exponent_2 i)
    refine h_arg_2923 m n L _ X Z T ξ eval_sum_eq_zero_map N I.z Q (G.K (l ^ n₀) T ξ) O O' ψ _ hd'.mod hT
      (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) (up ψ.2) hψ.1 exists_invariant_of_bounded_degree
      (u N ((Dvd.intro_left _ rfl).mul_right _)) h_loc_16217 fun σ h1 h2 => ?_
    exact h_loc_6117 _ ((hB σ h1).2 (h_loc_13838 g r M m n lv L I c₀ C t T₁ T₂ _ X Z T ξ eval_sum_eq_zero_map N (l ^ n₀) _ G _ O' (SiegelGeometry.weighted_degree_sequence_condition.exi_101 O σ) hd'
      hat odd.pow ok hto hU z0 (by exact_mod_cast u (M * N) (Dvd.intro _ rfl)) h_loc_16217
      (hM O' e l n₀ lp normalization_eq n0 (u l (Dvd.intro_left _ rfl))) (evaluation_preserves_extension exists_invariant_of_bounded_degree σ) ((valuation_comap_lt_one_iff_map_lt_one _ O _).2 h1) h2 (hB σ h1).1))
  have exists_square_decomposition_of_quartic : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have exh_100 : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) exists_square_decomposition_of_quartic
  have a1 : (1 : ℝ) ≤ (X * D : ℕ) := Nat.one_le_cast.2 h_lt_183
  have a2 : (1 : ℝ) ≤ X := Nat.one_le_cast.2 (by omega)
  have s1 := le_div_add_of_mul_le (s := (Real.log (2 ^ E * 2 ^ (X * D)) + (X * D : ℕ) * ht y) / (X * D * X : ℕ)) (h := ht y)
    a1 a2 (Nat.cast_nonneg (E + X * D)) (by
      rw [Nat.cast_mul (X * D), mul_div_cancel₀ _ (by positivity)]; linarith)
  have mul_vec_eq_zero_of_det_ne_zero := log_le_of_le_two_pow (a := X + X + l) p0 (by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (MX.trans Nat.lt_two_pow_self.le) hd'.mod.le) Nat.lt_two_pow_self.le)
  have determinant_product_equations_of_pos : ((E + X * D : ℕ) : ℝ) + (X + X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : E + X * D + (X + X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  linarith

theorem valuation_of_positive_level (pos : ∀ g M, Lw g M → 0 < M) : number_field_local_condition_of_scalar_extension := by
  intro h2 h_le_5470 hST h_arg_6606 h_loc_21044 hH h_loc_13838 h_arg_2923 h_arg_1014 h_arg_4781 hW hP g r M m lv
  choose PeriodGrowthBounds cn recursive_degree_bound_1 uniform_point_valuation_bound using fun n => exists_quartic_duplication_matrix h_le_5470 hST h_loc_21044 hH h_loc_13838 h_arg_2923 h_arg_1014 h_arg_4781 hW hP g r M m n lv (pos g M lv)
  obtain ⟨c1, hR⟩ := projective_image_estimate_1 h_arg_6606 g r M m
  obtain ⟨C, integral_finset, hC⟩ : ∃ C, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨c1 + ∑ n ∈ Finset.range m, cn n, Nat.le_add_right _ _,
    fun n hn => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hn)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨C', h2⟩ := h2 m C
  obtain ⟨c, hc⟩ := (((Int_100.analytic_at_matrix_of.add (Int_100.const M)).add (Int_100.const (2 * (g + r)))).pow C').pow (C + 1)
  refine ⟨(Finset.range m).sup PeriodGrowthBounds, c, fun P BinaryPolynomial_1 => ⟨(Finset.range m ×ˢ Finset.range ((P + M + 2 * (g + r)) ^ C' + 1)).sup
    fun p => recursive_degree_bound_1 p.1 p.2, fun I c₀ t T₁ T₂ 𝔲 k _ y hat his hz auxiliary_polynomial_substitution_1 rk => ?_⟩⟩
  replace hc : ((P + M + 2 * (g + r)) ^ C') ^ (C + 1) ≤ P ^ c := hc P BinaryPolynomial_1
  have h0 := ht_nonneg_of_number_field y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have z0 : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  rcases h2 ℂ (fun i => y i) I.z (P + M + 2 * (g + r)) z0 (by omega) with ⟨G, Q, period_function_space, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, homogeneous_component_function, MatrixNorm_1, mod, height_ratio_le⟩
  · have extend_with_witnesses : 0 < G.natAbs := Int.natAbs_pos.2 period_function_space
    refine .inr (differential_height_data_mono ((hW k).2.1 _ extend_with_witnesses) (fun O ⟨coordinate_exponent_2, wz, _⟩ => ?_) ?_)
    · have a2 : O.valuation (G : ℂ) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (scalar_extension_condition_1.aeval_mem_of_integral_coeffs O coordinate_exponent_2 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simpa only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg] using a2
    · have s2 := log_le_of_le_two_pow (a := P ^ c) extend_with_witnesses (by
        rw [Int.abs_eq_natAbs] at hG
        exact le_trans (by exact_mod_cast hG) (Nat.pow_le_pow_right two_pos ((Nat.le_self_pow (by omega) _).trans hc)))
      have := div_nonneg h0 P0.le
      push_cast at s2 ⊢
      linarith
  have log_product_ratio_le_matrix_bound : 2 ≤ X := by omega
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ c := by
    exact_mod_cast ((Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans
      (Nat.pow_le_pow_left MatrixNorm_1 _)).trans hc
  rcases uniform_point_valuation_bound n X L I c₀ t T₁ T₂ 𝔲 k y (X ^ C) T ξ ev N' ⟨log_product_ratio_le_matrix_bound, mod, height_ratio_le, hR _ L _ _ X _ T ξ ev N' I t mod log_product_ratio_le_matrix_bound (up _ integral_finset)
    (realization_map (algebraMap k ℂ) his (Finset.le_sup (f := PeriodGrowthBounds) (Finset.mem_range.2 nm)) (by omega)), z0⟩ hat
    (up _ (hC n nm)) (by omega) auxiliary_polynomial_substitution_1 rk with h | h
  · exact .inl (lattice_spanning_witness_mono h top (Finset.le_sup (f := fun p : ℕ × ℕ => recursive_degree_bound_1 p.1 p.2) (b := (n, X))
      (Finset.mem_product.2 ⟨Finset.mem_range.2 nm, Finset.mem_range.2 (Nat.lt_succ_of_le MatrixNorm_1)⟩)))
  · exact .inr (differential_height_data_mono h (fun O ⟨a, b, d⟩ => ⟨a, b, fun O' e l n lp hl => d O' e l n lp (lt_of_le_of_lt homogeneous_component_function hl)⟩)
      (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 (by omega))) top))

theorem level_pos {g M : ℕ} (h : Lw g M) : 0 < M := by
  obtain ⟨c, 𝒯, G, -⟩ := h.2.1 g (.inl rfl)
  exact G.field_tower_polynomial_criterion.1

theorem number_field_valuation : number_field_local_condition_of_scalar_extension := valuation_of_positive_level fun _ _ => level_pos

end is_admissible_matrix.galois_equivariant_correspondence_growth.K
