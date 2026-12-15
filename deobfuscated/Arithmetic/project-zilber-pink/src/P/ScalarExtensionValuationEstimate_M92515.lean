import P.TrdegOfIndependentCoordinatePolynomial_M34713
import P.ModuleConditionOfValuationAndAut_M28824
import P.ExistsQuarticDuplicationMatrix_M13665
import P.ScalarExtensionValuationEstimate_M77213

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.H.U
open Matrix Complex SiegelGeometry.scalar_extension_condition_1 SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open MvPolynomial (aeval eval monomial)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open SiegelGeometry.weighted_degree_sequence_condition (eval_valuation_subring_compatibility preserves_tagged_data exi_101)
open scoped IntermediateField
def graded_family_coefficient {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (ζ : ℂ) (m n : ℕ) := PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : number_field_valuation_hypothesis_7 ∧ complex_valuation_condition C ζ ∧ graded_analytic_condition C => h.1 D C ζ h.2.1 m n h.2.2
theorem exists_valuation_index_le_three (uniform_points_of_local_bounds_2 : valuation_extension_condition_9) (aut : SiegelGeometry.F.zilber_pink_height_bound_13) (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (ζ : ℂ) (z : complex_valuation_condition C ζ) (m n : ℕ) : ∃ c ≤ 3, graded_family_coefficient C ζ m n c := ⟨3, le_rfl, by
  intro L _ _ _ I T ξ S X Z ev N m₀ l Y Λ G local_congruence_of_intertwining log_product_ratio_le_matrix_bound ok
  classical
  refine ⟨fun j a => ?_, ?_⟩
  · obtain ⟨p, ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩, e⟩ := coordinate_derivative_of_simple_root ok
    obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := exists_monic_of_scaled_root p1 (e j a) ((N : L) ^ Y)
    have nN : (N : ℝ) ≤ 2 ^ X := by exact_mod_cast local_congruence_of_intertwining.le
    have polynomial_bound_by_sixth_power := auxiliary_height_estimate (Y := Y) log_product_ratio_le_matrix_bound
    refine ((box_parametrization_principle.valuation_absolute_value_estimate _ L T local_congruence_of_intertwining.basis _ (X * Y) (2 ^ (X * Y + (Y + X * Y)) * 2 ^ (X * Y * Y)) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two))).2.1 q bracket_quadratic_form_le eva_104 fun k h => ?_).mono (by omega) ?_
    · rw [definable_exists_finite_coefficient_data k h]
      refine ((finite_place_sum_of_projective_image local_congruence_of_intertwining (I.u j) (projection_eq_of_bracket_eq_zero k)).mul (((finite_place_sum.natCast N).pow Y).pow _)).mono ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
      · simpa using Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt h)
      · rw [pow_mul, pow_mul]
        exact (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ N.cast_nonneg nN Y) _).trans
          (pow_le_pow_right₀ (one_le_pow₀ (one_le_pow₀ one_le_two)) (by omega))
    · have : (q.natDegree : ℝ) ≤ 2 ^ Y := by exact_mod_cast (definable_formula_exists_arrays.trans_le p2).trans Nat.lt_two_pow_self.le
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ one_le_two polynomial_bound_by_sixth_power
  have al : Algebra.IsAlgebraic (matrix_submodule T) L := local_congruence_of_intertwining.basis.isAlgebraic_field
  have extension_set_of_finset := lie_102 local_congruence_of_intertwining.basis
  have map_ring_bifiltration_exp_mul_exp := ((Set.finite_range (G.U false)).union (Set.finite_range (G.U true))).to_subtype
  let E := IntermediateField.adjoin (matrix_submodule T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range (G.U false) ∪ Set.range (G.U true))
  have e : G.K T ξ = K.restrictScalars (matrix_submodule T) := by
    rw [IntermediateField.adjoin_adjoin_left, PlaneCurveParametrizationData.K, ← Set.union_assoc]
  have deriv_adjoint_exponential : FiniteDimensional (matrix_submodule T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have transform_generated_degree : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have := Fintype.ofFinite Λ.G
  have rk := SiegelGeometry.MatrixSpecialization.exists_rank_bound_of_valuation_le (D := Bool → Λ.G) K (fun ι d => ∀ j a h, ι ⟨G.U j a, h⟩ = Λ.exists_ring_maps_with_nilpotent_images (d j) (G.U j) a)
    (fun ι => by
      obtain ⟨s, hs⟩ := SiegelGeometry.MatrixSpecialization.exists_complex_aut_between_embeddings_1 aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      choose d hd using uniform_points_of_local_bounds_1 uniform_points_of_local_bounds_2 z ok (s := s) fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      exact ⟨d, fun j a h => G.j.injective ((hs _ h).trans (hd j a))⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) <;> exact (h _ _ _).trans (h' _ _ _).symm)
  rw [e]
  refine ⟨FiniteDimensional.trans (matrix_submodule T) E K, (Module.finrank_mul_finrank (matrix_submodule T) E K).ge.trans ?_⟩
  rw [Fintype.card_fun, Fintype.card_bool, ← Nat.card_eq_fintype_card] at rk
  exact Nat.mul_le_mul local_congruence_of_intertwining.rank (rk.trans (Nat.pow_le_pow_left Λ.card.2 2))⟩
end finite_scale_index.H.U
namespace finite_scale_index.H.U
open Matrix Complex SiegelGeometry.scalar_extension_condition_1 SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open MvPolynomial (aeval eval monomial)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open SiegelGeometry.weighted_degree_sequence_condition (eval_valuation_subring_compatibility preserves_tagged_data exi_101)
open scoped IntermediateField
attribute [local irreducible] PolynomialMethods.A
variable {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) {ζ : ℂ}
theorem exists_uniform_weighted_degree_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (r : SiegelGeometry.weighted_degree_sequence_condition.intermediate_field_specialization_principle) (m : ℕ) (evr_100 : m ≤ valuation_filtration_piece) (blm_100 : C.r 3 ≤ valuation_filtration_piece) : ∃ c ≤ PolynomialMethods.A 3 valuation_filtration_piece,
    ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (S : Fin m → ℂ) (X Z : ℕ) (T : σ → L) ξ ev N (I : PairedCoordinateIndices C m), ProjectiveImageCriterion S X Z T ξ ev N → 2 ≤ X → X ^ c ≤ Z →
    (∀ f : MvPolynomial (Fin m) ℤ, ClosedProjectiveEmbedding f X (2 ^ X) → aeval S f = 0 → aeval ξ f = 0) ∧ (Is I X S → Is I X ξ) := by
  obtain ⟨c, q, H⟩ := PolynomialMethods.H.determinant_equations_of_extension (r m valuation_filtration_piece definable_vector_combination evr_100)
  refine ⟨(C.r 3 + 1) * c, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination,
    fun σ _ L _ _ _ S X Z T ξ ev N I h deformed_anticommutator int_109 => ?_⟩
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ : ∃ Y, C.r 3 + 1 ≤ Y ∧ X ≤ Y ∧ Y ^ c ≤ Z :=
    ⟨X ^ (C.r 3 + 1), (Nat.lt_pow_self deformed_anticommutator).le, Nat.le_self_pow (by omega) X, pow_mul X _ c ▸ int_109⟩
  replace H := H σ L S X Y Z T ξ ev N h (by omega) y2 h_le_4472
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, ClosedProjectiveEmbedding f D B → ClosedProjectiveEmbedding f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H _ (((p.mono d le_rfl).fg_adjoin_and_is_transcendence_basis (p'.mono d' le_rfl)).mono le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := ClosedProjectiveEmbedding.X (σ := Fin m)
  have cd : ∀ Q : Finset (Fin (C.r 3)), Q.card + 1 ≤ Y := fun Q => by have := Q.card_le_univ.trans_eq (Fintype.card_fin _); omega
  refine ⟨fun f p => H f (p.mono y2 (pow_le_pow_right₀ one_le_two y2)), fun ⟨⟨Q, q, A, a, a', e⟩, e1, e2⟩ =>
    ⟨⟨Q, q, A, a, a', fun j => ?_⟩, fun t => ⟨(e1 t).1.imp fun c e => ?_, fun c => ?_⟩, fun t Q q => ?_⟩⟩
  · have := cd Q
    simpa using K ((x (I.χ j)).mul (SiegelGeometry.weighted_degree_sequence_condition.I.polynomial_bounds_prod Q (I.u j))) ((x I.z).pow A) (by omega) (by omega) (by norm_num)
      (by simpa using e j)
  · simpa using K (x I.z) ((x (I.u false c)).fg_adjoin_and_is_transcendence_basis (x (I.u true c))) (by omega) (by omega) (by norm_num) (by simpa using e)
  · simpa using K ((x (I.u false c)).fg_adjoin_and_is_transcendence_basis (x (I.u true c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega) (by norm_num)
      (by simpa using (e1 t).2 c)
  · have := cd Q
    simpa using K (SiegelGeometry.weighted_degree_sequence_condition.I.polynomial_bounds_prod Q (I.u false)) ((x I.z).mul (x (I.μ Q))) (by omega) (by omega) (by norm_num)
      (by simpa using e2 t Q q)
theorem scalar_extension_valuation_estimate {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (h_le_5470 : polynomial_bound_condition_4) (hST : binary_polynomial_valuation_condition) (h_arg_2923 : SiegelGeometry.weighted_degree_sequence_condition.tripotent_valuation_extension_condition) (h_arg_1014 : SiegelGeometry.weighted_degree_sequence_condition.prime_field_principle) (h_arg_3214 : SiegelGeometry.weighted_degree_sequence_condition.number_field_valuation_hypothesis_10) (exists_alg_equiv_of_fixed_values : local_number_field_condition_1) (uniform_points_of_local_bounds_2 : valuation_extension_condition_9)
    (aut : SiegelGeometry.F.zilber_pink_height_bound_13) (z : complex_valuation_condition C ζ) (m₀ m c₁ n : ℕ) (exi_122 : m₀ ≤ valuation_filtration_piece) (evr_100 : m ≤ valuation_filtration_piece) (blm_100 : c₁ ≤ valuation_filtration_piece) (def_100 : n ≤ valuation_filtration_piece)
    (h_loc_21044 : ∃ c ≤ PolynomialMethods.A 260 valuation_filtration_piece, PolynomialMethods.H.finite_pair_index_2 C ζ m n c) (cont_diff_at_smul_fderiv_apply : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.H.finite_family_2 C ζ m₀ c) : ∃ c ≤ PolynomialMethods.A 261 valuation_filtration_piece,
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : PairedCoordinateIndices C m) x (k : Equ_100) [NumberField k] (y : Fin m → k) (P X Z : ℕ) (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : divisor_section_space_1 T →+* ℂ)
    (N : ℕ) U (N₀ : ℕ) v (𝒬 : Finset ℕ) w, ModularDivisibilityData I ζ x (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z → y I.z ≠ 0 →
    root_coordinate_condition D U (x false) → D.HomogeneousMetricData U N₀ v → Module.finrank ℚ k ≤ X → N₀ ≤ 2 ^ X → P ≤ X →
    (∀ f : MvPolynomial (Fin m) ℤ, ClosedProjectiveEmbedding f X (2 ^ X) → aeval (fun i => (y i : ℂ)) f = 0 → aeval ξ f = 0) →
    padic_coordinate_condition I ζ m₀ c₁ P x y v 𝒬 w → projective_point_field_condition D (x false) (X ^ c) ∨
      ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / X + X ^ c := by
  classical
  obtain ⟨c2, definable_formula_exists_arrays, h_loc_21044⟩ := h_loc_21044
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, eva_104, hH⟩ := exists_valuation_index_le_three uniform_points_of_local_bounds_2 aut D C ζ z m n
  obtain ⟨curve_point_bound_of_auxiliary_bounds, normal_level_polynomial_bound, h_le_5470⟩ := PolynomialMethods.H.determinant_equations_of_extension (h_le_5470 n valuation_filtration_piece definable_vector_combination def_100)
  obtain ⟨valuation_extension_of_approximation, definable_determinant_product_equations, cont_diff_at_smul_fderiv_apply⟩ := cont_diff_at_smul_fderiv_apply
  obtain ⟨polynomial_reduction_of_finite_count, h_loc_15742, h7⟩ := PolynomialMatrix_4.period_lattice.ex <| (((PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.add (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow valuation_extension_of_approximation)).pow c₁).add (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow valuation_extension_of_approximation)).add
    ((PolynomialMatrix_4.period_lattice.const m).add ((PolynomialMatrix_4.period_lattice.const 2).mul ((PolynomialMatrix_4.period_lattice.const m₀).mul (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow valuation_extension_of_approximation))))
  obtain ⟨c, q, hc⟩ := PolynomialMethods.NumberFieldPolynomials_5.image_kernel_factorizations (i := 261) (PolynomialMethods.H.determinant_equations_of_extension (exists_uniform_number_field_constant n c2 (curve_point_vanishing_of_fiber_hypotheses + 1) 3 curve_point_bound_of_auxiliary_bounds polynomial_reduction_of_finite_count (PolynomialMethods.A 260 valuation_filtration_piece) (PolynomialMethods.NumberFieldPolynomials_5.exi_138 definable_vector_combination) (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound def_100) definable_formula_exists_arrays (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by omega))
    (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)) (PolynomialMethods.NumberFieldPolynomials_5.up normal_level_polynomial_bound) (by
      subst h_loc_15742
      exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply max_le)))
  refine ⟨c, q, fun L _ _ _ I x k _ y P X Z T ξ ev N U N₀ v 𝒬 w hd int_109 hz eventually_det_norm_controls_sum hpr hk hN₀ homogeneous_component_function rel hQ => ?_⟩
  clear q definable_formula_exists_arrays eva_104 normal_level_polynomial_bound definable_determinant_product_equations h_loc_15742 exi_122 evr_100 blm_100 def_100
  have log_product_ratio_le_matrix_bound := hd.two
  have nor_101 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X log_product_ratio_le_matrix_bound 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases h_loc_21044 L I x _ X Z T ξ ev N U N₀ v (complex_function_space n c2 X) hd (nor_101.trans int_109) eventually_det_norm_controls_sum hpr hN₀ with h | ⟨J, ScaleDominates, blo_104, h_loc_12285, h_arg_3187, h_le_2509, hl⟩
  · exact .inl (polynomial_valuation_bound_mono h (by exact_mod_cast nor_101))
  right
  have AnalyticGeometry : X ≤ valuation_cutoff_1 n c2 X := Nat.le_add_left _ _
  obtain ⟨l, lp, weierstrass_coordinates, prime_exponent, height_one_prime_weight, ⟨Λ⟩⟩ := cont_diff_at_smul_fderiv_apply (valuation_cutoff_1 n c2 X) ScaleDominates (log_product_ratio_le_matrix_bound.trans AnalyticGeometry) h_arg_3187
    (h_le_2509.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  replace h7 := h7 _ (log_product_ratio_le_matrix_bound.trans AnalyticGeometry)
  replace hc := fun N => hc X log_product_ratio_le_matrix_bound _ N le_rfl
  beta_reduce at h7
  generalize valuation_cutoff_1 n c2 X ^ valuation_extension_of_approximation = Y at prime_exponent Λ h7
  generalize valuation_cutoff_1 n c2 X ^ polynomial_reduction_of_finite_count = b at h7 hc
  obtain ⟨G, eval_sum_eq_zero_map, O, hd', ok, hto, sep, exists_invariant_of_bounded_degree, hex, hB⟩ := hl m₀ l Y Λ lp height_one_prime_weight (by omega)
  obtain ⟨M, v', M0, hM1, hM⟩ := hQ.2 l Y Λ lp (by omega) (by omega)
  replace hM1 : M ≤ 2 ^ b := hM1.trans (Nat.pow_le_pow_right two_pos
    ((Nat.pow_le_pow_left (show P + Y ≤ valuation_cutoff_1 n c2 X + Y by omega) c₁).trans (by omega)))
  obtain ⟨B, hBc, sat, hB⟩ := hB v'
  obtain ⟨hx, fd, hN⟩ := hH L I T ξ _ X Z eval_sum_eq_zero_map N m₀ l Y Λ G hd'.mod log_product_ratio_le_matrix_bound ok
  have hF := hc _ (hN.trans ((Nat.mul_le_mul (Nat.le_add_right X b) (Nat.pow_le_pow_left (show Y ≤ X + b by omega) 2)).trans_eq
    (pow_succ' _ 2).symm))
  have is_compatible_lie_extension : 0 < Module.finrank (matrix_submodule T) (G.K T ξ) := Module.finrank_pos
  have eventually_zero_of_wronskian_eq_zero : 0 < (X + b) ^ (curve_point_vanishing_of_fiber_hypotheses + 1) := pow_pos (by omega) _
  have singleton_height_bound_iff : X + b ≤ (X + b) ^ (curve_point_vanishing_of_fiber_hypotheses + 1) := Nat.le_self_pow (by omega) _
  have polynomial_differentiation_condition_1 : (X + Y) ^ curve_point_vanishing_of_fiber_hypotheses ≤ (X + b) ^ (curve_point_vanishing_of_fiber_hypotheses + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have un : ∀ (E : IntermediateField (matrix_submodule T) L) (j : ℕ) a, (N : L) ^ j * a ∈ E ↔ a ∈ E := fun E j a => ⟨fun h => by
    have := mul_mem (inv_mem (pow_mem (natCast_mem E N) j)) h
    rwa [inv_mul_cancel_left₀ (pow_ne_zero j (Nat.cast_ne_zero.2 hd'.mod.pos.ne'))] at this, mul_mem (pow_mem (natCast_mem E N) j)⟩
  have exists_subst_hom_preserving_constant := IntermediateField.subset_adjoin (matrix_submodule T) (E := L)
  obtain ⟨ψ, psi_cast_add, hψ, h_loc_6117⟩ := h_le_5470 L T hd'.mod.basis (Fin m ⊕ Bool × Λ.A)
    (Sum.elim (fun i => N ^ 1 * ξ i) fun p => N ^ Y * G.U p.1 p.2) ((X + b) ^ (curve_point_vanishing_of_fiber_hypotheses + 1)) (X ^ c2) _ _ _ J O (G.K T ξ) B
    (le_antisymm (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ((⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
        exacts [(un _ 1 _).1 (exists_subst_hom_preserving_constant _ ⟨.inl i, rfl⟩), (un _ Y _).1 (exists_subst_hom_preserving_constant _ ⟨.inr (false, a), rfl⟩), (un _ Y _).1 (exists_subst_hom_preserving_constant _ ⟨.inr (true, a), rfl⟩)]))
      (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨i | ⟨_ | _, a⟩, rfl⟩
        exacts [(un _ 1 _).2 (exists_subst_hom_preserving_constant _ (.inl (.inl ⟨i, rfl⟩))), (un _ Y _).2 (exists_subst_hom_preserving_constant _ (.inl (.inr ⟨a, rfl⟩))), (un _ Y _).2 (exists_subst_hom_preserving_constant _ (.inr ⟨a, rfl⟩))])))
    rfl (le_trans (by
      have := Nat.mul_le_mul_left m₀ Λ.card.1
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega) Nat.lt_two_pow_self.le)
    (by
      rintro (i | p)
      · rw [Sum.elim_inl, pow_one]
        exact (hd'.mod.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
      · exact (hx p.1 p.2).mono polynomial_differentiation_condition_1 (pow_le_pow_right₀ one_le_two polynomial_differentiation_condition_1)) blo_104 h_loc_12285 sep exists_invariant_of_bounded_degree sat (weighted_counting_bound is_compatible_lie_extension eventually_zero_of_wronskian_eq_zero hBc)
  clear hc singleton_height_bound_iff polynomial_differentiation_condition_1
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels T (ψ : L) ≤ Module.finrank (matrix_submodule T) (G.K T ξ) := finite_conjugates_of_integral_tuple _ ψ
  generalize Module.finrank (matrix_submodule T) (G.K T ξ) = N₁ at hF is_compatible_lie_extension hψ h_loc_6117 exists_weighted_homogeneous_monic_relation
  generalize (X + b) ^ (curve_point_vanishing_of_fiber_hypotheses + 1) = W at hF eventually_zero_of_wronskian_eq_zero hψ h_loc_6117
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
  have main := h_arg_3214 k (Fin m) y (y I.z) (val eval_sum_eq_zero_map ψ) (X * D) (X * D * X) (2 ^ E * 2 ^ (X * D))
    (𝒬.filter fun p => ¬ p ∣ N * M) x0
    (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le vector_submodule_of_matrix (one_le_pow₀ one_le_two)) v2 v3 (by
      intro p hp
      obtain ⟨hp, residue_comparison_coordinate_transform⟩ := Finset.mem_filter.1 hp
      obtain ⟨pp, wp, coordinate_exponent_2, wz⟩ := hQ.1 p hp
      refine ⟨pp, w p, wp, wz, fun O' e => ?_⟩
      rw [← e] at wp coordinate_exponent_2
      have infinite_place_nat_cast_5 := valuation_nat_cast_eq_one_of_not_dvd O' (by simpa using (valuation_comap_lt_one_iff_map_lt_one _ O' _).1 wp) pp fun h : p ∣ N => residue_comparison_coordinate_transform (h.mul_right _)
      obtain ⟨F, _, le, hE⟩ := valuation_of_coordinate_field exists_alg_equiv_of_fixed_values hd'.mod ok hto infinite_place_nat_cast_5 (fun f a => rel f (a.mono homogeneous_component_function (pow_le_pow_right₀ one_le_two homogeneous_component_function))) _
        (hM p hp (fun h => residue_comparison_coordinate_transform (h.mul_left _)) O' e)
      refine h_arg_2923 m n L _ X Z T ξ eval_sum_eq_zero_map N I.z Q F O O' ψ _ hd'.mod hT (le (exists_subst_hom_preserving_constant _ (.inl (.inl ⟨_, rfl⟩)))) (le ψ.2) hψ.1 exists_invariant_of_bounded_degree infinite_place_nat_cast_5 coordinate_exponent_2
        fun σ h1 h2 => h_loc_6117 _ (hB σ h1 (hE _ (fun i => ?_) h2 fun ht => hex ht σ h1))
      simpa [eval_int_mv_polynomial] using (evaluation_preserves_extension exists_invariant_of_bounded_degree σ (MvPolynomial.X i)).1)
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
  have s2 := sum_log_block_bounds_le (𝒬.filter fun p => p ∣ N * M) (Nat.mul_pos hd'.mod.pos M0) fun p hp =>
    ⟨(hQ.1 p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩
  have mul_vec_eq_zero_of_det_ne_zero := log_le_of_le_two_pow (a := X + b) (Nat.mul_pos hd'.mod.pos M0)
    (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le hM1)
  have determinant_product_equations_of_pos : ((X * (E + X * D) : ℕ) : ℝ) + (X + b : ℕ) ≤ (X : ℝ) ^ c := by
    have : X * (E + X * D) + (X + b) ≤ X ^ c := by omega
    exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not 𝒬 fun p => p ∣ N * M]
  linarith
theorem uniform_points_of_valuation_extension_1 : PolynomialMethods.H.number_field_valuation_condition_20 := by
  intro h2 h_le_5470 hST h_arg_6606 h_arg_2923 h_arg_1014 h_arg_3214 exists_alg_equiv_of_fixed_values uniform_points_of_local_bounds_2 aut h_loc_21044 D K ζ valuation_filtration_piece m₀ m c₁ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero exi_122 evr_100 blm_100 cont_diff_at_smul_fderiv_apply
  have definable_vector_combination := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.derivation_eq_on_transcendence_basis.exi_138
  choose! cn hC uniform_point_valuation_bound using fun n (h : n < m) => scalar_extension_valuation_estimate K definable_vector_combination h_le_5470 hST h_arg_2923 h_arg_1014 h_arg_3214 exists_alg_equiv_of_fixed_values uniform_points_of_local_bounds_2 aut prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.dou_100 m₀ m c₁ n exi_122 evr_100 blm_100 (h.le.trans evr_100)
    (h_loc_21044 D K ζ valuation_filtration_piece m n prime_dvd_of_deriv_eq_zero_of_residue_eq_zero evr_100 (h.le.trans evr_100)) cont_diff_at_smul_fderiv_apply
  obtain ⟨c1, bracket_quadratic_form_le, hR⟩ := exists_uniform_weighted_degree_bound K definable_vector_combination h_arg_6606 m evr_100 (le_self_add.trans prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.2.1)
  obtain ⟨C, q, integral_finset, hC⟩ : ∃ C ≤ PolynomialMethods.A 261 valuation_filtration_piece, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨_, le_rfl, PolynomialMethods.NumberFieldPolynomials_5.up bracket_quadratic_form_le, hC⟩
  obtain ⟨C', q', h2⟩ := PolynomialMethods.NumberFieldPolynomials_5.image_kernel_factorizations (i := 266) (PolynomialMethods.H.determinant_equations_of_extension (h2 m C _ (PolynomialMethods.NumberFieldPolynomials_5.exi_138 definable_vector_combination) (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound evr_100) q))
  refine ⟨C' * (C + 1), by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination,
    fun I x k _ y U N P v 𝒬 w hat his hz eventually_det_norm_controls_sum hpr BinaryPolynomial_1 hk hN hQ => ?_⟩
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
      obtain ⟨pp, wp, coordinate_exponent_2, wz⟩ := hQ.1 p hp
      generalize w p = w at wp coordinate_exponent_2 wz
      refine ⟨pp, by_contra fun hn => ?_⟩
      have a1 := valuation_nat_cast_eq_one_of_not_dvd w wp pp hn
      have a2 : w.valuation (G : k) < 1 := by
        rw [e', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs w coordinate_exponent_2 Q))) wz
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
  obtain ⟨r1, r2⟩ := hR _ L _ X _ T ξ ev N' I mod log_product_ratio_le_matrix_bound (up _ integral_finset)
  rcases uniform_point_valuation_bound n nm L I x k y P X (X ^ C) T ξ ev N' U N v 𝒬 w ⟨log_product_ratio_le_matrix_bound, mod, height_ratio_le, hat, r2 (map_of_bound_le (algebraMap k ℂ) his homogeneous_component_function)⟩
    (up _ (hC n nm)) hz eventually_det_norm_controls_sum hpr (hk.trans homogeneous_component_function) (hN.trans (Nat.pow_le_pow_right two_pos homogeneous_component_function)) homogeneous_component_function r1 hQ with h | h
  · exact .inl (polynomial_valuation_bound_mono h top)
  · exact .inr (h.trans (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 homogeneous_component_function)) top))
end finite_scale_index.H.U
