import P.MapAevalEqZeroOfKerLe_M05219
import P.ExistsBoundedConjugateFields_M18517
import P.IntegralBaseOfPositiveLevel_M95768

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.SubexponentialWeightedAction
open Matrix Module finite_scale_index finite_scale_index.L finite_scale_index.IsHypersurfacePresentation finite_scale_index.fib_100
open is_admissible_matrix.galois_equivariant_correspondence_growth (definable_coordinate_bounds)

variable {D : IsHypersurfacePresentation} {x y x' y' : complex_coordinate_condition D.n ℝ} {U b : RootCorootAxioms D.n}

theorem subalgebra_sup_of_commuting (hb : D.Sub b) (hU : D.Sub U) (c : U ≤ D.exists_common_valuation_denominator b) : D.Sub (b ⊔ U) := fun p hp q hq => by
  obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hp
  obtain ⟨a', ha', z', hz', rfl⟩ := Submodule.mem_sup.1 hq
  rw [ad_add_3, add_mulVec, mulVec_add, mulVec_add, mem_matrix_centralizer_iff.1 (c hz') a ha, ad_mul_vec_eq_neg_swap z a', mem_matrix_centralizer_iff.1 (c hz) a' ha', neg_zero,
    add_zero, zero_add]
  exact Submodule.add_mem_sup (hb a ha a' ha') (hU z hz z' hz')

theorem derivation_space_le (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) {t : complex_coordinate_condition D.n ℤ} (nb : D.lie_subspace_compatible b x) (p : ComplexVectorPairData D b t x) (hU : U ≤ D.subobject_of_weighted_submodule x) : D.aev_100 U ≤ D.exists_common_valuation_denominator b := by
  obtain ⟨-, -, ⟨a, ha, hz⟩, not_countable_image_ball, am, -⟩ := count_le_succ_height_mul_pi D b x nb
  have nm := (count_le_succ_height_mul_pi D _ x (lie_compatible_of_small_range am)).2.2.2.1
  have e : ad D.L ℝ a *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = 0 := by
    have h1 : ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = 0 := p.2 _ p.1 (ad_mul_vec_self_1 _)
    have h2 := mem_centralizer_iff_ad_mul_vec_eq_zero.1 hz _ (rational_cast_mem_real_span p.1)
    rwa [ad_mul_vec_eq_neg_swap, ad_sub_1, sub_mulVec, h1, zero_sub, neg_neg] at h2
  have le : D.subobject_of_weighted_submodule x ≤ (b ⊓ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule x)) ⊔ D.exists_common_valuation_denominator b := sInf_le ⟨subalgebra_sup_of_commuting (lie_subspace_compatible_inf nb nm).2.1 not_countable_image_ball.2.1 fun z hz =>
      mem_matrix_centralizer_iff.2 fun a ha => mem_matrix_centralizer_iff.1 hz a ha.1, by
    rw [derivation_residue_sup]
    refine Submodule.mem_sup.2 ⟨a, mem_real_span_of_rational_duals.2 fun φ => ⟨mem_real_span_of_rational_duals.1 ha φ, (descends_to_subfield.mem_iff_centralizes nb.1).2 (p.2 _ (mem_real_span_of_rational_duals.1 ha φ) ?_)⟩, _, hz,
      add_sub_cancel _ _⟩
    rw [← linear_map_ad_mul_vec, e]; exact funext fun _ => φ.map_zero⟩
  refine Submodule.span_le.2 ?_
  rintro _ ⟨m, hm, m', hm', rfl⟩
  obtain ⟨a', ha', z', hz', e'⟩ := Submodule.mem_sup.1 (le (hU hm'))
  obtain ⟨a, ha, z, hz, e⟩ := Submodule.mem_sup.1 (le (hU hm))
  rw [← e', mulVec_add, mem_matrix_centralizer_iff.1 ha'.2 m (hU hm), zero_add, ← e, ad_add_3, add_mulVec, mem_matrix_centralizer_iff.1 hz' a ha.1, zero_add]
  exact not_countable_image_ball.2.1 z hz z' hz'

theorem con_101 (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (weighted_monomial_mem : tagged_matrix_inverse_separation_condition) {t : complex_coordinate_condition D.n ℤ} {N N' : ℕ} (tb : D.ultrafilter_bounded b y) (lb : b ≤ D.subobject_of_weighted_submodule y)
    (w : x ∈ D.analytic_sequence_of_auxiliary_hypotheses b y) (p : ComplexVectorPairData D b t x) (h_mem_1071 : D.ultrafilter_bounded U x) (h_loc_318 : U ≤ D.subobject_of_weighted_submodule x) (ne : U ≠ ⊥) (pulled_back_operator_condition : D.subalgebra_compatibility b N) (matrix_relation_complexity_bound : D.subalgebra_compatibility U N') :
    D.ultrafilter_bounded (b ⊔ U) y ∧ b ⊔ U ≤ D.subobject_of_weighted_submodule y ∧ b < b ⊔ U ∧ D.subalgebra_compatibility (b ⊔ U) (N * N') := by
  obtain ⟨exists_nonarchimedean_product_approximation, antilinear_part_eq, -⟩ := (lie_normalizer_reduction_1 D b y).2 tb
  replace exists_nonarchimedean_product_approximation := exists_nonarchimedean_product_approximation x w
  have c : U ≤ D.exists_common_valuation_denominator b := ((lie_normalizer_reduction_1 D U x).2 h_mem_1071).2.1.ge.trans (derivation_space_le count_le_succ_height_mul_pi exists_nonarchimedean_product_approximation.1 p h_loc_318)
  have o : ∀ a ∈ b, ∀ z ∈ U, a ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ z = 0 := fun a ha z hz => by
    have := ((weighted_monomial_mem D).2 x w.1).2.2 b antilinear_part_eq _ (rational_cast_mem_real_span ha) _ (rational_cast_mem_real_span (c hz))
    rw [killing_pairing_ne_zero, local_approximation_bound.real_cast_bilinear_form] at this
    exact_mod_cast this
  have residue_approximation_of_discrete_norm : D.ultrafilter_bounded (b ⊔ U) x := ⟨⟨w.1, subalgebra_sup_of_commuting exists_nonarchimedean_product_approximation.1.2.1 h_mem_1071.1.2.1 c, fun q hq => by
      obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hq
      rw [perfect_field_map_add, mulVec_add, derivation_residue_sup]
      exact Submodule.add_mem_sup (exists_nonarchimedean_product_approximation.1.2.2 a ha) (h_mem_1071.1.2.2 z hz)⟩, fun V s h => sup_le
    (exists_nonarchimedean_product_approximation.2 V s ((inf_le_inf_right _ (derivation_residue_set_le_iff.2 le_sup_left)).trans h))
    (h_mem_1071.2 V s ((inf_le_inf_right _ (derivation_residue_set_le_iff.2 le_sup_right)).trans h))⟩
  refine ⟨((lie_normalizer_reduction_1 D _ x).2 residue_approximation_of_discrete_norm).1 y ⟨tb.1.1, derivation_residue_set_le_iff.2 le_sup_left (neg_sub x y ▸ neg_mem w.2)⟩,
    sup_le lb (h_loc_318.trans (sInf_le ⟨(small_range_sequence_of_det tb.1.1).2.1, ?_⟩)), left_lt_sup.2 fun h => ne ?_, mul_pos pulled_back_operator_condition.1 matrix_relation_complexity_bound.1, fun a => ?_⟩
  · exact sub_add_cancel x y ▸ add_mem (derivation_residue_set_le_iff.2 lb w.2) (small_range_sequence_of_det tb.1.1).2.2
  · exact le_bot_iff.1 fun z hz => local_approximation_bound.eq_zero_of_residue_pairings h_mem_1071.1 hz fun q hq => o z (h hz) q hq
  · obtain ⟨p1, m1, def_101⟩ := pulled_back_operator_condition.2 a
    obtain ⟨p2, dot_product_singleton_words, ist_100⟩ := matrix_relation_complexity_bound.2 a
    have e : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero ((N' : ℤ) • p1 + (N : ℤ) • p2) = (N' : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero p1 + (N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero p2 := by ext i; simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
    refine ⟨_, e ▸ Submodule.add_mem_sup (b.smul_mem _ m1) (U.smul_mem _ dot_product_singleton_words), fun q hq => ?_⟩
    obtain ⟨r, hr, z, hz, rfl⟩ := Submodule.mem_sup.1 hq
    have a1 := def_101 r hr
    have a2 := ist_100 z hz
    have a3 := o _ m1 z hz
    have le_one_sub_inv_mul := (scaled_pairing_comm _ _).trans (o r hr _ dot_product_singleton_words)
    rw [e]
    simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, mulVec_add, dotProduct_add, smul_eq_mul, Nat.cast_mul] at a1 a2 ⊢
    linear_combination (N' : ℚ) * a1 + N * a2 - N' * a3 - N * le_one_sub_inv_mul

theorem block_perturbation_estimate (re : valuation_reduction_principle) (separating_coordinates_smul : unlikely_intersection_height_bound) (m0 : integer_exponent_data) (pt : graded_fraction_polynomial_condition) (t1 : adjoint_mem_and_neg_eigenvalue) (t2 : adjoint_translation_formula) (matrix_submodule_bound_combined : AdjointGeneratingTriple) (C : D.LevelIndexedCoordinateFamily) :
    ∃ (κ : ℕ) (R : Set (complex_coordinate_condition D.n ℝ)), (∀ y ∈ D.X, ∃ γ ∈ D.norm_kronecker_eq_mul 3, arithmeticAction_1 γ y ∈ R) ∧ ∀ y ∈ R, ∀ U X, D.ultrafilter_bounded U y → D.subalgebra_compatibility U X →
      ∃ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, ∃ t, ComplexVectorPairData D U t x ∧ ∃ Q : Finset (complex_coordinate_condition D.n ℝ), Q.card ≤ (X + 2) ^ κ ∧
        ∀ σ u, C.GaloisLevelCompatibility σ y y u → ∃ x' ∈ Q, ∃ v, C.GaloisLevelCompatibility σ x x' v := by
  classical
  obtain ⟨c, PP, c0, re⟩ := re D
  choose E separating_coordinates_smul using fun P => separating_coordinates_smul D P c c0
  choose κ matrix_submodule_bound_combined using fun P P' => matrix_submodule_bound_combined D P P' c c0
  obtain ⟨t, pt⟩ := pt D
  obtain ⟨B, hB⟩ := descends_to_subfield.exists_quadratic_killing_pairing_bound D t
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ P ∈ PP, E P ≤ A := ⟨PP.sup fun P => ⌈E P⌉₊, fun P h =>
    Nat.ceil_le.1 (Finset.le_sup (f := fun P => ⌈E P⌉₊) h)⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ P ∈ PP, ∀ P' ∈ PP, κ P P' ≤ K := ⟨PP.sup fun P => PP.sup (κ P), fun P h P' h' =>
    (Finset.le_sup h').trans (Finset.le_sup (f := fun P => PP.sup (κ P)) h)⟩
  refine ⟨PP.card + (B * A ^ 2 + 4 + 1) * K, {y | ∃ P ∈ PP, D.CompatibleValuationFamily P c y}, re, fun y ⟨P, hP, hr⟩ U X inu_100 de => ?_⟩
  obtain ⟨v, wed_100, complex_coordinate_components⟩ := separating_coordinates_smul P U y X hr inu_100.1 de
  obtain ⟨y₁, w, block_perturbation_estimate⟩ := t1 D t U y X v pt inu_100.1 ⟨de.1, complex_coordinate_components⟩
  choose Q differential_coefficient_eval hQ using fun P' => matrix_submodule_bound_combined P P' y U X (B * (A * X ^ 2) ^ 2) hr inu_100 de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast (wed_100 p q).trans (mul_le_mul_of_nonneg_right (hA P hP) (by positivity))
  refine ⟨y₁, w, _, block_perturbation_estimate, PP.biUnion Q, (Finset.card_biUnion_le_card_mul _ _ _ fun P' h => (differential_coefficient_eval P').trans
    (Nat.pow_le_pow_right (by omega) (hK P hP P' h))).trans (descends_to_subfield.elliptic_relation_descent le_rfl), fun σ u mk => ?_⟩
  obtain ⟨t', x, u', a1, a2, a3, le_one_sub_inv_mul⟩ := t2 D _ σ y u U _ y₁ mk inu_100 w block_perturbation_estimate
  obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
  exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' t' x a1 δ hδ a3 (le_one_sub_inv_mul ▸ tr) r'⟩, _, ((m0 D (graded_matrix_ring C) σ y₁ x u' a2).2.2.1 δ hδ).1⟩

theorem scale_dominates_arithmetic_action (lv : F.CanonicalHeights_1) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) {γ : matrix_transformation_group D.n} (hγ : γ ∈ D.norm_kronecker_eq_mul 3) {X : ℝ} : ScaleDominates D X y y' → ScaleDominates D X (arithmeticAction_1 γ y) y' := by
  rintro ⟨U, N, inu_100, le, de, hN, δ, hδ, w, hw, rfl⟩
  have weighted_projectors_mul_inverse := (((lv D 3).1 γ).1 hγ).1
  obtain ⟨-, im, -, cm, t⟩ := lie_compatible_arithmetic_action D D _ U y ((lv D 3).2 γ weighted_projectors_mul_inverse) inu_100.1
  rw [local_approximation_bound.action_matrix_mul_vec] at im cm t
  exact ⟨_, N, t inu_100, (Submodule.map_mono le).trans cm.ge, local_approximation_bound.matrix_condition_map weighted_projectors_mul_inverse de, hN, δ * γ⁻¹, mul_mem hδ (inv_mem hγ), _,
    im.le ⟨w, hw, rfl⟩, by rw [← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel_right]⟩

variable {C : D.LevelIndexedCoordinateFamily} {σ : ℂ ≃+* ℂ} {u : ℕ → transform_compatible D.n ℤ}
theorem theta_coordinates_galois_equivariant (h : σ (C.ζ 3) = C.ζ 3) (m : C.GaloisLevelCompatibility σ x x' u) : definable_coordinate_bounds (C.θ 3 x') = fun i => σ (definable_coordinate_bounds (C.θ 3 x) i) :=
  funext fun _ => (descends_to_subfield.ratio_eq_of_homogeneous_elimination_1 ((C.ex 3 σ three_pos dvd_rfl h).2 x x' u m (C.wf _ _ _ _ m).2.2.1).2.2 _ _).trans
    (map_div₀ σ _ _).symm

theorem theta_eq_iff_mem_orbit (hx : x ∈ D.X) (hy : y ∈ D.X) : definable_coordinate_bounds (C.θ 3 y) = definable_coordinate_bounds (C.θ 3 x) ↔ y ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) {x} := by
  have B := (C.base 3 three_pos dvd_rfl).1
  refine ⟨fun h => ?_, fun ⟨γ, hγ, _, e, e'⟩ => funext fun i => descends_to_subfield.ratio_eq_of_homogeneous_elimination_1 ((B.sep x hx y hy).2 ⟨γ, hγ, e ▸ e'⟩) _ _⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (B.model.ne x hx)
  replace hj : C.θ 3 x j ≠ 0 := hj
  have e : ∀ i, C.θ 3 x i / C.θ 3 x j = C.θ 3 y i / C.θ 3 y j := fun i => (congrFun h (i, j)).symm
  have eventually_eq_of_equal_invariants : C.θ 3 y j ≠ 0 := fun z => by
    have := e j
    rw [div_self hj, z, div_zero] at this
    exact one_ne_zero this
  obtain ⟨γ, hγ, e'⟩ := (B.sep x hx y hy).1 ⟨C.θ 3 y j / C.θ 3 x j, div_ne_zero eventually_eq_of_equal_invariants hj, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, e, div_mul_cancel₀ _ eventually_eq_of_equal_invariants]⟩
  exact ⟨γ, hγ, x, rfl, e'⟩

theorem sum_abs_log_finite_places_le (m0 : integer_exponent_data) (h : σ (C.ζ 3) = C.ζ 3) (hx : x ∈ D.X) (hy : y ∈ D.X) (e : definable_coordinate_bounds (C.θ 3 y) = fun i => σ (definable_coordinate_bounds (C.θ 3 x) i)) :
    ∃ u, C.GaloisLevelCompatibility σ x y u := by
  obtain ⟨z, u, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl h).1 x hx
  obtain ⟨γ, hγ, _, rfl, rfl⟩ := (theta_eq_iff_mem_orbit (C.wf _ _ _ _ m).2.1 hy).1 (e.trans (theta_coordinates_galois_equivariant h m).symm)
  exact ⟨_, ((m0 D (graded_matrix_ring C) σ _ _ u m).2.2.1 γ hγ).1⟩

theorem completion_limit_of_lie_relations (exists_alg_equiv_of_fixed_values : unlikely_intersection_height_bound_3) (m0 : integer_exponent_data) (hK : K) (first_factor_relation_of_product : polynomial_analyticity_condition_1) {S : DerivationEmbeddingInvariance} (exists_nonarchimedean_product_approximation : D.ultrafilter_bounded b x) (hy : y ∈ D.analytic_sequence_of_auxiliary_hypotheses b x)
    (h : σ ((S.C D).ζ 3) = (S.C D).ζ 3) (m : (S.C D).GaloisLevelCompatibility σ x x u) (hy' : y' ∈ D.X)
    (e : definable_coordinate_bounds ((S.C D).θ 3 y') = fun i => σ (definable_coordinate_bounds ((S.C D).θ 3 y) i)) : y' ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses b x) := by
  obtain ⟨V, -, coeff_add_2, fr, -, H⟩ := (exists_alg_equiv_of_fixed_values S D σ x x u m).2.2 b exists_nonarchimedean_product_approximation
  obtain ⟨u', wf, -⟩ := (m0 D (graded_matrix_ring (S.C D)) σ x x u m).1
  have c := ((hK D u u' wf b b (first_factor_relation_of_product D _ σ x u b m exists_nonarchimedean_product_approximation)).2.1 b V coeff_add_2).1
  rw [inf_idem] at c
  have le : V ≤ b := inf_eq_right.1 (Submodule.eq_of_le_of_finrank_le inf_le_right (fr ▸ (hK D u u' wf _ _ c).1))
  obtain ⟨z, hz, v, prime_ideal_matrix_lift, -⟩ := H y hy
  obtain ⟨γ, hγ, _, rfl, rfl⟩ := (theta_eq_iff_mem_orbit hz.1 hy').1 (e.trans (theta_coordinates_galois_equivariant h prime_ideal_matrix_lift).symm)
  exact ⟨γ, hγ, _, ⟨hz.1, derivation_residue_set_le_iff.2 le hz.2⟩, rfl⟩
end ArithmeticMatrix.SubexponentialWeightedAction
