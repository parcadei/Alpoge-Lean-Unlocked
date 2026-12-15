import P.BlockMatrixCommutatorEq_M17472
import P.PlaneCurveParametrizationData_M72129

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.IntegralPolynomial_1
open finite_scale_index finite_scale_index.LT.A Matrix PolynomialMethods.AckermannBounds_1
variable {F G : Sc} {R : ℕ} {σ τ ι : Type} [Fintype σ] {M : ι → Matrix τ σ ℂ} {x : σ → ℂ}
theorem local_bound_matrix_image (lin : intermediate_field_elimination_condition_1 F) (b : ContainsSpecialLinear_1 R) (c : Fintype.card σ ≤ R) (m : ∀ a, WeightedIrreducibilityBounds R (M a)) (e : ∀ a, M a *ᵥ x = 0) :
    x ∈ Submodule.span ℂ {y | (∀ a, M a *ᵥ y = 0) ∧ valuation_tuple_equivalent (F R) y} := by
  refine Submodule.span_mono ?_ (((lin R σ (ι × τ) (of fun p => M p.1 p.2) 0 ⊤ b c
    (fun p => m p.1 p.2) fun _ => zero_is_dependent (blm_100 b)).1 fun _ => ⟨trivial, fun _ => trivial⟩).1 x (funext fun p => congrFun (e p.1) p.2))
  exact fun _ h => ⟨fun a => funext fun i => congrFun h.1 (a, i), h.2.1⟩
theorem paired_splitting_comparison (lin : intermediate_field_elimination_condition_1 F) (b : ContainsSpecialLinear_1 R) (c : Fintype.card σ ≤ R) (m : ∀ a, WeightedIrreducibilityBounds R (M a)) (v : ∀ a, valuation_tuple_equivalent R (M a *ᵥ x))
    (u : ∀ y, (∀ a, M a *ᵥ y = 0) → y = 0) : valuation_tuple_equivalent (F R) x := by
  obtain ⟨y, e, s, -⟩ := ((lin R σ (ι × τ) (of fun p => M p.1 p.2) (fun p => (M p.1 *ᵥ x) p.2) ⊤ b c
    (fun p => m p.1 p.2) fun p => v p.1 p.2).1 fun _ => ⟨trivial, fun _ => trivial⟩).2 x rfl
  rwa [sub_eq_zero.1 (u (x - y) fun a => (mulVec_sub _ _ _).trans (sub_eq_zero.2 (funext fun i => (congrFun e (a, i)).symm)))]
theorem ext (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (h : domain_vector_condition F G) (lin : intermediate_field_elimination_condition_1 F) (bas : field_valuation_condition_2 F) (exists_map_of_projective_relations : prime_power_window_extension_condition F) : intermediate_field_matrix_condition_4 G := fun D E' r A P R s _ sp E cm le sf => by
  obtain ⟨s, auxiliary_polynomial_substitution_1⟩ := height_growth_bounds_iff.1 s
  have g := h.1
  have b := contains_special_linear_iterate g s.1
  have u : ∀ k, R ≤ F^[k] R := fun k => up g R 0 k
  have c : ∀ k, Fintype.card (Fin D.n) ≤ F^[k] R := fun k => (Fintype.card_fin _).trans_le (s.2.1.trans (u k))
  have t : IndicatorDecomposition D.L E A P.e P.f P.c := { exi_200 P with mul_idempotent_both := fun i k => le ((exi_200 P).mul_idempotent_both i k), matrix_coordinate_polynomial_of_nondegenerate := fun i k => le ((exi_200 P).matrix_coordinate_polynomial_of_nondegenerate i k) }
  obtain ⟨π, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := proj_comp_smul_add D.mem P t cm
  obtain ⟨θ, h_le_4518, ⟨Q, q0, bracket_quadratic_form_le, q⟩, exists_theta_ne_zero, h_loc_18791, h_loc_8123, T, -, T1, adjoint_translation_formula⟩ := ((exists_map_of_projective_relations R E s.1 sf).2.2.2.2 cm).2.2
  obtain ⟨a, a'⟩ := orthogonal_projection_compatibility D.mem p1 p2 projection_eq_of_bracket_eq_zero
  have lie_generators_eq_smul : ∀ i, valuation_tuple_equivalent R (Sum.elim P.e P.f i) ∧ π (Sum.elim P.e P.f i) = Sum.elim P.e P.f i :=
    Sum.forall.2 ⟨fun i => ⟨(sp.2 i).1, p2 _ (basis_vector_mem i)⟩, fun i => ⟨(sp.2 i).2, p2 _ (coordinate_mem_generated_set i)⟩⟩
  have h_loc_15131 : ∀ x, valuation_tuple_equivalent R x → valuation_tuple_equivalent (F^[5] R) (π x) := fun x v =>
    paired_splitting_comparison (F := F) (M := fun v : {v // valuation_tuple_equivalent (F^[2] R) v ∧ valuation_tuple_equivalent (F^[2] R) (π v)} => ad D.L ℂ v.1) lin (b 4) (c 4)
      (fun w => (weighted_irreducibility_of_even_height g (s.mono (u 2)) w.2.1).mono (up g R 3 4))
      (fun w => (congrArg (valuation_tuple_equivalent _) (a w.1 x)).mpr (valuation_tuple_ad_mul_vec (F := F) g (s.mono (u 2)) w.2.2 (v.mono (u 2)))) fun y k => eq_zero_of_pairing_zero_1 D.mem fun z => by
        have frame_residual : π y = 0 := (a' y).1 fun i => k ⟨_, (lie_generators_eq_smul i).1.mono (u 2), (lie_generators_eq_smul i).2.symm ▸ (lie_generators_eq_smul i).1.mono (u 2)⟩
        have tez_100 : z - π z ∈ Submodule.span ℂ {y | (∀ i, ad D.L ℂ (Sum.elim P.e P.f i) *ᵥ y = 0) ∧ valuation_tuple_equivalent (F^[2] R) y} :=
          local_bound_matrix_image (F := F) lin (b 1) (c 1) (fun i => weighted_irreducibility_of_even_height (F := F) g s (lie_generators_eq_smul i).1) ((a' _).2 (by rw [map_sub, p2 _ (p1 z), sub_self]))
        have twm_100 : B D.L y (z - π z) = 0 := (Submodule.span_le (p := LinearMap.ker (B D.L y))).2 (fun w m => (prod_linear_combinations_eq_det_smul _ _).trans (neg_eq_zero.2
          (k ⟨w, m.2, by rw [(a' w).1 m.1]; exact fun _ => zero_is_dependent (blm_100 (b 2))⟩))) tez_100
        rwa [map_sub, a, frame_residual, map_zero, LinearMap.zero_apply, sub_zero] at twm_100
  obtain ⟨n, h_ne_zero_678, β, sβ⟩ := bas _ _ (LT.A.PlaneCurveParametrizationData π θ (F R)) (b 7) (c 7) (by
    rintro _ ⟨k, l, j, rfl⟩ i
    refine is_dependent_over_set_mul (F := F) g (b 6) ?_ (is_dependent_over_set_mono_1 (h_loc_15131 _ (valuation_tuple_single s.1 j) i) (up g R 5 6))
    have := product_dependence_bound (s := Finset.range k) (f := fun _ => θ) g (b 1) ((Finset.card_range k).trans_le l) fun _ _ => ⟨Q, q0, bracket_quadratic_form_le, q⟩
    rw [Finset.prod_const, Finset.card_range] at this
    exact is_dependent_over_set_mono_1 this (up g R 2 6))
  obtain ⟨L, φ, Θ, ι, ⟨e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩, em, pt, exists_unit_intertwiner_2, P', f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := height_bound_of_homogeneous_relations a2 D.mem P cm t p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul closed_pair_orbit_bound h_le_4518 exists_theta_ne_zero h_loc_18791 h_loc_8123 T1 adjoint_translation_formula
    ((Polynomial.natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd exists_theta_ne_zero q.2) q0).trans bracket_quadratic_form_le) β
  have h_loc_14588 : WeightedIrreducibilityBounds (F^[8] R) Θ := fun i j => e1 i j ▸ sβ j i
  have cont_diff_at_smul_fderiv_apply : ∀ v, (∀ ρ, valuation_tuple_equivalent (F^[10] R) (Θ *ᵥ S ρ v)) → valuation_tuple_equivalent (F^[11] R) v := fun v k =>
    paired_splitting_comparison (F := F) (M := fun ρ : InvariantTensorStabilizer => Θ.map ρ.symm) lin (b 10) ((Fintype.card_fin _).trans_le (h_ne_zero_678.trans (up g R 8 10)))
      (fun ρ => (h_loc_14588.map ρ.symm.toRingHom).mono (up g R 8 10))
      (fun ρ i => by rw [← symm_action_action ρ v, ← apply_mul_vec]; exact dependent_map ρ.symm.toRingHom (k ρ i))
      fun y k => e2 y fun ρ => by_contra fun d => stabilizer_map_ne_zero (σ := ρ.symm) d (by rw [apply_mul_vec, symm_action_action, k])
  have s1 : ∀ {k} (ρ : InvariantTensorStabilizer) (j : Fin k), S ρ (Pi.single j 1) = Pi.single j 1 := fun ρ j => local_parameter_one_1 j ▸ local_parameter_fixed ρ _
  have sum_imaginary_smul_eq := (Int.castRingHom ℂ).injective_int
  have h_mem_2181 : WeightedIrreducibilityBounds (F^[11] R) φ := fun i j => dependent_of_injective_map (Int.castRingHom ℂ) sum_imaginary_smul_eq (by
    have := cont_diff_at_smul_fderiv_apply (not_mem_of_residue_relations φ *ᵥ Pi.single j 1) (fun ρ => by rw [finite_prime_condition_of_max_valuation_diff, s1]; exact (h_loc_15131 _ (valuation_tuple_single s.1 j)).mono (up g R 5 10)) i
    rwa [mulVec_single_one] at this)
  have sι : ∀ x, valuation_tuple_equivalent R x → valuation_tuple_equivalent (G R) (ι x) := fun x v => (cont_diff_at_smul_fderiv_apply _ fun ρ => by
    rw [integral_polynomial_hypothesis_of_aux_conditions]
    split_ifs
    exacts [(h_loc_15131 _ fun i => dependent_map ρ.toRingHom (v i)).mono (up g R 5 10), fun _ => zero_is_dependent (blm_100 (b 10))]).mono (h.valuation_le_aeval_pow R 11)
  have sc : ∀ i k j, is_dependent_over_set (F^[11] R) (L.c i k j : ℂ) := fun i k j => by
    have := cont_diff_at_smul_fderiv_apply (B L (Pi.single i 1) (Pi.single j 1)) (fun ρ => by
      rw [spe_100, s1, s1, mulVec_single_one, mulVec_single_one]
      exact valuation_tuple_ad_mul_vec (F := F) g (s.mono (u 8)) (h_loc_14588 · i) (h_loc_14588 · j)) k
    simpa [bracket_eq_ad_mul_vec_1, ad, Pi.single_apply] using this
  refine ⟨⟨n, L, _, pt⟩, φ, height_growth_bounds_iff.2 ⟨EvenHeightInequalities.mono (h.valuation_le_aeval_pow R 11) ⟨b 11, h_ne_zero_678.trans (up g R 8 11), fun i k j => abs_le_of_dependence (dependent_of_injective_map (Int.castRingHom ℂ) sum_imaginary_smul_eq (sc i k j))⟩,
    (valuation_tuple_equivalent_mul_vec g (b 11) (c 11) (h_mem_2181.map (Int.castRingHom ℝ)) (auxiliary_polynomial_substitution_1.mono (u 11))).mono (h.valuation_le_aeval_pow R 12)⟩, h_mem_2181.mono (h.valuation_le_aeval_pow R 11), em, rfl,
    exists_unit_intertwiner_2.trans (Submodule.span_mono ?_), P', f1, f2, sf.mono (h.valuation_le_aeval_pow R 0), fun i => ?_⟩
  · exact fun _ ⟨ω, x, p, q⟩ => ⟨ω, p, x, q⟩
  rw [map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine]
  exact (sp.2 i).imp (sι _) (sι _)
end PolynomialMethods.prime_finset_condition_6.IntegralPolynomial_1
