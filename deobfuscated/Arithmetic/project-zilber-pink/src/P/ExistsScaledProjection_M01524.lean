import P.FieldRangeLeOfRatiosGenerate_M97992
import P.ExistsBoundedIntegralRealization_M31672

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.Q
open Matrix finite_scale_index.L finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators
open finite_scale_index.fib_100.int_102 (coordinate_map_mul_vec representation_ext)
open finite_scale_index.fib_100 (InvolutionPreservingRepresentation pairing_condition_of_abs_det_le map_ad_integral_lie_bracket conjugate_period_lattice_refl is_symm_congr conjugate_period_lattice_trans conjugate_period_lattice_mul conjugate_period_lattice_of_dvd_1 graded_matrix_ring local_matrix_mul_vec_mem generated_le_of_subset)
open finite_scale_index.integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv uniform_polynomial_criterion Gal_100 ContainsSpecialLinear_1 intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials arithmetic_function_family_of_intertwining filtered_action_condition admissible_real_coordinates GermExpressionBound)
variable {D : IsHypersurfacePresentation} {p d M N j n : ℕ} {v : PadicComplexValuation p} {V : ValuationSubring ℂ}
theorem exists_scaled_projection {ℱ : ℕ → ℕ} (f670928 : analytic_matrix_data.idempotent_component_hom) (e2 : analytic_matrix_data.analytic_continuity_condition_6) (tendsto_padic_of_pow_dvd_sub : fib_100.polynomial_approximation_condition) (en : PolynomialMethods.M.idempotent_component_hom ℱ) {D : IsHypersurfacePresentation} {R₀} (s₀ : PolynomialMethods.HeightGrowthBounds D R₀) : ∃ E, IsScaledOrthogonalProjection D E ∧ PolynomialMethods.M.subgroup_coefficient_ring (ℱ R₀) fun _ v => analytic_ideal_condition_1 v E := by
  obtain ⟨e, contract_wedge, al, cm, -⟩ := f670928 D
  obtain ⟨sq, complex_linear_part_basis, -⟩ := e2 D e contract_wedge
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have aeval_tower_eq_eval_map : ∀ y, r e *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff (e *ᵥ y) := fun y => funext fun i => (Complex.ofRealHom.map_mulVec e y i).symm
  replace complex_linear_part_basis : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := complex_linear_part_basis
  obtain ⟨k, a, Z, a1, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := (en D R₀ e s₀ contract_wedge).2
  replace determinant_product_equations_of_fintype : r e = ∑ i, a i • intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le (Z i)) := determinant_product_equations_of_fintype
  refine ⟨1 - r e, ⟨fun x => ?_, by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun d α h => ?_⟩,
    PolynomialMethods.M.eventually_ring_hom_mono_1 (PolynomialMethods.M.eventually_ring_hom_forall fun i => PolynomialMethods.M.eventually_mem_of_is_algebraic (a1 i)) fun p v _ h => ⟨sub_mem (one_mem _) (by
      rw [determinant_product_equations_of_fintype]; exact sum_mem fun i _ => mem_valuation_matrix_iff.2 fun s t => mul_mem (h i) (mem_valuation_matrix_iff.1 (matrix_mem_valuation_subring _) s t)), fun C σ y y' u j N m is_compatible_lie_extension c => ?_⟩⟩
  · rw [sub_mulVec, one_mulVec, sub_eq_self]
    refine ⟨fun h => eq_zero_of_ad_eq_zero D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
      rw [IsHypersurfacePresentation.complex_structure_intertwine, ← contract_wedge.1 y t, ← aeval_tower_eq_eval_map, ← (complex_linear_part_basis _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
    rw [← (complex_linear_part_basis x).2, ← mulVec_mulVec, show (Pi.single i 1 : complex_coordinate_condition D.n ℂ) = block_mem_lie_algebra_iff (Pi.single i 1) from
      funext fun s => by simp [block_mem_lie_algebra_iff, Pi.single_apply, apply_ite], aeval_tower_eq_eval_map, zero_mulVec]
    refine Submodule.span_induction (p := fun w _ => ad D.L ℂ x *ᵥ block_mem_lie_algebra_iff w = 0) (fun y t => by rw [ad_mul_vec_eq_neg_swap, neg_eq_zero]; exact h y t)
      (by rw [show block_mem_lie_algebra_iff 0 = 0 from funext fun _ => Complex.ofReal_zero, mulVec_zero]) (fun w w' _ _ a b => by
        rw [show block_mem_lie_algebra_iff (w + w') = block_mem_lie_algebra_iff w + block_mem_lie_algebra_iff w' from funext fun _ => Complex.ofReal_add _ _, mulVec_add, a, b, add_zero]) (fun c w _ a => by
        rw [show block_mem_lie_algebra_iff (c • w) = (c : ℂ) • block_mem_lie_algebra_iff w from funext fun _ => Complex.ofReal_mul _ _, mulVec_smul, a, smul_zero]) (contract_wedge.2 _).1
  · obtain ⟨β, -, -, b⟩ := exists_inverse_pullback h
    have := congrArg r (cm (exists_positive_trace_ratio α) ⟨⟨isUnit_det_of_right_inverse ((matrix_transform_mul_1 α β).symm.trans (by rw [b]; exact trace_ratio_one)),
      map_ad_intertwining (Rat.castHom ℝ) h.2.1.1⟩, h.2.1.2⟩)
    rw [map_mul, map_mul, show r (exists_positive_trace_ratio α) = intermediate_field_of_polynomial_hypotheses α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this
    rw [mul_sub, sub_mul, this, mul_one, one_mul]
  · rw [mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_left, determinant_product_equations_of_fintype, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_induction _ (auxiliary_matrix_minor v j) (fun _ _ => auxiliary_matrix_minor.add) auxiliary_minor_zero fun i _ => ((character_difference_bound (conjugate_period_lattice_of_dvd_1 c (is_symm_congr
      (tendsto_padic_of_pow_dvd_sub D C σ y y' u m _ (map_zeta_ratio_inv_action i) N is_compatible_lie_extension)))).matrix_evaluations_eq_on_domain (B := a i • 1) (mem_valuation_matrix_iff.2 fun s t => mul_mem (h i) (mem_valuation_matrix_iff.1 (one_mem _) s t))).reindex_bounded_family ?_
    rw [coordinate_map_mul_vec, coordinate_map_mul_vec, matrix_lift_mul_2, matrix_lift_mul_2, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, one_mul, smul_sub]
end finite_scale_index.ValuationLinearAlgebra.Q
namespace finite_scale_index.ValuationLinearAlgebra.Q
open Matrix finite_scale_index.L finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.IntegralValuations
open finite_scale_index.ValuationLinearAlgebra.P hiding arithmetic_function_family_of_intertwining
open finite_scale_index.fib_100.int_102 (coordinate_map_mul_vec representation_ext)
open finite_scale_index.fib_100 (InvolutionPreservingRepresentation pairing_condition_of_abs_det_le map_ad_integral_lie_bracket conjugate_period_lattice_refl is_symm_congr conjugate_period_lattice_trans conjugate_period_lattice_mul conjugate_period_lattice_of_dvd_1 graded_matrix_ring local_matrix_mul_vec_mem generated_le_of_subset)
open finite_scale_index.integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv uniform_polynomial_criterion Gal_100 ContainsSpecialLinear_1 intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials arithmetic_function_family_of_intertwining filtered_action_condition admissible_real_coordinates GermExpressionBound)
variable {D : IsHypersurfacePresentation} {p d M N j e : ℕ} {v : PadicComplexValuation p} {V : ValuationSubring ℂ} {C : D.LevelIndexedCoordinateFamily} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {g g' : T.G}
  {γ γ' : matrix_transformation_group D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → transform_compatible D.n ℤ} {E : transform_compatible D.n ℂ} {c y y' : complex_coordinate_condition D.n ℝ} {𝔱 : RootCorootAxioms D.n}
theorem valuation_condition_of_germ {S R} (z₀ : PolynomialMethods.M.Z S R o C 3 m) (σ : ℂ ≃+* ℂ) (f : ∀ a ∈ PolynomialMethods.M.exists_germ_in_orbit R, σ a = a) (x' : T.X) (k : m.cartier_image_condition (PolynomialMethods.M.exists_germ_in_orbit R) x') : differential_realization_compatibility C o m x' σ :=
  ⟨fun i => f _ (k i), fun y y' u n => by
    simpa only [AdmissibleSubobjectAction, trace_one_ne_zero_of_finite_extension, Matrix.one_mul, Matrix.mul_one] using z₀.compatible_correspondences_of_level σ y y' u f n (C.wf _ _ _ _ n).2.2.1⟩
theorem bounded_ratio_specialization {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (inj : ratio_data_of_finite_fiber_images) (list_condition_of_valuation : bounded_tower_monodromy_comparison) (bounded_relation_complexity_of_section_coordinate : differential_height_family_condition) (t1 : orbit_data_product_and_uniqueness) (integer_ring_criterion_of_saturation : PolynomialMethods.M.exists_small_kernel_vector_3 ℱ S) (tor : PolynomialMethods.M.rational_box_arithmetic_condition ℱ) (eta_100 : PolynomialMethods.M.kernel_vector_polynomial_valuation_condition ℱ S) {ρ : ArithmeticProjectorData D 𝔱} {R}
    (derivation_residue_set : PolynomialMethods.M.RationalSymplecticTransport ρ R) (z₀ : PolynomialMethods.M.Z S R o C 3 m) : ∃ x, o.pr x = D.y₀ ∧ PolynomialMethods.M.sequence_index_bound m (ℱ R) x ∧ (PolynomialMethods.M.subgroup_coefficient_ring (ℱ R) fun p v => PairedRepresentationBounds m v.V p ∧ m.theta_family_condition v.V ∧ m.WittCoordinateLift v.V x) ∧
      PolynomialMethods.M.AnalyticParametrization (ℱ (ℱ (ℱ R))) fun p v => ∃ δ, SelfAdjointLieProjection v D.y₀ 𝔱 (o.mat δ) ∧ (∀ (t : ℂˣ) I τ, valuation_relation_condition m v.V (t • x) I τ → m.cartier_image_condition Alg_100 (t • x) →
        ∃ s Φ, monodromy_comparison_condition m v.V p s δ Φ (t • x) I τ) ∧ ∀ (N : ℕ) j A, N.Coprime p → lie_word_compatibility v o (3 * N) j A → Ari_100 m A → m.SplitInvariantFrame v.V A := by
  have one := derivation_residue_set.1
  have := pol_113.exi_103 z₀.sd.1
  obtain ⟨d, x, _, d0, base_bound_of_witness, xs, h⟩ := integer_ring_criterion_of_saturation D 𝔱 ρ C 3 T o m R derivation_residue_set z₀
  have r' := xs.exists_intermediate_field_with_indep_generators
  refine ⟨x, base_bound_of_witness, xs, PolynomialMethods.M.eventually_ring_hom_mono_1 (PolynomialMethods.M.eventually_ring_hom_of_prime_condition h) fun _ _ _ a => ⟨a.1, a.2.1, a.2.2.1⟩, PolynomialMethods.M.holds_after_finite_extension_mono (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.weight_splitting_after_extension (ℱ R))
    (tor D _ 𝔱 (3 * d) (ℱ (ℱ R)) (derivation_residue_set.definable_vector_combination z₀.sd).up (by positivity) (pol_113.mul _))) (PolynomialMethods.M.analytic_parametrization_of_finite_data (PolynomialMethods.M.valuation_condition_and (PolynomialMethods.M.valuation_condition_and (PolynomialMethods.M.eventually_ring_hom_of_prime_condition h) PolynomialMethods.M.coefficient_ring_away_from_three)
      ((eta_100 D C 3 T o m R z₀).2.2 _ 𝔱 (derivation_residue_set.definable_vector_combination z₀.sd))))) ?_⟩
  rintro p v hp ⟨⟨sp, tr⟩, ⟨⟨G, -, pt, -, h⟩, projection_eq_of_bracket_eq_zero⟩, eta_100⟩
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (scaled_denominators_of_eigenbasis ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r, R⟩ := exists_reduction_compatible_field G
  obtain ⟨s, Φ, φ, f1, f2⟩ := h sp v.lt κ r δ R h'
  have b := list_condition_of_valuation T m m v.V p κ κ r r G G R R x s δ Φ φ f1 f2
  have k : ∀ L : List (Fin T.n), let a := (L.map fun j => ρ.e (ρ.J (j.cast o.can.2), 1)).sum
      (a ∈ exists_uniform_bound_of_small_sq_integral 𝔱 ∧ ∀ i, ∃ l : ℤ, ad D.L ℂ a *ᵥ ρ.e i = (l : ℂ) • ρ.e i) ∧ Gal_100 v 𝔱 3 a (o.mat (L.map δ).prod) := fun L => by
    induction L with
    | nil => exact ⟨⟨zero_mem _, fun i => ⟨0, by simp [ad_zero_2]⟩⟩, by
        rw [List.map_nil, List.map_nil, List.prod_nil, map_one, List.sum_nil]
        refine ⟨⟨0, by simpa using orbit_approximation_even_scale D⟩, fun a _ => one_mulVec a, valuation_transfer_equiv_refl, fun y k l frame_residual a b => ?_⟩
        rw [ad_zero_2, zero_mulVec, eq_comm, smul_eq_zero_iff_left frame_residual, Int.cast_eq_zero] at a
        rw [transform_single_one, one_mulVec] at b
        rw [a, ← smul_left_injective ℂ frame_residual ((one_smul ℂ y).trans b), map_one, zpow_zero]⟩
    | cons j L k =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, map_mul]
      exact ⟨⟨add_mem (ρ.tor _) k.1.1, fun i => let ⟨l, a⟩ := w (ρ.J (j.cast o.can.2)) i; let ⟨l', b⟩ := k.1.2 i
        ⟨l + l', by rw [ad_add_3, add_mulVec, a, b, Int.cast_add, add_smul]⟩⟩, ((t1 D _ 𝔱 one.1).2 p v 3 _ _ _ _ hp projection_eq_of_bracket_eq_zero
          (scaled_denominators_of_eigenbasis ρ.e (ρ.tor _) (w _)) (scaled_denominators_of_eigenbasis ρ.e k.1.1 k.1.2) (galois_orbit_change_level (Dvd.intro _ rfl) (h' j)) k.2).1⟩
  have ty : SelfAdjointLieProjection v D.y₀ 𝔱 (o.mat (List.ofFn δ).prod) := by
    have := (k (List.finRange _)).2
    rwa [← Fin.sum_univ_def, ← List.ofFn_eq_map, show ∑ i : Fin T.n, ρ.e (ρ.J (i.cast o.can.2), 1) = Complex.I • block_mem_lie_algebra_iff D.y₀ from
      ((finCongr o.can.2).sum_comp fun j => ρ.e (ρ.J j, 1)).trans ρ.finite_criterion_of_specialization.symm] at this
  refine ⟨_, ty, b, fun N j A c l L => ?_⟩
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 ((one_smul ℂˣ x).symm ▸ pt : m.WittCoordinateLift v.V ((1 : ℂˣ) • x))
  obtain ⟨s', Φ', B⟩ := b 1 I τ t ((one_smul ℂˣ x).symm ▸ r')
  exact bounded_relation_complexity_of_section_coordinate T m v.V p G _ _ _ _ _ _ A B L (eta_100 N j A _ c l ty)
theorem graded_matrix_bound_of_finite_families {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (f670928 : analytic_matrix_data.idempotent_component_hom) (e2 : analytic_matrix_data.analytic_continuity_condition_6) (tendsto_padic_of_pow_dvd_sub : fib_100.polynomial_approximation_condition) (inertia_action_of_finite_order : admissible_weight.valuative_polynomial_condition) (inj : ratio_data_of_finite_fiber_images) (list_condition_of_valuation : bounded_tower_monodromy_comparison) (bounded_relation_complexity_of_section_coordinate : differential_height_family_condition) (prime_valuation_of_theta_relations : even_theta_relations_condition) (t1 : orbit_data_product_and_uniqueness)
    (matrix_entry_criterion : polynomial_valuation_condition_14) (en : PolynomialMethods.M.idempotent_component_hom ℱ) (differential_system_pairing : PolynomialMethods.M.analytic_integrality_condition ℱ S) (roots : PolynomialMethods.M.analytic_regularity_1 ℱ) (integer_ring_criterion_of_saturation : PolynomialMethods.M.exists_small_kernel_vector_3 ℱ S) (tor : PolynomialMethods.M.rational_box_arithmetic_condition ℱ) (local_height_condition_holds_1 : PolynomialMethods.M.parametrization_local_height_condition ℱ) (eta_100 : PolynomialMethods.M.kernel_vector_polynomial_valuation_condition ℱ S)
    (polynomial_valuation_reduction_2 : PolynomialMethods.M.valuative_polynomial_bound_1 ℱ S) (cn : PolynomialMethods.M.polynomial_valuation_condition_14 ℱ) : PolynomialMethods.M.valuation_extension_condition_129 (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) S := by
  intro D C 𝔱 R one e₀ exists_common_pullback_ring
  have := pol_113.exi_103 exists_common_pullback_ring.1.1
  have := exists_common_pullback_ring.1.2.1.1
  obtain ⟨ρ, derivation_residue_set⟩ := roots D 𝔱 R one exists_common_pullback_ring
  obtain ⟨T, o, m, z₀⟩ := differential_system_pairing.exists_ring_maps_with_nilpotent_images e₀ exists_common_pullback_ring.1 PolynomialMethods.M.arithmetic_family_of_base
  have is := z₀.is
  obtain ⟨x, base_bound_of_witness, xs, h1, h2⟩ := bounded_ratio_specialization pol_113 inj list_condition_of_valuation bounded_relation_complexity_of_section_coordinate t1 integer_ring_criterion_of_saturation tor eta_100 derivation_residue_set z₀
  have r := xs.exists_intermediate_field_with_indep_generators
  have h_loc_15430 : m.cartier_image_condition (PolynomialMethods.M.exists_germ_in_orbit (ℱ (ℱ R))) x := xs.analytic_growth_bound_of_local_estimates
  have fx := valuation_condition_of_germ (R := (ℱ (ℱ R))) z₀.up
  obtain ⟨E, P, h3⟩ := exists_scaled_projection f670928 e2 tendsto_padic_of_pow_dvd_sub en exists_common_pullback_ring.1
  have h := PolynomialMethods.M.valuation_condition_and (PolynomialMethods.M.valuation_condition_and (PolynomialMethods.M.valuation_condition_and h1 h3) (PolynomialMethods.M.valuation_condition_and (local_height_condition_holds_1.projection_sum_smul_eq_self (ℱ (ℱ R))) PolynomialMethods.M.coefficient_ring_away_from_three)) (PolynomialMethods.M.valuation_condition_and (eta_100 D C 3 T o m _ z₀).2.1 (polynomial_valuation_reduction_2 D C 3 T o m _ z₀))
  choose N₀ is_compatible_lie_extension cm using fun g : T.G => matrix_entry_criterion D 3 _ three_pos dvd_rfl (reindex_sigma_of_admissible m m g).factorial_pos one.2.1
  obtain ⟨N₁, _, exists_symplectic_action_with_shift, c1⟩ := cn D 3 R exists_common_pullback_ring.1 PolynomialMethods.M.arithmetic_family_of_base one.2.1
  have ist_101 : (reindex_sigma_of_admissible m m 1).factorial = 1 := by
    rw [reindex_sigma_of_admissible, map_one, show m.Γ.comap (1 : MulAut T.G).toMonoidHom = m.Γ from rfl, Subgroup.relIndex_self]; rfl
  rw [← base_bound_of_witness] at h2 ⊢
  refine ⟨PolynomialMethods.M.eventually_ring_hom_mono_1 (PolynomialMethods.M.valuation_condition_and h (PolynomialMethods.M.eventually_ring_hom_of_prime_condition (PolynomialMethods.M.eventually_mem_of_pos pol_113 (ℱ R) D.n exists_symplectic_action_with_shift))) ?_, PolynomialMethods.M.holds_after_finite_extension_mono (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_of_finite_data h) (PolynomialMethods.M.analytic_parametrization_and h2 (PolynomialMethods.M.weight_splitting_after_extension (ℱ (ℱ R))))) ?_⟩
  · rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, projection_eq_of_bracket_eq_zero⟩, eta_100, mk⟩, al⟩ M a σ u F n
    obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
    obtain ⟨u', wf, -⟩ := (local_matrix_mul_vec_mem D (graded_matrix_ring C) σ _ _ u n).1
    obtain ⟨A, l, L, reindex_sigma_of_admissible, -⟩ := eta_100 _ 0 (coprime_of_mem_filtered_action hp (dependent_mul a al))
    have := (c1 p v 0 _ 0 _ u u' hp (by simp) (by simpa using orbit_approximation_even_scale D) (by rw [map_one]; exact valuation_transfer_equiv_refl) projection_eq_of_bracket_eq_zero wf (tendsto_padic_of_pow_dvd_sub D C σ _ _ u n)).1 M a.1
      (ist_101.subst (motive := fun e => RationalAndLocalMatrixData v 3 e (M * N₁) 0 (o.mat 1) u) <| level_monodromy_comparison P i prime_valuation_of_theta_relations is G cp mk (monodromy_comparison_identity inj G t r) (by simpa using F) (fx σ (f σ (.inl F)) x h_loc_15430) n (coprime_of_mem_filtered_action hp (dependent_mul a al)) l L
        (inertia_action_of_finite_order T m v.V p G A L (reindex_sigma_of_admissible rfl (dependent_mul a al))))
    exact ⟨by simpa using this, det_bound_one (n := D.n) ▸ uniform_polynomial_criterion_zero P i⟩
  rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, projection_eq_of_bracket_eq_zero⟩, eta_100, mk⟩, ⟨δ, ty, b, exists_unique_adic_variable_lift⟩, sp⟩ M j a
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
  have key : ∀ e s g Φ k, monodromy_comparison_condition m v.V (p ^ e) s g Φ x I τ → WeightedPullbackData D D (p ^ k) (o.mat g) → Eqv p 3 (o.mat g) 1 →
      (∀ σ, section_coordinate_condition v.V (p ^ e) σ → ∀ a ∈ PolynomialMethods.M.exists_germ_in_orbit (ℱ (ℱ R)), σ a = a) → admissible_parameter_pair v C (o.pr x) (p ^ e) (o.mat g) M j := fun e s g Φ k B hk ev f σ u F n => by
    obtain ⟨u', wf, -⟩ := (local_matrix_mul_vec_mem D (graded_matrix_ring C) σ _ _ u n).1
    obtain ⟨w, N₁, n1, power_growth_estimate_of_le_pow⟩ := Nat.exists_eq_pow_mul_and_not_dvd (is_compatible_lie_extension g).ne' p hp.ne_one
    have c : ∀ (N : ℕ) j, N.Coprime p → RationalAndLocalMatrixData v 3 (reindex_sigma_of_admissible m m g).factorial N j (o.mat g) u := fun N j c =>
      let ⟨A, l, L, _⟩ := eta_100 N j c; level_monodromy_comparison P i prime_valuation_of_theta_relations is G cp mk B F (fx σ (f σ F) x h_loc_15430) n c l L (exists_unique_adic_variable_lift N j A c l L)
    have := cm g p v w N₁ k _ u u' hp power_growth_estimate_of_le_pow hk ev projection_eq_of_bracket_eq_zero wf (tendsto_padic_of_pow_dvd_sub D C σ _ _ u n)
    exact (uniform_polynomial_criteria P i hp (pos_of_coprime_prime hp a) (cyclotomic_exponents_compatible n)).2 ⟨this.1 M (pos_of_coprime_prime hp a) (c _ 0 (a.mul_left ((hp.coprime_iff_not_dvd.2 n1).symm))),
      this.2 (fun j => c 1 j (Nat.coprime_one_left p)) j⟩
  have com_109 := key 0 _ _ _ 0 (monodromy_comparison_identity inj G t r) (by simpa using orbit_approximation_even_scale D) (by rw [map_one]; exact valuation_transfer_equiv_refl) fun σ F =>
    f σ (.inl (by simpa using F))
  refine ⟨by simpa using com_109, fun δ' ty' => ?_⟩
  have cc := t1 D _ 𝔱 (base_bound_of_witness ▸ one.1 : ContainsSpecialLinear_1 D (o.pr x) 𝔱)
  obtain rfl := (cc.2 p v 3 _ _ _ _ hp projection_eq_of_bracket_eq_zero cc.1 cc.1 ty ty').2 dvd_rfl rfl
  obtain ⟨s, Φ, B⟩ := b 1 I τ (by rwa [one_smul]) (by rwa [one_smul])
  simpa using key 1 s δ Φ _ (by simpa using B) ty.1.choose_spec ty.2.2.1 fun σ F => f σ (.inr ⟨sp, by simpa using F⟩)
end finite_scale_index.ValuationLinearAlgebra.Q
namespace finite_scale_index.ValuationLinearAlgebra.Q
open Matrix finite_scale_index.L finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.IntegralValuations
open finite_scale_index.ValuationLinearAlgebra.P hiding arithmetic_function_family_of_intertwining
open finite_scale_index.fib_100.int_102 (coordinate_map_mul_vec representation_ext)
open finite_scale_index.fib_100 (InvolutionPreservingRepresentation pairing_condition_of_abs_det_le map_ad_integral_lie_bracket conjugate_period_lattice_refl is_symm_congr conjugate_period_lattice_trans conjugate_period_lattice_mul conjugate_period_lattice_of_dvd_1 graded_matrix_ring local_matrix_mul_vec_mem generated_le_of_subset)
open finite_scale_index.integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv uniform_polynomial_criterion Gal_100 ContainsSpecialLinear_1 intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials arithmetic_function_family_of_intertwining filtered_action_condition admissible_real_coordinates GermExpressionBound)
variable {D : IsHypersurfacePresentation} {p d M N j e : ℕ} {v : PadicComplexValuation p} {V : ValuationSubring ℂ} {C : D.LevelIndexedCoordinateFamily} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {g g' : T.G}
  {γ γ' : matrix_transformation_group D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → transform_compatible D.n ℤ} {E : transform_compatible D.n ℂ} {c y y' : complex_coordinate_condition D.n ℝ} {𝔱 : RootCorootAxioms D.n}
open finite_scale_index.integral_matrix_polynomial_bound (ScaledLaurentMonomialData mem_and_fixed_by_compatible_automorphisms SublatticeShiftAndTailConditions graded_family_bound_2)
theorem theta_relation_of_growth_condition {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (f670928 : analytic_matrix_data.idempotent_component_hom) (e2 : analytic_matrix_data.analytic_continuity_condition_6) (tendsto_padic_of_pow_dvd_sub : fib_100.polynomial_approximation_condition) (en : PolynomialMethods.M.idempotent_component_hom ℱ) (definable_vector_combination : PolynomialMethods.M.unit_valuation_locus_realization ℱ S) (eta_100 : PolynomialMethods.M.kernel_vector_polynomial_valuation_condition ℱ S) (mk : PolynomialMethods.M.valuative_polynomial_bound_1 ℱ S) {R}
    (z₀ : PolynomialMethods.M.Z S R o C 3 m) : ∃ E, PolynomialMethods.M.subgroup_coefficient_ring (ℱ R) fun _ v => IntegralMatrixHypotheses C o m E v := by
  obtain ⟨-, -, is, _, _⟩ := z₀.padic_complex_valuation_partial_deriv
  have := pol_113.exi_103 z₀.sd.1
  obtain ⟨E, P, h⟩ := exists_scaled_projection f670928 e2 tendsto_padic_of_pow_dvd_sub en z₀.sd
  exact ⟨E, PolynomialMethods.M.eventually_ring_hom_mono_1 (PolynomialMethods.M.valuation_condition_and (PolynomialMethods.M.valuation_condition_and (PolynomialMethods.M.valuation_condition_and h (PolynomialMethods.M.eventually_ring_hom_of_prime_condition (PolynomialMethods.M.eventually_mem_of_pos pol_113 R D.n three_pos))) (definable_vector_combination D C 3 T o m R z₀).2)
    (PolynomialMethods.M.valuation_condition_and (eta_100 D C 3 T o m R z₀).2.1 (mk D C 3 T o m R z₀))) fun _ _ _ ⟨⟨⟨a, b⟩, c⟩, d, e⟩ =>
      ⟨is, P, a, c.1, b, e, fun N j A r s t => (c.2.2.2.2 N j A r s t).imp_right And.left, c.2.1, d⟩⟩
theorem theta_sequence_compatibility {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (coordinate_bound_of_growth : PolynomialMethods.M.parametrization_local_height_condition ℱ) (trace_mul_nilpotent_eq_zero : PolynomialMethods.M.parametrization_local_field_condition ℱ S) {R} (z₀ : PolynomialMethods.M.Z S R o C 3 m) (xs : PolynomialMethods.M.sequence_index_bound m R x) (cm : D.complex_matrix_function_condition (o.pr x))
    (cs : PolynomialMethods.dependent_automorphy_entries ℝ R (o.pr x)) : (PolynomialMethods.M.subgroup_coefficient_ring (ℱ (ℱ R)) fun _ v => ∀ σ, section_coordinate_condition v.V 1 σ → specialization_compatibility C o m x σ) ∧ PolynomialMethods.M.AnalyticParametrization (ℱ (ℱ R)) fun p v => ∀ σ, section_coordinate_condition v.V p σ → specialization_compatibility C o m x σ := by
  have := pol_113.exi_103 z₀.sd.1
  have h_loc_15430 : m.cartier_image_condition (PolynomialMethods.M.exists_germ_in_orbit (ℱ R)) x := xs.analytic_growth_bound_of_local_estimates
  have k : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ PolynomialMethods.M.exists_germ_in_orbit (ℱ R), σ a = a) → specialization_compatibility C o m x σ := fun σ f => by
    have a := trace_mul_nilpotent_eq_zero.at z₀.eq z₀.sd z₀.arithmetic_function_family_of_intertwining cm cs σ f
    have b := valuation_condition_of_germ z₀.up σ f
    refine ⟨a.1, a.2.1, b x h_loc_15430, fun x' i q z => b x' fun l => ?_⟩
    obtain ⟨t, rfl⟩ := (o.im.2 _ _).1 q.symm
    have w := fun l => (m.map_zeta_ratio_inv_action l t x).trans (congrArg (· * _) (pow_one _))
    exact (w l).symm.subst (motive := (· ∈ PolynomialMethods.M.exists_germ_in_orbit (ℱ R))) (mul_mem (eq_inv_of_mul_eq_one_left ((w i).symm.trans z) ▸ inv_mem (h_loc_15430 i)) (h_loc_15430 l))
  exact ⟨PolynomialMethods.M.eventually_ring_hom_mono_1 (coordinate_bound_of_growth.projection_sum_smul_eq_self (ℱ R)) fun _ _ _ f σ F => k σ (f σ (.inl F)),
    PolynomialMethods.M.holds_after_finite_extension_mono (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_of_finite_data (coordinate_bound_of_growth.projection_sum_smul_eq_self (ℱ R))) (PolynomialMethods.M.weight_splitting_after_extension (ℱ R))) fun _ _ _ f σ F => k σ (f.1 σ (.inr ⟨f.2, F⟩))⟩
theorem graded_matrix_bound_of_valuations {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (f670928 : analytic_matrix_data.idempotent_component_hom) (e2 : analytic_matrix_data.analytic_continuity_condition_6) (tendsto_padic_of_pow_dvd_sub : fib_100.polynomial_approximation_condition) (inertia_action_of_finite_order : admissible_weight.valuative_polynomial_condition) (inj : ratio_data_of_finite_fiber_images) (structure_map_mem_centralizer : intermediate_field_valuation_condition_10) (generic_point_equations : intermediate_field_valuation_bounds) (exists_residue_matrix_witness : even_theta_relations_condition_2) (partial_derivative_relations : repeated_block_matrix) (en : PolynomialMethods.M.idempotent_component_hom ℱ)
    (al : PolynomialMethods.M.even_theta_integrality ℱ S) (differential_system_pairing : PolynomialMethods.M.analytic_integrality_condition ℱ S) (definable_vector_combination : PolynomialMethods.M.unit_valuation_locus_realization ℱ S) (coordinate_bound_of_growth : PolynomialMethods.M.parametrization_local_height_condition ℱ) (trace_mul_nilpotent_eq_zero : PolynomialMethods.M.parametrization_local_field_condition ℱ S) (eta_100 : PolynomialMethods.M.kernel_vector_polynomial_valuation_condition ℱ S) (mk : PolynomialMethods.M.valuative_polynomial_bound_1 ℱ S) (rec : PolynomialMethods.M.even_theta_relations_condition_1 ℱ S)
    (valuation_specialization_of_integral_generator : PolynomialMethods.M.mv_polynomial_valuation_criterion ℱ S) (exists_polynomial_split_frame : PolynomialMethods.M.polynomial_valuation_condition_13 ℱ S) : PolynomialMethods.M.valuation_comparison_condition_12 (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) S := by
  intro D c 𝔱 R exists_common_pullback_ring
  have := pol_113.exi_103 exists_common_pullback_ring.1.1
  have exi_138 := exists_common_pullback_ring.2.1
  obtain ⟨T, o, m, z₀⟩ := differential_system_pairing.exists_ring_maps_with_nilpotent_images rfl exists_common_pullback_ring.1 PolynomialMethods.M.arithmetic_family_of_base
  have is := z₀.is
  obtain ⟨x, rfl, xs⟩ := (definable_vector_combination D _ 3 T o m _ z₀).1 c (partial_derivative_relations D c 𝔱 exi_138).1 (PolynomialMethods.M.weight_condition_mono exists_common_pullback_ring.2.2.1)
  have r := xs.exists_intermediate_field_with_indep_generators
  obtain ⟨E, ev⟩ := theta_relation_of_growth_condition pol_113 f670928 e2 tendsto_padic_of_pow_dvd_sub en definable_vector_combination eta_100 mk z₀
  have h := PolynomialMethods.M.valuation_condition_and (PolynomialMethods.M.valuation_condition_and ev (PolynomialMethods.M.eventually_ring_hom_of_prime_condition xs.field_range_le_of_ratios_generate)) (theta_sequence_compatibility pol_113 coordinate_bound_of_growth trace_mul_nilpotent_eq_zero z₀.up xs (partial_derivative_relations D _ 𝔱 exi_138).1 (PolynomialMethods.M.weight_condition_mono exists_common_pullback_ring.2.2.1)).1
  obtain ⟨⟨r1, r2⟩, -⟩ := rec D (S.C D) _ 𝔱 R rfl exists_common_pullback_ring
  refine ⟨PolynomialMethods.M.eventually_ring_hom_mono_1 (PolynomialMethods.M.valuation_condition_and h r1) ?_, PolynomialMethods.M.holds_after_finite_extension_mono (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_and r2 (exists_polynomial_split_frame D _ 𝔱 3 T o m _ exists_common_pullback_ring.up z₀))
    (PolynomialMethods.M.analytic_parametrization_of_finite_data (PolynomialMethods.M.valuation_condition_and h (PolynomialMethods.M.valuation_condition_and (valuation_specialization_of_integral_generator D _ 3 T o m _ z₀) (PolynomialMethods.M.admissible_action al rfl exists_common_pullback_ring.1))))) ?_⟩
  · rintro p v hp ⟨⟨⟨ev, pt⟩, fx⟩, rc⟩ M a
    obtain ⟨A, l, L, reindex_sigma_of_admissible, -⟩ := ev.eta_100 M 0 (coprime_of_mem_filtered_action hp a)
    exact etale_generator_criterion inj structure_map_mem_centralizer generic_point_equations exists_residue_matrix_witness ev r pt fx (rc _ (dependent_mul ev.projection_eq_of_bracket_eq_zero a)) (coprime_of_mem_filtered_action hp a) l L (inertia_action_of_finite_order T m v.V p ev.G A L (reindex_sigma_of_admissible rfl a))
  rintro p v hp ⟨⟨rc, exists_unique_adic_variable_lift⟩, ⟨⟨ev, pt⟩, fx⟩, valuation_specialization_of_integral_generator, norm_sq_mul_pow_le_sum_of_squares⟩ M j k
  obtain ⟨A, l, L, -, le⟩ := ev.eta_100 M j k
  have extend_rational_matrix_algebra := ev.definable_vector_combination M j A k l (exists_unique_adic_variable_lift M j A k l)
  refine ⟨extend_rational_matrix_algebra.1, etale_generator_criterion inj structure_map_mem_centralizer generic_point_equations exists_residue_matrix_witness ev r pt fx (rc _ j ((coprime_of_mem_filtered_action hp ev.projection_eq_of_bracket_eq_zero).mul_left k)).1 k l L (exists_unique_adic_variable_lift M j A k l),
    fun d k' α y y' hk sp => ?_⟩
  obtain ⟨η, rfl⟩ := (o.inj.2 α).2 ⟨d, hk⟩
  obtain ⟨z, rfl⟩ := o.im.1.ge sp.choose_spec.1.1
  obtain ⟨z', rfl⟩ := o.im.1.ge sp.choose_spec.2.1.1
  have mul_106 := k.mul_left (k'.pow_left 2)
  obtain ⟨A', l', -⟩ := ev.eta_100 _ j mul_106
  obtain ⟨t, t', cg⟩ := ((ev.definable_vector_combination _ j A' mul_106 l' (exists_unique_adic_variable_lift _ j A' mul_106 l')).2 z z').1 (mul_assoc 3 M _ ▸ sp)
  have iso := (valuation_specialization_of_integral_generator norm_sq_mul_pow_le_sum_of_squares d k' (.inr fun N => exists_unique_adic_variable_lift N 0) η hk η (Subgroup.mem_zpowers η)).1
  rw [← o.eqv, ← o.eqv]
  refine (extend_rational_matrix_algebra.2 _ _).2 ⟨t, t', T.adjoint_commutator_estimate η t z ▸ T.adjoint_commutator_estimate η t' z' ▸ ⟨(iso.2 _).2 cg.1, (iso.2 _).2 cg.2.1, fun f h => ?_⟩⟩
  simpa only [eval_action, inv_inv] using cg.2.2 (T.ρ η⁻¹ f) (m.sum_smul_div_pow_mem.2 ⟨fun a q => by
    rw [← rho_mul_apply, show a * η⁻¹ = η⁻¹ * (η * a * η⁻¹) by group, rho_mul_apply,
      (m.sum_smul_div_pow_mem.1 h).1 (η * a * η⁻¹) (le d η A' k' hk ((mul_assoc 3 M _).symm ▸ l') q)],
    (m.sum_smul_div_pow_mem.1 ((iso.1 _).1 ((action_inv_apply η f).symm ▸ weighted_log_prime_bound bot_le h))).2⟩)
theorem block_matrix_idempotent_reduction {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (f670928 : analytic_matrix_data.idempotent_component_hom) (e2 : analytic_matrix_data.analytic_continuity_condition_6) (tendsto_padic_of_pow_dvd_sub : fib_100.polynomial_approximation_condition) (generic_point_equations : intermediate_field_valuation_bounds) (exists_residue_matrix_witness : even_theta_relations_condition_2) (partial_derivative_relations : repeated_block_matrix) (en : PolynomialMethods.M.idempotent_component_hom ℱ) (definable_vector_combination : PolynomialMethods.M.unit_valuation_locus_realization ℱ S) (coordinate_bound_of_growth : PolynomialMethods.M.parametrization_local_height_condition ℱ) (trace_mul_nilpotent_eq_zero : PolynomialMethods.M.parametrization_local_field_condition ℱ S)
    (eta_100 : PolynomialMethods.M.kernel_vector_polynomial_valuation_condition ℱ S) (mk : PolynomialMethods.M.valuative_polynomial_bound_1 ℱ S) (rec : PolynomialMethods.M.even_theta_relations_condition_1 ℱ S) (exists_polynomial_split_frame : PolynomialMethods.M.polynomial_valuation_condition_13 ℱ S) : PolynomialMethods.M.orbit_representative_with_local_condition (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) S := by
  rintro D c 𝔱 _ T o m R exists_common_pullback_ring z₀ rfl
  obtain ⟨M0, lie_word_functional_list, is, -⟩ := z₀.padic_complex_valuation_partial_deriv
  have := pol_113.exi_103 exists_common_pullback_ring.1.1
  have exi_138 := exists_common_pullback_ring.2.1
  obtain ⟨x₀, rfl, xs⟩ := (definable_vector_combination D _ 3 T o m R z₀).1 c (partial_derivative_relations D c 𝔱 exi_138).1 exists_common_pullback_ring.2.2.1
  have r := xs.exists_intermediate_field_with_indep_generators
  obtain ⟨E, ev⟩ := theta_relation_of_growth_condition pol_113 f670928 e2 tendsto_padic_of_pow_dvd_sub en definable_vector_combination eta_100 mk z₀
  refine PolynomialMethods.M.holds_after_finite_extension_mono (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_and (rec D (S.C D) _ 𝔱 R rfl exists_common_pullback_ring).1.2 (exists_polynomial_split_frame D _ 𝔱 3 T o m R exists_common_pullback_ring z₀))
    (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_of_finite_data ev) (theta_sequence_compatibility pol_113 coordinate_bound_of_growth trace_mul_nilpotent_eq_zero z₀.up xs (partial_derivative_relations D _ 𝔱 exi_138).1 (PolynomialMethods.M.weight_condition_mono exists_common_pullback_ring.2.2.1)).2)) ?_
  rintro p v hp ⟨⟨rc, exists_unique_adic_variable_lift⟩, ev, fx⟩ s δ Φ x I τ w y ty base_bound_of_witness map_zeta_ratio_inv_action B W pt h
  have op := (T.up _ m.op.1).2.1 _ (subspace_image_mem_open m.op.1 δ)
  obtain ⟨g, a, k⟩ := exists_translate_power_series_eval generic_point_equations ev.G W.1 op pt
  refine ⟨g, a, let ⟨η, b, on⟩ := k _ op; ⟨pt.smul a, fun f q l => by
    rw [← T.eval_smul_transform η, (m.sum_smul_div_pow_mem.1 q).1 η b, ← mul_smul]; exact on.2 f q l⟩, fun σ y' u F n M j c => ?_⟩
  obtain ⟨A, l, L, -⟩ := ev.eta_100 M j c
  obtain ⟨η, b, on⟩ := k _ ((T.up _ L.1).2.1 _ (subspace_image_mem_open L.1 δ))
  have le : A ⊓ exists_alg_equiv_of_fixed_values δ A ≤ m.Γ ⊓ exists_alg_equiv_of_fixed_values δ m.Γ := inf_le_inf L.2.1 (Subgroup.comap_mono L.2.1)
  obtain ⟨p1, ε, e1, e2, spe_100⟩ := h _ (mul_mem b.1 a) (unit_norm_and_coeff_le le on)
  obtain ⟨γ, d, d'⟩ := (mem_level_group_iff is).1 (mul_mem b.1 a)
  obtain ⟨γ', f, f'⟩ := (mem_level_group_iff is (g := δ * η * δ⁻¹)).1 b.2
  have F' : section_coordinate_condition v.V p σ := fun a h _ => F a h
  obtain ⟨β, q, sp, integral_projection_criterion⟩ := galois_level_compatibility_lift (e := 1) exists_residue_matrix_witness ev (by simpa using B) W (by simpa using F') ((fx σ F').2.2.2 x _ base_bound_of_witness map_zeta_ratio_inv_action) (base_bound_of_witness ▸ (fx σ F').2.1)
    (by simpa [base_bound_of_witness] using (rc _ j ((coprime_of_mem_filtered_action hp ev.projection_eq_of_bracket_eq_zero).mul_left c)).2 _ ty) c l L (exists_unique_adic_variable_lift M j A c l) le_rfl d (projection_smul_eq_arithmetic_action d' y) on p1
    ⟨ε, weighted_log_prime_bound le e1, e2, fun i => weighted_log_prime_bound le (spe_100 i)⟩ (fun f h => by simpa using F _ (eval_mem_of_generators_mem on.1.1 h)) n
  rw [show pairing_condition_of_abs_det_le β.1 * o.mat δ * pairing_condition_of_abs_det_le γ.1 = pairing_condition_of_abs_det_le (β * γ').1 * o.mat (δ * g) by
    rw [Units.val_mul, coordinate_map_mul_vec, ← d', ← f', mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group] at sp integral_projection_criterion
  exact ⟨_, mul_mem q f, by rwa [← matrix_action_eq_arithmetic_action, ← action_iff_mul_action], (uniform_polynomial_criteria ev.P ev.i hp (Nat.mul_pos three_pos (pos_of_coprime_prime hp c)) (cyclotomic_exponents_compatible n)).1 integral_projection_criterion⟩
end finite_scale_index.ValuationLinearAlgebra.Q
namespace finite_scale_index.ValuationLinearAlgebra.Q
open Matrix finite_scale_index.L finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.IntegralValuations
open finite_scale_index.ValuationLinearAlgebra.P hiding arithmetic_function_family_of_intertwining
open finite_scale_index.fib_100.int_102 (coordinate_map_mul_vec representation_ext)
open finite_scale_index.fib_100 (InvolutionPreservingRepresentation pairing_condition_of_abs_det_le map_ad_integral_lie_bracket conjugate_period_lattice_refl is_symm_congr conjugate_period_lattice_trans conjugate_period_lattice_mul conjugate_period_lattice_of_dvd_1 graded_matrix_ring local_matrix_mul_vec_mem generated_le_of_subset)
open finite_scale_index.integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv uniform_polynomial_criterion Gal_100 ContainsSpecialLinear_1 intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials arithmetic_function_family_of_intertwining filtered_action_condition admissible_real_coordinates GermExpressionBound)
variable {D : IsHypersurfacePresentation} {p d M N j e : ℕ} {v : PadicComplexValuation p} {V : ValuationSubring ℂ} {C : D.LevelIndexedCoordinateFamily} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {g g' : T.G}
  {γ γ' : matrix_transformation_group D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → transform_compatible D.n ℤ} {E : transform_compatible D.n ℂ} {c y y' : complex_coordinate_condition D.n ℝ} {𝔱 : RootCorootAxioms D.n}
theorem block_matrix_prime_reduction {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (f670928 : analytic_matrix_data.idempotent_component_hom) (e2 : analytic_matrix_data.analytic_continuity_condition_6) (tendsto_padic_of_pow_dvd_sub : fib_100.polynomial_approximation_condition) (inj : ratio_data_of_finite_fiber_images) (structure_map_mem_centralizer : intermediate_field_valuation_condition_10) (partial_derivative_relations : repeated_block_matrix) (t1 : orbit_data_product_and_uniqueness) (en : PolynomialMethods.M.idempotent_component_hom ℱ) (differential_system_pairing : PolynomialMethods.M.analytic_integrality_condition ℱ S)
    (tor : PolynomialMethods.M.rational_box_arithmetic_condition ℱ) (valuation_polynomial_of_extension : PolynomialMethods.M.valuation_polynomial_of_uniformization ℱ S) (definable_vector_combination : PolynomialMethods.M.unit_valuation_locus_realization ℱ S) (coordinate_bound_of_growth : PolynomialMethods.M.parametrization_local_height_condition ℱ) (trace_mul_nilpotent_eq_zero : PolynomialMethods.M.parametrization_local_field_condition ℱ S) (rec : PolynomialMethods.M.even_theta_relations_condition_1 ℱ S) (h_arg_10409 : PolynomialMethods.M.local_polynomial_valuation_condition ℱ S) (matrix_condition_of_eq_one : PolynomialMethods.M.analytic_continuity_criterion ℱ S)
    (h_arg_11451 : PolynomialMethods.M.valuation_comparison_condition_12 ℱ S) (h_arg_2088 : PolynomialMethods.M.orbit_representative_with_local_condition ℱ S) : PolynomialMethods.M.filtered_action_and_adjoint_reduction (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) S := by
  intro D c 𝔱 R exists_common_pullback_ring m₀ m0' scaled_det_eq_of_mem_span
  have := pol_113.exi_103 exists_common_pullback_ring.1.1
  have exi_138 := exists_common_pullback_ring.2.1
  obtain ⟨T, o, m, z₀⟩ := differential_system_pairing.exists_ring_maps_with_nilpotent_images rfl exists_common_pullback_ring.1 PolynomialMethods.M.arithmetic_family_of_base
  have is := z₀.is
  obtain ⟨evr_100, blm_100⟩ := definable_vector_combination D _ 3 T o m _ z₀
  obtain ⟨x, rfl, xs⟩ := evr_100 c (partial_derivative_relations D c 𝔱 exi_138).1 (PolynomialMethods.M.weight_condition_mono exists_common_pullback_ring.2.2.1)
  have r := xs.exists_intermediate_field_with_indep_generators
  obtain ⟨E, P, complex_coordinate_components⟩ := exists_scaled_projection f670928 e2 tendsto_padic_of_pow_dvd_sub en exists_common_pullback_ring.1
  obtain ⟨f1, f2⟩ := theta_sequence_compatibility pol_113 coordinate_bound_of_growth trace_mul_nilpotent_eq_zero z₀.up xs (partial_derivative_relations D _ 𝔱 exi_138).1 (PolynomialMethods.M.weight_condition_mono exists_common_pullback_ring.2.2.1)
  have rc := rec D (S.C D) _ 𝔱 R rfl exists_common_pullback_ring
  refine ⟨PolynomialMethods.M.aeval_mul_vec_transform (h_arg_11451 D _ 𝔱 R exists_common_pullback_ring).1, PolynomialMethods.M.analytic_parametrization_mono (PolynomialMethods.M.analytic_parametrization_and (matrix_condition_of_eq_one D _ 𝔱 R exists_common_pullback_ring m₀ m0' scaled_det_eq_of_mem_span) (h_arg_10409 D _ 𝔱 3 T o m _ exists_common_pullback_ring.up z₀)) fun l _ lp _ ⟨d1, d2⟩ => ?_⟩
  have := pol_113.exi_103 (show 65536 ≤ l by omega)
  refine PolynomialMethods.M.holds_after_finite_extension_mono (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_and d1 (tor D _ 𝔱 (3 * m₀) (ℱ R) exists_common_pullback_ring.up
      (by positivity) (pol_113.mul _))) (PolynomialMethods.M.analytic_parametrization_and (h_arg_11451 D _ 𝔱 R exists_common_pullback_ring).2 (h_arg_2088 D _ 𝔱 3 T o m _ exists_common_pullback_ring.up z₀ rfl)))
      (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_and rc.1.2 rc.2) (PolynomialMethods.M.analytic_parametrization_and f2 (valuation_polynomial_of_extension D _ 3 T o m (ℱ l) z₀.up _ 𝔱 l exists_common_pullback_ring.up rc.up lp (by omega) d2))))
      (PolynomialMethods.M.analytic_parametrization_of_finite_data (PolynomialMethods.M.valuation_condition_and (PolynomialMethods.M.valuation_condition_and (PolynomialMethods.M.valuation_condition_and blm_100 complex_coordinate_components) (PolynomialMethods.M.coprime_subgroup_coefficient_ring three_pos)) (PolynomialMethods.M.valuation_condition_and f1 (PolynomialMethods.M.eventually_ring_hom_of_prime_condition xs.field_range_le_of_ratios_generate))))) ?_
  rintro p v hp ⟨⟨⟨⟨exi_145, tr⟩, exists_ring_maps_with_nilpotent_images, fr⟩, ⟨rc, local_congruence_of_intertwining⟩, f2, eval_eq_zero_of_aeval_eq_zero_of_indep⟩, ⟨⟨⟨G, compatible_lift_of_unit_eval, -, def_100, -⟩, i⟩, projection_eq_of_bracket_eq_zero⟩, f1, pt⟩
  obtain ⟨δ', ty⟩ := tr _ (t1 D _ 𝔱 exi_138).1
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 ⟨_, ty.1.choose_spec⟩
  have ty' : SelfAdjointLieProjection v (o.pr x) 𝔱 (o.mat δ) := galois_orbit_change_level (Dvd.intro _ rfl) ty
  obtain ⟨I, τ₀, c₀⟩ := (inj T m v.V p G _).1 pt
  have map_zeta_ratio_inv_action := (evaluation_valuation_eq_one G c₀).2
  have z0 : T.ev x (m.z (I 0)) ≠ 0 := fun z => by simp [z] at map_zeta_ratio_inv_action
  have q : ∀ l, T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z l) = (T.ev x (m.z (I 0)))⁻¹ * T.ev x (m.z l) := fun l => (m.map_zeta_ratio_inv_action l _ x).trans (by simp)
  obtain ⟨τ, c⟩ := valuation_relation_smul_unit c₀ (t := (Units.mk0 _ z0)⁻¹) (by simp [map_zeta_ratio_inv_action])
  obtain ⟨s, Φ, B, h⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep δ _ I τ ty' (projection_smul_2 _ x) (fun l => q l ▸ mul_mem (inv_mem (r _)) (r l)) c
  obtain ⟨w, W⟩ := structure_map_mem_centralizer T m v.V p G _ I τ c
  obtain ⟨j, f, transformed_component, fd, pair_eq_code_of_equality, h⟩ := h w W
  obtain ⟨k, H, H1, H2⟩ := (def_100 rfl).2 j f transformed_component fd
  have group_action_of_lie_data : ∀ {σ}, v.preserves_tagged_data σ → section_coordinate_condition v.V 1 σ := fun F a h _ => by rw [pow_one]; exact F a h
  refine ⟨_, ⟨ty, fun h a b => tr h ⟨a, b⟩, fun σ F => (F.elim (fun F => f2 σ fun a h _ => F a h) fun F => f1 σ (group_action_of_lie_data F)).imp_right And.left,
    exi_145.1, exists_ring_maps_with_nilpotent_images, ⟨fun σ y' u F n M j a => ?_, k, H, H1, projection_smul_2 _ x ▸ (H2 _ c.1).2 pair_eq_code_of_equality, fun y un => ?_⟩, fun σ u π F => local_congruence_of_intertwining σ u π (group_action_of_lie_data F)⟩,
    exi_145.2, (def_100 rfl).1⟩
  · obtain ⟨u₀, n₀⟩ := (f2 σ fun a h _ => F a h).2.1
    obtain ⟨β, b, rfl, e⟩ := exists_action_and_conjugate_lattices n₀ n
    have M0 := Nat.mul_pos three_pos (pos_of_coprime_prime hp a)
    obtain ⟨g, g1, g2⟩ := exists_group_matrix_lift is b
    refine ⟨β, b, ?_, (uniform_polynomial_criteria P i hp M0 (cyclotomic_exponents_compatible n)).1 (characters_agree_trans P i (characters_agree_mul_left P i β.1 ((rc _ j (projection_eq_of_bracket_eq_zero.mul_left a)).2 _ ty' σ u₀ (fun a h _ => F a h) n₀))
      (coordinate_map_mul_vec β.1 _ ▸ characters_agree_of_congruence P i (is_symm_congr (e _ (Nat.mul_pos M0 (pow_pos hp.pos j))))))⟩
    rw [← projection_smul_2 (Units.mk0 _ z0)⁻¹ x, ← o.eqv, ← projection_smul_2 s, B.pb.2, ← projection_smul_eq_arithmetic_action g2]
    exact germ_expression_bound_refl ((compatible_lift_of_unit_eval _).2 ⟨1, by rw [one_smul]; exact c.1.smul g1⟩)
  · obtain ⟨z, rfl⟩ := o.im.1.ge un.choose_spec.1.1
    obtain ⟨t, a⟩ := (compatible_lift_of_unit_eval z).1 ⟨_, un.choose_spec.1⟩
    rw [← projection_smul_2 t z] at un ⊢
    obtain ⟨g, g1, -, g2⟩ := fr s δ Φ _ I τ w _ ty' (projection_smul_2 _ x) (by rw [q, inv_mul_cancel₀ z0]) B W a fun g b =>
      h _ (by rw [← m.mem_of_mem_function_space transformed_component g b, T.eval_smul_transform]; exact (H2 _ a).1 un)
    obtain ⟨γ, b, b'⟩ := (mem_level_group_iff is).1 g1
    exact ⟨γ, b, by rwa [map_mul, b'] at g2⟩
end finite_scale_index.ValuationLinearAlgebra.Q
namespace finite_scale_index.ValuationLinearAlgebra.MonomialPhaseOperator
open Matrix finite_scale_index.L finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.IntegralValuations finite_scale_index.ValuationLinearAlgebra.Q MvPowerSeries
open finite_scale_index.ValuationLinearAlgebra.P hiding arithmetic_function_family_of_intertwining
open finite_scale_index.fib_100 (pairing_condition_of_abs_det_le conjugate_period_lattice_refl is_symm_congr graded_matrix_ring)
open finite_scale_index.integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials)
variable {D : IsHypersurfacePresentation} {p d : ℕ} {V : ValuationSubring ℂ} {C : D.LevelIndexedCoordinateFamily} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {g : T.G} {s : ℂˣ} {x : T.X}
  {Φ : InvariantTensorStabilizer T} {I : FiniteRelationWitnesses m} {τ : determinant_product_equations T} {σ : ℂ ≃+* ℂ} {u : ℕ → transform_compatible D.n ℤ}
theorem exists_bounded_complex_matrix {ℱ : ℕ → ℕ} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) {n R} {ι : Type} [Fintype ι] (e : Module.Basis ι ℂ (complex_coordinate_condition n ℂ)) (a : ∀ i j, PolynomialMethods.is_dependent_over_set R (e i j))
    (l : n ≤ R) (B : PolynomialMethods.ContainsSpecialLinear_1 R) : ∃ N : ι → Fin n → ℂ, (∀ i b, PolynomialMethods.is_dependent_over_set (ℱ R) (N i b)) ∧ ∀ (Δ : transform_compatible n ℂ) a b, Δ a b = ∑ i, (Δ *ᵥ e i) a * N i b := by
  obtain ⟨N, -, h⟩ := exists_algebraic_dual_coordinates e fun i j => PolynomialMethods.M.dependent_range_iff_algebraic (a i j)
  let ε := e.indexEquiv (Pi.basisFun ℂ (Fin n))
  refine ⟨N, fun i b => ε.symm_apply_apply i ▸ pol_113.inst_matrix_inverse_regularity (E := of fun s t => e (ε.symm t) s) (E' := of fun t s => N (ε.symm t) s)
    (fun _ _ => a _ _) (mul_eq_one_comm.1 (Matrix.ext fun s t => ?_)) ((Fintype.card_fin n).trans_le l) B (ε i) b, h⟩
  rw [h 1 s t, Matrix.mul_apply, ← ε.symm.sum_comp]
  simp
theorem graded_matrix_bound_of_ideal_data {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (m0 : fib_100.integer_exponent_data) (fn : galois_level_hom_compatibility) (t1 : polynomial_family_property_1) (valuation_condition_of_analytic_hypotheses : admissible_weight.valuation_condition_1) (parabolic_conjugation_integrality : exists_adjoint_weight_projector) (inj : ratio_data_of_finite_fiber_images) (tan : number_field_absolute_value_condition_6) (ideal_condition_of_analytic_extension : differential_height_valuation_condition)
    (list_condition_of_valuation : bounded_tower_monodromy_comparison) (bounded_relation_complexity_of_section_coordinate : differential_height_family_condition) (isolate_weight_component : prime_ideal_condition_9) (valuation_unit_criterion : div_prime_mem_of_fixed) (valuation_restriction_of_extension_hypotheses : valuation_restriction_principle) (independent_solution_set_condition : valuation_one_subgroup_domain_condition) (partial_derivative_relations : repeated_block_matrix) (local_condition_of_not_dvd : orbit_data_product_and_uniqueness) (differential_system_pairing : PolynomialMethods.M.analytic_integrality_condition ℱ S) (polynomial_relation_of_integral : PolynomialMethods.M.analytic_regularity_1 ℱ)
    (integer_ring_criterion_of_saturation : PolynomialMethods.M.exists_small_kernel_vector_3 ℱ S) (tor : PolynomialMethods.M.rational_box_arithmetic_condition ℱ) (coordinate_bound_of_growth : PolynomialMethods.M.parametrization_local_height_condition ℱ) (trace_mul_nilpotent_eq_zero : PolynomialMethods.M.parametrization_local_field_condition ℱ S) (eta_100 : PolynomialMethods.M.kernel_vector_polynomial_valuation_condition ℱ S) (polynomial_valuation_of_analytic : PolynomialMethods.M.multivariate_valuation_condition ℱ) (rc : PolynomialMethods.M.valuation_extension_condition_129 ℱ S) : PolynomialMethods.M.analytic_adjoint_reduction_condition (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) S := by
  intro D C 𝔱 R one e₀ exists_common_pullback_ring
  have := pol_113.exi_103 exists_common_pullback_ring.1.1
  obtain ⟨ρ, derivation_residue_set⟩ := polynomial_relation_of_integral D 𝔱 R one exists_common_pullback_ring
  obtain ⟨T, o, m, z₀⟩ := differential_system_pairing.exists_ring_maps_with_nilpotent_images e₀ exists_common_pullback_ring.1 PolynomialMethods.M.arithmetic_family_of_base
  have is := z₀.is
  obtain ⟨x, base_bound_of_witness, xs, h1, h2⟩ := bounded_ratio_specialization pol_113 inj list_condition_of_valuation bounded_relation_complexity_of_section_coordinate local_condition_of_not_dvd integer_ring_criterion_of_saturation tor eta_100 derivation_residue_set z₀
  have r := xs.exists_intermediate_field_with_indep_generators
  have ae : ∀ i b, PolynomialMethods.is_dependent_over_set (ℱ R) (ρ.e i b) := fun i b => derivation_residue_set.2.2.1 i (b, ())
  obtain ⟨N, theta_conjugation_inverse_matrix, hN⟩ := exists_bounded_complex_matrix pol_113 ρ.e ae z₀.sd.2.1.1 z₀.sd.1
  refine PolynomialMethods.M.holds_after_finite_extension_mono (PolynomialMethods.M.analytic_parametrization_and (PolynomialMethods.M.analytic_parametrization_and h2 (PolynomialMethods.M.analytic_parametrization_and (rc D C 𝔱 R one e₀ exists_common_pullback_ring).2 (polynomial_valuation_of_analytic D 𝔱 R one exists_common_pullback_ring))) (PolynomialMethods.M.analytic_parametrization_of_finite_data (PolynomialMethods.M.valuation_condition_and (PolynomialMethods.M.valuation_condition_and h1 (PolynomialMethods.M.valuation_condition_and PolynomialMethods.M.coefficient_ring_away_from_three
    (theta_sequence_compatibility pol_113 coordinate_bound_of_growth trace_mul_nilpotent_eq_zero z₀.up xs (base_bound_of_witness ▸ (partial_derivative_relations D _ 𝔱 one.1).1) (base_bound_of_witness ▸ PolynomialMethods.M.weight_condition_mono exists_common_pullback_ring.2.2.1)).1)) (PolynomialMethods.M.valuation_condition_and (eta_100 D C 3 T o m _ z₀).2.1
      (PolynomialMethods.M.eventually_ring_hom_forall fun i => PolynomialMethods.M.eventually_ring_hom_forall fun b => PolynomialMethods.M.valuation_condition_and (PolynomialMethods.M.eventually_mem_of_is_algebraic (ae i b)) (PolynomialMethods.M.eventually_mem_of_is_algebraic (theta_conjugation_inverse_matrix i b))))))) ?_
  rintro p v hp ⟨⟨⟨δ, ty, exists_integral_commutator_expansion, exists_unique_adic_variable_lift⟩, rc, polynomial_valuation_of_analytic⟩, ⟨⟨G, cp, pt⟩, projection_eq_of_bracket_eq_zero, fx⟩, eta_100, poly_prime_of_valuation_test⟩ σ u π F n hπ a b
  obtain ⟨I, τ, c⟩ := (inj T m v.V p G x).1 pt
  have z0 := v.V.valuation.ne_zero_iff.1 ((evaluation_valuation_eq_one G c).2 ▸ one_ne_zero)
  obtain ⟨τ, c⟩ := valuation_relation_smul_unit c (t := (Units.mk0 _ z0)⁻¹) (by simp [(evaluation_valuation_eq_one G c).2])
  obtain ⟨s, Φ, B⟩ := exists_integral_commutator_expansion _ I τ c fun i => (eval_chart_coordinate _ x i).symm.subst (motive := (· ∈ Alg_100)) (mul_mem (inv_mem (r _)) (r i))
  have z : T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z (I 0)) = 1 := (eval_chart_coordinate _ x _).trans (inv_mul_cancel₀ z0)
  have fx' := fun σ F => (fx σ F).2.2.2 _ _ (projection_smul_2 _ x) z
  have h_loc_6442 := (projection_smul_2 (Units.mk0 _ z0)⁻¹ x).trans base_bound_of_witness
  generalize (Units.mk0 _ z0)⁻¹ • x = y at *
  have u1 : ∀ σ u, section_coordinate_condition v.V 1 σ → C.GaloisLevelCompatibility σ D.y₀ D.y₀ u → ∀ M : ℕ, M.Coprime p → ConjugatePeriodLattice M (u M) 1 := fun σ u F n M k =>
    is_symm_congr (conjugate_period_lattice_of_equiv k (by simpa only [det_bound_one, pow_zero, mul_one] using ((rc M 0 k).1 σ u F n).1))
  obtain ⟨w, tg, first_factor_relation_of_product⟩ := tan D 𝔱 ρ C 3 T o m one three_pos dvd_rfl is y h_loc_6442
  obtain ⟨P, bounded_bilinear_relation_complexity, eg⟩ := isolate_weight_component T m v.V p G y I τ w c z tg
  obtain ⟨s₁, l, e₁, -, f₁, d₁, cm⟩ := first_factor_relation_of_product δ ty.2.1
  obtain rfl : s = s₁ := mul_inv_eq_one.1 (scalar_eq_one_of_eval_eq (m := m) (x := y) fun i => by rw [mul_smul, inv_smul_eq_iff.2 f₁.symm, B.pb.2])
  obtain ⟨i, hδ⟩ := ty.1
  obtain ⟨u', wf, -⟩ := (m0 D (graded_matrix_ring C) σ _ _ u n).1
  obtain ⟨d, θ, W, k, hθ, exists_common_period_mod_ideal, q⟩ := polynomial_valuation_of_analytic u u' (2 * i + 1) wf (projective_chart_of_galois_compatibility t1 one.1 n)
  obtain ⟨θ, rfl⟩ := (o.inj.2 θ).2 ⟨d, hθ⟩
  obtain ⟨s', l', e₂, -, f₂, d₂, -⟩ := first_factor_relation_of_product θ exists_common_period_mod_ideal
  have al := (constant_coeff_inverse_and_algebraic G c B.exists_maximal_ideal_of_valuation.2 z f₂).2
  obtain ⟨Θ, pb⟩ := (parabolic_conjugation_integrality T).2.2 s' θ al
  obtain ⟨A₁, -, L₁, -, j₁⟩ := eta_100 1 0 (Nat.coprime_one_left p)
  obtain ⟨A, iA, L, -⟩ := eta_100 _ 0 (k.pow_left 2)
  have E := exists_unique_adic_variable_lift _ 0 A (k.pow_left 2) iA L
  have le := fun η h => (j₁ d η A k h iA).trans (Subgroup.comap_mono L₁.2.1)
  have iso := valuation_condition_of_analytic_hypotheses T m m v.V p θ A A o.can.1 G G L.2.1 L.2.1 E E (le θ hθ) (fun a r => by simpa using le θ⁻¹ (weighted_pullback_inv hθ) r)
    fun x => iff_of_true (exists_finite_valuation_cover_2 cp _) (exists_finite_valuation_cover_2 cp _)
  have compatible_lift_of_unit_eval := (ideal_condition_of_analytic_extension T m v.V p G A L.1 L.2.1 E).1 y I τ c
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have dyadic_quadratic_valuation_bound := valuation_restriction_of_extension_hypotheses T m v.V p G s δ Φ y I τ A π s' θ Θ σ B (exists_map_of_cone_preserving fn valuation_unit_criterion independent_solution_set_condition is G B z fun σ F => ⟨fx' σ F,
      (fx σ F).2.1.imp fun u n => by rw [base_bound_of_witness] at n; exact ⟨h_loc_6442.symm ▸ n, u1 σ u F n⟩⟩) z (by
      have := congrArg det (eg s δ Φ _ B.pb.1 B.pb.2 (d₁ Φ B.pb.1))
      rw [det_mul, det_mul, mul_comm, mul_right_inj' bounded_bilinear_relation_complexity, det_diagonal] at this
      rw [det_smul, this, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, map_prod]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [map_mul, ty.2.2.2 _ 1 _ (ρ.e.ne_zero _) (by simpa using exists_compatible_valuation_family ρ (ρ.J _, 0)) (e₁ _), zpow_one, ← map_mul, inv_mul_cancel₀ p0, map_one])
    L.1 (le_inf L.2.1 (le θ hθ)) compatible_lift_of_unit_eval hπ pb f₂ (fun j => compatible_lift_of_unit_eval _ (by
      obtain ⟨j', t⟩ := ratio_range_smul ((iso.2 y).2 c.1)
      have := (v.V.valuation_le_one_iff _).2 (c.1.1 j')
      rw [← f₂, eval_chart_coordinate, map_mul, t, mul_one, v.V.valuation_le_one_iff] at this
      refine m.sum_smul_div_pow_mem.2 ⟨mem_span_of_mem_bounded (le θ hθ) (fixed_of_conjugate_fixed pb (m.mem_subgroup_space_of_mem_top j)), (m.sum_smul_div_pow_mem (A := ⊥)).1 ?_ |>.2⟩
      rw [map_coordinate_eq_smul_inv_action pb al]
      exact mul_mem (m.top_bound_le_subgroup_bound bot_le (m.derivation_variable_mem_supported this)) ((iso.1 _).1 (by rw [action_inv_apply]; exact m.top_bound_le_subgroup_bound bot_le (m.coordinate_mem_of_irreducible_chart _ j)))))
    F (fx' σ F).1 fun a r => exists_bounded_integral_realization fn m0 is hp v projection_eq_of_bracket_eq_zero (fx' σ F) (h_loc_6442.symm ▸ n) (u1 σ u F n) hδ hθ k (cm θ exists_common_period_mod_ideal) f₂ q ⟨L.2.1 r, le θ hθ r⟩
  have cont_diff_at_smul_fderiv_apply : ∀ {X : transform_compatible D.n ℂ}, auxiliary_matrix_minor v 1 X → ∀ a b, v.V.valuation (X a b) < 1 := by
    rintro _ ⟨X, t, rfl⟩ a b
    exact (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le (by rw [pow_one]; exact v.lt) ((v.V.valuation_le_one_iff _).2 (mem_valuation_matrix_iff.1 t a b)))
  rw [hN (_ - _) a b, ← inv_div (σ π)]
  refine v.V.valuation.map_sum_lt one_ne_zero fun j _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le
    (fin ρ (g := intermediate_field_of_polynomial_hypotheses (o.mat θ)) (g' := intermediate_field_of_polynomial_hypotheses (o.mat θ⁻¹)) (fun i a => (poly_prime_of_valuation_test i a).1) (cont_diff_at_smul_fderiv_apply ?_) (map_ad_intertwining (Rat.castHom ℂ) hθ.2.1.1) (by rw [← matrix_lift_mul_2, mat_mul_mat_inv, transform_single_one])
      (fun _ => mul_vec_eq_self_of_mem_fixed_space exists_common_period_mod_ideal (ρ.tor _)) e₂ (fun j => valuation_eigenvalue_sub_lt_one bounded_bilinear_relation_complexity (eg s' θ Θ _ pb f₂ (d₂ Θ pb)) dyadic_quadratic_valuation_bound (j.cast o.can.2.symm)) ?_ (fun x t k a => ?_) j a)
    ((v.V.valuation_le_one_iff _).2 (poly_prime_of_valuation_test j b).2))
  · have t : o.mat θ - pairing_condition_of_abs_det_le (u (p ^ (2 * i + 1))) = (p : ℚ) • (((p ^ (2 * i) : ℕ) : ℚ) / d) • pairing_condition_of_abs_det_le W := by
      rw [(eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 hθ.1.ne')).2 q, smul_smul, smul_smul]; congr 1; push_cast; ring
    refine ((character_difference_bound (show ConjugatePeriodLattice (p ^ 1) (u p) (u (p ^ (2 * i + 1))) by
      rw [pow_one]; exact cyclotomic_exponents_compatible n p _ (pow_pos hp.pos _) (dvd_pow_self p (2 * i).succ_ne_zero))).add
      (auxiliary_matrix_minor.exi_106 ⟨_, zero_free_polydisc_iff_ring_bifiltration (matrix_bound_of_spectral_control hp k _) (dependent_pair_germ_bound W), ((congrArg intermediate_field_of_polynomial_hypotheses t).trans (complexify_matrix_rat_smul _ _)).trans (by rw [pow_one]; rfl)⟩)).reindex_bounded_family ?_
    rw [matrix_map_sub]; abel
  · refine (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_ne_zero_of_lt hp.one_lt)).1 ?_
    rw [← map_pow, div_pow, ← map_pow, hπ, map_neg, map_natCast, div_self (neg_ne_zero.2 p0), map_one]
  · obtain ⟨w, r, e⟩ := ((rc 1 1 (Nat.coprime_one_left p)).1 σ u F n).2 x t k a
    rw [matrix_map_sub, transform_single_one, one_mul, pow_one, pow_one] at e
    exact (congrArg _ e).trans_lt ((map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le v.lt ((v.V.valuation_le_one_iff _).2 r)))
end finite_scale_index.ValuationLinearAlgebra.MonomialPhaseOperator
