import P.ExistsMaximalIdealOfValuation_M99155
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.RingConditionOfGrowth_M91461
import P.UniformLaurentSeriesSpecialization_M74227
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A RankedValueSpace.BoundedLieFiltration
open Lie (ProductFieldAutomorphism)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk mk_surjective)
open PowerSeries (C X constantCoeff)
variable {p n l N : ℕ} {R S A B O T k : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing O] [CommRing T] [Field k]
  {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {φ : A →+* A} {G G' Γ g : transform_compatible n A}
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p}
def integral_ideal_condition_10 : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 33)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} e _ => universal_derivation_condition e fun {M} a O _ j φ => ∀ (k : Type) [Field k] [IsAlgClosed k] (ρ : O →+* LaurentSeries k)
  N x G G' Γ₀, Function.Surjective ρ → ρ p = 0 → IntegralFieldRealization e a j x → laurent_series_compatible ρ x → transform_compatible_at e a φ x G → IsUnit (exists_open_root_multiplicity_bound e.H e.μ G) →
    differential_family_bound p e.H e.μ ⊤ G' → IsUnit (exists_open_root_multiplicity_bound e.H e.μ G') → LieEndomorphismCompatibility e N Γ₀ → com_120 φ G G' Γ₀ → ∃ a' ∈ e.𝒜 M, ∃ κ ∈ exists_subgroup_matrix_decomposition D p 3, ∃ x' g G₂, laurent_series_compatible ρ x' ∧
      ProductFieldAutomorphism e.H.L g ∧ subspace_weight e N a a' κ j x x' (g * coordinate_bounds_double_dim φ G Γ₀ N) ∧ transform_compatible_at e a' φ x' G₂ ∧ com_120 φ (G'.map (φ ^ N : O →+* O)) G₂ g
theorem integral_relation_of_ring_action (w : automorphic_norm_condition_1) (eval_sum_smul_basis : mv_polynomial_integrality) (un : theta_integrality_condition) (la : polynomial_integrality_condition) (fb : ideal_condition) (cm : compatible_matrix_locus_of_controlled_fiber_maps_1) (lw : compatible_matrix_locus_of_period_pair) (lt : matrix_ideal_compatibility) (exists_integral_regular_representation : matrix_ideal_stability) (arithmetic_analytic_parametrization_base_change : prime_integrality_condition_2) (invariant_form_period : polynomial_specialization_hypothesis_3) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_7)
    (affine_row_derivative : prime_matrix_action_order_lifting) (weierstrass_invariants_and_torsion_mem : twisted_matrix_intertwining_condition) (ch : polynomial_valuation_bound_condition_1) (exists_valuation_comparison_family : valuation_polynomial_compatibility) (small_range_measure_transfer : matrix_unit_transition_compatibility) (sp : valued_polynomial_valuation_comparison) : integral_ideal_condition_10 := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up (
  bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction fb)) <| bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction cm)) <| bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction lw)) <| bounded_coeff_family_transfer (local_ideal_estimate lt) <| bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction exists_integral_regular_representation)) <| bounded_coeff_family_transfer uniform_prime_matrix_condition <| bounded_coeff_family_transfer arithmetic_analytic_parametrization_base_change <| bounded_coeff_family_transfer invariant_form_period <|
    bounded_coeff_family_transfer zero_free_polydisc_iff_ring_bifiltration <| bounded_coeff_family_transfer affine_row_derivative <| bounded_coeff_family_transfer weierstrass_invariants_and_torsion_mem <| bounded_coeff_family_transfer ch <| bounded_coeff_family_transfer exists_valuation_comparison_family <| bounded_coeff_family_transfer small_range_measure_transfer <| bounded_coeff_family_transfer sp <| prime_reduction_of_matrix_case fun D 𝒞 p _ e _ h3 _ sp _ small_range_measure_transfer _ exists_valuation_comparison_family _ ch _ weierstrass_invariants_and_torsion_mem _ affine_row_derivative _ zero_free_polydisc_iff_ring_bifiltration _ invariant_form_period _ arithmetic_analytic_parametrization_base_change
      _ g_of_lefschetz_and_symmetric_operators _ exists_integral_regular_representation _ lt _ lw _ cm _ fb M scaled_observable_family a m O _ j φ o k _ _ ρ N x G G' Γ s z P matrix_family_bilinear_form ⟨h_loc_13623, la', F⟩ h wn h' split_frame_polynomial_bound c => by
  have o' := action_order_of_bounded_correction o
  have up : ∀ (T : Type) [CommRing T] ψ (i : O →+* T) (g : transform_compatible _ T), action_order_condition p φ ψ i → ProductFieldAutomorphism e.H.L g → bounded_lattice_pairs_of_mem p e.H ⊤ N (Γ.map i * g) := fun T _ ψ i g u q => by
    have := prime_quotient_substitution_relations u.1 u.2.1
    have := fraction_ring_char_zero w u.1 u.2.1 (i.comp j)
    obtain ⟨r, r1, r2⟩ := split_frame_polynomial_bound (FractionRing T) ((algebraMap T _).comp i)
    exact padic_subfield_transport (g_of_lefschetz_and_symmetric_operators T u.1) (IsFractionRing.injective T _) (siegel_arithmetic_action_mul (exists_bounded_projective_scaling (invariant_form_period _ (fun n c => map_natCast (algebraMap T (FractionRing T)) n ▸
      (is_unit_of_coprime_adic u.1.2 c).map _) _ r r1)) (map_aeval_matrix (exists_bounded_projective_scaling q) _)).1 (by rw [Matrix.map_mul, ← smul_mul_assoc, ← r2]; rfl)
  obtain ⟨J, φ₀, I, T₀, _, h_loc_16503, i₀, z₀, l₀, nb, u₀, e1, e2⟩ := affine_row_derivative M scaled_observable_family a m O j φ x G (4 * N + 1) o' P ⟨h_loc_13623, la', F⟩ h
  replace F := ((arithmetic_analytic_parametrization_base_change _ a m).2 _ la').2 _ l₀ O φ x G o.1 o.2.1 F
  have ok := ((arithmetic_analytic_parametrization_base_change _ a m).2 _ l₀).1
  obtain ⟨⟨valuation_eq_of_uniformization, -⟩, -, ite_102, G₀, g1, g2⟩ := I.fr
  obtain ⟨⟨G₁, lift_compatibility_of_intertwining, -⟩, level_subgroup_of_matrix_and_polynomial⟩ := fb _ _ _ I.ok.1 T₀ h_loc_16503 z₀ u₀.1 u₀.2.2.1
  have c1 := cm _ _ _ I.ok.1 T₀ _ _ _ _ _ _ _ ok (fun i => differential_transform_inverse valuation_eq_of_uniformization.1 (ite_102 _)) g1 (relation_inv valuation_eq_of_uniformization.1 g2) h_loc_16503 z₀ _ _ u₀.1 u₀.2.2.1 lift_compatibility_of_intertwining
    (e1 ▸ map_eval_specialization F u₀.2.2.2.1.symm)
  obtain ⟨⟨Z, u, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, rfl⟩, -⟩ := lw _ _ _ ok e.W rfl e.valuation_ring_endomorphism J (exists_nonarchimedean_approximation w _) (w.2 p e.toLoc).2.2.2.1 _ I T₀ h_loc_16503 z₀ G₁ u₀.1 u₀.2.2.1 lift_compatibility_of_intertwining
  obtain ⟨n, ln, g₀, a₀, q⟩ := lt T₀ (z₀.comp J.j) h_loc_16503 N Z u _ _ u₀.self bracket_quadratic_form_le definable_formula_exists_arrays eva_104 ((polynomial_expression_map i₀).symm ▸ h'.map i₀)
    ⟨⟨(level_subgroup_of_matrix_and_polynomial _ lift_compatibility_of_intertwining).1, differential_family_bound_map wn i₀⟩, up T₀ h_loc_16503 i₀ _ u₀ (map_aeval_matrix (eval_fixed_of_mem (exists_bounded_projective_scaling valuation_eq_of_uniformization)) z₀).1, comparison_trans c1 (compatible_matrix_map c u₀.2.2.2.1.symm)⟩
  rw [coordinate_bounds_mul_right c1, ← coordinate_bounds_map u₀.2.2.2.1.symm, map_weighted_eval_sum_iff (dyadic_weighted_fiber_estimate valuation_eq_of_uniformization.1)] at q
  have := u₀.2.1.isPrime
  obtain ⟨a₁, κ, V₁, π₁, y₁, g₁, S₁, Q, r1, r2⟩ := weierstrass_invariants_and_torsion_mem N M scaled_observable_family a m J φ₀ I l₀ nb n ln ((differential_lie_comparison_reindex p T₀).comap z₀) inferInstance
    (finite_scale_index.SelfAdjointLieProjection.witt_lift_of_coordinate_congruence z₀ (Ideal.mem_span_singleton_self _))
  obtain ⟨T, _, ψ, i, z₁, u₁, add_le_mul_add_div, -⟩ := un.1 p _ _ T₀ π₁ prod_vars_is_homogeneous V₁.pad ((eval_sum_smul_basis p _ _ J (exists_nonarchimedean_approximation w _)).1 _ _ S₁.2.2.1) h_loc_16503 z₀ Q u₀.self r1 r2
  have u' := u₀.comp u₁
  obtain ⟨ρ', f, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1⟩ := exists_laurent_series_factorization la u' s (o.2.2.2.eq_of_le (RingHom.ker_ne_top ρ) ((Ideal.span_singleton_le_iff_mem _).2 z)).symm
  have spe_100 : z₁.comp (π₁.comp I.x) = (i.comp i₀).comp x := by rw [← RingHom.comp_assoc, add_le_mul_add_div, RingHom.comp_assoc, ← e1]; rfl
  obtain ⟨V, v, b, π, y, g, -, ⟨combine_algebra_blocks, h_arg_9792, hm, integral_projection_criterion, S⟩, rfl, h_loc_19286⟩ := ch N _ M scaled_observable_family a m J φ₀ I l₀ nb n a₁ κ V₁ π₁ y₁ g₁ S₁ T k ρ' z₁ u₁.1 t1 t2 fun r => by
    obtain ⟨d, hd⟩ := matrix_family_bilinear_form r
    rw [spe_100, show ρ' ((i.comp i₀).comp x r) = f _ from (DFunLike.congr_fun matrix_submodule_bound_combined (x r)).trans (congrArg f hd.symm)]
    exact (valuation_of_lie_reduction_1 _).2 (RingHom.isIntegralElem_map (f.comp (period_coordinate_list.zero_free_polydisc_iff_ring_bifiltration k)))
  obtain ⟨f1, -, map_ring_bifiltration_exp_mul_exp, -⟩ := exists_valuation_comparison_family M scaled_observable_family a m b combine_algebra_blocks N κ V _ _ _ S
  have finite_prime_condition_of_max_valuation_diff : v.comp V.j = (i.comp i₀).comp j := by rw [← hm.sec_103, ← RingHom.comp_assoc π₁, add_le_mul_add_div, RingHom.comp_assoc, ← e2]; rfl
  have a2 := siegel_arithmetic_action_mul (map_aeval_matrix (exists_bounded_projective_scaling integral_projection_criterion) v) (eval_fixed_of_mem (map_aeval_matrix (exists_bounded_projective_scaling a₀) i))
  have integral_polynomial_hypothesis_of_aux_conditions : (g * n.map V.j * I.e.map (π.comp π₁)).map v = g.map v * (g₀.map i)⁻¹ * (coordinate_bounds_double_dim φ G Γ N).map (i.comp i₀) := by
    rw [map_matrix_triple_product, ← hm.sec_103, ← RingHom.comp_assoc π₁, add_le_mul_add_div, show Matrix.map _ (i.comp i₀) = ((coordinate_bounds_double_dim φ G Γ N).map i₀).map i from rfl,
      ← nonsing_inv_mul_cancel_right _ (Matrix.map _ i₀) (analytic_at_det_of_entries (map_aeval_matrix (exists_bounded_projective_scaling valuation_eq_of_uniformization) z₀)), q, Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc,
      nonsing_inv_mul_cancel_right _ _ (analytic_at_det_of_entries (map_aeval_matrix (exists_bounded_projective_scaling a₀) i))]
    rfl
  have P₁ := ((zero_free_polydisc_iff_ring_bifiltration _ N a m b combine_algebra_blocks κ _ _ _ _ _).2 f1).1 T v
  replace map_ring_bifiltration_exp_mul_exp := map_ring_bifiltration_exp_mul_exp T ψ v
  rw [integral_polynomial_hypothesis_of_aux_conditions, show v.comp ((π.comp π₁).comp I.x) = _ from spe_100] at P₁ map_ring_bifiltration_exp_mul_exp
  rw [finite_prime_condition_of_max_valuation_diff] at P₁
  generalize g.map v * (g₀.map i)⁻¹ = g' at a2 P₁ map_ring_bifiltration_exp_mul_exp
  generalize v.comp y = y' at P₁ map_ring_bifiltration_exp_mul_exp h_loc_19286
  generalize i.comp i₀ = ι at u' matrix_submodule_bound_combined P₁ map_ring_bifiltration_exp_mul_exp
  have weighted_polynomial_degree := injective_of_saturated (o'.exists_nsmul_mem_lattice_span u') o.1 u'.1.1
  have key : ∀ (T' : Type) [CommRing T'] χ (γ γ' : T →+* T'), action_order_condition p ψ χ γ → γ.comp ι = γ'.comp ι →
      γ.comp y' = γ'.comp y' ∧ g'.map γ = g'.map γ' := fun T' _ χ γ γ' d d' => by
    have d₁ := u'.comp d
    have A := ((zero_free_polydisc_iff_ring_bifiltration _ N a m b combine_algebra_blocks κ _ _ _ _ _).2 P₁).1 T' γ'
    have A₀ := ((zero_free_polydisc_iff_ring_bifiltration _ N a m b combine_algebra_blocks κ _ _ _ _ _).2 P₁).1 T' γ
    rw [Matrix.map_mul] at A₀
    have invariant_form_functional := analytic_at_det_of_entries (map_aeval_matrix a2 γ)
    rw [← RingHom.comp_assoc j, ← RingHom.comp_assoc x, Matrix.map_mul, show (Matrix.map _ ι).map γ' = (coordinate_bounds_double_dim φ G Γ N).map (γ'.comp ι) from rfl,
      ← d', ← nonsing_inv_mul_cancel_right _ (g'.map γ') invariant_form_functional, mul_assoc] at A
    obtain ⟨_, r, r', d2, d3⟩ := (sp M scaled_observable_family b combine_algebra_blocks T' ((γ.comp ι).comp j) d.1 _ (mul_mem_matrix_set h_arg_9792 (inv_mem_matrix_set h3 h_arg_9792))).2
    obtain ⟨analytic_complexity_bound, valuation_bound_of_zero_free_polydisc, -⟩ := d3 _ _ _ (small_range_measure_transfer M scaled_observable_family a m T' _ χ ⟨d.1, d.2.2.1, by
      rw [← RingHom.comp_assoc, d₁.2.2.2.1, RingHom.comp_assoc, o.2.2.1]; rfl, d.2.1⟩ N _ _ b combine_algebra_blocks b combine_algebra_blocks κ h_arg_9792 κ h_arg_9792 _ _ _ _
      ⟨_, l₀, map_eval_specialization F d₁.2.2.2.1.symm⟩ ((h.map (γ.comp ι)).imp fun _ u => u.trans (polynomial_expression_map _).symm) (siegel_arithmetic_action_mul (map_aeval_matrix a2 γ') (eval_fixed_of_mem (map_aeval_matrix a2 γ))).1.1
      A₀ A) (exists_maximal_ideal_of_valuation la d d' s t1 t2 matrix_submodule_bound_combined integral_base_of_positive_level valuation_of_lie_reduction_1 h_loc_19286 d2) (prime_quotient_substitution_relations d.1 d.2.1).toNontrivial
    exact ⟨analytic_complexity_bound, by rw [← nonsing_inv_mul_cancel_right _ (g'.map γ') invariant_form_functional, valuation_bound_of_zero_free_polydisc, one_mul]⟩
  obtain ⟨x', rfl⟩ := exists_ring_hom_lift_2 weighted_polynomial_degree y' fun r => un.2 p O T φ ψ ι _ prod_vars_is_homogeneous o' u' fun T' _ χ γ γ' d _ d' => DFunLike.congr_fun (key T' χ γ γ' d d').1 r
  choose g₂ hg using fun r t => un.2 p O T φ ψ ι (g' r t) prod_vars_is_homogeneous o' u' fun T' _ χ γ γ' d _ d' => congrFun₂ (key T' χ γ γ' d d').2 r t
  obtain rfl : (of g₂).map ι = g' := Matrix.ext hg
  rw [← Matrix.map_mul] at P₁ map_ring_bifiltration_exp_mul_exp
  obtain ⟨⟨h_loc_23098, lb⟩, analytic_growth_bound_of_local_estimates⟩ := arithmetic_analytic_parametrization_base_change _ b combine_algebra_blocks
  obtain ⟨⟨G₂, polynomial_bound_of_joint_filtration, -⟩, -⟩ := fb _ _ _ (analytic_growth_bound_of_local_estimates _ lb).1 O φ x' o.1 o.2.1
  refine ⟨b, combine_algebra_blocks, κ, h_arg_9792, x', of g₂, G₂, fun r => zero_free_of_affine_coefficients (fun r => ⟨r, rfl⟩) (RingHom.IsIntegralElem.of_map f.injective
    ((valuation_of_lie_reduction_1 _).1 ((DFunLike.congr_fun matrix_submodule_bound_combined (x' r)) ▸ h_loc_19286 r))), ⟨is_unit_of_map_is_unit_1 o.1 o.2.2.2 u'.2.1.ne_top ι a2.1.1, fun r => Matrix.map_injective weighted_polynomial_degree (by
      simp only [Matrix.map_mul, ← map_matrix_ad, ← map_mul_vec_comp_eq_comp_mul_vec, a2.1.2])⟩, ((zero_free_polydisc_iff_ring_bifiltration _ N a m b combine_algebra_blocks κ O j x x' _).1 T ι).2.2 (o'.exists_nsmul_mem_lattice_span u') u'.1.1 P₁, ⟨_, lb, polynomial_bound_of_joint_filtration⟩, ?_⟩
  obtain ⟨-, ⟨-, ⟨Γ', d1⟩, -⟩, d2⟩ := (exists_integral_regular_representation O φ N G G' Γ o.1 ⟨⟨((fb _ _ _ ok O φ x o.1 o.2.1).2 G F).1, wn⟩,
    mul_one Γ ▸ up O φ (.id O) 1 o' (one_action_witt_lift (Λ := ⊤)).1, c⟩).1
  have d3 : com_120 φ G G₂ (of g₂ * coordinate_bounds_double_dim φ G Γ N) := Matrix.map_injective weighted_polynomial_degree (Matrix.map_mul.trans ((map_ring_bifiltration_exp_mul_exp _ _ u'.1 u'.2.2.1
    ⟨_, l₀, map_eval_specialization F u'.2.2.2.1.symm⟩ ⟨_, lb, map_eval_specialization polynomial_bound_of_joint_filtration u'.2.2.2.1.symm⟩).trans ((congrArg (fun f : O →+* T => Matrix.map _ f * G.map ι)
      u'.2.2.2.1).trans (Matrix.map_mul (f := ι) (L := (of g₂ * coordinate_bounds_double_dim φ G Γ N).map φ)).symm)))
  refine smul_cancel_of_regular (o.1.1.pow (2 * (2 * N))) ?_
  rw [← mul_one (G₂ * _), ← mul_one (Matrix.map _ φ * _), ← mul_smul_comm, ← mul_smul_comm, ← d1, ← mul_assoc, mul_assoc G₂, d3,
    Matrix.map_mul, mul_assoc _ _ G, ← d2]
  simp only [mul_assoc])
theorem integral_ideal_polynomial_bound : uniform_local_section_family_condition := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up ( prime_reduction_of_matrix_case fun _ _ _ _ e _ _ => e.integral_matrix_bound_data.ring_family_condition)
theorem polynomial_relation_of_prime_presentation (w : automorphic_norm_condition_1) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_7) (hc : polynomial_valuation_compatibility_2) (ex : integral_ideal_condition_10) (small_range_measure_transfer : matrix_unit_transition_compatibility) (definable_of_prime_presentations : polynomial_specialization_condition_104) : uniform_laurent_series_specialization := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up (
  bounded_coeff_family_transfer zero_free_polydisc_iff_ring_bifiltration <| bounded_coeff_family_transfer hc <| bounded_coeff_family_transfer ex <| bounded_coeff_family_transfer small_range_measure_transfer <| bounded_coeff_family_transfer definable_of_prime_presentations <| prime_reduction_of_matrix_case fun D 𝒞 p _ e _ _ _ definable_of_prime_presentations _ small_range_measure_transfer _ ex _ hc _ zero_free_polydisc_iff_ring_bifiltration => ⟨ex, small_range_measure_transfer, definable_of_prime_presentations,
    fun M scaled_observable_family a m O _ j φ o N a' m' κ x x' Γ h => by
      have := prime_quotient_substitution_relations o.1 o.2.2.2
      have := fraction_ring_char_zero w o.1 o.2.2.2 j
      obtain ⟨h1, h2, -⟩ := (hc M scaled_observable_family a m a' m' N κ).2 (FractionRing O) _ _ _ _ (((zero_free_polydisc_iff_ring_bifiltration _ N a m a' m' κ O j x x' Γ).1 _ (algebraMap O _)).1 h)
      have k : ∀ u, IsAlgebraic ((algebraMap O (FractionRing O)).comp x).range (algebraMap O (FractionRing O) u) →
          IsAlgebraic ↥(x.range ⊔ j.range) u := fun u q =>
        (q.of_ringHom_of_comp_eq ((algebraMap O _).restrict x.range _ (by rintro _ ⟨r, rfl⟩; exact ⟨r, rfl⟩)) (algebraMap O _)
          (by rintro ⟨_, r, rfl⟩; exact ⟨⟨_, r, rfl⟩, rfl⟩) (IsFractionRing.injective O _) rfl).ringHom_of_comp_eq
          (Subring.inclusion le_sup_left) (RingHom.id O) (Subring.inclusion_injective _) rfl
      exact ⟨fun i => k _ (h1 i), fun i i' => k _ (h2 i i')⟩,
    fun M scaled_observable_family a m a' m' N κ ξ coordinate_values Γ => ((hc M scaled_observable_family a m a' m' N κ).1 ξ coordinate_values Γ).1⟩)
end finite_scale_index.period_coordinate_list
