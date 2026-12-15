import P.ExistsUniformValuationBoundOfIsAlgebra_M42464
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.RingConditionOfBaseChange_M43434
import P.TupleClosureOfAlgebraicEntries_M56726
import P.MatrixIdealConditionHolds_M49217
import P.IdealConditionHolds_M07310
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.PrimeIdealEstimates
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.BoundedLieFiltration polynomial_base
open Lie (ProductFieldAutomorphism)
open MvPowerSeries (C constantCoeff)
open Ideal.Quotient (mk)
section
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L N k : ℕ} {a b : OrthogonalParitySystem e L} {κ : transform_compatible D.n (EventuallyRingHom p)} {U V T : weighted_degree e}
  {φ : a.R →+* a.R} {I : complex_power_series_subring a U φ k} {n : valuation_polynomial_data_1 e}
end
def constant_coeff_specialization_condition : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 10)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {_ _ p _} e _ => ∀ (r : BoundedProductRing e.toLoc) N, uniform_parity_lift_condition e (4 * N + 1) fun {_ _ U _} I => ∀ n ∈ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N,
  ∀ b κ V π y g, HomogeneousMonomialCircuit N b κ I n V π y g → ∀ (f : U.S →+* RankedValueSpace.BasePointFreeForms 1 e.W) (F : V.S →+* r.O), f.comp U.j = C → F.comp π = r.ι.comp f →
    laurent_series_compatible r.ρ (F.comp y) → TupleClosureAxioms π (constantCoeff.comp f) (Set.range y ∪ {u | ∃ i j, u = g i j})
theorem prime_ideal_criterion_of_ring_descent (w : automorphic_norm_condition_1) (exists_polynomial_split_frame : polynomial_valuation_condition_13) (arithmetic_analytic_parametrization_base_change : prime_integrality_condition_2) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_7) (cn : ideal_representation_condition) (exists_valuation_comparison_family : valuation_polynomial_compatibility) (hc : polynomial_valuation_compatibility_2) (ld : tuple_closure_of_algebraic_entries) : constant_coeff_specialization_condition := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up (
  bounded_coeff_family_transfer arithmetic_analytic_parametrization_base_change <| bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction finite_scale_index.SelfAdjointLieProjection.ideal_condition_holds)) <| bounded_coeff_family_transfer zero_free_polydisc_iff_ring_bifiltration <| bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction cn)) <| bounded_coeff_family_transfer exists_valuation_comparison_family <| bounded_coeff_family_transfer hc <| bounded_coeff_family_transfer (local_ideal_estimate ld) <| bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction matrix_ideal_condition_holds)) <|
    prime_reduction_of_matrix_case fun D _ p _ e _ _ _ matrix_ideal_condition_holds _ ld _ hc _ exists_valuation_comparison_family _ cn _ zero_free_polydisc_iff_ring_bifiltration _ fb _ arithmetic_analytic_parametrization_base_change r N M scaled_observable_family a m U φ I l _ n hn b κ V π y g ⟨m', _, hm, weighted_projectors_mul_inverse, F⟩ f Z hf int_109 matrix_family_bilinear_form => by
  obtain ⟨⟨φ₁, l₁⟩, k₁⟩ := arithmetic_analytic_parametrization_base_change _ b m'
  have ok := ((arithmetic_analytic_parametrization_base_change _ a m).2 _ l).1
  have h_loc_15063 := (k₁ _ l₁).1
  obtain ⟨I', pl⟩ := ((cn _ _ _ ok e.W rfl e.valuation_ring_endomorphism U (exists_nonarchimedean_approximation w _) (w.2 p _).2.2.2.1).2 _ I).1 V π hm
  obtain ⟨P, group_action_of_lie_data, cm, -⟩ := exists_valuation_comparison_family M scaled_observable_family a m b m' N κ V _ _ _ F
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := (matrix_ideal_condition_holds _ (exists_nonarchimedean_approximation w _).2.1).2 _ _ n hn
  have := has_prescribed_valuation_weights_1.prime_quotient_substitution_relations r
  have := has_prescribed_valuation_weights_1.char_zero_of_base_field r
  have i := IsFractionRing.injective r.O (FractionRing r.O)
  have := charZero_of_injective_algebraMap i
  have zero_free_polydisc_iff_ring_bifiltration := zero_free_polydisc_iff_ring_bifiltration _ N a m b m' κ _ V.j
  obtain ⟨A1, A2, -⟩ := (hc M scaled_observable_family a m b m' N κ).2 (FractionRing r.O) _ _ _ _
    (((zero_free_polydisc_iff_ring_bifiltration _ _ _).1 _ ((algebraMap _ _).comp Z)).1 (((zero_free_polydisc_iff_ring_bifiltration _ _ _).2 P).2.1 V.pad).1)
  have z : ∀ c, (Z.comp (π.comp I.x)) c ∈ r.ι.range := fun c => ⟨_, (DFunLike.congr_fun int_109 _).symm⟩
  have fl := F.fl
  have root_pairing_trichotomy_2 := algebraic_entries_of_mul_invertible (Z := r.ι.range) (β := r.ι.comp f) (g := g.map Z) (k := n.map U.j * I.e) (fun c => ⟨_, rfl⟩) (by
    rw [det_mul, map_mul, RingHom.map_det]
    exact ((power_growth_estimate_of_le_pow _ ((r.ι.comp f).comp U.j) r.matrix_bound_of_embedding_weights.1.1).mul ((dyadic_weighted_fiber_estimate I.fr.1.1.1).map _).isRegular).ne_zero) fun s t => by
      rw [← int_109, RingHom.coe_comp, ← Matrix.map_map, ← Matrix.map_mul, Matrix.map_mul (f := π), off_diagonal_entry_eq_zero hm, ← mul_assoc]
      exact descend_subring_membership i z (A2 s t)
  rw [← pl.2.2.1] at group_action_of_lie_data cm fl
  rw [← pl.2.1] at cm fl
  obtain ⟨⟨⟨u, -⟩, -⟩, ite_101, ite_102, G, g1, g2⟩ := I'.fr
  have affine_lie_morphism_of_torsion_fixed := I'.ok.1.pad.2
  obtain ⟨⟨G', lift_compatibility_of_intertwining, -⟩, -⟩ := fb _ _ _ h_loc_15063 V.S I'.c.φ y V.pad affine_lie_morphism_of_torsion_fixed
  have q := mul_nonsing_inv_cancel_right _ (g * n.map V.j) (dyadic_weighted_fiber_estimate u)
  exact ld r _ _ _ _ _ U V N I I' π n hn y g G' f Z ok h_loc_15063 (exists_polynomial_split_frame p _ b.R b.t ⟨b.aeval_mem_span_of_quotient_span, b.tendsto_of_completion_fixed⟩ b.exists_unique_adic_variable_lift) pl weighted_projectors_mul_inverse
    (ring_bifiltration_of_mul_right (induced_homology_map n1 _) (power_growth_estimate_of_le_pow _ _ V.pad.1) (ring_bifiltration_of_mul_right ite_101 (dyadic_weighted_fiber_estimate u).isRegular group_action_of_lie_data)) (fun d => q ▸ finite_scale_index.SelfAdjointLieProjection.differential_transition_mul (differential_transform_inverse u (ite_102 d)) (fl φ φ₁ d)) lift_compatibility_of_intertwining
    (q ▸ comparison_trans (relation_inv u g2) (g' := g * n.map V.j * I'.e) (cm V.S _ (.id _) G G' V.pad affine_lie_morphism_of_torsion_fixed ⟨φ, l, g1⟩ ⟨φ₁, l₁, lift_compatibility_of_intertwining⟩)) hf int_109 matrix_family_bilinear_form
    (fun s => descend_subring_membership i z (A1 s)) root_pairing_trichotomy_2)
def prime_ideal_transfer_1 : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 28)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {_ _ p _} e _ => ∀ N k, uniform_parity_lift_condition e k fun I => ∀ n b κ V π y g, HomogeneousMonomialCircuit N b κ I n V π y g → ∀ z ∈ V.FilteredRationalSection,
  ∀ z' : V.S →+* e.W, z.comp π = z'.comp π → (∀ i f, integral_matrix_polynomial_bound.SmoothCoordinateFrame b i f → ∀ l, z (y (f l)) = z' (y (f l))) ∧
    ((∀ r, (p : e.W) ∣ z (y r) - z' (y r)) → z.comp y = z'.comp y ∧ g.map z = g.map z')
theorem prime_ideal_criterion_of_finite_specialization (w : automorphic_norm_condition_1) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (eval_sum_smul_basis : mv_polynomial_integrality) (sum_range_double_even_odd : translation_integral_polynomial_condition) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_7) (exists_valuation_comparison_family : valuation_polynomial_compatibility) (exists_ring_maps_with_nilpotent_images : polynomial_valuation_condition_21) (sp : valued_polynomial_valuation_comparison) : prime_ideal_transfer_1 := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up (
  bounded_coeff_family_transfer zero_free_polydisc_iff_ring_bifiltration <| bounded_coeff_family_transfer exists_valuation_comparison_family <| bounded_coeff_family_transfer exists_ring_maps_with_nilpotent_images <| bounded_coeff_family_transfer sp <|
    prime_reduction_of_matrix_case fun D _ p _ e _ h3 _ sp _ exists_ring_maps_with_nilpotent_images _ exists_valuation_comparison_family _ zero_free_polydisc_iff_ring_bifiltration N k M scaled_observable_family a m U φ I _ _ n b κ V π y g s z hz z' e1 => by
  obtain ⟨T, ρ, ρ', h1, h2, h4, x⟩ := prod_map_permuted_ratio (exists_nonarchimedean_approximation w _) eval_eq_zero_of_aeval_eq_zero_of_indep eval_sum_smul_basis s.2.2.1 s.2.2.1
  have exists_uniform_valuation_bound_of_is_algebraic := (exists_nonarchimedean_approximation w e.toLoc).2.1
  obtain ⟨v, rfl, rfl⟩ := x _ z z' exists_uniform_valuation_bound_of_is_algebraic.2 e1.symm
  obtain ⟨-, -, -, ⟨u, -⟩, s1⟩ := monomial_circuit_map w sum_range_double_even_odd eval_sum_smul_basis s h1
  obtain ⟨m', k', -, ⟨u', -⟩, s2⟩ := monomial_circuit_map w sum_range_double_even_odd eval_sum_smul_basis s h2
  have q := nonsing_inv_mul_cancel_right _ (g.map ρ') (dyadic_weighted_fiber_estimate u)
  rw [h4, ← q, mul_assoc, mul_assoc, ← mul_assoc (g.map ρ)] at s2
  have P := ((zero_free_polydisc_iff_ring_bifiltration _ 0 b m' b m' _ _ _ _ _ _).2 (exists_ring_maps_with_nilpotent_images M scaled_observable_family a m b m' b m' N κ k' κ k' T _ _ _ _ _
    (u'.mul (isUnit_nonsing_inv_iff.2 u)) s1 s2)).1 _ v
  obtain ⟨bracket_quadratic_form_le, _, c, c', definable_formula_exists_arrays, eva_104⟩ := sp M scaled_observable_family b m' e.W (v.comp T.j) exists_uniform_valuation_bound_of_is_algebraic _ (mul_mem_matrix_set k' (inv_mem_matrix_set h3 k'))
  refine ⟨fun i f cf l => ?_, fun d => ?_⟩
  · have o : ∀ z ∈ V.FilteredRationalSection, z (y (f i)) = 1 := fun z hz => by
      obtain ⟨α, _, -, -, -, _, _, -, o, -⟩ := (exists_valuation_comparison_family M scaled_observable_family a m b m' N κ V _ _ _ s.2.2.2.2).2.2.2.2.1 _ (section_comp_inclusion hz)
      exact loc_embedding_injective e.toLoc ((Subtype.ext (((cf _ _ _ o).2 i).trans (div_self (cf _ _ _ o).1.2.1))).trans (map_one _).symm)
    exact ((congrArg (_ * ·) (o _ ((h2.sec_103 v).trans ((h1.sec_103 v).symm.trans hz)))).trans (mul_one _)).symm.trans
      ((bracket_quadratic_form_le b m' _ _ _ i f i f P cf cf l i).trans ((congrArg (· * _) (o _ hz)).trans (one_mul _)))
  · obtain ⟨r1, r2, -⟩ := eva_104 _ _ _ P (is_unit_of_congruent exists_uniform_valuation_bound_of_is_algebraic.2 isUnit_one (exi_112 definable_formula_exists_arrays d)) inferInstance
    refine ⟨r1, Eq.trans ?_ (congrArg (Matrix.map · v) q)⟩
    beta_reduce
    rw [Matrix.map_mul, r2, one_mul]
    rfl)
def prime_ideal_condition_30 : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 29)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {_ _ p _} e _ => ∀ N, uniform_parity_lift_condition e (4 * N + 1) fun {_ _ U _} I => U.auxiliary_matrix_minor → ∀ n ∈ PeriodPairCorrespondence p e.H e.μ e.valuation_ring_endomorphism N,
  ∀ b κ V π y g, HomogeneousMonomialCircuit N b κ I n V π y g → Nontrivial V.S → (∀ r, ∃ v, (p : V.S) ∣ y r - π v) → ∃ y g, HomogeneousMonomialCircuit N b κ I n U (.id _) y g
theorem prime_ideal_criterion_of_uniqueness (w : automorphic_norm_condition_1) (eval_sum_smul_basis : mv_polynomial_integrality) (sum_range_double_even_odd : translation_integral_polynomial_condition) (derivative_transformed_section : scalar_extension_hypothesis) (weierstrass_invariants_and_torsion_mem : bounded_product_ring_nonempty_condition) (ar : compatible_constant_coeff_lifts) (arithmetic_analytic_parametrization_base_change : prime_integrality_condition_2) (hf : prime_ideal_decomposition_condition) (exists_uniform_valuation_bound_of_is_algebraic : constant_coeff_specialization_condition) (sum_vanishes_iff_on_uniqueness_sets : prime_ideal_transfer_1) : prime_ideal_condition_30 := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up (
  bounded_coeff_family_transfer (local_ideal_estimate weierstrass_invariants_and_torsion_mem) <| bounded_coeff_family_transfer (local_ideal_estimate ar) <| bounded_coeff_family_transfer arithmetic_analytic_parametrization_base_change <| bounded_coeff_family_transfer hf <| bounded_coeff_family_transfer exists_uniform_valuation_bound_of_is_algebraic <| bounded_coeff_family_transfer sum_vanishes_iff_on_uniqueness_sets <| bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction finite_scale_index.SelfAdjointLieProjection.ideal_condition_holds)) <| bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction matrix_ideal_condition_holds)) <|
    prime_reduction_of_matrix_case fun D _ p _ e _ _ _ matrix_ideal_condition_holds _ fb _ sum_vanishes_iff_on_uniqueness_sets _ exists_uniform_valuation_bound_of_is_algebraic _ hf _ arithmetic_analytic_parametrization_base_change _ ar _ ⟨r⟩ N M scaled_observable_family a m U φ I l nb d n hn b κ V π y g s mul_le_small_rpow h => by
  have W := exists_nonarchimedean_approximation w e.toLoc
  have hm := s.2.2.1
  have st := (((sum_range_double_even_odd p _ _ U W).2 V π hm).2.2.1 d mul_le_small_rpow).1
  have inj := injective_of_saturated st U.pad V.pad.1
  have key : ∀ u ∈ Set.range y ∪ {u | ∃ i j, u = g i j}, u ∈ π.range := fun u hu => (derivative_transformed_section p _ _ U W V π u hm d mul_le_small_rpow).2 (fun z hz z' e1 => by
    obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (sum_vanishes_iff_on_uniqueness_sets N _ M scaled_observable_family a m U φ I l nb n b κ V π y g s z hz z' e1).2 fun r => (h r).elim fun v c => by
      have := dvd_sub (prime_dvd_map z c) (prime_dvd_map z' c)
      rwa [map_sub, map_sub, show z (π v) = z' (π v) from DFunLike.congr_fun e1 v, sub_sub_sub_cancel_right] at this
    rcases hu with ⟨r, rfl⟩ | ⟨i, j, rfl⟩
    exacts [DFunLike.congr_fun bracket_quadratic_form_le r, congrFun₂ definable_formula_exists_arrays i j]) fun z hz => by
      obtain ⟨f, F, f1, rfl, map_ring_bifiltration_exp_mul_exp⟩ := ar r _ U V π hm d mul_le_small_rpow z hz
      refine uniform_polynomial_relations hu (exists_uniform_valuation_bound_of_is_algebraic r N M scaled_observable_family a m U φ I l nb n hn b κ V π y g s f F f1 map_ring_bifiltration_exp_mul_exp (reduction_lifts_iff_dvd_sub.2 fun c => (h c).elim fun v t => ⟨f v, ?_⟩))
      have := prime_dvd_map F t
      rwa [map_sub, show F (π v) = r.ι (f v) from DFunLike.congr_fun map_ring_bifiltration_exp_mul_exp v] at this
  obtain ⟨y, rfl⟩ := invariant_siegel_family_of_exp_action π inj y fun r => key _ (.inl ⟨r, rfl⟩)
  choose g₀ hg using fun i j => key _ (.inr ⟨i, j, rfl⟩)
  obtain rfl : (of g₀).map π = g := Matrix.ext hg
  obtain ⟨m', k', -, weighted_projectors_mul_inverse, F⟩ := s
  rw [← off_diagonal_entry_eq_zero hm, ← Matrix.map_mul, ← Matrix.map_mul] at F
  obtain ⟨-, δ, hδ, -⟩ := eval_sum_smul_basis p _ _ V W
  obtain ⟨⟨⟨u, -⟩, -⟩, ite_101, -, G, g1, g2⟩ := I.fr
  obtain ⟨⟨⟨-, affine_lie_morphism_of_torsion_fixed⟩, -⟩, -, t, t1, -, t2⟩ := I.ok
  refine ⟨y, of g₀, m', k', SurjectiveParabolicLieEndomorphism.analytic_at_matrix_of, transformation_condition_of_mem (matrix_ideal_condition_holds _ U.pad).1 inj weighted_projectors_mul_inverse, ⟨nb, fun ψ l' => hf _ a m U.S _ I.x G ψ U.pad affine_lie_morphism_of_torsion_fixed l' ⟨φ, l, g1⟩
    (is_unit_of_bifiltration_1 (functional_vanishes_on_subspace _) U.pad.1 ((fb _ _ _ ((arithmetic_analytic_parametrization_base_change _ a m).2 _ l).1 U.S _ I.x U.pad affine_lie_morphism_of_torsion_fixed).2 G g1).1
      (bifiltration_of_compatible u ite_101 (t2 ▸ exists_leibniz_correction (ring_bifiltration_diagonal_1 _) (valuation_subring_coordinate_criterion t1.2)) g2))⟩, ideal_point_condition_of_pullback hm st F.exi_145, fun φ φ' d => ?_⟩
  obtain ⟨d', hd⟩ := exists_compatible_dual_derivation W eval_sum_smul_basis π V.pad.2.toIsHausdorff δ (fun i l => (hm.2 l).symm ▸ (hδ i).2 l) d
  exact exists_pairing_cone_filtration inj hd (F.fl φ φ' d'))
theorem prime_integrality_of_base_change (w : automorphic_norm_condition_1) (prime_ideal_criterion : prime_ideal_condition_5) (el : polynomial_integrality_principle) (ex : uni_109) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (e1 : analytic_polynomial_family_condition_2) (eval_sum_smul_basis : mv_polynomial_integrality) (sum_range_double_even_odd : translation_integral_polynomial_condition) (derivative_transformed_section : scalar_extension_hypothesis) (weierstrass_invariants_and_torsion_mem : bounded_product_ring_nonempty_condition) (ar : compatible_constant_coeff_lifts)
    (arithmetic_analytic_parametrization_base_change : prime_integrality_condition_2) (cn : ideal_representation_condition) (adjoin_image_eq_top_of_base_change : polynomial_valuation_bound_6) (ch : polynomial_valuation_bound_condition_1) (exists_uniform_valuation_bound_of_is_algebraic : constant_coeff_specialization_condition) (sum_vanishes_iff_on_uniqueness_sets : prime_ideal_transfer_1) (exi_145 : prime_ideal_condition_30) : twisted_matrix_intertwining_condition := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up (
  bounded_coeff_family_transfer (local_ideal_estimate weierstrass_invariants_and_torsion_mem) <| bounded_coeff_family_transfer (local_ideal_estimate ar) <| bounded_coeff_family_transfer arithmetic_analytic_parametrization_base_change <| bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction cn)) <| bounded_coeff_family_transfer adjoin_image_eq_top_of_base_change <| bounded_coeff_family_transfer ch <| bounded_coeff_family_transfer exists_uniform_valuation_bound_of_is_algebraic <| bounded_coeff_family_transfer sum_vanishes_iff_on_uniqueness_sets <| bounded_coeff_family_transfer exi_145 <|
    prime_reduction_of_matrix_case fun D _ p _ e _ _ _ exi_145 _ sum_vanishes_iff_on_uniqueness_sets _ exists_uniform_valuation_bound_of_is_algebraic _ ch _ adjoin_image_eq_top_of_base_change _ cn _ arithmetic_analytic_parametrization_base_change _ ar _ ⟨r⟩ N M scaled_observable_family a m U φ I l nb n hn P hP coordinate_components_invariant_1 => by
  have W := exists_nonarchimedean_approximation w e.toLoc
  obtain ⟨-, pa, -, h_le_7245, -, ac, -⟩ := w.2 p e.toLoc
  have cn := fun U I => ((cn _ _ _ ((arithmetic_analytic_parametrization_base_change _ a m).2 _ l).1 e.W rfl e.valuation_ring_endomorphism U W h_le_7245).2 (4 * N + 1) I).1
  have := has_prescribed_valuation_weights_1.prime_quotient_substitution_relations r
  have := W.2.2.1.isPrime
  obtain ⟨𝔪, h_ne_224, le⟩ := P.exists_le_maximal hP.ne_top
  obtain ⟨z, hz, rfl⟩ := (e1 p _ _ U W).2.2.1 𝔪 h_ne_224
  obtain ⟨U₁, τ₁, z, a1, d1, rfl⟩ := power_series_map_of_derivations W e1 pa.2 this z
  replace hz : z ∈ U₁.FilteredRationalSection := (a1.sec_103 z).symm.trans hz
  obtain ⟨I₁, P₁⟩ := cn U I U₁ τ₁ a1
  have h_loc_15512 : ScaleDominates a U₁ I₁.x := P₁.2.1 ▸ nb.pull a1
  obtain ⟨a', κ, V₀, π₀, x', g', s₀, d₀⟩ := adjoin_image_eq_top_of_base_change N M scaled_observable_family a m U₁ φ I₁ l h_loc_15512 d1 n hn
  obtain ⟨f, F₀, f1, rfl, map_ring_bifiltration_exp_mul_exp⟩ := ar r _ U₁ V₀ π₀ s₀.2.2.1 d1 ⟨1, 0, fun t => d₀.one_notMem (t ▸ zero_mem _)⟩ z hz
  obtain ⟨V, F, b, π', y, g, h', s, rfl, matrix_family_bilinear_form⟩ := ch N _ M scaled_observable_family a m U₁ φ I₁ l h_loc_15512 n a' κ V₀ π₀ x' g' s₀ r.O _ r.ρ F₀ r.matrix_bound_of_embedding_weights.1 r.res.1
    (r.matrix_bound_of_embedding_weights.2.2.1.eq_of_le (RingHom.ker_ne_top _) ((Ideal.span_singleton_le_iff_mem _).2 r.res.2.1)).symm
    (reduction_lifts_iff_dvd_sub.2 fun c => ⟨_, 0, (sub_eq_zero.2 (DFunLike.congr_fun map_ring_bifiltration_exp_mul_exp _)).trans (mul_zero _).symm⟩)
  obtain ⟨i, c, cf, -⟩ := e.integral_matrix_bound_data.fn _ b s.1
  obtain ⟨h, h1, h2⟩ := e.integral_matrix_bound_data.eta _ b s.1 i c cf
  obtain ⟨h', h4⟩ := Ideal.Quotient.mk_surjective h⁻¹.1
  obtain ⟨U₂, V₂, τ, ρ, ω, f', evr_100, blm_100, def_100, d2, power_growth_estimate_of_le_pow, par_102, rfl, auxiliary_height_bound⟩ := local_orbit_comparison W el ex eval_eq_zero_of_aeval_eq_zero_of_indep e1 eval_sum_smul_basis sum_range_double_even_odd s.2.2.1 d1 y (fun o : Option _ => o.elim h' c) h2
    (Subring.closure_mono (Set.insert_subset ⟨none, h4⟩ fun _ ⟨j, t⟩ => ⟨some j, t⟩)) r.matrix_bound_of_embedding_weights.2.2.2 (prime_ideal_criterion p 1 _ _ W.1 pa h_le_7245).2.2.1.2 r.matrix_bound_of_embedding_weights.1.2
    (eventually_mem_span_over_subring r.matrix_bound_of_embedding_weights.2.2.2 r.matrix_bound_of_embedding_weights.2.2.1.isPrime) (F := F) map_ring_bifiltration_exp_mul_exp (reduction_lifts_iff_dvd_sub.1 matrix_family_bilinear_form) fun o => ((derivative_transformed_section p _ _ U₁ W V _ _ s.2.2.1 d1 F.domain_nontrivial).1
      (fun z hz z' e1 => by
        have E := (sum_vanishes_iff_on_uniqueness_sets N _ M scaled_observable_family a m U₁ φ I₁ l h_loc_15512 n b κ V _ y g s z hz z' e1).1 i c cf
        refine conjugate_period_lattice_of_compatible_1.1 (o.rec ?_ fun j => congrArg _ (E j))
        show map_mod_principal (z.comp y) (mk _ h') = map_mod_principal (z'.comp y) (mk _ h')
        rw [h4]
        exact congrArg (·⁻¹.1) (Units.ext (RingHom.eqOn_set_closure (f := map_mod_principal (z.comp y)) (g := map_mod_principal (z'.comp y))
          (by rintro _ ⟨j, rfl⟩; exact congrArg (mk _) (E j)) h1) : Units.map (map_mod_principal _).toMonoidHom h = Units.map (map_mod_principal _).toMonoidHom h))
      _ hz (uniform_polynomial_relations (.inl ⟨_, rfl⟩) (exists_uniform_valuation_bound_of_is_algebraic r N M scaled_observable_family a m U₁ φ I₁ l h_loc_15512 n hn b κ V _ y g s f F f1 map_ring_bifiltration_exp_mul_exp matrix_family_bilinear_form))).imp fun _ =>
        .imp fun _ => .imp_left MvPowerSeries.isUnit_iff_constantCoeff.2
  obtain ⟨I₂, P₂⟩ := cn U₁ I₁ U₂ τ evr_100
  obtain ⟨y₀, g₀, s₂⟩ := exi_145 N M scaled_observable_family a m U₂ φ I₂ l (P₂.2.1 ▸ h_loc_15512.pull evr_100) d2 n hn b κ V₂ ω _ _
    ((monomial_circuit_reindex_iff P₂ def_100).1 (par_102 ▸ monomial_circuit_map w sum_range_double_even_odd eval_sum_smul_basis s blm_100)) power_growth_estimate_of_le_pow auxiliary_height_bound
  obtain ⟨Q, -, q⟩ := ((sum_range_double_even_odd p _ _ U W).2 U₂ _ (a1.comp evr_100)).2.2.2 P ((differential_lie_comparison_reindex p e.W).comap (constantCoeff.comp f')) hP inferInstance coordinate_components_invariant_1 le
  exact ⟨b, κ, U₂, _, _, _, (monomial_circuit_reindex_iff P₁ evr_100).2 ((monomial_circuit_reindex_iff P₂ SurjectiveParabolicLieEndomorphism.analytic_at_matrix_of).2 s₂), Q, q⟩)
theorem prime_ideal_of_torsion (w : automorphic_norm_condition_1) (prime_ideal_criterion : prime_ideal_condition_5) (exists_polynomial_split_frame : polynomial_valuation_condition_13) (el : polynomial_integrality_principle) (ex : uni_109) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (e1 : analytic_polynomial_family_condition_2) (eval_sum_smul_basis : mv_polynomial_integrality) (sum_range_double_even_odd : translation_integral_polynomial_condition) (derivative_transformed_section : scalar_extension_hypothesis) (weierstrass_invariants_and_torsion_mem : bounded_product_ring_nonempty_condition)
    (ar : compatible_constant_coeff_lifts) (arithmetic_analytic_parametrization_base_change : prime_integrality_condition_2) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_7) (hf : prime_ideal_decomposition_condition) (cn : ideal_representation_condition) (ld : tuple_closure_of_algebraic_entries) (hc : polynomial_valuation_compatibility_2) (exists_valuation_comparison_family : valuation_polynomial_compatibility) (adjoin_image_eq_top_of_base_change : polynomial_valuation_bound_6) (exists_ring_maps_with_nilpotent_images : polynomial_valuation_condition_21) (sp : valued_polynomial_valuation_comparison)
    (ch : polynomial_valuation_bound_condition_1) : twisted_matrix_intertwining_condition :=
  have a := prime_ideal_criterion_of_ring_descent w exists_polynomial_split_frame arithmetic_analytic_parametrization_base_change zero_free_polydisc_iff_ring_bifiltration cn exists_valuation_comparison_family hc ld
  have b := prime_ideal_criterion_of_finite_specialization w eval_eq_zero_of_aeval_eq_zero_of_indep eval_sum_smul_basis sum_range_double_even_odd zero_free_polydisc_iff_ring_bifiltration exists_valuation_comparison_family exists_ring_maps_with_nilpotent_images sp
  prime_integrality_of_base_change w prime_ideal_criterion el ex eval_eq_zero_of_aeval_eq_zero_of_indep e1 eval_sum_smul_basis sum_range_double_even_odd derivative_transformed_section weierstrass_invariants_and_torsion_mem ar arithmetic_analytic_parametrization_base_change cn adjoin_image_eq_top_of_base_change ch a b (prime_ideal_criterion_of_uniqueness w eval_sum_smul_basis sum_range_double_even_odd derivative_transformed_section weierstrass_invariants_and_torsion_mem ar arithmetic_analytic_parametrization_base_change hf a b)
end finite_scale_index.period_coordinate_list.PrimeIdealEstimates
