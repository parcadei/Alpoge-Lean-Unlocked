import P.HomogeneousGluingBaseChange_M27084
import P.LocalOrbitComparison_M26824

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.ideal_tuple_condition
open finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation ArithmeticMatrix.T ArithmeticMatrix.J MvPolynomial Filter Topology Metric Matrix
open SiegelGeometry (HomogeneousEliminationData DifferentiablePointGerm)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open is_admissible_matrix (laurent_series_compatible co bounded_doubled_coordinates analytic_index_space)
open is_admissible_matrix.N (polarization_symm monomial_formula_reindex mem_of_closed_of_elimination closed_subset)
open is_admissible_matrix.C (div_eq_of_homogeneous_elimination_1)
open is_admissible_matrix.MultivariatePolynomialRelations (box matrix_growth_condition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M b c e N : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ}

def derivation_order_submodule (b : ℕ) (p : B.P r) : Prop := differentiable_function_integral_estimate.witt_coordinate_lift_condition p.1 ∧ PolynomialMethods.ReductionCompatible B.D b p.2
def mollify_support_and_fderiv (l : B.L r) : Set (B.P r) := {z | SmallRangeSequence l z}
theorem support_subset_domain {l : B.L r} : mollify_support_and_fderiv l ⊆ B.X r := fun _ h => ArithmeticMatrix.L.mem_of_image_kernel h.1.1 h.2.1

theorem proj_comp_smul_add {D : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {y v} (o : D.lie_subspace_compatible U y) (h : D.HomogeneousMetricData U N v) :
    LinearMap.range (v.map (Int.cast : ℤ → ℚ)).mulVecLin = U := by
  have m : ∀ a, v.map (Int.cast : ℤ → ℚ) *ᵥ a ∈ U := local_approximation_bound.mem_of_coordinate_closure (W := U.comap (v.map (Int.cast : ℤ → ℚ)).mulVecLin)
    fun a => by rw [Submodule.mem_comap, mulVecLin_apply, ← local_approximation_bound.int_mul_vec_cast_rat]; exact (h.2 a).1
  refine le_antisymm (by rintro _ ⟨a, rfl⟩; exact m a) fun a ha => ⟨(N : ℚ)⁻¹ • a, ?_⟩
  have z := local_approximation_bound.eq_zero_of_residue_pairings o (sub_mem (U.smul_mem (N : ℚ) ha) (m a)) fun w hw => by
    have := local_approximation_bound.mem_of_coordinate_closure (W := LinearMap.ker ((Matrix.toLinearMap₂' ℚ (scaled_mul_mem_filtration D.L ℚ)).flip w ∘ₗ
      ((N : ℚ) • LinearMap.id - (v.map (Int.cast : ℤ → ℚ)).mulVecLin))) (fun a => by
        have := (h.2 a).2 w hw
        rw [local_approximation_bound.int_mul_vec_cast_rat] at this
        exact (Matrix.toLinearMap₂'_apply' _ _ _).trans this) a
    exact (Matrix.toLinearMap₂'_apply' _ _ _).symm.trans this
  rw [map_smul, mulVecLin_apply, ← sub_eq_zero.1 z, inv_smul_smul₀ (Nat.cast_ne_zero.2 h.1.ne')]

theorem integral_coordinate_specialization (x : LieHeightHypotheses) (ms : matrix_growth_condition g r e) {b' : ℕ} (pow_100 : ∀ y : B.P r, derivation_order_submodule b y → PolynomialMethods.ReductionCompatible B.E b' (B.image_kernel_factorizations y)) (separating_coordinates_smul : PolynomialMethods.matrix_transform_bounds B.E b' c) (N : ℕ) :
    ∃ 𝒩 : Finset (Set (B.P r)), 𝒩.card ≤ (N + 2) ^ ((2 + e) * ((g + r + (g + r)) * (g + r + (g + r)) * ((g + r + (g + r)) * (g + r + (g + r)))) +
      (2 * c + 2) * (B.E.n * B.E.n)) ∧ ∀ l y, derivation_order_submodule b y → SmallRangeSequence l y → PolynomialExpressionBound l N → mollify_support_and_fderiv l ∈ 𝒩 := by
  classical
  refine ⟨(box (g + r) ((N + 2) ^ e) ×ˢ Fintype.piFinset fun _ : Fin B.E.n × Fin B.E.n => Finset.Icc (-((c * N ^ 2 : ℕ) : ℤ)) (c * N ^ 2 : ℕ)).image
    fun t => {z | z.1 ∈ is_admissible_matrix.MultivariatePolynomialRelations.prime_quotient_substitution_relations t.1 ∧ B.E.SmallRangeSequence (LinearMap.range ((of fun i j => t.2 (i, j)).map (Int.cast : ℤ → ℚ)).mulVecLin) (B.image_kernel_factorizations z)},
    Finset.card_image_le.trans ?_, fun l y q ad ⟨s, N', s1, s2⟩ => ?_⟩
  · rw [Finset.card_product, pow_add, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, pow_mul _ (2 * c + 2),
      Fintype.card_prod, Fintype.card_fin]
    refine Nat.mul_le_mul (differentiable_function_integral_estimate.S.box_mono _ _ _) (Nat.pow_le_pow_left ?_ _)
    have := differentiable_function_integral_estimate.S.exists_uniform_valuation_bound_of_is_algebraic (2 * c) N 2
    have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (N.le_add_right 2) 2)
    rw [mul_assoc] at *
    omega
  obtain ⟨h, h1, h2⟩ := ms _ _ N q.1 ad.1 s
  have n := L.lie_compatible_of_small_range ad.2
  obtain ⟨v, p⟩ := ((x.count_le_succ_height_mul_pi _ _ _ n).2.1 N').1 s2
  have dt : is_admissible_matrix.N.exists_limit_polynomial_system (fun x => (h x.1 x.2.1 x.2.2 : ℂ)) = is_admissible_matrix.exists_uniform_bound_of_small_sq_integral l.1 := (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans h2.symm
  refine Finset.mem_image.2 ⟨(fun x => h x.1 x.2.1 x.2.2, fun x => v x.1 x.2), Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun x =>
    Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast h1 x.1 x.2.1 x.2.2)), Fintype.mem_piFinset.2 fun x => Finset.mem_Icc.2 (abs_le.1
      ((separating_coordinates_smul _ _ _ _ (pow_100 y q) n p _ _).trans (by exact_mod_cast Nat.mul_le_mul_left c (Nat.pow_le_pow_left s1 2))))⟩,
    Set.ext fun z => and_congr ?_ (iff_of_eq (congrArg (B.E.SmallRangeSequence · (B.image_kernel_factorizations z)) (proj_comp_smul_add n p)))⟩
  rw [is_admissible_matrix.MultivariatePolynomialRelations.prime_quotient_substitution_relations, dt]
  exact ⟨fun u => ⟨u.1, ad.1.2.1, u.2⟩, fun u => ⟨u.1, u.2.2⟩⟩

def uniformized_torsion_subgroup (Θ : B.P r → κ → ℂ) (b K : ℕ) : Prop := ∀ (l : B.L r) V (T : Finset (B.P r)), PolynomialMatrix_4.is_relative_polynomial_zero_locus (B.X r) Θ Set.univ b V →
  (∀ p ∈ T, differentiable_function_integral_estimate.witt_coordinate_lift_condition p.1 ∧ PolynomialMethods.ReductionCompatible B.D b p.2 ∧ SmallRangeSequence l p ∧ p ∈ V) → K < T.card →
    ∃ x : ℂ → B.P r, PowerSeriesIntegralModel x ∧ x 0 ∈ T ∧ ∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ SmallRangeSequence l (x t)
def projection_inverse_identities (D : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) (θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ) {w : ℕ} (c₀ : Fin D.n × κ) (j : Fin w → Fin D.n × κ) (s : Fin w → ℂ)
    (Z : is_admissible_matrix.FilteredRationalSection g r M 𝔲) (z : B.P r) : Prop := z.1 ∈ Z.Pol_101 ∩ Z.Z ∧ exists_generators_with_coordinate_ratios D.θ θ z c₀ ≠ 0 ∧ exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios D.θ θ) c₀ z ∘ j = s

variable (a : EmbeddingWeightHypotheses) (x₀ : LieHeightHypotheses) {c₁ : ℝ} {𝒯} (hg : is_admissible_matrix.Num_100 g M c₁ 𝒯) {h_arg_14064} (hb : B.D.Base M θ h_arg_14064)
include a hb
theorem lie_102 (x₀ : LieHeightHypotheses) (exi_119 : relation_witness_polynomial_condition) {K : ℕ} (cn : uniformized_torsion_subgroup (exists_generators_with_coordinate_ratios (co (r := r) M) θ) b K) {W : B.P r → Prop} (h : CompatibleTorsionAction (B.X r) (exists_generators_with_coordinate_ratios (co M) θ) b W) (l : B.L r)
    (matrix_reduction_of_auxiliary_bounds : {z ∈ mollify_support_and_fderiv l | W z}.Countable) (T : Finset (B.P r)) (hT : ∀ p ∈ T, derivation_order_submodule b p ∧ SmallRangeSequence l p ∧ W p) : T.card ≤ K := by
  obtain ⟨P, ι, _, U, h1, h2, h3⟩ := h
  refine not_lt.1 fun k => ?_
  have m := fun p o => (h3 p (support_subset_domain (hT p o).2.1)).1 (hT p o).2.2
  obtain ⟨x, x1, deformed_anticommutator, cubic_parameter_bound⟩ := cn l _ T h1.mat_100 (fun p o => ⟨(hT p o).1.1, (hT p o).1.2, (hT p o).2.1, support_subset_domain (hT p o).2.1, (m p o).1⟩) k
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, -, y2, -⟩ := exists_local_witt_lift x₀ exi_119 x1 (P := fun z => z ∈ mollify_support_and_fderiv l ∧ W z) (by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos, eventually_all.2 fun k => (h2 k).ev
      (fun i => (is_admissible_matrix.N.differentiable_coordinate_germ a.b x1.1 M i.1).mul (differentiable_theta_germ x1 hb i.2)) (modular_coordinate_mem x1) ((m _ deformed_anticommutator).2 k)] with t t1 t2
    exact ⟨(cubic_parameter_bound t t1).2, (h3 _ (cubic_parameter_bound t t1).1.1).2 ⟨(cubic_parameter_bound t t1).1.2, t2⟩⟩)
  obtain ⟨t, t1, t2⟩ := mixed_anticommutator_eq_scaled_delta.2.2.2
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  exact t2 (chart_injective_on_domain x₀ (modular_coordinate_mem mixed_anticommutator_eq_scaled_delta t t1) (modular_coordinate_mem mixed_anticommutator_eq_scaled_delta 0 z0) (funext fun i => (matrix_reduction_of_auxiliary_bounds.image fun z => smooth_transition_chain_rule z i).isTotallyDisconnected _
    (Set.image_subset_iff.2 fun t w => ⟨_, y2 t w, rfl⟩) ((convex_ball _ _).isPreconnected.image _ (differentiable_germ_transition mixed_anticommutator_eq_scaled_delta i).continuousOn)
    ⟨t, t1, rfl⟩ ⟨0, z0, rfl⟩))
include hg
theorem exists_homogeneous_elimination_1 {γ δ} (u : γ ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M) (v : δ ∈ B.D.norm_kronecker_eq_mul M) {z : B.P r} (m : z ∈ B.X r) (m' : aeval_preserves_congruence γ δ z ∈ B.X r) :
    HomogeneousEliminationData (exists_generators_with_coordinate_ratios (co M) θ z) (exists_generators_with_coordinate_ratios (co M) θ (aeval_preserves_congruence γ δ z)) :=
  homogeneous_elimination_sum ((((a.b.adm_100 g r M _ _ hg).mem _).1 u).2 _ m.1) ((hb.sep _ m.2 _ m'.2).2 ⟨δ, v, rfl⟩)
section
variable {D : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲} {w : ℕ} (c₀ : Fin D.n × κ) (j : Fin w → Fin D.n × κ) (s : Fin w → ℂ) {Z : is_admissible_matrix.FilteredRationalSection g r M 𝔲}
  (d1 : ∀ i, (D.α i).degree < b) (d2 : ∀ i, (Z.β' i).degree < b)
include d1 d2
theorem projection_identity_of_ratios : CompatibleTorsionAction (B.X r) (exists_generators_with_coordinate_ratios (co M) θ) b (projection_inverse_identities D θ c₀ j s Z) := by
  have n : ∀ z ∈ B.X r, co M z.1 ≠ 0 ∧ θ z.2 ≠ 0 := fun z m => ⟨is_admissible_matrix.C.coeff_ne_zero_of_det_transform (a.b.adm_100 g r M _ _ hg) m.1, hb.model.ne _ m.2⟩
  refine ⟨fun z => ∀ o, Sum.elim (fun i z => exists_generators_with_coordinate_ratios D.θ θ z (j i) = s i * exists_generators_with_coordinate_ratios D.θ θ z c₀)
      (fun i (z : B.P r) => is_admissible_matrix.compare_compatible_matrix_images Z.β (co M z.1) i = is_admissible_matrix.compare_compatible_matrix_images Z.β' (co M z.1) i) o z, _, inferInstance,
    Sum.elim (fun (_ : Unit) z => exists_generators_with_coordinate_ratios D.θ θ z c₀ = 0) (Sum.elim (fun i z => is_admissible_matrix.compare_compatible_matrix_images Z.β (co M z.1) i = 0)
      fun i z => is_admissible_matrix.compare_compatible_matrix_images Z.β' (co M z.1) i = 0), integral_matrix_candidates.all ?_, ?_, fun z m => ?_⟩
  · rintro (i | i)
    · refine (bilinear_span_mem n (isHomogeneous_monomial 1 (D.hom (j i).1 c₀.1).1) ((isHomogeneous_monomial 1 rfl).C_mul (s i)) (d1 c₀.1)
        (j i).2 c₀.2).congr fun z _ => ?_
      rw [map_mul, eval_C, ← monomial_formula_reindex, ← monomial_formula_reindex, mul_assoc]; rfl
    · refine (eval_eq_of_local_uniqueness n (isHomogeneous_monomial 1 (Z.deg i)) (isHomogeneous_monomial 1 rfl) (d2 i)).congr fun z _ => ?_
      rw [← monomial_formula_reindex, ← monomial_formula_reindex]; rfl
  · rintro (i | i | i)
    · refine (bilinear_span_mem n (isHomogeneous_monomial 1 rfl) (isHomogeneous_zero _ _ _) (d1 c₀.1) c₀.2 c₀.2).congr fun z _ => ?_
      rw [map_zero, zero_mul, ← monomial_formula_reindex]; rfl
    · refine (eval_eq_of_local_uniqueness n (isHomogeneous_monomial 1 (Z.deg i)) (isHomogeneous_zero _ _ _) (d2 i)).congr fun z _ => ?_
      rw [map_zero, ← monomial_formula_reindex]; rfl
    · refine (eval_eq_of_local_uniqueness n (isHomogeneous_monomial 1 rfl) (isHomogeneous_zero _ _ _) (d2 i)).congr fun z _ => ?_
      rw [map_zero, ← monomial_formula_reindex]; rfl
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨⟨a1, a2⟩, a3, le_one_sub_inv_mul⟩ => ⟨⟨fun i => (div_eq_iff a3).1 (congrFun le_one_sub_inv_mul i), congrFun a2.2⟩, fun _ => a3, fun i => (a1.2 i).1,
    fun i => (a1.2 i).2⟩, fun ⟨⟨a1, a2⟩, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ => ⟨⟨⟨m.1, fun i => ⟨le_one_sub_inv_mul i, iterate_two_pow_le_ack i⟩⟩, m.1, funext a2⟩, a3 (),
      funext fun i => (div_eq_iff (a3 ())).2 (a1 i)⟩⟩
theorem countable_projection_fiber {S : Set (B.P r)} (product_mem_shifted_level : S ⊆ B.X r)
    (hc : (exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios D.θ θ) c₀ '' {τ ∈ S | exists_generators_with_coordinate_ratios D.θ θ τ c₀ ≠ 0 ∧ exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios D.θ θ) c₀ τ ∘ j = s}).Countable) :
    {z ∈ S | projection_inverse_identities D θ c₀ j s Z z}.Countable := by
  refine (hc.biUnion (t := fun x _ => {T ∈ B.X r | projection_inverse_identities D θ c₀ j s Z T ∧ exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios D.θ θ) c₀ T = x}) fun x _ => ?a).mono ?b
  case b => exact fun T h => Set.mem_iUnion₂.2 ⟨_, ⟨T, ⟨h.1, h.2.2⟩, rfl⟩, product_mem_shifted_level h.1, h.2, rfl⟩
  rcases Set.eq_empty_or_nonempty {T ∈ B.X r | projection_inverse_identities D θ c₀ j s Z T ∧ exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios D.θ θ) c₀ T = x} with e | ⟨T₁, a0, a1, rfl⟩
  · rw [e]; exact Set.countable_empty
  have := finite_polynomial_value_bound (B := B) (r := r)
  refine ((Set.countable_univ (α := SiegelGeometry.GermExpressionBound (g + r) × matrix_transformation_group B.D.n)).image2 ((a.b.matrix_admissibility g r M _ _ hg 𝔲 D).2 Z T₁.1 a1.1.1).2.1
    fun γ T => aeval_preserves_congruence γ.1 γ.2 (T, T₁.2)).mono fun T ⟨a3, a2, e⟩ => ?_
  obtain ⟨p1, p2⟩ := ArithmeticMatrix.M.elimination_of_nonzero_pairing (u := D.θ T₁.1) (u' := D.θ T.1) (v := θ T₁.2) (v' := θ T.2) ⟨exists_generators_with_coordinate_ratios D.θ θ T c₀ / exists_generators_with_coordinate_ratios D.θ θ T₁ c₀,
    div_ne_zero a2.2.1 a1.2.1, funext fun k => ((div_eq_iff a2.2.1).1 (congrFun e k)).trans (by
      simp only [exists_intermediate_field_with_indep_generators, Pi.smul_apply, smul_eq_mul, exists_generators_with_coordinate_ratios, sum_vanishes_iff_on_uniqueness_sets]; ring)⟩ (Function.ne_iff.2 ⟨c₀, a2.2.1⟩)
  obtain ⟨γ, evr_100, T', blm_100, def_100⟩ := (D.sep _ a0.1 _ a3.1).1 p1
  obtain ⟨δ, par_102, auxiliary_height_bound⟩ := (hb.sep _ a0.2 _ a3.2).1 p2
  obtain rfl : T = aeval_preserves_congruence γ δ (T', T₁.2) := Prod.ext def_100 auxiliary_height_bound
  exact ⟨(γ, δ), trivial, T', ⟨blm_100, (((projection_identity_of_ratios a hg hb c₀ j s d1 d2).exists_bounded_integral_realization (z := (T', T₁.2)) ⟨blm_100.1, a0.2⟩ a3
    (exists_homogeneous_elimination_1 a hg hb evr_100 par_102 ⟨blm_100.1, a0.2⟩ a3)).2 a2).1.2⟩, rfl⟩
end

variable (height_bound_of_valuation_bounds : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (h3 : 3 ∣ M) (red : ∀ z ∈ B.X r, ∃ γ, laurent_series_compatible γ ∧ ∃ δ ∈ B.D.norm_kronecker_eq_mul 3, derivation_order_submodule b (aeval_preserves_congruence γ δ z))
  {G : Finset (SiegelGeometry.GermExpressionBound (g + r) × matrix_transformation_group B.D.n)} (hG : ∀ γ, laurent_series_compatible γ → ∀ δ ∈ B.D.norm_kronecker_eq_mul 3, ∃ t ∈ G, laurent_series_compatible t.1 ∧ t.2 ∈ B.D.norm_kronecker_eq_mul 3 ∧
    t.1⁻¹ * γ ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M ∧ t.2⁻¹ * δ ∈ B.D.norm_kronecker_eq_mul M) {𝒩 : Finset (Set (B.P r))} (h_arg_9084 : ∀ l y, derivation_order_submodule b y → SmallRangeSequence l y → PolynomialExpressionBound l N → mollify_support_and_fderiv l ∈ 𝒩)
include x₀ height_bound_of_valuation_bounds l1 red hG h_arg_9084
theorem isi_100 {S : Set (B.P r)} (h : BoundedCoefficientFamily M S N) {q : B.P r} (hq : q ∈ S) : ∃ t ∈ G, ∃ l y, laurent_series_compatible t.1 ∧ t.2 ∈ B.D.norm_kronecker_eq_mul 3 ∧ mollify_support_and_fderiv l ∈ 𝒩 ∧ derivation_order_submodule b y ∧
    SmallRangeSequence l y ∧ HomogeneousEliminationData (exists_generators_with_coordinate_ratios (co M) θ q) (exists_generators_with_coordinate_ratios (co M) θ (aeval_preserves_congruence t.1⁻¹ t.2⁻¹ y)) ∧ S = PeriodDomainRepresentation.mem_of_iterate_smul_relation M (aeval_preserves_congruence t.1⁻¹ t.2⁻¹ '' mollify_support_and_fderiv l) := by
  have L := (l1 g r B).2
  have wd : ∀ l x, SmallRangeSequence l x → analytic_sequence_of_auxiliary_hypotheses l x = mollify_support_and_fderiv l := fun l x h => Set.ext ((L l x).1 h).2
  have mm : ∀ {γ δ}, γ ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M → δ ∈ B.D.norm_kronecker_eq_mul M → ∀ p ∈ B.X r, aeval_preserves_congruence γ δ p ∈ B.X r := fun u v p h =>
    ⟨is_admissible_matrix.matrix_action_mem_of_maps_le a.G a.l (is_admissible_matrix.germ_computable_of_mem a.l u) h.1, RationalBoxApproximation.matrix_action_mem_of_maps_le x₀.lv v h.2⟩
  obtain ⟨l, x, a₀, z, rfl⟩ := h
  rw [wd l x a₀] at hq ⊢
  obtain ⟨ε, e1, ε', e2, x, ad, rfl⟩ := hq
  obtain ⟨γ, i, δ, d, aeval_eq_zero_iff_of_prime_relation⟩ := red x (support_subset_domain ad)
  obtain ⟨_, -, -, -, t⟩ := (height_bound_of_valuation_bounds g r B).1 γ i δ d
  obtain ⟨l', -, -, t1, t2⟩ := t l
  obtain ⟨-, matrix_submodule_bound_combined, integral_base_of_positive_level, -⟩ := t2 x ((L l x).1 ad).1
  rw [wd l x ad, wd l' _ (matrix_submodule_bound_combined ad)] at integral_base_of_positive_level
  obtain ⟨t, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, h_loc_20248⟩ := hG γ i δ d
  refine ⟨t, u1, l', aeval_preserves_congruence γ δ x, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, h_arg_9084 _ _ aeval_eq_zero_iff_of_prime_relation (matrix_submodule_bound_combined ad) (t1 N z), aeval_eq_zero_iff_of_prime_relation, matrix_submodule_bound_combined ad, ?_, ?_⟩
  · rw [← paired_matrix_action_mul a i (is_admissible_matrix.admissible_inv a.l mem_subfield_of_algebraic_sequence) _ _ (support_subset_domain ad)]
    exact div_eq_of_homogeneous_elimination_1 (polarization_symm (exists_homogeneous_elimination_1 a hg hb e1 e2 (support_subset_domain ad) (mm e1 e2 _ (support_subset_domain ad)))) (exists_homogeneous_elimination_1 a hg hb u4 h_loc_20248 (support_subset_domain ad) (mm u4 h_loc_20248 _ (support_subset_domain ad)))
  · rw [← integral_base_of_positive_level, Set.image_image, Set.image_congr fun y (h : y ∈ mollify_support_and_fderiv l) => (paired_matrix_action_mul a i (is_admissible_matrix.admissible_inv a.l mem_subfield_of_algebraic_sequence) _ _ (support_subset_domain h)).symm]
    refine Set.Subset.antisymm ((orbit_locus_mono fun y hy => ?_).trans (relation_closure_subset a ?_)) ((orbit_locus_mono ?_).trans (relation_closure_subset a support_subset_domain))
    · exact ⟨_, inv_mem u4, _, inv_mem h_loc_20248, _, ⟨y, hy, rfl⟩, (exists_monomial_phase_transform a (is_admissible_matrix.germ_computable_of_mem a.l u4) _ (support_subset_domain hy)).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact mm u4 h_loc_20248 _ (support_subset_domain hy)
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, u4, _, h_loc_20248, y, hy, rfl⟩

theorem bounded_family_card_le : {S : Set (B.P r) | is_subalgebra_orbit_image M 𝔲 S ∧ BoundedCoefficientFamily M S N}.ncard ≤ G.card * 𝒩.card := by
  classical
  rw [← Finset.card_product]
  refine le_trans (Set.ncard_le_ncard (fun S h => ?_) (Finset.finite_toSet _)) ((Set.ncard_coe_finset _).trans_le
    (Finset.card_image_le (f := fun x => PeriodDomainRepresentation.mem_of_iterate_smul_relation M (aeval_preserves_congruence x.1.1⁻¹ x.1.2⁻¹ '' x.2))))
  obtain ⟨l, T, ad, -, e⟩ := id h.2
  obtain ⟨t, a1, l, -, -, -, a2, -, -, -, a3⟩ := isi_100 a x₀ hg hb height_bound_of_valuation_bounds l1 red hG h_arg_9084 h.2
    (e.ge (mem_orbit_closure_of_mem (((((l1 g r B).2 l T).1 ad).2 T).2 ad)))
  exact Finset.mem_image.2 ⟨(t, mollify_support_and_fderiv l), Finset.mem_product.2 ⟨a1, a2⟩, a3.symm⟩

theorem bounded_family_coordinate_estimate (exi_119 : relation_witness_polynomial_condition) {K w : ℕ} (cn : uniformized_torsion_subgroup (exists_generators_with_coordinate_ratios (co (r := r) M) θ) b K) (D : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) (d1 : ∀ i, (D.α i).degree < b) (d3 : 1 < b)
    {S : Set (B.P r)} (cl : SiegelGeometry.F.Closed_1 (B.X r) (SiegelGeometry.F.exists_valuation_comparison_family (exists_generators_with_coordinate_ratios D.θ θ)) S) (h : BoundedCoefficientFamily M S N) (c₀ : Fin D.n × κ) (j : Fin w → Fin D.n × κ)
    (s : Fin w → ℂ) (hc : (exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios D.θ θ) c₀ '' {τ ∈ S | exists_generators_with_coordinate_ratios D.θ θ τ c₀ ≠ 0 ∧ exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios D.θ θ) c₀ τ ∘ j = s}).Countable)
    (Q : Finset (B.P r)) (h1 : ∀ p ∈ Q, p ∈ S ∧ exists_generators_with_coordinate_ratios D.θ θ p c₀ ≠ 0 ∧ exists_intermediate_field_with_indep_generators (exists_generators_with_coordinate_ratios D.θ θ) c₀ p ∘ j = s)
    (h2 : ∀ p ∈ Q, ∀ q ∈ Q, HomogeneousEliminationData (exists_generators_with_coordinate_ratios D.θ θ p) (exists_generators_with_coordinate_ratios D.θ θ q) → p = q) :
    Q.card ≤ K * (Fintype.card (analytic_index_space r → SiegelGeometry.FiniteRelationWitnesses g M) * (G.card * 𝒩.card)) := by
  classical
  have combine_algebra_blocks := a.b.adm_100 g r M _ _ hg
  choose Z map_zeta_ratio_inv_action determinant_product_equations_of_fintype using is_admissible_matrix.C.mem_polynomial_atlas_of_nonzero (g := g) (M := M) D.symm
  have d2 : ∀ o i, ((Z o).β' i).degree < b := fun o i => (map_zeta_ratio_inv_action o i).trans_lt d3
  obtain ⟨n, hn⟩ := is_admissible_matrix.C.exists_common_degree D
  have key : ∀ p : Q, ∃ o, ∃ t ∈ G, ∃ l y, laurent_series_compatible t.1 ∧ t.2 ∈ B.D.norm_kronecker_eq_mul 3 ∧ mollify_support_and_fderiv l ∈ 𝒩 ∧ derivation_order_submodule b y ∧ SmallRangeSequence l y ∧
      S = PeriodDomainRepresentation.mem_of_iterate_smul_relation M (aeval_preserves_congruence t.1⁻¹ t.2⁻¹ '' mollify_support_and_fderiv l) ∧ projection_inverse_identities D θ c₀ j s (Z o) (aeval_preserves_congruence t.1⁻¹ t.2⁻¹ y) ∧
        HomogeneousEliminationData (exists_generators_with_coordinate_ratios D.θ θ p) (exists_generators_with_coordinate_ratios D.θ θ (aeval_preserves_congruence t.1⁻¹ t.2⁻¹ y)) := fun ⟨p, hp⟩ => by
    obtain ⟨a1, a2, a3⟩ := h1 p hp
    have m := closed_subset cl a1
    choose o ho using (combine_algebra_blocks.off p.1 m.1).2
    obtain ⟨def_100, -, -, _, -, par_102⟩ := (a.b.matrix_admissibility g r M _ _ hg 𝔲 D).2 _ p.1 (determinant_product_equations_of_fintype o p.1 m.1 ho)
    obtain ⟨-, -, -, power_growth_estimate_of_le_pow⟩ := ((a.l.module_condition_1 g r).2.2 p.1 m.1).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ : ∃ q ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) p.1, q ∈ (Z o).Z :=
      ⟨_, power_growth_estimate_of_le_pow.ge ⟨_, (par_102.self_of_nhdsWithin m.1).1, rfl⟩, (par_102.self_of_nhdsWithin m.1).2⟩
    have matrix_bound_of_auxiliary_estimates : HomogeneousEliminationData (exists_generators_with_coordinate_ratios D.θ θ p) (exists_generators_with_coordinate_ratios D.θ θ (q, p.2)) :=
      homogeneous_elimination_sum ((D.sep _ m.1 q bracket_quadratic_form_le.1).2 (is_admissible_matrix.mem_orbit_closure_of_mem _ bracket_quadratic_form_le)) ⟨1, one_ne_zero, (one_smul _ _).symm⟩
    obtain ⟨t, ht, l, y, i, d, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2, h_loc_9460⟩ := isi_100 a x₀ hg hb height_bound_of_valuation_bounds l1 red hG h_arg_9084 h (mem_of_closed_of_elimination cl a1 (b := (q, p.2)) ⟨bracket_quadratic_form_le.1, m.2⟩ matrix_bound_of_auxiliary_estimates)
    have m' : aeval_preserves_congruence t.1⁻¹ t.2⁻¹ y ∈ B.X r := closed_subset cl (h_loc_9460.ge (mem_orbit_closure_of_mem ⟨y, h_le_4472, rfl⟩))
    obtain ⟨h_loc_14151, h_loc_15686⟩ := ArithmeticMatrix.M.elimination_of_nonzero_pairing distinguished_value_2 (coordinate_product_ne_zero (is_admissible_matrix.C.coeff_ne_zero_of_det_transform combine_algebra_blocks m'.1) (hb.model.ne _ m'.2))
    refine ⟨o, t, ht, l, y, i, d, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, h_loc_9460, ((projection_identity_of_ratios a hg hb c₀ j s d1 (d2 o)).exists_bounded_integral_realization (z := (q, p.2)) ⟨bracket_quadratic_form_le.1, m.2⟩ m' distinguished_value_2).1
      ⟨⟨def_100 bracket_quadratic_form_le, definable_formula_exists_arrays⟩, ?_⟩, div_eq_of_homogeneous_elimination_1 matrix_bound_of_auxiliary_estimates (homogeneous_elimination_sum (is_admissible_matrix.C.compatible_images_preserve_relation hn h_loc_14151) h_loc_15686)⟩
    obtain ⟨t, t0, e⟩ := matrix_bound_of_auxiliary_estimates
    refine ⟨by rw [e]; exact mul_ne_zero t0 a2, Eq.trans (funext fun k => ?_) a3⟩
    simp only [Function.comp, exists_intermediate_field_with_indep_generators, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ t0]
  choose o t shifted_commutator_sandwich_eq_zero l y mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq connected_invariant_open_comparison card_orthogonal_set_le differential_generating_system_seven differential_generating_system_2 differential_generating_system using key
  rw [← Fintype.card_coe Q, ← Finset.card_univ (α := Q), ← Finset.card_univ (α := analytic_index_space r → SiegelGeometry.FiniteRelationWitnesses g M), ← Finset.card_product,
    ← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun p => (o p, t p, mollify_support_and_fderiv (l p))) (fun p _ => Finset.mem_product.2
    ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨shifted_commutator_sandwich_eq_zero p, scaled_product_le_scaled_sq p⟩⟩) K fun x _ => not_lt.1 fun hC => ?_
  obtain ⟨p₁, U, hC, hU⟩ : ∃ (p₁ : Q) (U : Finset Q), K < U.card ∧ ∀ p ∈ U, o p = o p₁ ∧ t p = t p₁ ∧ mollify_support_and_fderiv (l p) = mollify_support_and_fderiv (l p₁) := by
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hC)
    exact ⟨p₁, _, hC, fun p hp => by
      simpa only [Prod.mk.injEq] using (Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp₁).2.symm⟩
  have i := is_admissible_matrix.admissible_inv a.l (mul_106 p₁)
  have matrix_reduction_of_auxiliary_bounds := (countable_projection_fiber a hg hb c₀ j s d1 (d2 (o p₁)) (closed_subset cl) hc).image (aeval_preserves_congruence (B := B) (t p₁).1⁻¹⁻¹ (t p₁).2⁻¹⁻¹)
  replace matrix_reduction_of_auxiliary_bounds : {z ∈ mollify_support_and_fderiv (l p₁) | projection_inverse_identities D θ c₀ j s (Z (o p₁)) (aeval_preserves_congruence (t p₁).1⁻¹ (t p₁).2⁻¹ z)}.Countable := by
    refine matrix_reduction_of_auxiliary_bounds.mono fun z u => ?_
    exact ⟨_, ⟨(differential_generating_system_seven p₁).ge (mem_orbit_closure_of_mem ⟨z, u.1, rfl⟩), u.2⟩, exists_monomial_phase_transform a i _ (support_subset_domain u.1)⟩
  have := lie_102 a hb x₀ exi_119 cn ((projection_identity_of_ratios a hg hb c₀ j s d1 (d2 (o p₁))).pull (homogeneous_gluing_base_change a x₀ hg.field_tower_polynomial_criterion.1 (dvd_trans ⟨2, rfl⟩ hg.field_tower_polynomial_criterion.2.1) hb i
    (inv_mem (ad_mul_vec_eq_inclusion_mul_ad_mul_projection p₁)))) (l p₁) matrix_reduction_of_auxiliary_bounds (U.image y)
    (Finset.forall_mem_image.2 fun p hp => ⟨connected_invariant_open_comparison p, (hU p hp).2.2.le (card_orthogonal_set_le p), by rw [← (hU p hp).1, ← (hU p hp).2.1]; exact differential_generating_system_2 p⟩)
  rw [Finset.card_image_of_injOn fun p hp p' hp' e => Subtype.ext (h2 _ p.2 _ p'.2 (div_eq_of_homogeneous_elimination_1 (differential_generating_system p) (by
    rw [e, (hU p hp).2.1, ← (hU p' hp').2.1]; exact polarization_symm (differential_generating_system p'))))] at this
  omega
end ArithmeticAlgebra.ideal_tuple_condition
