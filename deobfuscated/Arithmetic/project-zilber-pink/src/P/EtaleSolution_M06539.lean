import P.ExistsCommonValuationDenominator_M46895
import P.ExistsBoundedEliminantOfInvariantFamil_M17148

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.ArithmeticPlaces
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration RankedValueSpace.K RankedValueSpace.X PolynomialIdeal_4 IsLocalRing
open PrimeIdealDerivations (aeval_eq_zero_iff_linear_tests valuation_endomorphism_of_eq valuation_endomorphism_condition_symm valuation_endomorphism_trans valuation_condition_mul_left valuation_condition_mul_right weight_matrix_splits_filtration weight_splitting_map finite_type_countable_fibre_relations)
open Lie (ProductFieldAutomorphism)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses Over)
open growth_subalgebra (G T)
open Ideal (mem_span_singleton mem_span_singleton_self)

variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p}
theorem valuation_endomorphism_level_one {n k : ℕ} {A : Type} [CommRing A] {g h : transform_compatible n A} (com_109 : 0 < k) (c : val_166 p k g h) : val_166 p 1 g h :=
  fun i j => Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ com_109) (c i j)
theorem swap {N : Type} [Monoid N] {h t s c c' : N} (u : IsUnit (s * c')) (a : h * s * c' = s) (b : s * c = t * s) (d : c * c' = c' * c) :
    h * t = t * h := u.mul_right_cancel (by
  rw [mul_assoc t, ← mul_assoc h, a, mul_assoc, ← mul_assoc t, ← b, mul_assoc, d, ← mul_assoc, ← mul_assoc, a])
theorem eq_of_weighted_matrix_eq {g h : valuation_polynomial_data_1 e} (u : bounded_weighted_family_estimate e g = bounded_weighted_family_estimate e h) : g = h := Matrix.map_injective cancel_mapped_family u
theorem diagonal_weight_intertwining {t} (h : t ∈ T e.H ⊤) (d) : t * bounded_weighted_family_estimate e (diagonal d : valuation_polynomial_data_1 e) = bounded_weighted_family_estimate e (diagonal d) * t := by
  obtain ⟨_, rfl⟩ := growth_subalgebra.exists_diagonal_of_mem h
  rw [show bounded_weighted_family_estimate e (diagonal d) = _ from diagonal_map (map_zero (eval_complexity_bound e)), commute_diagonal]
theorem matrix_eq_weighted_transform_mul {R : Type} [CommRing R] {x : R →+* e.W} {g : transform_compatible e.s.N R} {E E' : OrthogonalTripotentDecomposition e} (h : E' = (g.map (e.ι.comp x)).map e.w.V.subtype * E) :
    E' = bounded_weighted_family_estimate e (g.map x) * E := h.trans (congrArg (· * E) (Matrix.ext fun _ _ => rfl))
theorem BoundedAdicLifting.split_frame_polynomial_bound (κ : BoundedAdicLifting e) (wei_130 : growth_subalgebra.witt_coordinate_lift_condition) (homogeneous_triple_comparison : local_number_field_condition_2) (norm_lt_one_of_trace_bounds : ring_filtration_prime_polynomial_condition) {F t S α L} {a : OrthogonalParitySystem e L} {ξ y E} {ε : valuation_polynomial_data_1 e} (f : SplitInvariantFrame e F) (ht : t ∈ T e.H ⊤)
    (al : integral_matrix_polynomial_bound.ThetaRelationEmbedding D e.r 3 S α) (ha : a ∈ e.𝒜 L) (o : a.power_series_evaluation_condition ξ y E) (b : ProductFieldAutomorphism e.H.L ε) (u : bounded_weighted_family_estimate e ε * E * intermediate_field_of_polynomial_hypotheses α = t * bounded_weighted_family_estimate e F) : integral_transform_condition e.H ε := by
  obtain ⟨⟨j, h⟩, q, -⟩ := al
  obtain ⟨g₁, m₁, e₁⟩ := B.exists_intertwining_group_element norm_lt_one_of_trace_bounds e (B.mem_fixed_span_iff.1 (B.mem_grid_of_cartier κ.binary_cubic_covariant_holds wei_130 homogeneous_triple_comparison (skew_adjoint_mem_fiber h) (q := ⟨⟨3, Nat.prime_three⟩, κ.binary_cubic_covariant_holds.ne⟩) (j := 1)
    one_lt_two fun i j => by
      rw [pow_one, ← endpoint_order_one]
      exact matrix_congruent_of_equiv e.matrix_specialization_of_nonzero_coord.1 q i j ⟨⟨3, Nat.prime_three⟩, fun c => e.add_le_mul_add_div (Eq.dvd (Eq.symm c))⟩)) o
  obtain ⟨g₀, m₀, e₀⟩ := f.split_frame_polynomial_bound _ a ha _ _ E o
  have : bounded_weighted_family_estimate e ε * g₁ = t * g₀⁻¹ := analytic_growth_of_local_bounds o (by
    rw [Matrix.mul_assoc, ← e₁, ← Matrix.mul_assoc, u, e₀, ← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (dyadic_weighted_fiber_estimate (κ.graded_generators_of_bounded.product_automorphism_of_fixed_vectors m₀).1)]
    rfl)
  refine κ.finite_condition_of_canonical_heights (κ.exists_column_choice_for_det_product b ?_)
  rw [← mul_nonsing_inv_cancel_right g₁ (bounded_weighted_family_estimate e ε) (dyadic_weighted_fiber_estimate (κ.graded_generators_of_bounded.product_automorphism_of_fixed_vectors m₁).1), this]
  exact mul_mem (mul_mem (growth_subalgebra.mem_group_of_mem_torus ht) (inv_mem_and_mul_inv κ.graded_generators_of_bounded m₀)) (inv_mem_and_mul_inv κ.graded_generators_of_bounded m₁)

def EtaleSolution {X : Prop} {S : scale_growth_condition} (_ : X = IntegralMatrixHypotheses S) (e : RationalMatrixAlgebraConditions D 𝒞 p) : Prop := S e
variable {M k : ℕ} {a : OrthogonalParitySystem e (3 * M)} {φ : a.R →+* a.R} {U J : weighted_degree e} {S : RootCorootAxioms D.n} {F : Matrix (Fin e.s.N) (Fin D.n) e.W} {t₀ : transform_compatible e.s.N ℂ}
  {y : complex_coordinate_condition D.n ℝ} {E : OrthogonalTripotentDecomposition e} {P : valuation_polynomial_data_1 e}
def uniform_projective_property (I : complex_power_series_subring a J φ k) (S : RootCorootAxioms D.n) (E₀ : OrthogonalTripotentDecomposition e) : Set (J.S →+* e.W) := {z | z ∈ J.FilteredRationalSection ∧ ∃ α E ε, integral_matrix_polynomial_bound.ThetaRelationEmbedding D e.r 3 S α ∧
  a.power_series_evaluation_condition ((e.ι.comp z).comp I.x) (trdeg_of_independent_coordinate_polynomials α D.y₀) E ∧ bounded_weighted_family_estimate e ε * E * intermediate_field_of_polynomial_hypotheses α = E₀ ∧ val_166 p k (I.e.map z) ε}
namespace BoundedAdicLifting
variable (κ : BoundedAdicLifting e)
include κ
theorem ana_101 : p ≠ 2 := by have := κ.binary_cubic_covariant_holds; omega
theorem exists_ring_model_of_galois_rat_func (wei_130 : growth_subalgebra.witt_coordinate_lift_condition) (homogeneous_triple_comparison : local_number_field_condition_2) (norm_lt_one_of_trace_bounds : ring_filtration_prime_polynomial_condition) (el : polynomial_integrality_principle) (eps : mv_polynomial_integrality_condition_1) (eval_sum_smul_basis : analytic_polynomial_family_condition_2) (spe_100 : mv_polynomial_integrality) (nb : EtaleSolution (rfl : mul_pair_matrix_eq_mul_single = IntegralMatrixHypotheses _) e) (f : SplitInvariantFrame e F)
    (ht₀ : t₀ ∈ T e.H ⊤) (r : ArithmeticProjectorData e (t₀ * bounded_weighted_family_estimate e F)) (scaled_observable_family : M.Coprime p) (ha : a ∈ e.𝒜 _) (affine_lie_morphism_of_torsion_fixed : integral_matrix_polynomial_bound.Lift a φ) (rk : integral_matrix_polynomial_bound.root_coroot_compatibility D.y₀ e.𝔱 S)
    (hy : y ∈ D.analytic_sequence_of_auxiliary_hypotheses S D.y₀) {x₀} (o : a.power_series_evaluation_condition (e.ι.comp x₀) y E) (hP : transform_compatible_at e a e.valuation_ring_endomorphism x₀ P) (semiring_polynomial : RingBifiltration e.H e.μ P) (k : ℕ) :
    ∃ (U J : weighted_degree e) (I : complex_power_series_subring a J φ k) (ϖ : U.S →+* J.S), ∃ x, ∃ z ∈ J.FilteredRationalSection, UniversalFiniteLift I ϖ x ∧ ScaleDominates a J I.x ∧ z.comp I.x = x₀ ∧
      ∀ b, (∀ z ∈ uniform_projective_property I S (t₀ * bounded_weighted_family_estimate e F), (p : e.W) ∣ z b) → (p : e.W) ∣ z b := by
  have w := exists_nonarchimedean_approximation κ.exists_bounded_degree_coefficients e.toLoc
  obtain ⟨-, ⟨U₀, x', n₀, un⟩, polynomial_bound_by_sixth_power⟩ := nb M scaled_observable_family a ha
  obtain ⟨y₁, ⟨rfl, s₁⟩, -⟩ := un _ (.id _) x₀ κ.ad_mul_vec_decomposition.2 ⟨_, _, _, o, fun c _ => ⟨x₀ c, rfl, rfl⟩⟩
  obtain ⟨U, π₁, hm, h_loc_8808, -, -, un⟩ := (eval_sum_smul_basis p _ _ U₀ w).2.2.2.2.1 (exists_open_root_multiplicity_bound e.H e.μ ((e.Φ a φ).map x'))
  obtain ⟨y₀, rfl, -⟩ := un _ y₁ κ.ad_mul_vec_decomposition.2 (polynomial_expression_map y₁ ▸ PrimeIdealDerivations.is_unit_multiplicity_bound_map w.1 κ.ad_mul_vec_decomposition κ.ana_101 (MonotoneOrbitBounds.affine_relations_of_lift e ha affine_lie_morphism_of_torsion_fixed) (κ.controlled_fiber_map_of_oscillation ha κ.ad_mul_vec_decomposition κ.has_lift hP affine_lie_morphism_of_torsion_fixed)
    (is_unit_of_bifiltration_1 (weight_add_degree_le e.toHomogeneousMonomialCircuit) κ.ad_mul_vec_decomposition.1 (κ.differential_bound_of_compatible ha κ.ad_mul_vec_decomposition κ.has_lift hP) semiring_polynomial))
  have pull : ∀ {U V : weighted_degree e} {x π}, ScaleDominates a U x → SurjectiveParabolicLieEndomorphism U V π → ScaleDominates a V (RingHom.comp π x) := fun h k =>
    ⟨fun i => (congrArg _ (h.1 i)).trans (k.2 i), fun z u => h.2 (z.comp _) ((k.sec_103 z).trans u)⟩
  have n₁ := pull n₀ hm
  have s₀ : y₀ ∈ U.FilteredRationalSection := (hm.sec_103 y₀).symm.trans s₁
  obtain ⟨-, exi_145, residue_approximation_of_discrete_norm⟩ := polynomial_bound_by_sixth_power U _ n₁
  obtain ⟨J, I, ϖ, residue_approximation_of_discrete_norm⟩ := residue_approximation_of_discrete_norm φ k affine_lie_morphism_of_torsion_fixed (polynomial_expression_map π₁ ▸ h_loc_8808 :)
  rw [RingHom.comp_assoc] at o ⊢
  generalize π₁.comp x' = x at o n₁ exi_145 residue_approximation_of_discrete_norm ⊢
  have reindex_sigma_of_admissible := residue_approximation_of_discrete_norm.hm.2.1
  obtain ⟨z, sz, rfl, cl⟩ := exists_bounded_tensor_extension w eval_sum_smul_basis spe_100 el residue_approximation_of_discrete_norm.hm.1 residue_approximation_of_discrete_norm.hm.2.2.1 (𝒪 := uniform_projective_property I S (t₀ * bounded_weighted_family_estimate e F)) s₀ fun b v => by_contra fun c => by
    obtain ⟨α, E', z', al, automorphy_factor_norm_bounds, o', valuation_map_eq_one_1⟩ := exi_145 S (.inr rk) y₀ s₀ y hy E b o (is_unit_of_not_dvd w.2.1 w.2.2.1 c)
    obtain ⟨x₁, ε₁, f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed⟩ := r.2 M scaled_observable_family a ha α _ E' (intertwining_or_congruence_of_theta al) o'
    obtain ⟨z₁, s, rfl⟩ := PrimeIdealDerivations.exists_section_factorization el eps (κ.exists_bounded_degree_coefficients.2 p e.toLoc).2.2.1 w eval_sum_smul_basis (fun v => ((κ.exists_bounded_degree_coefficients.2 p e.toLoc).2.2.2.2.2.2.1 v).imp
      fun _ => (X.homogeneous_relation_matrix _ _).2) automorphy_factor_norm_bounds fun i => (congrArg z' (n₁.1 i)).symm.trans (DFunLike.congr_fun f1 _)
    obtain rfl : z₁.comp x = x₁ := ring_hom_ext_of_comp_embedding f1
    obtain ⟨P₁, h₁⟩ := κ.exists_compatible_transform ha κ.ad_mul_vec_decomposition κ.has_lift (z₁.comp x)
    obtain ⟨z₂, ⟨rfl, c₂⟩, -⟩ := residue_approximation_of_discrete_norm.un _ _ z₁ P₁ _ ε₁ κ.ad_mul_vec_decomposition κ.has_lift (κ.controlled_fiber_map_of_oscillation ha κ.ad_mul_vec_decomposition κ.has_lift h₁ affine_lie_morphism_of_torsion_fixed) (κ.split_frame_polynomial_bound wei_130 homogeneous_triple_comparison norm_lt_one_of_trace_bounds f ht₀ al ha o' f2 lie_bracket_matrix_intertwine) map_ring_bifiltration_exp_mul_exp
      weight_matrix_splits_filtration (bracket_eq_zero_of_fixed _ h₁)
    exact κ.faithful_killing_representation valuation_map_eq_one_1 (v z₂ ⟨(residue_approximation_of_discrete_norm.hm.1.sec_103 z₂).symm.trans s, α, E', ε₁, al, reindex_sigma_of_admissible ▸ o', lie_bracket_matrix_intertwine, c₂⟩)
  exact ⟨U, J, I, ϖ, x, z, sz, residue_approximation_of_discrete_norm, reindex_sigma_of_admissible ▸ pull n₁ residue_approximation_of_discrete_norm.hm.1, reindex_sigma_of_admissible ▸ rfl, cl⟩
variable {I : complex_power_series_subring a J φ k} {z : J.S →+* e.W} (sz : z ∈ J.FilteredRationalSection)
include sz
theorem trace_span_of_paired_scalars {ϖ : U.S →+* J.S} {x} (residue_approximation_of_discrete_norm : UniversalFiniteLift I ϖ x) (b : ControlledFiberMap p e.H (e.exi_103 a φ) e.valuation_ring_endomorphism (z.comp I.x) P) (pre_100 : com_120 e.valuation_ring_endomorphism P (I.c.G.map z) (I.e.map z))
    {c} (m : c ∈ G e.H ⊤ ⊤) (f : RingBifiltration e.H e.μ c) (cc : com_120 e.valuation_ring_endomorphism P P c) : ∃ h ∈ satisfies_polynomial_system e.H e.μ e.valuation_ring_endomorphism, val_166 p k (h * I.e.map z * c) (I.e.map z) := by
  have u := dyadic_weighted_fiber_estimate (κ.exists_simultaneous_valuation_decomposition.product_automorphism_of_fixed_vectors m).1
  rw [residue_approximation_of_discrete_norm.hm.2.1] at b
  obtain ⟨z₂, ⟨e₅, c₂⟩, -⟩ := residue_approximation_of_discrete_norm.un _ _ (z.comp ϖ) P _ _ κ.ad_mul_vec_decomposition κ.has_lift b (κ.finite_condition_of_canonical_heights (mul_mem (κ.exists_column_choice_for_det_product (product_field_automorphism_map I.fr.1.1 z) (I.fr.1.2 ℂ ((eval_complexity_bound e).comp z)))
    (inv_mem_and_mul_inv κ.exists_simultaneous_valuation_decomposition m))) (exists_leibniz_correction (induced_homology_map I.fr.2.1 z) (exists_nonzero_product_inv_mem f u)) (weight_splitting_map z I.ok.2.2) (comparison_trans (relation_inv (mul_nonsing_inv _ u) cc) pre_100)
  obtain ⟨h, mul_height_le_exp_of_log_height, c₃⟩ := residue_approximation_of_discrete_norm.tr _ z z₂ κ.ad_mul_vec_decomposition κ.homogeneous_relation_matrix.isPrime e₅.symm
  rw [show z.comp J.j = _ from sz] at c₃
  exact ⟨h, mul_height_le_exp_of_log_height, valuation_endomorphism_trans (valuation_condition_mul_right _ (valuation_endomorphism_trans (valuation_endomorphism_condition_symm c₃) c₂)) (valuation_endomorphism_of_eq (nonsing_inv_mul_cancel_right _ _ u))⟩
theorem uniform_bound_of_projective_generators (com_109 : 0 < k) (ht₀ : t₀ ∈ T e.H ⊤) (cl : ∀ b, (∀ z ∈ uniform_projective_property I S (t₀ * bounded_weighted_family_estimate e F), (p : e.W) ∣ z b) → (p : e.W) ∣ z b) {t θ} (ht : t ∈ measure_coordinate_condition e)
    (blm_100 : bounded_weighted_family_estimate e F * intermediate_field_of_polynomial_hypotheses θ = bounded_weighted_family_estimate e (t * F)) (auxiliary_height_bound : ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses S D.y₀, trdeg_of_independent_coordinate_polynomials θ x = x) (polynomial_matrix_data_1 : ∀ α, integral_matrix_polynomial_bound.ThetaRelationEmbedding D e.r 3 S α → Commute α θ)
    (hy : y ∈ D.analytic_sequence_of_auxiliary_hypotheses S D.y₀) (o : a.power_series_evaluation_condition (e.ι.comp (z.comp I.x)) y E) (q : FilteredSectionBounds a (e.ι.comp (z.comp I.x)) θ) :
    ∃ c, E * intermediate_field_of_polynomial_hypotheses θ = bounded_weighted_family_estimate e c * E ∧ val_166 p 1 (I.e.map z * c) (t * I.e.map z) := by
  obtain ⟨ω, Γ, h_arg_671, -, q⟩ := q
  have w := exists_nonarchimedean_approximation κ.exists_bounded_degree_coefficients e.toLoc
  have ev : ∀ z ∈ J.FilteredRationalSection, (I.e * Γ.map I.x - t.map J.j * I.e).map z = I.e.map z * Γ.map (z.comp I.x) - t * I.e.map z := fun z s => by
    rw [Matrix.map_sub _ (map_sub z), Matrix.map_mul, Matrix.map_mul, Matrix.map_map, Matrix.map_map, ← RingHom.coe_comp,
      ← RingHom.coe_comp, show z.comp J.j = _ from s, RingHom.coe_id, Matrix.map_id]
  have h₂ : val_166 p 1 (I.e.map z * Γ.map (z.comp I.x)) (t * I.e.map z) := fun i j => by
    rw [pow_one, ← ev z sz]
    refine mem_span_singleton.2 (PrimeIdealDerivations.thi_100 w.2.2.1.isPrime ((cl (I.x ω * (I.e * Γ.map I.x - t.map J.j * I.e) i j)
      fun z' ⟨s, α, E', ε', al, o', u, c⟩ => ?_).trans (map_mul z _ _).dvd) (κ.faithful_killing_representation h_arg_671))
    rw [map_mul]
    by_cases d : (p : e.W) ∣ z' (I.x ω)
    · exact d.mul_right _
    have h₃ := matrix_eq_weighted_transform_mul (q (e.ι.comp (z'.comp I.x)) _ _ o' (by
      rw [← action_iff_mul_action, ← (polynomial_matrix_data_1 α al).eq, action_iff_mul_action, auxiliary_height_bound _ ⟨(admissible_real_coordinates_of_relations e).elim fun _ c => c.1, (sub_self D.y₀).symm ▸ zero_mem _⟩])
      ((is_unit_of_not_dvd w.2.1 w.2.2.1 d).map e.ι))
    have h₄ : ε' * Γ.map (z'.comp I.x) = t * ε' := eq_of_weighted_matrix_eq (analytic_growth_of_local_bounds o' (eq_of_mul_intertwiner_eq al.1.choose_spec (by
      obtain ⟨_, rfl⟩ := growth_subalgebra.exists_diagonal_of_mem ht.1
      rw [action_mul_apply, action_mul_apply, Matrix.mul_assoc _ _ E', ← h₃, ← Matrix.mul_assoc, Matrix.mul_assoc _ (intermediate_field_of_polynomial_hypotheses _), ← matrix_lift_mul_2, ← (polynomial_matrix_data_1 α al).eq, matrix_lift_mul_2,
        ← Matrix.mul_assoc, u, Matrix.mul_assoc _ _ E', Matrix.mul_assoc _ _ (intermediate_field_of_polynomial_hypotheses α), u, Matrix.mul_assoc, blm_100, action_mul_apply, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, diagonal_weight_intertwining ht₀])))
    have := valuation_endomorphism_level_one com_109 (valuation_endomorphism_trans (valuation_condition_mul_right _ c) (valuation_endomorphism_trans (valuation_endomorphism_of_eq h₄) (valuation_condition_mul_left t (valuation_endomorphism_condition_symm c)))) i j
    rw [pow_one, ← ev z' s] at this
    exact (mem_span_singleton.1 this).mul_left _
  exact ⟨_, matrix_eq_weighted_transform_mul (q _ _ _ o (auxiliary_height_bound y hy) h_arg_671), h₂⟩
omit sz in
theorem exi_110 {h n π : valuation_polynomial_data_1 e} {l j} (adjoin_image_eq_top_of_base_change : n ∈ G e.H ⊤ ⊤) (add_lt_of_lt_1 : IsUnit (diagonal l)) (fj : AuxiliaryHypotheses e.H π j) (general_position_polynomial_transform : IsUnit (l j ^ (2 * (p - 1)) - 1))
    (h_loc_8047 : val_166 p 1 (h * n * diagonal l) n) : ∃ (x : e.W) (v : complex_coordinate_condition e.s.N e.W), IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧
      π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j := by
  obtain ⟨b, hb⟩ := ((Pi.isUnit_iff.1 (isUnit_diagonal.1 add_lt_of_lt_1)) j).exists_left_inv
  refine ⟨b, n *ᵥ Pi.single j 1, ?_, ?_, by rw [mulVec_mulVec, (exists_common_valuation_denominator (κ.exists_uniform_factorial_threshold (.id _)).2 fj.2.1 adjoin_image_eq_top_of_base_change).eq, ← mulVec_mulVec, fj.2.2], fun a => ?_⟩
  · have := (((IsUnit.of_mul_eq_one _ hb).pow (2 * (p - 1))).mul general_position_polynomial_transform).neg
    rwa [mul_sub, ← mul_pow, hb, one_pow, mul_one, neg_sub] at this
  · obtain ⟨a, -, h⟩ := exists_of_isUnit_sum (s := Finset.univ) (f := fun a => n⁻¹ j a * n a j)
      (((congrFun₂ (nonsing_inv_mul _ (dyadic_weighted_fiber_estimate (κ.exists_simultaneous_valuation_decomposition.product_automorphism_of_fixed_vectors adjoin_image_eq_top_of_base_change).1)) j j).trans (one_apply_eq j)).symm ▸ isUnit_one :)
    exact ⟨a, by simpa using isUnit_of_mul_isUnit_right h⟩
  have := (mem_span_singleton.1 (h_loc_8047 a j)).mul_left b
  rw [pow_one, Matrix.sub_apply, mul_diagonal, mul_sub, mul_left_comm, hb, mul_one] at this
  rw [mulVec_mulVec]
  simpa using this
end BoundedAdicLifting

theorem adic_lifting_reduction (k : IntegralMatrixHypotheses PrimeAdicLiftingHypotheses) (aut : growth_subalgebra.zilber_pink_height_bound_13) (wei_130 : growth_subalgebra.witt_coordinate_lift_condition) (homogeneous_triple_comparison : local_number_field_condition_2) (norm_lt_one_of_trace_bounds : ring_filtration_prime_polynomial_condition) (el : polynomial_integrality_principle) (eps : mv_polynomial_integrality_condition_1) (eval_sum_smul_basis : analytic_polynomial_family_condition_2) (spe_100 : mv_polynomial_integrality) (exists_filtered_evaluation : integral_polynomial_condition_7)
    (nb : mul_pair_matrix_eq_mul_single) (exists_uniform_fixed_space_bounds : period_lattice_pairing_1) (valuation_polynomial_of_integral_matrix : multivariate_valuation_bound) (valuation_criterion_of_auxiliary_bounds : valuation_polynomial_growth) : polynomial_valuation_condition_82 := ((exists_unimodular_congr_lower_bound_of_diag k aut).eve_100 ((integral_matrix_of_top_bound exists_filtered_evaluation).eve_100 (IntegralMatrixHypotheses.eve_100 nb (IntegralMatrixHypotheses.eve_100 exists_uniform_fixed_space_bounds (IntegralMatrixHypotheses.eve_100 valuation_polynomial_of_integral_matrix valuation_criterion_of_auxiliary_bounds))))).mono
    fun {D _ p _} e 𝔥 k E₀ com_109 r i wi h_arg_13395 => by
  obtain ⟨κ, ⟨_, exists_filtered_evaluation⟩, nb, exists_uniform_fixed_space_bounds, valuation_polynomial_of_integral_matrix, valuation_criterion_of_auxiliary_bounds⟩ := 𝔥
  replace valuation_criterion_of_auxiliary_bounds := (valuation_criterion_of_auxiliary_bounds k E₀ r).2.2
  obtain ⟨F, t₀, ht₀, f, rfl⟩ := r.1
  obtain ⟨S, θ', l, π, y, hy, g, hg, rk, trace_mul_nilpotent_eq_zero, sr, ⟨j, fj, general_position_polynomial_transform⟩, hθ⟩ := exists_uniform_fixed_space_bounds F f i wi h_arg_13395
  have w := exists_nonarchimedean_approximation κ.exists_bounded_degree_coefficients e.toLoc
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ w.1.ne_zero⟩
  let R : transform_compatible e.s.N (ZMod (p ^ 1)) → transform_compatible D.n ℚ → Prop := fun x θ => ∃ t ∈ measure_coordinate_condition e, int_102 D p θ ∧ bounded_weighted_family_estimate e F * intermediate_field_of_polynomial_hypotheses θ = bounded_weighted_family_estimate e (t * F) ∧ val_166 p 1 t (finite_type_countable_fibre_relations _ x) ∧
    Commute θ θ' ∧ (∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses S D.y₀, trdeg_of_independent_coordinate_polynomials θ x = x) ∧ ∀ α, integral_matrix_polynomial_bound.ThetaRelationEmbedding D e.r 3 S α → Commute α θ
  choose! ϑ theta_pos_1 using fun x (h : ∃ θ, R x θ) => h
  obtain ⟨M, scaled_observable_family, a, ha, ξ, E, o, q⟩ := κ.deep eps ((e.weighted_monomial_mem.dense.2 S rk).2 y hy) (((Set.toFinite {x | ∃ θ, R x θ}).image ϑ).insert θ')
    (Set.forall_mem_insert.2 ⟨⟨sr.1, sr.2.1⟩, Set.forall_mem_image.2 fun x h => let ⟨_, _, a, _, _, _, b, _⟩ := theta_pos_1 x h; ⟨a, b y hy⟩⟩)
  obtain ⟨g₁, m₁, e₁⟩ := f.split_frame_polynomial_bound _ a ha _ _ _ o
  have e₂ : g * g₁⁻¹ * E = g * bounded_weighted_family_estimate e F := by rw [e₁, ← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (dyadic_weighted_fiber_estimate (κ.graded_generators_of_bounded.product_automorphism_of_fixed_vectors m₁).1)]
  obtain ⟨x₀, ε, t₁, ht₁, rfl, h_loc_20541, h_loc_5816, e₃, h⟩ := valuation_polynomial_of_integral_matrix M scaled_observable_family a ha θ' y E l ξ _ (mul_mem hg (inv_mem_and_mul_inv κ.graded_generators_of_bounded m₁)) o (e₂ ▸ sr)
  obtain ⟨φ, affine_lie_morphism_of_torsion_fixed⟩ := MonotoneOrbitBounds.exists_lift_of_mem e ha
  have ok := MonotoneOrbitBounds.affine_relations_of_lift e ha affine_lie_morphism_of_torsion_fixed
  obtain ⟨P, hP⟩ := κ.exists_compatible_transform ha κ.ad_mul_vec_decomposition κ.has_lift x₀
  obtain ⟨u, weighted_projectors_mul_inverse, eventually_one_le_weighted_norm_sq, du⟩ := h P hP
  have semiring_polynomial := bifiltration_of_compatible h_loc_20541.1.1 h_loc_5816 (exists_leibniz_correction (ring_bifiltration_diagonal_1 _) (PrimeIdealDerivations.bifiltration_of_transform weighted_projectors_mul_inverse)) eventually_one_le_weighted_norm_sq
  have transform_root_certificate := κ.controlled_fiber_map_of_oscillation ha κ.ad_mul_vec_decomposition κ.has_lift hP affine_lie_morphism_of_torsion_fixed
  obtain ⟨U, J, I, ϖ, x, z, sz, residue_approximation_of_discrete_norm, polynomial_expression_bound_neg_j, rfl, cl⟩ := κ.exists_ring_model_of_galois_rat_func wei_130 homogeneous_triple_comparison norm_lt_one_of_trace_bounds el eps eval_sum_smul_basis spe_100 nb f ht₀ r scaled_observable_family ha affine_lie_morphism_of_torsion_fixed rk hy o hP semiring_polynomial k
  have pre_100 := PrimeIdealDerivations.compatible_matrix_locus_map w.1 κ.ad_mul_vec_decomposition κ.ana_101 ok I transform_root_certificate ((((exists_filtered_evaluation _ _ _ ok _ rfl _ J w κ.has_lift).2 k I).2 _ _ z P κ.ad_mul_vec_decomposition κ.has_lift transform_root_certificate).1 semiring_polynomial)
  clear exists_filtered_evaluation nb exists_uniform_fixed_space_bounds valuation_polynomial_of_integral_matrix h
  obtain ⟨ω, Γ, h_arg_671, h_analytic_37, hΓ⟩ := q θ' (.inl rfl)
  replace hΓ := matrix_eq_weighted_transform_mul (hΓ _ _ _ o sr.2.1 h_arg_671)
  replace h_analytic_37 := (map_aeval_matrix h_analytic_37 (z.comp I.x)).1
  generalize Γ.map (z.comp I.x) = c' at hΓ h_analytic_37
  have e₄ : ε * c' = diagonal l * ε := eq_of_weighted_matrix_eq (analytic_growth_of_local_bounds o (by
    rw [action_mul_apply, action_mul_apply, Matrix.mul_assoc, ← hΓ, ← Matrix.mul_assoc, e₃, Matrix.mul_assoc (bounded_weighted_family_estimate e _), Matrix.mul_assoc t₁, e₂,
      Matrix.mul_assoc t₁, sr.2.2.2.1, ← Matrix.mul_assoc t₁, diagonal_weight_intertwining ht₁, Matrix.mul_assoc]))
  have h_loc_903 := dyadic_weighted_fiber_estimate h_loc_20541.1.1
  have add_lt_of_lt_1 : ProductFieldAutomorphism e.H.L (diagonal l) := by
    rw [← mul_nonsing_inv_cancel_right ε (diagonal l) h_loc_903, ← e₄]; exact product_field_automorphism_mul_1 (product_field_automorphism_mul_1 h_loc_20541.1 h_analytic_37) (product_field_automorphism_inv_1 h_loc_20541.1)
  have δ := (κ.exists_uniform_factorial_threshold (.id _)).2
  have h_loc_10545 := κ.exists_column_choice_for_det_product h_loc_20541.1 (h_loc_20541.2 ℂ (eval_complexity_bound e))
  have ge := κ.exists_column_choice_for_det_product (product_field_automorphism_map I.fr.1.1 z) (I.fr.1.2 ℂ ((eval_complexity_bound e).comp z))
  obtain rfl : ε⁻¹ * (diagonal l * ε) = c' := by rw [← e₄, nonsing_inv_mul_cancel_left _ _ h_loc_903]
  obtain ⟨h, mul_height_le_exp_of_log_height, c₄⟩ := κ.trace_span_of_paired_scalars sz residue_approximation_of_discrete_norm transform_root_certificate pre_100 (mul_mem (inv_mem_and_mul_inv κ.exists_simultaneous_valuation_decomposition h_loc_10545) (mul_mem (growth_subalgebra.mem_group_of_mem_torus (tor δ add_lt_of_lt_1 weight_eq_of_diagonal_ne_zero)) h_loc_10545))
    (exists_leibniz_correction (exists_nonzero_product_inv_mem h_loc_5816 h_loc_903) (exists_leibniz_correction (ring_bifiltration_diagonal_1 l) h_loc_5816)) (comparison_trans (comparison_trans eventually_one_le_weighted_norm_sq (by
      rw [com_120, mul_assoc, ← du, ← mul_assoc, ← mul_assoc, bounded_bilinear_relation_complexity, commute_diagonal, diagonal_map (map_zero _)]; rfl))
      (relation_inv (mul_nonsing_inv _ h_loc_903) eventually_one_le_weighted_norm_sq))
  refine ⟨h, valuation_criterion_of_auxiliary_bounds M scaled_observable_family a ha J φ I affine_lie_morphism_of_torsion_fixed polynomial_expression_bound_neg_j z ⟨sz, fun b v => cl b fun z' ⟨s, α, E, ε, al, o, u, c⟩ =>
    v z' ⟨s, α, E, ε, intertwining_or_congruence_of_theta al, o, u, (one_mul ε).symm ▸ c⟩⟩ θ' y E _ h mul_height_le_exp_of_log_height sr.1 sr.2.1 o hΓ c₄, π, trace_mul_nilpotent_eq_zero, fun ν v exists_bounded_integer_kernel_generators sum_mul_map_sub_sum => ?_,
    κ.exi_110 (mul_mem ge (inv_mem_and_mul_inv κ.exists_simultaneous_valuation_decomposition h_loc_10545)) add_lt_of_lt_1.1 fj general_position_polynomial_transform
      (valuation_endomorphism_trans (valuation_endomorphism_of_eq (by simp only [mul_assoc, mul_nonsing_inv _ h_loc_903, mul_one])) (valuation_condition_mul_right ε⁻¹ (valuation_endomorphism_level_one com_109 c₄)))⟩
  obtain ⟨θ, s, hs, a1, a2, a3, le_one_sub_inv_mul⟩ := hθ ν v exists_bounded_integer_kernel_generators sum_mul_map_sub_sum
  obtain ⟨n, hn⟩ := PrimeIdealDerivations.germ_rigidity_of_local_constancy (k := 1) (f := s) w.1 κ.ad_mul_vec_decomposition κ.has_lift (weight_add_degree_le e.toHomogeneousMonomialCircuit) w.2.2.1.isPrime weight_matrix_splits_filtration weight_matrix_splits_filtration (let ⟨_, z⟩ := growth_subalgebra.exists_diagonal_of_mem hs.1; z ▸ ring_bifiltration_diagonal_1 _) (by
    obtain ⟨_, z⟩ := growth_subalgebra.exists_diagonal_of_mem hs.1
    rw [com_120, hs.2, z]; exact commute_diagonal _ _)
  have ex : ∃ θ, R n θ := ⟨θ, s, hs, a1, a2, hn, le_one_sub_inv_mul⟩
  obtain ⟨t, ht, -, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1⟩ := theta_pos_1 n ex
  obtain ⟨c, h₁, h₂⟩ := κ.uniform_bound_of_projective_generators sz com_109 ht₀ cl ht blm_100 auxiliary_height_bound polynomial_matrix_data_1 hy o (q _ (.inr ⟨n, ex, rfl⟩))
  generalize ε⁻¹ * (diagonal l * ε) = c' at hΓ h_analytic_37 c₄
  have h₅ : c * c' = c' * c := eq_of_weighted_matrix_eq (analytic_growth_of_local_bounds o (by
    rw [action_mul_apply, action_mul_apply, Matrix.mul_assoc, ← hΓ, ← Matrix.mul_assoc, ← h₁, Matrix.mul_assoc, ← matrix_lift_mul_2, par_102.eq, matrix_lift_mul_2, ← Matrix.mul_assoc,
      hΓ, Matrix.mul_assoc, h₁, Matrix.mul_assoc]))
  have h₆ := aeval_eq_zero_iff_linear_tests.1 (valuation_endomorphism_trans (valuation_endomorphism_condition_symm a3) (valuation_endomorphism_trans hn (valuation_endomorphism_condition_symm def_100)))
  have h₇ := aeval_eq_zero_iff_linear_tests.1 (valuation_endomorphism_level_one com_109 c₄)
  replace h₂ := aeval_eq_zero_iff_linear_tests.1 h₂
  rw [aeval_eq_zero_iff_linear_tests, map_mul, map_mul, h₆]
  simp only [map_mul] at h₂ h₇
  exact swap (((κ.exists_simultaneous_valuation_decomposition.product_automorphism_of_fixed_vectors ge).1.map _).mul (h_analytic_37.1.map _)) h₇ h₂ (by rw [← map_mul, h₅, map_mul])

end finite_scale_index.period_coordinate_list.ArithmeticPlaces
