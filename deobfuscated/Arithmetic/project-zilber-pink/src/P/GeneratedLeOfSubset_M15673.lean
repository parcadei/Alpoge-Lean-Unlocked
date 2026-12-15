import P.EmbeddingWeightHypotheses_M35156
import P.PowMulMemOfSpanMulLe_M31999

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix
open finite_scale_index PeriodDomainRepresentation SiegelGeometry.F Matrix MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r}

theorem arithmetic_action_mul_apply {n : ℕ} (γ δ : matrix_transformation_group n) (y : complex_coordinate_condition n ℝ) : arithmeticAction_1 (δ * γ) y = arithmeticAction_1 δ (arithmeticAction_1 γ y) := by
  have : (δ * γ).1.map (Int.cast : ℤ → ℝ) = δ.1.map Int.cast * γ.1.map Int.cast := Matrix.map_mul (f := Int.castRingHom ℝ)
  simp only [arithmeticAction_1, this, mulVec_mulVec]
theorem arithmetic_action_one_2 {n : ℕ} (y : complex_coordinate_condition n ℝ) : arithmeticAction_1 1 y = y := by
  have : (1 : matrix_transformation_group n).1.map (Int.cast : ℤ → ℝ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  simp only [arithmeticAction_1, this, one_mulVec]
theorem one_action_eq (x : B.P r) : aeval_preserves_congruence 1 1 x = x := Prod.ext (is_admissible_matrix.one_matrix_action _) (arithmetic_action_one_2 _)
theorem paired_matrix_action_mul (a : EmbeddingWeightHypotheses) {γ γ' : SiegelGeometry.GermExpressionBound (g + r)} (h : is_admissible_matrix.laurent_series_compatible γ) (h' : is_admissible_matrix.laurent_series_compatible γ') (δ δ' : matrix_transformation_group B.D.n) {x : B.P r} (hx : x ∈ B.X r) :
    aeval_preserves_congruence (γ' * γ) (δ' * δ) x = aeval_preserves_congruence γ' δ' (aeval_preserves_congruence γ δ x) := Prod.ext (is_admissible_matrix.matrix_mul_action_eq_comp_apply a.G a.l h h' hx.1) (arithmetic_action_mul_apply _ _ _)
theorem exists_monomial_phase_transform (a : EmbeddingWeightHypotheses) {γ : SiegelGeometry.GermExpressionBound (g + r)} (h : is_admissible_matrix.laurent_series_compatible γ) (δ : matrix_transformation_group B.D.n) {x : B.P r} (hx : x ∈ B.X r) :
    aeval_preserves_congruence γ⁻¹ δ⁻¹ (aeval_preserves_congruence γ δ x) = x := by rw [← paired_matrix_action_mul a h (is_admissible_matrix.admissible_inv a.l h) _ _ hx, inv_mul_cancel, inv_mul_cancel, one_action_eq]
theorem generated_le_of_subset (lv : F.CanonicalHeights_1) (D : IsHypersurfacePresentation) {M' : ℕ} (h : M' ∣ M) : D.norm_kronecker_eq_mul M ≤ D.norm_kronecker_eq_mul M' := fun γ u =>
  ((lv D M').1 γ).2 ⟨(((lv D M).1 γ).1 u).1, fun i j => (Int.natCast_dvd_natCast.2 h).trans ((((lv D M).1 γ).1 u).2 i j)⟩
theorem mem_orbit_closure_of_mem {W : Set (B.P r)} {x : B.P r} (h : x ∈ W) : x ∈ mem_of_iterate_smul_relation M W := ⟨1, one_mem _, 1, one_mem _, x, h, (one_action_eq x).symm⟩
theorem orbit_locus_mono {W W' : Set (B.P r)} (h : W ⊆ W') : mem_of_iterate_smul_relation M W ⊆ mem_of_iterate_smul_relation M W' := fun _ ⟨γ, a, δ, b, x, c, e⟩ => ⟨γ, a, δ, b, x, h c, e⟩
theorem exists_mutual_orbit_representative (a : EmbeddingWeightHypotheses) {W : Set (B.P r)} (hW : W ⊆ B.X r) {z : B.P r} (h : z ∈ mem_of_iterate_smul_relation M W) : ∃ x ∈ W, x ∈ mem_of_iterate_smul_relation M {z} ∧ z ∈ mem_of_iterate_smul_relation M {x} :=
  let ⟨γ, u, δ, v, x, c, e⟩ := h
  ⟨x, c, ⟨γ⁻¹, inv_mem u, δ⁻¹, inv_mem v, z, rfl, by rw [e]; exact (exists_monomial_phase_transform a (is_admissible_matrix.germ_computable_of_mem a.l u) δ (hW c)).symm⟩, γ, u, δ, v, x, rfl, e⟩
theorem relation_closure_subset (a : EmbeddingWeightHypotheses) {W : Set (B.P r)} (hW : W ⊆ B.X r) : mem_of_iterate_smul_relation M (mem_of_iterate_smul_relation M W) ⊆ mem_of_iterate_smul_relation M W := by
  rintro _ ⟨γ, u, δ, v, _, ⟨γ', u', δ', v', x, c, rfl⟩, rfl⟩
  exact ⟨γ * γ', mul_mem u u', δ * δ', mul_mem v v', x, c, (paired_matrix_action_mul a (is_admissible_matrix.germ_computable_of_mem a.l u') (is_admissible_matrix.germ_computable_of_mem a.l u) _ _ (hW c)).symm⟩
theorem witt_splitting_of_transform (a : EmbeddingWeightHypotheses) {l : B.L r} {x : B.P r} (h : SmallRangeSequence l x) (u : is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ l.1) : witt_lie_lift 𝔲 x ≤ l :=
  ⟨sup_le (h.1.transform_subobject_le_lie a.l) u, sInf_le ⟨h.2.2.1, h.2.2.2⟩⟩
theorem congruence_preserves_membership (height_bound_of_valuation_bounds : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (auxiliary_polynomial_substitution_1 : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲) {γ : SiegelGeometry.GermExpressionBound (g + r)} (h : is_admissible_matrix.laurent_series_compatible γ) {δ : matrix_transformation_group B.D.n} (h' : δ ∈ B.D.norm_kronecker_eq_mul 3)
    {x : B.P r} (hx : x ∈ B.X r) : aeval_preserves_congruence γ δ x ∈ B.X r ∧ aeval_preserves_congruence γ δ '' analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 x) x = analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 (aeval_preserves_congruence γ δ x)) (aeval_preserves_congruence γ δ x) ∧
      dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 (aeval_preserves_congruence γ δ x)) (aeval_preserves_congruence γ δ x) = dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 x) x := by
  obtain ⟨η, -, -, t1, t2⟩ := (height_bound_of_valuation_bounds g r B).1 γ h δ h'
  obtain ⟨l', -, -, -, matrix_submodule_bound_combined⟩ := t2 (witt_lie_lift 𝔲 x)
  obtain ⟨-, -, integral_base_of_positive_level, valuation_of_lie_reduction_1, polynomial_criterion_of_valuation_reduction⟩ := matrix_submodule_bound_combined x (((l1 g r B).2 _ x).1 ((l1 g r B).1 𝔲 auxiliary_polynomial_substitution_1 x hx).1).1
  rw [polynomial_criterion_of_valuation_reduction 𝔲 rfl] at integral_base_of_positive_level valuation_of_lie_reduction_1
  exact ⟨(t1 x hx).1, integral_base_of_positive_level, valuation_of_lie_reduction_1⟩
theorem PeriodDomainRepresentation.EvenHeightInequalities.move {l : B.L r} {h_arg_4013 t} {x z : B.P r} {x'} (l1 : analytic_regularity_hypothesis_3) (h : EvenHeightInequalities l h_arg_4013 t x x') (hz : z ∈ analytic_sequence_of_auxiliary_hypotheses l x) : EvenHeightInequalities l h_arg_4013 t z x' :=
  ⟨((((l1 g r B).2 l x).2 h.1).2.2.1 z hz).1, ⟨h.2.1.1, by simpa using sub_mem h.2.1.2 hz.1.2⟩, h.2.2.1,
    ⟨h.2.2.2.1.1, by simpa using sub_mem h.2.2.2.1.2 hz.2.2⟩, h.2.2.2.2⟩

section
variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {is_subalgebra_orbit_image : Set A → Prop} (n1 : exists_symplectic_action_with_shift) (no : NoetherianHeightHypotheses X 𝓕)
theorem derivation_defect_le_dimension_difference {W Z : Set A} (h : is_subalgebra_orbit_image Z) (s : W ⊆ Z) : local_derivation_defect X 𝓕 is_subalgebra_orbit_image W ≤ dim X 𝓕 Z - dim X 𝓕 W :=
  sub_le_sub_right (by exact_mod_cast Nat.sInf_le (s := {n | ∃ S, is_subalgebra_orbit_image S ∧ W ⊆ S ∧ dim X 𝓕 S = n}) ⟨Z, h, s, rfl⟩) _
include n1 no
theorem chart_difference_formula {W Z : Set A} (h : IsLeast {Z | is_subalgebra_orbit_image Z ∧ W ⊆ Z} Z) : local_derivation_defect X 𝓕 is_subalgebra_orbit_image W = dim X 𝓕 Z - dim X 𝓕 W := by
  refine le_antisymm (derivation_defect_le_dimension_difference h.1.1 h.1.2) (sub_le_sub_right ?_ _)
  obtain ⟨Z', u, v, e⟩ := Nat.sInf_mem (s := {n | ∃ S, is_subalgebra_orbit_image S ∧ W ⊆ S ∧ dim X 𝓕 S = n}) ⟨_, Z, h.1.1, h.1.2, rfl⟩
  exact_mod_cast ((n1 A X 𝓕 no).2.2.2.1 _ _ (h.2 ⟨u, v⟩)).trans e.le
theorem exists_orbit_with_local_defect (is_subalgebra_orbit_image : Set A → Prop) {V W₀ : Set A} (h : matrix_domain_condition X 𝓕 W₀) (s : W₀ ⊆ V) :
    ∃ W, W₀ ⊆ W ∧ domain_pair_condition X 𝓕 is_subalgebra_orbit_image V W ∧ local_derivation_defect X 𝓕 is_subalgebra_orbit_image W ≤ local_derivation_defect X 𝓕 is_subalgebra_orbit_image W₀ := by
  have norm_sq_mul_pow_le_sum_of_squares : BddAbove (dim X 𝓕 '' {W | matrix_domain_condition X 𝓕 W ∧ W₀ ⊆ W ∧ W ⊆ V ∧ local_derivation_defect X 𝓕 is_subalgebra_orbit_image W ≤ local_derivation_defect X 𝓕 is_subalgebra_orbit_image W₀}) :=
    ⟨dim X 𝓕 V, by rintro _ ⟨W, u, rfl⟩; exact (n1 A X 𝓕 no).2.2.2.1 _ _ u.2.2.1⟩
  obtain ⟨W, ⟨tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient⟩, e⟩ := Nat.sSup_mem (by exact ⟨_, W₀, ⟨h, subset_rfl, s, le_rfl⟩, rfl⟩) norm_sq_mul_pow_le_sum_of_squares
  refine ⟨W, twm_100, ⟨tez_100, analytic_tensor_entry, fun W' u v w => lt_of_le_of_lt invariant_period_coefficient (not_le.1 fun z => ?_)⟩, invariant_period_coefficient⟩
  exact absurd (((n1 A X 𝓕 no).2.2.2.2 W tez_100).2 W' u v) (not_lt.2 ((le_csSup norm_sq_mul_pow_le_sum_of_squares ⟨W', ⟨u, twm_100.trans v.le, w, z⟩, rfl⟩).trans e.ge))
end

theorem IndexedLocus.exists_coordinate_zero (G : is_admissible_matrix.ValuationGrowthHypotheses) (k : is_admissible_matrix.AdmissibleMatrixHypotheses) (S : IndexedLocus) {p : S.A} (hp : p ∈ S.X) : ∃ w ∈ S.exists_equivariant_coordinate_algebra Alg_100 p, S.total_degree_aeval_le_sq w = 0 := by
  classical
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (S.model.ne p hp)
  obtain ⟨T, hT, h0⟩ := S.model.exists_bounded_eliminant_of_invariant_family p hp
  obtain ⟨e, he⟩ := G.f.field_polynomial_condition_17 (Finset.univ.image (exists_intermediate_field_with_indep_generators S.θ c₀ p))
  have m : ∀ c, exists_intermediate_field_with_indep_generators S.θ c₀ p c ∈ Subfield.closure ((Finset.univ.image (exists_intermediate_field_with_indep_generators S.θ c₀ p) : Finset ℂ) : Set ℂ) := fun c =>
    Subfield.subset_closure (by simp)
  obtain ⟨x, x1, deformed_anticommutator, L, f1, -, f2⟩ := he _ (exists_intermediate_field_with_indep_generators S.θ c₀ p) c₀ 1 (∏ i ∈ T, MvPolynomial.X i) (div_self hc)
    ⟨⊥, inferInstance, by simp, fun c c' => IntermediateField.algebraMap_mem _ (⟨_, div_mem (m c') (m c)⟩ : Subfield.closure _)⟩
    (is_admissible_matrix.over_finset_prod Alg_100 T) (by
      simp only [map_prod, eval_X, exists_intermediate_field_with_indep_generators]
      exact Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 h0 i hi) hc)
  have z : ∀ P, is_admissible_matrix.Over Alg_100 P → eval (exists_intermediate_field_with_indep_generators S.θ c₀ p) P = 0 → eval x P = 0 := fun P o u => x1 P (Ideal.subset_span ⟨o, u⟩)
  have int_matrix_to_rat : ∀ j (P : MvPolynomial S.κ ℂ), P.IsHomogeneous j → is_admissible_matrix.Over Alg_100 P → eval (S.θ p) P = 0 → eval x P = 0 := fun j P u o v =>
    z P o (by rw [is_admissible_matrix.cartier_image_smul, is_admissible_matrix.homogeneous_ideal_vanishes_smul u, v, mul_zero])
  obtain ⟨w, tez_100, twm_100, analytic_tensor_entry⟩ := is_admissible_matrix.homogeneous_relation_of_projective_image (c₀ := c₀) S.model S.deriv_div_sub_of_eigenvectors
    (by
      have := z (MvPolynomial.X c₀ - 1) (is_admissible_matrix.spec_stalk_over_iff.2 ⟨MvPolynomial.X c₀ - 1, by simp⟩) (by simp [exists_intermediate_field_with_indep_generators, show S.θ p c₀ ≠ 0 from hc])
      rwa [map_sub, eval_X, map_one, sub_eq_zero] at this)
    ⟨T, hT, by simpa only [map_prod, eval_X] using deformed_anticommutator⟩ fun j P u o v => int_matrix_to_rat j P u o (v p hp)
  refine ⟨w, ⟨tez_100, ?_⟩, (is_admissible_matrix.minor_zero_iff_ratios_mem k.hRK (S.model.ne w tez_100)).2 fun c i => ?_⟩
  · rintro _ ⟨j, P, u, o, rfl⟩ v
    have := int_matrix_to_rat j P u o v
    rw [← analytic_tensor_entry, is_admissible_matrix.cartier_image_smul, is_admissible_matrix.homogeneous_ideal_vanishes_smul u] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (inv_ne_zero twm_100))
  · have e1 : S.θ w i / S.θ w c = x i / x c := by rw [← analytic_tensor_entry]; exact (div_div_div_cancel_right₀ twm_100 _ _).symm
    have al : IsAlgebraic (⊥ : Subfield ℂ) (x i / x c) :=
      (IsAlgebraic.of_finite (⊥ : Subfield ℂ) (⟨_, f2 c i⟩ : L)).algebraMap
    rw [e1]
    exact is_admissible_matrix.mem_of_is_algebraic (al.ringHom_of_comp_eq (Subfield.inclusion (bot_le (a := Alg_100))) (RingHom.id ℂ) (RingHom.injective _) rfl)
end ArithmeticMatrix
