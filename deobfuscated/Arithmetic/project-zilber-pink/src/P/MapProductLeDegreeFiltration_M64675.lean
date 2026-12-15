import P.ExistsUniformValuationBoundOfIsAlgebra_M62124

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.ProjectiveVarieties_1
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S
open SiegelGeometry (power_series_order_ideal PlaceSpecialization upper_half_plane_relation complex_of_rooted_direction_system exists_derivation_over_algebraic_extension GermExpressionBound ThresholdIndexedPath)
open is_admissible_matrix (spe_100 local_component_lifting laurent_series_compatible map_matrix_projector_formulas)
variable {n g r : ℕ} {D : ApproximateRootTranslations n} {μ₀ μ μ' : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (e : TaggedMatrixPreservation D μ₀ r B 𝔲)

theorem exists_ring_model_of_galois_rat_func {G F : Type} [Group G] [Finite F] {P Q : G → Prop} (f : ∀ x, P x → F) (h : ∀ x p y q, f x p = f y q → Q (x⁻¹ * y)) :
    ∃ T : Set G, T.Finite ∧ ∀ x, P x → ∃ t ∈ T, Q (t⁻¹ * x) := by
  choose t p k using fun y : {y // ∃ x p, f x p = y} => y.2
  exact ⟨_, Set.finite_range t, fun x q => ⟨_, ⟨⟨_, x, q, rfl⟩, rfl⟩, h _ _ _ _ (k _)⟩⟩
theorem germ_bound_of_coordinate_lifts {N : ℕ} {γ γ' : matrix_transformation_group n} (h : exists_congruent_lift_of_small_coordinates (ZMod N) γ = exists_congruent_lift_of_small_coordinates (ZMod N) γ') : ConjugatePeriodLattice N (γ⁻¹ * γ').1 1 := fun i j => by
  have := lift_mul_eq_lift_add (R := ZMod N) γ⁻¹ γ'
  rw [← h, (lift_mul_inv_and_inv_mul γ).2, ← matrix_lift_one] at this
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub, sub_eq_zero]
  exact congrFun (congrFun this i) j
theorem real_condition_inv_mul {γ γ' : matrix_transformation_group n} (h : real_matrix_condition D μ₀ (γ.1.map Int.cast)) (h' : real_matrix_condition D μ₀ (γ'.1.map Int.cast)) :
    real_matrix_condition D μ₀ ((γ⁻¹ * γ').1.map Int.cast) := by
  obtain ⟨i, i'⟩ := lift_mul_inv_and_inv_mul (R := ℝ) γ
  rw [show Matrix.map _ _ = _ from lift_mul_eq_lift_add γ⁻¹ γ']
  refine ⟨by rw [det_mul]; exact mul_ne_zero (isUnit_det_of_right_inverse i').ne_zero h'.1, (SurjectiveParabolicLieEndomorphism.exi_104 h.2.1 i).mul h'.2.1, fun s m => ?_, ?_⟩
  · rw [← mulVec_mulVec, h'.2.2.1 s m]
    conv_lhs => rw [← h.2.2.1 s m, mulVec_mulVec, i', one_mulVec]
  · have c : ∀ u v : transform_compatible n ℝ, (u * v).map ofReal = u.map ofReal * v.map ofReal := fun u v => Matrix.map_mul (f := ofRealHom)
    simp only [c, ← mulVec_mulVec]
    rw [← Set.image_image (fun μ => (exists_congruent_lift_of_small_coordinates ℝ γ⁻¹).map ofReal *ᵥ μ), h'.2.2.2]
    conv_lhs => rw [← h.2.2.2, Set.image_image]
    simp only [mulVec_mulVec, ← c, i', Matrix.map_one ofReal ofReal_zero ofReal_one, one_mulVec, Set.image_id']
def map_111 (M : ℕ) : Subgroup (matrix_transformation_group n) where
  carrier := {γ | ∃ β ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M, ∃ δ ∈ B.D.norm_kronecker_eq_mul M, Bou_100 e (exists_derivation_over_algebraic_extension β.1) (inv_height_bound_iff_mul_mem δ) (inv_height_bound_iff_mul_mem γ)}
  mul_mem' := fun ⟨β, p, δ, q, h⟩ ⟨β', p', δ', q', h'⟩ => ⟨_, mul_mem p p', _, mul_mem q q', by
    rw [germ_map_mul_1, show inv_height_bound_iff_mul_mem _ = _ from lift_mul_eq_lift_add _ _, show inv_height_bound_iff_mul_mem _ = _ from lift_mul_eq_lift_add _ _]; exact h.mul h'⟩
  one_mem' := ⟨_, one_mem _, _, one_mem _, by rw [germ_map_one, show inv_height_bound_iff_mul_mem _ = _ from matrix_lift_one, show inv_height_bound_iff_mul_mem _ = _ from matrix_lift_one]; exact exists_compatible_ring_extension e⟩
  inv_mem' := fun ⟨β, p, δ, q, h⟩ => ⟨_, inv_mem p, _, inv_mem q, h.exi_104 (germ_inverse_identities β).2 (matrix_mul_inv_and_inv_mul δ).2 (matrix_mul_inv_and_inv_mul _).1⟩
variable (a : EmbeddingWeightHypotheses) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D)
include a
theorem exists_translated_relation (m : μ ∈ prime_quotient_substitution_relations D μ₀) {z} : z ∈ PeriodDomainRepresentation.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲, ⊥) (e.σ μ) ↔
    ∃ s ∈ is_admissible_matrix.rational_span ℂ (D.u : Set (complex_coordinate_condition n ℚ)), μ + s ∈ prime_quotient_substitution_relations D μ₀ ∧ z = e.σ (μ + s) := by
  obtain ⟨x, u, v⟩ := derivation_tower_empty_tail e m
  have k : ∀ s ∈ is_admissible_matrix.rational_span ℂ (D.u : Set (complex_coordinate_condition n ℚ)), minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ (I • (μ + s)) = block_mem_lie_algebra_iff (e.σ μ).2 := fun s o => by
    rw [u, mulVec_smul, mulVec_smul, mulVec_add, exists_adjoin_generator_smul_sq e (exists_germ_power_bound o), add_zero]
  constructor
  · rintro ⟨⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, -, unit_equation_ratio_height_le⟩
    obtain ⟨s, o, hs⟩ := (bounded_subspace_eq_map_rational_span e).le determinant_product_equations_of_fintype
    replace o := Submodule.smul_mem _ (2 * I)⁻¹ o
    have four_tuple_coordinates : z.2 = (e.σ μ).2 := funext fun i => by
      have : B.image_kernel_factorizations z - B.image_kernel_factorizations (e.σ μ) = 0 := (Submodule.span_le (p := ⊥)).2 (by rintro _ ⟨_, rfl, rfl⟩; exact funext fun _ => Rat.cast_zero) unit_equation_ratio_height_le
      simpa [PeriodDomainRepresentation.image_kernel_factorizations, fib_100.thi_100, sub_eq_zero] using congrFun this (B.e (.inr i))
    exact ⟨_, o, (comparison_matrices_inverse e).2 ⟨⟨map_zeta_ratio_inv_action, four_tuple_coordinates ▸ x.2⟩, by rw [k _ o, four_tuple_coordinates], by rw [smul_add, smul_inv_smul₀ (by simp), map_add, hs, ← v, add_sub_cancel]⟩⟩
  · rintro ⟨s, o, m', rfl⟩
    obtain ⟨x', u', v'⟩ := derivation_tower_empty_tail e m'
    have w : (e.σ (μ + s)).1 ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲) (e.σ μ).1 :=
      ⟨x'.1, (bounded_subspace_eq_map_rational_span e).ge ⟨_, Submodule.smul_mem _ (2 * I) o, by rw [v, v', smul_add, map_add, add_sub_cancel_left]⟩⟩
    obtain ⟨S, -, hS⟩ := (((a.l.module_condition_1 g r).2.2 _ x.1).2.2.2.2.2 𝔲 e.auxiliary_polynomial_substitution_1.1).2.2.2.subset w
    refine ⟨w, (B.prod_map_permuted_ratio.2.1 _ _).2 ⟨B.real_bound_of_theta_relations.2.2.2.2.1.mapsTo x'.1.2, x'.2⟩, ?_⟩
    rw [PeriodDomainRepresentation.image_kernel_factorizations, PeriodDomainRepresentation.image_kernel_factorizations, show (e.σ (μ + s)).2 = (e.σ μ).2 from funext fun i => ofReal_injective (congrFun (u'.trans (k s o)) i),
      show local_component_lifting (e.σ (μ + s)).1 = local_component_lifting (e.σ μ).1 by rw [hS]; ext; simp [local_component_lifting, is_admissible_matrix.idempotent_glue_mul], sub_self]
    exact zero_mem _
theorem rel_index_bound_and_finite_cover (x : LieHeightHypotheses) : even_theta_relations_condition_5 := by
  intro n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨N, hN, l⟩ := lift e a h₀
  refine supported_mono_of_le (polynomial_backward_orbit_and (a.b.analytic_number_field_condition g) (bounded_generated_family_transfer e a h₀)) ?_
  rintro M hM ⟨⟨c, 𝒯, G⟩, d⟩
  have b := a.b.adm_100 g r M c 𝒯 G
  have p : ∀ {β}, β ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M → laurent_series_compatible β := fun h => ((b.mem _).1 h).1
  have lv := fun M => (x.lv B.D M).1
  replace d : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∀ μ' ∈ prime_quotient_substitution_relations D μ₀, ∀ β ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M, ∀ δ ∈ B.D.norm_kronecker_eq_mul M, _ → _ := fun μ m μ' m' β s δ t =>
    d μ m μ' m' β δ (p s) ((lv M δ).1 t).1 (fun i j => (b.symplectic_phase_eq β s).1.elim (fun h => .trans ⟨2, by push_cast; ring⟩ (h i j)) fun h => by
      obtain ⟨F, hF, -⟩ := ordered_iso_mul_inv e a
      obtain rfl := h.1
      simpa using congrFun (congrFun hF i) i) (b.symplectic_phase_eq β s).2 ((lv M δ).1 t).2
  have c1 : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∀ μ' ∈ prime_quotient_substitution_relations D μ₀, e.σ μ' ∈ PeriodDomainRepresentation.mem_of_iterate_smul_relation M {e.σ μ} ↔ ∃ γ ∈ map_111 e M, μ' = minpoly_eq_of_monic_irreducible ℂ (inv_height_bound_iff_mul_mem γ) *ᵥ μ := fun μ m μ' m' => by
    constructor
    · rintro ⟨β, s, δ, t, _, rfl, w⟩
      obtain ⟨u, i, R⟩ := d μ m μ' m' β s δ t w
      obtain ⟨u', i', R'⟩ := d μ' m' μ m _ (inv_mem s) _ (inv_mem t) (Prod.ext (by
        have q := fun β s => ((a.l.group_field_condition g r).2.2.1 β (p s)).1
        simp only [w, (a.G.f.matrix_nondegenerate _).1]
        rw [← ((a.l.analytic_matrix_condition_20 g r _ (derivation_tower_empty_tail e m).1.1).2.2.2 _ (q _ s)).2.2 _ (q _ (inv_mem s)), (germ_inverse_identities β).2, ((a.G.f.matrix_nondegenerate _).2.2.1 _).1])
        (by simp only [w, arithmeticAction_1]; rw [mulVec_mulVec, (lift_mul_inv_and_inv_mul δ).2, one_mulVec]))
      have := R.mul R'
      rw [(germ_inverse_identities β).1, (matrix_mul_inv_and_inv_mul δ).1] at this
      obtain ⟨γ, rfl⟩ := exists_integral_transform_lift i i' this.tendsto_of_flat_valuation_transfer
      have v := R.eventually_analytic_orbit_relation a (p s) ((lv M δ).1 t).1 m
      exact ⟨γ, ⟨β, s, δ, t, R⟩, specialization_injective_on_relations e m' v.1 (w.trans v.2)⟩
    · rintro ⟨γ, ⟨β, s, δ, t, R⟩, rfl⟩
      exact ⟨β, s, δ, t, _, rfl, (R.eventually_analytic_orbit_relation a (p s) ((lv M δ).1 t).1 m).2.symm⟩
  refine ⟨map_111 e M, ⟨fun γ ⟨β, s, δ, t, R⟩ => R.algebraic_adjoin_of_dimension_gap a (p s) ((lv M δ).1 t).1 (p (inv_mem s)) ((lv M _).1 (inv_mem t)).1, ?_⟩,
    fun γ h => h, fun μ m μ' m' => ⟨(c1 μ m μ' m').trans (exists_congr fun γ => and_congr_right fun _ => ?_), ?_, ?_⟩⟩
  · have := NeZero.of_pos hN
    have := NeZero.of_pos hM
    obtain ⟨T, f, h⟩ := exists_ring_model_of_galois_rat_func (Q := fun γ => ∃ (β : GermExpressionBound (g + r)) (δ : matrix_transformation_group B.D.n), laurent_series_compatible β ∧ finite_scale_index.real_matrix_condition B.D.L B.D.y₀ δ ∧
      Bou_100 e (exists_derivation_over_algebraic_extension β.1) (inv_height_bound_iff_mul_mem δ) (inv_height_bound_iff_mul_mem γ)) (fun γ _ => exists_congruent_lift_of_small_coordinates (ZMod N) γ) fun γ i γ' i' h => l _ (real_condition_inv_mul i i') (by simpa using real_condition_inv_mul i' i) (germ_bound_of_coordinate_lifts h)
    obtain ⟨S, hS⟩ := b.fin
    choose β δ p1 p2 projection_eq_of_bracket_eq_zero using fun (γ : matrix_transformation_group n) (h : ∃ (β : GermExpressionBound (g + r)) (δ : matrix_transformation_group B.D.n), laurent_series_compatible β ∧ finite_scale_index.real_matrix_condition B.D.L B.D.y₀ δ ∧
      Bou_100 e (exists_derivation_over_algebraic_extension β.1) (inv_height_bound_iff_mul_mem δ) (inv_height_bound_iff_mul_mem γ)) => h
    choose t t1 _ t2 using fun β h => (hS β h).2
    have o := fun γ h => (lv 1 _).2 ⟨p2 γ h, fun _ _ => one_dvd _⟩
    obtain ⟨T', f', h'⟩ := exists_ring_model_of_galois_rat_func (Q := (· ∈ map_111 e M)) (fun γ h => ((⟨_, t1 _ (p1 γ h)⟩ : S), exists_congruent_lift_of_small_coordinates (ZMod M) (δ γ h))) fun γ i γ' i' h =>
      ⟨(β γ i)⁻¹ * β γ' i', by
        have := mul_mem (inv_mem (t2 _ (p1 γ i))) (t2 _ (p1 γ' i'))
        rwa [show t _ (p1 γ i) = t _ (p1 γ' i') from congrArg (·.1.1) h, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this,
      _, (lv M _).2 ⟨((lv 1 _).1 (mul_mem (inv_mem (o γ i)) (o γ' i'))).1, germ_bound_of_coordinate_lifts (congrArg Prod.snd h)⟩, by
        rw [germ_map_mul_1, show inv_height_bound_iff_mul_mem _ = _ from lift_mul_eq_lift_add _ _, show inv_height_bound_iff_mul_mem _ = _ from lift_mul_eq_lift_add _ _]
        exact ((projection_eq_of_bracket_eq_zero γ i).exi_104 (germ_inverse_identities _).2 (matrix_mul_inv_and_inv_mul _).2 (matrix_mul_inv_and_inv_mul _).1).mul (projection_eq_of_bracket_eq_zero γ' i')⟩
    refine ⟨_, f.image2 (· * ·) f', fun γ i => ?_⟩
    obtain ⟨u, m, k⟩ := h γ i
    obtain ⟨v, m', k'⟩ := h' _ k
    exact ⟨_, Set.mem_image2_of_mem m m', by rwa [_root_.mul_inv_rev, mul_assoc]⟩
  · rw [cast_group_matrix_eq]
    refine ⟨fun h => ⟨0, zero_mem _, by rwa [ad_zero_2, add_zero, mul_one]⟩, fun ⟨s, o, h⟩ => ?_⟩
    rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (by rintro _ ⟨_, rfl, rfl⟩; exact funext fun _ => Rat.cast_zero) o,
      ad_zero_2, add_zero, mul_one] at h
  · rintro ⟨β, s, δ, t, z, w, k⟩
    obtain ⟨v, o, m1, rfl⟩ := (exists_translated_relation e a m).1 w
    obtain ⟨γ, i, h⟩ := (c1 _ m1 _ m').1 ⟨β, s, δ, t, _, rfl, k⟩
    exact ⟨γ, i, v, o, by rwa [← mulVec_mulVec, adjoint_shift_eq_add e a m h₀ (exists_germ_power_bound o), ← cast_group_matrix_eq]⟩
  · rintro ⟨γ, i, v, o, h⟩
    rw [← mulVec_mulVec, adjoint_shift_eq_add e a m h₀ (exists_germ_power_bound o), ← cast_group_matrix_eq] at h
    obtain ⟨β, s, δ, t, R⟩ := inv_mem i
    have m1 := (R.eventually_analytic_orbit_relation a (p s) ((lv M δ).1 t).1 m').1
    rw [h, mulVec_mulVec, ← map_rational_matrix_mul_1, (matrix_mul_inv_and_inv_mul γ).2, matrix_invariant_one, one_mulVec] at m1
    obtain ⟨β, s, δ, t, _, rfl, k⟩ := (c1 _ m1 _ m').2 ⟨γ, i, h⟩
    exact ⟨β, s, δ, t, _, (exists_translated_relation e a m).2 ⟨v, o, m1, rfl⟩, k⟩
end ArithmeticMatrix.ProjectiveVarieties_1
