import P.ExistsUniformBoundOfSmallSqIntegral_M83250
import P.ExistsExponentialCountingParameters_M92621
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P
open CategoryTheory AlgebraicGeometry int_106 DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap Matrix Module Additive NumberField
open w_arith.AbelianHeights_1 (AbelianVariety_1)

theorem GroupPowers.fg_adjoin_and_is_transcendence_basis {K : Ground_1} {A : AbelianVariety_1 K} {m : ℕ} {c : ProjectiveCoordinateCover A m} (s : AbelianUniformizationData_1 c) {a b : SeparatingLevelCoordinates A.dim (8 * A.dim)}
    (ha : a ∈ s.Hom) (hb : b ∈ s.Hom) : a - b ∈ s.Hom := by
  obtain ⟨⟨N, h1⟩, h2⟩ := ha
  obtain ⟨⟨N', h3⟩, h4⟩ := hb
  refine ⟨⟨N - N', fun v => ?_⟩, fun v wed_100 => sub_mem (h2 v wed_100) (h4 v wed_100)⟩
  obtain ⟨P, hP⟩ := s.dyadic_quadratic_valuation_bound.sg.exists_continuous_linear_equiv_uniformization
  have r : ∀ p q : auxiliary_index_type (Fin (8 * A.dim)), chain_of_injective_reindexing (p - q) = chain_of_injective_reindexing p - chain_of_injective_reindexing q := fun p q => by ext <;> simp [chain_of_injective_reindexing]
  rw [sub_mulVec, ← h1, ← h3, LinearMap.sub_apply, r, ← hP, map_sub]

theorem den (canonical_height_bound : CanonicalHeights_1.uniform_height_difference_bound) (degree_product_le : CanonicalHeights_1.differential_span_condition_2) (closed_of_valuation_comparison : CanonicalHeights_1.SubobjectUltraproduct) (canonical_height_group_property : CanonicalHeights_1.arithmetic_differential_hypothesis) (homogeneous_system_of_integral_extension : CanonicalHeights_1.etale_solution_specialization_lift) (canonical_height_of_finite_fibers : CanonicalHeights_1.theta_number_field_differential_condition) (scalar_tower_polynomial_comparison : CanonicalHeights_1.dedekind_number_field_condition_21)
    (isolate_weight_component : CanonicalHeights_1.prime_ideal_condition_9) (ind : CanonicalHeights_1.analytic_differentiability_condition_3) (binary_quadratic_form : CanonicalHeights_1.linear_lift_of_pushforward) (exists_generators_and_derivations : CanonicalHeights_1.exists_compatible_level_operators) (rat : CanonicalHeights_1.theta_valuation_condition) : CanonicalHeights_1.intermediate_field_polynomial_condition_5 := by
  intro K _ A m c s hA B t lw ⟨n, n0, ge⟩
  obtain ⟨⟨L, hL⟩, T, _, x, τ, ρ, pt⟩ := homogeneous_system_of_integral_extension _ s.e s.W s.κ s.ε s.θ s.dyadic_quadratic_valuation_bound
  have dyadic_quadratic_valuation_bound := exists_generators_and_derivations K A m c s T x τ ρ pt hA
  obtain ⟨ψ, e1, e2, -, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩ := isolate_weight_component K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ pt
  obtain ⟨c1, c2, -, -, curve_point_bound_of_auxiliary_bounds⟩ := (scalar_tower_polynomial_comparison K A m c).2.2 s.y s.emb.scalar_tower_polynomial_comparison
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := closed_of_valuation_comparison _ T _ s.k _ _ x _ τ dyadic_quadratic_valuation_bound
  have analytic_at_of_local_condition : s.l ≠ 0 := s.un.iso.ne
  have sp := canonical_height_of_finite_fibers _ s.e s.W s.κ s.ε s.θ s.dyadic_quadratic_valuation_bound s.k s.fd.1 fun γ N n0 => (s.law γ N n0).imp fun U u => ⟨u.1, u.2.1, trivial⟩
  have fin := GroupPowers.scaled_power_bound B _ _ _ _ _ _ _ finrank_pos s.fd.2 (canonical_height_bound.1 4 5 _ _ (Nat.le_succ 4) le_rfl)
    (le_trans (le_add_left (Nat.succ_pos 65535)) (canonical_height_bound.2.1 5 _)) (degree_product_le _ (Nat.pos_of_ne_zero hA)).1 t
  generalize (2 * finrank ℚ s.k) ^ ack 7 (8 * A.dim) = C at sp fin
  obtain ⟨⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, polynomial_family_relation_of_det_bound, ad, cont_diff_at_smul_fderiv_apply⟩ := GroupPowers.additive_closure_of_sub s.Hom F ⟨_, (e1 4).1⟩ fun a ha b hb =>
    ⟨GroupPowers.fg_adjoin_and_is_transcendence_basis s ha hb, (hF a ha).2.2.2.2.1 b hb⟩
  have hY : ∀ y : SeparatingLevelCoordinates (8 * A.dim) (8 * A.dim), (RelativelyClosedPullbackField s.W s.W C y ∧ ∀ l ∈ NondegenerateAdjointRepresentation _, y l ∈ NondegenerateAdjointRepresentation _) → y ∘ₗ ψ 4 ∈ s.Hom := fun y hy =>
    ⟨(finite_prime_condition_of_max_valuation_diff C y hy.1).imp fun N h => h.1, fun a ha => hy.2 _ ((e1 4).1.2 a ha)⟩
  obtain ⟨S, hS⟩ : ∃ S : Set T, ∀ b, b ∈ S ↔ ∃ (y : SeparatingLevelCoordinates (8 * A.dim) (8 * A.dim)) (P : CanonicalHeights_1.cartier_image_condition A),
    (RelativelyClosedPullbackField s.W s.W C y ∧ ∀ l ∈ NondegenerateAdjointRepresentation _, y l ∈ NondegenerateAdjointRepresentation _) ∧ c.iff_exists_bounded_block_data P ≤ t ∧ b = F (y ∘ₗ ψ 4) (up A P) := ⟨setOf _, fun _ => Iff.rfl⟩
  obtain ⟨Γ, hΓ⟩ := u1 (AddSubgroup.closure S)
  have shifted_commutator_sandwich_eq_zero : ∀ P, c.iff_exists_bounded_block_data P ≤ t → ∀ y ∈ AddSubgroup.closure {y' | RelativelyClosedPullbackField s.W s.W C y' ∧ ∀ l ∈ NondegenerateAdjointRepresentation _, y' l ∈ NondegenerateAdjointRepresentation _},
      y ∘ₗ ψ 4 ∈ s.Hom ∧ F (y ∘ₗ ψ 4) (up A P) ∈ AddSubgroup.closure S := fun P hP y hy => by
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact ⟨hY y hy, AddSubgroup.subset_closure ((hS _).2 ⟨y, P, hy, hP, rfl⟩)⟩
    | zero => rw [LinearMap.zero_comp, determinant_product_equations_of_fintype]; exact ⟨map_zeta_ratio_inv_action, zero_mem _⟩
    | add a b _ _ ha hb => rw [LinearMap.add_comp, (ad _ ha.1 _ hb.1).2]; exact ⟨(ad _ ha.1 _ hb.1).1, add_mem ha.2 hb.2⟩
    | neg a _ ha => rw [LinearMap.neg_comp, (polynomial_family_relation_of_det_bound _ ha.1).2]; exact ⟨(polynomial_family_relation_of_det_bound _ ha.1).1, neg_mem ha.2⟩
  have mul_106 : ∀ i, ∀ R ∈ CanonicalHeights_1.module {P | c.iff_exists_bounded_block_data P ≤ t}, F (s.l • ψ i) (up A R) ∈ AddSubgroup.closure S := fun i R hR => by
    refine (AddSubgroup.closure_le (AddSubgroup.comap ((F (s.l • ψ i)).comp (up A)) (AddSubgroup.closure S))).2 ?_ hR
    rintro _ ⟨P, hP, f, hf, rfl⟩
    obtain ⟨a, y, -, a2, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := integral_polynomial_hypothesis_of_aux_conditions f i hf
    obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := shifted_commutator_sandwich_eq_zero P hP y (sp y mixed_anticommutator_eq_scaled_delta y2)
    have distinguished_value_2 : y ∘ₗ ψ 4 = (s.l • ψ i) ∘ₗ a := h_le_4472
    rw [distinguished_value_2] at bracket_quadratic_form_le definable_formula_exists_arrays
    rw [(hF _ (cont_diff_at_smul_fderiv_apply _ (e1 i).1 _).1).2.2.2.2.2 f a hf bracket_quadratic_form_le a2, ← (binary_quadratic_form K A m c s f hf).2.2.1] at definable_formula_exists_arrays
    exact definable_formula_exists_arrays
  have scaled_product_le_scaled_sq : ∀ b, τ b ∈ Γ := fun b => by
    rw [e2 b, map_sum]
    refine sum_mem fun i _ => ?_
    have h1 := cont_diff_at_smul_fderiv_apply _ (cont_diff_at_smul_fderiv_apply _ (e1 i).1 s.l).1 n
    obtain ⟨w, hw⟩ := GroupPowers.hol_100 (ψ i) n0 analytic_at_of_local_condition (s.φ i b)
    have h2 := ((canonical_height_group_property (TranslatedThresholdFamily A) _ _ s.y (x ∘ F (n • s.l • ψ i)) (RingEquiv.refl Q) (AddEquiv.refl _)
      (fun a => ⟨c1 a, (dyadic_quadratic_valuation_bound.ext L hL).ne _⟩) c2 (hF _ h1.1).2.1 fun a => ⟨1, one_ne_zero, (one_smul Q (s.y a)).symm⟩).1 _).1
      (curve_point_bound_of_auxiliary_bounds {R | n • R ∈ CanonicalHeights_1.module {P | c.iff_exists_bounded_block_data P ≤ t}} ge (s.π w))
    rw [← hw, ← (hF _ h1.1).2.2.1]
    refine hΓ.ge fun e p hp => h2 e p ?_
    rintro _ ⟨R, hR, rfl⟩
    refine hp _ (show F (n • s.l • ψ i) (up A R) ∈ AddSubgroup.closure S from ?_)
    rw [h1.2, AddMonoidHom.nsmul_apply, ← map_nsmul, ← map_nsmul]
    exact mul_106 i _ hR
  have C0 : (0 : ℝ) ≤ 16 * C + 1 := by positivity
  obtain ⟨r1, r2⟩ := mem_subfield_of_algebraic_sequence _ B S ((16 * C + 1) * max t 0) s.fd.2 lw (mul_nonneg C0 (le_max_right _ _)) (fun b hb => by
      obtain ⟨y, P, hy, hP, rfl⟩ := (hS b).1 hb
      obtain ⟨r1, r2⟩ := rat K A m c s T x τ ρ pt _ (hY y hy) _ C (hF _ (hY y hy)).1 (finite_prime_condition_of_max_valuation_diff C y hy.1) P
      exact ⟨r1, r2.trans (mul_le_mul_of_nonneg_left (hP.trans (le_max_left _ _)) C0)⟩)
    fun b e p hp => dyadic_quadratic_valuation_bound.dense b e p (by
      rintro _ ⟨a, rfl⟩
      exact hΓ.le (scaled_product_le_scaled_sq a) e p hp)
  exact ⟨r1.trans (fin r1), fun n a => (r2 n a).trans (fin r1)⟩

end CanonicalHeights_1.P
