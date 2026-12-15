import P.LieRepresentationOfAdjointGeneration_M24506
import P.ThetaLevelHypotheses_M10256
import P.IsIntegralOfPrimeLocalTests_M87970

set_option autoImplicit false
namespace Sym_100.MatrixDerivative_1
open Matrix differential_continuity_condition differential_continuity_condition.OrthogonalCoordinateConditions differential_continuity_condition.intermediate_field_matrix_condition_8 differential_continuity_condition.Top Set
open SiegelGeometry hiding Closed_1 matrix_domain_condition exists_convex_interpolation_data dim local_derivation_defect domain_pair_condition witt_lift_matrix_differential_condition matrix_differential_condition_5 filtered_piece_le_homogeneous_image dyadic_derivation_condition IsForm_1 DifferentiablePointGerm
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → WittCoordinateLift g → WittCoordinateLift g} {j : G → WittCoordinateLift g → ℂ} {ν : WittCoordinateLift g → ℝ}

theorem prime_quotient_substitution_relations (l1 : coefficientNorm_1) (D : ModularDivisibilityData 𝔥 a j ν) (γ : G) (𝔨 : Lie g) (le : 𝔨 ≤ 𝔥) : ∃ h_loc_10035 ≤ 𝔥, a γ '' exists_uniform_specialization_bounds 𝔨 = exists_uniform_specialization_bounds h_loc_10035 := by
  obtain ⟨φ, ψ, h1, h3⟩ := D.rat γ
  have h2 : ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, ∀ Y, is_compatible_complex_structure_1 τ Y → is_compatible_complex_structure_1 (a γ τ) (ψ Y) := fun τ h Y c =>
    (((l1 g).1 _ ((D.mul τ h).2 γ).1.1).2.2.2.2 _).2 (by rw [h3 τ h, (((l1 g).1 τ h.1).2.2.2.2 Y).1 c])
  have mp : ∀ U V : Set (upper_half_plane_relation g ℚ), U ⊆ 𝔥 → (∀ B, B ∈ V ↔ ∃ A : 𝔥, A.1 ∈ U ∧ (φ A).1 = B) →
      (real_span_of_rational_matrices U).map ψ = real_span_of_rational_matrices V := fun U V s h => by
    rw [real_span_of_rational_matrices, real_span_of_rational_matrices, Submodule.map_span]; congr 1; ext Y
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨_, (h _).2 ⟨⟨A, s hA⟩, hA, rfl⟩, (h1 ⟨A, s hA⟩).symm⟩
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨A, hA, rfl⟩ := (h B).1 hB
      exact ⟨_, ⟨A, hA, rfl⟩, h1 A⟩
  have mono : ∀ 𝔩 : Lie g, 𝔩 ≤ 𝔥 → real_span_of_rational_matrices (𝔩 : Set (upper_half_plane_relation g ℚ)) ≤ real_span_of_rational_matrices 𝔥 := fun 𝔩 h =>
    Submodule.span_mono (Set.image_mono h)
  let h_loc_10035 : Lie g := ((𝔨.comap 𝔥.incl).map φ.toLieHom).map 𝔥.incl
  have le' : h_loc_10035 ≤ 𝔥 := by rintro _ ⟨A, -, rfl⟩; exact A.2
  have m1 := mp 𝔨 h_loc_10035 le fun B => ⟨by rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩; exact ⟨A, hA, rfl⟩,
    by rintro ⟨A, hA, rfl⟩; exact ⟨_, ⟨A, hA, rfl⟩, rfl⟩⟩
  have dot_product_singleton_words := mp 𝔥 𝔥 subset_rfl fun B => ⟨fun h => ⟨φ.symm ⟨B, h⟩, (φ.symm ⟨B, h⟩).2, by simp⟩,
    by rintro ⟨A, -, rfl⟩; exact (φ A).2⟩
  have inj : Function.Injective (ψ.restrict (p := real_span_of_rational_matrices 𝔥) (q := real_span_of_rational_matrices 𝔥) fun Y h => dot_product_singleton_words.le ⟨Y, h, rfl⟩) :=
    LinearMap.injective_iff_surjective.2 fun Y => by
      obtain ⟨Z, int_109, e⟩ := dot_product_singleton_words.ge Y.2
      exact ⟨⟨Z, int_109⟩, Subtype.ext e⟩
  refine ⟨h_loc_10035, le', Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨τ, ⟨hτ, Y, hY, c⟩, rfl⟩
    have m : τ ∈ exists_uniform_specialization_bounds 𝔥 := ⟨hτ, Y, mono _ le hY, c⟩
    exact ⟨((D.mul τ m).2 γ).1.1, ψ Y, m1.le ⟨Y, hY, rfl⟩, h2 τ m Y c⟩
  · rintro τ ⟨hτ, Y, hY, c⟩
    obtain ⟨e1, e2⟩ := D.mul τ ⟨hτ, Y, mono _ le' hY, c⟩
    obtain ⟨m, spe_100⟩ := e2 γ⁻¹
    have e : a γ (a γ⁻¹ τ) = τ := by rw [← (spe_100 γ).1, mul_inv_cancel, e1]
    obtain ⟨Z, int_109, rfl⟩ := m1.ge hY
    obtain ⟨Z', hZ', c'⟩ := m.2
    have c2 := h2 _ m Z' c'
    rw [e] at c2
    have u := ((l1 g).1 τ hτ).2.2.2.2
    have : (⟨Z', hZ'⟩ : real_span_of_rational_matrices (𝔥 : Set (upper_half_plane_relation g ℚ))) = ⟨Z, mono _ le int_109⟩ :=
      inj (Subtype.ext (((u _).1 c2).trans ((u _).1 c).symm))
    obtain rfl : Z' = Z := congrArg Subtype.val this
    exact ⟨_, ⟨m.1, Z', int_109, c'⟩, e⟩

theorem affine_pullback_comp_action (D : ModularDivisibilityData 𝔥 a j ν) (γ : G) {f : WittCoordinateLift g → ℂ} (h : f ∈ affine_pullback_mem 𝔥) : (fun τ => f (a γ τ)) ∈ affine_pullback_mem 𝔥 := by
  obtain ⟨h1, C, n, h2⟩ := h
  obtain ⟨-, ψ, -, h3⟩ := D.rat γ
  obtain ⟨C', h4⟩ := matrix_descent_1.valuation_comparison_of_local_agreement ψ
  refine ⟨DifferentiableOn.comp (f := fun (τ : Fin g → Fin g → ℂ) p q => a γ (Matrix.of τ) p q) h1
    (differentiableOn_pi.2 fun p => differentiableOn_pi.2 fun q => (D.integral_of_derivation_valuation_bounds γ).2 p q) fun τ hτ => ((D.mul _ hτ).2 γ).1,
    |C| * C' ^ n, n, fun τ hτ => (h2 _ ((D.mul τ hτ).2 γ).1).trans ?_⟩
  have abv_100 : 0 ≤ hom_200 (a γ τ) := add_nonneg zero_le_one (matrix_descent_1.trace_transpose_mul_nonneg _)
  have h7 : hom_200 (a γ τ) ≤ C' * hom_200 τ := by rw [hom_200, h3 τ hτ]; exact h4 _
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ abv_100 h7 n) (pow_nonneg abv_100 n) (abs_nonneg C)

theorem adjoin_eq_top_of_generators (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (power_growth_estimate_of_le_pow : F.complex_binary_matrix) (q : F.zilber_pink_height_bound_8) : rational_witness_intermediate_field_matrix_cond := by
  intro closed_or_finite_span_obstruction period_matrix_positive_and_eigen group_action_of_lie_data g 𝔥 G _ a j ν d exi_145 τ hτ
  have am := fun γ x hx => ((d.mul x hx).2 γ).1
  have mu := fun δ γ x hx => (((d.mul x hx).2 γ).2 δ).1
  have ist_101 : ∀ γ, ∀ x ∈ exists_uniform_specialization_bounds 𝔥, a γ⁻¹ (a γ x) = x := fun γ x h => by rw [← mu _ _ x h, inv_mul_cancel, (d.mul x h).1]
  have ite_101 : ∀ γ, ∀ x ∈ exists_uniform_specialization_bounds 𝔥, a γ (a γ⁻¹ x) = x := fun γ x h => by rw [← mu _ _ x h, mul_inv_cancel, (d.mul x h).1]
  obtain ⟨d0, analytic_matrix_lift_unique⟩ := period_matrix_positive_and_eigen g 𝔥 τ ⟨hτ.1, d.sp, hτ.2.elim fun Y u => (((l1 g).1 τ hτ.1).2.2.2.2 Y).1 u.2 ▸ u.1⟩
  obtain ⟨G₁, f1, exists_spanning_field_generators, up⟩ : ∃ G₁ : Subgroup G, G₁.FiniteIndex ∧ G₁.Normal ∧
      ∀ γ ∈ G₁, ∃ δ ∈ vanishes_on_lifts 𝔥, ∀ x ∈ exists_uniform_specialization_bounds 𝔥, a γ x = arithmeticAction_1 δ.1 x :=
    d.up.elim fun G₀ ⟨_, u⟩ => ⟨G₀.normalCore, inferInstance, inferInstance, fun γ h => u γ (G₀.normalCore_le h)⟩
  have exists_uniform_adjoint_residual_bound : ∀ γ (δ : GermExpressionBound g), (∀ x ∈ exists_uniform_specialization_bounds 𝔥, a γ x = arithmeticAction_1 δ.1 x) → ∀ x ∈ exists_uniform_specialization_bounds 𝔥, a γ⁻¹ x = arithmeticAction_1 (δ⁻¹).1 x :=
    fun γ δ h x hx => by rw [← inverse_action_action exists_square_decomposition_of_quartic δ (am γ⁻¹ x hx).1, ← h _ (am γ⁻¹ x hx), ite_101 γ x hx]
  have scaled_det_eq_of_mem_span : ∀ γ γ' (δ δ' : GermExpressionBound g), (∀ x ∈ exists_uniform_specialization_bounds 𝔥, a γ x = arithmeticAction_1 δ.1 x) → (∀ x ∈ exists_uniform_specialization_bounds 𝔥, a γ' x = arithmeticAction_1 δ'.1 x) →
      ∀ x ∈ exists_uniform_specialization_bounds 𝔥, a (γ * γ') x = arithmeticAction_1 (δ * δ').1 x := fun γ γ' δ δ' h h' x hx => by
    rw [mu _ _ x hx, arithmetic_action_mul_1 exists_square_decomposition_of_quartic _ _ hx.1, h _ (am γ' x hx), h' x hx]
  let Γ : Subgroup (vanishes_on_lifts 𝔥) :=
    { carrier := {δ | ∃ γ ∈ G₁, ∀ x ∈ exists_uniform_specialization_bounds 𝔥, a γ x = arithmeticAction_1 δ.1.1 x}
      one_mem' := ⟨1, one_mem _, fun x h => (d.mul x h).1.trans (arithmetic_action_one_eq_id exists_square_decomposition_of_quartic x).symm⟩
      mul_mem' := fun ⟨γ, u, v⟩ ⟨γ', u', v'⟩ => ⟨γ * γ', mul_mem u u', scaled_det_eq_of_mem_span _ _ _ _ v v'⟩
      inv_mem' := fun ⟨γ, u, v⟩ => ⟨γ⁻¹, inv_mem u, exists_uniform_adjoint_residual_bound _ _ v⟩ }
  have h_loc_19674 : Γ.FiniteIndex := by
    obtain ⟨Λ, h_loc_18876, h⟩ := exi_145
    choose c hc using fun δ : Λ => h δ δ.2
    have : Finite (Λ ⧸ Γ.subgroupOf Λ) := Finite.of_injective (fun y => (QuotientGroup.mk (c y.out) : G ⧸ G₁)) fun y y' e => by
      rw [← y.out_eq', ← y'.out_eq']
      exact QuotientGroup.eq.2 ⟨_, QuotientGroup.eq.1 e, scaled_det_eq_of_mem_span _ _ _ _ (exists_uniform_adjoint_residual_bound _ _ (hc _)) (hc _)⟩
    have h1 : (Γ ⊓ Λ).index ≠ 0 := by
      rw [← Subgroup.relIndex_mul_index (inf_le_right : Γ ⊓ Λ ≤ Λ), Subgroup.inf_relIndex_right]
      exact mul_ne_zero Subgroup.index_ne_zero_of_finite h_loc_18876.1
    exact ⟨fun e => h1 (Nat.eq_zero_of_zero_dvd (e ▸ Subgroup.index_dvd_of_le inf_le_left))⟩
  have st : ∀ E ⊆ exists_uniform_specialization_bounds 𝔥, exists_nsmul_mem_lattice_span (fun δ : vanishes_on_lifts 𝔥 => arithmeticAction_1 δ.1.1) Γ E = exists_nsmul_mem_lattice_span a G₁ E := fun E h => Subset.antisymm
    (fun _ ⟨_, ⟨γ, u, v⟩, x, w, e⟩ => ⟨γ, u, x, w, e.trans (v x (h w)).symm⟩) fun _ ⟨γ, u, x, w, e⟩ =>
      (up γ u).elim fun δ v => ⟨⟨δ, v.1⟩, ⟨γ, u, v.2⟩, x, w, e.trans (v.2 x (h w))⟩
  have is_semisimple_ad_of_commuting : ∀ E ⊆ exists_uniform_specialization_bounds 𝔥, exists_nsmul_mem_lattice_span a ⊤ (exists_nsmul_mem_lattice_span a G₁ E) = exists_nsmul_mem_lattice_span a ⊤ E := fun E h =>
    Subset.antisymm (fun _ ⟨γ, _, _, ⟨δ, _, x, u, e⟩, e'⟩ => ⟨γ * δ, trivial, x, u, by rw [mu _ _ x (h u), ← e, e']⟩)
      fun _ ⟨γ, _, x, u, e⟩ => ⟨γ, trivial, x, ⟨1, one_mem _, x, u, (d.mul x (h u)).1.symm⟩, e⟩
  have exists_alg_equiv_of_fixed_values : ∀ γ, ∀ E ⊆ exists_uniform_specialization_bounds 𝔥, a γ '' exists_nsmul_mem_lattice_span a G₁ E = exists_nsmul_mem_lattice_span a G₁ (a γ '' E) := fun γ E h => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨s, s1, x, u, rfl⟩, rfl⟩
      exact ⟨_, exists_spanning_field_generators.conj_mem s s1 γ, _, ⟨x, u, rfl⟩, by rw [← mu _ _ x (h u), ← mu _ _ x (h u), inv_mul_cancel_right]⟩
    · rintro _ ⟨s, s1, _, ⟨x, u, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, exists_spanning_field_generators.conj_mem' s s1 γ, x, u, rfl⟩, by
        rw [← mu _ _ x (h u), ← mu _ _ x (h u), ← mul_assoc, mul_inv_cancel_left]⟩
  have cl : ∀ W, Closed_1 (exists_uniform_specialization_bounds 𝔥) (filtered_piece_le_homogeneous_image 𝔥 (fun δ : vanishes_on_lifts 𝔥 => arithmeticAction_1 δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 Γ) W ↔
      Closed_1 (exists_uniform_specialization_bounds 𝔥) (affine_pullback_mem 𝔥) W ∧ exists_nsmul_mem_lattice_span a G₁ W = W := fun W =>
    (analytic_matrix_lift_unique Γ W).trans (and_congr_right fun h => by rw [st W (closed_iff_separated_by_functions.1 h).1])
  obtain ⟨p1, p⟩ := group_action_of_lie_data g 𝔥 _ _ _ 1 d0 Γ h_loc_19674
  obtain ⟨⟨p2, -, transpose_mul_form_eq_form_mul, projection_eq_of_bracket_eq_zero, h_arg_12399⟩, closed_pair_orbit_bound, -⟩ := p τ hτ
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound⟩ := q _ G a ⊤ (exists_uniform_specialization_bounds 𝔥) _ (automorphic_forms_2 𝔥 a j ν ⊤) _ (dyadic_derivation_condition 𝔥 a ⊤) p1
    (fun x hx => ⟨(d.mul x hx).1, fun γ _ => ⟨am γ x hx, fun δ _ => mu δ γ x hx⟩⟩)
    (fun W h => by
      obtain ⟨h0, h3⟩ := (cl W).1 h
      obtain ⟨h1, h2⟩ := closed_iff_separated_by_functions.1 h0
      refine ⟨(finite_range fun y : G ⧸ G₁ => a y.out '' W).subset ?_, fun γ _ => (cl _).2 ⟨closed_iff_separated_by_functions.2
        ⟨fun _ ⟨x, u, e⟩ => e ▸ am γ x (h1 u), fun x u n => ?_⟩, by rw [← exists_alg_equiv_of_fixed_values γ W h1, h3]⟩⟩
      · rintro _ ⟨γ, -, rfl⟩
        obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul G₁ γ
        refine ⟨(γ : G ⧸ G₁), ?_⟩
        simp only [hs]
        exact Subset.antisymm (fun _ ⟨x, u, e⟩ => ⟨_, h3.subset ⟨s, s.2, x, u, rfl⟩, (mu γ s x (h1 u)).symm.trans e⟩)
          fun _ ⟨x, u, e⟩ => ⟨_, h3.subset ⟨_, inv_mem s.2, x, u, rfl⟩,
            (mu _ _ x (h1 u)).symm.trans (by rw [mul_inv_cancel_right, e])⟩
      obtain ⟨f, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := h2 _ (am γ⁻¹ x u) fun v => n ⟨_, v, ite_101 γ x u⟩
      refine ⟨_, affine_pullback_comp_action d γ⁻¹ u1, mem_subfield_of_algebraic_sequence, ?_⟩
      rintro _ ⟨y, mixed_anticommutator_eq_scaled_delta, rfl⟩
      exact (congrArg f (ist_101 γ y (h1 mixed_anticommutator_eq_scaled_delta))).trans (triple_sub_one_mul_eq_zero y mixed_anticommutator_eq_scaled_delta))
    (fun W => (closed_or_finite_span_obstruction g 𝔥 G a j ν d ⊤ W).trans (and_congr_left fun e => ⟨fun h => (cl W).2 ⟨h, Subset.antisymm
      (fun _ ⟨γ, _, u⟩ => e.subset ⟨γ, trivial, u⟩) fun x u =>
        ⟨1, one_mem _, x, u, (d.mul x ((closed_iff_separated_by_functions.1 h).1 u)).1.symm⟩⟩, fun h => ((cl W).1 h).1⟩))
    (by
      rintro _ ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, rfl⟩ γ -
      obtain ⟨h_loc_10035, evr_100, blm_100⟩ := prime_quotient_substitution_relations l1 d γ 𝔨 shifted_commutator_sandwich_eq_zero
      exact ⟨h_loc_10035, evr_100, blm_100 ▸ mul_106.image _, by rw [st _ (bounded_arithmetic_theta_mono_congr_1 shifted_commutator_sandwich_eq_zero), st _ (bounded_arithmetic_theta_mono_congr_1 evr_100), exists_alg_equiv_of_fixed_values γ _ (bounded_arithmetic_theta_mono_congr_1 shifted_commutator_sandwich_eq_zero), blm_100]⟩)
    (fun S' => ⟨fun ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, e⟩ => ⟨_, ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, rfl⟩, by
      rw [st _ (bounded_arithmetic_theta_mono_congr_1 shifted_commutator_sandwich_eq_zero)]; exact e.trans (is_semisimple_ad_of_commuting _ (bounded_arithmetic_theta_mono_congr_1 shifted_commutator_sandwich_eq_zero)).symm⟩, by
      rintro ⟨_, ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, rfl⟩, rfl⟩
      exact ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, by rw [st _ (bounded_arithmetic_theta_mono_congr_1 shifted_commutator_sandwich_eq_zero)]; exact is_semisimple_ad_of_commuting _ (bounded_arithmetic_theta_mono_congr_1 shifted_commutator_sandwich_eq_zero)⟩⟩) ⟨transpose_mul_form_eq_form_mul, h_arg_12399⟩
  have hu : ∀ W, exists_bounded_galois_extension (fun p q => ∃ γ, q = a γ p) W = exists_nsmul_mem_lattice_span a ⊤ W := fun W => Set.ext fun _ =>
    ⟨fun ⟨x, u, γ, e⟩ => ⟨γ, trivial, x, u, e⟩, fun ⟨γ, _, x, u, e⟩ => ⟨x, u, γ, e⟩⟩
  refine ⟨⟨fun x hx => ?_, fun W h => (hu W).trans ((closed_or_finite_span_obstruction g 𝔥 G a j ν d ⊤ W).1 h).2, definable_exists_finite_coefficient_data.1, ?_, definable_exists_finite_coefficient_data.2⟩, normal_level_polynomial_bound closed_pair_orbit_bound,
    power_growth_estimate_of_le_pow _ _ _ _ bracket_quadratic_form_le definable_exists_finite_coefficient_data (normal_level_polynomial_bound closed_pair_orbit_bound)⟩
  · have s := singleton_subset_iff.2 hx
    have b := p2 x hx
    rw [show exists_bounded_galois_extension (fun p q => ∃ γ ∈ Γ, q = arithmeticAction_1 γ.1.1 p) {x} = exists_nsmul_mem_lattice_span (fun δ : vanishes_on_lifts 𝔥 => arithmeticAction_1 δ.1.1) Γ {x} from Set.ext fun _ =>
      ⟨fun ⟨x, u, γ, v, e⟩ => ⟨γ, v, x, u, e⟩, fun ⟨γ, v, x, u, e⟩ => ⟨x, u, γ, v, e⟩⟩, st _ s] at b
    rw [hu, ← is_semisimple_ad_of_commuting _ s]
    exact definable_formula_exists_arrays _ b
  · rw [show exists_convex_interpolation_data _ _ _ = _ from eva_104]
    exact projection_eq_of_bracket_eq_zero

end Sym_100.MatrixDerivative_1
