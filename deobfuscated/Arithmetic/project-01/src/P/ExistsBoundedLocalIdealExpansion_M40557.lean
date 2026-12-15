import P.RationalBoxApproximation_M48317
import P.PolynomialExpressionBoundMapOfMonomial_M21059
import P.ExistsUniformValuationBoundOfIsAlgebra_M31903
set_option autoImplicit false

namespace CanonicalHeights_1.P.FinitePolynomialFamily
theorem exists_bounded_local_ideal_expansion : universal_height_condition fun {_ _ A _ _} _ => A.dim = 0 → ∀ a : TranslatedThresholdFamily A, a = 0 := fun K _ A m c s z a => by
  have : IsEmpty (Fin A.dim) := ⟨fun i => (Nat.not_lt_zero _ (i.2.trans_eq z)).elim⟩
  obtain ⟨w, h⟩ := s.emb.base.exists_theta_mem_mul_with_smul_identity a
  rw [Subsingleton.elim w 0] at h
  exact s.emb.base.ker.2 a h
theorem gen {K : Ground_1} {A : w_arith.AbelianHeights_1.AbelianVariety_1 K} {S : Set (cartier_image_condition A)} {P : cartier_image_condition A} (m : P ∈ S)
    (d : ∀ O : A.toOver.left.Opens, Nonempty O → ∃ R ∈ (AddSubgroup.zmultiples P : Set (cartier_image_condition A)), point_lies_in_open R O) : projective_polynomial_condition S :=
  ⟨1, one_ne_zero, fun O o => by
    obtain ⟨_, ⟨j, rfl⟩, w⟩ := d O o
    have k : P ∈ module S := AddSubgroup.subset_closure ⟨P, m, CategoryTheory.CategoryStruct.id _, inferInstance,
      (CategoryTheory.Category.comp_id _).symm⟩
    refine ⟨_, ?_, w⟩
    rw [one_nsmul]
    exact zsmul_mem k j⟩
theorem field_tower_derivation_property_of_uniformity (hk : siegel_uniformization_of_galois_compatibility) (vanishing_of_monomial_relations : irreducibility_polynomial_measure_condition) (mod : uniform_valuative_condition) (exists_period_isogeny_data_1 : ideal_factorization_condition_1) (can : small_integral_dedekind_field_condition) (exists_independent_descent : number_field_prime_condition_16) (fin : complex_family_condition) (var : arithmetic_chart_condition) (canonical_height_of_integral_form : graded_vanishing_filtration_height_bound) :
    field_tower_derivation_property fun {_ T _} _ _ _ k _ _ x _ => ∀ (h : ℕ) (a : T), {b : T | 2 • b = 0}.encard = (4 ^ h : ℕ) → a ≠ 0 → (∀ m : ℤ, LocalAutomorphismCompatibility k (x (m • a))) →
      (∀ p q, padic_matrix_polynomial_condition (fun m : ℤ => x (m • a)) (p * q) → padic_matrix_polynomial_condition (fun m : ℤ => x (m • a)) p ∨ padic_matrix_polynomial_condition (fun m : ℤ => x (m • a)) q) →
      ∃ g ≤ h, 1 ≤ (2 * Module.finrank ℚ k : ℝ) ^ ack 11 g * exists_ring_realization_of_stabilizer (ht ∘ x) a := by
  intro ι T D _ _ _ k R β x ξ τ M h a two a0 exists_invariant_of_bounded_degree ir
  obtain ⟨L, G, eq, -⟩ := mod ι T D k R β x ξ τ M
  obtain ⟨Γ, hΓ⟩ := (vanishing_of_monomial_relations ι T x L eq.mem_of_coordinate_extension).1 (AddSubgroup.zmultiples a)
  have := Fintype.card_pos_iff.1 (two_pos.trans_le M.le.2.2)
  obtain ⟨m0, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := fg_adjoin_and_is_transcendence_basis (fun e R h => (wit_100.exists_homogeneous_word_expansion Q (Equiv.refl ι) h).imp fun _ o => o.2) M.cut (exists_independent_descent ι T D k R β x ξ τ M) exists_invariant_of_bounded_degree ir hΓ
  have := M.fd
  have : NumberField k := ⟨⟩
  obtain ⟨A, c, θ, σ, v1, v2, v3⟩ := var k ι Γ (fun b => x b) L ⟨fun a => eq.mem_of_coordinate_extension.ne a, fun a b => eq.mem_of_coordinate_extension.add a b⟩ eq.generated_algebra_1
    (fun a b o => Subtype.ext (M.inj _ _ o)) s1 s2 mul_vec_eq_zero_of_det_ne_zero
  obtain ⟨P, hP⟩ := v2 ⟨a, m0⟩ (by simpa only [one_smul] using exists_invariant_of_bounded_degree 1)
  obtain ⟨s⟩ := exists_period_isogeny_data_1 k A _ c
  have z : A.dim ≠ 0 := fun o => a0 (congrArg Subtype.val (hP.symm.trans ((congrArg θ (exists_bounded_local_ideal_expansion k A _ c s o _)).trans (map_zero θ))))
  have e : c.iff_exists_bounded_block_data P = exists_ring_realization_of_stabilizer (ht ∘ x) a := by
    have w : ∀ j : ℕ, (ht ∘ s.y) (j • up A P) = (ht ∘ x) (j • a) := fun j => (height_eq_of_complex_coordinates_eq hk σ (v1 _ s.emb.scalar_tower_polynomial_comparison _)).trans (by
      rw [map_nsmul, hP]
      rfl)
    rw [(can k A _ c s).2]
    unfold exists_ring_realization_of_stabilizer
    simp only [w]
  refine ⟨A.dim, ?_, ?_⟩
  · obtain ⟨H, ϑ, t1, -, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1⟩ := s.emb.exists_rational_intertwiner_of_weight_vanishing
    have o := Set.encard_le_encard_of_injOn (f := fun b : TranslatedThresholdFamily A => (θ b).1) (s := {b | 2 • b = 0}) (t := {b | 2 • b = 0})
      (fun b o => congrArg Subtype.val ((map_nsmul θ 2 b).symm.trans ((congrArg θ o).trans (map_zero θ))))
      (Subtype.val_injective.comp θ.injective).injOn
    rw [two, (fin _ _ _ _ _ _ H ϑ _ ⟨s.emb.base, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1⟩).2] at o
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).1 (Nat.cast_le.1 o)
  · refine (canonical_height_of_integral_form k A _ c s z _ (gen (P := P) e.le (v3 _ fun b n q w => hΓ.le b.2 n q ?_))).1
    rintro _ ⟨j, rfl⟩
    exact w (j • ⟨a, m0⟩) ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, by rw [← hP, ← map_zsmul, ← map_zsmul]⟩
end CanonicalHeights_1.P.FinitePolynomialFamily

open CanonicalHeights_1.P.FinitePolynomialFamily in
theorem CanonicalHeights_1.P.canonical_height_induction (hk : CanonicalHeights_1.siegel_uniformization_of_galois_compatibility) (ql : CanonicalHeights_1.quadratic_scaling_and_torsion_invariance) (vanishing_of_monomial_relations : CanonicalHeights_1.irreducibility_polynomial_measure_condition) (mod : CanonicalHeights_1.uniform_valuative_condition) (homogeneous_system_of_integral_extension : CanonicalHeights_1.etale_solution_specialization_lift) (scalar_tower_polynomial_comparison : CanonicalHeights_1.dedekind_number_field_condition_21) (exists_period_isogeny_data_1 : CanonicalHeights_1.ideal_factorization_condition_1) (isolate_weight_component : CanonicalHeights_1.prime_ideal_condition_9)
    (ind : CanonicalHeights_1.analytic_differentiability_condition_3) (exists_generators_and_derivations : CanonicalHeights_1.exists_compatible_level_operators) (can : CanonicalHeights_1.small_integral_dedekind_field_condition) (rat : CanonicalHeights_1.theta_valuation_condition) (exists_independent_descent : CanonicalHeights_1.number_field_prime_condition_16) (canonical_height_group_property_1 : CanonicalHeights_1.arithmetic_scheme_condition_2) (fin : CanonicalHeights_1.complex_family_condition) (var : CanonicalHeights_1.arithmetic_chart_condition) (canonical_height_of_integral_form : CanonicalHeights_1.graded_vanishing_filtration_height_bound)
    (tor : CanonicalHeights_1.rational_box_arithmetic_condition) (canonical_height_torsion_reduction : CanonicalHeights_1.padic_polynomial_alternative_of_torsion) (canonical_heights_of_absolute_bound : CanonicalHeights_1.ackermann_growth_inequalities) : CanonicalHeights_1.encard_small_points_le_of_torsion := by
  intro cg K _ A m c
  obtain ⟨s⟩ := exists_period_isogeny_data_1 K A m c
  have inj := (scalar_tower_polynomial_comparison K A m c).2.1
  have d0 := Module.finrank_pos (R := ℚ) (M := K)
  rcases eq_or_ne A.dim 0 with z | z
  · exact (Set.encard_le_one_iff.2 fun a b _ _ => inj ((exists_bounded_local_ideal_expansion K A m c s z _).trans (exists_bounded_local_ideal_expansion K A m c s z _).symm)).trans
      (Nat.one_le_cast.2 (pow_pos (mul_pos two_pos d0) _))
  obtain ⟨-, T, _, x, τ, ρ, p⟩ := homogeneous_system_of_integral_extension _ s.e s.W s.κ s.ε s.θ s.dyadic_quadratic_valuation_bound
  obtain ⟨ψ, h1, -, h3, -⟩ := isolate_weight_component K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ p
  obtain ⟨f1, -, -, lie_bracket_matrix_intertwine, -⟩ := hF _ (h1 4).1
  have r := rat K A m c s T x τ ρ p _ (h1 4).1 _ 1 f1 (h1 4).2
  have M := exists_generators_and_derivations K A m c s T x τ ρ p z
  obtain ⟨Λ, u, H, ϑ, base_point_free_section_bound, -⟩ := canonical_height_group_property_1 _ s.e s.W s.κ s.ε s.θ s.dyadic_quadratic_valuation_bound T x τ ρ p
  obtain ⟨group_action_of_lie_data, two⟩ := fin _ _ T _ Λ u H ϑ x base_point_free_section_bound
  obtain ⟨evr_100, blm_100, -⟩ := (canonical_heights_of_absolute_bound A.dim).1 (Nat.pos_of_ne_zero z)
  have n := pow_le_pow_of_exponent_bound d0 s.fd.2 (ack_le_ack (by decide : 7 ≤ 8) le_rfl) evr_100 (ack_le_ack (by decide : 10 ≤ 13) le_rfl)
  refine ((Set.encard_le_encard_of_injOn (f := fun P => F (ψ 4) (CanonicalHeights_1.up A P)) (fun P hP => ?_) ((lie_bracket_matrix_intertwine h3).comp inj).injOn).trans
    (tor cg _ T _ s.k _ _ x _ τ M (group_action_of_lie_data _ (iterate_two_pow_le_ack _)))).trans (Nat.cast_le.2 n)
  refine ⟨(r P).1, by_contra fun mul_le_small_rpow => ?_⟩
  obtain ⟨n, n0, hn, ir⟩ := canonical_height_torsion_reduction cg K A m c s T x τ ρ p z _ (h1 4).1 _ 1 f1 (h1 4).2 P
  obtain ⟨g, le, o⟩ := field_tower_derivation_property_of_uniformity hk vanishing_of_monomial_relations mod exists_period_isogeny_data_1 can exists_independent_descent fin var canonical_height_of_integral_form _ T _ s.k _ _ x _ τ M _ _ two
    (fun o => mul_le_small_rpow (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n0, o⟩)) (fun j => by
      have o := (r (j • n • P)).1
      rwa [map_zsmul, map_nsmul, map_zsmul, map_nsmul] at o) ir
  have q := (can K A m c s).1.2
  have e : c.iff_exists_bounded_block_data (n • P) = ((n : ℤ) : ℝ) ^ 2 * c.iff_exists_bounded_block_data P := by
    rw [← natCast_zsmul]
    exact (ql _ _ q).1 n P
  have w := (r (n • P)).2
  rw [e, map_nsmul, map_nsmul] at w
  exact power_growth_estimate_of_le_pow d0 s.fd.2 (ack_le_ack le_rfl le) (ack_pos _ _) blm_100 hn o w hP (q.1 P)
