import P.ExistsBoundAfterMatrixMap_M37597
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
open IsLocalRing PowerSeries
variable {Λ : IntegralLieBracketBasis l}

theorem PairedRepresentationBounds.mul_mem_weight_submonoid (γ : PairedRepresentationBounds H R) {t u : transform_compatible n R} (ht : t ∈ T H ⊤) (hu : u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ 1) :
    t * u ∈ weight_submonoid H R (PeriodGrowthBounds (l := l) 1) ∧ ∃ b ∈ weight_submonoid H R (PeriodGrowthBounds (l := l) 1), t * u * b = 1 :=
  let ⟨_, a, b, _⟩ := exists_right_inverse_mem_1 ht; let ⟨_, c, d, _⟩ := γ.exists_right_inverse hu
  ⟨mul_mem (torus_le_weight_submonoid _ ht) (γ.unipotent_le_weight_submonoid (fun _ _ e => e.2.le) hu), _, mul_mem (γ.unipotent_le_weight_submonoid (fun _ _ e => e.2.le) c) (torus_le_weight_submonoid _ a), binary_lie_comparison_property.mul_reverse_mul_eq_one b d⟩
theorem local_number_field_estimate {A B : Type} [CommRing A] [CommRing B] (φ : R →+* A) (ψ : A →+* B) (g : transform_compatible n R) :
    ψ.mapMatrix (φ.mapMatrix g) = (ψ.comp φ).mapMatrix g := rfl
variable (H Λ R) in
def exists_local_projective_coordinates_mod_x : Prop := (∀ t₀ ∈ T H (⊤ : Subring R⟦X⟧), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) →
    ∀ g ∈ G H Λ (⊤ : Subring R⟦X⟧), coordinate_integrality_condition_1 (.span {X}) g t₀ → ∃ k ∈ G H Λ (⊤ : Subring R⟦X⟧), ∃ t ∈ T H (⊤ : Subring R⟦X⟧),
      coordinate_integrality_condition_1 (.span {X}) k 1 ∧ k * g = t * k) ∧
  ∀ y₀ y : complex_coordinate_condition _ R⟦X⟧, LocalProjectiveCoordinates H y₀ → (∀ i, H.wt i ≠ 0 → IsUnit (ad H.L R⟦X⟧ y₀ i i)) → (∀ i, (y - y₀) i ∈ Ideal.span {(X : R⟦X⟧)}) →
    ∃ k ∈ H.K (⊤ : Subring R⟦X⟧), coordinate_integrality_condition_1 (.span {X}) k 1 ∧ LocalProjectiveCoordinates H (k *ᵥ y)
theorem exists_separated_weight_bounds (reg : independent_multiples_small_span_bound) (σ : Std H) : ∃ c, 0 < c ∧ ∀ c', c ≤ c' → ∀ (k : Type) [Field k], IsUnit (c'.factorial : k) →
    SeparatedWeightHypotheses H k ∧ SeparatedWeightBounds H k ∧ ∀ Λ, exists_local_projective_coordinates_mod_x H k Λ :=
  let ⟨c, a, b⟩ := σ.exists_factorial_unit_threshold_of_std; let ⟨d, _, e⟩ := reg n l H σ
  ⟨c + d, by omega, fun c' f k _ u => ⟨(b c' (by omega) k u).1, (b c' (by omega) k u).2, fun Λ =>
    e Λ k⟦X⟧ _ (binary_lie_comparison_property.affine_relations_top_of_factorial_unit (binary_lie_comparison_property.is_unit_factorial_of_le_1 (by omega) (map_natCast (C : k →+* k⟦X⟧) c'.factorial ▸ u.map (C : k →+* k⟦X⟧))))⟩⟩
variable {k : Type} [Field k] (γ : SeparatedWeightHypotheses H k) (δ : SeparatedWeightBounds H k)
include γ δ
theorem SeparatedWeightHypotheses.exists_compatible_intertwiner {t t' h : transform_compatible n k} (ht : t ∈ T H ⊤) (ht' : t' ∈ T H ⊤) (hh : h ∈ G H Λ ⊤) (e : h * t = t' * h) :
    ∃ s ∈ compatible_submonoid H k Λ, s * t = t' * s := by
  obtain ⟨u, u1, s, s1, v, v1, rfl⟩ := γ.exists_double_coset_factorization (binary_lie_comparison_property.bounded_product_of_standard γ.exists_uniformization_lattice) (binary_lie_comparison_property.bounded_product_of_standard γ.exists_uniformization_lattice) hh
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := binary_lie_comparison_property.torus_normalizes_unipotent ht' u1
  obtain ⟨u', mem_subfield_of_algebraic_sequence, -, triple_sub_one_mul_eq_zero⟩ := γ.exists_right_inverse u1
  obtain ⟨v', v2, v3, -⟩ := γ.exists_right_inverse v1
  obtain ⟨r, r1, r2, add_le_mul_add_div⟩ := exists_right_inverse_mem_1 ht
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := binary_lie_comparison_property.torus_normalizes_unipotent r1 v1
  obtain ⟨a, w, b, -⟩ := mul_mem (top_subgroup_le_compatible_submonoid ht') s1
  obtain ⟨a', w', b', -⟩ := mul_mem s1 (top_subgroup_le_compatible_submonoid ht)
  refine ⟨s, s1, (δ.sta_101 (γ.generated_le_weight_submonoid a).1 (by simpa only [map_zero] using b.operator_relations_of_anticommutation 0) a' b' (mul_mem mem_subfield_of_algebraic_sequence mixed_anticommutator_eq_scaled_delta) (mul_mem map_zeta_ratio_inv_action v2) ?_).symm⟩
  rw [mul_assoc u', ← mul_assoc y, ← y2, ← mul_one (t' * u * s), ← v3, ← mul_assoc _ v, mul_assoc t', mul_assoc t', ← e, ← mul_one z, ← add_le_mul_add_div,
    ← mul_assoc z, ← determinant_product_equations_of_fintype]
  simp only [mul_assoc, ← mul_assoc u', ← mul_assoc t r, triple_sub_one_mul_eq_zero, r2, one_mul]
variable [IsAlgClosed k] (weierstrass_invariants_and_torsion_mem : exists_local_projective_coordinates_mod_x H k Λ)
include weierstrass_invariants_and_torsion_mem
theorem SeparatedWeightHypotheses.mul_vec_mem_integer_relation_submodule (y : complex_coordinate_condition n k) : ∃ g ∈ G H ⊤ (⊤ : Subring k), g *ᵥ y ∈ integer_relation_submodule H k (PeriodGrowthBounds (l := l) 1) := by
  obtain ⟨h, d, hd, h0, d1, -⟩ := γ.derivation_frame_base_change
  obtain ⟨F, _, ι, O, B, j, c, s, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, -⟩ := exists_uniform_polynomial_constant k
  have closed_pair_orbit_bound : ∀ a, (c a).1 = C a := RingHom.congr_fun p2
  obtain ⟨a, a1, -, a2⟩ := weierstrass_invariants_and_torsion_mem.2 (C ∘ h) (B.subtype ∘ fun i => c (h i) + s * c (y i - h i)) (map_mem_integral_set (C : k →+* k⟦X⟧) h0)
    (fun i f => by simpa [← map_matrix_ad, hd] using (d1 i f).map (C : k →+* k⟦X⟧)) fun i => Ideal.mem_span_singleton.2 ⟨C (y i - h i), by simp [projection_eq_of_bracket_eq_zero, closed_pair_orbit_bound]⟩
  have t2 := (γ.map (C : k →+* k⟦X⟧)).two
  obtain ⟨u, u1, t, t1, b, evr_100, blm_100⟩ := exists_integral_torus_reduction (δ.map (j.comp c)) (map_matrix_mem_top ι t2 ((canonical_order_change_frame t2).le a1))
  have q := map_mem_integral_set (residue O) (integer_relation_of_map O.subtype O.subtype_injective (y := b *ᵥ (j ∘ fun i => c (h i) + s * c (y i - h i))) (S := PeriodGrowthBounds (l := l) 1) (by
    rw [← map_mul_vec, blm_100, ← mulVec_mulVec, ← Function.comp_assoc, ← RingHom.coe_comp, p1, RingHom.coe_comp, Function.comp_assoc, map_mul_vec]
    exact mul_vec_mem_weight_submodule (((δ.map (j.comp c)).map O.subtype).mul_mem_weight_submonoid t1 u1).1.2 (map_mem_integral_set (S := {0}) _ a2) (by rintro v a _ rfl; rwa [add_zero])))
  rw [← map_mul_vec, show residue O ∘ j ∘ _ = (residue O).comp (j.comp c) ∘ y from funext fun i => by simp [transpose_mul_form_eq_form_mul]] at q
  obtain ⟨A, c', χ, e1, e2, -, g, g1, g2⟩ := spec ((residue O).comp (j.comp c)) γ.two (map_matrix_mem_top (residue O) (δ.map (j.comp c)).two evr_100) 0
  rw [g2, ← e1, RingHom.coe_comp, Function.comp_assoc, map_mul_vec] at q
  have := map_mem_integral_set χ (integer_relation_of_map _ A.subtype_injective q)
  rw [← map_mul_vec, ← Function.comp_assoc, ← RingHom.coe_comp, e2] at this
  exact ⟨_, map_matrix_mem_top χ (γ.map c').two g1, this⟩
theorem SeparatedWeightHypotheses.exists_compatible_group_transform {g : transform_compatible n k} (hg : g ∈ G H Λ ⊤) : ∃ h ∈ G H Λ (⊤ : Subring k), tra_130 H h g := by
  classical
  obtain ⟨M, hM⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ 1).natAbs
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (insert 0 (Polynomial.nthRootsFinset M.factorial (1 : k)))
  rw [Finset.mem_insert, not_or, Polynomial.mem_nthRootsFinset M.factorial_pos] at hz
  obtain ⟨t₀, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ : ∃ t₀ ∈ T H (⊤ : Subring k), ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1) :=
    ⟨_, binary_lie_comparison_property.unit_parameter_mem_top 1 (Units.mk0 z hz.1), fun i a b => (sub_ne_zero.2 fun e => hz.2 (by
      obtain ⟨f, hf⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 (binary_lie_comparison_property.bounded_product_of_standard γ.exists_uniformization_lattice i a b)) (hM i)))
      rw [← _root_.zpow_natCast, hf, _root_.zpow_mul, show z ^ (H.wt i ⬝ᵥ 1) = 1 by simpa [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic] using e, _root_.one_zpow])).isUnit⟩
  obtain ⟨t', unit_equation_ratio_height_le, -, four_tuple_coordinates⟩ := exists_right_inverse_mem_1 map_zeta_ratio_inv_action
  obtain ⟨F, _, ι, O, B, j, c, s, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := exists_uniform_polynomial_constant k
  have δ' := δ.map (j.comp c)
  obtain ⟨p, a1, a2, a3⟩ := unit_criterion_of_two_specializations c (constantCoeff.comp B.subtype) ((residue O).comp j) (s := s) (by simp [projection_eq_of_bracket_eq_zero]) transpose_mul_form_eq_form_mul closed_pair_orbit_bound γ.two (mul_mem hg (mem_group_of_mem_torus unit_equation_ratio_height_le))
  obtain ⟨a, le_one_sub_inv_mul, t, iterate_two_pow_le_ack, -, iterate_ack_le_higher_ack⟩ := weierstrass_invariants_and_torsion_mem.1 _ (map_matrix_mem_transform (C : k →+* k⟦X⟧) map_zeta_ratio_inv_action) (fun i a b => by simpa using (determinant_product_equations_of_fintype i a b).map (C : k →+* k⟦X⟧)) _
    (map_matrix_mem_top B.subtype (γ.map c).two (mul_mem a1 (mem_group_of_mem_torus (map_matrix_mem_transform c map_zeta_ratio_inv_action)))) fun a b => Ideal.mem_span_singleton.2 (X_dvd_iff.2
      (congrFun₂ (show (constantCoeff : k⟦X⟧ →+* k).mapMatrix (B.subtype.mapMatrix (p * c.mapMatrix t₀) - (C : k →+* k⟦X⟧).mapMatrix t₀) = 0 by
        rw [map_sub, map_mul, map_mul, local_number_field_estimate _ _ p, a2, one_mul, local_number_field_estimate c, p2, sub_self]) a b))
  obtain ⟨a', -, a7, -⟩ := (γ.map (C : k →+* k⟦X⟧)).exists_right_inverse_mem le_one_sub_inv_mul
  obtain ⟨u, u1, r, r1, b, evr_100, blm_100⟩ := exists_integral_torus_reduction δ' (map_matrix_mem_top ι (γ.map (C : k →+* k⟦X⟧)).two le_one_sub_inv_mul)
  obtain ⟨f1, f, f2, map_ring_bifiltration_exp_mul_exp⟩ := (δ'.map O.subtype).mul_mem_weight_submonoid r1 u1
  have q := (tra_130.exi_108 O.subtype (g := j.mapMatrix (p * c.mapMatrix t₀)) O.subtype_injective (δ'.exists_right_inverse_mem evr_100).choose_spec.2.1
    ⟨_, blm_100 ▸ binary_lie_comparison_property.mul_reverse_mul_eq_one map_ring_bifiltration_exp_mul_exp (by rw [← map_mul, a7, map_one]), by
      rw [blm_100, local_number_field_estimate j, p1, ← local_number_field_estimate _ ι, mul_assoc (r * u), mul_assoc (r * u), ← mul_assoc _ _ f, ← map_mul, ← map_mul, iterate_ack_le_higher_ack, mul_assoc t, a7, mul_one]
      exact (mul_mem f1 (mul_mem (torus_le_weight_submonoid _ (map_matrix_mem_transform _ iterate_two_pow_le_ack)) f2)).2⟩).map (residue O)
  rw [local_number_field_estimate j, map_mul, a3, local_number_field_estimate c, ← map_mul, mul_assoc, four_tuple_coordinates, mul_one] at q
  obtain ⟨A, c', χ, e1, e2, -, h, h1, h2⟩ := spec (((residue O).comp j).comp c) γ.two (map_matrix_mem_top (residue O) δ'.two evr_100) 0
  rw [h2, ← e1, ← local_number_field_estimate c'] at q
  have := (q.exi_108 _ A.subtype_injective ((γ.map c').exists_right_inverse_mem h1).choose_spec.2.1).map χ
  rw [local_number_field_estimate c', e2] at this
  exact ⟨_, map_matrix_mem_top χ (γ.map c').two h1, this⟩
theorem SeparatedWeightHypotheses.exists_torus_unipotent_conjugate {g : transform_compatible n k} (hg : g ∈ G H Λ ⊤) :
    ∃ h ∈ G H Λ (⊤ : Subring k), ∃ t ∈ T H ⊤, ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ 1, h * g = t * u * h ∧ t * u = u * t := by
  obtain ⟨h, h1, _, h2, h3⟩ := γ.exists_compatible_group_transform δ weierstrass_invariants_and_torsion_mem hg
  obtain ⟨h', h4, h5, abv_100⟩ := γ.exists_right_inverse_mem h1
  obtain rfl := right_inv_eq_right_inv h5 h2
  obtain ⟨t, t1, u, u1, e⟩ := γ.lie_normalizer_bound δ (mul_mem (mul_mem h1 hg) h4) h3
  obtain ⟨v, v1, u', mem_subfield_of_algebraic_sequence, f, c⟩ := γ.exists_commuting_weight_factor t1 u1
  exact ⟨_, mul_mem (mem_group_of_mem_valued_subfield v1) h1, t, t1, u', mem_subfield_of_algebraic_sequence, by rw [← mul_assoc _ v h, ← f, ← e]; simp only [mul_assoc, abv_100, mul_one], c⟩
theorem SeparatedWeightHypotheses.exists_invertible_orbit_representative {y : complex_coordinate_condition n k} (hy : Module.End.IsSemisimple (toLin' (ad H.L k y))) : ∃ g ∈ G H ⊤ (⊤ : Subring k), g *ᵥ y ∈ integer_relation_submodule H k {0} := by
  obtain ⟨g, g1, g2⟩ := γ.mul_vec_mem_integer_relation_submodule δ weierstrass_invariants_and_torsion_mem y
  obtain ⟨p, p1, p2⟩ := exists_relation_mod_coefficient_ring (binary_lie_comparison_property.bounded_product_of_standard γ.exists_uniformization_lattice) g2
  obtain ⟨d, hd, d0⟩ : ∃ d, ad H.L k p = diagonal d ∧ ∀ a, H.wt a = 0 → d a = 0 :=
    let ⟨t, ht⟩ := γ.exists_uniformization_lattice.exists_ad_parameter p1; ⟨_, ht, fun a e => by simp [e, dotProduct]⟩
  obtain ⟨u, u1, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, e⟩ := γ.exists_integral_vector_decomposition (Λ := ⊤) (ρ := 1) hd p1 fun a f => p2 a fun b => f ⟨trivial, b⟩
  have s1 := mul_mem (mem_group_of_mem_valued_subfield u1) g1
  rw [mulVec_mulVec] at e
  generalize u * g = s at s1 e
  obtain ⟨s', -, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := γ.exists_right_inverse_mem s1
  have m := (γ.generated_le_weight_submonoid s1).1
  obtain ⟨h, d', hd', h0, d1, -⟩ := γ.derivation_frame_base_change
  have com_109 : ∀ {v}, (∀ a, d a ≠ 0 → v a = 0) → ad H.L k p *ᵥ v = 0 := fun a => funext fun b => by
    rw [hd, mulVec_diagonal]; exact mul_eq_zero.2 ((em _).imp_right (a b))
  have cm := ad_mul_vec_eq_commutator (L := H.L) p z
  rw [com_109 fun a b => determinant_product_equations_of_fintype a b.isUnit, ad_zero_2, eq_comm, sub_eq_zero] at cm
  have : ∀ i : ℕ, ad H.L k p *ᵥ ad H.L k z ^ i *ᵥ h = 0 ∧ s *ᵥ ad H.L k y ^ i *ᵥ s' *ᵥ h = ad H.L k z ^ i *ᵥ h := fun i => by
    induction i with
    | zero => exact ⟨by rw [pow_zero, one_mulVec]; exact com_109 fun a b => h0 a (mt (d0 a) b), by simp [s2]⟩
    | succ i ih =>
      simp only [pow_succ', ← mulVec_mulVec]
      exact ⟨by rw [mulVec_mulVec, cm, ← mulVec_mulVec, ih.1, mulVec_zero], by rw [m.exists_integral_commutator_expansion, e, ih.2, ad_add_3, add_mulVec, ih.1, zero_add]⟩
  obtain ⟨i, hi⟩ := nilpotent_of_homogeneous_circuit (ρ := 1) (ad_mem_of_support_subset fun a b => map_zeta_ratio_inv_action a fun c => b c.2)
  have q := Module.End.mem_eigenspace_iff.1 ((hy.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace 0).le
    ((Module.End.mem_maxGenEigenspace _ 0 (s' *ᵥ h)).2 ⟨i, by
      rw [zero_smul, sub_zero, ← toLin'_pow, toLin'_apply, ← one_mulVec (_ *ᵥ _), ← mul_vec_eq_zero_of_det_ne_zero, ← mulVec_mulVec, (this i).2, hi, zero_mulVec, mulVec_zero]⟩))
  have q' := (this 1).2
  rw [pow_one, pow_one, ← toLin'_apply (ad H.L k y), q, zero_smul, mulVec_zero, ad_mul_vec_eq_neg_swap, hd', zero_eq_neg] at q'
  exact ⟨s, s1, e ▸ add_mem p1 fun a b => (d1 a b).mul_right_eq_zero.1 ((mulVec_diagonal _ _ a).symm.trans (congrFun q' a))⟩
omit γ δ weierstrass_invariants_and_torsion_mem
theorem invariant_lie_subalgebra_of_derivation (reg : independent_multiples_small_span_bound) : rel_101 := fun n l H σ => by
  obtain ⟨c, c0, hc⟩ := exists_separated_weight_bounds reg σ
  refine ⟨c, c0, fun Λ k _ _ ok => ?_⟩
  obtain ⟨γ, δ, weierstrass_invariants_and_torsion_mem⟩ := hc c le_rfl k ok.unit'
  exact ⟨fun g => γ.exists_torus_unipotent_conjugate δ (weierstrass_invariants_and_torsion_mem Λ), fun y h => canonical_order_change_frame γ.two ▸ γ.exists_invertible_orbit_representative δ (weierstrass_invariants_and_torsion_mem Λ) h,
    fun t a t' b h c e => (γ.exists_compatible_intertwiner δ a b c e).imp fun s f => ⟨γ.mem_normalizer_of_compatible f.1, f.2⟩⟩

end finite_scale_index.growth_subalgebra
