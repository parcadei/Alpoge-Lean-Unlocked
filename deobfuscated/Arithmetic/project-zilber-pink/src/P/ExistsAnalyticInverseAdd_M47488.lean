import P.ExistsFactorialUnitThreshold_M26471
import P.IntegralFormExists_M21126

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open PolynomialMethods.growth_subalgebra (Non_101 CompatibleLevelOperators Sc scale_bounds_2 exists_positive_level_bound exists_factorial_unit_threshold eventually_separated_weights exists_factorial_parametrization_threshold exists_generic_fiber_relations bounded_lattice_pairs)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open finite_scale_index.growth_subalgebra.MatrixIdeal
theorem _root_.PolynomialMethods.growth_subalgebra.derivation_frame_base_change : Non_101 (CompatibleLevelOperators · 4) independent_multiples_small_span_bound rfl := by
  intro n l H σ R₀ hR sz
  have hT := scale_bounds_2 hR sz
  obtain ⟨c₀, _, hc₀⟩ := eventually_separated_weights σ sz hT.1
  choose op pri_108 h_loc_23798 using σ.adj_100
  have h_loc_19227 : ∀ i, finite_scale_index.scaled_mul_mem_filtration H.L ℤ i (op i) ≠ 0 := fun i h => h_loc_23798 i (by
    have : finite_scale_index.scaled_mul_mem_filtration H.L ℝ i (op i) = ((finite_scale_index.scaled_mul_mem_filtration H.L ℤ i (op i) : ℤ) : ℝ) := by simp [finite_scale_index.scaled_mul_mem_filtration]
    rw [this, h, Int.cast_zero])
  obtain ⟨c1, _, hc1⟩ : ∃ c1 ≤ CompatibleLevelOperators R₀ 3, ∀ i : Fin n, (finite_scale_index.scaled_mul_mem_filtration H.L ℤ i (op i)).natAbs ≤ c1 :=
    ⟨_, le_rfl, fun i => (sz.scaled_mul_mem_filtration _ _).exists_ring_maps_with_nilpotent_images hT.1 ((by omega : 4 ≤ R₀).trans (Nat.le_self_pow (by omega) R₀))⟩
  refine ⟨c₀ + c1 + 2, by beta_reduce; omega, by omega, fun Λ O _ I _ _ ok => ?_⟩
  have hu : IsUnit (((c₀ + c1 + 2).factorial : ℕ) : O) := ok.unit'
  have γ : SeparatedWeightBounds H O := let δ := hc₀ _ (by omega) O hu; ⟨δ.1, δ.2, δ.3, δ.4, δ.5⟩
  have hκ : ∀ i, H.wt i ≠ 0 → IsUnit (finite_scale_index.scaled_mul_mem_filtration H.L O i (op i)) := fun i _ => by
    have : finite_scale_index.scaled_mul_mem_filtration H.L O i (op i) = ((finite_scale_index.scaled_mul_mem_filtration H.L ℤ i (op i) : ℤ) : O) := by simp [finite_scale_index.scaled_mul_mem_filtration]
    rw [this]
    exact abs_val_eq_one_of_valuation_eq_one hu (h_loc_19227 i) ((hc1 i).trans (by omega))
  refine ⟨fun t₀ ht₀ hreg g hg hcg => torus_congruence_lift γ pri_108 hκ t₀ ht₀ hreg g hg hcg, fun y₀ y hy0 hu' hy => ?_⟩
  exact exists_integral_congruence_correction I (Ring.mul_inverse_cancel _ γ.two) y₀ y hy0 hu' hy
end finite_scale_index.growth_subalgebra
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open PolynomialMethods.growth_subalgebra (Non_101 CompatibleLevelOperators Sc scale_bounds_2 exists_positive_level_bound exists_factorial_unit_threshold eventually_separated_weights exists_factorial_parametrization_threshold exists_generic_fiber_relations bounded_lattice_pairs)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
open IsLocalRing PowerSeries
theorem _root_.PolynomialMethods.growth_subalgebra.separated_weights_of_factorial_unit {n l : ℕ} {H : WeightedLieBasis n l} (σ : Std H) {R₀ : ℕ} (hR : PolynomialMethods.ContainsSpecialLinear_1 R₀) (sz : Sc R₀ H.L) : ∃ c ≤ CompatibleLevelOperators R₀ 3 + CompatibleLevelOperators R₀ 4, 0 < c ∧ ∀ c', c ≤ c' → ∀ (k : Type) [Field k], IsUnit (c'.factorial : k) →
    SeparatedWeightHypotheses H k ∧ SeparatedWeightBounds H k ∧ ∀ Λ, exists_local_projective_coordinates_mod_x H k Λ :=
  let ⟨c, p, a, b⟩ := exists_factorial_unit_threshold σ sz (PolynomialMethods.growth_subalgebra.lower_bound_of_contains_special_linear hR); let ⟨d, q, _, e⟩ := PolynomialMethods.growth_subalgebra.derivation_frame_base_change n l H σ R₀ hR sz
  ⟨c + d, add_le_add p q, by omega, fun c' f k _ u => ⟨(b c' (by omega) k u).1, (b c' (by omega) k u).2, fun Λ =>
    e Λ k⟦X⟧ _ (binary_lie_comparison_property.affine_relations_top_of_factorial_unit (binary_lie_comparison_property.is_unit_factorial_of_le_1 (by omega) (map_natCast (C : k →+* k⟦X⟧) c'.factorial ▸ u.map (C : k →+* k⟦X⟧))))⟩⟩
open PolynomialMethods.growth_subalgebra (separated_weights_of_factorial_unit)
theorem _root_.PolynomialMethods.growth_subalgebra.is_semisimple_ad_of_commuting : Non_101 (CompatibleLevelOperators · 5) rel_101 rfl := fun n l H σ R₀ hR sz => by
  have hT := scale_bounds_2 hR sz
  obtain ⟨c, _, c0, hc⟩ := separated_weights_of_factorial_unit σ hR sz
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ k _ _ ok => ?_⟩
  obtain ⟨γ, δ, weierstrass_invariants_and_torsion_mem⟩ := hc c le_rfl k ok.unit'
  exact ⟨fun g => γ.exists_torus_unipotent_conjugate δ (weierstrass_invariants_and_torsion_mem Λ), fun y h => canonical_order_change_frame γ.two ▸ γ.exists_invertible_orbit_representative δ (weierstrass_invariants_and_torsion_mem Λ) h,
    fun t a t' b h c e => (γ.exists_compatible_intertwiner δ a b c e).imp fun s f => ⟨γ.mem_normalizer_of_compatible f.1, f.2⟩⟩
end finite_scale_index.growth_subalgebra
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open PolynomialMethods.growth_subalgebra (Non_101 CompatibleLevelOperators Sc scale_bounds_2 exists_positive_level_bound exists_factorial_unit_threshold eventually_separated_weights exists_factorial_parametrization_threshold exists_generic_fiber_relations bounded_lattice_pairs)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
open PolynomialMethods.growth_subalgebra (separated_weights_of_factorial_unit)
open IsLocalRing MvPolynomial
theorem _root_.PolynomialMethods.growth_subalgebra.exi_104 : Non_101 (CompatibleLevelOperators · 5) integral_form_condition rfl := fun n l H σ R₀ hR sz => by
  have hT := scale_bounds_2 hR sz
  classical
  obtain ⟨c1, _, c0, h1⟩ := separated_weights_of_factorial_unit σ hR sz
  obtain ⟨c2, _, -, h2⟩ := exists_factorial_unit_threshold σ sz hT.1
  replace h2 := h2 (c1 + c2) le_add_self
  have ex : ∀ (k : Type) [Field k] [IsAlgClosed k], IsUnit ((c1 + c2).factorial : k) → ∀ y : complex_coordinate_condition n k, ∃ t, SubmoduleLimitModel H y t := fun k _ _ u y =>
    let ⟨γ, δ, weierstrass_invariants_and_torsion_mem⟩ := h1 _ le_self_add k u; let ⟨_, a, b⟩ := γ.mul_vec_mem_integer_relation_submodule δ (weierstrass_invariants_and_torsion_mem ⊤) y; σ.rep a b
  let A := MvPolynomial (Fin n) ℤ
  let K := AlgebraicClosure (FractionRing A)
  have u0 : IsUnit ((c1 + c2).factorial : K) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have h_ne_zero_397 := (h2 K u0).1
  obtain ⟨t, ht⟩ := ex K u0 (algebraMap A K ∘ X)
  obtain ⟨Ψ, hΨ⟩ : bilinear_indexed_matrix (σ.finite_standard_matrix_family (Λ := ⊤)).toFinset t ∈ Set.range (map (algebraMap A K)) := mem_range_map_iff_coeffs_subset.2 fun z hz => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hz
    obtain ⟨r, hr⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := FractionRing A) ((bilinear_indexed_matrix (σ.finite_standard_matrix_family (Λ := ⊤)).toFinset t).coeff m)).2 fun τ => by
      have := ht.map τ.toRingEquiv.toRingHom h_ne_zero_397.two
      rw [show τ.toRingEquiv.toRingHom ∘ algebraMap A K ∘ X = algebraMap A K ∘ X from funext fun i => τ.commutes (algebraMap A _ (X i))] at this
      exact (coeff_map τ.toRingEquiv.toRingHom _ m).symm.trans (congrArg (·.coeff m) ((map_bilinear_indexed_matrix _ _ _).trans (ht.lift_unique_of_jacobian h_ne_zero_397 this)))
    obtain ⟨a, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (x := r)).1 (isIntegral_algebraMap_iff.1 (show IsIntegral A (algebraMap _ K r) by
      have := map_bilinear_indexed_matrix (integralClosure A K).val.toRingHom (σ.finite_standard_matrix_family (Λ := ⊤)).toFinset fun j => ⟨t j, by
        obtain ⟨b, e⟩ := σ.base.1 j
        exact monomial_single_one j t ▸ e ▸ ht.int _ h_ne_zero_397.toPairedRepresentationBounds b⟩
      exact (((coeff_map _ _ m).symm.trans (congrArg (·.coeff m) this)).trans hr.symm) ▸ Subtype.prop _))
    exact ⟨a, hr⟩
  have key : ∀ (k : Type) [Field k], IsUnit ((c1 + c2).factorial : k) → ∀ (y : complex_coordinate_condition n k) s, SubmoduleLimitModel H y s →
      map (eval₂Hom (Int.castRingHom k) y) Ψ = bilinear_indexed_matrix (σ.finite_standard_matrix_family (Λ := ⊤)).toFinset s := fun k _ u y s hs => by
    obtain ⟨K', _, _, ι, i⟩ : ∃ (K' : Type) (_ : Field K') (_ : IsAlgClosed K') (ι : MvPolynomial (k ⊕ Fin n) ℤ →+* K'), Function.Injective ι :=
      ⟨AlgebraicClosure (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)), inferInstance, inferInstance,
        (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).comp (algebraMap _ _), (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).injective.comp
          (IsFractionRing.injective _ (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)))⟩
    obtain ⟨O, β, lam, evr_100, blm_100⟩ := exists_valuation_residue_factorization (eval₂Hom (Int.castRingHom k) (Sum.elim id y)) (fun a => ⟨X (Sum.inl a), eval₂_X _ _ _⟩) ι i
    obtain ⟨e, he⟩ := exists_extension_to_algebraic_closure (ι.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom) (i.comp (rename_injective _ Sum.inr_injective))
    let β' := β.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom
    replace he : e.comp (algebraMap A K) = O.subtype.comp β' := he.trans (RingHom.ext fun a => (evr_100 _).symm)
    have hl : lam.comp (eval₂Hom (Int.castRingHom k) y) = (residue O).comp β' := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      simpa [β'] using blm_100 (X (Sum.inr i))
    obtain ⟨γ, δ⟩ := h2 O (isUnit_of_map_unit (residue O) _ (by rw [map_natCast, ← map_natCast lam]; exact u.map lam))
    obtain ⟨t₀, t1, t2⟩ := SubmoduleLimitModel.val δ (y := β' ∘ X) (by
      have := ht.map e h_ne_zero_397.two
      rwa [← Function.comp_assoc, ← RingHom.coe_comp, he] at this)
    have matrix_submodule_bound_combined := t2.map (residue O) γ.two
    rw [← Function.comp_assoc, ← RingHom.coe_comp, ← hl, show lam.comp _ ∘ X = lam ∘ y from funext fun i => by simp] at matrix_submodule_bound_combined
    refine map_injective lam lam.injective ?_
    rw [MvPolynomial.map_map, hl, ← MvPolynomial.map_map, MvPolynomial.map_injective _ O.subtype_injective
      (show MvPolynomial.map O.subtype (MvPolynomial.map β' Ψ) = MvPolynomial.map O.subtype (bilinear_indexed_matrix (σ.finite_standard_matrix_family (Λ := ⊤)).toFinset t₀) by
        rw [MvPolynomial.map_map, ← he, ← MvPolynomial.map_map, hΨ, map_bilinear_indexed_matrix, map_bilinear_indexed_matrix, t1]), map_bilinear_indexed_matrix, map_bilinear_indexed_matrix]
    exact (hs.map lam (h2 k u).1.two).lift_unique_of_jacobian (γ.map (residue O)) matrix_submodule_bound_combined
  refine ⟨c1 + c2, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun _ => ⟨Ψ.coeffs, fun k _ ok => ?_⟩⟩
  have γ := (h2 k ok.unit').1
  refine ⟨fun P hP g hg y => ?_, fun y y' a a' e => ?_⟩
  · obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hP
    let φ := algebraMap k (AlgebraicClosure k)
    have u : IsUnit ((c1 + c2).factorial : AlgebraicClosure k) := map_natCast φ _ ▸ ok.unit'.map φ
    obtain ⟨s, f, f1, f2⟩ := ex _ u (φ ∘ (g *ᵥ y))
    have := congrArg (·.coeff m) ((key _ u _ s ⟨f, f1, f2⟩).trans (key _ u (φ ∘ y) s ⟨_, mul_mem f1 (map_matrix_mem_top φ γ.two ((canonical_order_change_frame γ.two).le hg)), by
      rwa [← mulVec_mulVec, map_mul_vec]⟩).symm)
    rw [coeff_map, coeff_map] at this
    refine φ.injective ?_
    rw [map_aeval, map_aeval, RingHom.ext_int (φ.comp _) (Int.castRingHom _)]
    exact this
  obtain ⟨s, hs⟩ := σ.exists_ad_parameter (y := y) a
  obtain ⟨s', hs'⟩ := σ.exists_ad_parameter (y := y') a'
  obtain ⟨ω, def_101, ist_100⟩ := exists_permutation_preserving_evaluation (by simp) ((key k ok.unit' y' s' ⟨1, one_mem _, y', a', by simp, hs'⟩).symm.trans
    ((MvPolynomial.ext _ _ fun m => by
      rw [coeff_map, coeff_map]
      exact (em (Ψ.coeff m = 0)).elim (fun z => by simp [z]) fun z => (e _ (coeff_mem_coeffs m z)).symm).trans
      (key k ok.unit' y s ⟨1, one_mem _, y, a, by simp, hs⟩)))
  obtain ⟨g, g1, w, g2, rfl⟩ := γ.exists_adjoint_lift (Λ := ⊤) (by simpa using def_101)
  obtain ⟨g', -, lift_compatibility_of_intertwining, -⟩ := γ.exists_right_inverse_mem g1
  refine ⟨g, γ.mem_normalizer_of_compatible ⟨g1, w, g2, by simpa using def_101⟩, sub_eq_zero.1 (γ.inj ?_)⟩
  rw [ad_sub_1, (γ.generated_le_weight_submonoid g1).1.adjoint_matrix_eq lift_compatibility_of_intertwining, hs, hs', show g * coefficient_bound_of_algebraic_independence H s = coefficient_bound_of_algebraic_independence H s' * g from Matrix.ext fun p q => ?_, mul_assoc, lift_compatibility_of_intertwining, mul_one, sub_self]
  rw [coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, mul_diagonal, diagonal_mul, mul_comm]
  exact (em (H.wt p = w (H.wt q))).elim (fun z => by rw [z]; exact congrArg (· * _) (ist_100 _).symm) fun z => by rw [g2 p q z, mul_zero, mul_zero]
end finite_scale_index.growth_subalgebra
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open PolynomialMethods.growth_subalgebra (Non_101 CompatibleLevelOperators Sc scale_bounds_2 exists_positive_level_bound exists_factorial_unit_threshold eventually_separated_weights exists_factorial_parametrization_threshold exists_generic_fiber_relations bounded_lattice_pairs)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
open PolynomialMethods.growth_subalgebra (separated_weights_of_factorial_unit)
open IsLocalRing
theorem _root_.PolynomialMethods.growth_subalgebra.inertia_action_of_finite_order : Non_101 (CompatibleLevelOperators · 5) valuative_polynomial_condition rfl := fun n l H σ R₀ hR sz => by
  have hT := scale_bounds_2 hR sz
  obtain ⟨c1, _, c0, h1⟩ := separated_weights_of_factorial_unit σ hR sz
  obtain ⟨c2, _, -, h2⟩ := exists_factorial_unit_threshold σ sz hT.1
  refine ⟨c1 + c2, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ O _ _ _ _ τ e ζ ok map_partial_sum pr map_zeta_ratio_inv_action t1 t2 g hg hn => ?_⟩
  obtain ⟨γ, δ⟩ := h2 _ le_add_self O ok.unit'
  obtain ⟨γ', δ', weierstrass_invariants_and_torsion_mem⟩ := h1 _ le_self_add _ (map_natCast (residue O) _ ▸ ok.unit'.map (residue O))
  have matrix_submodule_bound_combined : (RingHom.id _).comp (residue O) = (residue O).comp τ := RingHom.ext fun a => (Ideal.Quotient.eq.2 (t2 a)).symm
  have e0 : (e : ResidueField O) ≠ 0 := (map_natCast (residue O) _ ▸ map_partial_sum.map (residue O)).ne_zero
  have : NeZero e := ⟨fun f => e0 (by simp [f])⟩
  rw [← factorial_bound_congr] at hn
  obtain ⟨h, a1, _, a2, u, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := γ'.exists_torus_unipotent_conjugate δ' (weierstrass_invariants_and_torsion_mem Λ) (map_matrix_mem_top _ γ.two hg)
  obtain ⟨z, -, rfl⟩ := binary_lie_comparison_property.mem_coordinate_space_iff.1 a2
  obtain ⟨-, evr_100, blm_100⟩ := γ'.unipotent_torus_product_eq_one (one_mem _) (pow_mem a2 e) (pow_mem a3 e) (by
    have q : ∀ m, sum_sq_norm_inner_matrix_mul_vec_eq (RingHom.id _) ((residue O).mapMatrix g) m = (residue O).mapMatrix g ^ m := fun m =>
      m.rec rfl fun m ih => by rw [sum_sq_norm_inner_matrix_mul_vec_eq, ih, pow_succ']; rfl
    rw [one_mul, ← Commute.mul_pow iterate_two_pow_le_ack, ← (γ'.product_automorphism_of_fixed_vectors a1).1.mul_left_inj, ← (SemiconjBy.pow_right le_one_sub_inv_mul e).eq, ← q, ← map_matrix_factorial_exp matrix_submodule_bound_combined, hn, map_one, mul_one, one_mul])
  obtain rfl : u = 1 := sub_eq_zero.1 (monomial_filtration_separated (H := H) (S := Λ) (ν := 1) fun j => j.rec (γ'.padic_subfield_iff_matrix_identities.1 a3).2 fun j ih => by
    have := monomial_circuit_antitone (monomial_circuit_mul (binary_lie_comparison_property.presentation_add_mem Λ) (sum_mem fun i (_ : i ∈ Finset.range e) => (γ'.padic_subfield_iff_matrix_identities.1 (pow_mem a3 i)).2) ih) (show j + 1 ≤ _ by omega)
    rwa [Finset.sum_sub_distrib, sub_mul, geom_sum_mul, blm_100, sub_self, zero_sub, neg_mem_iff, Finset.sum_const, Finset.card_range, smul_mul_assoc,
      one_mul, ← Nat.cast_smul_eq_nsmul (ResidueField O), Submodule.smul_mem_iff _ e0] at this)
  choose ν _ hν using fun j => pr.eq_pow_of_pow_eq_one (ξ := (z j).1) (by
    obtain ⟨b, f⟩ := σ.base.1 j
    simpa [binary_lie_comparison_property.exists_uniform_fixed_space_bounds, diagonal_pow, f, binary_lie_comparison_property.unit_product_single] using congrFun₂ evr_100 b b)
  replace a1 := exists_subring_matrix_lift _ γ.two residue_surjective a1
  obtain ⟨h, a1, rfl⟩ := a1
  have determinant_product_equations_of_fintype : Units.map τ ζ = ζ := Units.ext (Units.mul_inv_eq_one.1 (sub_eq_zero.1 ((isUnit_of_map_unit (residue O) _ (by
      have : residue O (τ ζ * ζ⁻¹.1) = 1 := by rw [map_mul, ← RingHom.comp_apply _ τ, ← matrix_submodule_bound_combined, RingHom.id_comp, ← map_mul, ζ.mul_inv, map_one]
      simpa only [map_sum, map_pow, this, one_geom_sum] using e0.isUnit)).mul_right_eq_zero.1 ((geom_sum_mul (τ ζ * ζ⁻¹.1) e).trans (by
        rw [mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, map_zeta_ratio_inv_action]; simp)))))
  obtain ⟨d, d1, d2, d3, analytic_complexity_bound⟩ : ∃ d, d = H.exists_uniform_valuation_bound_of_is_algebraic (fun j => ν j) ζ ∧ d ∈ G H Λ ⊤ ∧ τ.mapMatrix d = d ∧ d ^ e = 1 :=
    ⟨_, rfl, mem_group_of_mem_torus (binary_lie_comparison_property.unit_parameter_mem_top _ _), by rw [map_end_pow_apply, determinant_product_equations_of_fintype], by rw [transform_pow, map_zeta_ratio_inv_action, endomorphism_product_single]⟩
  obtain ⟨d', valuation_bound_of_zero_free_polydisc, derivation_six_eq_zero, -⟩ := γ.exists_right_inverse_mem d2
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, -, mul_106⟩ := γ.parabolic_factorization_criterion δ (maximalIdeal O) τ (fun a b => by simpa using add_mem (t2 a) b) (γ.generated_le_weight_submonoid d2).1 derivation_six_eq_zero
    (fun _ a => mul_vec_mem_weight_submodule (γ.generated_le_weight_submonoid d2).2 a (binary_lie_comparison_property.presentation_add_mem Λ)) (mul_mem hg valuation_bound_of_zero_free_polydisc) (fun A _ _ J ρ sj r1 _ add_le_mul_add_div mul_pow_add_sq_le y mixed_anticommutator_eq_scaled_delta p p' p1 p2 => by
      have h_loc_14880 := γ.map (algebraMap O A)
      have s2 := map_matrix_mem_top (algebraMap O A) γ.two d2
      have mul_vec_eq_zero_of_det_ne_zero := congrArg (algebraMap O A).mapMatrix d3
      have determinant_product_equations_of_pos := congrArg (algebraMap O A).mapMatrix analytic_complexity_bound
      have det_102 := factorial_exp_bound_twisted_conjugation (g := (algebraMap O A).mapMatrix g) ρ p1 e
      rw [p2, ← map_matrix_factorial_exp r1, hn, map_one, mul_one, show ρ ^ e = 1 from RingHom.ext (sj.forall.2 fun a => by
        rw [RingHom.coe_pow, ← Function.Semiconj.iterate_right (fun a => (RingHom.congr_fun r1 a).symm) e a, ← RingHom.coe_pow, t1]; rfl)] at det_102
      rw [local_number_field_estimate, ← r1, ← local_number_field_estimate] at mul_vec_eq_zero_of_det_ne_zero
      rw [map_pow, map_one] at determinant_product_equations_of_pos
      generalize (algebraMap O A).mapMatrix d = D at *
      let S : ℕ → complex_coordinate_condition n A := fun m => m.rec 0 fun _ v => y + D *ᵥ (ρ ∘ v)
      have S1 : ∀ m, S m ∈ complex_coordinate_submodule H Λ J ∧ sum_sq_norm_inner_matrix_mul_vec_eq ρ ((1 + ad H.L A y) * D) m = (1 + ad H.L A (S m)) * D ^ m := fun m =>
        m.rec ⟨zero_mem _, by simp [sum_sq_norm_inner_matrix_mul_vec_eq, S, ad_zero_2]⟩ fun m ih =>
          have a := semilinear_mul_vec_mem ρ mul_pow_add_sq_le (fun _ a => mul_vec_mem_weight_submodule (h_loc_14880.generated_le_weight_submonoid s2).2 a (binary_lie_comparison_property.presentation_add_mem Λ)) ih.1
          ⟨add_mem mixed_anticommutator_eq_scaled_delta a, by
            rw [sum_sq_norm_inner_matrix_mul_vec_eq, ih.2, map_mul, map_pow, mul_vec_eq_zero_of_det_ne_zero, map_add, map_one, map_matrix_ad, mul_assoc, ← mul_assoc D, mul_add, (h_loc_14880.generated_le_weight_submonoid s2).1, mul_one,
              ← one_add_mul, ← mul_assoc, ← mul_assoc, coeff_single_one_mul_1 add_le_mul_add_div mixed_anticommutator_eq_scaled_delta a, mul_assoc, pow_succ']⟩
      have paired_coordinate_locus_1 : S e = 0 := h_loc_14880.inj (add_eq_left.1 (((S1 e).2.trans (by rw [determinant_product_equations_of_pos, mul_one])).symm.trans (det_102.trans p1)))
      obtain ⟨r, hr⟩ := (map_natCast (algebraMap O A) e ▸ map_partial_sum.map (algebraMap O A)).exists_left_inv
      have TypeARootRelations := (Finset.sum_range_succ S e).symm.trans (Finset.sum_range_succ' S e)
      rw [paired_coordinate_locus_1, show S 0 = 0 from rfl, add_zero, add_zero] at TypeARootRelations
      refine ⟨-r • ∑ m ∈ Finset.range e, S m, Submodule.smul_mem _ _ (sum_mem fun m _ => (S1 m).1), ?_⟩
      rw [show ρ ∘ (-r • ∑ m ∈ Finset.range e, S m) = -r • ∑ m ∈ Finset.range e, ρ ∘ S m from funext fun i => by
        simp [left_inv_eq_right_inv (show ρ r * e = 1 by rw [← map_natCast ρ, ← map_mul, hr, map_one]) ((mul_comm _ _).trans hr)],
        mulVec_smul, mulVec_sum, TypeARootRelations]
      simp only [S, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_add, ← Nat.cast_smul_eq_nsmul A, smul_smul, neg_mul, hr]
      module) a1 (matrix_congruent_iff_map_eq.2 (show (residue O).mapMatrix _ = (residue O).mapMatrix _ by
        rw [map_mul, map_mul, le_one_sub_inv_mul, mul_one, local_number_field_estimate, ← matrix_submodule_bound_combined, d1, map_end_pow_apply, binary_lie_comparison_property.cocharacter_eq_diagonal_powers]
        exact congrArg (binary_lie_comparison_property.exists_uniform_fixed_space_bounds H · * _) (funext fun j => Units.ext (by simp [← hν]))))
  exact ⟨k, shifted_commutator_sandwich_eq_zero, _, d1 ▸ mul_106⟩
end finite_scale_index.growth_subalgebra
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open PolynomialMethods.growth_subalgebra (Non_101 CompatibleLevelOperators Sc scale_bounds_2 exists_positive_level_bound exists_factorial_unit_threshold eventually_separated_weights exists_factorial_parametrization_threshold exists_generic_fiber_relations bounded_lattice_pairs)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
open IsLocalRing MvPolynomial finite_scale_index.E.NoetherianIntegrality
theorem _root_.PolynomialMethods.growth_subalgebra.height_pair_log_bound : Non_101 (CompatibleLevelOperators · 4) polynomial_valuation_condition_9 rfl := fun n l H σ R₀ hR sz => by
  have hT := scale_bounds_2 hR sz
  obtain ⟨c1, _, c0, h1⟩ := exists_factorial_unit_threshold σ sz hT.1
  obtain ⟨c2, _, h2⟩ := exists_factorial_parametrization_threshold σ sz hT.1
  refine ⟨c1 + c2, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ O _ _ _ _ _ τ q θ hq ok t1 aut block_diagonal_adjoint g hg => ?_⟩
  obtain ⟨γ, δ⟩ := h1 _ le_self_add O ok.unit'
  have μ := h2 _ le_add_self _ (map_natCast (residue O) _ ▸ ok.unit'.map (residue O))
  have γ' := γ.map (residue O)
  obtain ⟨θ', e⟩ := aut.1.exists_right_inv
  have valuation_specialization_of_integral_generator : ∀ {A : Type} [CommRing A] (φ : O →+* A), φ.mapMatrix θ ∈ preserves_product_and_polynomial H A Λ ∧ φ.mapMatrix θ ∈ preserves_product_and_polynomial H A (Λ : Set _)ᶜ := fun φ =>
    ⟨off_diagonal_corner_vanishing.2 fun a b p q => (congrArg φ (by_contra fun z => p ((block_diagonal_adjoint a b z).2 q))).trans (map_zero φ),
      off_diagonal_corner_vanishing.2 fun a b p q => (congrArg φ (by_contra fun z => q ((block_diagonal_adjoint a b z).1 (not_not.1 p)))).trans (map_zero φ)⟩
  have fr : ∀ h : transform_compatible n O, ((residue O).mapMatrix h).map (· ^ q) = (residue O).mapMatrix (τ.mapMatrix h) := fun h =>
    Matrix.ext fun a b => (map_pow _ _ _).symm.trans (Ideal.Quotient.eq.2 (t1 _)).symm
  have e1 : (residue O).mapMatrix θ * (residue O).mapMatrix θ' = 1 := by rw [← map_mul, e, map_one]
  have := γ'.pol_102 (Λ := Λ)
  obtain ⟨_, a1, a2⟩ := zero_locus_specialization_criterion γ'.exists_right_inverse_mem (⨅ a ∈ G H Λ ⊤, RingHom.ker (ev (.id _) a)) (fun A => ⟨fun a f b => (iInf₂_le A a : _ ≤ RingHom.ker _) b,
    fun a => γ'.ofl_100 (δ.map (residue O)) μ fun f b => a f (by simpa only [Ideal.mem_iInf, RingHom.mem_ker] using b)⟩) hq e1 (fun a b => by
      obtain ⟨h, c, rfl⟩ := exists_subring_matrix_lift (residue O) γ.two residue_surjective b
      exact γ'.conjugate_mem_group (δ.map (residue O)) μ (map_parabolic_lie_automorphism (residue O) aut.2) e1 (valuation_specialization_of_integral_generator (residue O)).1 (valuation_specialization_of_integral_generator (residue O)).2
        (by rw [fr]; exact map_matrix_mem_top _ γ.two (map_matrix_mem_top τ γ.two c))) (map_matrix_mem_top (residue O) γ.two hg)
  obtain ⟨h, a3, rfl⟩ := exists_subring_matrix_lift (residue O) γ.two residue_surjective a1
  obtain ⟨r, r1, -, r2⟩ := γ.parabolic_factorization_criterion δ (maximalIdeal O) (g := g * θ) τ (fun a b => by simpa using add_mem (t1 a) (Ideal.pow_mem_of_mem _ b q (by omega)))
    aut.2 e (valuation_specialization_of_integral_generator (.id O)).1 (by rwa [mul_assoc, e, mul_one]) (fun A _ _ J ρ sj s1 s2 _ determinant_product_equations_of_pos y mixed_anticommutator_eq_scaled_delta _ _ _ _ => by
      have := Module.Finite.of_surjective (Algebra.linearMap O A) sj
      have z : ∀ a ∈ maximalIdeal O, ∀ v : (complex_coordinate_submodule H Λ J).restrictScalars O, a • v = 0 := fun a b v =>
        Subtype.ext (funext fun i => s2 a b _ (v.2.2 i trivial))
      obtain ⟨f, hf⟩ : ∃ f : (complex_coordinate_submodule H Λ J).restrictScalars O →+ (complex_coordinate_submodule H Λ J).restrictScalars O, ∀ v, (f v).1 = (algebraMap O A).mapMatrix θ *ᵥ (ρ ∘ v.1) :=
        ⟨AddMonoidHom.mk' (fun v => ⟨_, semilinear_mul_vec_mem ρ determinant_product_equations_of_pos (valuation_specialization_of_integral_generator (algebraMap O A)).1 v.2⟩) fun a b => Subtype.ext (show _ *ᵥ (ρ ∘ (a.1 + b.1)) = _ *ᵥ (ρ ∘ a.1) + _ *ᵥ (ρ ∘ b.1) by
          rw [← mulVec_add]; exact congrArg _ (funext fun i => map_add ρ _ _)), fun _ => rfl⟩
      obtain ⟨v, wed_100⟩ := semilinear_action_on_residue_module f hq z (fun a v => by
          rw [← zero_add (a ^ q • _), ← z _ (t1 a) (f v), ← add_smul, sub_add_cancel]
          refine Subtype.ext ?_
          rw [hf, Submodule.coe_smul, Submodule.coe_smul, hf, ← mulVec_smul]
          exact congrArg _ (funext fun i => by simp [Algebra.smul_def, show ρ (algebraMap O A a) = _ from RingHom.congr_fun s1 a])) ⟨y, mixed_anticommutator_eq_scaled_delta⟩
      exact ⟨v, v.2, (congrArg Subtype.val wed_100).trans (hf v)⟩) a3 (matrix_congruent_iff_map_eq.2 (show (residue O).mapMatrix _ = (residue O).mapMatrix _ by
        rw [map_mul, map_mul, map_mul, ← mul_assoc, a2, fr, mul_assoc, mul_eq_one_comm.1 e1, mul_one]))
  exact ⟨r, r1, (mul_assoc _ _ _).trans r2⟩
end finite_scale_index.growth_subalgebra
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open PolynomialMethods.growth_subalgebra (Non_101 CompatibleLevelOperators Sc scale_bounds_2 exists_positive_level_bound exists_factorial_unit_threshold eventually_separated_weights exists_factorial_parametrization_threshold exists_generic_fiber_relations bounded_lattice_pairs)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
theorem _root_.PolynomialMethods.growth_subalgebra.aeval_zero_of_universal_vanishing : Non_101 (CompatibleLevelOperators · 3) valuation_growth_condition_2 rfl := fun n l H σ _ hR sz =>
  ⟨1, (by have := scale_bounds_2 hR sz; omega : 1 ≤ CompatibleLevelOperators _ 3), one_pos, (field_module_condition_1 n l H σ).choose_spec.2⟩
end finite_scale_index.growth_subalgebra
