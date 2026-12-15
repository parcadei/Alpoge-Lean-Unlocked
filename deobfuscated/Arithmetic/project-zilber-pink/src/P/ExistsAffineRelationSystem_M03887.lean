import P.ExplicitInequalities_M50284
import P.ExistsFiniteRationalRepresentatives_M77337
import P.PowSeriesCoeffZero_M80342

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open PolynomialMethods.growth_subalgebra (CompatibleLevelOperators Sc scale_bounds_2 exists_factorial_unit_threshold separated_weights_of_factorial_unit)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
open IsLocalRing MvPolynomial
theorem _root_.PolynomialMethods.growth_subalgebra.exists_affine_relation_constants {n l : ℕ} (H : WeightedLieBasis n l) (σ : Std H) {R₀ : ℕ} (hR : PolynomialMethods.ContainsSpecialLinear_1 R₀) (sz : Sc R₀ H.L) : ∃ c ≤ CompatibleLevelOperators R₀ 5, 0 < c ∧ ∀ _ : IntegralLieBracketBasis l,
    ∃ 𝒬 : Finset (MvPolynomial (Fin n) ℤ), (∀ Q ∈ 𝒬, Q.totalDegree ≤ PolynomialMethods.growth_subalgebra.TupleClosureAxioms R₀ 3 ∧ ∀ m, |Q.coeff m| ≤ PolynomialMethods.growth_subalgebra.TupleClosureAxioms R₀ 3) ∧ ∀ (k : Type) [Field k], AffineRelationSystem c (⊤ : Subring k) →
  (∀ P ∈ 𝒬, ∀ g ∈ H.K (⊤ : Subring k), ∀ y, MvPolynomial.aeval (g *ᵥ y) P = MvPolynomial.aeval y P) ∧ ∀ y y' : complex_coordinate_condition _ k,
    LocalProjectiveCoordinates H y → LocalProjectiveCoordinates H y' → (∀ P ∈ 𝒬, MvPolynomial.aeval y P = MvPolynomial.aeval y' P) → ∃ w ∈ N H ⊤ (⊤ : Subring k), y' = w *ᵥ y := by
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
  refine ⟨c1 + c2, by omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun _ => ⟨Ψ.coeffs, PolynomialMethods.growth_subalgebra.polynomial_specialization_of_submodule_limit σ sz hR (ex ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit)
    (key ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit), fun k _ ok => ?_⟩⟩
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
namespace finite_scale_index.valuation_matrix_subring
open Matrix
open integral_matrix_polynomial_bound (intermediate_field_of_polynomial_hypotheses)
theorem _root_.PolynomialMethods.growth_subalgebra.exists_affine_relation_system {N l : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis N l) (hs : growth_subalgebra.Std H) {R₀ : ℕ} (hR : PolynomialMethods.ContainsSpecialLinear_1 R₀) (sz : PolynomialMethods.growth_subalgebra.Sc R₀ H.L) : ∃ c ≤ PolynomialMethods.growth_subalgebra.CompatibleLevelOperators R₀ 3, ∀ (k : Type) [Field k] [IsAlgClosed k],
    growth_subalgebra.AffineRelationSystem c (⊤ : Subring k) → ∀ ψ : transform_compatible N k, Lie.ProductFieldAutomorphism H.L ψ → (∀ y, growth_subalgebra.LocalProjectiveCoordinates H y → ψ *ᵥ y = y) → ψ ∈ growth_subalgebra.G H ⊤ (⊤ : Subring k) := by
  obtain ⟨c, b, -, c1⟩ := PolynomialMethods.growth_subalgebra.exists_factorial_unit_threshold hs sz (PolynomialMethods.growth_subalgebra.lower_bound_of_contains_special_linear hR)
  refine ⟨c, b, fun k _ _ ok ψ a f => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.derivation_frame_base_change
  refine growth_subalgebra.mem_group_of_mem_torus (δ.tor a.2 a.1.exists_right_inv.choose_spec (fun i j t => ?_) fun _ => trivial)
  have e := congrFun₂ (a.2 h) i j
  rw [f h h0, hd, mul_diagonal, diagonal_mul, mul_comm, eq_comm, ← sub_eq_zero, ← sub_mul] at e
  exact (d2 i j (sub_ne_zero.1 t)).mul_right_eq_zero.1 e
theorem _root_.PolynomialMethods.growth_subalgebra.exists_uniform_affine_relation_system {N l : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis N l) (hs : growth_subalgebra.Std H) {R₀ : ℕ} (hR : PolynomialMethods.ContainsSpecialLinear_1 R₀) (sz : PolynomialMethods.growth_subalgebra.Sc R₀ H.L) :
    ∃ c ≤ PolynomialMethods.growth_subalgebra.CompatibleLevelOperators R₀ 3, ∀ (k : Type) [Field k], growth_subalgebra.AffineRelationSystem c (⊤ : Subring k) → ∀ (μ : Fin l → ℤ) (g : transform_compatible N k),
      g ∈ growth_subalgebra.G H ⊤ (⊤ : Subring k) → is_admissible_transform H μ g → g ∈ growth_subalgebra.G H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) (⊤ : Subring k) := by
  obtain ⟨c1, _ : c1 ≤ PolynomialMethods.growth_subalgebra.CompatibleLevelOperators R₀ 3, -, hc1⟩ := PolynomialMethods.growth_subalgebra.rel N l H hs R₀ hR sz
  obtain ⟨c2, _ : c2 ≤ PolynomialMethods.growth_subalgebra.CompatibleLevelOperators R₀ 3, -, nor_101⟩ := PolynomialMethods.growth_subalgebra.exi_138 N l H hs R₀ hR sz
  refine ⟨max c1 c2, by omega, fun k _ h_loc_2816 μ g hg hgr => ?_⟩
  have differential_height_data_of_coordinates_1 := affine_relation_system_mono (le_max_left _ _) h_loc_2816
  have h_loc_23382 := affine_relation_system_mono (le_max_right _ _) h_loc_2816
  obtain ⟨-, continuous_matrix_eq, hx1⟩ := hc1 ⊤ k ⊤ differential_height_data_of_coordinates_1
  obtain ⟨-, h_loc_3456, -⟩ := hc1 (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) k ⊤ differential_height_data_of_coordinates_1
  obtain ⟨h_loc_19237, -, g', -, hgg'⟩ := continuous_matrix_eq g hg
  have dif_105 : IsUnit g.det := by
    have := congrArg Matrix.det hgg'
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  obtain ⟨u, hu, u', hu', m, hm, h_loc_14390⟩ := (nor_101 ⊤ k h_loc_23382 μ g h_loc_19237).2 inferInstance hg (is_unit_lead_of_det_unit μ g hgr dif_105)
  have hx : ∀ i, H.wt i ≠ 0 → ∀ a b : k, growth_subalgebra.x H i a * growth_subalgebra.x H i b = growth_subalgebra.x H i (a + b) := fun i hi => (hx1 i hi).1
  obtain ⟨v, wed_100, h_loc_10463⟩ := exists_filtered_matrix_lift hx ⊤ ⊤ μ u' hu'
  have hu'v : u' * v = 1 := mul_eq_one_comm.mp h_loc_10463
  obtain ⟨-, -, m', hm', hmm'⟩ := h_loc_3456 m hm
  have h_loc_17449 : m' * m = 1 := mul_eq_one_comm.mp hmm'
  have h_loc_3730 : is_admissible_transform H μ m' := (mem_group_and_weight_eq ⊤ m' hm').2
  have h_loc_14659 : strictly_raises_weight H (-μ) (u - 1) := polynomial_condition_sub_one ⊤ ⊤ (-μ) u hu
  have h_mem_1051 : strictly_raises_weight H μ (v - 1) := polynomial_condition_sub_one ⊤ ⊤ μ v wed_100
  have h_loc_24123 : u = g * v * m' := by
    calc u = u * m * (u' * v) * m' := by rw [hu'v, mul_one, mul_assoc, hmm', mul_one]
      _ = g * v * m' := by rw [h_loc_14390]; simp only [mul_assoc]
  have h_loc_14282 : strictly_raises_weight H μ (g * (v - 1) * m') := filtered_mul_right (filtered_mul_left hgr h_mem_1051) h_loc_3730
  have e : u = g * m' + g * (v - 1) * m' := by rw [h_loc_24123]; noncomm_ring
  have hg' : is_admissible_transform H μ (g * m') := polynomial_condition_mul hgr h_loc_3730
  have key : g * m' = 1 := by
    ext i j
    by_cases hd : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ
    · have h1 : (u - 1) i j = 0 := by
        by_contra h
        have := h_loc_14659 i j h
        simp only [dotProduct_neg] at this
        linarith
      have h2 : (g * (v - 1) * m') i j = 0 := by
        by_contra h
        have := h_loc_14282 i j h
        linarith
      have h3 := congrFun (congrFun e i) j
      rw [Matrix.add_apply] at h3
      rw [Matrix.sub_apply, sub_eq_zero] at h1
      rw [h1, h2, add_zero] at h3
      exact h3.symm
    · have h3 : (g * m') i j = 0 := by
        by_contra h
        exact hd (hg' i j h)
      rw [h3, Matrix.one_apply_ne (fun e => hd (by rw [e]))]
  have : g = m := by rw [← one_mul m, ← key, mul_assoc, h_loc_17449, mul_one]
  rw [this]; exact hm
theorem _root_.PolynomialMethods.growth_subalgebra.exists_bounded_polynomial_family {N l : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis N l) (hs : growth_subalgebra.Std H) {R₀ : ℕ} (hR : PolynomialMethods.ContainsSpecialLinear_1 R₀) (sz : PolynomialMethods.growth_subalgebra.Sc R₀ H.L) :
    ∃ c ≤ PolynomialMethods.growth_subalgebra.CompatibleLevelOperators R₀ 7, ∃ 𝒬 : Finset (MvPolynomial (Fin N) ℤ), (∀ Q ∈ 𝒬, Q.totalDegree ≤ PolynomialMethods.growth_subalgebra.TupleClosureAxioms R₀ 3 ∧ ∀ m, |Q.coeff m| ≤ PolynomialMethods.growth_subalgebra.TupleClosureAxioms R₀ 3) ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k], growth_subalgebra.AffineRelationSystem c (⊤ : Subring k) → ∀ g : transform_compatible N k,
        (g ∈ growth_subalgebra.G H ⊤ ⊤ ↔ Lie.ProductFieldAutomorphism H.L g ∧ ∀ Q ∈ 𝒬, exists_subst_hom_preserving_constant (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q) := by
  classical
  obtain ⟨c1, _ : c1 ≤ PolynomialMethods.growth_subalgebra.CompatibleLevelOperators R₀ 3, -, hc1⟩ := PolynomialMethods.growth_subalgebra.rel N l H hs R₀ hR sz
  obtain ⟨c2, _ : c2 ≤ PolynomialMethods.growth_subalgebra.CompatibleLevelOperators R₀ 7, -, nor_101⟩ := PolynomialMethods.growth_subalgebra.algebraic_adjoin_of_dimension_gap N l H hs R₀ hR sz
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, _, -, hc3⟩ := PolynomialMethods.growth_subalgebra.exists_affine_relation_constants H hs hR sz
  obtain ⟨integer_ring_criterion_of_saturation, _ : integer_ring_criterion_of_saturation ≤ PolynomialMethods.growth_subalgebra.CompatibleLevelOperators R₀ 4, -, hlo_110⟩ := PolynomialMethods.growth_subalgebra.exists_three_factor_decomposition N l H hs R₀ hR sz
  obtain ⟨curve_point_bound_of_auxiliary_bounds, _, h_loc_9592⟩ := PolynomialMethods.growth_subalgebra.exists_affine_relation_system H hs hR sz
  obtain ⟨𝒟, h_arg_2865, h_loc_11149⟩ := nor_101 ⊤
  obtain ⟨𝒬, h_arg_11623, coordinate_pairing⟩ := hc3 ⊤
  refine ⟨max (max (max c1 c2) (max curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation)) curve_point_bound_of_auxiliary_bounds, by have := PolynomialMethods.growth_subalgebra.scale_bounds_2 hR sz; omega, 𝒬, h_arg_11623, fun k _ _ h_loc_2816 g => ?_⟩
  have differential_height_data_of_coordinates_1 : growth_subalgebra.AffineRelationSystem c1 (⊤ : Subring k) := affine_relation_system_mono (by omega) h_loc_2816
  have h_loc_23382 : growth_subalgebra.AffineRelationSystem c2 (⊤ : Subring k) := affine_relation_system_mono (by omega) h_loc_2816
  have h_loc_21748 : growth_subalgebra.AffineRelationSystem curve_point_vanishing_of_fiber_hypotheses (⊤ : Subring k) := affine_relation_system_mono (by omega) h_loc_2816
  have h_loc_12565 : growth_subalgebra.AffineRelationSystem integer_ring_criterion_of_saturation (⊤ : Subring k) := affine_relation_system_mono (by omega) h_loc_2816
  have ad_quintic_annihilates : growth_subalgebra.AffineRelationSystem curve_point_bound_of_auxiliary_bounds (⊤ : Subring k) := affine_relation_system_mono (by omega) h_loc_2816
  obtain ⟨hKG, hG, -⟩ := hc1 ⊤ k ⊤ differential_height_data_of_coordinates_1
  obtain ⟨h_ne_zero_467, h_loc_7919⟩ := coordinate_pairing k h_loc_21748
  have h_loc_4582 : ∀ h ∈ growth_subalgebra.G H ⊤ (⊤ : Subring k), ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (h *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun h hh Q hQ y => h_ne_zero_467 Q hQ h (hKG ▸ hh) y
  constructor
  · intro hg
    exact ⟨(hG g hg).1, fun Q hQ => (polynomial_invariant_iff_eval g Q).mpr (h_loc_4582 g hg Q hQ)⟩
  rintro ⟨h_loc_19237, hQ⟩
  have hQ' : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (g *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun Q h => (polynomial_invariant_iff_eval g Q).mp (hQ Q h)
  obtain ⟨δ, ⟨hδ, transfer_of_algebraic_independent_images, h_le_515, e⟩, -⟩ := (h_loc_11149 k h_loc_23382 g).mp h_loc_19237
  rw [hKG] at h_le_515
  obtain ⟨-, -, h_loc_11404, hkk', h_arg_9090⟩ := hG transfer_of_algebraic_independent_images h_le_515
  have h_le_1461 : h_loc_11404 * transfer_of_algebraic_independent_images = 1 := mul_eq_one_comm.mp h_arg_9090
  set φ := g * h_loc_11404 with hφ
  have hφg : φ * transfer_of_algebraic_independent_images = g := by rw [hφ, mul_assoc, h_le_1461, mul_one]
  have h_loc_21677 : Lie.ProductFieldAutomorphism H.L φ := product_field_automorphism_mul h_loc_19237 (hG h_loc_11404 hkk').1
  have h_loc_24882 : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (φ *ᵥ y) Q = MvPolynomial.aeval y Q := by
    intro Q h_monic_31 y
    rw [hφ, ← mulVec_mulVec, hQ' Q h_monic_31, h_loc_4582 h_loc_11404 hkk' Q h_monic_31]
  obtain ⟨b, -, hb⟩ := h_loc_23382
  have h_ne_zero_1024 : φ = b • δ.map (Int.cast : ℤ → k) := by
    have : (c2.factorial : k) • φ = δ.map (Int.cast : ℤ → k) := by
      rw [hφ, ← smul_mul_assoc, e, mul_assoc, h_arg_9090, mul_one]
    rw [← this, smul_smul, hb, one_smul]
  have h_ne_zero_888 : ∀ i j, φ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1 := by
    intro i j hij
    rw [h_ne_zero_1024] at hij
    refine h_arg_2865 δ hδ i j fun h0 => hij ?_
    simp [h0]
  obtain ⟨𝒩, -, h_arg_1077, h_arg_9084⟩ := (hlo_110 ⊤ k h_loc_12565).2.2
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ y, growth_subalgebra.LocalProjectiveCoordinates H y → ∃ w ∈ 𝒩, φ *ᵥ y = w *ᵥ y := by
    intro y hy
    obtain ⟨w, h_le_5601, hw⟩ := h_loc_7919 y (φ *ᵥ y) hy (local_projective_mul_vec hs φ h_ne_zero_888 y hy) fun P hP => (h_loc_24882 P hP y).symm
    obtain ⟨w₀, hw₀, t, ht, rfl⟩ := h_arg_9084 w h_le_5601
    exact ⟨w₀, hw₀, by rw [hw, ← mulVec_mulVec, mul_vec_eq_self_of_local_projective ⊤ t ht y hy]⟩
  set P : transform_compatible N k := diagonal fun i => if H.wt i = 0 then 1 else 0 with hP
  have hPc : ∀ x, growth_subalgebra.LocalProjectiveCoordinates H (P *ᵥ x) := by
    intro x i hi; rw [hP, mulVec_diagonal, if_neg hi, zero_mul]
  have h_loc_15097 : ∀ y, growth_subalgebra.LocalProjectiveCoordinates H y → P *ᵥ y = y := by
    intro y hy; funext i; rw [hP, mulVec_diagonal]
    by_cases hi : H.wt i = 0
    · rw [if_pos hi, one_mul]
    · rw [if_neg hi, zero_mul, hy i hi]
  obtain ⟨w₀, hw₀, h_arg_12996⟩ : ∃ w ∈ 𝒩, ∀ y, growth_subalgebra.LocalProjectiveCoordinates H y → φ *ᵥ y = w *ᵥ y := by
    by_contra eva_108
    push_neg at eva_108
    have hne' : ∀ w : 𝒩, LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)) ≠ ⊤ := by
      intro w htop
      obtain ⟨y, hy, h_loc_21860⟩ := eva_108 w.1 w.2
      apply h_loc_21860
      have : ((φ - w.1) * P) *ᵥ y = 0 := by
        have := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : y ∈ LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)))
        simpa [sub_mul, sub_mulVec] using this
      rw [← mulVec_mulVec, h_loc_15097 y hy, sub_mulVec, sub_eq_zero] at this
      exact this
    obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hne'
    obtain ⟨w, hw, hwe⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings (P *ᵥ x) (hPc x)
    apply hx ⟨w, hw⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, ← mulVec_mulVec, sub_mulVec, hwe, sub_self]
  have h_mem_1288 : w₀ ∈ growth_subalgebra.G H ⊤ (⊤ : Subring k) := (h_arg_1077 hw₀).1
  obtain ⟨h_arg_1809, -, w₀', h_arg_8470, h_arg_2771⟩ := hG w₀ h_mem_1288
  have h_loc_9317 : w₀' * w₀ = 1 := mul_eq_one_comm.mp h_arg_2771
  have hψ : w₀' * φ ∈ growth_subalgebra.G H ⊤ (⊤ : Subring k) := by
    refine h_loc_9592 k ad_quintic_annihilates (w₀' * φ) (product_field_automorphism_mul (hG w₀' h_arg_8470).1 h_loc_21677) fun y hy => ?_
    rw [← mulVec_mulVec, h_arg_12996 y hy, mulVec_mulVec, h_loc_9317, one_mulVec]
  have : g = w₀ * (w₀' * φ) * transfer_of_algebraic_independent_images := by rw [← mul_assoc, h_arg_2771, one_mul, hφg]
  rw [this]
  exact mul_mem (mul_mem h_mem_1288 hψ) h_le_515
end finite_scale_index.valuation_matrix_subring
