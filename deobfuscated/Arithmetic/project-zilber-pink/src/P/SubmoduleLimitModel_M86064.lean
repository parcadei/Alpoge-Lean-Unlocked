import P.LocalNumberFieldEstimate_M99302
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
open IsLocalRing MvPolynomial
variable {Λ : IntegralLieBracketBasis l} {y y₀ : complex_coordinate_condition n R} {t t' : Fin l → R} {g u : transform_compatible n R} {w : complex_vector_locus l}

def det_eq_vandermonde_sum (v : Fin l → ℤ) (t : Fin l → R) : R := (fun k => (v k : R)) ⬝ᵥ t
theorem monomial_single_one (k) (t : Fin l → R) : det_eq_vandermonde_sum (Pi.single k 1) t = t k := by simp [det_eq_vandermonde_sum, dotProduct, Pi.single_apply]
theorem evaluation_under_basis_change {ω : period_endomorphism_algebra l} (h : ∀ k, det_eq_vandermonde_sum (ω (Pi.single k 1)) t = t' k) (v) : det_eq_vandermonde_sum (ω v) t = det_eq_vandermonde_sum v t' := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  simp only [det_eq_vandermonde_sum, dotProduct, ← h, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
theorem Std.finite_standard_matrix_family (σ : Std H) : (wronskian_linear_combination_eventually H Λ : Set (period_endomorphism_algebra l)).Finite :=
  Set.Finite.of_injOn (f := fun (w : period_endomorphism_algebra l) b => w (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt}) (fun _ h b => (σ.weight_range_and_lattice_congruence h).1 _ ⟨b, rfl⟩)
    (fun _ _ _ _ e => (Pi.basisFun ℤ _).ext fun k => by
      obtain ⟨b, f⟩ := σ.base.1 k; rw [Pi.basisFun_apply, ← f]; exact congrFun e b) (Set.Finite.pi' fun _ => Set.finite_range _)
def bilinear_indexed_matrix (s : Finset (period_endomorphism_algebra l)) (t : Fin l → R) : MvPolynomial (Option (Fin l)) R :=
  ∏ ω ∈ s, (X none - ∑ k, C (det_eq_vandermonde_sum (ω (Pi.single k 1)) t) * X (some k))
variable (H) in
def SubmoduleLimitModel (y : complex_coordinate_condition n R) (t : Fin l → R) : Prop :=
  ∃ g ∈ G H ⊤ (⊤ : Subring R), ∃ y₀ ∈ integer_relation_submodule H R {0}, g *ᵥ y - y₀ ∈ integer_relation_submodule H R (subgroup_coefficient_ring 1) ∧ ad H.L R y₀ = coefficient_bound_of_algebraic_independence H t
section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem map_bilinear_indexed_matrix (s) (t : Fin l → R) : map φ (bilinear_indexed_matrix s t) = bilinear_indexed_matrix s (φ ∘ t) := by simp [bilinear_indexed_matrix, det_eq_vandermonde_sum, dotProduct]
theorem coefficient_bound_map_1 (t : Fin l → R) : φ.mapMatrix (coefficient_bound_of_algebraic_independence H t) = coefficient_bound_of_algebraic_independence H (φ ∘ t) := by simp [coefficient_bound_of_algebraic_independence, diagonal_map, dotProduct]
theorem SubmoduleLimitModel.map (h2 : IsUnit (2 : R)) (h : SubmoduleLimitModel H y t) : SubmoduleLimitModel H (φ ∘ y) (φ ∘ t) :=
  let ⟨_, a, y₀, b, c, d⟩ := h
  ⟨_, map_matrix_mem_top φ h2 a, _, map_mem_integral_set φ b, by rw [map_mul_vec]; exact fun i e => (map_sub φ _ _).symm.trans (map_mem_integral_set φ c i e), by rw [← map_matrix_ad, d, coefficient_bound_map_1]⟩
end
theorem Std.coefficient_bound_injective (σ : Std H) (h : coefficient_bound_of_algebraic_independence H t = coefficient_bound_of_algebraic_independence H t') : t = t' := funext fun k => by
  obtain ⟨b, e⟩ := σ.base.1 k
  rw [← monomial_single_one k t, ← monomial_single_one k t', ← e]; exact congrFun (diagonal_injective h) b
theorem Std.rep (σ : Std H) (hg : g ∈ G H ⊤ ⊤) (h : g *ᵥ y ∈ integer_relation_submodule H R (PeriodGrowthBounds (l := l) 1)) : ∃ t, SubmoduleLimitModel H y t :=
  let ⟨p, a, b⟩ := exists_relation_mod_coefficient_ring (binary_lie_comparison_property.bounded_product_of_standard σ) h; let ⟨t, c⟩ := σ.exists_ad_parameter a; ⟨t, g, hg, p, a, b, c⟩
theorem mem_nonzero_relation_submodule (h : y ∈ integer_relation_submodule H R (subgroup_coefficient_ring 1)) : y ∈ integer_relation_submodule H R {0}ᶜ := fun a b => h a (by simp [show H.wt a = 0 from not_not.1 b, subgroup_coefficient_ring])
theorem PairedRepresentationBounds.mul_vec_sub_mem_relation_submodule (γ : PairedRepresentationBounds H R) (hu : u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ 1) (h0 : y₀ ∈ integer_relation_submodule H R {0}) (h : y - y₀ ∈ integer_relation_submodule H R (subgroup_coefficient_ring 1)) : u *ᵥ y - y₀ ∈ integer_relation_submodule H R (subgroup_coefficient_ring 1) := by
  convert add_mem ((mem_opposite_coefficient_loci (γ.mem_homogeneous_monomial_circuit hu)).1 _ h) (mul_vec_mem_weight_submodule (γ.padic_subfield_iff_matrix_identities.1 hu).2 h0 (by rintro v a _ rfl; rw [add_zero]; exact a.2)) using 1
  rw [mulVec_sub, sub_mulVec, one_mulVec, sub_add_sub_cancel]
theorem Std.bilinear_matrix_of_equal_determinants (σ : Std H) {ω} (h : ω ∈ wronskian_linear_combination_eventually H Λ) (e : ∀ v, det_eq_vandermonde_sum (ω v) t = det_eq_vandermonde_sum v t') : bilinear_indexed_matrix (σ.finite_standard_matrix_family (Λ := Λ)).toFinset t' = bilinear_indexed_matrix (σ.finite_standard_matrix_family (Λ := Λ)).toFinset t :=
  let ⟨ω', a, b, c⟩ := presentation_bound_wronskian h
  Finset.prod_nbij' (ω * ·) (ω' * ·) (fun _ f => by simpa using mul_mem h (by simpa using f)) (fun _ f => by simpa using mul_mem a (by simpa using f))
    (fun _ _ => by simp only [← mul_assoc, c, one_mul]) (fun _ _ => by simp only [← mul_assoc, b, one_mul]) fun _ _ => by
      simp only [Module.End.mul_apply, e]
theorem exists_permutation_preserving_evaluation [IsDomain R] {s : Finset (period_endomorphism_algebra l)} (h : 1 ∈ s) (e : bilinear_indexed_matrix s t = bilinear_indexed_matrix s t') : ∃ ω ∈ s, ∀ v, det_eq_vandermonde_sum (ω v) t = det_eq_vandermonde_sum v t' := by
  have := congrArg (aeval fun o : Option (Fin l) => (o.elim (∑ k, C (t' k) * X k) X : MvPolynomial (Fin l) R)) e
  simp only [bilinear_indexed_matrix, map_prod] at this
  obtain ⟨ω, a, b⟩ := Finset.prod_eq_zero_iff.1 (this.trans (Finset.prod_eq_zero h (by simp [monomial_single_one])))
  exact ⟨ω, a, evaluation_under_basis_change fun k => Eq.symm (by simpa [Pi.single_apply, sub_eq_zero] using congrArg (eval (Pi.single k 1)) b)⟩
theorem SubmoduleLimitModel.int {A : Type} [CommRing A] (φ : A →+* R) (γ : PairedRepresentationBounds H R) {y : complex_coordinate_condition n A} (h : SubmoduleLimitModel H (φ ∘ y) t) (a) : φ.IsIntegralElem (det_eq_vandermonde_sum (H.wt a) t) := by
  obtain ⟨g, g1, p, -, p2, projection_eq_of_bracket_eq_zero⟩ := h
  obtain ⟨g', -, g2, -⟩ := γ.exists_right_inverse_mem g1
  have h1 := ad_mem_of_support_subset p2
  rw [ad_sub_1, projection_eq_of_bracket_eq_zero] at h1
  have h2 := congrArg (fun M => (g * M * g') a a) (aeval_self_charpoly (ad H.L R (φ ∘ y)))
  simp only [Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    fun i => (SemiconjBy.pow_right ((γ.generated_le_weight_submonoid g1).1 (φ ∘ y)) i).eq, mul_assoc _ g, g2, mul_one, Matrix.sum_apply, Matrix.smul_apply,
    fun i => sub_eq_zero.1 (pow_mem_homogeneous_circuit h1 i a a (by simp [subgroup_coefficient_ring])), diagonal_pow, diagonal_apply_eq, mul_zero, zero_mul] at h2
  refine ⟨_, charpoly_monic (ad H.L A y), ?_⟩
  rw [← Polynomial.eval_map, ← charpoly_map, ← φ.mapMatrix_apply, map_matrix_ad, Polynomial.eval_eq_sum_range]
  exact h2
theorem SubmoduleLimitModel.val {K : Type} [Field K] {O : ValuationSubring K} (δ : SeparatedWeightBounds H O) {y : complex_coordinate_condition n O} {t} (h : SubmoduleLimitModel H (O.subtype ∘ y) t) :
    ∃ t₀, O.subtype ∘ t₀ = t ∧ SubmoduleLimitModel H y t₀ := by
  obtain ⟨g, g1, p, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h
  obtain ⟨u, u1, _, r1, k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_integral_torus_reduction δ g1
  obtain ⟨z, -, rfl⟩ := binary_lie_comparison_property.mem_coordinate_space_iff.1 r1
  have h1 := (mem_opposite_coefficient_loci (torus_le_weight_submonoid _ r1).2).1 _ ((δ.map O.subtype).mul_vec_sub_mem_relation_submodule u1 p1 p2)
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, ← mul_106, map_mul_vec, show binary_lie_comparison_property.exists_uniform_fixed_space_bounds H z *ᵥ p = p from funext fun a => by
    by_cases e : H.wt a = 0 <;> simp [binary_lie_comparison_property.exists_uniform_fixed_space_bounds, mulVec_diagonal, e, binary_lie_comparison_property.unit_product_zero, p1 a]] at h1
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_relation_mod_coefficient_ring (binary_lie_comparison_property.bounded_product_of_standard δ.exists_uniformization_lattice) (integer_relation_of_map _ O.subtype_injective (y := k *ᵥ y) (sub_add_cancel (O.subtype ∘ (k *ᵥ y)) p ▸
    add_mem (fun a b => h1 a fun c => b (le_of_lt c : 0 ≤ H.wt a ⬝ᵥ 1)) fun a b => p1 a fun c => b (c ▸ zero_mem (PeriodGrowthBounds (l := l) 1))))
  obtain ⟨t₀, eva_104⟩ := δ.exists_uniformization_lattice.exists_ad_parameter bracket_quadratic_form_le
  refine ⟨t₀, δ.exists_uniformization_lattice.coefficient_bound_injective ?_, k, shifted_commutator_sandwich_eq_zero, q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩
  rw [← coefficient_bound_map_1, ← eva_104, map_matrix_ad, ← projection_eq_of_bracket_eq_zero, sub_eq_zero.1 (sup_zero_valuation (sub_mem (map_mem_integral_set O.subtype bracket_quadratic_form_le) p1) (mem_nonzero_relation_submodule ?_))]
  convert sub_mem h1 (map_mem_integral_set O.subtype definable_formula_exists_arrays) using 1
  ext; simp
theorem exists_extension_to_algebraic_closure {A K : Type} [CommRing A] [IsDomain A] [Field K] [IsAlgClosed K] (f : A →+* K) (i : Function.Injective f) :
    ∃ e : AlgebraicClosure (FractionRing A) →+* K, e.comp (algebraMap A _) = f := by
  let _ := (IsFractionRing.lift i : FractionRing A →+* K).toAlgebra
  let e : AlgebraicClosure (FractionRing A) →ₐ[FractionRing A] K := IsAlgClosed.lift
  exact ⟨e.toRingHom, RingHom.ext fun a => (e.commutes (algebraMap A _ a)).trans (IsFractionRing.lift_algebraMap i a)⟩
theorem SubmoduleLimitModel.lift_unique_of_jacobian {k : Type} [Field k] (γ : SeparatedWeightHypotheses H k) {y : complex_coordinate_condition n k} {t t'} (h : SubmoduleLimitModel H y t) (h' : SubmoduleLimitModel H y t') :
    bilinear_indexed_matrix (γ.exists_uniformization_lattice.finite_standard_matrix_family (Λ := ⊤)).toFinset t' = bilinear_indexed_matrix (γ.exists_uniformization_lattice.finite_standard_matrix_family (Λ := ⊤)).toFinset t := by
  obtain ⟨g, g1, p, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h
  obtain ⟨f, f1, q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := h'
  obtain ⟨f', f2, -, map_ring_bifiltration_exp_mul_exp⟩ := γ.exists_right_inverse_mem f1
  obtain ⟨u, u1, s, ⟨s1, w, s2, mul_vec_eq_zero_of_det_ne_zero⟩, v, v1, e⟩ := γ.exists_double_coset_factorization (binary_lie_comparison_property.bounded_product_of_standard γ.exists_uniformization_lattice) (binary_lie_comparison_property.bounded_product_of_standard γ.exists_uniformization_lattice) (mul_mem g1 f2)
  obtain ⟨u', mem_subfield_of_algebraic_sequence, -, triple_sub_one_mul_eq_zero⟩ := γ.exists_right_inverse u1
  have h1 := mem_nonzero_relation_submodule (γ.mul_vec_sub_mem_relation_submodule mem_subfield_of_algebraic_sequence p1 p2)
  rw [← mul_one g, ← map_ring_bifiltration_exp_mul_exp, ← mul_assoc, e, mulVec_mulVec, mul_assoc u, mul_assoc u, ← mul_assoc u', triple_sub_one_mul_eq_zero, one_mul, ← mulVec_mulVec, ← mulVec_mulVec] at h1
  have h2 := sub_mem h1 (mul_vec_mem_integer_relation (g := s) (S := {0}ᶜ) (fun a b c d => s2 a b fun z => d ((map_eq_zero_iff w w.injective).1 (z.symm.trans (not_not.1 c))))
    (mem_nonzero_relation_submodule (γ.mul_vec_sub_mem_relation_submodule v1 bracket_quadratic_form_le definable_formula_exists_arrays)))
  rw [mulVec_sub s, sub_sub_sub_cancel_left] at h2
  have h3 := (γ.generated_le_weight_submonoid s1).1 q
  rw [sub_eq_zero.1 (sup_zero_valuation (sub_mem (mul_vec_mem_integer_relation (S := {0}) (S' := {0}) (fun a b c d => s2 a b fun z => c (z.trans ((congrArg w d).trans (map_zero w)))) bracket_quadratic_form_le) p1) h2),
    projection_eq_of_bracket_eq_zero, eva_104] at h3
  refine γ.exists_uniformization_lattice.bilinear_matrix_of_equal_determinants mul_vec_eq_zero_of_det_ne_zero (evaluation_under_basis_change fun j => ?_)
  obtain ⟨b, hb⟩ := γ.exists_uniformization_lattice.base.1 j
  obtain ⟨a, ha⟩ := binary_lie_comparison_property.exists_ne_zero_in_column (γ.exists_right_inverse_mem s1).choose_spec.2.1 b
  have := congrFun₂ h3 a b
  rw [coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, mul_diagonal, diagonal_mul, mul_comm, not_not.1 (mt (s2 a b) ha), hb] at this
  exact (mul_right_cancel₀ ha this).symm.trans (monomial_single_one j t')

theorem exists_inverse_with_denominator_1 (reg : independent_multiples_small_span_bound) : integral_form_condition := fun n l H σ => by
  classical
  obtain ⟨c1, c0, h1⟩ := exists_separated_weight_bounds reg σ
  obtain ⟨c2, -, h2⟩ := σ.exists_factorial_unit_threshold_of_std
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
  refine ⟨c1 + c2, by omega, fun _ => ⟨Ψ.coeffs, fun k _ ok => ?_⟩⟩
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
