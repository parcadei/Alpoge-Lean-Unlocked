import P.PrimeQuotientSubstitutionRelations_M47962
import P.FlatConditionTranspose_M75895
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
open IsLocalRing
variable {ρ : Fin l → ℤ} {Λ : IntegralLieBracketBasis l} {S : Set (Fin l → ℤ)} {g g' t u : transform_compatible n R} {y h d : complex_coordinate_condition n R}

theorem exists_valuation_residue_factorization {B L K : Type} [CommRing B] [Field L] [Field K] (ψ : B →+* L) (s : Function.Surjective ψ) (β : B →+* K)
    (i : Function.Injective β) : ∃ (O : ValuationSubring K) (β' : B →+* O) (lam : L →+* ResidueField O),
      (∀ b, (β' b : K) = β b) ∧ ∀ b, lam (ψ b) = residue O (β' b) := by
  obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring ((RingHom.ker ψ).map β.rangeRestrict) fun e => by
    obtain ⟨b, evr_100, blm_100⟩ := (Ideal.mem_map_iff_of_surjective _ β.rangeRestrict_surjective).1 ((Ideal.eq_top_iff_one _).1 e)
    obtain rfl := i ((congrArg Subtype.val blm_100).trans (map_one β).symm)
    exact one_ne_zero ((map_one ψ).symm.trans evr_100)
  exact ⟨O, β.codRestrict O fun b => h1 ⟨b, rfl⟩, ψ.liftOfSurjective s ⟨(residue O).comp (β.codRestrict O fun b => h1 ⟨b, rfl⟩), fun b e =>
    (residue_eq_zero_iff _).2 (O.coe_mem_nonunits_iff.1 (h2 ⟨_, Ideal.mem_map_of_mem _ e, rfl⟩))⟩, fun _ => rfl,
    fun b => ψ.liftOfRightInverse_comp_apply _ _ _ b⟩
theorem exists_integral_torus_reduction {K : Type} [Field K] {O : ValuationSubring K} (δ : SeparatedWeightBounds H O) {g : transform_compatible n K} (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ 1, ∃ t ∈ T H ⊤, ∃ k ∈ G H Λ (⊤ : Subring O), O.subtype.mapMatrix k = t * u * g := by
  obtain ⟨u, a, t, b, _, c, rfl⟩ := binary_lie_comparison_property.SeparatedWeightBounds.exists_adjoint_orbit_coordinates (O := O) δ (binary_lie_comparison_property.bounded_product_of_standard δ.exists_uniformization_lattice) hg
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, rfl⟩ := binary_lie_comparison_property.exists_subring_matrix_lift (A := O.toSubring) δ.two c
  obtain ⟨u', u1, -, mem_subfield_of_algebraic_sequence⟩ := (δ.map O.subtype).exists_right_inverse a
  obtain ⟨t', t1, -, t2⟩ := exists_right_inverse_mem_1 b
  exact ⟨u', u1, t', t1, k, shifted_commutator_sandwich_eq_zero, by rw [← mul_assoc, binary_lie_comparison_property.mul_reverse_mul_eq_one t2 mem_subfield_of_algebraic_sequence, one_mul]; rfl⟩
theorem exists_finite_ring_support (hg : g ∈ G H Λ ⊤) : ∃ s : Finset R, ∀ A : Subring R, ↑s ⊆ (A : Set R) → g ∈ G H Λ A := by
  classical
  exact binary_lie_comparison_property.group_generator_induction (P := fun g => ∃ s : Finset R, ∀ A : Subring R, ↑s ⊆ (A : Set R) → g ∈ G H Λ A)
    (fun u _ => ⟨Finset.univ.image (fun k => (u k).1) ∪ Finset.univ.image fun k => (u k)⁻¹.1, fun A e =>
      mem_group_of_mem_torus (binary_lie_comparison_property.mem_coordinate_space_iff.2 ⟨u, fun k => ⟨e (by simp), e (by simp)⟩, rfl⟩)⟩) (fun i a b c _ => ⟨{c}, fun A e => root_element_mem_1 a b (e (by simp))⟩)
    (fun a b ⟨s, c⟩ ⟨t, d⟩ => ⟨s ∪ t, fun A e => mul_mem (c A fun _ f => e (by simp [f])) (d A fun _ f => e (by simp [f]))⟩) hg
theorem exi_109 (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [Nontrivial B] [Algebra k B] [Algebra.FiniteType k B] : Nonempty (B →ₐ[k] k) := by
  obtain ⟨Q, hQ⟩ := Ideal.exists_maximal B
  let _ := Ideal.Quotient.field Q
  have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ Q)
  exact ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ k Q)⟩
theorem spec {k κ : Type} [Field k] [IsAlgClosed k] [Field κ] (lam : k →+* κ) (h2 : IsUnit (2 : k)) {g : transform_compatible n κ} (hg : g ∈ G H Λ ⊤) (z : κ) :
    ∃ (A : Subring κ) (c : k →+* A) (χ : A →+* k), A.subtype.comp c = lam ∧ χ.comp c = .id k ∧ z ∈ A ∧
      ∃ g₀ ∈ G H Λ (⊤ : Subring A), g = A.subtype.mapMatrix g₀ := by
  classical
  obtain ⟨s, hs⟩ := exists_finite_ring_support hg
  let _ := lam.toAlgebra
  let B := Algebra.adjoin k (↑(insert z s) : Set κ)
  have : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset _)
  obtain ⟨χ⟩ := exi_109 k B
  exact ⟨B.toSubring, algebraMap k B, χ.toRingHom, rfl, RingHom.ext χ.commutes, Algebra.subset_adjoin (by simp),
    binary_lie_comparison_property.exists_subring_matrix_lift (map_ofNat (algebraMap k B) 2 ▸ h2.map (algebraMap k B) : IsUnit (2 : B)) (hs _ fun _ a => Algebra.subset_adjoin (by simp [a]))⟩
open PowerSeries in
theorem exists_uniform_polynomial_constant (k : Type) [Field k] : ∃ (F : Type) (_ : Field F) (ι : k⟦X⟧ →+* F) (O : ValuationSubring F) (B : Subring k⟦X⟧) (j : B →+* O)
    (c : k →+* B) (s : B), O.subtype.comp j = ι.comp B.subtype ∧ B.subtype.comp c = C ∧ s.1 = X ∧ residue O (j s) = 1 ∧
      ∀ r : B, IsUnit (constantCoeff r.1) → IsUnit (residue O (j r)) → IsUnit r := by
  have i := IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧)
  obtain ⟨O, β, lam, h1, h2⟩ := exists_valuation_residue_factorization (Polynomial.evalRingHom (1 : k)) (fun a => ⟨Polynomial.C a, Polynomial.eval_C⟩)
    ((algebraMap k⟦X⟧ (FractionRing k⟦X⟧)).comp Polynomial.coeToPowerSeries.ringHom) (i.comp (Polynomial.coe_injective k))
  have m : ∀ p : Polynomial k, (p : k⟦X⟧) ∈ O.toSubring.comap (algebraMap _ _) := fun p => (h1 p ▸ (β p).2 : _ ∈ O)
  refine ⟨_, _, algebraMap _ _, O, O.toSubring.comap (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)), ((algebraMap k⟦X⟧ _).comp (Subring.subtype _)).codRestrict O
    fun r => Subring.mem_comap.1 r.2,
    (C : k →+* k⟦X⟧).codRestrict _ fun a => Polynomial.coe_C a ▸ m _, ⟨_, m Polynomial.X⟩, rfl, rfl, Polynomial.coe_X,
    (congrArg _ (Subtype.ext (h1 _).symm)).trans ((h2 _).symm.trans (by simp)), fun r a b => ?_⟩
  obtain ⟨p, hp⟩ := (isUnit_iff_constantCoeff.2 a).exists_right_inv
  obtain ⟨q, hq⟩ := (isUnit_of_map_unit _ _ b).exists_left_inv
  have : (q : FractionRing k⟦X⟧) = algebraMap _ _ p :=
    left_inv_eq_right_inv (a := algebraMap k⟦X⟧ _ r.1) (congrArg Subtype.val hq) (by rw [← map_mul, hp, map_one])
  exact IsUnit.of_mul_eq_one ⟨p, Subring.mem_comap.2 (this ▸ q.2)⟩ (Subtype.ext hp)
theorem unit_criterion_of_two_specializations {B k₀ k₁ : Type} [CommRing B] [CommRing k₀] [CommRing k₁] (c : R →+* B) (e₀ : B →+* k₀) (e₁ : B →+* k₁) {s : B}
    (h0 : e₀ s = 0) (h1 : e₁ s = 1) (hu : ∀ r, IsUnit (e₀ r) → IsUnit (e₁ r) → IsUnit r) (h2 : IsUnit (2 : R)) (hg : g ∈ G H Λ ⊤) :
    ∃ p ∈ G H Λ (⊤ : Subring B), e₀.mapMatrix p = 1 ∧ e₁.mapMatrix p = (e₁.comp c).mapMatrix g := by
  have t2 : IsUnit (2 : B) := map_ofNat c 2 ▸ h2.map c
  let M : Submonoid (transform_compatible n R) := ⟨⟨{g | ∃ p ∈ G H Λ (⊤ : Subring B), e₀.mapMatrix p = 1 ∧ e₁.mapMatrix p = (e₁.comp c).mapMatrix g},
    fun ⟨_, a, b, d⟩ ⟨_, a', b', d'⟩ => ⟨_, mul_mem a a', by rw [map_mul, b, b', one_mul], by rw [map_mul, map_mul, d, d']⟩⟩,
    1, one_mem _, map_one _, by rw [map_one, map_one]⟩
  refine (sup_le (cubic_splitting_bound fun ν u _ _ => ?_) (root_submonoid_le fun i a b z _ => ⟨_, root_element_mem_1 a b (a := s * c z) trivial, ?_, ?_⟩) : _ ≤ M) hg
  · obtain ⟨v, wed_100⟩ := hu (1 + s * (c u - 1)) (by simp [h0]) (by simpa [h1] using (u.isUnit.map c).map e₁)
    exact ⟨_, mem_group_of_mem_torus (unit_image_mem ν (u := v) trivial trivial), by rw [map_end_pow_apply, ← endomorphism_product_single (H := H) ν]; exact congrArg _ (Units.ext (by simp [wed_100, h0])),
      by rw [map_end_pow_apply, map_end_pow_apply]; exact congrArg _ (Units.ext (by simp [wed_100, h1]))⟩
  · rw [map_matrix_generator _ t2, map_mul, h0, zero_mul, root_element_zero]
  · rw [map_matrix_generator _ t2, map_matrix_generator _ h2, map_mul, h1, one_mul]; rfl
section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem map_mul_vec (g : transform_compatible n R) (y : complex_coordinate_condition n R) : φ.mapMatrix g *ᵥ (φ ∘ y) = φ ∘ (g *ᵥ y) := funext fun i => (φ.map_mulVec g y i).symm
theorem map_mem_integral_set (a : y ∈ integer_relation_submodule H R S) : φ ∘ y ∈ integer_relation_submodule H R' S := fun i b => by simp [a i b]
theorem integer_relation_of_map (i : Function.Injective φ) (a : φ ∘ y ∈ integer_relation_submodule H R' S) : y ∈ integer_relation_submodule H R S := fun j b => i ((a j b).trans (map_zero φ).symm)
theorem map_matrix_ad (y : complex_coordinate_condition n R) : φ.mapMatrix (ad H.L R y) = ad H.L R' (φ ∘ y) := by ext; simp [ad, Matrix.sum_apply]
theorem map_matrix_mem_circuit (a : g ∈ HomogeneousMonomialCircuit H R S) : φ.mapMatrix g ∈ HomogeneousMonomialCircuit H R' S := fun i j b => by simp [a i j b]
theorem mem_circuit_of_map_matrix_injective (i : Function.Injective φ) (a : φ.mapMatrix g ∈ HomogeneousMonomialCircuit H R' S) : g ∈ HomogeneousMonomialCircuit H R S :=
  fun p q b => i ((a p q b).trans (map_zero φ).symm)
variable (H) in
def tra_130 (k g : transform_compatible n R) : Prop := ∃ k', k * k' = 1 ∧ k * g * k' ∈ HomogeneousMonomialCircuit H R (PeriodGrowthBounds (l := l) 1)
theorem tra_130.map (a : tra_130 H t g) : tra_130 H (φ.mapMatrix t) (φ.mapMatrix g) :=
  let ⟨k, b, c⟩ := a; ⟨φ.mapMatrix k, by rw [← map_mul, b, map_one], by rw [← map_mul, ← map_mul]; exact map_matrix_mem_circuit φ c⟩
theorem tra_130.exi_108 (i : Function.Injective φ) (e : t * u = 1) (a : tra_130 H (φ.mapMatrix t) (φ.mapMatrix g)) : tra_130 H t g :=
  let ⟨k, b, c⟩ := a
  ⟨u, e, mem_circuit_of_map_matrix_injective φ i (by rwa [map_mul, map_mul, right_inv_eq_right_inv (by rw [← map_mul, e, map_one] : _ * φ.mapMatrix u = 1) b])⟩
end
theorem SeparatedWeightHypotheses.lie_normalizer_bound [IsLocalRing R] (γ : SeparatedWeightHypotheses H R) (δ : SeparatedWeightBounds H R) (hg : g ∈ G H Λ ⊤) (e : g ∈ HomogeneousMonomialCircuit H R (PeriodGrowthBounds (l := l) 1)) : ∃ t ∈ T H ⊤, ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ 1, g = t * u := by
  obtain ⟨u, a, v, b, m, c, rfl⟩ := γ.root_coroot_comap_bound δ hg (is_unit_lead_of_mul_eq_one (γ.exists_right_inverse_mem hg).choose_spec.2.1 (Or.inr (mem_opposite_coefficient_loci e).2))
  replace c := binary_lie_comparison_property.mem_torus_of_bounded_product (binary_lie_comparison_property.bounded_product_of_standard γ.exists_uniformization_lattice) c
  obtain ⟨v', v1, v2, -⟩ := γ.exists_right_inverse b
  obtain ⟨m', m1, dot_product_singleton_words, -⟩ := exists_right_inverse_mem_1 c
  have := mul_mem_homogeneous_circuit e (mul_mem_homogeneous_circuit (γ.mem_homogeneous_monomial_circuit v1) (torus_le_weight_submonoid (PeriodGrowthBounds (l := l) 1) m1).2 fun _ a _ b => add_mem a b) fun _ a _ b => add_mem a b
  rw [mul_assoc u, mul_assoc u, binary_lie_comparison_property.mul_reverse_mul_eq_one dot_product_singleton_words v2, mul_one] at this
  exact ⟨m, c, v, b, by rw [γ.opposite_weight_eq_one a (by rwa [neg_neg]), one_mul]⟩
theorem PairedRepresentationBounds.exists_integral_vector_decomposition (γ : PairedRepresentationBounds H R) (hd : ad H.L R h = diagonal d) (h0 : h ∈ integer_relation_submodule H R {0}) (hy : y - h ∈ integer_relation_submodule H R (arithmetic_function_family_of_intertwining Λ ρ 0)) :
    ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ, ∃ z ∈ integer_relation_submodule H R (arithmetic_function_family_of_intertwining Λ ρ 0), (∀ a, IsUnit (d a) → z a = 0) ∧ u *ᵥ y = h + z := by
  have : ∀ k, ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ, ∃ z ∈ integer_relation_submodule H R (arithmetic_function_family_of_intertwining Λ ρ 0), (∀ a, IsUnit (d a) → z a = 0) ∧ u *ᵥ y - (h + z) ∈ integer_relation_submodule H R (arithmetic_function_family_of_intertwining Λ ρ k) := fun k => by
    induction k with
    | zero => exact ⟨1, one_mem _, 0, zero_mem _, fun _ _ => rfl, by rwa [one_mulVec, add_zero]⟩
    | succ k ih =>
      obtain ⟨u, u1, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, mem_subfield_of_algebraic_sequence⟩ := ih
      obtain ⟨w, hw⟩ : ∃ w, u *ᵥ y = h + z + w := ⟨_, (add_sub_cancel _ _).symm⟩
      rw [hw, add_sub_cancel_left] at mem_subfield_of_algebraic_sequence
      have wei_121 : w ∈ integer_relation_submodule H R (arithmetic_function_family_of_intertwining Λ ρ 0) := fun a b => mem_subfield_of_algebraic_sequence a fun c => b ⟨c.1, (Int.natCast_nonneg k).trans_lt c.2⟩
      have e0 : (fun a => Ring.inverse (d a) * w a) ∈ integer_relation_submodule H R (arithmetic_function_family_of_intertwining Λ ρ k) := fun a b => mul_eq_zero_of_right _ (mem_subfield_of_algebraic_sequence a b)
      obtain ⟨t, t1, t2⟩ := γ.adjoint_remainder_mem e0
      refine ⟨_, mul_mem t1 u1, z + (w - diagonal d *ᵥ fun a => Ring.inverse (d a) * w a), fun a b => by simp [mulVec_diagonal, map_zeta_ratio_inv_action a b, wei_121 a b],
        fun a b => by simp [mulVec_diagonal, determinant_product_equations_of_fintype a b, Ring.mul_inverse_cancel_left _ _ b], ?_⟩
      convert add_mem (mul_vec_mem_weight_submodule t2 h0 (by rintro v a _ rfl; rwa [add_zero])) (mul_vec_mem_weight_submodule (add_mem (monomial_circuit_antitone t2 k.le_succ) (ad_mem_of_support_subset e0)) (add_mem map_zeta_ratio_inv_action wei_121) fun v a z b =>
        (⟨add_mem a.1 b.1, by have := a.2; have := b.2; rw [add_dotProduct]; push_cast; omega⟩ : _ ∈ arithmetic_function_family_of_intertwining Λ ρ (k + 1))) using 1
      rw [← mulVec_mulVec, hw, sub_add_cancel, sub_mulVec _ (ad _ _ _), ad_mul_vec_eq_neg_swap, hd]
      simp only [sub_mulVec, one_mulVec, mulVec_add]; abel
  obtain ⟨k, hk⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ ρ).toNat
  obtain ⟨u, a, z, b, c, e⟩ := this k
  exact ⟨u, a, z, b, c, sub_eq_zero.1 (funext fun b => e b fun c => by have := c.2; have := hk b; omega)⟩
theorem PairedRepresentationBounds.exists_commuting_weight_factor {k : Type} [Field k] (γ : PairedRepresentationBounds H k) {t u : transform_compatible n k} (ht : t ∈ T H ⊤) (hu : u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ) :
    ∃ v ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ, ∃ u' ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ, v * (t * u) = t * u' * v ∧ t * u' = u' * t := by
  obtain ⟨t', t1, t2, matrix_submodule_bound_combined⟩ := exists_right_inverse_mem_1 ht
  obtain ⟨z, -, rfl⟩ := binary_lie_comparison_property.mem_coordinate_space_iff.1 t1
  let Λ' : IntegralLieBracketBasis l := Λ ⊓ (AddMonoidHom.mk' (fun v => Additive.ofMul (binary_lie_comparison_property.exi_103 z v)) fun a b => congrArg _ (binary_lie_comparison_property.evaluation_add z a b)).ker
  have cm : ∀ e ∈ bounded_lattice_pairs_of_mem H Λ' ⊤ ρ, t * e = e * t := fun e a => by
    have : binary_lie_comparison_property.exists_uniform_fixed_space_bounds H z * e = e * binary_lie_comparison_property.exists_uniform_fixed_space_bounds H z := Matrix.ext fun p q => by
      rw [binary_lie_comparison_property.exists_uniform_fixed_space_bounds, diagonal_mul, mul_diagonal, mul_comm]
      exact (em (H.wt p - H.wt q ∈ Λ')).elim (fun c => by rw [← sub_add_cancel (H.wt p) (H.wt q), binary_lie_comparison_property.evaluation_add, show binary_lie_comparison_property.exi_103 z _ = 1 from c.2, one_mul])
        fun c => by rw [(γ.generated_le_weight_submonoid (mem_group_of_mem_valued_subfield a)).2 p q c, zero_mul, zero_mul]
    rw [← mul_one (t * e), ← matrix_submodule_bound_combined, mul_assoc, ← mul_assoc e, ← this, ← mul_assoc, ← mul_assoc, t2, one_mul]
  have le : bounded_lattice_pairs_of_mem H Λ' (⊤ : Subring k) ρ ≤ bounded_lattice_pairs_of_mem H Λ ⊤ ρ := unipotent_membership_mono fun _ _ a => ⟨a.1.1, a.2⟩
  have : ∀ j, ∃ v ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ, ∃ u₁ ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ, ∃ u₀ ∈ bounded_lattice_pairs_of_mem H Λ' ⊤ ρ, v * (t * u) = t * u₁ * v ∧ u₁ - u₀ ∈ HomogeneousMonomialCircuit H k (arithmetic_function_family_of_intertwining Λ ρ j) := fun j => by
    induction j with
    | zero => exact ⟨1, one_mem _, u, hu, 1, one_mem _, by simp, (γ.padic_subfield_iff_matrix_identities.1 hu).2⟩
    | succ j ih =>
      obtain ⟨v, v1, p, p1, q, bracket_quadratic_form_le, e, f⟩ := ih
      have L : ∀ {a b y}, b ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ → y ∈ integer_relation_submodule H k (arithmetic_function_family_of_intertwining Λ ρ j) → a - 1 - ad H.L k y ∈ HomogeneousMonomialCircuit H k (arithmetic_function_family_of_intertwining Λ ρ (j + 1)) →
          a * b - b - ad H.L k y ∈ HomogeneousMonomialCircuit H k (arithmetic_function_family_of_intertwining Λ ρ (j + 1)) ∧ b * a - b - ad H.L k y ∈ HomogeneousMonomialCircuit H k (arithmetic_function_family_of_intertwining Λ ρ (j + 1)) := fun {a b y} h1 h2 h3 => by
        have h4 := add_mem (monomial_circuit_antitone h3 j.le_succ) (ad_mem_of_support_subset h2)
        exact ⟨by convert add_mem h3 (monomial_circuit_antitone (monomial_circuit_mul (binary_lie_comparison_property.presentation_add_mem Λ) h4 (γ.padic_subfield_iff_matrix_identities.1 h1).2) (by omega)) using 1; noncomm_ring,
          by convert add_mem h3 (monomial_circuit_antitone (monomial_circuit_mul (binary_lie_comparison_property.presentation_add_mem Λ) (γ.padic_subfield_iff_matrix_identities.1 h1).2 h4) (by omega)) using 1; noncomm_ring⟩
      obtain ⟨q', definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := γ.exists_right_inverse (le bracket_quadratic_form_le)
      obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := adjoint_raises_monomial_degree γ (M := q' * p - 1) (by rw [add_sub_cancel]; exact (γ.padic_subfield_iff_matrix_identities.1 (mul_mem definable_formula_exists_arrays p1)).1) (by
        convert add_mem f (monomial_circuit_antitone (monomial_circuit_mul (binary_lie_comparison_property.presentation_add_mem Λ) (γ.padic_subfield_iff_matrix_identities.1 definable_formula_exists_arrays).2 f) (by omega)) using 1
        rw [sub_mul, one_mul, add_sub_cancel, mul_sub, definable_exists_finite_coefficient_data])
      replace mixed_anticommutator_eq_scaled_delta : y ∈ integer_relation_submodule H k (arithmetic_function_family_of_intertwining Λ ρ j) := fun _ => γ.ultrametric_theta_torsion_criterion mixed_anticommutator_eq_scaled_delta
      obtain ⟨y₀, a1, a2, a3⟩ := relation_submodule_transfer (H := H) Λ' y
      obtain ⟨r, r1, r2⟩ := γ.adjoint_remainder_mem (Λ := Λ') (ν := ρ) (k := j) (y := y₀) fun a b =>
        (em (H.wt a ∈ Λ')).elim (fun c => a3 _ mixed_anticommutator_eq_scaled_delta a fun s => b ⟨c, s.2⟩) (a1 a)
      have h_le_2666 : (fun a => ((binary_lie_comparison_property.exi_103 z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) ∈ integer_relation_submodule H k (arithmetic_function_family_of_intertwining Λ ρ j) := fun a b =>
        mul_eq_zero_of_right _ (sub_mem (a3 _ mixed_anticommutator_eq_scaled_delta) mixed_anticommutator_eq_scaled_delta a b)
      have h_le_4011 : binary_lie_comparison_property.exists_uniform_fixed_space_bounds H z *ᵥ (fun a => ((binary_lie_comparison_property.exi_103 z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) =
          (fun a => ((binary_lie_comparison_property.exi_103 z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) + (y₀ - y) := funext fun a => by
        rw [binary_lie_comparison_property.exists_uniform_fixed_space_bounds, mulVec_diagonal, Pi.add_apply, ← sub_eq_iff_eq_add', ← sub_one_mul]
        by_cases c : (y₀ - y) a = 0
        · rw [c, mul_zero, mul_zero]
        exact mul_inv_cancel_left₀ (fun s => c (a2 a (not_not.2 ⟨by_contra fun b => c (sub_mem (a3 _ mixed_anticommutator_eq_scaled_delta) mixed_anticommutator_eq_scaled_delta a fun s => b s.1),
          (Units.ext (sub_eq_zero.1 s) : binary_lie_comparison_property.exi_103 z _ = 1)⟩))) _
      generalize (fun a => ((binary_lie_comparison_property.exi_103 z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) = η at h_le_2666 h_le_4011
      obtain ⟨s, s1, s2⟩ := γ.adjoint_remainder_mem h_le_2666
      obtain ⟨s', mul_vec_eq_zero_of_det_ne_zero, -, determinant_product_equations_of_pos⟩ := γ.exists_right_inverse s1
      have tez_100 := γ.isi_100 (Λ' := ⊥) (by simp) (mem_group_of_mem_torus t1) (mem_group_of_mem_torus ht) matrix_submodule_bound_combined s1
      have n1 := mul_mem (mul_mem tez_100 p1) mul_vec_eq_zero_of_det_ne_zero
      refine ⟨_, mul_mem s1 v1, _, n1, _, mul_mem bracket_quadratic_form_le r1, by
        simp only [mul_assoc, e, ← mul_assoc s', determinant_product_equations_of_pos, ← mul_assoc t (binary_lie_comparison_property.exists_uniform_fixed_space_bounds H z), t2, one_mul], ?_⟩
      convert sub_mem (add_mem (sub_mem (L (a := binary_lie_comparison_property.exists_uniform_fixed_space_bounds H z * s * t) p1 (add_mem h_le_2666 (sub_mem (a3 _ mixed_anticommutator_eq_scaled_delta) mixed_anticommutator_eq_scaled_delta)) ?_).1 (L n1 h_le_2666 s2).2) (L (le bracket_quadratic_form_le) mixed_anticommutator_eq_scaled_delta y2).2)
        (L (le bracket_quadratic_form_le) (a3 _ mixed_anticommutator_eq_scaled_delta) (directional_difference_le_succ r2 fun _ a => ⟨a.1.1, a.2⟩)).2 using 1
      · rw [mul_assoc _ s', determinant_product_equations_of_pos, mul_one, ← mul_assoc q, eva_104, one_mul, ad_add_3, ad_sub_1]; abel
      rw [← h_le_4011, (binary_lie_comparison_property.torus_action_is_parabolic z).adjoint_matrix_eq matrix_submodule_bound_combined, ← matrix_submodule_bound_combined, ← sub_mul, ← sub_mul, ← mul_sub_one, ← mul_sub]
      exact mul_mem_homogeneous_circuit (mul_mem_homogeneous_circuit (torus_le_weight_submonoid ⊥ t1).2 s2 (by rintro _ rfl v a; rwa [zero_add])) (torus_le_weight_submonoid ⊥ ht).2 (by rintro v a _ rfl; rwa [add_zero])
  obtain ⟨j, hj⟩ := Finite.exists_le fun p : Fin n × Fin n => ((H.wt p.1 - H.wt p.2) ⬝ᵥ ρ).toNat
  obtain ⟨v, a, p, b, q, c, e, f⟩ := this j
  obtain rfl : p = q := sub_eq_zero.1 (Matrix.ext fun a b => f a b fun c => c.2.not_ge (Int.toNat_le.1 (hj (a, b))))
  exact ⟨v, a, p, b, e, cm p c⟩
theorem PairedRepresentationBounds.mem_normalizer_of_compatible [Nontrivial R] (γ : PairedRepresentationBounds H R) (h : g ∈ compatible_submonoid H R Λ) : g ∈ N H Λ ⊤ :=
  let ⟨a, _, b, _⟩ := h; ⟨a, fun j hj => let ⟨i, e, _⟩ := b.ex γ a j; ⟨i, b.homogeneous_gradient_estimate hj e⟩⟩

end finite_scale_index.growth_subalgebra
