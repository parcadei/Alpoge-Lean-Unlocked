import P.Cone_M45329
import P.ExistsRightInverseMinorBound_M03641
import P.TendstoOfFlatValuationTransfer_M30728
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
variable {i j : Fin n} {m : ℤ} {ν μ ρ : Fin l → ℤ} {Λ Λ' : IntegralLieBracketBasis l} {Ψ : Set (Fin l → ℤ)} {g g' u : transform_compatible n R}

def zpow_mul_mem_padic_int_iff (w : complex_vector_locus l) : period_endomorphism_algebra l := w.toAddMonoidHom.toIntLinearMap
variable (H R Λ) in
def compatible_submonoid : Submonoid (transform_compatible n R) where
  carrier := {g | g ∈ G H Λ ⊤ ∧ ∃ w, Mat_100 H w g ∧ zpow_mul_mem_padic_int_iff w ∈ wronskian_linear_combination_eventually H Λ}
  one_mem' := ⟨one_mem _, _, binary_lie_comparison_property.rational_adjoint_span_of_mem (one_mem (T H ⊤)), one_mem (wronskian_linear_combination_eventually H Λ)⟩
  mul_mem' := fun ⟨a, _, b, c⟩ ⟨d, _, e, f⟩ => ⟨mul_mem a d, _, b.mul e, mul_mem c f⟩
theorem top_subgroup_le_compatible_submonoid : T H ⊤ ≤ compatible_submonoid H R Λ := fun _ h => ⟨mem_group_of_mem_torus h, _, binary_lie_comparison_property.rational_adjoint_span_of_mem h, one_mem (wronskian_linear_combination_eventually H Λ)⟩
theorem root_sandwich_mem_group (c : InvariantPolynomialCorrespondence H i j m ν) (h : H.wt i ∈ Λ) (a b : R) : x H i a * x H j b * x H i a ∈ G H Λ ⊤ :=
  mul_mem (mul_mem (root_element_mem_1 c.specialize_at_vanishing_parameter h trivial) (root_element_mem_1 c.coroot_bracket_basis (c.exi_106 ▸ neg_mem h) trivial)) (root_element_mem_1 c.specialize_at_vanishing_parameter h trivial)
theorem SeparatedWeightHypotheses.exists_adjoint_lift (γ : SeparatedWeightHypotheses H R) {ω} (h : ω ∈ wronskian_linear_combination_eventually H Λ) : ∃ s ∈ G H Λ (⊤ : Subring R), ∃ w, Mat_100 H w s ∧ zpow_mul_mem_padic_int_iff w = ω := by
  induction h using Submonoid.closure_induction with
  | one => exact ⟨1, one_mem _, _, binary_lie_comparison_property.rational_adjoint_span_of_mem (one_mem (T H ⊤)), rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨s, s1, w, s2, rfl⟩ := ha
    obtain ⟨t, t1, v, t2, rfl⟩ := hb
    exact ⟨_, mul_mem s1 t1, _, s2.mul t2, rfl⟩
  | mem a h =>
    obtain ⟨i, j, m, ν, c, h, rfl⟩ := h
    obtain ⟨p, hp, up⟩ := γ.weighted_product_bound (γ.homogeneous_triple_comparison c)
    obtain ⟨q, hq⟩ := up.exists_right_inv
    exact ⟨_, root_sandwich_mem_group c h q (-1), _, binary_lie_comparison_property.rational_adjoint_span_triple γ.toPairedRepresentationBounds c hp (by rw [hq, one_mul]), rfl⟩
theorem SeparatedWeightHypotheses.exists_double_coset_factorization {k : Type} [Field k] {g : transform_compatible n k} (γ : SeparatedWeightHypotheses H k) (hμ : BoundedProductRing H Λ μ) (hν : BoundedProductRing H Λ ν) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ, ∃ s ∈ compatible_submonoid H k Λ, ∃ u' ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν, g = u * s * u' := by
  have := binary_lie_comparison_property.exists_ring_model_of_galois_rat_func γ.toPairedRepresentationBounds γ.exists_uniformization_lattice (Z := {z | ∃ s ∈ compatible_submonoid H k Λ, ∃ u' ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν, z = s * u'}) ?_ hμ
    ⟨1, one_mem _, 1, one_mem _, (one_mul _).symm⟩
    (by rintro t _ ⟨s, a, u, b, rfl⟩; exact ⟨_, mul_mem (top_subgroup_le_compatible_submonoid (binary_lie_comparison_property.unit_parameter_mem_torus t)) a, u, b, (mul_assoc _ _ _).symm⟩) hg
  · obtain ⟨u, a, _, ⟨s, b, u', c, rfl⟩, e⟩ := this
    exact ⟨u, a, s, b, u', c, e.trans (mul_assoc _ _ _).symm⟩
  rintro i j hi shifted_commutator_sandwich_eq_zero e a _ ⟨s, s0, u, hu, rfl⟩
  obtain ⟨s1, w, s2, -⟩ := id s0
  obtain ⟨i', c, e1, p1, p2, projection_eq_of_bracket_eq_zero⟩ := s2.pass γ.toPairedRepresentationBounds s1 hi shifted_commutator_sandwich_eq_zero
  obtain ⟨j', d, e2, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := s2.pass γ.toPairedRepresentationBounds s1 (binary_lie_comparison_property.opposite_weight_ne_zero e hi) (binary_lie_comparison_property.adjoint_mem_marked_fiber e shifted_commutator_sandwich_eq_zero)
  have e' : H.wt i' + H.wt j' = 0 := by rw [e1, e2, ← map_add, e, map_zero]
  by_cases f : 0 < H.wt i' ⬝ᵥ ν
  · exact ⟨0, _, ⟨s, s0, _, mul_mem (binary_lie_comparison_property.coordinate_mem_padic_subfield p2 f (a := c * a) trivial) hu, rfl⟩, by rw [root_element_zero, one_mul, ← mul_assoc, projection_eq_of_bracket_eq_zero, mul_assoc]⟩
  by_cases a0 : a = 0
  · exact ⟨0, _, ⟨s, s0, u, hu, rfl⟩, by rw [a0, root_element_zero, root_element_zero]⟩
  obtain ⟨m, η, o⟩ := γ.exists_uniformization_lattice.homogeneous_triple_comparison (binary_lie_comparison_property.opposite_weight_ne_zero e hi) ((add_comm _ _).trans e)
  obtain ⟨p, hp, up⟩ := γ.weighted_product_bound (γ.homogeneous_triple_comparison o)
  refine ⟨(p * a)⁻¹, _, ⟨_, mul_mem (⟨root_sandwich_mem_group o (binary_lie_comparison_property.adjoint_mem_marked_fiber e shifted_commutator_sandwich_eq_zero) (-(p * a)⁻¹) a, _, binary_lie_comparison_property.rational_adjoint_span_triple γ.toPairedRepresentationBounds o hp
    (by have := up.ne_zero; field_simp), cusp_norm_mem_wronskian o (binary_lie_comparison_property.adjoint_mem_marked_fiber e shifted_commutator_sandwich_eq_zero)⟩ : _ ∈ compatible_submonoid H k Λ) s0, _, mul_mem (binary_lie_comparison_property.coordinate_mem_padic_subfield definable_formula_exists_arrays
      (by have := hν i' p1 p2; rw [binary_lie_comparison_property.weight_dot_eq_neg_of_add_eq_zero e']; omega) (a := d * (p * a)⁻¹) trivial) hu, rfl⟩, ?_⟩
  rw [mul_assoc _ s, ← mul_assoc s (x H j' _), ← eva_104]
  simp only [← mul_assoc, γ.root_subgroup_add o.specialize_at_vanishing_parameter, add_neg_cancel, root_element_zero, one_mul]
  rw [mul_assoc (x H i a) (x H j _), γ.root_subgroup_add o.specialize_at_vanishing_parameter, neg_add_cancel, root_element_zero, mul_one]

section
variable {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R))
include h2
theorem map_matrix_mem_top (h : g ∈ G H Λ ⊤) : φ.mapMatrix g ∈ G H Λ ⊤ :=
  (sup_le (cubic_splitting_bound fun ν u _ _ => Submonoid.mem_comap.2 (map_end_pow_apply φ ν u ▸ mem_group_of_mem_torus (unit_image_mem ν trivial trivial)))
    (root_submonoid_le fun i a b c _ => Submonoid.mem_comap.2 (map_matrix_generator φ h2 i c ▸ root_element_mem_1 a b trivial)) : _ ≤ (G H Λ ⊤).comap φ.mapMatrix) h
variable (s : Function.Surjective φ)
include s
theorem unipotent_le_map : U H ⊤ Ψ ≤ (U H ⊤ Ψ).map φ.mapMatrix := root_submonoid_le fun i a b c _ => by
  obtain ⟨c, rfl⟩ := s c; exact ⟨_, root_element_mem a b trivial, map_matrix_generator φ h2 i c⟩
omit h2 in
theorem le_map_matrix_of_local_hom [IsLocalHom φ] : T H ⊤ ≤ (T H ⊤).map φ.mapMatrix := cubic_splitting_bound fun ν u _ _ => by
  obtain ⟨a, ha⟩ := s u
  obtain ⟨v, rfl⟩ := isUnit_of_map_unit φ a (ha ▸ u.isUnit)
  exact ⟨_, unit_image_mem ν (u := v) trivial trivial, (map_end_pow_apply φ ν v).trans (congrArg _ (Units.ext ha))⟩
theorem exists_subring_matrix_lift [IsLocalHom φ] : G H Λ ⊤ ≤ (G H Λ ⊤).map φ.mapMatrix :=
  sup_le ((le_map_matrix_of_local_hom φ s).trans (Submonoid.monotone_map mem_group_of_mem_torus)) ((unipotent_le_map φ h2 s).trans (Submonoid.monotone_map period_subspace_le_growth))
end
theorem Std.refine (σ : Std H) (ν) : ∃ ρ, (∀ a, H.wt a ≠ 0 → H.wt a ⬝ᵥ ρ ≠ 0) ∧ (∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ ν) ∧
    ∀ a, 0 < H.wt a ⬝ᵥ -ρ → 0 ≤ H.wt a ⬝ᵥ -ν := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun a => |H.wt a ⬝ᵥ 1|
  have k : ∀ a, (H.wt a ⬝ᵥ ν < 0 → H.wt a ⬝ᵥ ((M + 1) • ν + 1) < 0) ∧ (0 < H.wt a ⬝ᵥ ν → 0 < H.wt a ⬝ᵥ ((M + 1) • ν + 1)) := fun a => by
    have := abs_le.1 (hM a)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact ⟨fun _ => by nlinarith, fun _ => by nlinarith⟩
  refine ⟨(M + 1) • ν + 1, fun a b c => ?_, fun a b => by have := k a; omega, fun a => by
    have := k a; rw [dotProduct_neg, dotProduct_neg]; omega⟩
  have z : H.wt a ⬝ᵥ ν = 0 := by have := k a; omega
  rw [dotProduct_add, dotProduct_smul, z, smul_zero, zero_add] at c
  exact binary_lie_comparison_property.bounded_product_of_standard (Λ := ⊤) σ a b trivial c
section
variable (γ : PairedRepresentationBounds H R) (z : ∀ v ∈ Λ', v ∈ Λ ∧ v ⬝ᵥ μ = 0)
include γ z
theorem PairedRepresentationBounds.isi_100 (h : g ∈ G H Λ' ⊤) (h' : g' ∈ G H Λ' ⊤) (e : g * g' = 1) (hu : u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ) : g * u * g' ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ := by
  have k : ∀ v ∈ Λ', ∀ w ∈ arithmetic_function_family_of_intertwining Λ μ 0, v + w ∈ arithmetic_function_family_of_intertwining Λ μ 0 := fun v a w b =>
    ⟨add_mem (z v a).1 b.1, by rw [add_dotProduct, (z v a).2, zero_add]; exact b.2⟩
  refine γ.padic_subfield_iff_matrix_identities.2 ⟨((γ.generated_le_weight_submonoid h).1.mul (γ.padic_subfield_iff_matrix_identities.1 hu).1).mul (γ.generated_le_weight_submonoid h').1, ?_⟩
  rw [← e, ← sub_mul, ← mul_sub_one]
  exact mul_mem_homogeneous_circuit (mul_mem_homogeneous_circuit (γ.generated_le_weight_submonoid h).2 (γ.padic_subfield_iff_matrix_identities.1 hu).2 k) (γ.generated_le_weight_submonoid h').2 fun v a w b => add_comm w v ▸ k w b v a
def PairedRepresentationBounds.theta_conjugation_relation : Submonoid (transform_compatible n R) where
  carrier := {g | ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ, ∃ m ∈ G H Λ' ⊤, g = u * m}
  one_mem' := ⟨1, one_mem _, 1, one_mem _, (one_mul _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨u, a, m, b, rfl⟩ ⟨v, c, t, d, rfl⟩
    obtain ⟨m', m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := γ.exists_right_inverse_mem b
    exact ⟨_, mul_mem a (γ.isi_100 z b m1 dot_product_singleton_words c), _, mul_mem b d, by simp only [mul_assoc, ← mul_assoc m', ad_cube_apply_eq_ad_apply, one_mul]⟩
theorem PairedRepresentationBounds.exists_group_unit_factorization (h : g ∈ γ.theta_conjugation_relation z) : ∃ m ∈ G H Λ' ⊤, ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ, g = m * u := by
  obtain ⟨u, a, m, b, rfl⟩ := h
  obtain ⟨m', m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := γ.exists_right_inverse_mem b
  exact ⟨m, b, _, γ.isi_100 z m1 b ad_cube_apply_eq_ad_apply a, by rw [← mul_assoc, ← mul_assoc, dot_product_singleton_words, one_mul]⟩
theorem PairedRepresentationBounds.mem_theta_of_mem_group (h : g ∈ G H Λ' ⊤) : g ∈ γ.theta_conjugation_relation z := ⟨1, one_mem _, g, h, (one_mul _).symm⟩
theorem PairedRepresentationBounds.weight_subgroup_le_theta (z' : ∀ v ∈ Λ, v ⬝ᵥ μ = 0 → v ∈ Λ') (r : ∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ μ) : bounded_lattice_pairs_of_mem H Λ ⊤ ρ ≤ γ.theta_conjugation_relation z :=
  root_submonoid_le fun i a b _ _ => (r i b.2).eq_or_lt.elim (fun e => γ.mem_theta_of_mem_group z (root_element_mem_1 a (z' _ b.1 e.symm) trivial))
    fun e => ⟨_, binary_lie_comparison_property.coordinate_mem_padic_subfield b.1 e trivial, 1, one_mem _, (mul_one _).symm⟩
end

variable (γ : SeparatedWeightHypotheses H R) (δ : SeparatedWeightBounds H R)
include γ δ
theorem SeparatedWeightHypotheses.one_le_valuation_of_integral_ratios {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (r : ∀ a, H.wt a ≠ 0 → H.wt a ⬝ᵥ ρ ≠ 0)
    (hm : SurjectiveParabolicLieEndomorphism H.L g) (e : g * g' = 1) (hs : g ∈ HomogeneousMonomialCircuit H R Λ) (hs' : g' ∈ HomogeneousMonomialCircuit H R Λ) (h1 : φ.mapMatrix g = 1) :
    ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ (-ρ), ∃ t ∈ T H ⊤, ∃ u' ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ, g = u * t * u' :=
  let ⟨u, a, u', b, m, c, d, f⟩ := γ.symplectic_phase_eq φ r hm e hs hs' h1
  ⟨u, a, m, δ.tor c.2 c.1.exists_right_inv.choose_spec f fun _ => trivial, u', b, d⟩
theorem SeparatedWeightHypotheses.lift {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (s : Function.Surjective φ)
    (hm : SurjectiveParabolicLieEndomorphism H.L g) (e : g * g' = 1) (hs : g ∈ HomogeneousMonomialCircuit H R Λ) (hs' : g' ∈ HomogeneousMonomialCircuit H R Λ) (h1 : φ.mapMatrix g ∈ G H Λ ⊤) : g ∈ G H Λ ⊤ := by
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_subring_matrix_lift φ γ.two s h1
  obtain ⟨k', ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison⟩ := γ.exists_right_inverse_mem shifted_commutator_sandwich_eq_zero
  obtain ⟨u, a, t, b, u', c, d⟩ := γ.one_le_valuation_of_integral_ratios δ φ (fun a b => binary_lie_comparison_property.bounded_product_of_standard (Λ := ⊤) γ.exists_uniformization_lattice a b trivial) (hm.mul (γ.generated_le_weight_submonoid ad_mul_vec_eq_inclusion_mul_ad_mul_projection).1) (binary_lie_comparison_property.mul_reverse_mul_eq_one e connected_invariant_open_comparison)
    (mul_mem_homogeneous_circuit hs (γ.generated_le_weight_submonoid ad_mul_vec_eq_inclusion_mul_ad_mul_projection).2 (binary_lie_comparison_property.presentation_add_mem Λ)) (mul_mem_homogeneous_circuit (γ.generated_le_weight_submonoid shifted_commutator_sandwich_eq_zero).2 hs' (binary_lie_comparison_property.presentation_add_mem Λ)) (by rw [map_mul, ← mul_106, ← map_mul, scaled_product_le_scaled_sq, map_one])
  rw [← mul_one g, ← connected_invariant_open_comparison, ← mul_assoc, d]
  exact mul_mem (mul_mem (mul_mem (mem_group_of_mem_valued_subfield a) (mem_group_of_mem_torus b)) (mem_group_of_mem_valued_subfield c)) shifted_commutator_sandwich_eq_zero
theorem SeparatedWeightHypotheses.scaled_neighborhood_bound_le_half {w} (hg : g ∈ G H Λ ⊤) (h : Mat_100 H w g) (hw : zpow_mul_mem_padic_int_iff w ∈ wronskian_linear_combination_eventually H Λ') : g ∈ G H Λ' ⊤ := by
  obtain ⟨s, s1, w', s2, mul_vec_eq_zero_of_det_ne_zero⟩ := γ.exists_adjoint_lift hw
  obtain rfl : w' = w := AddEquiv.ext (LinearMap.congr_fun mul_vec_eq_zero_of_det_ne_zero)
  obtain ⟨t, ht, rfl⟩ := δ.exists_factor_cyclic_quotient (γ.map (Subring.topEquiv (R := R)).symm.toRingHom).two (filtration_antitone le_top hg) (filtration_antitone le_top s1) h s2
  exact mul_mem s1 (mem_group_of_mem_torus ht)
theorem SeparatedWeightHypotheses.root_coroot_comap_bound [IsLocalRing R] (hg : g ∈ G H Λ ⊤) (hl : IsUnit (lead H ν g)) :
    ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ (-ν), ∃ u' ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν, ∃ m ∈ G H (homogeneous_pullback_vanishing Λ ν) ⊤, g = u * m * u' := by
  obtain ⟨ρ, r1, r2, add_le_mul_add_div⟩ := γ.exists_uniformization_lattice.refine ν
  have r : BoundedProductRing H Λ ρ := fun a b _ => r1 a b
  let φ := IsLocalRing.residue R
  have sj : Function.Surjective φ := IsLocalRing.residue_surjective
  have γ' := γ.map φ
  obtain ⟨u, u1, s, ⟨s1, w, s2, mul_vec_eq_zero_of_det_ne_zero⟩, v, v1, e⟩ := γ'.exists_double_coset_factorization r.exi_106 r (map_matrix_mem_top φ γ.two hg)
  have l := hl.map φ
  rw [lead_map, e, leading_coeff_mul (Or.inr (mem_opposite_coefficient_loci (γ'.unipotent_le_weight_submonoid (fun a _ b => r2 a b.2) v1).2).2),
    leading_coeff_mul (Or.inl (mem_opposite_coefficient_loci (γ'.unipotent_le_weight_submonoid (fun a _ b => add_le_mul_add_div a b.2) u1).2).1)] at l
  have d : ∀ v, AlgebraicCoordinateData H ρ Λ v → 0 ≤ v ⬝ᵥ ν := by rintro _ ⟨⟨a, rfl⟩, -, b⟩; exact r2 a b
  obtain ⟨s, determinant_product_equations_of_pos, rfl⟩ := exists_subring_matrix_lift φ γ.two sj (γ'.scaled_neighborhood_bound_le_half (δ.map φ) s1 s2 (γ.exists_uniformization_lattice.eventually_wronskian_vanishing r d mul_vec_eq_zero_of_det_ne_zero (by
    rintro _ ⟨⟨b, rfl⟩, -, f⟩
    exact by_contra fun t => (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left l)).ne_zero
      (det_eq_zero_of_column_eq_zero ⟨b, r2 b f⟩ fun a => s2 a b fun q => t (a.2.trans_eq (congrArg (· ⬝ᵥ ν) q))))))
  replace u1 := unipotent_le_map φ γ.two sj u1
  replace v1 := unipotent_le_map φ γ.two sj v1
  obtain ⟨u, u1, rfl⟩ := u1
  obtain ⟨v, v1, rfl⟩ := v1
  obtain ⟨u', mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := γ.exists_right_inverse_mem (mem_group_of_mem_valued_subfield u1)
  obtain ⟨t, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := γ.exists_right_inverse_mem (mul_mem (filtration_antitone inf_le_left determinant_product_equations_of_pos) (mem_group_of_mem_valued_subfield v1))
  have g1 := mul_mem (mul_mem mem_subfield_of_algebraic_sequence hg) t2
  obtain ⟨g', g2, lift_compatibility_of_intertwining, -⟩ := γ.exists_right_inverse_mem g1
  obtain ⟨a, a1, b, evr_100, c, c1, f⟩ := γ.one_le_valuation_of_integral_ratios δ φ r1 (γ.generated_le_weight_submonoid g1).1 lift_compatibility_of_intertwining (γ.generated_le_weight_submonoid g1).2 (γ.generated_le_weight_submonoid g2).2 (by
    rw [map_mul, map_mul, e]; simp only [← map_mul]; rw [mul_assoc u, ← mul_assoc u', u4, one_mul, matrix_submodule_bound_combined, map_one])
  have z : ∀ v ∈ homogeneous_pullback_vanishing Λ ν, v ∈ Λ ∧ v ⬝ᵥ ν = 0 := fun _ a => a
  have z' : ∀ v ∈ homogeneous_pullback_vanishing Λ ν, v ∈ Λ ∧ v ⬝ᵥ -ν = 0 := fun v a => by simpa using z v a
  have p := γ.weight_subgroup_le_theta z (fun _ a b => ⟨a, b⟩) r2
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, m, m1, y2⟩ := γ.weight_subgroup_le_theta z' (fun _ a b => ⟨a, neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans b)⟩) add_le_mul_add_div (mul_mem u1 a1)
  obtain ⟨m', dot_product_singleton_words, y', h_le_4472, distinguished_value_2⟩ := γ.exists_group_unit_factorization z (mul_mem (mul_mem (γ.mem_theta_of_mem_group z (mul_mem m1 (mem_group_of_mem_torus evr_100))) (p c1)) (mul_mem (γ.mem_theta_of_mem_group z determinant_product_equations_of_pos) (p v1)))
  refine ⟨y, mixed_anticommutator_eq_scaled_delta, y', h_le_4472, m', dot_product_singleton_words, ?_⟩
  rw [mul_assoc, ← distinguished_value_2, ← mul_assoc, ← mul_assoc y, ← mul_assoc y, ← y2, mul_assoc u, mul_assoc u, ← f, mul_assoc, mul_assoc, integral_base_of_positive_level, mul_one,
    ← mul_assoc, triple_sub_one_mul_eq_zero, one_mul]
omit γ δ
theorem Std.exists_factorial_unit_threshold_of_std (σ : Std H) : ∃ c, 0 < c ∧ ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → SeparatedWeightHypotheses H R ∧ SeparatedWeightBounds H R :=
  let ⟨c, a, _, b⟩ := σ.exists_uniform_factorial_threshold; let ⟨d, e⟩ := binary_lie_comparison_property.auxiliary_family_mono σ
  ⟨c + d, by omega, fun c' f R _ u => ⟨b c' (by omega) R u, e c' (by omega) R u⟩⟩
theorem contains_special_linear : eventual_linear_change_height_criterion := fun n l H σ => by
  obtain ⟨c, c0, c1⟩ := σ.exists_factorial_unit_threshold_of_std
  refine ⟨c, c0, fun Λ R _ ok ν g h => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  exact ⟨⟨γ.exi_138 h.2 h.1.exists_right_inv.choose_spec (fun _ _ a => (a trivial).elim) fun _ _ a => (a trivial).elim,
    fun ⟨u, a, u', b, m, c, d, e⟩ => d ▸ γ.is_unit_lead_of_sign_blocks a b c.1 e⟩, fun _ => γ.root_coroot_comap_bound δ⟩

end finite_scale_index.growth_subalgebra
