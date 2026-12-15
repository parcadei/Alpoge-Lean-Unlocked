import P.ExistsBoundAfterMatrixMap_M37746
import P.ExistsUniformValuationBoundOfIsAlgebra_M88712
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
variable {ν ν' h_ge_6 μ ρ : Fin l → ℤ} {Λ Λ' : IntegralLieBracketBasis l} {g g' : transform_compatible n R}

section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem map_matrix_mem_unipotent (h2 : IsUnit (2 : R)) {Ψ} (h : g ∈ U H ⊤ Ψ) : φ.mapMatrix g ∈ U H ⊤ Ψ :=
  (root_submonoid_le fun i a b c _ => Submonoid.mem_comap.2 (map_matrix_generator φ h2 i c ▸ root_element_mem a b trivial) : _ ≤ (U H ⊤ Ψ).comap φ.mapMatrix) h
theorem map_matrix_mem_transform (h : g ∈ T H ⊤) : φ.mapMatrix g ∈ T H ⊤ :=
  (cubic_splitting_bound fun ν u _ _ => Submonoid.mem_comap.2 (map_end_pow_apply φ ν u ▸ unit_image_mem ν trivial trivial) : _ ≤ (T H ⊤).comap φ.mapMatrix) h
theorem map_coordinate_matrix_3 (h2 : IsUnit (2 : R)) (s) (a : complex_coordinate_condition n R) : φ.mapMatrix (F H s a) = F H s fun i => φ (a i) := by
  rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => map_matrix_generator _ h2 i _)
theorem SeparatedWeightHypotheses.mem_of_map_matrix_eq_one (γ : SeparatedWeightHypotheses H R) {M : Submonoid (transform_compatible n R)} (hx : ∀ i, H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ρ → ∀ a, φ a = 0 → x H i a ∈ M)
    (hg : g ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ) (h1 : φ.mapMatrix g = 1) : g ∈ M := by
  classical
  have nd := (Finset.univ.filter fun i => H.wt i ∈ arithmetic_function_family_of_intertwining Λ ρ 0).nodup_toList
  have hs : ∀ i, i ∈ (Finset.univ.filter fun i => H.wt i ∈ arithmetic_function_family_of_intertwining Λ ρ 0).toList ↔ H.wt i ∈ arithmetic_function_family_of_intertwining Λ ρ 0 := by simp
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ.addition_formula_derivatives (binary_lie_comparison_property.presentation_add_mem Λ) nd hs (γ.padic_subfield_iff_matrix_identities.1 hg)
  have := ((γ.map φ).addition_formula_derivatives (binary_lie_comparison_property.presentation_add_mem Λ) nd hs (one_mem _)).unique (y₁ := fun i => φ (a i)) (y₂ := 0)
    ⟨fun i b => by simp [a1 i b], h1.symm.trans (map_coordinate_matrix_3 φ γ.two _ a)⟩ ⟨fun _ _ => rfl, by simp [F, root_element_zero]⟩
  exact binary_lie_comparison_property.list_product_mem fun i b => hx i ((hs i).1 b).1 ((hs i).1 b).2 _ (congrFun this i)
end
theorem PairedRepresentationBounds.opposite_weight_eq_one (γ : PairedRepresentationBounds H R) (hg : g ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ) (h : g ∈ HomogeneousMonomialCircuit H R (PeriodGrowthBounds (-ρ))) : g = 1 :=
  sub_eq_zero.1 (eq_zero_of_disjoint_supports (γ.padic_subfield_iff_matrix_identities.1 hg).2 (sub_mem h (diagonal_mem_of_zero_mem (zero_mem (PeriodGrowthBounds (-ρ))) _)) fun v a b => by
    have : 0 ≤ v ⬝ᵥ -ρ := b
    have := a.2
    rw [dotProduct_neg] at *; omega)
theorem PairedRepresentationBounds.unipotent_torus_product_eq_one (γ : PairedRepresentationBounds H R) {u t v : transform_compatible n R} (hu : u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ (-ρ)) (ht : t ∈ T H ⊤) (wed_100 : v ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ) (e : u * t * v = 1) :
    u = 1 ∧ t = 1 ∧ v = 1 := by
  obtain ⟨v', v1, v2, -⟩ := γ.exists_right_inverse wed_100
  have e1 : u * t = v' := by rw [← mul_one (u * t), ← v2, ← mul_assoc, e, one_mul]
  obtain rfl := γ.opposite_weight_eq_one v1 (e1 ▸ mul_mem_homogeneous_circuit (γ.mem_homogeneous_monomial_circuit hu) (torus_le_weight_submonoid (PeriodGrowthBounds (-ρ)) ht).2 fun _ a _ b => add_mem a b)
  obtain ⟨t', t1, t2, -⟩ := exists_right_inverse_mem_1 ht
  obtain rfl := γ.opposite_weight_eq_one hu (left_inv_eq_right_inv e1 t2 ▸ (torus_le_weight_submonoid _ t1).2)
  exact ⟨rfl, by rwa [one_mul] at e1, by rwa [mul_one] at v2⟩
variable (H Λ) in
def RationalAndLocalMatrixData (ν ν' : Fin l → ℤ) : Prop := ∃ ω ∈ wronskian_linear_combination_eventually H Λ, ∀ v, ω v ⬝ᵥ ν' = v ⬝ᵥ ν
theorem RationalAndLocalMatrixData.symm (h : RationalAndLocalMatrixData H Λ ν ν') : RationalAndLocalMatrixData H Λ ν' ν :=
  let ⟨_, a, b⟩ := h; let ⟨ω, c, d, _⟩ := presentation_bound_wronskian a; ⟨ω, c, fun v => (b _).symm.trans (congrArg (· ⬝ᵥ ν') (LinearMap.congr_fun d v))⟩
theorem RationalAndLocalMatrixData.trans (h : RationalAndLocalMatrixData H Λ ν ν') (h' : RationalAndLocalMatrixData H Λ ν' h_ge_6) : RationalAndLocalMatrixData H Λ ν h_ge_6 :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, mul_mem c a, fun v => (d _).trans (b v)⟩
theorem mem_pow_of_le (h : Λ ≤ Λ') : wronskian_linear_combination_eventually H Λ ≤ wronskian_linear_combination_eventually H Λ' := Submonoid.closure_mono fun _ ⟨i, j, m, ν, c, s, e⟩ => ⟨i, j, m, ν, c, h s, e⟩
theorem exists_nondegenerate_fractional_functional (ω : period_endomorphism_algebra l) (ν) : ∃ ν', ∀ v, ω v ⬝ᵥ ν = v ⬝ᵥ ν' := ⟨fun k => ω (Pi.single k 1) ⬝ᵥ ν, fun v => by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_dotProduct, smul_eq_mul]⟩
theorem Std.prime_quotient_substitution_relations (σ : Std H) (Λ ρ ν) : ∃ ν', RationalAndLocalMatrixData H Λ ν' ν ∧ ∀ v, AlgebraicCoordinateData H ρ Λ v → 0 ≤ v ⬝ᵥ ν' :=
  let ⟨ω, a, b⟩ := σ.mem_comap_height_bound Λ ρ ν; let ⟨ν', c⟩ := exists_nondegenerate_fractional_functional ω ν; ⟨ν', ⟨ω, a, c⟩, fun v p => c v ▸ b v p⟩
theorem Std.weight_predicate_transfer (σ : Std H) (h : RationalAndLocalMatrixData H Λ ν ν') {p : ℤ → Prop} (e : ∀ i, p (H.wt i ⬝ᵥ ν')) (i) : p (H.wt i ⬝ᵥ ν) := by
  obtain ⟨ω, a, b⟩ := h
  obtain ⟨j, f⟩ := (σ.weight_range_and_lattice_congruence a).1 _ ⟨i, rfl⟩
  rw [← b, ← f]; exact e j
theorem Std.local_matrix_data_of_differences (σ : Std H) {μ μ'} (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1) (m' : ∀ i, H.wt i ⬝ᵥ μ' ≤ 1) (h : RationalAndLocalMatrixData H Λ (ν - μ) (ν - μ')) :
    RationalAndLocalMatrixData H (homogeneous_pullback_vanishing Λ ν) μ μ' := by
  obtain ⟨ρ, r1, r2, -⟩ := σ.refine ν
  have k : ∀ {μ}, (∀ i, H.wt i ⬝ᵥ μ ≤ 1) → ∃ η, RationalAndLocalMatrixData H (homogeneous_pullback_vanishing Λ ν) η μ ∧ RationalAndLocalMatrixData H Λ (ν - η) (ν - μ) ∧ ∀ v, AlgebraicCoordinateData H ρ Λ v → 0 ≤ v ⬝ᵥ (ν - η) := fun {μ} m => by
    obtain ⟨ω, a, b⟩ := σ.mem_comap_height_bound (homogeneous_pullback_vanishing Λ ν) ρ (-μ)
    obtain ⟨η, c⟩ := exists_nondegenerate_fractional_functional ω μ
    refine ⟨η, ⟨ω, a, c⟩, ⟨ω, mem_pow_of_le inf_le_left a, fun v => ?_⟩, ?_⟩
    · rw [dotProduct_sub, dotProduct_sub, c, sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (binary_lie_comparison_property.mem_orthogonal_top_iff.1 ((σ.weight_range_and_lattice_congruence a).2 v)).2)]
    rintro _ ⟨⟨i, rfl⟩, p, q⟩
    have := fun z => b _ ⟨⟨i, rfl⟩, binary_lie_comparison_property.mem_orthogonal_top_iff.2 ⟨p, z⟩, q⟩
    have := r2 i q
    have := σ.weight_predicate_transfer (p := (· ≤ 1)) ⟨ω, a, c⟩ m i
    simp only [dotProduct_neg, dotProduct_sub, c] at *
    omega
  obtain ⟨η, a1, a2, a3⟩ := k m
  obtain ⟨η', evr_100, blm_100, def_100⟩ := k m'
  obtain ⟨ω, c, d⟩ := a2.trans (h.trans blm_100.symm)
  obtain rfl := sub_right_injective (σ.invariant_pairing_unique (fun a b _ => r1 a b) a3 def_100 c d)
  exact a1.symm.trans evr_100
theorem SeparatedWeightHypotheses.exists_weight_intertwiner {A : Subring R} (γ : SeparatedWeightHypotheses H A) (h : RationalAndLocalMatrixData H Λ ν ν') : ∃ s ∈ G H Λ A, ∀ u, s * H.exists_uniform_valuation_bound_of_is_algebraic ν u = H.exists_uniform_valuation_bound_of_is_algebraic ν' u * s := by
  obtain ⟨ω, a, b⟩ := h
  obtain ⟨s, s1, w, s2, rfl⟩ := γ.exists_adjoint_lift a
  exact ⟨_, binary_lie_comparison_property.map_mem_generated_group γ.two s1, (rational_adjoint_span_map A.subtype s2).exists_uniform_valuation_bound_of_is_algebraic b⟩

variable (γ : SeparatedWeightHypotheses H R) (δ : SeparatedWeightBounds H R)
include γ δ
theorem SeparatedWeightHypotheses.local_bound_matrix_image {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] {M : Submonoid (transform_compatible n R)}
    (hx : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∀ a, φ a = 0 → x H i a ∈ M) (ht : ∀ t ∈ T H ⊤, φ.mapMatrix t = 1 → t ∈ M)
    (hg : g ∈ G H Λ ⊤) (h1 : φ.mapMatrix g = 1) : g ∈ M := by
  obtain ⟨g', g1, g2, -⟩ := γ.exists_right_inverse_mem hg
  obtain ⟨u, a, t, b, v, c, rfl⟩ := γ.one_le_valuation_of_integral_ratios δ φ (fun a b => binary_lie_comparison_property.bounded_product_of_standard (Λ := ⊤) γ.exists_uniformization_lattice a b trivial) (γ.generated_le_weight_submonoid hg).1 g2 (γ.generated_le_weight_submonoid hg).2 (γ.generated_le_weight_submonoid g1).2 h1
  obtain ⟨e1, e2, spe_100⟩ := (γ.map φ).unipotent_torus_product_eq_one (map_matrix_mem_unipotent φ γ.two a) (map_matrix_mem_transform φ b) (map_matrix_mem_unipotent φ γ.two c) (by rwa [← map_mul, ← map_mul])
  exact mul_mem (mul_mem (γ.mem_of_map_matrix_eq_one φ (fun i p q => hx i (binary_lie_comparison_property.weight_ne_zero_of_dot_ne_zero q.ne') p) a e1) (ht t b e2))
    (γ.mem_of_map_matrix_eq_one φ (fun i p q => hx i (binary_lie_comparison_property.weight_ne_zero_of_dot_ne_zero q.ne') p) c spe_100)
theorem SeparatedWeightHypotheses.compatible_submonoid_le_map {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (sj : Function.Surjective φ) :
    compatible_submonoid H R' Λ ≤ (compatible_submonoid H R Λ).map φ.mapMatrix := by
  rintro g ⟨a, w, b, c⟩
  obtain ⟨s, s1, w', s2, mul_vec_eq_zero_of_det_ne_zero⟩ := γ.exists_adjoint_lift c
  obtain rfl : w' = w := AddEquiv.ext (LinearMap.congr_fun mul_vec_eq_zero_of_det_ne_zero)
  obtain ⟨t, ht, rfl⟩ := (δ.map φ).exists_factor_cyclic_quotient ((γ.map φ).map (Subring.topEquiv (R := R')).symm.toRingHom).two a (map_matrix_mem_top φ γ.two s1) b (rational_adjoint_span_map φ s2)
  exact mul_mem ⟨s, ⟨s1, _, s2, c⟩, rfl⟩ (Submonoid.monotone_map top_subgroup_le_compatible_submonoid (le_map_matrix_of_local_hom φ sj ht))
theorem SeparatedWeightHypotheses.exists_residue_kernel_factorization [IsLocalRing R] (hμ : BoundedProductRing H Λ μ) (hν : BoundedProductRing H Λ ν) (hg : g ∈ G H Λ ⊤) : ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ, ∃ s ∈ compatible_submonoid H R Λ, ∃ y ∈ G H Λ ⊤,
    ∃ v ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν, (IsLocalRing.residue R).mapMatrix y = 1 ∧ g = u * s * y * v := by
  have sj := IsLocalRing.residue_surjective (R := R)
  obtain ⟨u, u1, s, s1, v, v1, e⟩ := (γ.map (IsLocalRing.residue R)).exists_double_coset_factorization hμ hν (map_matrix_mem_top (IsLocalRing.residue R) γ.two hg)
  replace u1 := unipotent_le_map _ γ.two sj u1
  replace v1 := unipotent_le_map _ γ.two sj v1
  replace s1 := γ.compatible_submonoid_le_map δ _ sj s1
  obtain ⟨u, u1, rfl⟩ := u1
  obtain ⟨v, v1, rfl⟩ := v1
  obtain ⟨s, s1, rfl⟩ := s1
  obtain ⟨t, t1, t2, matrix_submodule_bound_combined⟩ := γ.exists_right_inverse_mem (mul_mem (mem_group_of_mem_valued_subfield u1) s1.1)
  obtain ⟨v', v2, v3, le_mul_pow_succ_of_div_le⟩ := γ.exists_right_inverse_mem (mem_group_of_mem_valued_subfield v1)
  refine ⟨u, u1, s, s1, _, mul_mem (mul_mem t1 hg) v2, v, v1, ?_, by rw [mul_assoc, mul_assoc _ v', le_mul_pow_succ_of_div_le, mul_one, ← mul_assoc, t2, one_mul]⟩
  rw [map_mul, map_mul, e]; simp only [← map_mul]; rw [← mul_assoc, matrix_submodule_bound_combined, one_mul, v3, map_one]

end finite_scale_index.growth_subalgebra
