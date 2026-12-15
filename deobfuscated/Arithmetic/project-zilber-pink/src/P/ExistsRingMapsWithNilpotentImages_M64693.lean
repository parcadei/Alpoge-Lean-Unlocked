import P.ExistsUniformValuationBoundOfIsAlgebra_M66892
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra.ValuedPolynomialModules
open Matrix finite_scale_index.L binary_lie_comparison_property IsLocalRing
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open RankedValueSpace (IsTerm scaled_corrections_mem_valuation_subring)
variable {n l : ℕ} {H : WeightedLieBasis n l} {Λ Λ' : IntegralLieBracketBasis l} {ν μ ρ q : Fin l → ℤ}
section
variable {R : Type} [CommRing R] {A : Subring R} {M M' N N' : transform_compatible n R} {v : Rˣ}
def block_upper_half_plane_matrix (A : Subring R) : Subring (transform_compatible n R) := (A.subtype.mapMatrix : transform_compatible n A →+* transform_compatible n R).range
theorem mem_matrix_set_iff : M ∈ block_upper_half_plane_matrix A ↔ ∀ i j, M i j ∈ A :=
  ⟨fun ⟨M', e⟩ i j => e ▸ (M' i j).2, fun h => ⟨of fun i j => ⟨_, h i j⟩, rfl⟩⟩
theorem restriction_smul {a : R} (h : a ∈ A) (k : M ∈ block_upper_half_plane_matrix A) : a • M ∈ block_upper_half_plane_matrix A := mem_matrix_set_iff.2 fun i j => mul_mem h (mem_matrix_set_iff.1 k i j)
theorem mem_matrix_set_of_mem_group (γ : PolynomialMatrixConditions H A) (h : M ∈ G H Λ A) : M ∈ block_upper_half_plane_matrix A := mem_matrix_set_iff.2 (binary_lie_comparison_property.matrix_entry_mem_1 γ.d.two h)
variable (A v) in
def IterateGrowthBounds (M N : transform_compatible n R) : Prop := v⁻¹.1 • (M - N) ∈ block_upper_half_plane_matrix A
theorem IterateGrowthBounds.rfl : IterateGrowthBounds A v M M := by rw [IterateGrowthBounds, sub_self, smul_zero]; exact zero_mem _
theorem IterateGrowthBounds.mul (h : IterateGrowthBounds A v M N) (h' : IterateGrowthBounds A v M' N') (a : M' ∈ block_upper_half_plane_matrix A) (b : N ∈ block_upper_half_plane_matrix A) : IterateGrowthBounds A v (M * M') (N * N') := by
  convert add_mem (mul_mem h a) (mul_mem b h') using 1
  rw [IterateGrowthBounds, smul_mul_assoc, mul_smul_comm, ← smul_add, sub_mul, mul_sub, sub_add_sub_cancel]
theorem IterateGrowthBounds.res_100 (h : IterateGrowthBounds A v M N) (a : v.1 ∈ A) (b : N ∈ block_upper_half_plane_matrix A) : M ∈ block_upper_half_plane_matrix A := by
  simpa [smul_smul] using add_mem (restriction_smul a h) b
theorem IterateGrowthBounds.exists_alg_equiv_of_fixed_values (h : IterateGrowthBounds A v M N) {k k' : transform_compatible n R} (a : k ∈ block_upper_half_plane_matrix A) (b : k' ∈ block_upper_half_plane_matrix A) : IterateGrowthBounds A v (k * M * k') (k * N * k') := by
  convert mul_mem (mul_mem a h) b using 1
  rw [IterateGrowthBounds, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
theorem is_unit_at_iff_valuation_eq_one {e : Rˣ} (h : e ∈ A.toSubmonoid.units) {x : R} : x * e ∈ A ↔ x ∈ A :=
  ⟨fun k => Units.mul_inv_cancel_right x e ▸ mul_mem k h.2, fun k => mul_mem k h.1⟩
theorem root_element_factorization (γ : PolynomialMatrixConditions H A) {i j} (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) (e : H.wt i + H.wt j = 0) : ∃ c ∈ A, ∀ a : Rˣ,
    ∃ s ∈ iterated_twisted_derivation H Λ ⊤, x H i a.1 = x H j (c * a⁻¹.1) * s * x H j (c * a⁻¹.1) := by
  have δ := (γ.map A.subtype).d.toPairedRepresentationBounds
  have hj := opposite_weight_ne_zero e hi
  obtain ⟨m, ν, c, hm⟩ := γ.d.homogeneous_triple_comparison j i hj ((add_comm _ _).trans e)
  obtain ⟨p, hp, up⟩ := mat_110 γ.d.toPairedRepresentationBounds hm
  obtain ⟨r, r1, r2⟩ := exists_mul_eq_one_of_is_unit up
  replace hp := congrArg A.subtype hp
  rw [map_mul, map_ofNat, map_intCast] at hp
  refine ⟨r, r1, fun a => ⟨_, ⟨root_sandwich_mem_group c (adjoint_mem_marked_fiber e h) (-(r * a⁻¹.1)) a.1, _, rational_adjoint_span_triple δ c hp (by
    rw [mul_neg, ← mul_assoc, show A.subtype p * r = 1 from r2, one_mul, neg_mul, a.inv_mul]), _, cusp_norm_mem_wronskian c (adjoint_mem_marked_fiber e h),
      fun _ => _root_.rfl⟩, ?_⟩⟩
  rw [mul_assoc, mul_assoc, mul_eq_one_comm.1 (root_element_mul_neg δ hj _), mul_one, ← mul_assoc, root_element_mul_neg δ hj, one_mul]
end
variable {p ε : ℕ} {K F : Type} [Field K] [Field F]
section
variable {O : ValuationSubring F} {v : Fˣ} {g : transform_compatible n F}
instance : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
theorem correction_integrality_iff_growth : scaled_corrections_mem_valuation_subring O v g ↔ IterateGrowthBounds O.toSubring v g 1 := by
  simp only [scaled_corrections_mem_valuation_subring, IterateGrowthBounds, mem_matrix_set_iff, div_eq_inv_mul, Units.val_inv_eq_inv_val]
  rfl
theorem submodule_bound_of_compatible_valuations (d : is_valuation_uniformizer O v) (a : O) : a ∈ maximalIdeal O ↔ v⁻¹.1 * a.1 ∈ O := by
  obtain ⟨-, h, e⟩ := d
  rw [e, Ideal.mem_span_singleton]
  exact ⟨fun ⟨b, f⟩ => f ▸ (v.inv_mul_cancel_left b.1).symm ▸ b.2, fun k => ⟨⟨_, k⟩, Subtype.ext (v.mul_inv_cancel_left _).symm⟩⟩
theorem reduction_eq_one_iff (d : is_valuation_uniformizer O v) {M : transform_compatible n O.toSubring} :
    (residue O.toSubring).mapMatrix M = 1 ↔ IterateGrowthBounds O.toSubring v (O.toSubring.subtype.mapMatrix M) 1 := by
  rw [IterateGrowthBounds, ← map_one (residue O.toSubring).mapMatrix, ← map_one O.toSubring.subtype.mapMatrix, ← sub_eq_zero, ← map_sub,
    ← map_sub, mem_matrix_set_iff, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (residue_eq_zero_iff _).trans (submodule_bound_of_compatible_valuations d _)
theorem exists_bounded_triangular_factorization (γ : PolynomialMatrixConditions H O.toSubring) (d : is_valuation_uniformizer O v) (h : g ∈ G H Λ ⊤) (c : IterateGrowthBounds O.toSubring v g 1) :
    ∃ a ∈ bounded_lattice_pairs_of_mem H Λ ⊤ (-1), ∃ t ∈ T H O.toSubring, ∃ a' ∈ bounded_lattice_pairs_of_mem H Λ ⊤ 1, g = a * t * a' ∧ IterateGrowthBounds O.toSubring v a 1 ∧
      IterateGrowthBounds O.toSubring v a' 1 := by
  obtain ⟨M, m, rfl⟩ := binary_lie_comparison_property.exists_subring_matrix_lift γ.d.two (γ.d.int h (mem_matrix_set_iff.1 (c.res_100 (valuation_ideal_data_of_condition d).mem (one_mem _))))
  obtain ⟨M', m', e⟩ := exists_right_inverse_mem γ.d.toPairedRepresentationBounds m
  rw [← reduction_eq_one_iff d] at c
  obtain ⟨a, a1, t, t1, a', a2, rfl⟩ := γ.x.one_le_valuation_of_integral_ratios γ.d (residue _) (fun a b => bounded_product_of_standard (Λ := ⊤) γ.d.exists_uniformization_lattice a b trivial)
    (parabolic_lie_automorphism_of_mem γ.d.toPairedRepresentationBounds m) e (mem_homogeneous_monomial_circuit_1 m) (mem_homogeneous_monomial_circuit_1 m') c
  rw [map_mul, map_mul] at c ⊢
  obtain ⟨f, -, f'⟩ := lift_unique_of_jacobian (γ.map (residue _)).d (one_mem _) assemble_one_eq_one (by rw [one_mul, mul_one, projection_idempotent]) (one_mem _)
    (map_mem_unipotent_top _ γ.d.two a1) (map_mem_transform_group _ (fun _ _ => trivial) t1) (map_mem_unipotent_top _ γ.d.two a2) (by rw [one_mul, one_mul]; exact c.symm)
  exact ⟨_, map_mem_unipotent_top _ γ.d.two a1, _, map_mem_transform_group _ (fun a _ => a.2) t1, _, map_mem_unipotent_top _ γ.d.two a2, rfl, (reduction_eq_one_iff d).1 f.symm, (reduction_eq_one_iff d).1 f'.symm⟩
end
variable (E : IsTerm p ε K F) {a : K} {r : ℤ} {g g' : transform_compatible n K}
def valuation_eval_hom_1 : E.W.toSubring →+* E.O.toSubring := (E.ι.comp E.W.toSubring.subtype).codRestrict _ fun a => (E.int a).2 a.2
include E in
theorem paired_compatibility_data : (0 : ℤ) < ε := Int.natCast_pos.2 E.valuation_of_independent_coordinates.2.2.2.2.2
theorem valuation_aeval_le_height_pow : Units.map E.ι E.ϖ = E.v ^ (ε : ℤ) := Units.ext (by
  rw [zpow_natCast, Units.val_pow_eq_pow_val, E.valuation_of_independent_coordinates.2.2.2.1, ← map_natCast E.ι, ← E.valuation_of_independent_coordinates.2.2.1]; rfl)
theorem map_uniformizer_zpow (s : ℤ) : E.ι (E.ϖ ^ s).1 = (E.v ^ (ε * s)).1 := by
  rw [_root_.zpow_mul, ← valuation_aeval_le_height_pow, ← map_zpow]; rfl
theorem map_cocharacter_uniformizer (q) : (H.exists_uniform_valuation_bound_of_is_algebraic q E.ϖ).map E.ι = H.exists_uniform_valuation_bound_of_is_algebraic ((ε : ℤ) • q) E.v := (map_end_pow_apply E.ι q _).trans (by rw [valuation_aeval_le_height_pow, span_power_bound_scales])
theorem val (h : a ≠ 0) : ∃ s : ℤ, (a ∈ E.W ↔ 0 ≤ s) ∧ ∀ r : ℤ, E.ι a * (E.v ^ r).1 ∈ E.O ↔ 0 ≤ ε * s + r := by
  obtain ⟨s, e, b, f⟩ := (valuation_ideal_data_of_condition E.valuation_of_independent_coordinates.1).fac (Units.mk0 a h)
  obtain rfl : a = (E.ϖ ^ s).1 * e := congrArg Units.val f
  refine ⟨s, (is_unit_at_iff_valuation_eq_one b).trans ((valuation_ideal_data_of_condition E.valuation_of_independent_coordinates.1).pow s), fun r => ?_⟩
  rw [map_mul, mul_right_comm, map_uniformizer_zpow, ← Units.val_mul, ← _root_.zpow_add]
  refine Iff.trans ⟨fun k => ?_, fun k => mul_mem k ((E.int e.1).2 b.1)⟩ ((valuation_ideal_data_of_condition E.valuation_of_independent_coordinates.2.1).pow _)
  have := mul_mem k ((E.int e⁻¹.1).2 b.2)
  rwa [mul_assoc, ← map_mul, e.mul_inv, map_one, mul_one] at this
theorem mem_of_scaled_integral (h : E.ι a * (E.v ^ r).1 ∈ E.O) (k : r < ε) : a ∈ E.W := (eq_or_ne a 0).elim (· ▸ zero_mem _) fun z =>
  let ⟨_, b, c⟩ := val E z; b.2 (by_contra fun f => by nlinarith [(c r).1 h, paired_compatibility_data E])
theorem mem_of_ramification_not_dvd (h : E.ι a * (E.v ^ r).1 ∈ E.O) (k : ¬(ε : ℤ) ∣ r) : E.ι a * (E.v ^ (r - 1)).1 ∈ E.O := by
  obtain rfl | z := eq_or_ne a 0
  · simp
  obtain ⟨s, -, c⟩ := val E z
  have : ε * s + r ≠ 0 := fun f => k ⟨-s, by linarith⟩
  exact (c _).2 (by have := (c r).1 h; omega)
theorem mapped_block_mem_iff : g.map E.ι ∈ block_upper_half_plane_matrix E.O.toSubring ↔ g ∈ block_upper_half_plane_matrix E.W.toSubring := by
  rw [mem_matrix_set_iff, mem_matrix_set_iff]
  exact forall₂_congr fun i j => E.int _
variable (H ν) in
def exists_ring_maps_with_nilpotent_images : transform_compatible n K →* transform_compatible n F where
  toFun g := H.exists_uniform_valuation_bound_of_is_algebraic (-ν) E.v * g.map E.ι * H.exists_uniform_valuation_bound_of_is_algebraic ν E.v
  map_one' := by rw [Matrix.map_one _ E.ι.map_zero E.ι.map_one, mul_one, weight_neg_mul_weight]
  map_mul' a b := by simp only [Matrix.map_mul, mul_assoc, ← mul_assoc (H.exists_uniform_valuation_bound_of_is_algebraic ν E.v), rpow_two_div_eq, one_mul]
theorem multilinear_map_list_sum : exists_ring_maps_with_nilpotent_images H ν E g = H.exists_uniform_valuation_bound_of_is_algebraic (-ν) E.v * g.map E.ι * H.exists_uniform_valuation_bound_of_is_algebraic ν E.v := rfl
theorem weighted_conjugation_apply (i j) : exists_ring_maps_with_nilpotent_images H ν E g i j = E.ι (g i j) * (E.v ^ (H.wt i ⬝ᵥ -ν + H.wt j ⬝ᵥ ν)).1 := diagonal_mul_mul_diagonal_apply _ _ _ i j
variable (γ : PolynomialMatrixConditions H E.W.toSubring)
include γ
theorem preserves_sum_symplectic_forms : PolynomialMatrixConditions H K := γ.map E.W.toSubring.subtype
theorem valuation_matrix_structure : PolynomialMatrixConditions H E.O.toSubring := γ.map (valuation_eval_hom_1 E)
theorem pol_113 : PolynomialMatrixConditions H F := (preserves_sum_symplectic_forms E γ).map E.ι
theorem map_mem_matrix_group (h : g ∈ G H Λ ⊤) : g.map E.ι ∈ G H Λ ⊤ := map_mem_of_maps_to_subring _ (preserves_sum_symplectic_forms E γ).d.two (fun _ _ => trivial) h
theorem map_mem_valuation_group (h : g ∈ G H Λ E.W.toSubring) : g.map E.ι ∈ G H Λ E.O.toSubring := map_mem_of_maps_to_subring _ (preserves_sum_symplectic_forms E γ).d.two (fun a => (E.int a).2) h
theorem refinement_mem_group (h : g ∈ G H Λ ⊤) : exists_ring_maps_with_nilpotent_images H ν E g ∈ G H Λ ⊤ :=
  mul_mem (mul_mem (binary_lie_comparison_property.mem_group_of_mem_torus (unit_parameter_mem_top _ _)) (map_mem_matrix_group E γ h)) (binary_lie_comparison_property.mem_group_of_mem_torus (unit_parameter_mem_top _ _))
theorem refinement_mem_unipotent {Ψ} (h : g ∈ U H ⊤ Ψ) : exists_ring_maps_with_nilpotent_images H ν E g ∈ U H ⊤ Ψ := conjugate_mem_unipotent (map_mem_unipotent_top _ (preserves_sum_symplectic_forms E γ).d.two h)
theorem refinement_root_element (i) : exists_ring_maps_with_nilpotent_images H ν E (x H i a) = x H i (E.ι a * (E.v ^ (H.wt i ⬝ᵥ -ν)).1) := by
  rw [multilinear_map_list_sum, show (x H i a).map E.ι = _ from map_matrix_generator E.ι (preserves_sum_symplectic_forms E γ).d.two i a, torus_root_commutation, mul_assoc, weight_neg_mul_weight, mul_one, mul_comm]
variable (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ ε)
include hν
theorem plane_curve_parametrization_sum (h : g ∈ G H Λ ⊤) (c : IterateGrowthBounds E.O.toSubring E.v (exists_ring_maps_with_nilpotent_images H ν E g) 1) : g ∈ G H Λ E.W.toSubring := by
  have r : BoundedProductRing H Λ 1 := bounded_product_of_standard γ.d.exists_uniformization_lattice
  obtain ⟨a, a1, t, t1, a', a2, e, c1, c2⟩ := exists_bounded_triangular_factorization (valuation_matrix_structure E γ) E.valuation_of_independent_coordinates.2.1 (refinement_mem_group E γ h) c
  refine γ.d.int h (mem_matrix_set_iff (A := E.W.toSubring).1 ?_)
  obtain ⟨u, b, s, ⟨s1, w, s2, -⟩, u', b', rfl⟩ := (preserves_sum_symplectic_forms E γ).d.exists_three_factor_decomposition r.exi_106 r h
  rw [map_mul, map_mul] at e
  obtain ⟨rfl, f, rfl⟩ := lift_unique_of_jacobian (pol_113 E γ).d (refinement_mem_unipotent E γ b) (parabolic_lie_automorphism_of_mem (pol_113 E γ).d.toPairedRepresentationBounds (refinement_mem_group E γ s1)) (by
    have := Mat_100.operator_relations_of_anticommutation (w := w) (g := exists_ring_maps_with_nilpotent_images H ν E s) (fun i j f => by rw [weighted_conjugation_apply, s2 i j f, map_zero, zero_mul]) 0
    rwa [map_zero] at this) (refinement_mem_unipotent E γ b') a1 (mem_top_of_mem t1) a2 e
  have k : ∀ {ρ u}, u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ρ → IterateGrowthBounds E.O.toSubring E.v (exists_ring_maps_with_nilpotent_images H ν E u) 1 → u ∈ block_upper_half_plane_matrix E.W.toSubring := fun b c =>
    mem_matrix_set_iff.2 (γ.d.entries_mem_of_zero_weight b fun i j z => by
      obtain rfl | d := eq_or_ne i j
      · exact (diagonal_entry_eq_one (preserves_sum_symplectic_forms E γ).d.toPairedRepresentationBounds b i).symm ▸ one_mem _
      have := mem_matrix_set_iff.1 c i j
      rw [Matrix.smul_apply, Matrix.sub_apply, one_apply_ne d, sub_zero, weighted_conjugation_apply, smul_eq_mul, mul_comm, mul_assoc,
        ← Units.val_mul, ← _root_.zpow_sub_one] at this
      exact mem_of_scaled_integral E this (by rw [z, zero_dotProduct, dotProduct_neg]; have := abs_le.1 (hν i); omega))
  refine mul_mem (mul_mem (k b c1) ((mapped_block_mem_iff E).1 ?_)) (k b' c2)
  rw [show s.map E.ι = t by
    rw [← mul_one t, ← rpow_two_div_eq ν E.v, ← mul_assoc, torus_mul_comm (mem_top_of_mem t1) (unit_parameter_mem_top _ _), ← f, multilinear_map_list_sum]
    simp only [mul_assoc, rpow_two_div_eq, mul_one]
    rw [← mul_assoc, rpow_two_div_eq, one_mul]]
  exact mem_matrix_set_of_mem_group (valuation_matrix_structure E γ) (binary_lie_comparison_property.mem_group_of_mem_torus (Λ := Λ) t1)
theorem exists_bounded_integral_realization (L : ∀ v, v ∈ Λ' ↔ v ∈ Λ ∧ (ε : ℤ) ∣ v ⬝ᵥ ν) (h : PrimeAdicLiftingHypotheses H Λ E.W.toSubring E.ϖ g 0)
    (c : exists_ring_maps_with_nilpotent_images H ν E g ∈ block_upper_half_plane_matrix E.O.toSubring) : ∃ k ∈ G H Λ' E.W.toSubring, IterateGrowthBounds E.O.toSubring E.v (exists_ring_maps_with_nilpotent_images H ν E g) (k.map E.ι) := by
  have σ := γ.d.exists_uniformization_lattice
  have h_loc_13039 := (preserves_sum_symplectic_forms E γ).d.toPairedRepresentationBounds
  have h_loc_14258 := (pol_113 E γ).d.toPairedRepresentationBounds
  have φ := valuation_ideal_data_of_condition E.valuation_of_independent_coordinates.2.1
  have ci : ∀ {k}, k ∈ G H Λ' E.W.toSubring → k.map E.ι ∈ block_upper_half_plane_matrix E.O.toSubring := fun a => (mapped_block_mem_iff E).2 (mem_matrix_set_of_mem_group γ a)
  let J : Submonoid (transform_compatible n K) :=
    { carrier := {g | ∃ k ∈ G H Λ' E.W.toSubring, IterateGrowthBounds E.O.toSubring E.v (exists_ring_maps_with_nilpotent_images H ν E g) (k.map E.ι)}
      one_mem' := ⟨1, one_mem _, by rw [map_one, Matrix.map_one _ E.ι.map_zero E.ι.map_one]; exact .rfl⟩
      mul_mem' := fun ⟨k, a, b⟩ ⟨k', a', b'⟩ => ⟨_, mul_mem a a', by
        rw [map_mul, Matrix.map_mul]
        exact b.mul b' (b'.res_100 φ.mem (ci a')) (ci a)⟩ }
  have h_le_8477 : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → E.ι a * (E.v ^ (H.wt i ⬝ᵥ -ν)).1 ∈ E.O → x H i a ∈ J := fun i a i0 ist_101 b => by
    by_cases d : (ε : ℤ) ∣ H.wt i ⬝ᵥ -ν
    · obtain ⟨s, e⟩ := id d
      rw [e, ← map_uniformizer_zpow, ← map_mul] at b
      refine ⟨_, binary_lie_comparison_property.root_element_mem_1 i0 ((L _).2 ⟨ist_101, by rwa [dotProduct_neg, dvd_neg] at d⟩) ((E.int _).1 b), ?_⟩
      rw [refinement_root_element E γ, e, ← map_uniformizer_zpow, ← map_mul, ← map_matrix_generator E.ι h_loc_13039.two]
      exact .rfl
    refine ⟨1, one_mem _, ?_⟩
    rw [refinement_root_element E γ, Matrix.map_one _ E.ι.map_zero E.ι.map_one]
    refine map_matrix_generator E.O.toSubring.subtype (valuation_matrix_structure E γ).d.two i ⟨_, b⟩ ▸ (reduction_eq_one_iff E.valuation_of_independent_coordinates.2.1).1 ?_
    rw [map_matrix_generator _ (valuation_matrix_structure E γ).d.two, (residue_eq_zero_iff (R := E.O.toSubring) _).2 ((submodule_bound_of_compatible_valuations E.valuation_of_independent_coordinates.2.1 _).2 (by
      have := mem_of_ramification_not_dvd E b d
      rwa [_root_.zpow_sub_one, Units.val_mul, ← mul_assoc, mul_comm] at this)), root_element_zero]
  obtain ⟨u, u1, _, ⟨s, s0, j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, rfl⟩, rfl⟩ := exists_ring_model_of_galois_rat_func h_loc_13039 σ (Z := {z | ∃ s ∈ iterated_twisted_derivation H Λ ⊤, ∃ j ∈ J, j ∈ U H ⊤ Λ ∧ z = s * j}) (by
    rintro i j hi shifted_commutator_sandwich_eq_zero e a _ ⟨s, ⟨s1, w, s2⟩, y, mixed_anticommutator_eq_scaled_delta, y2, rfl⟩
    obtain ⟨i', c, e1, p1, p2, projection_eq_of_bracket_eq_zero⟩ := s2.1.pass h_loc_13039 s1 hi shifted_commutator_sandwich_eq_zero
    obtain ⟨j', -, e2, bracket_quadratic_form_le, definable_formula_exists_arrays, -⟩ := s2.1.pass h_loc_13039 s1 (opposite_weight_ne_zero e hi) (adjoint_mem_marked_fiber e shifted_commutator_sandwich_eq_zero)
    have e' : H.wt i' + H.wt j' = 0 := by rw [e1, e2, ← map_add, e, map_zero]
    rw [← mul_assoc, projection_eq_of_bracket_eq_zero]
    generalize c * a = a
    by_cases f : E.ι a * (E.v ^ (H.wt i' ⬝ᵥ -ν)).1 ∈ E.O
    · exact ⟨0, _, ⟨s, ⟨s1, w, s2⟩, _, mul_mem (h_le_8477 _ _ p1 p2 f) mixed_anticommutator_eq_scaled_delta, mul_mem (binary_lie_comparison_property.root_element_mem p1 p2 trivial) y2, rfl⟩, by
        rw [root_element_zero, one_mul, mul_assoc]⟩
    obtain ⟨a, rfl⟩ : IsUnit a := isUnit_iff_ne_zero.2 fun z => f (by simp [z])
    obtain ⟨c, c1, c2⟩ := root_element_factorization γ p1 p2 e'
    obtain ⟨s', r1, r2⟩ := c2 a
    refine ⟨s j j' * (c * a⁻¹.1), _, ⟨_, iterated_twisted_derivation.mul ⟨s1, w, s2⟩ r1, _, mul_mem (h_le_8477 j' (c * a⁻¹.1) bracket_quadratic_form_le definable_formula_exists_arrays ?_) mixed_anticommutator_eq_scaled_delta,
      mul_mem (binary_lie_comparison_property.root_element_mem bracket_quadratic_form_le definable_formula_exists_arrays trivial) y2, rfl⟩, ?_⟩
    · rw [map_mul, mul_assoc, weight_dot_eq_neg_of_add_eq_zero e', _root_.zpow_neg, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_inv₀,
        ← mul_inv]
      exact mul_mem ((E.int c).2 c1) ((E.O.mem_or_inv_mem _).resolve_left f)
    · rw [r2]
      simp only [← mul_assoc, s2.1.conj (parabolic_lie_automorphism_of_mem h_loc_13039 s1) bracket_quadratic_form_le (show H.wt j = w (H.wt j') by rw [e2, w.apply_symm_apply])])
    (bounded_product_of_standard σ) ⟨1, iterated_twisted_derivation.tor (one_mem _), 1, one_mem _, one_mem _, (one_mul _).symm⟩ (by
      rintro t _ ⟨s, a, u, b, c, rfl⟩
      exact ⟨_, iterated_twisted_derivation.mul (iterated_twisted_derivation.tor (unit_parameter_mem_torus t)) a, u, b, c, (mul_assoc _ _ _).symm⟩) h.pow_mul_mem_of_span_mul_le
  obtain ⟨q, s, s1, w, s2, rfl⟩ := exists_adjoint_factorization (valuation_ideal_data_of_condition E.valuation_of_independent_coordinates.1) γ s0
  obtain ⟨μ, hμ⟩ := exists_dual_coordinate_expansion w ν
  have hq := parameter_sub_mem (valuation_ideal_data_of_condition E.valuation_of_independent_coordinates.1) γ ((PrimeAdicLiftingHypotheses.bounded_lattice_pairs_of_mem u1).equivariant_parametrization_mul (((PrimeAdicLiftingHypotheses.exists_uniform_valuation_bound_of_is_algebraic q).adic_lift_combine (.G s1)).adic_lift_combine (.U deriv_eq_sub_base_value))) h
  have e1 : exists_ring_maps_with_nilpotent_images H ν E (H.exists_uniform_valuation_bound_of_is_algebraic q E.ϖ * s) = H.exists_uniform_valuation_bound_of_is_algebraic (-ν + (ε : ℤ) • q + μ) E.v * s.map E.ι := by
    rw [multilinear_map_list_sum, Matrix.map_mul, map_cocharacter_uniformizer, ← mul_assoc, matrix_pow_prod_add_single, mul_assoc, Mat_100.exists_uniform_valuation_bound_of_is_algebraic (w := w) (g := s.map E.ι)
      (fun i j f => (congrArg E.ι (s2 i j f)).trans E.ι.map_zero) hμ, ← mul_assoc, matrix_pow_prod_add_single]
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := exists_right_inverse_mem h_loc_14258 (mul_mem (map_mem_valuation_group E γ s1) ((valuation_matrix_structure E γ).d.int (refinement_mem_group (ν := ν) E γ (period_subspace_le_growth deriv_eq_sub_base_value))
    (mem_matrix_set_iff.1 (derivation_coordinate_eq_sum.elim fun _ a => a.2.res_100 φ.mem (ci a.1)))))
  obtain ⟨evr_100, blm_100⟩ := (valuation_matrix_structure E γ).d.factors_mem_of_mul_entries (refinement_mem_unipotent (ν := ν) E γ u1) (unit_parameter_mem_top (-ν + (ε : ℤ) • q + μ) E.v) (mem_matrix_set_iff.1 (by
    have := mul_mem c (mem_matrix_set_of_mem_group (valuation_matrix_structure E γ) mixed_anticommutator_eq_scaled_delta)
    rwa [map_mul, map_mul, e1, mul_assoc (H.exists_uniform_valuation_bound_of_is_algebraic _ _), ← mul_assoc, mul_assoc _ _ y, y2, mul_one] at this))
  have e2 := transform_eq_unit_smul_transport φ σ fun i => by
    have := binary_lie_comparison_property.matrix_entry_mem_1 (valuation_matrix_structure E γ).d.two (binary_lie_comparison_property.mem_group_of_mem_torus (Λ := Λ) blm_100) i i
    rwa [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, diagonal_apply_eq] at this
  obtain ⟨s', mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := exists_right_inverse_mem h_loc_13039 s1
  obtain ⟨ω, def_101, ist_100⟩ := exists_weight_pairing_transport (Λ' := Λ') σ (paired_compatibility_data E) (sub_zero q ▸ hq) (fun i a => ⟨hν i, fun b => (L _).2 ⟨a, b⟩⟩) (μ := μ) (fun i _ => by
    obtain ⟨i', e, -⟩ := (s2.exi_104 determinant_product_equations_of_pos).ex h_loc_13039 mul_vec_eq_zero_of_det_ne_zero i
    rw [← w.apply_symm_apply (H.wt i), hμ, ← e]
    exact hν i') (by rw [eq_neg_of_add_eq_zero_right e2]; abel)
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, w', mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := exists_group_representative γ.x def_101
  obtain ⟨k', scaled_product_le_scaled_sq, connected_invariant_open_comparison⟩ := exists_right_inverse_mem h_loc_13039 shifted_commutator_sandwich_eq_zero
  refine (mul_mem ?_ (mul_mem ⟨s, ?_, by rw [e1, e2, span_power_zero_eq_one, one_mul]; exact .rfl⟩ derivation_coordinate_eq_sum) : _ ∈ J)
  · obtain ⟨s, nd, -, hs⟩ := smooth_exterior_expression (H := H) (arithmetic_function_family_of_intertwining Λ 1 0)
    obtain ⟨a, ⟨a0, rfl⟩, -⟩ := h_loc_13039.addition_formula_derivatives (presentation_add_mem Λ) nd hs ((mem_padic_subfield_top_iff h_loc_13039).1 u1)
    refine list_product_mem fun i c => h_le_8477 i _ (ne_zero_of_mem_transport ((hs i).1 c)) ((hs i).1 c).1 (coordinates_mem_of_matrix_mem h_loc_14258 (valuation_matrix_structure E γ).d.toPairedRepresentationBounds nd hs
      (a := fun i => E.ι (a i) * (E.v ^ (H.wt i ⬝ᵥ -ν)).1) (fun i c => by rw [a0 i c, map_zero, zero_mul]) ?_ i)
    have := binary_lie_comparison_property.matrix_entry_mem_1 (valuation_matrix_structure E γ).d.two (binary_lie_comparison_property.mem_group_of_mem_valued_subfield evr_100)
    simpa only [growth_subalgebra.F, map_list_prod, List.map_map, Function.comp_def, refinement_root_element E γ] using this
  · rw [← one_mul s, ← mul_eq_one_comm.1 connected_invariant_open_comparison, mul_assoc]
    exact mul_mem scaled_product_le_scaled_sq (group_mem_of_weights_le (mem_weight_subgroup_of_block_diagonal γ.x γ.d (ν := ν) (mul_mem (group_mem_of_weights_le shifted_commutator_sandwich_eq_zero fun i a => ((L _).1 a).1) s1) fun a b f =>
      mul_106.mul s2 a b fun z => f (by rw [z, AddEquiv.trans_apply, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, ist_100, hμ])) fun i a =>
        (L _).2 ⟨a.1, (mem_orthogonal_top_iff.1 a).2 ▸ dvd_zero _⟩)
end finite_scale_index.growth_subalgebra.ValuedPolynomialModules
