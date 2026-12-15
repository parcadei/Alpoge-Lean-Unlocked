import P.TendstoOfFlatValuationTransfer_M30728
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra.binary_lie_comparison_property
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R] {Λ : IntegralLieBracketBasis l} {A : Subring R} {Ψ h_loc_7724 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : transform_compatible n R}

theorem parabolic_automorphism_of_map {M : transform_compatible n A} (h : SurjectiveParabolicLieEndomorphism H.L (A.subtype.mapMatrix M)) : SurjectiveParabolicLieEndomorphism H.L M := fun y => Matrix.ext fun a b => Subtype.ext (by
  have := exists_uniform_residue_bound (h fun i => (y i : R)) a b
  simpa [Matrix.mul_apply, finite_scale_index.ad, Matrix.sum_apply, mulVec, dotProduct] using this)
theorem mem_valued_group_of_entries (γ : PairedRepresentationBounds H R) (γ' : PairedRepresentationBounds H A) (h : g ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν) (e : ∀ a b, g a b ∈ A) : g ∈ bounded_lattice_pairs_of_mem H Λ A ν := by
  obtain ⟨M, rfl⟩ : ∃ M : transform_compatible n A, g = A.subtype.mapMatrix M := ⟨of fun a b => ⟨g a b, e a b⟩, rfl⟩
  obtain ⟨h1, h2⟩ := (mem_padic_subfield_top_iff γ).1 h
  refine (map_unipotent_subtype A γ'.two _).le ⟨M, (mem_padic_subfield_top_iff γ').2 ⟨parabolic_automorphism_of_map h1, fun a b f => Subtype.ext ?_⟩, rfl⟩
  have := h2 a b f
  rwa [← map_one A.subtype.mapMatrix, ← map_sub] at this
theorem diagonal_entry_eq_one (γ : PairedRepresentationBounds H R) (h : g ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν) (a) : g a a = 1 := by
  simpa [IsScaledOrthogonalProjection] using exists_uniform_residue_bound (projection_mul_group_mul_projection γ h (H.wt a)) a a
theorem matrix_mul_entry_mem (h : ∀ a b, g a b ∈ A) (h' : ∀ a b, g' a b ∈ A) (a b) : (g * g') a b ∈ A := by
  rw [Matrix.mul_apply]; exact sum_mem fun s _ => mul_mem (h _ _) (h' _ _)
theorem SeparatedWeightBounds.factors_mem_of_mul_entries (γ' : SeparatedWeightBounds H A) {u t : transform_compatible n R} (hu : u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν) (ht : t ∈ T H ⊤) (e : ∀ a b, (u * t) a b ∈ A) :
    u ∈ bounded_lattice_pairs_of_mem H Λ A ν ∧ t ∈ T H A := by
  have γ := γ'.map A.subtype
  obtain ⟨v, -, rfl⟩ := mem_coordinate_space_iff.1 ht
  have h1 : exists_uniform_fixed_space_bounds H v ∈ T H A := γ.tor (torus_action_is_parabolic v) (germ_inverse_identities v) (diagonal_mem_circuit_of_zero_mem (Set.mem_singleton _) _) fun i => by
    simpa [exists_uniform_fixed_space_bounds, diagonal_entry_eq_one γ.toPairedRepresentationBounds hu] using e i i
  obtain ⟨t', t1, t2⟩ := exists_right_inverse_mem_1 h1
  refine ⟨mem_valued_group_of_entries γ.toPairedRepresentationBounds γ'.toPairedRepresentationBounds hu fun a b => ?_, h1⟩
  rw [← mul_one u, ← t2, ← mul_assoc]
  exact matrix_mul_entry_mem e (matrix_entry_mem_1 γ'.two (mem_group_of_mem_torus (Λ := Λ) t1)) a b
theorem exists_mul_eq_one_of_is_unit {z : A} (h : IsUnit z) : ∃ r ∈ A, (z : R) * r = 1 :=
  let ⟨r, hr⟩ := h.exists_right_inv; ⟨r, r.2, by simpa using congrArg Subtype.val hr⟩
section
variable {K : Type} [Field K] {O : ValuationSubring K} (γ' : SeparatedWeightBounds H O.toSubring) {g : transform_compatible n K}
include γ'
theorem SeparatedWeightBounds.flat_condition_transpose (hi : H.wt i ≠ 0) (shifted_commutator_sandwich_eq_zero : H.wt i ∈ Λ) (e : H.wt i + H.wt j = 0) (a : Kˣ) (ha : a.1 ∉ O) :
    ∃ m ρ b, InvariantPolynomialCorrespondence H i j m ρ ∧ ∃ k ∈ G H Λ O.toSubring, x H i a.1 = x H j b * H.exists_uniform_valuation_bound_of_is_algebraic ρ a * k := by
  have γ := γ'.map O.toSubring.subtype
  have definable_formula_forall_of_reindex : a⁻¹.1 ∈ O.toSubring := by rw [Units.val_inv_eq_inv_val]; exact (O.mem_or_inv_mem a.1).resolve_left ha
  have hj := opposite_weight_ne_zero e hi
  obtain ⟨m, ν, c, hm⟩ := γ'.homogeneous_triple_comparison i j hi e
  obtain ⟨r, r1, r2⟩ := exists_mul_eq_one_of_is_unit hm
  rw [SubringClass.coe_intCast] at r2
  obtain ⟨b, evr_100, blm_100⟩ : ∃ b ∈ O.toSubring, 2 * a.1 = 2 + m * a.1 * b := ⟨2 * (1 - a⁻¹.1) * r,
    mul_mem (mul_mem (ofNat_mem _ 2) (sub_mem (one_mem _) definable_formula_forall_of_reindex)) r1, by
      linear_combination (-2 * a.1 * (1 - a⁻¹.1)) * r2 + 2 * a.mul_inv⟩
  have := c.tendsto_of_flat_valuation_transfer γ.toPairedRepresentationBounds (IsUnit.of_mul_eq_one r r2) a.1 b a blm_100
  rw [a.mul_inv] at this
  refine ⟨m, ν, b * a⁻¹.1, c, _, mul_mem (root_element_mem_1 hi shifted_commutator_sandwich_eq_zero (one_mem _)) (root_element_mem_1 hj (adjoint_mem_marked_fiber e shifted_commutator_sandwich_eq_zero) (neg_mem evr_100)), ?_⟩
  rw [← mul_assoc, ← this, mul_assoc, root_element_mul_neg γ.toPairedRepresentationBounds hj, mul_one]
theorem SeparatedWeightBounds.exists_adjoint_orbit_coordinates (hμ : BoundedProductRing H Λ μ) (hg : g ∈ G H Λ ⊤) : ∃ u ∈ bounded_lattice_pairs_of_mem H Λ ⊤ μ, ∃ t ∈ T H ⊤, ∃ k ∈ G H Λ O.toSubring, g = u * t * k := by
  have γ := γ'.map O.toSubring.subtype
  have := exists_ring_model_of_galois_rat_func γ.toPairedRepresentationBounds γ.exists_uniformization_lattice (Z := {z | ∃ t, ∃ k ∈ G H Λ O.toSubring, z = exists_uniform_fixed_space_bounds H t * k}) ?_ hμ
    ⟨1, 1, one_mem _, by rw [germ_map_one, one_mul]⟩ (by rintro t _ ⟨s, k, b, rfl⟩; exact ⟨t * s, k, b, by rw [← mul_assoc, germ_map_mul_1]⟩) hg
  · obtain ⟨u, a, _, ⟨t, k, b, rfl⟩, e⟩ := this
    exact ⟨u, a, _, unit_parameter_mem_torus t, k, b, e.trans (mul_assoc _ _ _).symm⟩
  rintro i j hi shifted_commutator_sandwich_eq_zero e a _ ⟨t, k, hk, rfl⟩
  rw [← mul_assoc, fixed_space_root_matrix_relation]
  generalize (exi_103 t (H.wt i))⁻¹.1 * a = a
  by_cases ha : a ∈ O
  · exact ⟨0, _, ⟨t, _, mul_mem (root_element_mem_1 hi shifted_commutator_sandwich_eq_zero (show a ∈ O.toSubring from ha)) hk, rfl⟩, by rw [root_element_zero, one_mul, mul_assoc]⟩
  obtain ⟨a, rfl⟩ : IsUnit a := isUnit_iff_ne_zero.2 fun z => ha (z ▸ zero_mem O)
  obtain ⟨m, ρ, b, -, k', mul_106, f⟩ := γ'.flat_condition_transpose hi shifted_commutator_sandwich_eq_zero e a ha
  refine ⟨exi_103 t (H.wt j) * b, _, ⟨t * fun s => a ^ ρ s, _, mul_mem mul_106 hk, rfl⟩, ?_⟩
  rw [← germ_map_mul_1, mul_assoc (exists_uniform_fixed_space_bounds H t) (exists_uniform_fixed_space_bounds H _), ← mul_assoc (x H j _), ← torus_mul_root_element, f, cocharacter_eq_diagonal_powers]
  simp only [mul_assoc]
theorem SeparatedWeightBounds.int (hg : g ∈ G H Λ ⊤) (h : ∀ a b, g a b ∈ O) : g ∈ G H Λ O.toSubring := by
  obtain ⟨u, a, t, b, k, d, rfl⟩ := γ'.exists_adjoint_orbit_coordinates (bounded_product_of_standard γ'.exists_uniformization_lattice) hg
  obtain ⟨k', shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_right_inverse_mem (γ'.map O.toSubring.subtype).toPairedRepresentationBounds d
  obtain ⟨p, q⟩ := γ'.factors_mem_of_mul_entries a b fun s r => by
    rw [← mul_one (u * t), ← mul_106, ← mul_assoc]
    exact matrix_mul_entry_mem h (matrix_entry_mem_1 γ'.two shifted_commutator_sandwich_eq_zero) s r
  exact mul_mem (mul_mem (mem_group_of_mem_valued_subfield p) (mem_group_of_mem_torus q)) d
end

theorem field_valuation_condition_16 : valuation_ring_membership_and_factorization := fun n l H σ => by
  obtain ⟨c, hc⟩ := auxiliary_family_mono σ
  refine ⟨c + 1, by omega, fun Λ K _ O ok g hg => ?_⟩
  have γ' := hc _ (by omega) _ ok.exists_adjoin_coeffs_of_valuation_cover
  exact ⟨γ'.int hg, γ'.exists_adjoint_orbit_coordinates (bounded_product_of_standard σ) hg⟩

end finite_scale_index.growth_subalgebra.binary_lie_comparison_property
