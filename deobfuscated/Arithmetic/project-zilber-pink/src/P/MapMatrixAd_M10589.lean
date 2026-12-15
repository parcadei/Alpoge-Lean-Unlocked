import P.ExistsUniformValuationBoundOfIsAlgebra_M88712
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra.binary_lie_comparison_property
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R] {Λ : IntegralLieBracketBasis l} {A : Subring R} {Ψ h_loc_7724 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : transform_compatible n R}

theorem weight_induction (ν : Fin l → ℤ) {P : Fin n → Prop} (h : ∀ a, (∀ s, H.wt s ⬝ᵥ ν < H.wt a ⬝ᵥ ν → P s) → P a) (a) : P a := by
  by_contra f
  obtain ⟨b, p, q⟩ := Set.exists_min_image {a | ¬P a} (fun a => H.wt a ⬝ᵥ ν) (Set.toFinite _) ⟨a, f⟩
  exact p (h b fun s r => by_contra fun z => r.not_ge (q s z))
theorem lie_commutator_criterion (hY : g ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining Λ ν 0)) (e : ∀ a b, g a b ∈ A) {a b} (h : ∀ s, H.wt s ⬝ᵥ ν < H.wt a ⬝ᵥ ν → g' s b ∈ A) :
    (g * g') a b ∈ A := by
  rw [Matrix.mul_apply]
  refine sum_mem fun s _ => ?_
  by_cases f : H.wt s ⬝ᵥ ν < H.wt a ⬝ᵥ ν
  · exact mul_mem (e _ _) (h s f)
  · rw [hY a s fun z => f (by have := z.2; rw [sub_dotProduct] at this; omega), zero_mul]; exact zero_mem _
theorem identity_entry_mem (a b) : (1 : transform_compatible n R) a b ∈ A := by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
theorem entry_mem_of_weight_gap (γ : PairedRepresentationBounds H R) (h : g ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν) {a b} (f : H.wt a - H.wt b ∉ arithmetic_function_family_of_intertwining Λ ν 0) : g a b ∈ A := by
  rw [sub_eq_zero.1 (show g a b - (1 : transform_compatible n R) a b = 0 from ((mem_padic_subfield_top_iff γ).1 h).2 a b f)]; exact identity_entry_mem a b
theorem ad_entry_mem {y : complex_coordinate_condition n R} (h : ∀ i, y i ∈ A) (a b) : ad H.L R y a b ∈ A := by
  rw [finite_scale_index.ad, Matrix.sum_apply]
  exact sum_mem fun i _ => mul_mem (h i) (intCast_mem A _)
theorem map_matrix_ad {R' : Type} [CommRing R'] (φ : R →+* R') (y : complex_coordinate_condition n R) : φ.mapMatrix (ad H.L R y) = ad H.L R' fun i => φ (y i) := by
  ext a b; simp [finite_scale_index.ad, Matrix.sum_apply]
theorem singleton_weight_matrix_equals_diagonal (k) : coefficient_bound_of_algebraic_independence H (Pi.single k (1 : R)) = diagonal fun a => (H.wt a k : R) := by simp [coefficient_bound_of_algebraic_independence]
theorem exists_weight_zero_diagonal_adjoint (γ : PairedRepresentationBounds H R) (k) : ∃ z : complex_coordinate_condition n R, (∀ i, H.wt i ≠ 0 → z i = 0) ∧ ad H.L R z = diagonal fun a => (H.wt a k : R) := by
  obtain ⟨z, hz⟩ := γ.paired_bounds_of_parity_reduction (coefficient_commutator_identity (Pi.single k 1))
  exact ⟨z, fun i e => γ.ultrametric_theta_torsion_criterion (S := {0}) (y := z) (hz ▸ coefficient_mem_monomial_circuit _) e, by rw [← hz, singleton_weight_matrix_equals_diagonal]⟩
theorem exists_integral_weight_zero_diagonal_adjoint (γ' : PairedRepresentationBounds H A) (k) :
    ∃ z : complex_coordinate_condition n R, (∀ i, z i ∈ A) ∧ (∀ i, H.wt i ≠ 0 → z i = 0) ∧ ad H.L R z = diagonal fun a => (H.wt a k : R) := by
  obtain ⟨z, map_zeta_ratio_inv_action, hz⟩ := exists_weight_zero_diagonal_adjoint γ' k
  refine ⟨fun i => A.subtype (z i), fun i => (z i).2, fun i e => congrArg Subtype.val (map_zeta_ratio_inv_action i e), ?_⟩
  rw [← map_matrix_ad, hz, RingHom.mapMatrix_apply, diagonal_map (map_zero _)]
  simp only [map_intCast]
theorem SeparatedWeightBounds.entries_mem_of_zero_weight (γ' : SeparatedWeightBounds H A) (hu : g ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν) (h : ∀ a b, H.wt b = 0 → g a b ∈ A) (a b) : g a b ∈ A := by
  have γ := (γ'.map A.subtype).toPairedRepresentationBounds
  obtain ⟨p, q⟩ := (mem_padic_subfield_top_iff γ).1 hu
  refine weight_induction (H := H) ν (P := fun a => g a b ∈ A) (fun a ih => ?_) a
  by_cases f : H.wt a - H.wt b = 0
  · exact entry_mem_of_weight_gap γ hu fun z => ne_zero_of_mem_transport z f
  obtain ⟨k, hk⟩ := Function.ne_iff.1 f
  obtain ⟨r, r1, r2⟩ := exists_mul_eq_one_of_is_unit (γ'.sep a b k hk)
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, hz⟩ := exists_integral_weight_zero_diagonal_adjoint γ'.toPairedRepresentationBounds k
  have frame_residual : ∀ i, ((g - 1) *ᵥ z) i = ∑ s, (g - 1) i s * z s := fun _ => rfl
  have mixed_anticommutator_eq_scaled_delta : ∀ i, H.wt i ∉ arithmetic_function_family_of_intertwining Λ ν 0 → ((g - 1) *ᵥ z) i = 0 := fun i e => by
    rw [frame_residual]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases c : H.wt s = 0
    · rw [q i s (by rwa [c, sub_zero]), zero_mul]
    · rw [determinant_product_equations_of_fintype s c, mul_zero]
  have y2 : ∀ i, ((g - 1) *ᵥ z) i ∈ A := fun i => by
    rw [frame_residual]
    refine sum_mem fun s _ => ?_
    by_cases c : H.wt s = 0
    · rw [Matrix.sub_apply]; exact mul_mem (sub_mem (h i s c) (identity_entry_mem i s)) (map_zeta_ratio_inv_action s)
    · rw [determinant_product_equations_of_fintype s c, mul_zero]; exact zero_mem _
  have y := lie_commutator_criterion (ad_mem_of_support_subset mixed_anticommutator_eq_scaled_delta) (ad_entry_mem y2) ih
  rw [sub_mulVec, one_mulVec, ad_sub_1, sub_mul, ← p, hz, Matrix.sub_apply, mul_diagonal, diagonal_mul] at y
  rw [SubringClass.coe_intCast, Int.cast_sub] at r2
  convert neg_mem (mul_mem r1 y) using 1
  linear_combination (-g a b) * r2
theorem torus_mul_comm (h : g ∈ T H A) (h' : g' ∈ T H A) : g * g' = g' * g := by
  obtain ⟨u, -, rfl⟩ := mem_coordinate_space_iff.1 h
  obtain ⟨v, -, rfl⟩ := mem_coordinate_space_iff.1 h'
  rw [germ_map_mul_1, germ_map_mul_1, mul_comm]
theorem SeparatedWeightBounds.intertwining_of_separated_weights (γ' : SeparatedWeightBounds H A) {δ : Rˣ} (hd : δ.1 ∈ A) {e : Fin l → Rˣ} (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∃ b ∈ A, b * (exists_uniform_fixed_space_bounds H e i i - 1) = δ)
    (hg : g ∈ bounded_lattice_pairs_of_mem H Λ ⊤ ν) (hz : g' ∈ bounded_lattice_pairs_of_mem H Λ A ν) (f : exists_uniform_fixed_space_bounds H e * g = g' * g * exists_uniform_fixed_space_bounds H e) : H.exists_uniform_valuation_bound_of_is_algebraic ν δ * g * H.exists_uniform_valuation_bound_of_is_algebraic (-ν) δ ∈ bounded_lattice_pairs_of_mem H Λ A ν := by
  have γ := (γ'.map A.subtype).toPairedRepresentationBounds
  obtain ⟨v, v1, v2⟩ := torus_normalizes_unipotent (unit_parameter_mem_top ν δ) hg
  have pi := rpow_two_div_eq (H := H) ν δ
  rw [v2, mul_assoc, pi, mul_one]
  have q := ((mem_padic_subfield_top_iff γ).1 (mem_valued_group_top hz)).2
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ : ∃ Y ∈ HomogeneousMonomialCircuit H R (arithmetic_function_family_of_intertwining Λ ν 0), (∀ a b, Y a b ∈ A) ∧ H.exists_uniform_valuation_bound_of_is_algebraic ν δ * g' = (1 + δ.1 • Y) * H.exists_uniform_valuation_bound_of_is_algebraic ν δ := by
    refine ⟨of fun a b => (δ ^ ((H.wt a - H.wt b) ⬝ᵥ ν - 1)).1 * (g' - 1) a b, fun a b c => by rw [of_apply, q a b c, mul_zero],
      fun a b => ?_, ?_⟩
    · rw [of_apply]
      by_cases c : H.wt a - H.wt b ∈ arithmetic_function_family_of_intertwining Λ ν 0
      · exact mul_mem (nonnegative_zpow_mem hd (by have := c.2; omega)) (sub_mem (matrix_entry_mem_1 γ'.two (mem_group_of_mem_valued_subfield hz) a b) (identity_entry_mem a b))
      · rw [q a b c, mul_zero]; exact zero_mem _
    · rw [add_mul, one_mul, ← sub_eq_iff_eq_add', ← mul_sub_one]
      ext a b
      rw [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, diagonal_mul, mul_diagonal, Matrix.smul_apply, of_apply, smul_eq_mul,
        show H.wt a ⬝ᵥ ν = 1 + ((H.wt a - H.wt b) ⬝ᵥ ν - 1) + H.wt b ⬝ᵥ ν by rw [sub_dotProduct]; ring, _root_.zpow_add, _root_.zpow_add,
        _root_.zpow_one, Units.val_mul, Units.val_mul]
      ring
  have c := torus_mul_comm (unit_parameter_mem_top (H := H) ν δ) (unit_parameter_mem_torus e)
  have k : exists_uniform_fixed_space_bounds H e * v = (1 + δ.1 • Y) * v * exists_uniform_fixed_space_bounds H e := by
    rw [← mul_one (exists_uniform_fixed_space_bounds H e * v), ← pi, ← mul_assoc, mul_assoc _ v, ← v2, ← mul_assoc, ← c, mul_assoc _ _ g, f, ← mul_assoc, ← mul_assoc,
      h_le_4472, mul_assoc _ _ g, v2, ← mul_assoc, mul_assoc _ _ (exists_uniform_fixed_space_bounds H e), c, ← mul_assoc, mul_assoc _ (H.exists_uniform_valuation_bound_of_is_algebraic ν δ), pi, mul_one]
  refine mem_valued_group_of_entries γ γ'.toPairedRepresentationBounds v1 (γ'.entries_mem_of_zero_weight v1 fun a b hb => weight_induction (H := H) ν (P := fun a => v a b ∈ A) (fun a ih => ?_) a)
  by_cases s : H.wt a - H.wt b ∈ arithmetic_function_family_of_intertwining Λ ν 0
  · rw [hb, sub_zero] at s
    obtain ⟨r, r1, r2⟩ := h a (ne_zero_of_mem_transport s) s.1
    have := exists_uniform_residue_bound k a b
    rw [exists_uniform_fixed_space_bounds, diagonal_apply_eq] at r2
    rw [exists_uniform_fixed_space_bounds, diagonal_mul, mul_diagonal, hb, unit_product_zero, Units.val_one, mul_one, add_mul, one_mul, smul_mul_assoc, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul] at this
    convert mul_mem r1 (lie_commutator_criterion mixed_anticommutator_eq_scaled_delta y2 ih) using 1
    exact δ.isUnit.mul_left_cancel (by linear_combination r * this - v a b * r2)
  · exact entry_mem_of_weight_gap γ v1 s

theorem valuation_ideal_criterion_7 : valued_field_specialization_condition := fun n l H σ => by
  obtain ⟨c, hc⟩ := auxiliary_family_mono σ
  obtain ⟨c1, h1⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ 1).natAbs
  refine ⟨c + c1 + 1, by omega, fun Λ K _ O ok d hd η hη h g hg k hk f => ?_⟩
  have γ' := hc _ (by omega) _ ok.exists_adjoin_coeffs_of_valuation_cover
  have γ := (γ'.map O.toSubring.subtype).toPairedRepresentationBounds
  by_cases d0 : d = 0
  · exact ⟨1, one_mem _, fun i j => by simp [d0]⟩
  obtain ⟨δ, rfl⟩ := isUnit_iff_ne_zero.2 d0
  obtain ⟨u, a1, t, a2, shifted_commutator_sandwich_eq_zero, a3, rfl⟩ := γ'.exists_adjoint_orbit_coordinates (bounded_product_of_standard σ) hg
  obtain ⟨t', evr_100, blm_100⟩ := exists_right_inverse_mem_1 a2
  obtain ⟨u1, def_100, par_102⟩ := torus_normalizes_unipotent evr_100 a1
  obtain ⟨v, auxiliary_height_bound, polynomial_matrix_data_1⟩ := exists_right_inverse γ def_100
  obtain ⟨k', ideal_polynomial_data, hlo_149⟩ := exists_right_inverse_mem γ a3
  obtain ⟨mem_subfield_of_algebraic_sequence, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := torus_normalizes_unipotent hη def_100
  have e1 : t' * (u * t * shifted_commutator_sandwich_eq_zero) = u1 * shifted_commutator_sandwich_eq_zero := by rw [← mul_assoc, ← mul_assoc, par_102, mul_assoc u1, mul_eq_one_comm.1 blm_100, mul_one]
  have e2 : v * mem_subfield_of_algebraic_sequence * η = shifted_commutator_sandwich_eq_zero * k * k' := by
    rw [mul_assoc, ← curve_point_vanishing_of_fiber_hypotheses, ← mul_one u1, ← hlo_149, ← mul_assoc u1, ← e1, ← mul_assoc η, ← mul_assoc η, torus_mul_comm hη evr_100, mul_assoc t', f,
      ← mul_assoc t', e1, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 polynomial_matrix_data_1, one_mul]
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_right_inverse γ (γ'.factors_mem_of_mul_entries (mul_mem auxiliary_height_bound c2) hη (e2 ▸ matrix_entry_mem_1 γ'.two (mul_mem (mul_mem a3 hk) ideal_polynomial_data))).1
  obtain ⟨e, -, rfl⟩ := mem_coordinate_space_iff.1 hη
  have p1 := γ'.intertwining_of_separated_weights hd h auxiliary_height_bound map_zeta_ratio_inv_action (by
    rw [← mul_one (z * v * _), ← polynomial_matrix_data_1, ← mul_assoc, mul_assoc _ _ u1, curve_point_vanishing_of_fiber_hypotheses, ← mul_assoc, mul_assoc z, mul_eq_one_comm.1 determinant_product_equations_of_fintype, one_mul])
  obtain ⟨v', p2, projection_eq_of_bracket_eq_zero⟩ := exists_right_inverse γ p1
  have pi := rpow_two_div_eq (H := H) 1 δ
  have spe_100 : H.exists_uniform_valuation_bound_of_is_algebraic 1 δ * t' * (u * t * shifted_commutator_sandwich_eq_zero) = v' * H.exists_uniform_valuation_bound_of_is_algebraic 1 δ * shifted_commutator_sandwich_eq_zero := by
    rw [mul_assoc, e1, ← mul_assoc, ← one_mul (H.exists_uniform_valuation_bound_of_is_algebraic 1 δ * u1), ← mul_eq_one_comm.1 projection_eq_of_bracket_eq_zero, mul_assoc v', mul_assoc _ (H.exists_uniform_valuation_bound_of_is_algebraic (-1) δ),
      ← mul_assoc (H.exists_uniform_valuation_bound_of_is_algebraic (-1) δ), mul_eq_one_comm.1 pi, one_mul, mul_assoc _ v, mul_eq_one_comm.1 polynomial_matrix_data_1, mul_one]
  have q : ∀ {A B : transform_compatible n K} (ν), (∀ a, (H.wt a ⬝ᵥ ν).natAbs ≤ c1) → A ∈ G H Λ O.toSubring → B ∈ G H Λ O.toSubring → ∀ i j,
      δ.1 ^ (c + c1 + 1) * (A * H.exists_uniform_valuation_bound_of_is_algebraic ν δ * B) i j ∈ O := fun ν r a b i j => by
    have := matrix_mul_entry_mem (matrix_mul_entry_mem (matrix_entry_mem_1 γ'.two a) (g' := δ.1 ^ (c + c1 + 1) • H.exists_uniform_valuation_bound_of_is_algebraic ν δ) fun s t => by
      rw [Matrix.smul_apply, WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, diagonal_apply, smul_eq_mul]
      split_ifs
      · rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← _root_.zpow_natCast, ← _root_.zpow_add]
        exact nonnegative_zpow_mem hd (by have := r s; omega)
      · rw [mul_zero]; exact zero_mem _) (matrix_entry_mem_1 γ'.two b) i j
    rwa [mul_smul_comm, smul_mul_assoc] at this
  refine ⟨_, mul_mem (unit_parameter_mem_top 1 δ) evr_100, fun i j => ?_⟩
  rw [spe_100, inv_eq_right_inv (mul_reverse_mul_eq_one (mul_reverse_mul_eq_one (mul_eq_one_comm.1 projection_eq_of_bracket_eq_zero) pi) hlo_149), ← mul_assoc k']
  exact ⟨q 1 h1 (mem_group_of_mem_valued_subfield p2) a3 i j, q (-1) (fun a => by rw [dotProduct_neg, Int.natAbs_neg]; exact h1 a) ideal_polynomial_data (mem_group_of_mem_valued_subfield p1) i j⟩

end finite_scale_index.growth_subalgebra.binary_lie_comparison_property
