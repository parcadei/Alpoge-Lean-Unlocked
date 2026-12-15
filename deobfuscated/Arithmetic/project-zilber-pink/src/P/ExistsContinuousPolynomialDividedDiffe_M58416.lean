import P.LinearFactorPowDvdOfWeightGap_M30953
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra.ValuedPolynomialModules
open Matrix finite_scale_index.L binary_lie_comparison_property IsLocalRing Polynomial
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open RankedValueSpace (IsTerm)
variable {n l : ℕ} {H : WeightedLieBasis n l} {Λ : IntegralLieBracketBasis l} {ν : Fin l → ℤ} {p ε : ℕ} {K F : Type} [Field K] [Field F] (E : IsTerm p ε K F)
variable (H) in
def exists_continuous_polynomial_divided_difference (m : ℕ → Fin l → ℤ) (a : Fin n) : F[X] := ∏ i ∈ Finset.range ε, (X - C (adjoint_conjugate_bracket_coordinates E i).1) ^ (1 + H.wt a ⬝ᵥ m i).toNat
theorem eval_mem_weight_filtration (P : E.W[X]) : P.eval₂ (coefficient_hom E) E.v ∈ E.O.toSubring := by
  rw [eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem ((E.int _).2 (P.coeff i).2) (pow_mem (valuation_ideal_data_of_condition E.valuation_of_independent_coordinates.2.1).mem i)
variable {k ϱ h_loc_11591 : transform_compatible n F} {w : complex_vector_locus l} {m : ℕ → Fin l → ℤ} (e : ϱ * h_loc_11591 = 1) (hw : Mat_100 H w (h_loc_11591 * ϱ.map E.τ))
  (γ : PolynomialMatrixConditions H E.W.toSubring) (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) (hk : k ∈ G H Λ E.O.toSubring) (h_loc_1054 : ϱ = H.exists_uniform_valuation_bound_of_is_algebraic ν E.v * k)
  (m1 : ∀ i v, w v ⬝ᵥ m (i + 1) = v ⬝ᵥ m i) (dot_product_singleton_words : m ε = m 0) (ad_cube_apply_eq_ad_apply : ∀ i a, |H.wt a ⬝ᵥ m i| ≤ 1)
  (number_field_polynomial_data_2 : ∀ a, H.wt a ∈ Λ → H.wt a ⬝ᵥ ∑ i ∈ Finset.range ε, m i = 0) (hp : 2 * ε < p)
include e hw γ hν hk h_loc_1054 m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 hp
theorem zeta_ratio_mem : ϱ.map C * diagonal (exists_continuous_polynomial_divided_difference H E m) * h_loc_11591.map C ∈ block_upper_half_plane_matrix (mapRingHom (coefficient_hom E)).range := by
  have exi_200 : ∀ i a, H.wt a ⬝ᵥ m i = -1 ∨ H.wt a ⬝ᵥ m i = 0 ∨ H.wt a ⬝ᵥ m i = 1 := fun i a => by
    have := abs_le.1 (ad_cube_apply_eq_ad_apply i a)
    omega
  have cs : ∀ c ∈ (coefficient_hom E).range, ∀ y, exists_alg_equiv_of_fixed_values e y ∈ block_upper_half_plane_matrix (coefficient_hom E).range → exists_alg_equiv_of_fixed_values e (c • y) ∈ block_upper_half_plane_matrix (coefficient_hom E).range := fun c a y b => by
    convert restriction_smul a b using 1
    show ϱ * _ * h_loc_11591 = c • (ϱ * _ * h_loc_11591)
    rw [diagonal_smul, mul_smul_comm, smul_mul_assoc]
  have N := nilpotent_matrix_lifting ((block_upper_half_plane_matrix (coefficient_hom E).range).comap (exists_alg_equiv_of_fixed_values e))
    (fun (s : Fin ε × Fin 2) a => if s.2.1 < (1 + H.wt a ⬝ᵥ m s.1).toNat then (adjoint_conjugate_bracket_coordinates E s.1).1 else 0) (fun j => by
      convert (add_mem (cs _ (mem_coefficient_range_of_fixed E (a := ∑ i ∈ Finset.range ε, (adjoint_conjugate_bracket_coordinates E i).1 ^ (j + 1)) (r := 0) (by
        simp only [map_sum, map_pow, adjoint_coordinate_succ]
        exact h_arg_6571 (fun i => (adjoint_conjugate_bracket_coordinates E i).1 ^ (j + 1)) (by rw [bracket_coordinates_eq_zero_parameter])) (by
          rw [zpow_zero, Units.val_one, mul_one]
          exact sum_mem fun i _ => pow_mem (mul_mem (pow_mem (std_add_char_one_mem E) i).1 (valuation_ideal_data_of_condition E.valuation_of_independent_coordinates.2.1).mem) _) (paired_compatibility_data E)) 1
        (map_one (exists_alg_equiv_of_fixed_values e) ▸ one_mem _)) (coefficient_power_mem_range E e hw γ hν hk h_loc_1054 m1 dot_product_singleton_words j) : _ + _ ∈ (block_upper_half_plane_matrix (coefficient_hom E).range).comap (exists_alg_equiv_of_fixed_values e)) using 1
      funext a
      simp only [Finset.sum_apply, Pi.pow_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_range, Pi.add_apply,
        Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rcases exi_200 i a with h | h | h <;> simp [h]) fun N is_compatible_lie_extension exists_symplectic_action_with_shift y h => by
    obtain ⟨c, hc⟩ := (eventually_distance_bound_of_rationality E (N := N) (Nat.coprime_of_lt_prime is_compatible_lie_extension.ne' (by
      simp only [Fintype.card_prod, Fintype.card_fin] at exists_symplectic_action_with_shift; omega) E.valuation_of_independent_coordinates.2.2.2.2.1).symm).exists_left_inv
    have := cs _ ⟨c, rfl⟩ _ h
    rwa [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul F, smul_smul, ← map_natCast (coefficient_hom E), ← map_mul,
      show (c * N : E.W) = 1 from hc, map_one, one_smul] at this
  obtain ⟨δ, d1, d2⟩ : ∃ δ : Fin n → ℕ, (∀ a, (δ a : ℤ) = ε - H.wt a ⬝ᵥ ∑ i ∈ Finset.range ε, m i) ∧ ∀ a j,
      (∏ s : Fin ε × Fin 2, (X - C fun a => if s.2.1 < (1 + H.wt a ⬝ᵥ m s.1).toNat then (adjoint_conjugate_bracket_coordinates E s.1).1 else 0)).coeff (j + δ a) a =
        (exists_continuous_polynomial_divided_difference H E m a).coeff j := by
    refine ⟨fun a => ∑ i ∈ Finset.range ε, (1 - H.wt a ⬝ᵥ m i).toNat, fun a => ?_, fun a j => ?_⟩
    · rw [Nat.cast_sum, dotProduct_sum, Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 (ad_cube_apply_eq_ad_apply i a)).2)]
      simp
    refine (coeff_map (Pi.evalRingHom (fun _ => F) a) _).symm.trans (Eq.trans (congrArg (coeff · _) ?_) (coeff_X_pow_mul _ _ _))
    rw [exists_continuous_polynomial_divided_difference, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, Polynomial.map_prod, Fintype.prod_prod_type,
      Finset.prod_range]
    exact Finset.prod_congr rfl fun i _ => by rcases exi_200 i a with h | h | h <;> simp [h, sq, mul_comm]
  refine mem_matrix_set_iff.2 fun a b => (lifts_iff_coeff_lifts _).2 fun j => ?_
  convert mem_matrix_set_iff.1 (N (j + δ a)) a b using 1
  show _ ↔ (ϱ * _ * h_loc_11591) a b ∈ Set.range (coefficient_hom E)
  rw [Matrix.mul_apply, Matrix.mul_apply, finset_sum_coeff]
  refine iff_of_eq (congrArg (· ∈ _) (Finset.sum_congr rfl fun c _ => ?_))
  rw [mul_diagonal, mul_diagonal, map_apply, map_apply, coeff_mul_C, coeff_C_mul]
  obtain z | z := eq_or_ne (ϱ a c) 0
  · simp only [z, zero_mul]
  rw [← d2, show δ a = δ c from Int.natCast_inj.1 (by
    rw [d1, d1, sub_right_inj, ← sub_eq_zero, ← sub_dotProduct]
    exact (mem_orthogonal_top_iff.1 (by_contra fun f => z (mem_homogeneous_monomial_circuit_1 (h_loc_1054 ▸ mul_mem (binary_lie_comparison_property.mem_group_of_mem_torus (unit_parameter_mem_top _ _))
      (g_mono_of_inseparable_residue_comparison le_top (group_mem_of_weights_le hk fun i a => mem_orthogonal_top_iff.2 ⟨a, number_field_polynomial_data_2 i a⟩))) a c f))).2)]
theorem o097893 : ∃ t ∈ G H Λ (⊤ : Subring K), t.map E.ι = ϱ * exists_uniform_fixed_space_bounds H (hom_200 E m) * h_loc_11591 ∧ ∃ k₀ ∈ G H Λ E.W.toSubring,
    t * k₀ * H.exists_uniform_valuation_bound_of_is_algebraic (-m 0) E.ϖ ∈ G H Λ E.W.toSubring ∧ ∃ y ∈ G H Λ E.O.toSubring, IterateGrowthBounds E.O.toSubring E.v y (k₀.map E.ι) ∧
      h_loc_11591 * y ∈ HomogeneousMonomialCircuit H F (PeriodGrowthBounds (m 0)) := by
  have h_loc_14258 := (pol_113 E γ).d.toPairedRepresentationBounds
  have h_loc_4674 : PolynomialMatrixConditions H E.W := γ
  have two := (h_loc_4674.map C).d.two
  have r1 : ϱ ∈ G H Λ ⊤ := h_loc_1054 ▸ mul_mem (binary_lie_comparison_property.mem_group_of_mem_torus (unit_parameter_mem_top _ _)) (g_mono_of_inseparable_residue_comparison le_top hk)
  have r2 : h_loc_11591 ∈ G H Λ ⊤ := (exists_right_inverse_mem h_loc_14258 r1).elim fun _ h => left_inv_eq_right_inv (mul_eq_one_comm.1 h.2) e ▸ h.1
  obtain ⟨t, ht⟩ := exi_145 E (weight_matrix_fixed E e hw (f := fun v => (exi_103 (hom_200 E m) v).1) fun v => by
    rw [prod_neg_adjoint_coordinates, prod_neg_adjoint_coordinates, ← shift (fun i => (-adjoint_conjugate_bracket_coordinates E i) ^ (w v ⬝ᵥ m i)) (by rw [dot_product_singleton_words, bracket_coordinates_eq_zero_parameter])]
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀, Units.val_neg, map_neg, adjoint_coordinate_succ, m1])
  replace ht : t.map E.ι = ϱ * exists_uniform_fixed_space_bounds H (hom_200 E m) * h_loc_11591 := ht
  have t1 := height_bound_of_embedding_conjugacy (preserves_sum_symplectic_forms E γ) E.ι (ht ▸ mul_mem (mul_mem r1 (binary_lie_comparison_property.mem_group_of_mem_torus (unit_parameter_mem_torus _))) r2)
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ : ∃ y ∈ U H E.O.toSubring Λ, h_loc_11591 * y ∈ HomogeneousMonomialCircuit H F (PeriodGrowthBounds (m 0)) := by
    obtain ⟨ρ, a, b, -⟩ := γ.d.exists_uniformization_lattice.refine (m 0)
    obtain ⟨u, u1, s, s1, k, shifted_commutator_sandwich_eq_zero, rfl⟩ := (valuation_matrix_structure E γ).d.exists_adjoint_orbit_coordinates (fun i c _ => a i c) r2
    obtain ⟨k', mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := exists_right_inverse_mem h_loc_14258 shifted_commutator_sandwich_eq_zero
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, s', s2, rfl⟩ := exists_unipotent_torus_factor mul_106
    obtain ⟨s'', mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := binary_lie_comparison_property.exists_right_inverse_mem_1 s2
    refine ⟨y, mixed_anticommutator_eq_scaled_delta, ?_⟩
    rw [← mul_one y, ← determinant_product_equations_of_pos, ← mul_assoc y, mul_assoc, ← mul_assoc k, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, one_mul]
    exact (mul_mem (mul_mem (h_loc_14258.unipotent_le_weight_submonoid (fun i _ c => b i c.2) u1) (torus_le_weight_submonoid _ s1)) (torus_le_weight_submonoid _ mul_vec_eq_zero_of_det_ne_zero)).2
  obtain ⟨κ, shifted_commutator_sandwich_eq_zero, rfl⟩ := root_submonoid_le (M := (U H ⊤ Λ).map ((eval₂RingHom (coefficient_hom E) E.v.1).mapMatrix : transform_compatible n E.W[X] →+* transform_compatible n F))
    (fun i a b c d => by
      obtain ⟨P, rfl⟩ := ((E.iso c).2.2 d).2.2
      exact ⟨_, binary_lie_comparison_property.root_element_mem a b trivial, map_matrix_generator _ two i P⟩) mixed_anticommutator_eq_scaled_delta
  have com_109 := map_mem_of_maps_to_subring (E.W.subtype.comp (evalRingHom 0)) two (A' := E.W.toSubring) (fun a _ => (eval 0 a).2) (period_subspace_le_growth shifted_commutator_sandwich_eq_zero)
  refine ⟨t, t1, ht, _, com_109, γ.d.int (mul_mem (mul_mem t1 (g_mono_of_inseparable_residue_comparison le_top com_109)) (binary_lie_comparison_property.mem_group_of_mem_torus (unit_parameter_mem_top _ _))) fun a b => ?_, _, period_subspace_le_growth mixed_anticommutator_eq_scaled_delta,
    mem_matrix_set_iff.2 fun a b => ?_, y2⟩
  swap
  · convert eval_mem_weight_filtration E (κ a b).divX using 1
    have := congrArg (eval₂ (coefficient_hom E) E.v.1) (X_mul_divX_add (κ a b))
    rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, coeff_zero_eq_eval_zero] at this
    exact (Units.inv_mul_eq_iff_eq_mul _).2 (eq_sub_of_add_eq this).symm
  have ev : ∀ (c : F) (M : transform_compatible n F), (M.map C).map (evalRingHom c) = M := fun c M => Matrix.ext fun _ _ => eval_C
  have exists_monic_division_degree_bound := wei_121 ((pol_113 E γ).map C).d.toPairedRepresentationBounds (mul_mem (map_mem_of_maps_to_subring C h_loc_14258.two (fun _ _ => trivial) r2)
    (period_subspace_le_growth (map_mem_unipotent_top (mapRingHom (coefficient_hom E)) two shifted_commutator_sandwich_eq_zero))) (ad_cube_apply_eq_ad_apply 0) (v := E.v.1) fun i j f => dvd_iff_isRoot.2 (by
      refine Eq.trans ?_ (y2 i j fun z => f.not_ge (by rw [← sub_nonneg, ← sub_dotProduct]; exact z))
      refine (exists_uniform_residue_bound (Matrix.map_mul (f := evalRingHom E.v.1)) i j).trans (exists_uniform_residue_bound (congrArg₂ _ (ev _ _) ?_) i j)
      exact Matrix.ext fun _ _ => eval_map _ _)
  obtain ⟨P, hP⟩ := mem_matrix_set_iff.1 (mul_mem (zeta_ratio_mem E e hw γ hν hk h_loc_1054 m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 hp)
    (mem_matrix_set_iff (M := κ.map (mapRingHom (coefficient_hom E))).2 fun i j => ⟨_, rfl⟩)) a b
  obtain ⟨c, hc⟩ := pow_dvd_eval_zero E (P := P) (j := (1 + H.wt b ⬝ᵥ m 0).toNat) (by
    rw [show P.map _ = _ from hP, mul_assoc, Matrix.mul_apply]
    refine Finset.dvd_sum fun c _ => ?_
    rw [mul_diagonal, mul_assoc]
    refine Dvd.dvd.mul_left (dvd_trans ?_ (mul_dvd_mul (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 E.valuation_of_independent_coordinates.2.2.2.2.2)) (exists_monic_division_degree_bound c b))) _
    rw [adjoint_coordinate_zero, ← pow_add]
    exact pow_dvd_pow _ (by omega))
  have p0 : ∏ i ∈ Finset.range ε, -(adjoint_conjugate_bracket_coordinates E i).1 = -p := by
    simpa [eval_prod, E.valuation_of_independent_coordinates.2.2.2.2.2.ne'] using congrArg (eval 0) (exists_adjoint_orbit_approximation_1 E).symm
  have f : E.ι (P.eval 0).1 = -p * E.ι ((t * κ.map (E.W.subtype.comp (evalRingHom 0))) a b) := by
    refine (eval_zero_map (coefficient_hom E) P).symm.trans ((congrArg (eval 0) hP).trans (exists_uniform_residue_bound (g := Matrix.map _ (evalRingHom 0))
      (g' := -(p : F) • Matrix.map _ E.ι) ?_ a b))
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, ev, ev, ht, diagonal_map (map_zero _), exists_uniform_fixed_space_bounds,
      ← smul_mul_assoc, ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    refine congrArg₂ (fun d M => ϱ * diagonal d * h_loc_11591 * M) (funext fun i => ?_) (Matrix.ext fun _ _ => eval_zero_map _ _)
    rw [Pi.smul_apply, ← p0, prod_neg_adjoint_coordinates, exists_continuous_polynomial_divided_difference, map_prod, Units.coe_prod, smul_eq_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, coe_evalRingHom, eval_sub, eval_X, eval_C, zero_sub, ← zpow_natCast,
      Int.toNat_of_nonneg (by have := abs_le.1 (ad_cube_apply_eq_ad_apply j i); omega), Units.val_zpow_eq_zpow_val, Units.val_neg,
      zpow_one_add₀ (neg_ne_zero.2 (adjoint_conjugate_bracket_coordinates E j).ne_zero)]
  rw [← map_natCast E.ι, ← map_neg, ← map_mul, E.ι.injective.eq_iff, hc] at f
  replace f : (p : K) ^ (1 + H.wt b ⬝ᵥ m 0).toNat * c.1 = -(p : K) * _ := f
  rw [← E.valuation_of_independent_coordinates.2.2.1, ← zpow_natCast, Int.toNat_of_nonneg (by have := abs_le.1 (ad_cube_apply_eq_ad_apply 0 b); omega), zpow_one_add₀ E.ϖ.ne_zero, mul_assoc,
    neg_mul_comm, mul_right_inj' E.ϖ.ne_zero, ← neg_eq_iff_eq_neg] at f
  rw [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, mul_diagonal, ← f, dotProduct_neg, Units.val_zpow_eq_zpow_val, _root_.zpow_neg, neg_mul, mul_right_comm,
    mul_inv_cancel₀ (zpow_ne_zero _ E.ϖ.ne_zero), one_mul]
  exact neg_mem c.2
end finite_scale_index.growth_subalgebra.ValuedPolynomialModules
