import P.ExistsIntegralAdjointSeparator_M28732
import P.NormSqMulPowLeSumOfSquares_M29378

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.B
open Matrix finite_scale_index finite_scale_index.L
open Sym_100 (SeparatingFormFamily)
open Sym_100.B (real_linear_combination residue_subspace_element linear_combination_commutator real_linear_combination_injective real_adjoint_commutator coordinate_operators_commute residue_elements_commute coe_linear_combination to_real_residue_subspace)
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal complex_of_rooted_direction_system toR real_matrix_of_int PlaceSpecialization coefficient_norm_estimate exponential_coordinate_list_holds)
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E Le)
open PolynomialMatrix_4.U.mv_polynomial_degree_bound_1 (φ block_specialization_iff normalized_inverse_map block_diagonal_entry_2 extension_map_injective block_matrix_pos_def local_components_realize_algebra e2)
variable {D : IsHypersurfacePresentation} {g m R : ℕ} (c : SeparatingFormFamily D.L D.y₀ g m) {x y v : complex_coordinate_condition D.n ℝ} {σ : WittCoordinateLift g}

theorem exists_iterate_close_to_constant {e : transform_compatible D.n ℝ} (i : e * e = e) (h : ∀ x, e * ad D.L ℝ x = ad D.L ℝ x * e) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    e *ᵥ x + (1 - e) *ᵥ y ∈ D.X := by
  have h' : ∀ x, (1 - e) * ad D.L ℝ x = ad D.L ℝ x * (1 - e) := fun x => by rw [sub_mul, mul_sub, h, one_mul, mul_one]
  have k : ∀ x ∈ D.X, e *ᵥ x + (1 - e) *ᵥ y ∈ homogeneous_system_of_integral_extension D.L := fun x hx => by
    obtain ⟨a1, a2⟩ := mem_homogeneous_system_1 hx
    obtain ⟨evr_100, blm_100⟩ := mem_homogeneous_system_1 hy
    have ha := h x
    have hb := h y
    have t := endomorphism_commutes_form h
    rw [homogeneous_system_of_integral_extension, Set.mem_setOf, ad_add_3, ad_mul_vec_of_commutes_1 h, ad_mul_vec_of_commutes_1 h']
    generalize ad D.L ℝ x = a, ad D.L ℝ y = b, scaled_mul_mem_filtration D.L ℝ = κ at *
    have m : ∀ a b a' b' : transform_compatible D.n ℝ, e * a = a * e → e * b = b * e →
        (e * a + (1 - e) * b) * (e * a' + (1 - e) * b') = e * (a * a') + (1 - e) * (b * b') := fun a b a' b' p q => by
      linear_combination (norm := noncomm_ring) (i * (a - b) - e * p - (1 - e) * q) * (a' - b')
    refine ⟨by rw [pow_three, m a b a b ha hb, m a b _ _ ha hb, ← pow_three, ← pow_three, a1, evr_100, mul_neg, mul_neg, neg_add], ?_⟩
    have f : -(κ * (1 + (2 : ℝ) • (e * a + (1 - e) * b) ^ 2)) = eᴴ * -(κ * (1 + (2 : ℝ) • a ^ 2)) * e +
        (1 - e)ᴴ * -(κ * (1 + (2 : ℝ) • b ^ 2)) * (1 - e) := by
      rw [sq, m a b a b ha hb, conjTranspose_sub, conjTranspose_one, conjTranspose_eq_transpose_of_trivial]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) t * ((1 + (2 : ℝ) • a ^ 2) * e - (1 + (2 : ℝ) • b ^ 2) * (1 - e)) + (2 : ℝ) • (κ * (i + i * a ^ 2 +
        i * b ^ 2 - e * (ha * a + a * ha) + (1 - e) * (hb * b + b * hb)))
    have p1 := a2.posSemidef.conjTranspose_mul_mul_same e
    have p2 := blm_100.posSemidef.conjTranspose_mul_mul_same (1 - e)
    rw [f]
    refine .of_dotProduct_mulVec_pos (p1.add p2).1 fun v v0 => ?_
    have q : ∀ Q A : transform_compatible D.n ℝ, star v ⬝ᵥ (Aᴴ * Q * A) *ᵥ v = star (A *ᵥ v) ⬝ᵥ Q *ᵥ A *ᵥ v := fun Q A => by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    rw [add_mulVec, dotProduct_add]
    by_cases z : e *ᵥ v = 0
    · exact add_pos_of_nonneg_of_pos (p1.dotProduct_mulVec_nonneg v) (q _ _ ▸ blm_100.dotProduct_mulVec_pos (by
        rwa [sub_mulVec, one_mulVec, z, sub_zero]))
    · exact add_pos_of_pos_of_nonneg (q _ _ ▸ a2.dotProduct_mulVec_pos z) (p2.dotProduct_mulVec_nonneg v)
  exact (orbit_eq_of_mem hy).le ((isPreconnected_connectedComponentIn.image (fun x => e *ᵥ x + (1 - e) *ᵥ y) (Continuous.continuousOn
    ((continuous_const.matrix_mulVec continuous_id).add continuous_const))).subset_connectedComponentIn
    ⟨y, hy, by simp [sub_mulVec]⟩ (by rintro _ ⟨x, hx, rfl⟩; exact k x hx) ⟨x, hx, rfl⟩)

theorem exists_intermediate_field_with_indep_generators (hy : y ∈ D.X) (o : c.LocalAutomorphismCompatibility σ y) (p : v ∈ D.pp y) (v0 : v ≠ 0) {a : ℝ} (e : exists_integral_adjoint_separator c ℝ *ᵥ v = a • v) :
    ∃ i k : ℕ, 0 < i ∧ i ≤ g + g ∧ 0 < k ∧ k ≤ 5 * D.n ∧ a = i / k := by
  obtain ⟨s, t, u, f, -, trace_mul_nilpotent_eq_zero⟩ := dehomogenization_coefficient_spec _ D.L y (mem_homogeneous_system_1 hy) v ((lie_matrix_norm_bound D y hy).2.1.ge p)
  have st : ∀ z, ∀ x ∈ LinearMap.eqLocus (exists_integral_adjoint_separator c ℝ).mulVecLin (a • LinearMap.id),
      Lie.exists_integral_commutator_expansion D.L ℝ z x ∈ LinearMap.eqLocus (exists_integral_adjoint_separator c ℝ).mulVecLin (a • LinearMap.id) := fun z x (h : exists_integral_adjoint_separator c ℝ *ᵥ x = a • x) =>
    show exists_integral_adjoint_separator c ℝ *ᵥ ad D.L ℝ z *ᵥ x = a • ad D.L ℝ z *ᵥ x by rw [mulVec_mulVec, separator_commutes_ad, ← mulVec_mulVec, h, mulVec_smul]
  obtain ⟨i⟩ : Nonempty (Fin s) := not_isEmpty_iff.1 fun _ => v0 (f.sum.trans (Finset.sum_of_isEmpty _))
  replace trace_mul_nilpotent_eq_zero : exists_integral_adjoint_separator c ℝ *ᵥ u i = a • u i := trace_mul_nilpotent_eq_zero _ (fun x _ => st x) (st y) e i
  obtain ⟨-, u0, u1, mem_subfield_of_algebraic_sequence⟩ := f.pos i
  generalize u i = w at trace_mul_nilpotent_eq_zero u0 u1 mem_subfield_of_algebraic_sequence
  have j := ((coefficient_norm_estimate g).1 _ o.1.1).1
  have h1 := Sym_100.U.exists_rational_intertwiner_of_weight_vanishing coefficient_norm_estimate o w
  have h2 := real_adjoint_commutator c y w
  have k := congrArg (real_linear_combination ℝ c) mem_subfield_of_algebraic_sequence
  rw [show (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ w = -w from mem_positive_part_iff.1 u1, map_neg, neg_neg] at h1
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, linear_combination_commutator, linear_combination_commutator c w (_ *ᵥ y), ad_mul_vec_eq_neg_swap, map_neg] at k
  rw [← o.2] at h2
  have ana_103 : real_linear_combination ℝ c w * complex_of_rooted_direction_system σ = -(complex_of_rooted_direction_system σ * real_linear_combination ℝ c w) := by
    linear_combination (norm := noncomm_ring) j * real_linear_combination ℝ c w * complex_of_rooted_direction_system σ - complex_of_rooted_direction_system σ * h1
  rw [show real_linear_combination ℝ c (ad D.L ℝ y *ᵥ w) = -(real_linear_combination ℝ c w * complex_of_rooted_direction_system σ) by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2⁻¹ : ℝ) • (ana_103 - h2), neg_neg] at k
  have ist_100 : (4 : ℝ) • real_linear_combination ℝ c w ^ 3 = real_linear_combination ℝ c w := by
    generalize complex_of_rooted_direction_system σ = J, real_linear_combination ℝ c w = A at k j ana_103
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((4 : ℝ) • A ^ 3 - A) * j - (k + (3 : ℝ) • (A * A * ana_103) - A * ana_103 * A) * J
  have β : (4 : ℝ) • ad D.L ℝ w ^ 5 + ad D.L ℝ w = (5 : ℝ) • ad D.L ℝ w ^ 3 := mulVec_injective (funext fun x => real_linear_combination_injective c (by
    simp only [add_mulVec, smul_mulVec, pow_succ, pow_zero, one_mul, ← mulVec_mulVec, map_add, map_smul, linear_combination_commutator]
    generalize real_linear_combination ℝ c w = A, real_linear_combination ℝ c x = X at ist_100
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) A * A * ist_100 * X - ist_100 * X - (5 : ℝ) • (A * ist_100 * X * A) - (10 : ℝ) • (A * A * X * ist_100) +
      (10 : ℝ) • (ist_100 * X * A * A) + (5 : ℝ) • (A * X * ist_100 * A) - X * ist_100 * A * A + X * ist_100))
  have t0 := theta_leading_coefficient c w w
  rw [← form_mul_separator, ← mulVec_mulVec, trace_mul_nilpotent_eq_zero, mulVec_smul, dotProduct_smul, dot_killing_mul_vec_eq_trace_2, smul_eq_mul] at t0
  have exists_preimage_of_mem_degree_zero : real_linear_combination ℝ c w ≠ 0 := fun z => u0 (real_linear_combination_injective c (z.trans (map_zero _).symm))
  generalize real_linear_combination ℝ c w = A, ad D.L ℝ w = B at ist_100 β t0 exists_preimage_of_mem_degree_zero
  have t1 := Sym_100.ContinuousMatrices_1.trace_eq_nat_le_finrank (e := (4 : ℝ) • (A * A)) (by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (4 : ℝ) • (ist_100 * A))
  have t2 := Sym_100.ContinuousMatrices_1.trace_eq_nat_le_finrank (e := (4 / 3 : ℝ) • B ^ 4 - (1 / 3 : ℝ) • (B * B)) (by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((4 / 9 : ℝ) • B ^ 3 + (1 / 3 : ℝ) • B) * β)
  have matrix_submodule_bound_combined := Sym_100.ContinuousMatrices_1.trace_eq_nat_le_finrank (e := (16 / 3 : ℝ) • (B * B) - (16 / 3 : ℝ) • B ^ 4) (by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((64 / 9 : ℝ) • B ^ 3 - (16 / 3 : ℝ) • B) * β)
  have tendsto_inv_pow_at_top_zero : ((4 : ℝ) • (A * A)).rank ≠ 0 := fun z => exists_preimage_of_mem_degree_zero (by
    have : ((4 : ℝ) • (A * A)).mulVecLin = 0 := LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 z)
    rw [← ist_100, pow_three', ← smul_mul_assoc, toLin'.map_eq_zero_iff.1 this, zero_mul])
  have r1 := rank_le_card_width ((4 : ℝ) • (A * A))
  have r2 := rank_le_width ((4 / 3 : ℝ) • B ^ 4 - (1 / 3 : ℝ) • (B * B))
  have add_le_mul_add_div := rank_le_width ((16 / 3 : ℝ) • (B * B) - (16 / 3 : ℝ) • B ^ 4)
  simp only [trace_sub, trace_smul, smul_eq_mul, Fintype.card_sum, Fintype.card_fin] at t1 t2 matrix_submodule_bound_combined r1
  generalize Matrix.rank ((4 : ℝ) • (A * A)) = i, Matrix.rank (_ - (1 / 3 : ℝ) • (B * B)) = k₁ at *
  generalize Matrix.rank (_ - (16 / 3 : ℝ) • B ^ 4) = k₂ at *
  have q : a * (4 * k₁ + k₂ : ℕ) = i := by push_cast; linear_combination t1 + 4 * t0 - a * (4 * t2 + matrix_submodule_bound_combined)
  have com_109 : ((4 * k₁ + k₂ : ℕ) : ℝ) ≠ 0 := right_ne_zero_of_mul (q.trans_ne (Nat.cast_ne_zero.2 tendsto_inv_pow_at_top_zero))
  exact ⟨i, _, by omega, r1, Nat.pos_of_ne_zero (Nat.cast_ne_zero.1 com_109), by omega, eq_div_of_mul_eq com_109 q⟩

theorem proj_comp_smul_add {n : ℕ} {Q T G : transform_compatible n ℝ} (C : AuxiliaryHypotheses Q T) {l : ℝ} (h : (T - l • 1) * (T - l • 1) * G * ((T - l • 1) * (T - l • 1)) =
    (T - l • 1) * (T - l • 1)) : 1 - (T - l • 1) * G * (T - l • 1) = C.E l := by
  have e : T - l • 1 = C.F (id - l • 1) := by rw [map_sub, C.id, map_smul, map_one]
  have k : C.F (id - l • 1)⁻¹ * ((T - l • 1) * (T - l • 1)) = T - l • 1 := by
    rw [e, ← map_mul, ← map_mul]
    exact congrArg _ (funext fun x => (mul_assoc _ _ _).symm.trans (inv_mul_mul_self _))
  refine C.ext' fun a _ v ev => ?_
  have n : (T - l • 1) *ᵥ v = (a - l) • v := by rw [sub_mulVec, ev, smul_mulVec, one_mulVec, sub_smul]
  generalize T - l • 1 = ν at h k n
  by_cases z : a = l
  · rw [sub_mulVec, ← mulVec_mulVec, n, ← z, C.spectral_projection_fixes_eigenvector ev, sub_self, zero_smul, mulVec_zero, sub_zero, one_mulVec]
  · rw [C.other_eigenprojection_vanishes ev z, ← smul_eq_zero_iff_right (sub_ne_zero.2 z), ← mulVec_smul, ← n, mulVec_mulVec, show (1 - ν * G * ν) * ν = 0 by
      linear_combination (norm := noncomm_ring) k * G * ν * ν - C.F (id - l • 1)⁻¹ * h - k, zero_mulVec]
theorem mul_add_eq_iff_of_lt {n : ℕ} {A B : transform_compatible n ℚ} (h : exists_positive_trace_ratio A = exists_positive_trace_ratio B) : A = B := Matrix.map_injective Rat.cast_injective h
variable {c}
theorem pro_100 (lin : intermediate_field_elimination_condition_1) (on : Sym_100.local_automorphism_compatibility_criterion) (n : SquareCornerBounds D R) (s : invariant_family_height_axioms c R) : ∃ j ≤ E 1 R, ∃ (ε : Fin j → transform_compatible D.n ℚ) (q : ℕ), 0 < q ∧ q ≤ E 1 R ∧
    (∀ i, exists_positive_trace_ratio (ε i) * exists_positive_trace_ratio (ε i) = exists_positive_trace_ratio (ε i) ∧ (∀ x, exists_positive_trace_ratio (ε i) * ad D.L ℝ x = ad D.L ℝ x * exists_positive_trace_ratio (ε i)) ∧ ∀ a b, HeightAxioms (E 5 R) (ε i a b)) ∧
    (∀ x, (∀ i, ε i *ᵥ x = 0) → x = 0) ∧ ∀ y ∈ D.X, ∀ v ∈ D.pp y, ∑ i, exists_integral_adjoint_separator c ℝ *ᵥ exists_positive_trace_ratio (ε i) *ᵥ v = (q : ℝ) • v := by
  classical
  have b := n.1
  have n1 := n.2.1.1
  have l : Fintype.card (Fin D.n) ≤ R := by simpa using n1
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ : ∃ Q : Finset ℚ, Q.card ≤ (g + g) * (5 * D.n) ∧ ∀ a, a ∈ Q ↔
      ∃ i k : ℕ, 0 < i ∧ i ≤ g + g ∧ 0 < k ∧ k ≤ 5 * D.n ∧ a = i / k :=
    ⟨(Finset.Ioc 0 (g + g) ×ˢ Finset.Ioc 0 (5 * D.n)).image fun p => p.1 / p.2, Finset.card_image_le.trans (by simp), fun a => by
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Ioc, Prod.exists, and_assoc, eq_comm]⟩
  have x1 : Le 1 R (g + g) := .add (.measure_singleton_eq_zero s.1) (.measure_singleton_eq_zero s.1)
  have deformed_anticommutator : Le 1 R (5 * D.n) := .mul .exists_exponential_counting_parameters (.measure_singleton_eq_zero n1)
  have : ∀ a : Q, ∃ (μ : ℕ) (e : transform_compatible D.n ℚ), 0 < μ ∧ μ ≤ (g + g).factorial * (5 * D.n) ∧ μ * a.1 = (g + g).factorial ∧ rational_matrix_bound 10 (E 4 R) e ∧
      ∀ y (C : AuxiliaryHypotheses (finite_type_of_open_fiber_point D.L y) (exists_integral_adjoint_separator c ℝ)), exists_positive_trace_ratio e = C.E a.1 := fun ⟨a, ha⟩ => by
    obtain ⟨i, k, i0, ist_101, com_109, shifted_commutator_sandwich_eq_zero, e⟩ := (definable_formula_exists_arrays a).1 ha
    obtain ⟨μ, hμ⟩ := Nat.dvd_factorial i0 ist_101
    have ν : rational_matrix_bound 13 (E 2 R) (exists_integral_adjoint_separator c ℚ - a • 1) := (rational_adjoint_separator_bound lin n s).fg_adjoin_and_is_transcendence_basis (rational_matrix_bound.smul (.measure_singleton_eq_zero (exists_bounded_fraction_1.2 ⟨i, k, Nat.le_add_right_of_le ist_101, com_109,
      Nat.le_add_left_of_le shifted_commutator_sandwich_eq_zero, by simpa using e⟩) (PolynomialMatrix_4.up (PolynomialMatrix_4.valuation_comparison_of_relations b (x1.add deformed_anticommutator).mono))) .tendsto_of_flat_valuation_transfer)
    obtain ⟨G, g1, g2⟩ := lin _ _ (E 3 R) _ (b.E 3) (PolynomialMatrix_4.exists_alg_hom_of_relations 3 l) (PolynomialMatrix_4.exists_alg_hom_of_relations 3 l) fun x y => (ν.mul (b.E 2) (PolynomialMatrix_4.exists_alg_hom_of_relations 2 l) ν x y).con_101 b
    have ν' : rational_matrix_bound 0 (E 4 R) (exists_integral_adjoint_separator c ℚ - a • 1) := fun x y => .measure_singleton_eq_zero ((ν x y).con_101 b) (PolynomialMatrix_4.up le_rfl)
    have mu_ne_zero : 0 < μ := Nat.pos_of_mul_pos_left (hμ ▸ Nat.factorial_pos _)
    rw [PolynomialMatrix_4.exp_iterate_add] at g2
    refine ⟨μ * k, 1 - (exists_integral_adjoint_separator c ℚ - a • 1) * G * (exists_integral_adjoint_separator c ℚ - a • 1), by positivity, Nat.mul_le_mul (hμ ▸ Nat.le_mul_of_pos_left _ i0) shifted_commutator_sandwich_eq_zero,
      by simp only [hμ, e]; push_cast; field_simp, rational_matrix_bound.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis ((ν'.mul (b.E 4) (PolynomialMatrix_4.exists_alg_hom_of_relations 4 l) fun x y => .measure_singleton_eq_zero (g2 x y) le_rfl).mul (b.E 4)
        (PolynomialMatrix_4.exists_alg_hom_of_relations 4 l) ν'.mono), fun y C => ?_⟩
    have r : exists_positive_trace_ratio (exists_integral_adjoint_separator c ℚ - a • 1) = exists_integral_adjoint_separator c ℝ - (a : ℝ) • 1 := by
      rw [← realify_adjoint_separator]
      ext i j
      simp only [exists_positive_trace_ratio, map_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
      split_ifs <;> simp
    replace g1 := congrArg exists_positive_trace_ratio g1
    simp only [matrix_transform_mul_1, r] at g1
    rw [← proj_comp_smul_add C g1, ← r, ← matrix_transform_mul_1, ← matrix_transform_mul_1, ← trace_ratio_one]
    exact Matrix.map_sub _ Rat.cast_sub _ _
  choose μ e mu_ne_zero μ1 μ2 e1 e2 using this
  have e0 : exists_positive_trace_ratio (1 - ∑ a, e a) = 1 - ∑ a, exists_positive_trace_ratio (e a) := by
    rw [← trace_ratio_one]; ext; simp only [exists_positive_trace_ratio, map_apply, Matrix.sub_apply, Matrix.sum_apply, Rat.cast_sub, Rat.cast_sum]
  have trace_mul_nilpotent_eq_zero := fun y (hy : y ∈ D.X) => auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def (mem_homogeneous_system_1 hy)) (adjoint_separator_commutes c y)
  obtain ⟨C⟩ := trace_mul_nilpotent_eq_zero _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients
  have eval_product_coeff_relation : ∀ a a', exists_positive_trace_ratio (e a) * exists_positive_trace_ratio (e a') = if a = a' then exists_positive_trace_ratio (e a) else 0 := fun a a' => mulVec_injective (funext fun v => by
    change _ *ᵥ v = _ *ᵥ v
    rw [← mulVec_mulVec, e2 a _ C, e2 a' _ C]
    split_ifs with h
    · rw [h, C.spectral_projection_fixes_eigenvector (C.mul_vec_projection_eq_smul _ v)]
    · rw [C.other_eigenprojection_vanishes (C.mul_vec_projection_eq_smul _ v) fun o => h (Subtype.ext (Rat.cast_injective o.symm)), zero_mulVec])
  have complex_linear_part_basis : ∀ a x, exists_positive_trace_ratio (e a) * ad D.L ℝ x = ad D.L ℝ x * exists_positive_trace_ratio (e a) := fun a x => by
    rw [e2 a _ C]
    exact C.exists_ring_maps_with_nilpotent_images C (φ := id) (fun a _ v h => by rw [mulVec_mulVec, separator_commutes_ad, ← mulVec_mulVec, h, mulVec_smul, id]) _
  have cartier_operator_of_perfect_field : Le 2 R (Fintype.card Q) := (x1.mul deformed_anticommutator).hei_100 (by simpa using bracket_quadratic_form_le)
  let π := (Fintype.equivFin (Option (Σ a : Q, Fin (μ a)))).symm
  refine ⟨_, PolynomialMatrix_4.valuation_comparison_of_relations b ?_, fun i => (π i).elim (1 - ∑ a, e a) fun p => e p.1, (g + g).factorial, Nat.factorial_pos _,
    PolynomialMatrix_4.valuation_comparison_of_relations b x1.norm_group_error_le.mono, fun i => ?_, fun x h => ?_, fun y hy v p => ?_⟩
  · simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin]
    exact Le.add (Le.pol_100 cartier_operator_of_perfect_field.mono fun a _ => ((x1.norm_group_error_le.mul deformed_anticommutator.mono).hei_100 (μ1 a)).mono) .exists_exponential_counting_parameters
  · beta_reduce
    obtain _ | p := π i
    · refine ⟨?_, fun x => ?_, fun x y => (rational_matrix_bound.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis (rational_matrix_bound.pol_100 (b.E 4) (PolynomialMatrix_4.up (PolynomialMatrix_4.valuation_comparison_of_relations b cartier_operator_of_perfect_field.mono)) e1) x y).con_101 b⟩ <;>
        rw [Option.elim, e0]
      · simp [sub_mul, mul_sub, Finset.sum_mul_sum, eval_product_coeff_relation]
      · simp only [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, complex_linear_part_basis, one_mul, mul_one]
    · exact ⟨(eval_product_coeff_relation _ _).trans (if_pos rfl), complex_linear_part_basis _, fun x y => (e1 _ x y).con_101 b⟩
  · have h0 := h (π.symm none)
    have h1 := fun a => h (π.symm (some ⟨a, 0, mu_ne_zero a⟩))
    simp only [π.apply_symm_apply, Option.elim] at h0 h1
    simpa [sub_mulVec, sum_mulVec, h1] using h0
  obtain ⟨C⟩ := trace_mul_nilpotent_eq_zero y hy
  obtain ⟨σ, o⟩ := on g _ m _ _ c D.mem y hy
  have wed_100 : ∑ a, exists_positive_trace_ratio (e a) *ᵥ v = v := by
    rw [← C.sum_mul_vec_eq_self v]
    simp only [mulVec_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases z : C.E a *ᵥ v = 0
    · simp [z]
    obtain ⟨i, k, i0, ist_101, com_109, shifted_commutator_sandwich_eq_zero, r⟩ := exists_intermediate_field_with_indep_generators c hy o (C.trace_span_of_paired_scalars (by
      rintro _ ⟨x, rfl⟩
      exact ⟨exists_integral_adjoint_separator c ℝ *ᵥ x, by simp only [mulVecLin_apply, mulVec_mulVec, separator_commutes_ad]⟩) _ v p) z (C.mul_vec_projection_eq_smul a v)
    have r' : a = ((i / k : ℚ) : ℝ) := by rw [r]; push_cast; rfl
    rw [Finset.sum_eq_single ⟨_, (definable_formula_exists_arrays _).2 ⟨i, k, i0, ist_101, com_109, shifted_commutator_sandwich_eq_zero, rfl⟩⟩ (fun a' _ d => by
      rw [e2 a' _ C, C.other_eigenprojection_vanishes (C.mul_vec_projection_eq_smul _ v) fun o => d (Subtype.ext (Rat.cast_injective (o.symm.trans r')))]) (by simp), e2 _ _ C, ← r',
      C.spectral_projection_fixes_eigenvector (C.mul_vec_projection_eq_smul _ v)]
  rw [π.sum_comp fun o => exists_integral_adjoint_separator c ℝ *ᵥ exists_positive_trace_ratio (o.elim (1 - ∑ a, e a) fun p => e p.1) *ᵥ v, Fintype.sum_option, Fintype.sum_sigma]
  simp only [Option.elim, e0, sub_mulVec, one_mulVec, sum_mulVec, wed_100, sub_self, mulVec_zero, zero_add, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  conv_rhs => rw [← wed_100, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [e2 a _ C, C.mul_vec_projection_eq_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  exact congrArg (· • _) (by exact_mod_cast μ2 a)
theorem trace_block_sum {j : ℕ} (A : Fin j → upper_half_plane_relation g ℝ) : (φ ℝ A).trace = ∑ i, (A i).trace := by
  rw [← trace_blockDiagonal]
  exact (e2 g j).symm.sum_comp fun p => blockDiagonal A p p
theorem rational_matrix_bound.φ {j k : ℕ} {A : Fin j → upper_half_plane_relation g ℚ} (h : ∀ i, rational_matrix_bound k R (A i)) : rational_matrix_bound k R (φ ℚ A) := fun x y => by
  obtain ⟨⟨p, i⟩, rfl⟩ := (e2 g j).surjective x
  obtain ⟨⟨q, i'⟩, rfl⟩ := (e2 g j).surjective y
  rw [block_diagonal_entry_2]
  exact residue_subgroup.computable_ite _ (h i p q)

theorem normalized_inverse_of_scaling (on : Sym_100.local_automorphism_compatibility_criterion) : polynomial_hypothesis_1 := fun lin uniform_bounds_of_certificates D g m c R n s => by
  obtain ⟨j, derivation_coordinate_eq_sum, ε, q, q0, bracket_quadratic_form_le, h1, h2, h3⟩ := pro_100 lin on n s
  obtain ⟨y, u, ⟨hy, u1, mem_subfield_of_algebraic_sequence⟩, triple_sub_one_mul_eq_zero⟩ := uniform_bounds_of_certificates D R n
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 mem_subfield_of_algebraic_sequence
  choose τ hτ using fun i => on g _ m _ _ c D.mem _ (exists_iterate_close_to_constant (h1 i).1 (h1 i).2.1 analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients hy)
  have b := n.1
  have l := PolynomialMatrix_4.exists_alg_hom_of_relations 5 (show Fintype.card (Fin D.n) ≤ R by simpa using n.2.1.1)
  have ist_101 : ∀ i, ε i * ε i = ε i := fun i => mul_add_eq_iff_of_lt (by rw [matrix_transform_mul_1, (h1 i).1])
  have ite_101 : ∀ i x, ε i * ad D.L ℚ x = ad D.L ℚ x * ε i := fun i x => mul_add_eq_iff_of_lt (by rw [matrix_transform_mul_1, matrix_transform_mul_1, ← ad_rat_cast_2, (h1 i).2.1])
  have exists_integral_commutator_expansion : ∀ (e e' : transform_compatible D.n ℚ) x x', (∀ x, e * ad D.L ℚ x = ad D.L ℚ x * e) → (∀ x, e' * ad D.L ℚ x = ad D.L ℚ x * e') →
      ad D.L ℚ (e *ᵥ x) *ᵥ e' *ᵥ x' = (e * e') *ᵥ ad D.L ℚ x *ᵥ x' := fun e e' x x' p p' => by
    rw [ad_mul_vec_of_commutes_1 p, mulVec_mulVec, mul_assoc, ← p', ← mul_assoc, mulVec_mulVec]
  have ite_102 : ∀ i x, (1 - ε i) * ad D.L ℚ x = ad D.L ℚ x * (1 - ε i) := fun i x => by rw [sub_mul, mul_sub, ite_101, one_mul, mul_one]
  obtain ⟨P, W, p1, p2, projection_eq_of_bracket_eq_zero⟩ : ∃ (P : Fin (m + D.n) → complex_coordinate_condition D.n ℚ) (W : Fin (m + D.n) → complex_coordinate_condition m ℚ), (∀ k l, ad D.L ℚ (P k) *ᵥ P l = 0) ∧
      (∀ k, (∀ i, residue_subgroup 0 (E 5 R) (P k i)) ∧ ∀ i, residue_subgroup 0 (E 5 R) (W k i)) ∧
      ∃ t : complex_coordinate_condition (m + D.n) ℝ, ∑ k, t k • cartier_operator_of_perfect_field (P k) = (2 : ℝ) • y ∧ ∑ k, t k • cartier_operator_of_perfect_field (W k) = c.t :=
    ⟨Fin.append 0 u, Fin.append (fun k i => if i = k then 1 else 0) 0, fun k l => by
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> simp [ad_zero_2, u1],
      fun k => by
        refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp only [Fin.append_left, Fin.append_right]
        exacts [⟨fun _ => .computable_ite False .tendsto_of_flat_valuation_transfer, fun _ => .computable_ite _ .tendsto_of_flat_valuation_transfer⟩, ⟨fun i => .measure_singleton_eq_zero (triple_sub_one_mul_eq_zero k i) le_rfl, fun _ => .computable_ite False .tendsto_of_flat_valuation_transfer⟩],
      Fin.append c.t ((2 : ℝ) • a), by rw [← ha]; ext i; simp [Fin.sum_univ_add, cartier_operator_of_perfect_field, Finset.mul_sum, mul_assoc], by
        ext i; simp [Fin.sum_univ_add, cartier_operator_of_perfect_field, apply_ite]⟩
  obtain ⟨t, t1, t2⟩ := projection_eq_of_bracket_eq_zero
  have sp : ∀ x w, PlaceSpecialization (real_linear_combination ℚ c x + residue_subspace_element ℚ c w) := fun x w => Sym_100.B.bounded_adjoin_generator_1 c exponential_coordinate_list_holds _ ((Sym_100.B.residue_linear_combination_add c _).2 ⟨x, w, rfl⟩)
  have cont_diff_at_smul_fderiv_apply : ∀ x : complex_coordinate_condition D.n ℚ, ∑ k, x k • φ ℚ (fun i => real_linear_combination ℚ c (ε i *ᵥ Pi.single k 1)) = φ ℚ fun i => real_linear_combination ℚ c (ε i *ᵥ x) := fun x => by
    simp only [← map_smul, ← map_sum]
    refine congrArg _ (funext fun i => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, ← map_smul, ← map_sum, ← mulVec_smul, ← mulVec_sum, ← pi_eq_sum_univ' x]
  have sr : ∀ x : complex_coordinate_condition D.n ℝ, ∑ k, x k • (φ ℚ fun i => real_linear_combination ℚ c (ε i *ᵥ Pi.single k 1)).map (Rat.cast : ℚ → ℝ) =
      φ ℝ fun i => real_linear_combination ℝ c (exists_positive_trace_ratio (ε i) *ᵥ x) := fun x => by
    simp only [normalized_inverse_map _ (Rat.cast : ℚ → ℝ) Rat.cast_zero, ← map_smul, ← map_sum]
    refine congrArg _ (funext fun i => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, show ∀ z, (real_linear_combination ℚ c z).map Rat.cast = real_linear_combination ℝ c (cartier_operator_of_perfect_field z) from coe_linear_combination c, ← map_smul, ← map_sum]
    exact congrArg _ (funext fun k => by simp [cartier_operator_of_perfect_field, exists_positive_trace_ratio, mulVec, dotProduct, Pi.single_apply, mul_comm])
  have cm : ∀ (A B : Fin j → complex_coordinate_condition D.n ℚ) w w', (∀ i, ad D.L ℚ (A i) *ᵥ B i = 0) → φ ℚ (fun i => real_linear_combination ℚ c (A i) + residue_subspace_element ℚ c w) *
      φ ℚ (fun i => real_linear_combination ℚ c (B i) + residue_subspace_element ℚ c w') = φ ℚ (fun i => real_linear_combination ℚ c (B i) + residue_subspace_element ℚ c w') * φ ℚ fun i => real_linear_combination ℚ c (A i) + residue_subspace_element ℚ c w :=
    fun A B w w' h => by
      rw [← map_mul, ← map_mul]
      exact congrArg _ (funext fun i => sub_eq_zero.1 ((Sym_100.B.mul_add_residue_expansion c _ _ _ _).trans (by rw [h, map_zero])))
  have hs : ∀ {κ : Type} [Fintype κ] {k} {x : κ → ℚ} {A : κ → upper_half_plane_relation g ℚ}, Fintype.card κ ≤ E 5 R → (∀ i, residue_subgroup k (E 5 R) (x i)) →
      (∀ i a b, HeightAxioms R (A i a b)) → rational_matrix_bound (k + 4) (E 5 R) (∑ i, x i • (A i).map (Rat.cast : ℚ → ℚ)) := fun l p p' =>
    rational_matrix_bound.pol_100 (b.E 5) l fun i => rational_matrix_bound.smul (p i) fun _ _ => .measure_singleton_eq_zero (p' i _ _) (PolynomialMatrix_4.le_expansion _ _)
  have he : ∀ i, rational_matrix_bound 0 (E 5 R) (ε i) := fun i x y => .measure_singleton_eq_zero ((h1 i).2.2 x y) le_rfl
  refine ⟨j * g, m + D.n, ⟨fun k => φ ℚ fun i => real_linear_combination ℚ c (ε i *ᵥ Pi.single k 1),
    fun k => φ ℚ fun i => real_linear_combination ℚ c ((1 - ε i) *ᵥ P k) + residue_subspace_element ℚ c (W k), t, PolynomialMatrix_4.U.block_diagonal_adjoint τ, Fintype.linearIndependent_iff.2 fun x h =>
      congrFun (h2 x fun i => real_linear_combination_injective c ((congrFun (extension_map_injective _ ((cont_diff_at_smul_fderiv_apply x).symm.trans (h.trans (map_zero _).symm))) i).trans (map_zero _).symm)),
    fun k l => ?_, fun k => (block_specialization_iff _).2 fun i => by simpa using sp _ 0, fun k => (block_specialization_iff _).2 fun i => sp _ _,
    fun k => ⟨fun l => by
      simpa only [map_zero, add_zero] using cm _ (fun i => ε i *ᵥ Pi.single l 1) (W k) 0 fun i => by
        rw [exists_integral_commutator_expansion _ _ _ _ (ite_102 i) (ite_101 i), sub_mul, one_mul, ist_101, sub_self, zero_mulVec],
      fun l => cm _ _ _ _ fun i => by rw [exists_integral_commutator_expansion _ _ _ _ (ite_102 i) (ite_102 i), p1, mulVec_zero]⟩,
    block_matrix_pos_def fun i => (hτ i).1.1, (((coefficient_norm_estimate _).1 _ (block_matrix_pos_def fun i => (hτ i).1.1)).2.2.2.2 _).2 ?_⟩, q, q0, PolynomialMatrix_4.up bracket_quadratic_form_le,
    ⟨PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 b (.mul (.measure_singleton_eq_zero derivation_coordinate_eq_sum) (.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations 1 s.1)))), PolynomialMatrix_4.up (PolynomialMatrix_4.valuation_comparison_of_relations b (.add (.measure_singleton_eq_zero s.2.1) (.measure_singleton_eq_zero n.2.1.1))),
      fun k x y => log_height_monomials_le_1 ((rational_matrix_bound.φ (fun i => hs l (fun x => residue_subgroup.pol_100 (b.E 5) (.measure_singleton_eq_zero l) fun z => (he i x z).mul (by
        rw [Pi.single_apply]; exact .computable_ite _ .tendsto_of_flat_valuation_transfer)) s.2.2.1) x y).con_101 b) (PolynomialMatrix_4.up le_rfl),
      fun k x y => log_height_monomials_le_1 ((rational_matrix_bound.φ (fun i => (hs l (fun x => residue_subgroup.pol_100 (b.E 5) (.measure_singleton_eq_zero l) fun z => (rational_matrix_bound.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis (he i) x z).mul
        ((p2 k).1 z).mono) s.2.2.1).add (hs (PolynomialMatrix_4.exists_alg_hom_of_relations 5 (by simpa using s.2.1)) (p2 k).2 s.2.2.2).mono) x y).con_101 b) (PolynomialMatrix_4.up le_rfl)⟩,
    fun y hy v p => ?_⟩
  · rw [cont_diff_at_smul_fderiv_apply fun s => D.L.c k s l, ← map_mul, ← map_mul, ← map_sub]
    refine congrArg _ (funext fun i => (linear_combination_commutator c _ _).symm.trans (congrArg _ ?_))
    rw [exists_integral_commutator_expansion _ _ _ _ (ite_101 i) (ite_101 i), ist_101, ad_eq_structure_matrix, matrix_to_derivation_polynomial, Fintype.linearCombination_apply_single, one_smul, mulVec_single_one]
    rfl
  · rw [local_components_realize_algebra fun i => (hτ i).1.1, sr]
    simp only [normalized_inverse_map _ (Rat.cast : ℚ → ℝ) Rat.cast_zero, ← map_smul, ← map_sum, ← map_add]
    refine congrArg _ (funext fun i => ?_)
    have r : exists_positive_trace_ratio (1 - ε i) = 1 - exists_positive_trace_ratio (ε i) := trace_ratio_one ▸ Matrix.map_sub _ Rat.cast_sub _ _
    simp only [(hτ i).2, Sym_100.B.translation_cocycle_identity, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, show ∀ z w, (real_linear_combination ℚ c z + residue_subspace_element ℚ c w).map Rat.cast =
      real_linear_combination ℝ c (cartier_operator_of_perfect_field z) + residue_subspace_element ℝ c (cartier_operator_of_perfect_field w) from fun z w => (Sym_100.B.to_real_add _ _).trans (congrArg₂ (· + ·) (coe_linear_combination c z) (to_real_residue_subspace c w)), smul_add,
      Finset.sum_add_distrib, ← lifted_matrix_mul_vec, r, map_add]
    simp only [← map_smul, ← map_sum, ← mulVec_smul, ← mulVec_sum, t1, t2, add_assoc]
  · rw [Sym_100.SeparatingFormFamily.lie_representation_of_adjoint_generation, sr, sq, ← map_mul, trace_block_sum, ← smul_eq_mul (q : ℝ), ← dotProduct_smul, ← mulVec_smul, ← h3 y hy v p, mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : exists_positive_trace_ratio (ε i) *ᵥ exists_integral_adjoint_separator c ℝ *ᵥ exists_positive_trace_ratio (ε i) *ᵥ v = exists_integral_adjoint_separator c ℝ *ᵥ exists_positive_trace_ratio (ε i) *ᵥ v := ad_injective_1 D.mem (by
      rw [ad_mul_vec_of_commutes_1 (h1 i).2.1, (h1 i).2.1, ad_mul_vec_of_commutes_1 (separator_commutes_ad c), ad_mul_vec_of_commutes_1 (h1 i).2.1, (h1 i).2.1, mul_assoc, mul_assoc, (h1 i).1])
    rw [Pi.mul_apply, ← theta_leading_coefficient, ← form_mul_separator, ← mulVec_mulVec, ← vecMul_transpose (exists_positive_trace_ratio (ε i)) v, ← dotProduct_mulVec, vecMul_transpose,
      mulVec_mulVec _ _ (scaled_mul_mem_filtration D.L ℝ), endomorphism_commutes_form (h1 i).2.1, ← mulVec_mulVec, e]

end PolynomialMethods.B
