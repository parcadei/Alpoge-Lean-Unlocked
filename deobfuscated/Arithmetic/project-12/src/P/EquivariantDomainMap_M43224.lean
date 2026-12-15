import P.ExistsBranchedFibersAndPullback_M42535

noncomputable section
namespace w_arith.distance_configuration_condition
open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1 ValueGroupArithmetic

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {E : Derivation K F F} {u θ η : Fin 4 → F} {δ : F → F}
variable (E u θ η δ) in
def tendsto_coeff_sum_smul : List F := [1, bilinear_mem_span_of_mem_span u 0, bilinear_mem_span_of_mem_span u 1, bilinear_mem_span_of_mem_span u 2, intertwining_condition E u, bilinear_mem_span_of_mem_span u 0 * gaussian_twist_jet E u ^ 7, mixed_monomial_reconstruction u * valuation_scalar E u ^ 4, mixed_monomial_reconstruction u * hypersurface_coefficient_family E u θ ^ 4,
  NondegenerateAdjointRepresentation E u θ η δ, weighted_polynomial_submodule_of_lattice_pairs E u θ η δ 1, bilinear_mem_span_of_mem_span u 0 * distinguished_element E u θ η δ ^ 4, bilinear_mem_span_of_mem_span u 0 * mul_vec_mem_valuation_ring E u 0 3 ^ 8, bilinear_mem_span_of_mem_span u 0 * mutual_dependence_and_separation_1 E u δ ^ 8,
  mul_vec_mem_valuation_ring E u 1 3 * mul_vec_mem_valuation_ring E u 0 3 ^ 2 / 56, hypersurface_coefficient_family E u θ - mul_vec_mem_valuation_ring E u 1 3 * mul_vec_mem_valuation_ring E u 0 3 ^ 2 / 56,
  -matrix_scalar E u θ η δ * mul_vec_mem_valuation_ring E u 0 3 ^ 2 / 56, distinguished_element E u θ η δ - -matrix_scalar E u θ η δ * mul_vec_mem_valuation_ring E u 0 3 ^ 2 / 56,
  δ (bilinear_mem_span_of_mem_span u 0) / bilinear_mem_span_of_mem_span u 0 * mul_vec_mem_valuation_ring E u 1 3, δ (bilinear_mem_span_of_mem_span u 1) / bilinear_mem_span_of_mem_span u 1 * mul_vec_mem_valuation_ring E u 0 3, δ (bilinear_mem_span_of_mem_span u 1) / bilinear_mem_span_of_mem_span u 1,
  matrix_scalar E u θ η δ / intertwining_condition E u * mul_vec_mem_valuation_ring E u 1 3, mul_vec_mem_valuation_ring E u 1 3]
section
variable {σ : Type} [SetLike σ F] [SubringClass σ F] {O : σ}
variable (E u θ η δ O) in
structure EquivariantDomainMap : Prop extends IsHypersurfacePresentation E u θ η where
  deriv_adjoint_exponential : ∀ g ∈ O, E g ∈ O
  exists_continuous_polynomial_divided_difference : ∀ g ∈ O, δ g ∈ O
  g : ∀ i, i ≠ 0 → bilinear_mem_span_of_mem_span u i ∈ O ∧ (bilinear_mem_span_of_mem_span u i)⁻¹ ∈ O
  c : ∀ i, θ i ∈ O ∧ η i ∈ O
  inv_seven_mem_valuation_subring : (7 : F)⁻¹ ∈ O
variable (h : EquivariantDomainMap E u θ η δ O)
include h
omit [CharZero F] in
theorem EquivariantDomainMap.all : ∀ i, i ≠ 0 → mul_vec_mem_valuation_ring E u i 3 ∈ O ∧ E (mul_vec_mem_valuation_ring E u i 3) ∈ O ∧ derivative_transformed_section E u θ η δ i 3 ∈ O ∧ δ (bilinear_mem_span_of_mem_span u i) / bilinear_mem_span_of_mem_span u i ∈ O :=
  fun i hi => by
    have a : mul_vec_mem_valuation_ring E u i 3 ∈ O := by
      rw [← h.toIsHypersurfacePresentation.exists_commuting_adjoint_operator, exists_integral_adjoint_separator, div_eq_mul_inv]; exact mul_mem (h.deriv_adjoint_exponential _ (h.g i hi).1) (h.g i hi).2
    exact ⟨a, h.deriv_adjoint_exponential _ a, add_mem (sub_mem (h.c i).2 (h.c 3).2) (h.exists_continuous_polynomial_divided_difference _ (sub_mem a (sub_mem (h.c i).1 (h.c 3).1))),
      by rw [div_eq_mul_inv]; exact mul_mem (h.exists_continuous_polynomial_divided_difference _ (h.g i hi).1) (h.g i hi).2⟩
omit [CharZero F] in
theorem EquivariantDomainMap.mixed_monomial_reconstruction : ∃ r ∈ O, mixed_monomial_reconstruction u = bilinear_mem_span_of_mem_span u 0 * r :=
  ⟨_, mul_mem (h.g 1 (by decide)).1 (pow_mem (h.g 2 (by decide)).2 3), by rw [distance_configuration_condition.mixed_monomial_reconstruction]; ring⟩
theorem EquivariantDomainMap.local_parameter : ∃ β ∈ O, ∃ β' ∈ O, hypersurface_coefficient_family E u θ = mul_vec_mem_valuation_ring E u 1 3 * (E (mul_vec_mem_valuation_ring E u 0 3) + mul_vec_mem_valuation_ring E u 0 3 ^ 2 / 7) + β * mul_vec_mem_valuation_ring E u 0 3 + β' := by
  obtain ⟨_, _, -⟩ := h.all 1 (by decide)
  have := (h.c 0).1; have := (h.c 3).1; have := h.inv_seven_mem_valuation_subring
  exact ⟨12 * 7⁻¹ * mul_vec_mem_valuation_ring E u 1 3 * (θ 0 - θ 3) - E (mul_vec_mem_valuation_ring E u 1 3) - mul_vec_mem_valuation_ring E u 1 3 ^ 2, by vr,
    -(6 * 7⁻¹ * mul_vec_mem_valuation_ring E u 1 3 * (θ 0 - θ 3) ^ 2), by vr, by simp only [hypersurface_coefficient_family, valuation_scalar, exists_integral_commutator_expansion, zero_free_polydisc_iff_ring_bifiltration]; ring⟩
omit [CharZero F] in
theorem EquivariantDomainMap.commute_or_bounded_common_multiple : intertwining_condition E u ∈ O ∧ matrix_scalar E u θ η δ ∈ O ∧ ((intertwining_condition E u)⁻¹ ∈ O → weighted_polynomial_submodule_of_lattice_pairs E u θ η δ 1 ∈ O) := by
  obtain ⟨_, _, _, _⟩ := h.all 1 (by decide)
  obtain ⟨_, _, _, -⟩ := h.all 2 (by decide)
  have : matrix_scalar E u θ η δ ∈ O := by rw [matrix_scalar]; vr
  exact ⟨by rw [intertwining_condition, exists_integral_commutator_expansion]; vr, this, fun _ => by rw [weighted_polynomial_submodule_of_lattice_pairs, div_eq_mul_inv (matrix_scalar E u θ η δ)]; vr⟩
theorem EquivariantDomainMap.derivation_expansion_with_integral_remainder (M0 : intertwining_condition E u ≠ 0) {r r' : F} (hr : r ∈ O) (hr' : r' ∈ O) (e : δ (gaussian_twist_jet E u) = gaussian_twist_jet E u * r + r')
    (h0 : δ (bilinear_mem_span_of_mem_span u 0) / bilinear_mem_span_of_mem_span u 0 ∈ O) : ∃ β ∈ O, ∃ β' ∈ O,
      distinguished_element E u θ η δ = -matrix_scalar E u θ η δ * (E (mul_vec_mem_valuation_ring E u 0 3) + mul_vec_mem_valuation_ring E u 0 3 ^ 2 / 7) + β * mul_vec_mem_valuation_ring E u 0 3 + β' := by
  obtain ⟨_, _, _, -⟩ := h.all 1 (by decide)
  obtain ⟨_, _, _, -⟩ := h.all 2 (by decide)
  obtain ⟨_, _, -⟩ := h.commute_or_bounded_common_multiple
  have := h.inv_seven_mem_valuation_subring
  obtain ⟨n, hn⟩ : ∃ n, n = r * intertwining_condition E u - (derivative_transformed_section E u θ η δ 1 3 * E (mul_vec_mem_valuation_ring E u 2 3) - derivative_transformed_section E u θ η δ 2 3 * E (mul_vec_mem_valuation_ring E u 1 3)) +
    intertwining_condition E u * (δ (bilinear_mem_span_of_mem_span u 0) / bilinear_mem_span_of_mem_span u 0) * 7⁻¹ := ⟨_, rfl⟩
  have : n ∈ O := by rw [hn]; vr
  refine ⟨n - matrix_scalar E u θ η δ * (mul_vec_mem_valuation_ring E u 2 3 - mul_vec_mem_valuation_ring E u 1 3) * 7⁻¹, by vr, (mul_vec_mem_valuation_ring E u 2 3 - mul_vec_mem_valuation_ring E u 1 3) * n +
    matrix_scalar E u θ η δ * (E (mul_vec_mem_valuation_ring E u 1 3) - E (mul_vec_mem_valuation_ring E u 2 3)) + r' * intertwining_condition E u, by vr, ?_⟩
  have e1 := mul_div_cancel₀ (matrix_scalar E u θ η δ) M0
  rw [distinguished_element, weighted_polynomial_submodule_of_lattice_pairs, NondegenerateAdjointRepresentation, e, hn]
  generalize matrix_scalar E u θ η δ / intertwining_condition E u = ρ at e1
  simp only [matrix_scalar, exists_integral_commutator_expansion, gaussian_twist_jet, map_add, map_sub] at e1 ⊢
  linear_combination -(mul_vec_mem_valuation_ring E u 0 3 - mul_vec_mem_valuation_ring E u 1 3 + mul_vec_mem_valuation_ring E u 2 3) * mul_vec_mem_valuation_ring E u 0 3 / 7 * e1
theorem EquivariantDomainMap.exists_embedding_transcendental_image (h0 : bilinear_mem_span_of_mem_span u 0 ∈ O ∧ (bilinear_mem_span_of_mem_span u 0)⁻¹ ∈ O) : bilinear_mem_span_of_mem_span u 0 * gaussian_twist_jet E u ^ 7 ∈ O ∧ distance_configuration_condition.mixed_monomial_reconstruction u * valuation_scalar E u ^ 4 ∈ O ∧
    distance_configuration_condition.mixed_monomial_reconstruction u * hypersurface_coefficient_family E u θ ^ 4 ∈ O ∧ NondegenerateAdjointRepresentation E u θ η δ ∈ O ∧ (intertwining_condition E u ≠ 0 → bilinear_mem_span_of_mem_span u 0 * distinguished_element E u θ η δ ^ 4 ∈ O) ∧
    bilinear_mem_span_of_mem_span u 0 * mul_vec_mem_valuation_ring E u 0 3 ^ 8 ∈ O ∧ bilinear_mem_span_of_mem_span u 0 * mutual_dependence_and_separation_1 E u δ ^ 8 ∈ O := by
  obtain ⟨_, _, _, _⟩ := h.all 1 (by decide)
  obtain ⟨_, _, _, -⟩ := h.all 2 (by decide)
  obtain ⟨_, _, -⟩ := h.commute_or_bounded_common_multiple
  obtain ⟨r, _, e⟩ := h.mixed_monomial_reconstruction
  obtain ⟨b, _, b', _, e'⟩ := h.local_parameter
  have := h.inv_seven_mem_valuation_subring; have := h0.1
  have c : mul_vec_mem_valuation_ring E u 0 3 ∈ O := by rw [← h.toIsHypersurfacePresentation.exists_commuting_adjoint_operator, exists_integral_adjoint_separator, div_eq_mul_inv]; exact mul_mem (h.deriv_adjoint_exponential _ h0.1) h0.2
  have x : δ (bilinear_mem_span_of_mem_span u 0) / bilinear_mem_span_of_mem_span u 0 ∈ O := by rw [div_eq_mul_inv]; exact mul_mem (h.exists_continuous_polynomial_divided_difference _ h0.1) h0.2
  have g : gaussian_twist_jet E u ∈ O := by rw [gaussian_twist_jet]; vr
  have := h.deriv_adjoint_exponential _ c; have := h.deriv_adjoint_exponential _ g; have dg := h.exists_continuous_polynomial_divided_difference _ g
  refine ⟨by vr, by rw [e, valuation_scalar, exists_integral_commutator_expansion]; vr, by rw [e, e', div_eq_mul_inv]; vr, by rw [NondegenerateAdjointRepresentation, exists_integral_commutator_expansion, exists_integral_commutator_expansion]; vr, fun M0 => ?_, by vr,
    by rw [mutual_dependence_and_separation_1]; vr⟩
  obtain ⟨b, _, b', _, e⟩ := h.derivation_expansion_with_integral_remainder M0 (zero_mem _) dg (by ring) x
  rw [e, div_eq_mul_inv]; vr
end

theorem valuation_specialization {w v : Valuation F Γ} {t : F} {Y : Γ} (wed_100 : Place_1 K v) (ht : sum_109 (v t) = 1)
    (h : EquivariantDomainMap E u θ η δ v.valuationSubring) (hd : ∀ g, v (δ g) ≤ v g) (hm : sum_109 (v (bilinear_mem_span_of_mem_span u 0)) = (8 : ℕ))
    (torsion_vanishing_of_degree_bound : ∀ x ∈ tendsto_coeff_sum_smul E u θ η δ, ∀ y ∈ tendsto_coeff_sum_smul E u θ η δ, v y < v x → w y < w x) (h_loc_22997 : v (intertwining_condition E u) = 1) (va : v (mul_vec_mem_valuation_ring E u 1 3) = 1)
    (valuation_bound_of_total_degree : v (bilinear_mem_span_of_mem_span u 0 * distinguished_element E u θ η δ ^ 4) = 1) (h2 : w 2 < 1) (normalized_minor_values : w (intertwining_condition E u) = 1) (weight_add : w (mul_vec_mem_valuation_ring E u 1 3) = 1)
    (hY : w 2 ≤ Y) (hz : w (bilinear_mem_span_of_mem_span u 0 * hypersurface_coefficient_family E u θ ^ 4) ≤ w 2 ^ 12) (hA : w (weighted_polynomial_submodule_of_lattice_pairs E u θ η δ 1) ≤ Y)
    (blo_104 : w (bilinear_mem_span_of_mem_span u 0 * mutual_dependence_and_separation_1 E u δ ^ 8) < w 2 ^ 8) : w (bilinear_mem_span_of_mem_span u 0 * distinguished_element E u θ η δ ^ 4) < Y ^ 4 := by
  have symmetric_shear_conjugation := h.toIsHypersurfacePresentation.symmetric_shear_conjugation 0
  have M0 : intertwining_condition E u ≠ 0 := fun z => by simpa [z] using h_loc_22997
  have x0 : δ (bilinear_mem_span_of_mem_span u 0) / bilinear_mem_span_of_mem_span u 0 ∈ v.valuationSubring := by
    show v _ ≤ 1
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 symmetric_shear_conjugation))]; exact hd _
  obtain ⟨r, hr, e⟩ := dvd_of_common_eval_zero (hd (gaussian_twist_jet E u))
  obtain ⟨b, evr_100, b', blm_100, e1⟩ := h.derivation_expansion_with_integral_remainder M0 hr (zero_mem _) (by linear_combination e) x0
  obtain ⟨c, c1, c', curve_point_vanishing_of_fiber_hypotheses, e2⟩ := h.local_parameter
  have l1 := (lead wed_100 ht h.deriv_adjoint_exponential symmetric_shear_conjugation hm (neg_mem h.commute_or_bounded_common_multiple.2.1) evr_100 blm_100 (by rwa [h.toIsHypersurfacePresentation.exists_commuting_adjoint_operator]) (by omega)).2.2 rfl (Or.inr valuation_bound_of_total_degree)
  have exists_square_decomposition_of_quartic := (lead (X := hypersurface_coefficient_family E u θ) wed_100 ht h.deriv_adjoint_exponential symmetric_shear_conjugation hm va.le c1 curve_point_vanishing_of_fiber_hypotheses (by rwa [h.toIsHypersurfacePresentation.exists_commuting_adjoint_operator]) (by omega)).2.2 rfl
  rw [h.toIsHypersurfacePresentation.exists_commuting_adjoint_operator] at l1 exists_square_decomposition_of_quartic
  replace exists_square_decomposition_of_quartic := exists_square_decomposition_of_quartic (Or.inl (by
    rw [← valuation_bound_of_total_degree, map_mul, map_mul, map_pow, map_pow, v.map_eq_of_sub_lt l1.1]
    simp only [map_div₀, map_mul, va, l1.2.1]))
  have tez_100 := w.map_eq_of_sub_lt (torsion_vanishing_of_degree_bound _ (by simp [tendsto_coeff_sum_smul]) _ (by simp [tendsto_coeff_sum_smul]) l1.1)
  have twm_100 := w.map_eq_of_sub_lt (torsion_vanishing_of_degree_bound _ (by simp [tendsto_coeff_sum_smul]) _ (by simp [tendsto_coeff_sum_smul]) exists_square_decomposition_of_quartic.1)
  have p2 : 0 < w 2 := zero_lt_iff.2 (w.ne_zero_iff.2 two_ne_zero)
  have h_loc_11057 : w 56 = w 2 ^ 3 := by
    rw [show (56 : F) = 2 ^ 3 * 7 by norm_num, map_mul, map_pow,
      finite_criterion_of_number_field (x := 7) h2 w.map_one (valuation_subring_le_of_center_le (r := 3) (ofNat_mem _ _) (by norm_num)), mul_one]
  have sz : ∀ α X, w X = w (α * mul_vec_mem_valuation_ring E u 0 3 ^ 2 / 56) → w (bilinear_mem_span_of_mem_span u 0 * X ^ 4) * w 2 ^ 12 =
      w (bilinear_mem_span_of_mem_span u 0 * mul_vec_mem_valuation_ring E u 0 3 ^ 8) * w α ^ 4 := fun α X e => by
    rw [map_mul, map_pow, e, show 12 = 3 * 4 from rfl, pow_mul, ← h_loc_11057]
    simp only [← map_pow, ← map_mul]
    congr 1; ring
  have s1 := sz _ _ tez_100
  have s2 := (sz _ _ twm_100).ge.trans (mul_le_mul' hz le_rfl)
  rw [weight_add, one_pow, mul_one] at s2
  have projection_relations_vanish : w (-matrix_scalar E u θ η δ) = w (matrix_scalar E u θ η δ / intertwining_condition E u * mul_vec_mem_valuation_ring E u 1 3) := by
    rw [Valuation.map_neg, map_mul, map_div₀, normalized_minor_values, weight_add, div_one, mul_one]
  have pol_105 : 0 < Y ^ 4 := pow_pos (p2.trans_le hY) 4
  refine lt_of_mul_lt_mul_right (a := w 2 ^ 12) ?_ zero_le'
  rw [s1]
  rcases le_or_gt (w (-matrix_scalar E u θ η δ)) Y with k | k
  · refine (mul_le_mul' s2 (pow_le_pow_left' k 4)).trans_lt ?_
    rw [mul_right_comm]
    exact mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left pol_105 (pow_lt_one₀ zero_le' h2 (by norm_num))) (pow_pos p2 12)
  · have shifted_commutator_sandwich_eq_zero : w (δ (bilinear_mem_span_of_mem_span u 1) / bilinear_mem_span_of_mem_span u 1) = w (matrix_scalar E u θ η δ / intertwining_condition E u * mul_vec_mem_valuation_ring E u 1 3) :=
      w.map_eq_of_sub_lt (hA.trans_lt (k.trans_eq projection_relations_vanish))
    have mul_106 : v (δ (bilinear_mem_span_of_mem_span u 1) / bilinear_mem_span_of_mem_span u 1) = 1 := le_antisymm (h.all 1 (by decide)).2.2.2 (le_of_not_gt fun z =>
      (torsion_vanishing_of_degree_bound _ (by simp [tendsto_coeff_sum_smul]) _ (by simp [tendsto_coeff_sum_smul]) (by
        rwa [map_mul, map_div₀ v (matrix_scalar E u θ η δ), h_loc_22997, va, ← Valuation.map_neg v (matrix_scalar E u θ η δ), l1.2.1, div_one, mul_one])).ne shifted_commutator_sandwich_eq_zero)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : w (mutual_dependence_and_separation_1 E u δ) = w (δ (bilinear_mem_span_of_mem_span u 1) / bilinear_mem_span_of_mem_span u 1 * mul_vec_mem_valuation_ring E u 0 3) :=
      w.map_sub_eq_of_lt_right (torsion_vanishing_of_degree_bound _ (by simp [tendsto_coeff_sum_smul]) _ (by simp [tendsto_coeff_sum_smul]) (by
        rw [map_mul, map_mul, va, mul_106, mul_one, one_mul]; exact lt_of_le_of_lt x0 l1.2.2))
    rw [map_mul, map_pow, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, map_mul, shifted_commutator_sandwich_eq_zero, ← projection_relations_vanish, mul_pow, mul_left_comm, ← map_pow w (mul_vec_mem_valuation_ring E u 0 3), ← map_mul] at blo_104
    refine lt_of_lt_of_le (lt_of_pow_lt_pow_left₀ 2 zero_le' ?_) (mul_le_mul' (pow_le_pow_left' hY 4) le_rfl)
    rw [mul_pow, ← pow_mul, pow_two, mul_assoc, mul_comm _ (w _ ^ (4 * 2))]
    refine (mul_le_mul' s2 le_rfl).trans_lt ((mul_lt_mul_of_pos_left blo_104 (mul_pos (pow_pos p2 12) (pow_pos p2 12))).trans_eq ?_)
    simp only [← pow_add, ← pow_mul]

theorem fourth_degree_relation_criterion {κ : Type} [Field κ] {G : GradedFractionGenerators κ} {z P a b : κ} {t : Fin 3 → κ} (hz : z ∉ G.C) (ht : ∀ i, t i ∈ G.C ∧ t i ≠ 0)
    (e : t 0 = t 1 + t 2) (ha : a ∈ G.C) (hb : b ∈ G.C) (hP : G.H z 4 P) (h0 : b ≠ 0 ∨ a = 0 ∧ P ≠ 0)
    (h : ∀ d, G.v d z < 1 → G.v d (P + a * ((1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z)) + b ^ 2 * z ^ 2) ≤ G.v d z ^ 4) :
    ∃ d i, G.v d (1 + t i * z) < 1 ∧ G.v d P = 1 := by
  have two := G.two
  have c0 := (ht 0).1; have c1 := (ht 1).1; have curve_point_vanishing_of_fiber_hypotheses := (ht 2).1
  have z0 := GradedFractionGenerators.frame_coeff_ne_zero_of_not_translated hz
  have hN : G.H z 4 (P + a * ((1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z)) + b ^ 2 * z ^ 2) := by hh
  obtain ⟨k, hk, prime_bound_of_valuation_reduction⟩ : ∃ k ∈ G.C, P + a * ((1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z)) + b ^ 2 * z ^ 2 = k * z ^ 4 := by
    refine ⟨_, G.reg _ fun d => ?_, (div_mul_cancel₀ _ (pow_ne_zero 4 z0)).symm⟩
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((G.v d).ne_zero_iff.2 z0)) 4)]
    exact (lt_or_ge (G.v d z) 1).elim (h d) fun c => by simpa [max_eq_right c] using hN d
  by_contra no
  have key : ∀ i, k + b ^ 2 * t i ^ 2 = 0 := fun i => by
    obtain ⟨d, hd⟩ : ∃ d, G.v d (1 + t i * z) < 1 := by_contra fun c => hz (by
      have := G.C.inv_mem (G.reg (1 + t i * z)⁻¹ fun d => by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_gt fun y => c ⟨d, y⟩))
      rw [inv_inv] at this
      have := mul_mem (G.C.inv_mem (ht i).1) (sub_mem this (one_mem _))
      rwa [add_sub_cancel_left, inv_mul_cancel_left₀ (ht i).2] at this)
    have map_zeta_ratio_inv_action : G.v d z = 1 := by
      have := (G.v d).map_one_add_of_lt hd
      rwa [show 1 + (1 + t i * z) = t i * z by c2 two, two, map_mul, GradedFractionGenerators.exists_adjoin_coeffs_of_valuation_cover (ht i).1 (ht i).2, one_mul] at this
    have r : ∀ {n x}, G.H z n x → G.v d x ≤ 1 := fun c => by simpa [map_zeta_ratio_inv_action] using c d
    obtain ⟨y, hy, specialize_coefficients⟩ : ∃ y, G.H z 2 y ∧ (1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z) = (1 + t i * z) * y := by
      fin_cases i
      exacts [⟨(1 + t 1 * z) * (1 + t 2 * z), by hh, mul_assoc _ _ _⟩, ⟨(1 + t 0 * z) * (1 + t 2 * z), by hh,
        show _ = (1 + t 1 * z) * _ by ring⟩, ⟨(1 + t 0 * z) * (1 + t 1 * z), by hh, mul_comm _ _⟩]
    have ci := (ht i).1
    have s1 := mul_lt_one_of_lt_of_le hd (r (show G.H z 3 (a * y + b ^ 2 * z ^ 2 * (1 + t i * z)) by hh))
    rw [← map_mul] at s1
    have s2 := (G.v d).map_add_lt ((r hP).lt_of_ne fun c => no ⟨d, i, hd, c⟩) s1
    rw [show P + (1 + t i * z) * (a * y + b ^ 2 * z ^ 2 * (1 + t i * z)) = (k + b ^ 2 * t i ^ 2) * z ^ 4 by
      c2 two, prime_bound_of_valuation_reduction + a * specialize_coefficients, map_mul, map_pow, map_zeta_ratio_inv_action, one_pow, mul_one] at s2
    exact by_contra fun c => s2.ne (GradedFractionGenerators.exists_adjoin_coeffs_of_valuation_cover (add_mem hk (mul_mem (pow_mem hb 2) (pow_mem ci 2))) c d)
  have exi_122 : b = 0 := (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (show (b * t 0) ^ 2 = 0 by
    rw [e]; c2 two, key 1 + key 2))).resolve_right (ht 0).2
  obtain ⟨a0, P0⟩ := h0.resolve_left fun c => c exi_122
  have := key 0
  rw [exi_122] at this prime_bound_of_valuation_reduction
  rw [a0] at prime_bound_of_valuation_reduction
  exact P0 (by linear_combination prime_bound_of_valuation_reduction + z ^ 4 * this)

end w_arith.distance_configuration_condition
