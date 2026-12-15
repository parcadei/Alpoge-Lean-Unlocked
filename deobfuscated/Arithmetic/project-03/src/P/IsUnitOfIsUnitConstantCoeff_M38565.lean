module
public import P.ExistsAlgClosedValuationExtension_M90671

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2 number_field_polynomial_2

section h_arg_1075

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

private theorem polynomial_step_eq_self_of_disjoint_support (n : ι) (E : MvPolynomial ι ℤ)
    (h : ∀ m ∈ E.support, ∀ i ∈ m.support, ¬ T i) : polynomial_condition_succ T n E = E := by
  have h0 : ∀ m ∈ E.support, multiindex_size T m = 0 := by
    intro m hm
    simp only [multiindex_size, Finsupp.sum]
    exact Finset.sum_eq_zero fun i hi => by simp [h m hm i hi]
  have hsup : E.support.sup (multiindex_size T) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (h0 m hm).le)
  unfold polynomial_condition_succ
  conv_rhs => rw [E.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hsup, h0 m hm, Nat.sub_zero, Finsupp.single_zero, add_zero]

private theorem aeval_succ_eq_pow_mul {R : Type} [CommRing R] (n : ι) (E : MvPolynomial ι ℤ)
    (y z : ι → R) (u : Rˣ) (hn : y n = u)
    (hz : ∀ m ∈ E.support, ∀ i ∈ m.support, z i = if T i then y i * ↑u⁻¹ else y i) :
    aeval y (polynomial_condition_succ T n E) = (u : R) ^ (E.support.sup (multiindex_size T)) * aeval z E := by
  have hE : aeval z E = ∑ m ∈ E.support, aeval z (monomial m (E.coeff m)) := by
    conv_lhs => rw [E.as_sum]
    rw [map_sum]
  unfold polynomial_condition_succ
  rw [hE, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : multiindex_size T m ≤ E.support.sup (multiindex_size T) := Finset.le_sup hm
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun i k => y i ^ k) (pow_zero _), hn]
  have height_bound_prod : (m.prod fun i k => z i ^ k) =
      (m.prod fun i k => y i ^ k) * (↑u⁻¹ : R) ^ multiindex_size T m := by
    simp only [multiindex_size, Finsupp.prod, Finsupp.sum]
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hz m hm i hi]
    split_ifs <;> simp [mul_pow]
  rw [height_bound_prod]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, Nat.add_sub_cancel_left, pow_add]
  have hu : (u : R) ^ multiindex_size T m * (↑u⁻¹ : R) ^ multiindex_size T m = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  linear_combination (-(algebraMap ℤ R (E.coeff m) * (m.prod fun i k => y i ^ k) *
    (u : R) ^ k)) * hu

end h_arg_1075

section h_arg_6098

open Polynomial

variable {R R' : Type} [CommRing R] [CommRing R']

private theorem truncated_coeff_map (f : R →+* R') {c : R[X]} (hc : c.Monic) (d : ℕ) (h : R[X])
    (i : Fin d) : truncated_coefficient_vector (c.map f) d (h.map f) i = f (truncated_coefficient_vector c d h i) := by
  simp [truncated_coefficient_vector, ← Polynomial.map_modByMonic f hc, Polynomial.coeff_map]

private theorem weighted_coeff_map (f : R →+* R') {c : R[X]} (hc : c.Monic) (d : ℕ) (h : R[X]) :
    weighted_coeff (c.map f) d (h.map f) = f (weighted_coeff c d h) := by
  rw [weighted_coeff, weighted_coeff, RingHom.map_det]
  congr 1
  ext i j
  have : (Polynomial.X ^ (j : ℕ) * h.map f) = (Polynomial.X ^ (j : ℕ) * h).map f := by simp
  simp only [polynomial_multiplication_matrix, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [this, truncated_coeff_map f hc]

private theorem degree_pos_of_monic_root [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · rw [eq_one_of_monic_natDegree_zero hc (hd.trans h0), eval_one] at hr
    exact absurd hr one_ne_zero
  · exact h0

private theorem eval_eq_sum_truncated_coefficients [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) (h : R[X]) :
    h.eval r = ∑ i : Fin d, truncated_coefficient_vector c d h i * r ^ (i : ℕ) := by
  have has_matrix_derivative_at_ratio := degree_pos_of_monic_root hc hd hr
  have h1 : h.eval r = (h %ₘ c).eval r := by
    conv_lhs => rw [← modByMonic_add_div h c]
    simp [hr]
  have hc1 : c ≠ 1 := by
    rintro rfl
    simp at hd
    omega
  have exists_weighted_homogeneous_monic_relation : (h %ₘ c).natDegree < d := hd ▸ natDegree_modByMonic_lt h hc hc1
  rw [h1, eval_eq_sum_range' exists_weighted_homogeneous_monic_relation, Finset.sum_range]
  rfl

private theorem is_unit_eval_of_weighted_coeff [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) (h : R[X])
    (hN : IsUnit (weighted_coeff c d h)) : IsUnit (h.eval r) := by
  have has_matrix_derivative_at_ratio := degree_pos_of_monic_root hc hd hr
  let M := polynomial_multiplication_matrix c d h
  let e : Fin d → R := fun i => if (i : ℕ) = 0 then 1 else 0
  let v := Matrix.mulVec M⁻¹ e
  have wed_100 : Matrix.mulVec M v = e := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hN, Matrix.one_mulVec]
  let g : R[X] := ∑ j : Fin d, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)
  have hj : ∀ j : Fin d,
      (Polynomial.X ^ (j : ℕ) * h).eval r = ∑ i : Fin d, M i j * r ^ (i : ℕ) :=
    fun j => eval_eq_sum_truncated_coefficients hc hd hr _
  suffices key : g.eval r * h.eval r = 1 from
    ⟨⟨h.eval r, g.eval r, by rw [mul_comm]; exact key, key⟩, rfl⟩
  calc g.eval r * h.eval r = ∑ j : Fin d, v j * (Polynomial.X ^ (j : ℕ) * h).eval r := by
        simp [g, eval_finsetSum, Finset.sum_mul, mul_assoc]
    _ = ∑ j : Fin d, v j * ∑ i : Fin d, M i j * r ^ (i : ℕ) := by simp_rw [hj]
    _ = ∑ i : Fin d, r ^ (i : ℕ) * Matrix.mulVec M v i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = 1 := by
        rw [wed_100, Finset.sum_eq_single ⟨0, has_matrix_derivative_at_ratio⟩]
        · simp [e]
        · intro i _ hi
          have : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
          simp [e, this]
        · simp

private theorem eval_zero_of_truncated_coeffs_zero [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) (h : R[X])
    (h0 : ∀ i, truncated_coefficient_vector c d h i = 0) : h.eval r = 0 := by
  rw [eval_eq_sum_truncated_coefficients hc hd hr]
  simp [h0]

end h_arg_6098

section PrimeFamilyCompatibility

variable {𝒞 : Cone} {d₀ d' : ℕ}

private def extension_endomorphism : indexed_int_mv_polynomial 𝒞 d₀ d' →+* indexed_int_mv_polynomial 𝒞 d₀ d' :=
  (aeval fun t : number_field_polynomial_2 𝒞 d₀ d' =>
    if has_boolean_tag true t then (X t : indexed_int_mv_polynomial 𝒞 d₀ d') else 0).toRingHom

@[simp] private theorem tagged_variable_image (t : number_field_polynomial_2 𝒞 d₀ d') :
    extension_endomorphism (X t) = if has_boolean_tag true t then (X t : indexed_int_mv_polynomial 𝒞 d₀ d') else 0 := by
  simp [extension_endomorphism]

private theorem support_tag_of_projection_fixed {E : indexed_int_mv_polynomial 𝒞 d₀ d'} (hE : extension_endomorphism E = E) :
    ∀ m ∈ E.support, ∀ i ∈ m.support, has_boolean_tag true i := by
  have hmem : E ∈ supported ℤ {t : number_field_polynomial_2 𝒞 d₀ d' | has_boolean_tag true t} := by
    rw [← hE, supported_eq_adjoin_X]
    have h1 : extension_endomorphism E ∈ (aeval fun t : number_field_polynomial_2 𝒞 d₀ d' =>
        if has_boolean_tag true t then (X t : indexed_int_mv_polynomial 𝒞 d₀ d') else 0).range := ⟨E, rfl⟩
    rw [← Algebra.adjoin_range_eq_range_aeval] at h1
    refine Algebra.adjoin_le ?_ h1
    rintro _ ⟨t, rfl⟩
    dsimp only
    split_ifs with ht
    · exact Algebra.subset_adjoin ⟨t, ht, rfl⟩
    · exact Subalgebra.zero_mem _
  intro m hm i hi
  exact (mem_supported.1 hmem) ((mem_vars_iff_mem_support i).2 ⟨m, hm, hi⟩)

private theorem not_right_left_right {t : number_field_polynomial_2 𝒞 d₀ d'} (ht : has_boolean_tag true t) :
    ¬ is_right_left_right t := by
  rcases t with ⟨c, s⟩ | s <;> simp_all [has_boolean_tag, is_right_left_right]

private theorem not_tagged_false {t : number_field_polynomial_2 𝒞 d₀ d'} (ht : has_boolean_tag true t) :
    ¬ has_boolean_tag false t := by
  rcases t with ⟨c, _ | s⟩ | s <;> simp_all [has_boolean_tag]

private theorem branch_polynomial_eq (c : Bool) :
    (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic ∧
      (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree = d' := by
  have h := Polynomial.degree_sum_fin_lt fun k : Fin d' => (X (block_coordinate_poly c k) : indexed_int_mv_polynomial 𝒞 d₀ d')
  refine ⟨Polynomial.monic_X_pow_add h, ?_⟩
  rw [branch_polynomial, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.natDegree_X_pow]

private theorem map_branch_polynomial_eq_minpoly :
    (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map extension_endomorphism = branch_polynomial true := by
  simp [branch_polynomial, Polynomial.map_sum, has_boolean_tag, block_coordinate_poly]

private theorem branch_polynomial_identity :
    (branch_polynomial_1 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map extension_endomorphism = branch_polynomial_1 true := by
  simp [branch_polynomial_1, polynomial_of_vector_1, Polynomial.map_sum, has_boolean_tag, indexed_field_polynomial]

private theorem frame_coordinate_identity (v : 𝒞.θ ⊕ 𝒞.η) :
    (frame_rank_coordinates (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true v).map extension_endomorphism = frame_rank_coordinates true v := by
  rcases v with a | j
  · simp [frame_rank_coordinates, extension_coordinate_polynomial, Polynomial.map_sum, branch_polynomial_identity, has_boolean_tag, number_field_coordinate]
  · simp [frame_rank_coordinates, polynomial_of_vector_1, Polynomial.map_sum, has_boolean_tag, paired_polynomial_variable]

private theorem aeval_frame_coordinates_1 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    (aeval (frame_rank_coordinates (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) G).map extension_endomorphism =
      aeval (frame_rank_coordinates true) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G H hG hH => simp [Polynomial.map_add, hG, hH]
  | mul_X G v hG => simp [Polynomial.map_mul, hG, frame_coordinate_identity]

private theorem projection_truncated_branch_coeff (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (k : Fin d') :
    extension_endomorphism (truncated_coefficient_vector (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (frame_rank_coordinates true) G) k) =
      truncated_coefficient_vector (branch_polynomial true) d' (aeval (frame_rank_coordinates true) G) k := by
  rw [← truncated_coeff_map _ (branch_polynomial_eq true).1, map_branch_polynomial_eq_minpoly, aeval_frame_coordinates_1]

private theorem projection_weighted_branch_coeff (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    extension_endomorphism (weighted_coeff (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (frame_rank_coordinates true) G)) = weighted_coeff (branch_polynomial true) d' (aeval (frame_rank_coordinates true) G) := by
  rw [← weighted_coeff_map _ (branch_polynomial_eq true).1, map_branch_polynomial_eq_minpoly, aeval_frame_coordinates_1]

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem aeval_frame_coordinates (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (ρ : WittVector p S)
    (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    aeval (lift_witt_coordinates true x ρ) G = ((aeval (frame_rank_coordinates true) G).map (witt_eval_hom x)).eval ρ := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G H hG hH => simp [hG, hH]
  | mul_X G v hG => simp [hG, lift_witt_coordinates]

private theorem witt_unit_power_factor (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (u : (WittVector p S)ˣ)
    (hu : x (den true) = u) (E : indexed_int_mv_polynomial 𝒞 d₀ d') (hE : extension_endomorphism E = E) :
    aeval x (transform_polynomial E) =
      (u : WittVector p S) ^ (E.support.sup (multiindex_size (has_boolean_tag true))) *
        witt_eval_hom x E := by
  have wed_100 := support_tag_of_projection_fixed hE
  unfold transform_polynomial
  rw [polynomial_step_eq_self_of_disjoint_support is_right_left_right auxiliary_number_field_polynomial E fun m hm i hi => not_right_left_right (wed_100 m hm i hi),
    polynomial_step_eq_self_of_disjoint_support (has_boolean_tag false) (den false) E
      fun m hm i hi => not_tagged_false (wed_100 m hm i hi),
    aeval_succ_eq_pow_mul (has_boolean_tag true) (den true) E x (polynomial_witt_coordinate x) u hu]
  · congr 1
  · intro m hm i hi
    have hi' := wed_100 m hm i hi
    simp [polynomial_witt_coordinate, hi', hu]

end PrimeFamilyCompatibility

private theorem is_unit_of_is_unit_constant_coeff {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    [CharP S p] (w : WittVector p S) (h : IsUnit (w.coeff 0)) : IsUnit w := by
  obtain ⟨a, ha⟩ := h
  exact ⟨WittVector.mkUnit ha.symm, WittVector.coe_mkUnit ha.symm⟩

private theorem aeval_zero_of_zero_on_generators (𝒞 : Cone) {R : Type} [CommRing R]
    (y : 𝒞.θ ⊕ 𝒞.η → R) (h : ∀ G ∈ 𝒞.defining_polynomials, aeval y G = 0) : ∀ G ∈ 𝒞.I, aeval y G = 0 := by
  intro G hG
  have hlo_136 : Submodule.span _ (𝒞.defining_polynomials : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I :=
    Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  rw [← hlo_136] at hG
  have hle : Ideal.span (𝒞.defining_polynomials : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) ≤
      RingHom.ker (aeval y).toRingHom :=
    Ideal.span_le.2 fun G hG => by simpa using h G hG
  simpa using hle hG

theorem prime_ring_statement : number_field_extension_condition_145 := by
  intro 𝒞 d₀ d' g α p _ S _ _ x ρ h_loc_5482 hden hΔ hρ
  rcases subsingleton_or_nontrivial S with _ | _
  · have : Subsingleton (WittVector p S) :=
      ⟨fun a b => WittVector.ext fun _ => Subsingleton.elim _ _⟩
    exact ⟨fun G _ => Subsingleton.elim _ _, α, isUnit_of_subsingleton _⟩
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
  have : Nontrivial (WittVector p S) :=
    ⟨⟨0, 1, fun h => by simpa using congrArg (fun w : WittVector p S => w.coeff 0) h⟩⟩
  obtain ⟨u, hu⟩ := is_unit_of_is_unit_constant_coeff _ hden
  have hc := branch_polynomial_eq (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true
  have h_loc_9882 : ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (witt_eval_hom x)).Monic :=
    hc.1.map _
  have h_loc_19202 : ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (witt_eval_hom x)).natDegree = d' := by
    rw [hc.1.natDegree_map, hc.2]
  refine ⟨aeval_zero_of_zero_on_generators 𝒞 _ fun G hG => ?_, α, ?_⟩
  · have h0 : ∀ k : Fin d', truncated_coefficient_vector ((branch_polynomial true).map (witt_eval_hom x)) d'
        ((aeval (frame_rank_coordinates (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) G).map (witt_eval_hom x)) k = 0 := by
      intro k
      have h1 := h_loc_5482 (Sum.inr (Sum.inl (⟨G, hG⟩, k)))
      have h2 : polynomial_block_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g true
          (Sum.inr (Sum.inl (⟨G, hG⟩, k))) =
          truncated_coefficient_vector (branch_polynomial true) d' (aeval (frame_rank_coordinates true) G) k := rfl
      rw [h2, witt_unit_power_factor x u hu.symm _ (projection_truncated_branch_coeff G k)] at h1
      rw [truncated_coeff_map _ hc.1]
      exact ((u ^ _).isUnit.mul_right_eq_zero).1 (by simpa using h1)
    rw [aeval_frame_coordinates]
    exact eval_zero_of_truncated_coeffs_zero h_loc_9882 h_loc_19202 hρ _ h0
  · have hW := is_unit_of_is_unit_constant_coeff _ hΔ
    rw [witt_unit_power_factor x u hu.symm _ (projection_weighted_branch_coeff _)] at hW
    have hN := isUnit_of_mul_isUnit_right hW
    rw [← weighted_coeff_map _ hc.1] at hN
    have h4 := is_unit_eval_of_weighted_coeff h_loc_9882 h_loc_19202 hρ _ hN
    rw [aeval_frame_coordinates]
    exact h4.map (WittVector.constantCoeff (p := p) (R := S))

end w_arith.AbelianHeights_1
