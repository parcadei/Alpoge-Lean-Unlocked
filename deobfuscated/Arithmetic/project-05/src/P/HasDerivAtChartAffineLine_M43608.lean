module
public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open Polynomial IntermediateField

namespace valuation_bound_of_frame

section h_arg_10255
variable {K L : Type} [Field K] [Field L]

theorem valuation_aeval_lt_one_iff_mem_span (O : ValuationSubring K) (z : K) : O.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ O := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [← ValuationSubring.valuation_le_one_iff, not_le,
      Valuation.one_lt_val_iff _ (inv_ne_zero hz),
      inv_inv]
    simp [hz]

theorem valuation_eq_one_iff_1 (O : ValuationSubring K) (z : K) :
    O.valuation z = 1 ↔ z ∈ O ∧ ¬ O.valuation z < 1 := by
  rw [← ValuationSubring.valuation_le_one_iff, not_lt, le_antisymm_iff]

variable {O : ValuationSubring K} {O' : ValuationSubring L} {g : K →+* L}

theorem comap_valuation_lt_one_iff_map_lt_one_1 (h : O'.comap g = O) (z : K) : O'.valuation (g z) < 1 ↔ O.valuation z < 1 := by
  rw [valuation_aeval_lt_one_iff_mem_span, valuation_aeval_lt_one_iff_mem_span, ← h, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem valuation_map_eq_one_iff (h : O'.comap g = O) (z : K) : O'.valuation (g z) = 1 ↔ O.valuation z = 1 := by
  rw [valuation_eq_one_iff_1, valuation_eq_one_iff_1, comap_valuation_lt_one_iff_map_lt_one_1 h, ← h, ValuationSubring.mem_comap]

theorem comap_ne_top_of_algebraic (h : O'.comap g = O) (hO : O ≠ ⊤) : O' ≠ ⊤ := by
  rintro rfl
  apply hO
  rw [← h]
  ext z
  simp

theorem valuation_sub_lt_one_of_lt_one {x y : K} (hx : O.valuation x < 1) (hy : O.valuation y < 1) :
    O.valuation (x - y) < 1 := by
  rw [sub_eq_add_neg]
  exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])

theorem valuation_mul_lt_one_of_mem {x y : K} (hx : x ∈ O) (hy : O.valuation y < 1) : O.valuation (x * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt
    (mul_le_of_le_one_left' ((ValuationSubring.valuation_le_one_iff _ _).mpr hx)) hy

theorem mem_valuation_subring_of_generators (p : K[X]) (hp : p.Monic) (hc : ∀ n, p.coeff n ∈ O) {z : K}
    (hz : p.eval z = 0) :
    z ∈ O := by
  have hl : p ∈ lifts (algebraMap O K) := (lifts_iff_coeff_lifts p).mpr fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hm⟩ := lifts_and_natDegree_eq_and_monic hl hp
  have hi : IsIntegral O z := ⟨q, hm, by rw [← eval_map, hq, hz]⟩
  obtain ⟨r, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K)).mp hi
  exact r.2

end h_arg_10255

section indexed_field_extension_principle
variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {O : ValuationSubring K}

theorem independent_triple_mem {z : K} (hz : IndependentTriple O z) : z ∈ O := by
  have := hz X X_ne_zero
  rw [aeval_X] at this
  rw [← ValuationSubring.valuation_le_one_iff]
  exact this.le

theorem rat_cast_mem_of_independent_triple {z : K} (hz : IndependentTriple O z) (q : ℚ) : (q : K) ∈ O := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have := hz (C q) (C_ne_zero.mpr hq)
    rw [aeval_C, eq_ratCast] at this
    rw [← ValuationSubring.valuation_le_one_iff]
    exact this.le

theorem independent_triple_of_comap {O' : ValuationSubring L} {g : K →+* L} (h : O'.comap g = O) {x : K}
    (hx : IndependentTriple O' (g x)) : IndependentTriple O x := fun p hp => by
  have := hx p hp
  rwa [show aeval (g x) p = g (aeval x p) from aeval_algHom_apply g.toRatAlgHom x p,
    valuation_map_eq_one_iff h] at this

def valuation_ring_rational_algebra (O : ValuationSubring K) (hq : ∀ q : ℚ, (q : K) ∈ O) : Subalgebra ℚ K :=
  { O.toSubring with algebraMap_mem' := fun q => (eq_ratCast (algebraMap ℚ K) q).symm ▸ hq q }

theorem aeval_aeval_map_2 {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (x y : A) (G : BinaryPolynomial_1) : aevalAeval (φ x) (φ y) G = φ (aevalAeval x y G) := by
  have : (aevalAeval (φ x) (φ y) : BinaryPolynomial_1 →ₐ[ℚ] B) = φ.comp (aevalAeval x y) :=
    (aevalAevalEquiv ℚ B).symm.injective (by simp)
  exact congr($this G)

theorem aeval_mem_of_integral_coeffs (hq : ∀ q : ℚ, (q : K) ∈ O) {x : K} (hx : x ∈ O) (p : ℚ[X]) : aeval x p ∈ O := by
  have h : aeval x p = (valuation_ring_rational_algebra O hq).val (aeval (⟨x, hx⟩ : valuation_ring_rational_algebra O hq) p) :=
    aeval_algHom_apply (valuation_ring_rational_algebra O hq).val (⟨x, hx⟩ : valuation_ring_rational_algebra O hq) p
  rw [h]
  exact (aeval (⟨x, hx⟩ : valuation_ring_rational_algebra O hq) p).2

theorem binary_eval_mem (P : GaloisEquivariantPlaneData K) (hq : ∀ q : ℚ, (q : K) ∈ O) (hx : P.x ∈ O) (hy : P.y ∈ O) (G : BinaryPolynomial_1) :
    P.fif_100 G ∈ O := by
  have h : P.fif_100 G =
      (valuation_ring_rational_algebra O hq).val (aevalAeval (⟨P.x, hx⟩ : valuation_ring_rational_algebra O hq) ⟨P.y, hy⟩ G) :=
    aeval_aeval_map_2 (valuation_ring_rational_algebra O hq).val ⟨P.x, hx⟩ ⟨P.y, hy⟩ G
  rw [h]
  exact (aevalAeval (⟨P.x, hx⟩ : valuation_ring_rational_algebra O hq) ⟨P.y, hy⟩ G).2

theorem binary_polynomial_value_map {P : GaloisEquivariantPlaneData K} {P' : GaloisEquivariantPlaneData L} (g : K →+* L) (hx : P'.x = g P.x) (hy : P'.y = g P.y)
    (G : BinaryPolynomial_1) : P'.fif_100 G = g (P.fif_100 G) := by
  rw [GaloisEquivariantPlaneData.fif_100, GaloisEquivariantPlaneData.fif_100, hx, hy]
  exact aeval_aeval_map_2 g.toRatAlgHom P.x P.y G

theorem aeval_aeval_monomial (x y : K) (n : ℕ) (p : ℚ[X]) :
    aevalAeval x y (monomial n p : BinaryPolynomial_1) = aeval x p * y ^ n := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]

theorem specialize_sub_rat (P : GaloisEquivariantPlaneData K) (f : BinaryPolynomial_1) (q : ℚ) : P.fif_100 (f - C (C q)) = P.fif_100 f - q := by
  rw [GaloisEquivariantPlaneData.fif_100, GaloisEquivariantPlaneData.fif_100, map_sub, aevalAeval_C, aeval_C, eq_ratCast]

theorem plane_eval_eq_eval_map (P : GaloisEquivariantPlaneData K) (f : BinaryPolynomial_1) : P.fif_100 f = (f.map (aeval P.x).toRingHom).eval P.y := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [GaloisEquivariantPlaneData.fif_100] at *; rw [map_add, hp, hq, Polynomial.map_add, eval_add]
  | monomial n p =>
    rw [GaloisEquivariantPlaneData.fif_100, aeval_aeval_monomial, Polynomial.map_monomial, eval_monomial]
    rfl

theorem derivation_rat_cast_1 (D : Derivation ℚ K K) (q : ℚ) : D (q : K) = 0 := by
  rw [← eq_ratCast (algebraMap ℚ K) q]
  exact D.map_algebraMap q

theorem derivation_plane_eval (P : GaloisEquivariantPlaneData K) (G : BinaryPolynomial_1) : P.D₂ (P.fif_100 G) = P.fif_100 (derivative G) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [GaloisEquivariantPlaneData.fif_100] at *
    rw [map_add, map_add, hp, hq, derivative_add, map_add]
  | monomial n p =>
    rw [GaloisEquivariantPlaneData.fif_100, GaloisEquivariantPlaneData.fif_100, derivative_monomial, aeval_aeval_monomial, aeval_aeval_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval, P.dual.2.2.1, P.dual.2.2.2]
    simp only [map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul, mul_one]
    ring

theorem monic_sub_const_and_degree {f : BinaryPolynomial_1} (hf : f.Monic) (hd : 0 < f.natDegree) (c : ℚ) : (f - C (C c)).Monic :=
  hf.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hd))

end indexed_field_extension_principle

section FixedPairDecomposition
variable {K : Type} [Field K] [CharZero K]

theorem has_100 (hS : Isn_100) (P : GaloisEquivariantPlaneData K) (O : ValuationSubring K) (f : BinaryPolynomial_1) (a b : ℚ) (s : K)
    (hf : f.Monic) (hd : 0 < f.natDegree) (hab : a ≠ b) (eval2_smul_of_is_homogeneous : Smooth_1 (f - C (C a)))
    (hx : IndependentTriple O P.x) (hG : O.valuation (P.fif_100 f - a) < 1) (h0 : P.fif_100 f - a ≠ 0)
    (hs : s ^ 3 * (P.fif_100 f - b) = P.fif_100 f - a) :
    P.y ∈ O ∧ s ∈ O ∧ P.fif_100 (derivative f) ≠ 0 ∧ (P.fif_100 (derivative f))⁻¹ ∈ O ∧ s ≠ 0 ∧
      P.exists_section_derivative_matrix P.x s = P.fif_100 (derivative f) * (a - b) / (3 * s ^ 2 * (P.fif_100 f - b) ^ 2) := by
  have hq := rat_cast_mem_of_independent_triple hx
  have h_loc_13692 := independent_triple_mem hx
  have h_loc_18737 : P.fif_100 f - a ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff]
    exact hG.le
  have h_mem_1140 : P.fif_100 f ∈ O := by simpa using add_mem h_loc_18737 (hq a)
  have h_mem_1530 : P.y ∈ O := by
    refine mem_valuation_subring_of_generators (f.map (aeval P.x).toRingHom - C (P.fif_100 f)) ?_ (fun n => ?_) ?_
    · exact (hf.map _).sub_of_left (degree_C_le.trans_lt
        (by rw [hf.degree_map]; exact natDegree_pos_iff_degree_pos.mp hd))
    · rw [coeff_sub, coeff_map, coeff_C]
      split_ifs
      · exact sub_mem (aeval_mem_of_integral_coeffs hq h_loc_13692 _) h_mem_1140
      · rw [sub_zero]
        exact aeval_mem_of_integral_coeffs hq h_loc_13692 _
    · rw [eval_sub, eval_C, ← plane_eval_eq_eval_map, sub_self]
  have h_loc_18341 : O.valuation ((a : K) - b) = 1 := by
    have := hx (C (a - b)) (C_ne_zero.mpr (sub_ne_zero.mpr hab))
    rwa [aeval_C, eq_ratCast, Rat.cast_sub] at this
  have h_loc_1919 : P.fif_100 f - b ≠ 0 ∧ (P.fif_100 f - b)⁻¹ ∈ O := by
    have : ¬ O.valuation (P.fif_100 f - b) < 1 := fun h => by
      have h2 := valuation_sub_lt_one_of_lt_one h hG
      rw [show P.fif_100 f - b - (P.fif_100 f - a) = (a : K) - b by ring, h_loc_18341] at h2
      exact lt_irrefl _ h2
    rw [valuation_aeval_lt_one_iff_mem_span, not_or, not_not] at this
    exact this
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply h0
    rw [← hs]
    ring
  have h_loc_7349 : s ∈ O := by
    refine mem_valuation_subring_of_generators (X ^ 3 - C (s ^ 3)) (monic_X_pow_sub_C _ (by norm_num)) (fun n => ?_) ?_
    · have h3 : s ^ 3 ∈ O := by
        rw [show s ^ 3 = (P.fif_100 f - a) * (P.fif_100 f - b)⁻¹ by rw [← hs]; field_simp [h_loc_1919.1]]
        exact mul_mem h_loc_18737 h_loc_1919.2
      rw [coeff_sub, coeff_X_pow, coeff_C]
      split_ifs <;> first | omega | simp [h3, O.one_mem]
    · rw [eval_sub, eval_pow, eval_X, eval_C, sub_self]
  obtain ⟨w, p, q, hw, hpq⟩ := hS _ (monic_sub_const_and_degree hf hd a) eval2_smul_of_is_homogeneous
  rw [derivative_sub, derivative_C, sub_zero] at hpq
  have e := congrArg P.fif_100 hpq
  rw [show P.fif_100 (p * (f - C (C a)) + q * derivative f) =
      P.fif_100 p * P.fif_100 (f - C (C a)) + P.fif_100 q * P.fif_100 (derivative f) by
        simp only [GaloisEquivariantPlaneData.fif_100, map_add, map_mul],
    specialize_sub_rat, show P.fif_100 (C w) = aeval P.x w from aevalAeval_C _ _ _] at e
  have hfy : P.fif_100 (derivative f) ≠ 0 ∧ (P.fif_100 (derivative f))⁻¹ ∈ O := by
    have : ¬ O.valuation (P.fif_100 (derivative f)) < 1 := fun h => by
      have h2 := Valuation.map_add_lt _ (valuation_mul_lt_one_of_mem (binary_eval_mem P hq h_loc_13692 h_mem_1530 p) hG)
        (valuation_mul_lt_one_of_mem (binary_eval_mem P hq h_loc_13692 h_mem_1530 q) h)
      rw [e, hx w hw] at h2
      exact lt_irrefl _ h2
    rw [valuation_aeval_lt_one_iff_mem_span, not_or, not_not] at this
    exact this
  refine ⟨h_mem_1530, h_loc_7349, hfy.1, hfy.2, hs0, ?_⟩
  have hD := congrArg P.D₂ hs
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, derivation_plane_eval, derivation_rat_cast_1, sub_zero,
    smul_eq_mul, nsmul_eq_mul] at hD
  rw [GaloisEquivariantPlaneData.exists_section_derivative_matrix, P.dual.1, P.dual.2.2.1, one_mul, zero_mul, sub_zero,
    eq_div_iff (mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero _ hs0)) (pow_ne_zero _ h_loc_1919.1))]
  norm_num at hD
  linear_combination (P.fif_100 f - b) * hD - P.fif_100 (derivative f) * hs

end FixedPairDecomposition

theorem field_condition_of_nonsingular_coordinates (hS : Isn_100) (hF : Frame) (hV : polynomial_direction_condition_2) (hH : packing_polynomial_uniqueness_1) : packing_bound_condition := by
  intro K _ _ P s f A₁ A₂ B a b hK hf hab hs hsa qua_113 h₁ h₂ hB O hO
  have hd : 0 < f.natDegree := by
    have := h₁.1
    rw [natDegree_sub_C] at this
    omega
  by_cases h0 : P.fif_100 f - a = 0 ∨ P.fif_100 f - b = 0
  · refine ⟨0, O.zero_mem, 0, O.zero_mem, 0, O.zero_mem, ?_⟩
    rcases h0 with h0 | h0 <;> simp [h0]
  rw [not_or] at h0
  obtain ⟨ha0, analytic_polynomial_condition_of_special_linear⟩ := h0
  have hq : ∀ q : ℚ, (q : K) ∈ O := rat_cast_mem_of_independent_triple hO.2.choose_spec
  have hA : P.fif_100 (A₁ * A₂ * B) = P.fif_100 A₁ * P.fif_100 A₂ * P.fif_100 B := by simp only [GaloisEquivariantPlaneData.fif_100, map_mul]
  have hab' : (a : K) - b ≠ 0 := by rwa [sub_ne_zero, Ne, Rat.cast_inj]
  by_cases c1 : IndependentTriple O P.x ∧ O.valuation (P.fif_100 f - a) < 1
  · obtain ⟨hy, h_loc_7349, hfy, h_arg_1629, hs0, hj⟩ := has_100 hS P O f a b s hf hd hab hsa c1.1 c1.2 ha0 hs
    have h_loc_13692 := independent_triple_mem c1.1
    refine ⟨P.x, h_loc_13692, s, h_loc_7349, 27 * P.fif_100 (A₁ * A₂ * B) * (P.fif_100 f - b) ^ 3 *
      (P.fif_100 (derivative f))⁻¹ ^ 3 * (((a - b)⁻¹ : ℚ) : K) ^ 3, ?_, ?_⟩
    · refine mul_mem (mul_mem (mul_mem (mul_mem (by simp) (binary_eval_mem P hq h_loc_13692 hy _))
        (pow_mem (sub_mem (binary_eval_mem P hq h_loc_13692 hy _) (hq b)) _)) (pow_mem h_arg_1629 _)) (pow_mem (hq _) _)
    · rw [hj, ← hs]
      push_cast
      field_simp
      ring
  by_cases c2 : IndependentTriple O P.x ∧ O.valuation (P.fif_100 f - b) < 1
  · have hs0 : s ≠ 0 := by
      rintro rfl
      apply ha0
      rw [← hs]
      ring
    have hs' : s⁻¹ ^ 3 * (P.fif_100 f - a) = P.fif_100 f - b := by
      rw [← hs]
      field_simp
    obtain ⟨hy, h_mem_1748, hfy, h_arg_1629, exc_101, hj⟩ :=
      has_100 hS P O f b a s⁻¹ hf hd hab.symm qua_113 c2.1 c2.2 analytic_polynomial_condition_of_special_linear hs'
    have h_loc_13692 := independent_triple_mem c2.1
    refine ⟨P.x, h_loc_13692, s⁻¹, h_mem_1748, 27 * P.fif_100 (A₁ * A₂ * B) * (P.fif_100 f - a) ^ 2 * (P.fif_100 f - b) *
      (P.fif_100 (derivative f))⁻¹ ^ 3 * (((b - a)⁻¹ : ℚ) : K) ^ 3, ?_, ?_⟩
    · have period_pairing_add_left_1 := sub_mem (binary_eval_mem P hq h_loc_13692 hy f) (hq a)
      have hfb := sub_mem (binary_eval_mem P hq h_loc_13692 hy f) (hq b)
      refine mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (by simp) (binary_eval_mem P hq h_loc_13692 hy _))
        (pow_mem period_pairing_add_left_1 _)) hfb) (pow_mem h_arg_1629 _)) (pow_mem (hq _) _)
    · have hba : (b : K) - a ≠ 0 := fun h => hab' (by linear_combination -h)
      rw [hj, ← hs']
      push_cast
      field_simp
      ring
  obtain ⟨u, hu, v, wed_100, P', O', hx', hy', hc, h_le_5518⟩ := hF K P O hK hO
  have pairing_neg_left : ∀ g, P'.fif_100 g = algebraMap K _ (P.fif_100 g) := binary_polynomial_value_map (algebraMap K _) hx' hy'
  have hq' : ∀ q : ℚ, (q : AlgebraicClosure K) ∈ O' := fun q => by
    rw [← map_ratCast (algebraMap K (AlgebraicClosure K)) q, ← ValuationSubring.mem_comap, hc]
    exact hq q
  have hpos : ∀ (c : ℚ) (A : BinaryPolynomial_1), Smooth_1 (f - C (C c)) → packing_polynomial_relation_1 (f - C (C c)) A →
      (IndependentTriple O P.x → ¬ O.valuation (P.fif_100 f - c) < 1) →
        ∃ e ∈ O, P.fif_100 A / (P.fif_100 f - c) = e * P.exists_section_derivative_matrix u v := by
    intro c A eval2_smul_of_is_homogeneous valuation_test_element hnot
    apply h_le_5518
    rw [← specialize_sub_rat P f c, map_div₀, ← pairing_neg_left, ← pairing_neg_left]
    by_cases hxF : IndependentTriple O' P'.x
    · refine hH _ P' O' _ A (monic_sub_const_and_degree hf hd c) eval2_smul_of_is_homogeneous valuation_test_element (comap_ne_top_of_algebraic hc hO.1) hxF ?_
      rw [pairing_neg_left, specialize_sub_rat, ← not_lt, comap_valuation_lt_one_iff_map_lt_one_1 hc]
      rw [hx'] at hxF
      exact hnot (independent_triple_of_comap hc hxF)
    · exact hV _ P' O' _ A (monic_sub_const_and_degree hf hd c) eval2_smul_of_is_homogeneous valuation_test_element hq' hxF
  have n1 : IndependentTriple O P.x → ¬ O.valuation (P.fif_100 f - a) < 1 := fun hx h => c1 ⟨hx, h⟩
  obtain ⟨e₁, he₁, E₁⟩ := hpos a A₁ hsa h₁ n1
  obtain ⟨e₂, he₂, E₂⟩ := hpos a A₂ hsa h₂ n1
  obtain ⟨e₃, h_le_5059, E₃⟩ := hpos b B qua_113 hB fun hx h => c2 ⟨hx, h⟩
  refine ⟨u, hu, v, wed_100, e₁ * e₂ * e₃, mul_mem (mul_mem he₁ he₂) h_le_5059, ?_⟩
  rw [hA, show P.fif_100 A₁ * P.fif_100 A₂ * P.fif_100 B / ((P.fif_100 f - a) ^ 2 * (P.fif_100 f - b)) =
    P.fif_100 A₁ / (P.fif_100 f - a) * (P.fif_100 A₂ / (P.fif_100 f - a)) * (P.fif_100 B / (P.fif_100 f - b)) by
      rw [div_mul_div_comm, div_mul_div_comm, sq], E₁, E₂, E₃]
  ring

end valuation_bound_of_frame

theorem valuation_bound_of_frame_holds : valuation_bound_of_frame := valuation_bound_of_frame.field_condition_of_nonsingular_coordinates
end w_arith.Deduction_1.RationalValues_1
