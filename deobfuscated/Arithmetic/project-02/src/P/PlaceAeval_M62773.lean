import P.SlopeComparisonHypotheses_M58392

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_condition_of_local_bounds
open Polynomial IntermediateField Module
open scoped LaurentSeries

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem adjoin_inv_eq_adjoin_1 (u : K) : k⟮u⁻¹⟯ = k⟮u⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self k u)
  · rw [adjoin_simple_le_iff]; simpa using inv_mem (mem_adjoin_simple_self k u⁻¹)

theorem aeval_mem_of_integral_coeffs (Q : ValuationSubring K) (hQ : ∀ a : k, algebraMap k K a ∈ Q) {v : K}
    (wed_100 : v ∈ Q) (p : k[X]) : aeval v p ∈ Q := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (hQ c) (pow_mem wed_100 n)

theorem constant_mem_and_eval (Q : ValuationSubring K) (hQ : ∀ a : k, algebraMap k K a ∈ Q) {c : k}
    (hc : c ≠ 0) : Q.valuation (algebraMap k K c) = 1 := by
  have h1 := (Q.valuation_le_one_iff _).2 (hQ c⁻¹)
  have h0 : Q.valuation (algebraMap k K c) ≠ 0 := by simp [hc]
  rw [map_inv₀, map_inv₀] at h1
  exact le_antisymm ((Q.valuation_le_one_iff _).2 (hQ c)) ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h1)

theorem place_aeval (Q : ValuationSubring K) (hQ : ∀ a : k, algebraMap k K a ∈ Q) {v : K}
    (wed_100 : Q.valuation v < 1) (q : k[X]) (hq : q.coeff 0 ≠ 0) : Q.valuation (aeval v q) = 1 := by
  have h_loc_18550 : v ∈ Q := (Q.valuation_le_one_iff _).1 wed_100.le
  conv_lhs => rw [← divX_mul_X_add q]
  rw [map_add, map_mul, aeval_X, aeval_C, Valuation.map_add_eq_of_lt_right, constant_mem_and_eval Q hQ hq]
  rw [constant_mem_and_eval Q hQ hq, map_mul]
  calc _ ≤ 1 * Q.valuation v := by
        rw [one_mul]
        exact mul_le_of_le_one_left' ((Q.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs Q hQ h_loc_18550 _))
    _ < 1 := by rw [one_mul]; exact wed_100

theorem valuation_base_change_of_order_one (Q : ValuationSubring K) (hQ : ∀ a : k, algebraMap k K a ∈ Q) {v : K}
    (height_cons_one_le_sum : v ≠ 0) (wed_100 : Q.valuation v < 1) (a b : ℕ) (r s : k[X]) (hr : r.coeff 0 ≠ 0)
    (hs : s.coeff 0 ≠ 0) : v ^ a * aeval v r / (v ^ b * aeval v s) ∈ Q ↔ b ≤ a := by
  rw [← Q.valuation_le_one_iff, map_div₀, map_mul, map_mul, map_pow, map_pow,
    place_aeval Q hQ wed_100 r hr, place_aeval Q hQ wed_100 s hs, mul_one, mul_one]
  have h0 : 0 < Q.valuation v := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 height_cons_one_le_sum)
  rw [div_le_one₀ (pow_pos h0 _), pow_le_pow_iff_right_of_lt_one₀ h0 wed_100]

theorem exists_factor_power_x (p : k[X]) (hp : p ≠ 0) :
    ∃ (a : ℕ) (q : k[X]), p = (Polynomial.X : k[X]) ^ a * q ∧ q.coeff 0 ≠ 0 := by
  obtain ⟨q, h, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  exact ⟨_, q, by simpa using h, fun h0 => hn (by simpa using X_dvd_iff.2 h0)⟩

theorem valuation_ring_comparison {v : K} (hK : k⟮v⟯ = ⊤) (Q P : ValuationSubring K)
    (hQ : ∀ a : k, algebraMap k K a ∈ Q) (hP : ∀ a : k, algebraMap k K a ∈ P) (height_cons_one_le_sum : v ≠ 0)
    (h_loc_18550 : Q.valuation v < 1) (coordinate_pair_polynomial_1 : P.valuation v < 1) (y : K) (hy : y ∈ Q) : y ∈ P := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k y).1 (by rw [hK]; exact mem_top)
  by_cases hr : r = 0
  · simp [hr]
  by_cases hs : s = 0
  · simp [hs]
  obtain ⟨a, r', rfl, hr'⟩ := exists_factor_power_x r hr
  obtain ⟨b, s', rfl, hs'⟩ := exists_factor_power_x s hs
  simp only [map_mul, map_pow, aeval_X] at hy ⊢
  exact (valuation_base_change_of_order_one P hP height_cons_one_le_sum coordinate_pair_polynomial_1 a b r' s' hr' hs').2 ((valuation_base_change_of_order_one Q hQ height_cons_one_le_sum h_loc_18550 a b r' s' hr' hs').1 hy)


theorem valuation_inv_lt_one_of_not_mem (Q : ValuationSubring K) {u : K} (hu : u ∉ Q) : Q.valuation u⁻¹ < 1 := by
  have h1 : u⁻¹ ∈ Q := (Q.mem_or_inv_mem u).resolve_left hu
  refine lt_of_le_of_ne ((Q.valuation_le_one_iff _).2 h1) fun h => hu ?_
  rw [← Q.valuation_le_one_iff, ← inv_inv u, map_inv₀, h, inv_one]

theorem order_algebra_map_nonneg (j : K →ₐ[k] k⸨X⸩) (c : k) : (j (algebraMap k K c)).order = 0 := by
  rw [j.commutes, LaurentSeries.algebraMap_apply]; exact HahnSeries.order_C

theorem order_map_inv_1 (j : K →ₐ[k] k⸨X⸩) {y : K} (hy : y ≠ 0) : (j y⁻¹).order = -(j y).order := by
  have h1 : j y ≠ 0 := (map_ne_zero j).2 hy
  have h2 : j y⁻¹ ≠ 0 := (map_ne_zero j).2 (inv_ne_zero hy)
  have := HahnSeries.order_mul h1 h2
  rw [← map_mul, mul_inv_cancel₀ hy, map_one, HahnSeries.order_one] at this
  omega

theorem regular_at_laurent_pole (h_loc_14536 : valuation_rings_and_laurent_series_embeddings) (j : K →ₐ[k] k⸨X⸩) {u : K} (hu : k⟮u⟯ = ⊤)
    (ho : (j u).order < 0) : PolynomialLinearAlgebra_1.Field.regular_at_laurent_place j u := by
  obtain ⟨IsScaledOrthogonalProjection, -, h_loc_21592⟩ := (h_loc_14536 k K).2 j
  have h_loc_13221 : ∀ a : k, algebraMap k K a ∈ IsScaledOrthogonalProjection := fun a => (h_loc_21592 _).1 (by rw [order_algebra_map_nonneg])
  have hu0 : u ≠ 0 := by rintro rfl; simp at ho
  have h_loc_11563 : u ∉ IsScaledOrthogonalProjection := fun h => absurd ((h_loc_21592 u).2 h) (not_le.2 ho)
  rintro P hP ⟨y, h_loc_22316, hy⟩
  by_contra hu'
  have := valuation_ring_comparison (by rw [adjoin_inv_eq_adjoin_1]; exact hu) P IsScaledOrthogonalProjection hP h_loc_13221 (inv_ne_zero hu0)
    (valuation_inv_lt_one_of_not_mem P hu') (valuation_inv_lt_one_of_not_mem IsScaledOrthogonalProjection h_loc_11563) y h_loc_22316
  exact absurd ((h_loc_21592 y).2 this) (not_le.2 hy)

theorem regular_subalgebra_eq_adjoin {u : K} (ht : Transcendental k u) (hu : k⟮u⟯ = ⊤) :
    exists_seq_lift_with_algebraic_extension k u = Algebra.adjoin k {u} := by
  let R := Algebra.adjoin k {u}
  let e : k[X] ≃ₐ[k] R := (AlgEquiv.ofInjective (aeval u) (transcendental_iff_injective.1 ht)).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval k u).symm)
  have : IsIntegrallyClosed R := IsIntegrallyClosed.of_equiv e.toRingEquiv
  have : IsFractionRing R K := IsFractionRing.of_field R K fun z => by
    obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff k z).1 (by rw [hu]; exact mem_top)
    exact ⟨⟨_, aeval_mem_adjoin_singleton k u⟩, ⟨_, aeval_mem_adjoin_singleton k u⟩, h⟩
  have hb := IsIntegrallyClosed.integralClosure_eq_bot R K
  ext x
  change x ∈ integralClosure R K ↔ x ∈ R
  rw [hb, Algebra.mem_bot]
  constructor
  · rintro ⟨y, rfl⟩; exact y.2
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩

theorem transcendental_inv {u : K} (ht : Transcendental k u) : Transcendental k u⁻¹ :=
  fun h => ht (IsAlgebraic.inv_iff.1 h)

theorem laurent_shift_mem_sup {u : K} (hu0 : u ≠ 0) (n : ℕ) (p : k[X]) :
    u⁻¹ ^ n * aeval u p ∈
      (Algebra.adjoin k {u}).toSubmodule ⊔ (Algebra.adjoin k {u⁻¹}).toSubmodule := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add]; exact add_mem hp hq
  | monomial i c =>
    rw [aeval_monomial]
    rcases le_total n i with h | h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      apply Submodule.mem_sup_left
      have : u⁻¹ ^ n * (algebraMap k K c * u ^ (n + m)) = algebraMap k K c * u ^ m := by
        rw [pow_add, inv_pow]; field_simp
      rw [this]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c)
        (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k u) m)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      apply Submodule.mem_sup_right
      have : u⁻¹ ^ (i + m) * (algebraMap k K c * u ^ i) = algebraMap k K c * u⁻¹ ^ m := by
        rw [pow_add, inv_pow, inv_pow]; field_simp
      rw [this]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c)
        (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k u⁻¹) m)

theorem function_field_of_simple_generator {u : K} (ht : Transcendental k u) (hu : k⟮u⟯ = ⊤) :
    IsFunctionField_1 k K := by
  refine ⟨⟨u, ht, Module.finite_of_finrank_pos (by rw [finrank_eq_one_iff_eq_top.2 hu]; omega)⟩,
    fun x hx => ?_⟩
  have hi : IsIntegral (Algebra.adjoin k {u}) x := hx.isIntegral.tower_top
  have hx' : x ∈ Algebra.adjoin k {u} := by
    rw [← regular_subalgebra_eq_adjoin ht hu]; exact hi
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := hx'
  by_cases hp : p.natDegree = 0
  · exact ⟨p.coeff 0, by rw [eq_C_of_natDegree_eq_zero hp]; simp⟩
  · have hp0 : p ≠ 0 := fun h => hp (by simp [h])
    exact absurd (IsAlgebraic.of_aeval p hp
      (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.2 hp0)) hx) ht

theorem rational_generator_degree_condition [PerfectField k] (hB : SlopeComparisonHypotheses) {u : K} (ht : Transcendental k u) (hu : k⟮u⟯ = ⊤) :
    PolynomialLinearAlgebra_1.rational_bivariate_degree_condition k K 0 := by
  have hF := function_field_of_simple_generator ht hu
  have hu0 : u ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
  have h_loc_3699 := hB.valuation_submodule_condition_4 k K hF.1 u ht
  obtain ⟨-, hH⟩ := (hB.algebra_extension_condition k K).2 hF
  obtain ⟨-, hr⟩ := hH _ _ h_loc_3699.1
  refine ((hB.algebra_extension_condition k K).1 0).2 ⟨hF, ?_⟩
  rw [← hr]
  have : Subsingleton (H (exists_seq_lift_with_algebraic_extension k u) (exists_seq_lift_with_algebraic_extension k u⁻¹)) := by
    apply Submodule.Quotient.subsingleton_iff.2
    apply Submodule.comap_subtype_eq_top.2
    intro x hx
    obtain ⟨n, hn⟩ := (h_loc_3699.2.2.1 x).1 hx
    rw [regular_subalgebra_eq_adjoin ht hu, Algebra.adjoin_singleton_eq_range_aeval] at hn
    obtain ⟨p, hp⟩ := hn
    have hx' : x = u⁻¹ ^ n * aeval u p := by
      have hp' : aeval u p = u ^ n * x := hp
      rw [hp', ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu0, one_pow, one_mul]
    rw [hx', regular_subalgebra_eq_adjoin ht hu, regular_subalgebra_eq_adjoin (transcendental_inv ht) (by rw [adjoin_inv_eq_adjoin_1]; exact hu)]
    exact laurent_shift_mem_sup hu0 n p
  exact Module.finrank_zero_of_subsingleton

theorem exists_integral_curve_polynomial [PerfectField k] (hB : SlopeComparisonHypotheses) (h_loc_22387 : bounded_sum_absolute_value_extension_condition) (j : K →ₐ[k] k⸨X⸩)
    (hg : PolynomialLinearAlgebra_1.rational_bivariate_degree_condition k K 0) (ht : ∃ t, (j t).order = 1) :
    ∃ u : K, k⟮u⟯ = ⊤ ∧ (j u).order < 0 := by
  have weight_difference_bound := Set.encard_eq_zero.1 (hB.card_mul_error_le k K 0 j hg ht).1.2
  have h1 : (1 : ℕ) ∉ {m : ℕ | ∀ f ∈ regular_away_from_pole_algebra j, f.order ≠ -(m : ℤ)} := by
    rw [weight_difference_bound]; simp
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at h1
  obtain ⟨f, hf, hfo⟩ := h1
  obtain ⟨y, hy, rfl⟩ := ((hB.absolute_value_extension_laws k K 0 j hg ht).1 f).1 hf
  have hyo : (j y).order = -((1 : ℕ) : ℤ) := by simpa using hfo
  obtain ⟨-, hd, -⟩ := h_loc_22387 k K 0 j hg ht y 1 hy hyo one_pos
  exact ⟨y, finrank_eq_one_iff_eq_top.1 hd, by rw [hyo]; norm_num⟩

end field_condition_of_local_bounds

theorem field_condition_of_local_bounds : field_embedding_condition_2 := by
  intro hB h_loc_22387 k K _ _ _ _
  refine ⟨fun u ht hu => ⟨field_condition_of_local_bounds.rational_generator_degree_condition hB ht hu, field_condition_of_local_bounds.regular_subalgebra_eq_adjoin ht hu⟩, ?_⟩
  intro j hg ht
  refine ⟨field_condition_of_local_bounds.exists_integral_curve_polynomial hB h_loc_22387 j hg ht, fun u hu ho => ?_⟩
  have hoff := field_condition_of_local_bounds.regular_at_laurent_pole hB.valuation_condition_6 j hu ho
  refine ⟨hoff, ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (j u).order = -(n : ℤ) := ⟨(-(j u).order).toNat, by omega⟩
  obtain ⟨-, hd, -⟩ := h_loc_22387 k K 0 j hg ht u n hoff hn (by omega)
  rw [IntermediateField.finrank_eq_one_iff_eq_top.2 hu] at hd
  omega

end w_arith.SmoothCurve_1
