import P.IsFractionFieldImage_M73278

noncomputable section
namespace w_arith.IntegralPoints_1
open Polynomial
open D (block_matrix_data block_matrix_eval DifferentialHeightData aeval_section_eq_inv_smul det_eq_vandermonde_sum)

namespace eval_ne_zero_char_prime

section
variable {K : Type} [Field K]

theorem differential_height_constant (a : ℕ) (h : K[X]) : DifferentialHeightData a (h.natDegree : ℤ) (C h : K[X][X]) := by
  intro i hi
  rcases i with _ | i
  · simp
  · simp at hi

theorem eigenvalue_shift_of_pow {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : DifferentialHeightData a n u) (k : ℕ) : DifferentialHeightData a (k * n) (u ^ k) := by
  induction k with
  | zero => simpa using differential_height_constant a (1 : K[X])
  | succ k ih =>
    rw [pow_succ]
    have := (D.number_field_polynomial_hypothesis_holds_3 K a).1 _ _ _ _ ih hu
    push_cast
    convert this using 1
    ring

theorem leading_term_formula (a N p n : ℕ) (v : Fin 3) :
    (lead (K := K) p n v).IsWeightedHomogeneous (norm_kronecker_eq_mul (exponent_triple a N) p) (p * (exponent_triple a N v + 1)) := by
  unfold lead
  have hX : ∀ (u : Fin 3 × Fin 2) (k : ℕ), ((MvPolynomial.X u : block_matrix_data K) ^ k).IsWeightedHomogeneous
      (norm_kronecker_eq_mul (exponent_triple a N) p) (k * norm_kronecker_eq_mul (exponent_triple a N) p u) := fun u k => (MvPolynomial.isWeightedHomogeneous_X K _ u).pow k
  have wt : ∀ {φ : block_matrix_data K} {m m' : ℕ}, m = m' → φ.IsWeightedHomogeneous (norm_kronecker_eq_mul (exponent_triple a N) p) m →
      φ.IsWeightedHomogeneous (norm_kronecker_eq_mul (exponent_triple a N) p) m' := fun h hφ => h ▸ hφ
  rw [← map_natCast (MvPolynomial.C : K →+* block_matrix_data K) n, ← pow_one (MvPolynomial.X (v, 1) : block_matrix_data K),
    ← pow_one (MvPolynomial.X ((2 : Fin 3), (1 : Fin 2)) : block_matrix_data K)]
  exact (wt (by simp [norm_kronecker_eq_mul, exponent_triple]; ring) ((hX (2, 0) p).mul (hX (v, 1) 1))).sub
    (wt (by simp [norm_kronecker_eq_mul, exponent_triple]; ring) (((MvPolynomial.isWeightedHomogeneous_C _ _).mul (hX (v, 0) p)).mul (hX (2, 1) 1)))

theorem differential_height_of_factor {a N : ℕ} {n : ℤ} {G u h : K[X][X]} (hG : G.Monic) (hd : G.natDegree = N) (hw : DifferentialHeightData a (a * N) G)
    (hu : DifferentialHeightData a n u) (hh : u = G * h) : DifferentialHeightData a (n - a * N) h := by
  have := ((D.number_field_polynomial_hypothesis_holds_3 K a).2.2.2.2.2.1 N n G u hG hd hw hu).2
  rwa [hh, Polynomial.mul_divByMonic_cancel_left _ hG] at this

end

end eval_ne_zero_char_prime

open eval_ne_zero_char_prime in
set_option maxHeartbeats 1000000 in
theorem eval_ne_zero_prime_characteristic : eval_ne_zero_char_prime := by
  intro p _ K _ _ a N G b Δ C0 hA hC hp q qs definable_chart_fiber_condition ρ R R' h_loc_22687 hq hqs hqt hρ h1 h2 h3
  obtain ⟨hR, hR'⟩ := h_loc_22687
  have harnack_imaginary_part := hA.a1
  have hmonic := hA.monic
  have exists_weighted_homogeneous_monic_relation := hA.deg
  have hwG := hA.witt_polynomial_component
  have hwc := hA.exists_bounded_analytic_order
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by have := hA.N2; omega⟩
  set δ := Δ.natDegree with hδ
  set k := shifted_commutator_sandwich_eq_zero p (n + 2) with hk
  set o := exists_integral_adjoint_separator p (n + 2) with ho
  have h_ne_zero_248 : D.canonical_transform p a (n + 2) = p * (a * (n + 2) + 2) := rfl
  have h_le_1648 : canonical_transform p a (n + 2) = p * (a * (n + 2) * (n + 1) + a + 2) := by simp [canonical_transform]
  have hom' : p * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * o := by
    have h5 := Nat.div_add_mod (p + 2 * (n + 2) - 1) (2 * (n + 2))
    have abv_100 := Nat.mod_lt (p + 2 * (n + 2) - 1) (show 2 * (n + 2) > 0 by omega)
    have h7 : o = p + (p + 2 * (n + 2) - 1) / (2 * (n + 2)) := rfl
    have h_loc_9582 : p + 2 * (n + 2) - 1 = p + 2 * n + 3 := by omega
    rw [h7]
    rw [h_loc_9582] at h5 abv_100 ⊢
    generalize (p + 2 * n + 3) / (2 * (n + 2)) = q0 at h5 ⊢
    generalize (p + 2 * n + 3) % (2 * (n + 2)) = tendsto_inv_pow_at_top_zero at h5 abv_100
    nlinarith
  have hap : a * (n + 2) ≤ p := by nlinarith
  set h_loc_17517 := canonical_transform p a (n + 2) with h_loc_19876
  set E := 2 * (n + 2) * (a * (n + 2)) with hE
  set M := 2 * (n + 2) * (p * δ) + 2 * (n + 2) * h_loc_17517 with hM
  have scaled_corrections_integral_1 : p * (2 * (n + 2) * a + 1) ≤ 2 * (n + 2) * h_loc_17517 := by rw [h_le_1648]; ring_nf; omega
  have h_le_5755 : p * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * h_loc_17517 := by rw [h_le_1648]; ring_nf; omega
  have hh := Nat.mul_le_mul_right (a * (n + 2) * (n + 2)) hp1
  have h_le_8166 : E + p * (2 * (n + 2) * a + 1) ≤ M := by rw [hM, hE, h_le_1648]; ring_nf at hh ⊢; omega
  have h_le_1249 : E + p * (2 * (n + 2) + 1) ≤ M := by rw [hM, hE, h_le_1648]; ring_nf at hh ⊢; omega
  have h_le_7221 : p + p * E ≤ M := by rw [hM, hE, h_le_1648]; ring_nf; omega
  have polynomial_condition_of_integrality : 2 * (n + 2) * a ≤ E := by rw [hE]; nlinarith
  have fg_top_of_tower : 2 * (n + 2) ≤ E := by rw [hE]; nlinarith
  have hpz : (1 : ℤ) ≤ p := by exact_mod_cast hp1
  have h_loc_21498 : (1 : ℤ) ≤ a := by exact_mod_cast harnack_imaginary_part
  have hnz : (0 : ℤ) ≤ n := by positivity
  have h_loc_873 : (0 : ℤ) ≤ δ := by positivity
  have h_loc_22265 : (0 : ℤ) ≤ k := by positivity
  have h_loc_19604 : (p : ℤ) * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * o := by exact_mod_cast hom'
  have h_loc_8580 : (a : ℤ) * (n + 2) ≤ p := by exact_mod_cast hap
  have h_loc_742 : ((D.canonical_transform p a (n + 2) : ℕ) : ℤ) = p * (a * (n + 2) + 2) := by rw [h_ne_zero_248]; push_cast; ring
  have h_loc_2707 : ((h_loc_17517 : ℕ) : ℤ) = p * (a * (n + 2) * (n + 1) + a + 2) := by rw [h_le_1648]; push_cast; ring
  have hpa : (0 : ℤ) ≤ p * a * n := by positivity
  have h_loc_19883 : (0 : ℤ) ≤ p * δ := by positivity
  have m1 : (0 : ℤ) ≤ p * a * (n + 2) * n := by positivity
  have dot_product_singleton_words : (0 : ℤ) ≤ p * a := by positivity
  have number_field_polynomial_data_2 : (0 : ℤ) ≤ p * a * (n + 2) * (n + 1) := by positivity
  have h_loc_3619 : (0 : ℤ) ≤ o := by positivity
  obtain ⟨hmul, log_height_add_le_of_finrank_le, hmono, hdt, has_deriv_at_radial_eval, -, -, -⟩ := D.number_field_polynomial_hypothesis_holds_3 K a
  have h_loc_22085 : DifferentialHeightData a ((p * δ : ℕ) : ℤ) (C (Δ ^ p)) := by
    have := differential_height_constant a (Δ ^ p)
    rwa [natDegree_pow] at this
  have hg : DifferentialHeightData a (a * (n + 2 : ℕ) - a) (derivative G) := has_deriv_at_radial_eval _ _ hwG
  have hgt : DifferentialHeightData a (a * (n + 2 : ℕ) - 1) (det_eq_vandermonde_sum G) := hdt _ _ hwG
  obtain ⟨k1', val_151⟩ := h1
  obtain ⟨ad_inclusion_eq, valuation_condition_of_analytic_hypotheses⟩ := h2
  obtain ⟨h_arg_11510, prime_measure_eq_4⟩ := h3
  have tez_100 : DifferentialHeightData a (((p * δ : ℕ) : ℤ) + h_loc_17517 - a * (n + 2 : ℕ)) k1' := by
    refine differential_height_of_factor hmonic exists_weighted_homogeneous_monic_relation hwG (log_height_add_le_of_finrank_le _ _ _ (hmono _ _ _ ?_ (hmul _ _ _ _ h_loc_22085 hq))
      (log_height_add_le_of_finrank_le _ _ _ (hmono _ _ _ ?_ hR) (hmono _ _ _ ?_ (hmul _ _ _ _ hwc hρ))).1).2 val_151
    · rw [h_loc_742, h_loc_2707]; push_cast; linarith
    · rw [h_loc_2707]; push_cast; linarith
    · rw [h_loc_2707]; push_cast; linarith
  have twm_100 : DifferentialHeightData a (((p * δ : ℕ) : ℤ) + h_loc_17517 - (a + 1) * p - a * (n + 2 : ℕ)) ad_inclusion_eq := by
    refine differential_height_of_factor hmonic exists_weighted_homogeneous_monic_relation hwG (log_height_add_le_of_finrank_le _ _ _ (hmono _ _ _ ?_ (hmul _ _ _ _ h_loc_22085 hqs))
      (hmono _ _ _ ?_ (hmul _ _ _ _ (eigenvalue_shift_of_pow hg p) hρ))).2 valuation_condition_of_analytic_hypotheses
    · rw [h_loc_742, h_loc_2707]; push_cast; linarith
    · rw [h_loc_2707]; push_cast; linarith
  have analytic_tensor_entry : DifferentialHeightData a (((p * δ : ℕ) : ℤ) + h_loc_17517 - 2 * p - a * (n + 2 : ℕ)) h_arg_11510 := by
    refine differential_height_of_factor hmonic exists_weighted_homogeneous_monic_relation hwG (log_height_add_le_of_finrank_le _ _ _ (hmono _ _ _ ?_ (hmul _ _ _ _ h_loc_22085 hqt))
      (log_height_add_le_of_finrank_le _ _ _ (hmono _ _ _ ?_ hR') (hmono _ _ _ ?_ (hmul _ _ _ _ (eigenvalue_shift_of_pow hgt p) hρ))).1).2 prime_measure_eq_4
    · rw [h_loc_742, h_loc_2707]; push_cast; linarith
    · rw [h_loc_2707]; push_cast; linarith
    · rw [h_loc_2707]; push_cast; linarith
  have h_le_8688 : D.canonical_transform p a (n + 2) ≤ h_loc_17517 := by rw [h_ne_zero_248, h_le_1648]; ring_nf; omega
  have h_loc_574 : (2 : ℤ) * (n + 2) * (D.canonical_transform p a (n + 2) : ℕ) ≤ 2 * (n + 2) * (h_loc_17517 : ℕ) := by
    have := Nat.mul_le_mul_left (2 * (n + 2)) h_le_8688
    exact_mod_cast this
  have hnp : (0 : ℤ) ≤ n * p := by positivity
  set ι := algebraMap (block_matrix_data K) (IsFractionFieldImage K) with hι
  set W := ι (MvPolynomial.X (2, 0)) with h_loc_14994
  have hW : W ≠ 0 := fraction_field_variable_ne_zero (2, 0)
  set τ := ι (MvPolynomial.X (0, 0)) / W ^ (2 * (n + 2)) with hτ
  set σ := ι (MvPolynomial.X (1, 0)) / W ^ (2 * (n + 2) * a) with hσ
  obtain ⟨χ, h_arg_2246⟩ : ∃ χ : K[X][X] →+* IsFractionFieldImage K, χ = (Polynomial.evalRingHom τ).comp
      ((Polynomial.evalRingHom (Polynomial.C σ)).comp
        (Polynomial.mapRingHom (Polynomial.mapRingHom (ι.comp MvPolynomial.C)))) := ⟨_, rfl⟩
  have hχ : ∀ {e : ℕ} {m : ℤ} {u : K[X][X]}, DifferentialHeightData a m u → 2 * ((n + 2 : ℕ) : ℤ) * m ≤ e →
      ι (hom a (n + 2) e u) = W ^ e * χ u := fun hu he => by
    rw [h_arg_2246]
    exact map_homogenization_eq_pow_mul ι hu he hW
  have r1 : χ (C Δ) ^ p * χ q - (χ R + χ (dehomogenized_polynomial C0) * χ ρ) = χ G * χ k1' := by
    have := congrArg χ val_151
    simp only [map_sub, map_add, map_mul, map_pow] at this
    exact this
  have r2 : χ (C Δ) ^ p * χ qs - χ (derivative G) ^ p * χ ρ = χ G * χ ad_inclusion_eq := by
    have := congrArg χ valuation_condition_of_analytic_hypotheses
    simp only [map_sub, map_mul, map_pow] at this
    exact this
  have add_le_mul_add_div : χ (C Δ) ^ p * χ definable_chart_fiber_condition - (χ R' + χ (det_eq_vandermonde_sum G) ^ p * χ ρ) = χ G * χ h_arg_11510 := by
    have := congrArg χ prime_measure_eq_4
    simp only [map_sub, map_add, map_mul, map_pow] at this
    exact this
  have h_ne_zero_699 : ι (block_matrix_eval K (ternary_polynomial_lift a (n + 2) G)) = W ^ E * χ G := by
    rw [block_eval_ternary_lift]
    exact hχ hwG (le_of_eq (by push_cast [hE]; ring))
  set L1 := lead (K := K) p (2 * (n + 2) * a) 1 with h_arg_14405
  set h_loc_19327 := lead (K := K) p (2 * (n + 2)) 0 with h_arg_7841
  set S1 := ι L1 / W ^ (p * (2 * (n + 2) * a + 1)) with hS1
  set T1 := ι h_loc_19327 / W ^ (p * (2 * (n + 2) + 1)) with pol_110
  set half_support_integral := ι (singleton_height_bound_iff p a (n + 2) G C0) / W ^ (p * E) with hV1
  set v1 := ι (MvPolynomial.X (2, 1)) / W ^ p with hv1
  have h_loc_6508 : ι L1 = W ^ (p * (2 * (n + 2) * a + 1)) * S1 := by rw [hS1]; field_simp
  have h_loc_23139 : ι h_loc_19327 = W ^ (p * (2 * (n + 2) + 1)) * T1 := by rw [pol_110]; field_simp
  have h_loc_8410 : ι (singleton_height_bound_iff p a (n + 2) G C0) = W ^ (p * E) * half_support_integral := by rw [hV1]; field_simp
  have height_aeval_le : ι (MvPolynomial.X (2, 1)) = W ^ p * v1 := by rw [hv1]; field_simp
  have h_loc_22855 : MvPolynomial.X (2, 0) ^ p * singleton_height_bound_iff p a (n + 2) G C0 - (E : block_matrix_data K) * MvPolynomial.X (2, 1) *
      block_matrix_eval K (ternary_polynomial_lift a (n + 2) G) ^ p = MvPolynomial.X (2, 0) ^ p * block_matrix_eval K C0 +
        block_matrix_eval K (MvPolynomial.pderiv 1 (ternary_polynomial_lift a (n + 2) G)) ^ p * L1 +
        block_matrix_eval K (MvPolynomial.pderiv 0 (ternary_polynomial_lift a (n + 2) G)) ^ p * h_loc_19327 :=
    block_matrix_derivative_identity C0 (weighted_homogeneous_ternary_lift (by exact_mod_cast hwG))
  have analytic_geometry : block_matrix_eval K C0 = hom a (n + 2) (p * E) (dehomogenized_polynomial C0) :=
    block_eval_eq_hom_dehomogenization hC.hom hwc (le_of_eq (by push_cast [hE]; ring))
  rw [analytic_geometry, block_eval_partial_lift_derivative, block_eval_partial_lift_coeff_derivation] at h_loc_22855
  have h_loc_22445 := congrArg ι h_loc_22855
  simp only [map_sub, map_add, map_mul, map_pow, map_natCast] at h_loc_22445
  have h_le_2068 : 2 * (n + 2) * a ≤ 2 * (n + 2) * (a * (n + 2)) := polynomial_condition_of_integrality
  have h_le_6172 : 2 * (n + 2) ≤ 2 * (n + 2) * (a * (n + 2)) := fg_top_of_tower
  rw [h_ne_zero_699, hχ (e := p * E) hwc (le_of_eq (by push_cast [hE]; ring)),
    hχ (e := 2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2) * a) hg (le_of_eq (by push_cast [Nat.cast_sub h_le_2068]; ring)),
    hχ (e := 2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2)) hgt (le_of_eq (by push_cast [Nat.cast_sub h_le_6172]; ring)),
    h_loc_6508, h_loc_23139, h_loc_8410, height_aeval_le] at h_loc_22445
  have h_loc_17260 : (W ^ (2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2) * a)) ^ p * W ^ (p * (2 * (n + 2) * a + 1)) =
      W ^ (p + p * E) := by
    obtain ⟨r, hr⟩ : ∃ r, 2 * (n + 2) * (a * (n + 2)) = 2 * (n + 2) * a + r := ⟨_, (Nat.add_sub_cancel' h_le_2068).symm⟩
    rw [hE, ← pow_mul, ← pow_add, hr, Nat.add_sub_cancel_left]
    ring_nf
  have h_loc_7011 : (W ^ (2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2))) ^ p * W ^ (p * (2 * (n + 2) + 1)) =
      W ^ (p + p * E) := by
    obtain ⟨r, hr⟩ : ∃ r, 2 * (n + 2) * (a * (n + 2)) = 2 * (n + 2) + r := ⟨_, (Nat.add_sub_cancel' h_le_6172).symm⟩
    rw [hE, ← pow_mul, ← pow_add, hr, Nat.add_sub_cancel_left]
    ring_nf
  have h_loc_882 : half_support_integral - (E : IsFractionFieldImage K) * v1 * χ G ^ p =
      χ (dehomogenized_polynomial C0) + χ (derivative G) ^ p * S1 + χ (det_eq_vandermonde_sum G) ^ p * T1 := by
    apply mul_left_cancel₀ (pow_ne_zero (p + p * E) hW)
    linear_combination h_loc_22445 + χ (derivative G) ^ p * S1 * h_loc_17260 + χ (det_eq_vandermonde_sum G) ^ p * T1 * h_loc_7011
  have h_le_3689 : E ≤ M := by omega
  have h_le_6027 : p * (2 * (n + 2) * a + 1) ≤ M - E := by omega
  have h_le_3786 : p * (2 * (n + 2) + 1) ≤ M - E := by omega
  have h_le_847 : p * (2 * (n + 2) + 1) ≤ M := by omega
  have h_le_4790 : p * E ≤ M := by omega
  have h_le_8104 : p * (2 * (n + 2) * a + 1) ≤ 2 * (n + 2) * canonical_transform p a (n + 2) := scaled_corrections_integral_1
  have h_le_2997 : p * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * canonical_transform p a (n + 2) := h_le_5755
  have h_loc_745 : (2 : ℤ) * (n + 2) * (D.canonical_transform p a (n + 2) : ℕ) ≤ 2 * (n + 2) * ((canonical_transform p a (n + 2) : ℕ) : ℤ) := h_loc_574
  have hnk : (0 : ℤ) ≤ n * k := by positivity
  have h_loc_8175 : (0 : ℤ) ≤ (h_loc_17517 : ℕ) := by positivity
  have h_loc_15789 : (0 : ℤ) ≤ n * (h_loc_17517 : ℕ) := by positivity
  have hb1 : (0 : ℤ) ≤ 2 * (n + 2) * (p * a * (n + 2) * n + p * a + p - a * (n + 1)) :=
    mul_nonneg (by positivity) (by linarith)
  have cartier_operator_of_perfect_field : 2 * ((n + 2 : ℕ) : ℤ) * (D.canonical_transform p a (n + 2) : ℕ) ≤ ((2 * (n + 2) * canonical_transform p a (n + 2) : ℕ) : ℤ) := by
    push_cast; linarith
  have h_loc_1064 : 2 * ((n + 2 : ℕ) : ℤ) * (((D.canonical_transform p a (n + 2) : ℕ) : ℤ) - (a + 1) * p) ≤
      ((2 * (n + 2) * canonical_transform p a (n + 2) - p * (2 * (n + 2) * a + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_le_8104]; linarith
  have h_loc_22931 : 2 * ((n + 2 : ℕ) : ℤ) * (((D.canonical_transform p a (n + 2) : ℕ) : ℤ) - 2 * p) ≤
      ((2 * (n + 2) * canonical_transform p a (n + 2) - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_le_2997]; linarith
  have nat_matrix_to_real : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k) ≤ (M : ℕ) := by
    rw [hM]; push_cast; linarith
  have h_loc_2775 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k - o) ≤ ((M - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_le_847]; rw [hM]; push_cast; linarith
  have c1 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + h_loc_17517 - a * (n + 2 : ℕ)) ≤ ((M - E : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_le_3689]; rw [hM, hE]; push_cast; linarith
  have c2 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + h_loc_17517 - (a + 1) * p - a * (n + 2 : ℕ)) ≤
      ((M - E - p * (2 * (n + 2) * a + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_le_3689, Nat.cast_sub h_le_6027]; rw [hM, hE]; push_cast; linarith
  have curve_point_vanishing_of_fiber_hypotheses : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + h_loc_17517 - 2 * p - a * (n + 2 : ℕ)) ≤
      ((M - E - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_le_3689, Nat.cast_sub h_le_3786]; rw [hM, hE]; push_cast; linarith
  have h_loc_24307 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + a * (((n + 2 : ℕ) : ℤ) - 1)) ≤ ((M - p * E : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_le_4790]; rw [hM, hE, h_le_1648]; push_cast; linarith
  have h_loc_24170 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + a * (((n + 2 : ℕ) : ℤ) - 1)) ≤
      ((M - p - p * E : ℕ) : ℤ) := by
    rw [Nat.sub_sub]; push_cast [Nat.cast_sub h_le_7221]; rw [hM, hE, h_le_1648]; push_cast; linarith
  set eventually_zero_of_wronskian_eq_zero := block_matrix_eval K (ternary_polynomial_lift a (n + 2) G) with h_arg_4217
  set h_loc_14806 := singleton_height_bound_iff p a (n + 2) G C0 with h_arg_7658
  have h_loc_24011 : ι (hom a (n + 2) (2 * (n + 2) * δ) (C Δ) ^ p * bounded_ideal_neighborhood p a (n + 2) q qs definable_chart_fiber_condition) =
      W ^ M * (χ (C Δ) ^ p * (χ q + χ qs * S1 + χ definable_chart_fiber_condition * T1)) := by
    simp only [bounded_ideal_neighborhood, map_mul, map_add, map_pow]
    rw [hχ (e := 2 * (n + 2) * δ) (differential_height_constant a Δ) (le_of_eq (by push_cast; ring)),
      hχ (e := 2 * (n + 2) * canonical_transform p a (n + 2)) hq cartier_operator_of_perfect_field,
      hχ (e := 2 * (n + 2) * canonical_transform p a (n + 2) - p * (2 * (n + 2) * a + 1)) hqs h_loc_1064,
      hχ (e := 2 * (n + 2) * canonical_transform p a (n + 2) - p * (2 * (n + 2) + 1)) hqt h_loc_22931, h_loc_6508, h_loc_23139]
    have weighted_polynomial_value : (W ^ (2 * (n + 2) * δ)) ^ p * W ^ (2 * (n + 2) * canonical_transform p a (n + 2)) = W ^ M := by
      rw [hM, h_loc_19876, ← pow_mul, ← pow_add]; ring_nf
    have projective_realization_bound := pow_sub_mul_pow W h_le_8104
    have exists_common_period_mod_ideal := pow_sub_mul_pow W h_le_2997
    linear_combination χ (C Δ) ^ p * (χ q + χ qs * S1 + χ definable_chart_fiber_condition * T1) * weighted_polynomial_value +
      (W ^ (2 * (n + 2) * δ)) ^ p * χ (C Δ) ^ p * χ qs * S1 * projective_realization_bound +
      (W ^ (2 * (n + 2) * δ)) ^ p * χ (C Δ) ^ p * χ definable_chart_fiber_condition * T1 * exists_common_period_mod_ideal
  have etale_solution_span_pow : ι (hom a (n + 2) M R) = W ^ M * χ R := hχ hR nat_matrix_to_real
  have h_loc_16320 : ι (hom a (n + 2) (M - p * (2 * (n + 2) + 1)) R' * h_loc_19327) = W ^ M * (χ R' * T1) := by
    rw [map_mul, hχ hR' h_loc_2775, h_loc_23139]
    linear_combination χ R' * T1 * pow_sub_mul_pow W h_le_847
  have t1 : ι (eventually_zero_of_wronskian_eq_zero * hom a (n + 2) (M - E) k1') = W ^ M * (χ G * χ k1') := by
    rw [map_mul, h_ne_zero_699, hχ tez_100 c1]
    linear_combination χ G * χ k1' * pow_sub_mul_pow W h_le_3689
  have t2 : ι (eventually_zero_of_wronskian_eq_zero * hom a (n + 2) (M - E - p * (2 * (n + 2) * a + 1)) ad_inclusion_eq * L1) =
      W ^ M * (χ G * χ ad_inclusion_eq * S1) := by
    rw [map_mul, map_mul, h_ne_zero_699, hχ twm_100 c2, h_loc_6508]
    linear_combination χ G * χ ad_inclusion_eq * S1 * (W ^ E * pow_sub_mul_pow W h_le_6027 + pow_sub_mul_pow W h_le_3689)
  have matrix_submodule_bound_combined : ι (eventually_zero_of_wronskian_eq_zero * hom a (n + 2) (M - E - p * (2 * (n + 2) + 1)) h_arg_11510 * h_loc_19327) =
      W ^ M * (χ G * χ h_arg_11510 * T1) := by
    rw [map_mul, map_mul, h_ne_zero_699, hχ analytic_tensor_entry curve_point_vanishing_of_fiber_hypotheses, h_loc_23139]
    linear_combination χ G * χ h_arg_11510 * T1 * (W ^ E * pow_sub_mul_pow W h_le_3786 + pow_sub_mul_pow W h_le_3689)
  have h_loc_2540 : ι (h_loc_14806 * hom a (n + 2) (M - p * E) ρ) = W ^ M * (half_support_integral * χ ρ) := by
    rw [map_mul, h_loc_8410, hχ hρ h_loc_24307]
    linear_combination half_support_integral * χ ρ * pow_sub_mul_pow W h_le_4790
  have h_loc_3252 : ι (eventually_zero_of_wronskian_eq_zero ^ p * ((E : block_matrix_data K) * MvPolynomial.X (2, 1) * hom a (n + 2) (M - p - p * E) ρ)) =
      W ^ M * (χ G ^ p * (E : IsFractionFieldImage K) * v1 * χ ρ) := by
    rw [map_mul, map_pow, h_ne_zero_699, map_mul, map_mul, map_natCast, height_aeval_le, hχ hρ h_loc_24170]
    have f : W ^ (M - p - p * E) * W ^ (p + p * E) = W ^ M := by rw [Nat.sub_sub]; exact pow_sub_mul_pow W h_le_7221
    linear_combination χ G ^ p * (E : IsFractionFieldImage K) * v1 * χ ρ * f
  have key : hom a (n + 2) (2 * (n + 2) * δ) (C Δ) ^ p * bounded_ideal_neighborhood p a (n + 2) q qs definable_chart_fiber_condition =
      hom a (n + 2) M R + hom a (n + 2) (M - p * (2 * (n + 2) + 1)) R' * h_loc_19327 +
        eventually_zero_of_wronskian_eq_zero * hom a (n + 2) (M - E) k1' + eventually_zero_of_wronskian_eq_zero * hom a (n + 2) (M - E - p * (2 * (n + 2) * a + 1)) ad_inclusion_eq * L1 +
        eventually_zero_of_wronskian_eq_zero * hom a (n + 2) (M - E - p * (2 * (n + 2) + 1)) h_arg_11510 * h_loc_19327 + h_loc_14806 * hom a (n + 2) (M - p * E) ρ -
        eventually_zero_of_wronskian_eq_zero ^ p * ((E : block_matrix_data K) * MvPolynomial.X (2, 1) * hom a (n + 2) (M - p - p * E) ρ) := by
    apply block_algebra_map_injective
    rw [h_loc_24011]
    simp only [map_add, map_sub]
    rw [etale_solution_span_pow, h_loc_16320, t1, t2, matrix_submodule_bound_combined, h_loc_2540, h_loc_3252]
    linear_combination W ^ M * (r1 + S1 * r2 + T1 * add_le_mul_add_div - χ ρ * h_loc_882)
  refine ⟨?_, ?_, ?_⟩
  ·
    have wt : ∀ {φ : block_matrix_data K} {m m' : ℕ}, m = m' → φ.IsWeightedHomogeneous (norm_kronecker_eq_mul (exponent_triple a (n + 2)) p) m →
        φ.IsWeightedHomogeneous (norm_kronecker_eq_mul (exponent_triple a (n + 2)) p) m' := fun h hφ => h ▸ hφ
    have e1 := weighted_homogeneous_extended_weights (K := K) p hq cartier_operator_of_perfect_field
    have e2 := (weighted_homogeneous_extended_weights (K := K) p hqs h_loc_1064).mul
      (leading_term_formula (K := K) a (n + 2) p (2 * (n + 2) * a) 1)
    have spe_100 := (weighted_homogeneous_extended_weights (K := K) p hqt h_loc_22931).mul
      (leading_term_formula (K := K) a (n + 2) p (2 * (n + 2)) 0)
    unfold bounded_ideal_neighborhood
    exact (e1.add (wt (by simp [exponent_triple]; omega) e2)).add (wt (by simp [exponent_triple]; omega) spe_100)
  ·
    have hypersurface_presentation_inr : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k) +
        ((2 * (n + 2) * canonical_transform p a (n + 2) + 2 * (n + 2) * shifted_commutator_sandwich_eq_zero p (n + 2) : ℕ) : ℤ) ≤ (M : ℕ) := by
      rw [hM, h_loc_19876, hk]; push_cast; linarith
    have h_loc_24853 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k - o) +
        ((2 * (n + 2) * canonical_transform p a (n + 2) + 2 * (n + 2) * shifted_commutator_sandwich_eq_zero p (n + 2) : ℕ) : ℤ) ≤
          ((M - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub h_le_847]; rw [hM, h_loc_19876, hk]; push_cast; linarith
    obtain ⟨A, hA'⟩ := variable_pow_dvd_hom (K := K) hR hypersurface_presentation_inr
    obtain ⟨B, hB⟩ := variable_pow_dvd_hom (K := K) hR' h_loc_24853
    have m0 : (MvPolynomial.X (2, 0) : block_matrix_data K) ^ (2 * (n + 2) * canonical_transform p a (n + 2) + 2 * (n + 2) * shifted_commutator_sandwich_eq_zero p (n + 2)) ∈
        Ideal.span {MvPolynomial.X (2, 0) ^ (2 * (n + 2) * canonical_transform p a (n + 2) + 2 * (n + 2) * shifted_commutator_sandwich_eq_zero p (n + 2)), eventually_zero_of_wronskian_eq_zero, h_loc_14806} :=
      Ideal.subset_span (Set.mem_insert _ _)
    have h_mem_992 : eventually_zero_of_wronskian_eq_zero ∈ Ideal.span {(MvPolynomial.X (2, 0) : block_matrix_data K) ^ (2 * (n + 2) * canonical_transform p a (n + 2) +
        2 * (n + 2) * shifted_commutator_sandwich_eq_zero p (n + 2)), eventually_zero_of_wronskian_eq_zero, h_loc_14806} := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have h_mem_1867 : h_loc_14806 ∈ Ideal.span {(MvPolynomial.X (2, 0) : block_matrix_data K) ^ (2 * (n + 2) * canonical_transform p a (n + 2) +
        2 * (n + 2) * shifted_commutator_sandwich_eq_zero p (n + 2)), eventually_zero_of_wronskian_eq_zero, h_loc_14806} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    rw [key, hA', hB]
    exact sub_mem (add_mem (add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ m0)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m0))) (Ideal.mul_mem_right _ _ h_mem_992))
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h_mem_992))) (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h_mem_992)))
      (Ideal.mul_mem_right _ _ h_mem_1867)) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ h_mem_992 p (by omega)))
  ·
    intro ξ h0 h_loc_21736 hw eva_108 hQ
    apply eva_108
    have hk' := congrArg (MvPolynomial.eval ξ) key
    rw [h_arg_7841] at hk'
    simp only [map_add, map_sub, map_mul, map_pow, hQ, h0, h_loc_21736, mul_zero, zero_mul, add_zero, sub_zero,
      zero_pow (show p ≠ 0 by omega)] at hk'
    rw [eval_split_polynomial_substitution hR nat_matrix_to_real ξ hw, eval_split_polynomial_substitution hR' h_loc_2775 ξ hw] at hk'
    have f := pow_sub_mul_pow (ξ (2, 0)) h_le_847
    have abv_100 : ξ (2, 0) ^ (p * (2 * (n + 2) + 1)) * aeval_section_eq_inv_smul R (ξ (0, 0) / ξ (2, 0) ^ (2 * (n + 2)))
        (ξ (1, 0) / ξ (2, 0) ^ (2 * (n + 2) * a)) + aeval_section_eq_inv_smul R' (ξ (0, 0) / ξ (2, 0) ^ (2 * (n + 2)))
        (ξ (1, 0) / ξ (2, 0) ^ (2 * (n + 2) * a)) * MvPolynomial.eval ξ (lead p (2 * (n + 2)) 0) = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero (M - p * (2 * (n + 2) + 1)) hw)
      linear_combination aeval_section_eq_inv_smul R (ξ (0, 0) / ξ (2, 0) ^ (2 * (n + 2))) (ξ (1, 0) / ξ (2, 0) ^ (2 * (n + 2) * a)) * f - hk'
    field_simp
    linear_combination abv_100

end w_arith.IntegralPoints_1
