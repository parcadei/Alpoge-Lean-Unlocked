module
public import P.ValuationUnitChart_M63323

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_10

open MvPolynomial Fintype w_arith.AbelianHeights_1.GradedOperatorExpansion.local_bound_of_relation_and_growth

theorem aeval_scaled_algebra_map_of_homogeneous {ι S : Type} [CommRing S] [Algebra ℤ S] {φ : MvPolynomial ι ℤ} {d : ℕ}
    (hφ : φ.IsHomogeneous d) (c : ι → S) (x : S) :
    aeval (fun j => x * c j) φ = x ^ d * aeval c φ := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hφ.degree_eq_sum_deg_support hm]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem eq_of_cross_pow_eq {a b j w : ℕ} (ha : 0 < a) (hb : 0 < b) (hj : j ≠ w)
    (h : a ^ j * b ^ w = b ^ j * a ^ w) : a = b := by
  wlog hlt : j < w generalizing j w
  · exact this (Ne.symm hj) (by rw [mul_comm (a ^ w), mul_comm (b ^ w)]; exact h.symm)
      (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hj))
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hpos : 0 < a ^ j * b ^ j := by positivity
  have h2 : a ^ j * b ^ j * b ^ (e + 1) = a ^ j * b ^ j * a ^ (e + 1) := by
    calc a ^ j * b ^ j * b ^ (e + 1) = a ^ j * b ^ (j + e + 1) := by ring
      _ = b ^ j * a ^ (j + e + 1) := h
      _ = a ^ j * b ^ j * a ^ (e + 1) := by ring
  exact (Nat.pow_left_injective (Nat.succ_ne_zero e) (Nat.eq_of_mul_eq_mul_left hpos h2)).symm

public theorem weighted_norm_mul_le : ValuationUnitChart := by
  intro K L _ _ _ _ s ρ n ι α β _ _ w θ u T hT C
  classical
  haveI : CharZero K := RingHom.charZero (algebraMap K L)
  set c : Fin (n + 2) → K := fun j => ∑ q, (C.ℓ j q : K) * (w (u q.1) * w (θ q.2.1) ^ ρ * w (θ q.2.2)) with hc
  have h_loc_17562 : ∀ j, filtered_piece_le_homogeneous_image C.ℓ ρ θ u (derivation_minor_term T w) j = T * algebraMap K L (c j) := by
    intro j
    simp only [filtered_piece_le_homogeneous_image, exists_homogeneous_tensor_poly, derivation_minor_term, hc, map_sum, map_mul, map_pow, map_intCast, Finset.mul_sum, Option.elim]
    exact Finset.sum_congr rfl fun q _ => by ring
  set ψ : MvPolynomial (Fin (n + 2)) ℤ →ₐ[ℤ] Polynomial K :=
    aeval fun j => Polynomial.X * Polynomial.C (c j) with hψ
  have h_loc_15209 : ∀ p, Polynomial.aeval T (ψ p) = aeval (cone_coordinates_1 C) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C z => simp
    | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
    | mul_X p j hp =>
      rw [map_mul, map_mul, map_mul, hp]
      simp only [hψ, aeval_X, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, cone_coordinates_1, h_loc_17562]
  have h_loc_19459 : ∀ p : MvPolynomial (Option ι) ℤ,
      Polynomial.aeval T (aeval (fun o : Option ι => o.elim Polynomial.X fun i => Polynomial.C (w i)) p) =
        aeval (derivation_minor_term T w) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C z => simp
    | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
    | mul_X p o hp =>
      rw [map_mul, map_mul, map_mul, hp]
      cases o <;> simp [derivation_minor_term]
  have h_diff_20 : (aeval w C.den : K) ≠ 0 := C.ne_zero.2.2
  set R : Polynomial K := Polynomial.C (aeval w C.den : K)⁻¹ *
    aeval (fun o : Option ι => o.elim Polynomial.X fun i => Polynomial.C (w i)) C.Y with hR
  have h_le_1577 : Polynomial.aeval T R = C.y := by
    rw [hR, map_mul, h_loc_19459, Polynomial.aeval_C, ← C.exists_relation_nonzero_mod_residue.1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h_diff_20,
      map_one, one_mul]
  clear_value R
  set G : Polynomial (Polynomial K) := C.F.map ψ.toRingHom with hG
  have h_measurable_43 : G.Monic := C.monic.map _
  have h_le_8386 : G.natDegree = C.F.natDegree := C.monic.natDegree_map _
  have hne_106 : G ≠ 0 := h_measurable_43.ne_zero
  have h_loc_24413 : G.eval R = 0 := by
    apply (transcendental_iff_injective.mp hT)
    have h1 := Polynomial.hom_eval₂ C.F ψ.toRingHom (Polynomial.aeval T : Polynomial K →ₐ[K] L).toRingHom R
    have h2 : (Polynomial.aeval T : Polynomial K →ₐ[K] L).toRingHom.comp ψ.toRingHom =
        (aeval (cone_coordinates_1 C)).toRingHom := RingHom.ext fun p => h_loc_15209 p
    rw [h2] at h1
    rw [map_zero, hG, Polynomial.eval_map]
    refine h1.trans ?_
    rw [show (Polynomial.aeval T : Polynomial K →ₐ[K] L).toRingHom R = C.y from h_le_1577]
    exact (C.minimal C.F).2 dvd_rfl
  have eval_weighted_homogeneous_smul_1 : ∀ a : K, a ≠ 0 →
      G.eval (Polynomial.C (a⁻¹ ^ C.wt) * Polynomial.aeval (Polynomial.C a * Polynomial.X) R) = 0 := by
    intro a ha
    set σa : Polynomial K →ₐ[K] Polynomial K := Polynomial.aeval (Polynomial.C a * Polynomial.X) with h_loc_16077
    have h_loc_249 : ∀ p, σa (ψ p) = aeval (fun j => Polynomial.C a * (Polynomial.X * Polynomial.C (c j))) p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C z => simp [h_loc_16077, hψ]
      | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
      | mul_X p j hp =>
        rw [map_mul, map_mul, map_mul, hp]
        simp only [hψ, h_loc_16077, aeval_X, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.algebraMap_eq]
        ring
    have key : Polynomial.C (a ^ (C.F.natDegree * C.wt)) *
        G.eval (Polynomial.C (a⁻¹ ^ C.wt) * σa R) = σa (G.eval R) := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum, Finset.mul_sum, h_le_8386]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ C.F.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hs : a ^ (C.F.natDegree * C.wt) * (a⁻¹ ^ C.wt) ^ i = a ^ ((C.F.natDegree - i) * C.wt) := by
        have h : C.F.natDegree * C.wt = (C.F.natDegree - i) * C.wt + i * C.wt := by
          rw [← add_mul, Nat.sub_add_cancel hi']
        rw [h, pow_add, ← pow_mul, inv_pow, mul_assoc, mul_comm i C.wt, mul_inv_cancel₀ (pow_ne_zero _ ha),
          mul_one]
      have hcoeff : σa (G.coeff i) = Polynomial.C (a ^ ((C.F.natDegree - i) * C.wt)) * G.coeff i := by
        rw [hG, Polynomial.coeff_map]
        change σa (ψ (C.F.coeff i)) = _ * ψ (C.F.coeff i)
        have hh := aeval_scaled_algebra_map_of_homogeneous (C.homogeneous i hi')
          (fun j => Polynomial.X * Polynomial.C (c j)) (Polynomial.C a)
        beta_reduce at hh
        rw [h_loc_249, hh, map_pow]
      rw [map_mul σa (G.coeff i) (R ^ i), map_pow σa R i, hcoeff, ← hs,
        map_mul Polynomial.C (a ^ (C.F.natDegree * C.wt)) ((a⁻¹ ^ C.wt) ^ i), mul_pow,
        ← map_pow Polynomial.C (a⁻¹ ^ C.wt) i]
      ring
    have h0 := key
    rw [h_loc_24413, map_zero] at h0
    exact (mul_eq_zero.1 h0).resolve_left (by simp [ha])
  have eva_108 : ∀ k : ℕ, ((k : K) + 1) ≠ 0 := fun k => Nat.cast_add_one_ne_zero k
  let FinitelyGeneratedRelAlgClosedBase : ℕ → Polynomial K := fun k => Polynomial.C (((k : K) + 1)⁻¹ ^ C.wt) *
    Polynomial.aeval (Polynomial.C ((k : K) + 1) * Polynomial.X) R
  have hmaps : ∀ k ∈ Finset.range (C.F.natDegree + 1), FinitelyGeneratedRelAlgClosedBase k ∈ G.roots.toFinset := by
    intro k _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne_106]
    exact eval_weighted_homogeneous_smul_1 _ (eva_108 k)
  have hcard : G.roots.toFinset.card < (Finset.range (C.F.natDegree + 1)).card := by
    rw [Finset.card_range]
    calc G.roots.toFinset.card ≤ Multiset.card G.roots := Multiset.toFinset_card_le _
      _ ≤ G.natDegree := Polynomial.card_roots' G
      _ < C.F.natDegree + 1 := by rw [h_le_8386]; omega
  obtain ⟨shifted_commutator_sandwich_eq_zero, _, mul_106, _, hk, h_loc_5482⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have h_loc_16179 : ∀ j, j ≠ C.wt → R.coeff j = 0 := by
    intro j hj
    by_contra hr
    have h := congrArg (fun p => Polynomial.coeff p j) h_loc_5482
    simp only [FinitelyGeneratedRelAlgClosedBase, Polynomial.coeff_C_mul, ← Polynomial.comp_eq_aeval, Polynomial.comp_C_mul_X_coeff] at h
    have e1 : ((shifted_commutator_sandwich_eq_zero : K) + 1)⁻¹ ^ C.wt * ((shifted_commutator_sandwich_eq_zero : K) + 1) ^ C.wt = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (eva_108 shifted_commutator_sandwich_eq_zero), one_pow]
    have e2 : ((mul_106 : K) + 1)⁻¹ ^ C.wt * ((mul_106 : K) + 1) ^ C.wt = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (eva_108 mul_106), one_pow]
    have h3 : R.coeff j * (((shifted_commutator_sandwich_eq_zero : K) + 1) ^ j * ((mul_106 : K) + 1) ^ C.wt - ((mul_106 : K) + 1) ^ j * ((shifted_commutator_sandwich_eq_zero : K) + 1) ^ C.wt)
        = 0 := by
      linear_combination (((shifted_commutator_sandwich_eq_zero : K) + 1) ^ C.wt * ((mul_106 : K) + 1) ^ C.wt) * h -
        (R.coeff j * ((shifted_commutator_sandwich_eq_zero : K) + 1) ^ j * ((mul_106 : K) + 1) ^ C.wt) * e1 +
        (R.coeff j * ((mul_106 : K) + 1) ^ j * ((shifted_commutator_sandwich_eq_zero : K) + 1) ^ C.wt) * e2
    have h4 := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hr)
    have hN : (shifted_commutator_sandwich_eq_zero + 1) ^ j * (mul_106 + 1) ^ C.wt = (mul_106 + 1) ^ j * (shifted_commutator_sandwich_eq_zero + 1) ^ C.wt := by exact_mod_cast h4
    have := eq_of_cross_pow_eq (Nat.succ_pos shifted_commutator_sandwich_eq_zero) (Nat.succ_pos mul_106) hj hN
    omega
  refine ⟨R.coeff C.wt, ?_⟩
  have h_loc_18034 : R = Polynomial.C (R.coeff C.wt) * Polynomial.X ^ C.wt := by
    ext j
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · rw [h]
    · exact h_loc_16179 j h
  calc C.y = Polynomial.aeval T R := h_le_1577.symm
    _ = Polynomial.aeval T (Polynomial.C (R.coeff C.wt) * Polynomial.X ^ C.wt) := congrArg _ h_loc_18034
    _ = algebraMap K L (R.coeff C.wt) * T ^ C.wt := by simp

end w_arith.AbelianHeights_1.GradedOperatorExpansion.integral_extension_condition_10
