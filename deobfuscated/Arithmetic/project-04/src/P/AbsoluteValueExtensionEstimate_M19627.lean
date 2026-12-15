module
public import P.AdmissibleMultiIndex_M34581
public import P.PeriodDegreeBoundOfIntegral_M58619

@[expose] public section

namespace w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
open MvPolynomial multiindex_polynomial_bound

private theorem lt_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b < G b :=
  calc b < (b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem pow_le_of_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) {c x y : ℕ} (hx : x ≤ c + 2)
    (hy : y ≤ c + 2) : x ^ y ≤ G c :=
  (Nat.pow_le_pow_left hx _).trans ((Nat.pow_le_pow_right (by omega) hy).trans (hG.2 c))

private theorem iterate_le_iterate_add {G : ℕ → ℕ} (hG : Num_100 G) (b i k : ℕ) :
    G^[i] b ≤ G^[i + k] b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans (lt_prime_power_window hG _).le

private theorem absolute_value_extension_estimate {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    G (g + 1) ≤ G' g ∧ (2 ^ G (G (g + 1))).factorial ≤ G' g ∧ 2 ^ g ≤ G' g ∧
      G (g + 1) * ((G (g + 1) + 1) ^ g * ((2 ^ G (G (g + 1))).factorial * 2 ^ G (G (g + 1)))) *
        (2 ^ g) ^ G (g + 1) ≤ 2 ^ G' g := by
  obtain ⟨hG, hG'⟩ := h
  have hs : ∀ i, G^[i + 1] g = G (G^[i] g) := fun i => Function.iterate_succ_apply' _ _ _
  have hle : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi => by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
    exact (hk ▸ iterate_le_iterate_add hG g i k).trans (hG' g)
  have h1 : G g = G^[1] g := rfl
  have hB : G (g + 1) ≤ G^[2] g := by
    rw [hs 1, ← h1]
    exact hG.1 (lt_prime_power_window hG g)
  have hg2 : g ≤ G^[2] g := iterate_le_iterate_add hG g 0 2
  have h_le_2615 : G (G (g + 1)) ≤ G^[3] g := by rw [hs 2]; exact hG.1 hB
  have hN : 2 ^ G (G (g + 1)) ≤ G^[4] g := by
    rw [hs 3]
    exact (pow_le_of_prime_power_window hG (by omega) (by omega)).trans (hG.1 h_le_2615)
  have hR : (2 ^ G (G (g + 1))).factorial ≤ G^[5] g := by
    rw [hs 4]
    exact (Nat.factorial_le_pow _).trans ((pow_le_of_prime_power_window hG (by omega) (by omega)).trans (hG.1 hN))
  have neg_three_quarters_lt_im : G^[3] g ≤ G^[4] g := iterate_le_iterate_add hG g 3 1
  have h_le_2079 : G^[4] g ≤ G^[5] g := iterate_le_iterate_add hG g 4 1
  have h_loc_10886 : G^[2] g ≤ G^[3] g := iterate_le_iterate_add hG g 2 1
  have h_le_4644 : (G (g + 1) + 1) ^ g ≤ G^[3] g := by
    rw [hs 2]
    exact pow_le_of_prime_power_window hG (by omega) (by omega)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (2 ^ g) ^ G (g + 1) ≤ G^[4] g := by
    rw [← pow_mul, hs 3]
    refine pow_le_of_prime_power_window hG (by omega) ?_
    have : g * G (g + 1) ≤ G^[3] g := by
      rw [hs 2]
      have hsq : G^[2] g * G^[2] g ≤ (G^[2] g + 2) ^ 2 := by nlinarith
      exact (Nat.mul_le_mul hg2 hB).trans (hsq.trans (pow_le_of_prime_power_window hG (le_refl _) (by omega)))
    omega
  have h4 : 4 ≤ G^[5] g := by
    have h_lt_190 : G^[1] g ≤ G^[5] g := iterate_le_iterate_add hG g 1 4
    rw [Function.iterate_one] at h_lt_190
    refine le_trans ?_ ((hG.2 g).trans h_lt_190)
    exact (Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) 2).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have height_bound_prod : G (g + 1) * ((G (g + 1) + 1) ^ g * ((2 ^ G (G (g + 1))).factorial *
      2 ^ G (G (g + 1)))) * (2 ^ g) ^ G (g + 1) ≤ (G^[5] g) ^ 5 := by
    calc _ ≤ G^[5] g * (G^[5] g * (G^[5] g * G^[5] g)) * G^[5] g :=
          Nat.mul_le_mul (Nat.mul_le_mul (hB.trans (h_loc_10886.trans (neg_three_quarters_lt_im.trans h_le_2079)))
            (Nat.mul_le_mul (h_le_4644.trans (neg_three_quarters_lt_im.trans h_le_2079)) (Nat.mul_le_mul hR (hN.trans h_le_2079))))
            (parabolic_lie_automorphism_exp_of_nilpotent_ad.trans h_le_2079)
      _ = (G^[5] g) ^ 5 := by ring
  refine ⟨hB.trans (hle 2 (by norm_num)), hR.trans (hle 5 (by norm_num)),
    (pow_le_of_prime_power_window (c := g) hG (by omega) (by omega)).trans ((hG.1 hg2).trans ?_), ?_⟩
  · rw [← hs 2]
    exact hle 3 (by norm_num)
  · refine height_bound_prod.trans ((pow_le_of_prime_power_window (c := G^[5] g) hG (by omega) (by omega)).trans ?_)
    rw [← hs 5]
    exact (hle 6 (by norm_num)).trans Nat.lt_two_pow_self.le

private theorem alg_of_size_normalized_eval {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ}
    {p : MvPolynomial τ ℤ} (hp : Bounded_1 g p) : Alg_102 (g + 1) y (aeval y p) := by
  refine ⟨X none - rename some p, fun h0 => ?_, ⟨?_, ?_⟩, ?_⟩
  · have := congrArg (eval fun o : Option τ => o.elim (eval 0 p + 1) 0) h0
    simp [eval_rename, Function.comp_def] at this
  · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_X _).le.trans (by omega))
      ((totalDegree_rename_le _ _).trans (hp.1.trans (by omega))))
  · change sum_nat_abs_coeff (X none - rename some p) ≤ 2 ^ (g + 1)
    have h_loc_25116 : sum_nat_abs_coeff (rename some p) ≤ sum_nat_abs_coeff p := by
      rw [rename_eq_aeval]
      refine (polynomial_height_aeval_le _ le_rfl (fun i => ?_) p).trans (by simp)
      simpa using (height_variable_pow (some i) 1).le
    have hX : sum_nat_abs_coeff (X none : MvPolynomial (Option τ) ℤ) = 1 := by simpa using height_variable_pow none 1
    have := (polynomial_height_add_le_3 (X none) (-rename some p)).trans
      (Nat.add_le_add hX.le ((polynomial_height_neg _).le.trans (h_loc_25116.trans hp.2)))
    rw [sub_eq_add_neg, pow_succ]
    have := Nat.one_le_two_pow (n := g)
    omega
  · simp [aeval_rename, Function.comp_def]

private theorem exists_bounded_rational_representation_1 {K : Type} [Field K] [CharZero K] {n : ℕ}
    {w : Empty → K} {x : K} (h : Quo_100 n w x) : ∃ p q : ℤ, q ≠ 0 ∧ p.natAbs ≤ 2 ^ n ∧
      q.natAbs ≤ 2 ^ n ∧ (q : K) * x = p := by
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hab⟩ := h
  have complex_linear_part_basis : aeval w a = (a.coeff 0 : K) := by
    conv_lhs => rw [a.eq_C_of_isEmpty]
    simp
  have antilinear_part_eq : aeval w b = (b.coeff 0 : K) := by
    conv_lhs => rw [b.eq_C_of_isEmpty]
    simp
  rw [complex_linear_part_basis, antilinear_part_eq] at hab
  rw [antilinear_part_eq] at analytic_polynomial_condition_of_special_linear
  exact ⟨a.coeff 0, b.coeff 0, fun h => analytic_polynomial_condition_of_special_linear (by simp [h]),
    (nat_abs_coeff_le_height a 0).trans ha.2, (nat_abs_coeff_le_height b 0).trans hb.2, hab⟩

private theorem aeval_int_eq_map_rat_1 {ι K : Type} [CommRing K] [Algebra (MvPolynomial ι ℚ) K]
    (p : MvPolynomial ι ℤ) : aeval (fun i => algebraMap (MvPolynomial ι ℚ) K (X i)) p =
      algebraMap (MvPolynomial ι ℚ) K (map (Int.castRingHom ℚ) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem exists_kernel_relation {G G' : ℕ → ℕ} (hlift : Lift G G') (har_101 : Pol_100.Quot G)
    (hInt : Pol_100.Integral G) {g m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : κ → MvPolynomial ι ℤ) (hcard : Fintype.card ι + Fintype.card κ + m ≤ g)
    (hf : ∀ k, (f k).IsHomogeneous m ∧ Bounded_1 g (f k)) (hι : 1 ≤ Fintype.card ι)
    (h_loc_11640 : ∀ i, IsIntegral (Algebra.adjoin ℚ (Set.range fun k =>
      map (Int.castRingHom ℚ) (f k))) (X i : MvPolynomial ι ℚ))
    (K : Type) [Field K] [CharZero K] [Algebra (MvPolynomial ι ℚ) K]
    (hK : Function.Injective (algebraMap (MvPolynomial ι ℚ) K)) (i : ι) :
    ∃ a : κ → MvPolynomial ι ℤ,
      (∀ k, (a k).IsHomogeneous (G (g + 1) - m) ∧ Bounded_1 (G' g) (a k)) ∧
        ∑ k, a k * f k = C ((2 ^ G (G (g + 1))).factorial : ℤ) * X i ^ G (g + 1) := by
  classical
  obtain ⟨h_lt_646, -, -, height_bound_prod⟩ := absolute_value_extension_estimate hlift g
  set B := G (g + 1) with h_arg_4920
  set bounded_range_condition := 2 ^ G B with h_le_7275
  set R := bounded_range_condition.factorial with h_loc_18331
  have hgB : g + 1 ≤ B := (lt_prime_power_window hlift.1 (g + 1)).le
  let ψ := (algebraMap (MvPolynomial ι ℚ) K).toRatAlgHom
  let y : ι → K := fun j => algebraMap (MvPolynomial ι ℚ) K (X j)
  have hy : AlgebraicIndependent ℚ y := (algebraicIndependent_X ι ℚ).map' (f := ψ) hK
  let E : FinitelyIndexedField := { K := K, τ := ι, y := y, indep := hy }
  have hyp : ∀ p : MvPolynomial ι ℤ,
      aeval y p = algebraMap (MvPolynomial ι ℚ) K (map (Int.castRingHom ℚ) p) :=
    aeval_int_eq_map_rat_1
  have hinj : Function.Injective (aeval y : MvPolynomial ι ℤ → K) := fun p q h => by
    rw [hyp, hyp] at h
    exact map_injective _ Int.cast_injective (hK h)
  let z : κ → K := fun k => aeval y (f k)
  let c0 : Empty → K := fun e => e.elim
  have h_loc_246 : E.Inv_100 (g + 1) c0 := ⟨by change Fintype.card ι ≤ g + 1; omega, by simp,
    fun e => e.elim⟩
  have h_loc_15819 : E.Inv_100 (g + 1) z := ⟨by change Fintype.card ι ≤ g + 1; omega, by omega,
    fun k => alg_of_size_normalized_eval y (hf k).2⟩
  have h_loc_14819 : E.Inv_100 B c0 := ⟨by change Fintype.card ι ≤ B; omega, by simp, fun e => e.elim⟩
  have hx : Alg_102 (g + 1) E.y (y i) := by
    have h_loc_15161 : Bounded_1 g (X i : MvPolynomial ι ℤ) := ⟨(totalDegree_X i).le.trans (by omega),
      by change sum_nat_abs_coeff _ ≤ _; simpa using (height_variable_pow i 1).le.trans Nat.one_le_two_pow⟩
    simpa using alg_of_size_normalized_eval y h_loc_15161
  have hint : IsIntegral (Algebra.adjoin (gen c0) (Set.range z)) (y i) := by
    let exists_preimage_of_mem_degree_zero := Algebra.adjoin ℚ (Set.range fun k => map (Int.castRingHom ℚ) (f k))
    let S0 := Algebra.adjoin (gen c0) (Set.range z)
    have hle : exists_preimage_of_mem_degree_zero ≤ (S0.restrictScalars ℚ).comap ψ := Algebra.adjoin_le (by
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_comap, Subalgebra.mem_restrictScalars]
      have : ψ (map (Int.castRingHom ℚ) (f k)) = z k := (hyp (f k)).symm
      rw [this]
      exact Algebra.subset_adjoin ⟨k, rfl⟩)
    let φ : exists_preimage_of_mem_degree_zero →+* S0 :=
      { toFun := fun r => ⟨ψ r, hle r.2⟩
        map_one' := Subtype.ext (map_one ψ)
        map_mul' := fun a b => Subtype.ext (map_mul ψ (a : MvPolynomial ι ℚ) b)
        map_zero' := Subtype.ext (map_zero ψ)
        map_add' := fun a b => Subtype.ext (map_add ψ (a : MvPolynomial ι ℚ) b) }
    exact IsIntegral.map_of_comp_eq φ ψ.toRingHom (RingHom.ext fun r => rfl) (h_loc_11640 i)
  obtain ⟨W, h_loc_23711, h_loc_999, h_cont_42, h_loc_4569⟩ := hInt E (g + 1) Empty κ c0 z (y i) h_loc_246 h_loc_15819 hx hint
  set d := W.natDegree with hd
  have hq : ∀ j α, ∃ e : ℤ, (e : K) = R * ((W.coeff j).coeff α : K) ∧ e.natAbs ≤ R * bounded_range_condition := by
    intro j α
    obtain ⟨p, q, tan_101, hp, hqb, hpq⟩ := exists_bounded_rational_representation_1
      (har_101 E B Empty c0 _ h_loc_14819 ((h_cont_42 j).2 α) ((W.coeff j).coeff α).2)
    have hdvd : q ∣ (R : ℤ) := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2
      (Nat.dvd_factorial (Int.natAbs_pos.2 tan_101) hqb))
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨p * t, ?_, ?_⟩
    · have backward_orbit_weight_2 : (R : K) = (q : K) * t := by exact_mod_cast ht
      rw [backward_orbit_weight_2, Int.cast_mul, ← hpq]
      ring
    · have h_le_6537 : t.natAbs ≤ R := by
        have := congrArg Int.natAbs ht
        rw [Int.natAbs_mul, Int.natAbs_natCast] at this
        rw [this]
        exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 tan_101)
      rw [Int.natAbs_mul, mul_comm]
      exact Nat.mul_le_mul h_le_6537 hp
  choose cf hcf using hq
  let qp : ℕ → MvPolynomial κ ℤ := fun j => ∑ α ∈ (W.coeff j).support, monomial α (cf j α)
  have h_loc_11889 : ∀ j, aeval z (qp j) = R * aeval z (W.coeff j) := by
    intro j
    conv_rhs => rw [(W.coeff j).as_sum]
    simp only [qp, map_sum, aeval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← mul_assoc]
    congr 1
    simp only [eq_intCast]
    exact (hcf j α).1
  have hrel : C (R : ℤ) * X i ^ d + ∑ j ∈ Finset.range d, aeval f (qp j) * X i ^ j = 0 := by
    apply hinj
    have haf : ∀ q, aeval y (aeval f q) = aeval z q := fun q => by
      rw [← AlgHom.comp_apply, comp_aeval]
    have hW := h_loc_4569
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, h_loc_23711.coeff_natDegree] at hW
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_one, one_mul] at hW
    simp only [map_add, map_mul, map_pow, aeval_X, map_sum, haf, h_loc_11889, map_zero]
    have projective_scalar_extension : aeval y (C (R : ℤ)) = (R : K) := by simp
    rw [projective_scalar_extension]
    calc _ = (R : K) * (∑ j ∈ Finset.range d, aeval z (W.coeff j) * y i ^ j + y i ^ d) := by
          rw [mul_add, Finset.mul_sum, add_comm]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hW, mul_zero]
  choose s hs using fun j => component_height_degree_le (qp j)
  let b : κ → MvPolynomial ι ℤ := fun k => ∑ j ∈ Finset.range d, aeval f (s j k) * X i ^ j
  have h_loc_20518 : C (R : ℤ) * X i ^ d + ∑ j ∈ Finset.range d, C ((qp j).coeff 0) * X i ^ j +
      ∑ k, b k * f k = 0 := by
    rw [← hrel, add_assoc]
    congr 1
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ j, aeval f (qp j) = C ((qp j).coeff 0) + ∑ k, aeval f (s j k) * f k := by
      intro j
      conv_lhs => rw [(hs j).1]
      simp [mul_comm]
    simp only [parabolic_lie_automorphism_exp_of_nilpotent_ad, add_mul, Finset.sum_add_distrib, Finset.sum_mul, b]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have hmid : homogeneousComponent d
      (∑ j ∈ Finset.range d, C ((qp j).coeff 0) * X i ^ j) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      (isHomogeneous_C_mul_X_pow _ _ _)), ite_eq_right]
    simp only [Finset.mem_range] at hj
    omega
  have hlast : homogeneousComponent d (∑ k, b k * f k) =
      ∑ k, if m ≤ d then homogeneousComponent (d - m) (b k) * f k else 0 := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => homogeneous_component_mul_left (hf k).1 d
  have h := congrArg (homogeneousComponent d) h_loc_20518
  rw [map_add, map_add, map_zero, homogeneousComponent_eq_self (isHomogeneous_C_mul_X_pow _ _ _),
    hmid, add_zero, hlast] at h
  have hlo_118 : (R : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  by_cases h_le_3771 : m ≤ d
  swap
  · simp only [h_le_3771, ite_false, Finset.sum_const_zero, add_zero] at h
    rw [C_mul_X_pow_eq_monomial, monomial_eq_zero] at h
    exact absurd h hlo_118
  simp only [h_le_3771, ite_true] at h
  have h_loc_15222 : d ≤ B := h_loc_999
  have h_loc_21782 : ∀ j, (qp j).totalDegree ≤ B := fun j => by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
    exact (totalDegree_monomial_le _ _).trans ((le_totalDegree hα).trans (h_cont_42 j).1)
  have h_le_7360 : ∀ j, sum_nat_abs_coeff (qp j) ≤ (B + 1) ^ g * (R * bounded_range_condition) := fun j => by
    refine (polynomial_height_sum_le_2 _ _).trans ?_
    simp_rw [monomial_height_eq_nat_abs]
    refine (Finset.sum_le_card_nsmul _ _ _ fun α _ => (hcf j α).2).trans ?_
    rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ ((card_support_le_of_homogeneous _).trans ?_)
    exact (Nat.pow_le_pow_left (by have := (h_cont_42 j).1; omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨fun k => -(X i ^ (B - d) * homogeneousComponent (d - m) (b k)), fun k => ?_, ?_⟩
  · have hhom : (-(X i ^ (B - d) * homogeneousComponent (d - m) (b k))).IsHomogeneous (B - m) := by
      have := ((isHomogeneous_X_pow (R := ℤ) i (B - d)).mul
        (homogeneousComponent_isHomogeneous (d - m) (b k))).neg
      rwa [show B - d + (d - m) = B - m by omega] at this
    refine ⟨hhom, hhom.totalDegree_le.trans (by omega), ?_⟩
    have h_loc_18260 : ∀ j, sum_nat_abs_coeff (aeval f (s j k)) ≤ (B + 1) ^ g * (R * bounded_range_condition) * (2 ^ g) ^ B := fun j =>
      (polynomial_height_aeval_le f Nat.one_le_two_pow (fun k => (hf k).2.2) _).trans
        (Nat.mul_le_mul (((hs j).2 k).1.trans (h_le_7360 j))
          (Nat.pow_le_pow_right (by positivity) ((((hs j).2 k).2).trans (h_loc_21782 j))))
    have h_le_4427 : sum_nat_abs_coeff (b k) ≤ B * ((B + 1) ^ g * (R * bounded_range_condition) * (2 ^ g) ^ B) := by
      refine (polynomial_height_sum_le_2 _ _).trans ((Finset.sum_le_card_nsmul _ _
        ((B + 1) ^ g * (R * bounded_range_condition) * (2 ^ g) ^ B) fun j _ => ?_).trans ?_)
      · exact (polynomial_height_mul_le_2 _ _).trans (by rw [height_variable_pow, mul_one]; exact h_loc_18260 j)
      · rw [Finset.card_range, smul_eq_mul]
        exact Nat.mul_le_mul_right _ h_loc_15222
    change sum_nat_abs_coeff _ ≤ _
    rw [polynomial_height_neg]
    refine (polynomial_height_mul_le_2 _ _).trans ?_
    rw [height_variable_pow, one_mul]
    exact (height_homogeneous_component_le _ _).trans
      (h_le_4427.trans (le_trans (le_of_eq (by ring)) height_bound_prod))
  · calc ∑ k, -(X i ^ (B - d) * homogeneousComponent (d - m) (b k)) * f k
        = -(X i ^ (B - d) * ∑ k, homogeneousComponent (d - m) (b k) * f k) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = X i ^ (B - d) * (C (R : ℤ) * X i ^ d) := by
          rw [eq_neg_of_add_eq_zero_right h]
          ring
      _ = C (R : ℤ) * X i ^ B := by rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel h_loc_15222]

theorem number_field_polynomial_condition_of_lift : arithmetic_bound_of_lift_radial_contraction := by
  intro G G' hlift h_loc_23921 g m ι κ _ _ f hcard hf house_zero_2
  obtain ⟨-, -, -, -, har_101, -, -, -, -, -, hInt, -⟩ := h_loc_23921
  obtain ⟨h_lt_646, h_loc_22470, h_le_1022, height_bound_prod⟩ := absolute_value_extension_estimate hlift g
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, 1, 0, one_pos, Nat.one_le_two_pow.trans h_le_1022, fun i => isEmptyElim i⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  ·
    have hC : ∀ k, f k = C ((f k).coeff 0) := fun k =>
      totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (hf k).1.totalDegree_le)
    obtain ⟨k₀, hk₀⟩ : ∃ k, (f k).coeff 0 ≠ 0 := by
      by_contra h
      push Not at h
      have := congrFun (house_zero_2 (fun _ => 1) fun k => by rw [hC k, h k]; simp) i₀
      simp at this
    set c := (f k₀).coeff 0 with hc
    have h_inj_122 : f k₀ = C c := hC k₀
    refine ⟨0, c.natAbs, fun _ k => if k = k₀ then C c.sign else 0, Int.natAbs_pos.2 hk₀,
      (nat_abs_coeff_le_height _ _).trans ((hf k₀).2.2.trans h_le_1022), fun i => ⟨fun k => ?_, ?_⟩⟩
    · dsimp only
      split_ifs
      · refine ⟨isHomogeneous_C _ _, (totalDegree_C _).le.trans (Nat.zero_le _), ?_⟩
        change sum_nat_abs_coeff _ ≤ _
        rw [C_apply, monomial_height_eq_nat_abs]
        refine le_trans ?_ Nat.one_le_two_pow
        rcases Int.sign_trichotomy c with h | h | h <;> simp [h]
      · exact ⟨isHomogeneous_zero _ _ _, by simp, by simp⟩
    · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [h_inj_122, ← C_mul, Int.sign_mul_self]
      simp
  · obtain ⟨N, hN⟩ := period_degree_bound_of_integral f house_zero_2
    have eva_108 : Nonempty ι := ⟨i₀⟩
    have hgB : g + 1 ≤ G (g + 1) := (lt_prime_power_window hlift.1 (g + 1)).le
    choose a ha using exists_kernel_relation hlift har_101 hInt f hcard hf Fintype.card_pos
      (is_integral_variable_of_pow_mem_span _ hm (fun k => (hf k).1.map _) hN)
      (FractionRing (MvPolynomial ι ℚ)) (IsFractionRing.injective _ _)
    exact ⟨G (g + 1) - m, _, a, Nat.factorial_pos _, h_loc_22470, fun i => ⟨fun k => (ha i).1 k, by
      rw [Nat.sub_add_cancel (by omega)]
      exact (ha i).2⟩⟩

end w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
