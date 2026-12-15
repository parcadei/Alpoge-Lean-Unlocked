import Mathlib
import P.ExistsSymplecticActionWithShift_M05346
import P.AlgebraicRelationCondition_M09192
import P.ExistsCountableCompatibleExtension_M87864
import P.MulMemLatticeIffSmulEqZero_M52327
import P.IsAlgebraicOfMem_M17338
import P.HomogeneousGradientEstimate_M67909
import P.ExistsQuarticDuplicationMatrix_M34172
import P.PolynomialNormMulLe_M72770

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace differential_continuity_condition_7.weighted_norm_bound

open Polynomial EllipticFunctionArithmetic residue_matrix_condition_6 AnalyticFieldExtensions_1.EllipticFieldExtensions AnalyticFieldExtensions_1.EllipticFieldExtensions.NumberFieldTower_4

theorem coeff_swap_coeff (p : ℂ[X][X]) (i j : ℕ) :
    ((Bivariate.swap p).coeff j).coeff i = (p.coeff i).coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    rw [Bivariate.swap_monomial, mul_comm, coeff_C_mul, coeff_map, coeff_monomial, mul_comm,
      coeff_C_mul, coeff_X_pow]
    by_cases h : i = n <;> simp [h, eq_comm]

theorem swap_nat_degree_le_iff {p : ℂ[X][X]} {m : ℕ} :
    (Bivariate.swap p).natDegree ≤ m ↔ ∀ i, (p.coeff i).natDegree ≤ m := by
  simp only [natDegree_le_iff_coeff_eq_zero]
  exact ⟨fun h i j hj => by rw [← coeff_swap_coeff, h j hj, coeff_zero],
    fun h j hj => ext fun i => (coeff_swap_coeff p i j).trans (h i j hj)⟩

theorem exists_minimal_prime_separators {Φ : ℂ[X][X]} (hΦ : Φ.Monic) : ∃ (Ψ : ℂ[X][X]) (w : ℂ[X]), Ψ.Monic ∧ Ψ ∣ Φ ∧
    (∀ x y, evalEval x y Ψ = 0 ↔ evalEval x y Φ = 0) ∧ w ≠ 0 ∧
      ∀ a, w.eval a ≠ 0 → (Ψ.map (evalRingHom a)).Separable := by
  classical
  let K := FractionRing ℂ[X]
  have hi := IsFractionRing.injective ℂ[X] K
  obtain ⟨g, n, h1, h2, h3⟩ := exists_squarefree_dvd_pow_of_ne_zero (hΦ.map (algebraMap _ K)).ne_zero
  obtain ⟨Ψ, hΨ⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hΦ (normalize_dvd_iff.2 h2)
  have hm := monic_normalize h1.ne_zero
  rw [hm.leadingCoeff, C_1, mul_one] at hΨ
  have h_mono_7 : Ψ.Monic := monic_of_injective hi (hΨ ▸ hm)
  have d1 : Ψ ∣ Φ := (map_dvd_map _ hi h_mono_7).1 (hΨ ▸ normalize_dvd_iff.2 h2)
  have d2 : Φ ∣ Ψ ^ n := (map_dvd_map _ hi hΦ).1 (by
    rw [Polynomial.map_pow, hΨ]
    exact h3.trans (pow_dvd_pow_of_dvd (dvd_normalize_iff.2 dvd_rfl) n))
  have hs : (Ψ.map (algebraMap _ K)).Separable := hΨ ▸ PerfectField.separable_iff_squarefree.2
    (h1.squarefree_of_dvd (normalize_dvd_iff.2 dvd_rfl))
  have hr : ∀ (S : Type) [Field S] [CharZero S] (φ : ℂ[X] →+* S),
      resultant (Ψ.map φ) (derivative (Ψ.map φ)) = φ (resultant Ψ (derivative Ψ)) := fun S _ _ φ => by
    rw [← resultant_map_map, natDegree_derivative, natDegree_derivative, h_mono_7.natDegree_map,
      derivative_map]
  refine ⟨Ψ, resultant Ψ (derivative Ψ), h_mono_7, d1, fun x y => ⟨fun h => ?_, fun h => ?_⟩,
    fun h => resultant_ne_zero _ _ hs (by rw [hr, h, map_zero]), fun a ha =>
      (isUnit_resultant_iff_isCoprime (h_mono_7.map _)).1 (hr ℂ _ ▸ Ne.isUnit ha)⟩
  · obtain ⟨c, rfl⟩ := d1
    rw [evalEval_mul, h, zero_mul]
  · obtain ⟨c, hc⟩ := d2
    have := congrArg (evalEval x y) hc
    rw [evalEval_mul, h, zero_mul, evalEval_pow] at this
    exact eq_zero_of_pow_eq_zero this

theorem modular_polynomial_coeff_map {Ψ : ℂ[X][X]} {w : ℂ[X]} {N : ℕ} (hm : Ψ.Monic) (hw : w ≠ 0)
    (hs : ∀ a, w.eval a ≠ 0 → (Ψ.map (evalRingHom a)).Separable)
    (hz : ∀ x y, evalEval x y Ψ = 0 ↔ complex_polynomial_relation N x y) (σ : ℂ →+* ℂ) (i : ℕ) :
    (Ψ.coeff i).map σ = Ψ.coeff i := by
  refine eq_of_infinite_eval_eq _ _ (((Set.infinite_range_of_injective
    (Nat.cast_injective (R := ℂ))).sdiff (finite_setOfPred_isRoot hw)).mono ?_)
  rintro _ ⟨⟨a, rfl⟩, ha⟩
  have h1 : Ψ.map (evalRingHom (a : ℂ)) = (Ψ.map (evalRingHom (a : ℂ))).map σ := by
    refine eq_of_monic_of_dvd_of_natDegree_le ((hm.map _).map σ) (hm.map _)
      ((IsAlgClosed.splits _).dvd_of_roots_le_roots ((hm.map _).map σ).ne_zero
        ((Multiset.le_iff_subset (nodup_roots (hs a ha).map)).2 fun y hy => ?_))
      (natDegree_map σ).ge
    rw [(IsAlgClosed.splits _).roots_map] at hy
    obtain ⟨z, hz', rfl⟩ := Multiset.mem_map.1 hy
    rw [mem_roots_specialize_iff Ψ hm, hz] at hz' ⊢
    simpa using EllipticFunctionArithmetic.G.intermediate_field_linear_bound σ N a z hz'
  have h2 := congrArg (·.coeff i) h1
  simp only [coeff_map, coe_evalRingHom] at h2
  rw [Set.mem_ofPred_eq, eval_natCast_map, ← h2]

theorem modular_coeff_algebraic_height_bound : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (N : ℕ) (Ψ : ℂ[X][X]), Ψ.Monic → Ψ.natDegree ≤ N ^ 4 →
    (∀ i, (Ψ.coeff i).natDegree ≤ N ^ 4) → (∀ x y, evalEval x y Ψ = 0 → complex_polynomial_relation N x y) → ∀ i j,
      IsAlgebraic ℚ ((Ψ.coeff i).coeff j) ∧ affineHeight_1 ((Ψ.coeff i).coeff j) ≤ κ * ((N ^ 4 : ℕ) + 1) ^ 6 := by
  obtain ⟨card_common_zeros_le_of_not_dvd, finite_group_eq, h2⟩ := elliptic_locally_admissible
  obtain ⟨C, hC, hl⟩ := polynomial_log_estimate_2
  refine ⟨C * (C * (3 * card_common_zeros_le_of_not_dvd + 3) + 1), by positivity, fun N Ψ hm hd hd' hz i j => ?_⟩
  have hN : Real.log N ≤ (N ^ 4 : ℕ) := (Real.log_le_self (Nat.cast_nonneg _)).trans
    (Nat.cast_le.2 (Nat.le_self_pow (by norm_num) N))
  generalize N ^ 4 = m at *
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = m + 1 := ⟨_, rfl⟩
  have u1 : 1 ≤ u := hu ▸ le_add_of_nonneg_left (Nat.cast_nonneg _)
  have exh_100 : Real.log ((m : ℝ) + 2) ≤ u := by
    linarith [Real.log_le_sub_one_of_pos (x := (m : ℝ) + 2) (by positivity)]
  have log_height_nat_cast_le_finrank_mul : ∀ a : ℕ, a ≤ m → affineHeight_1 (a : ℂ) ≤ u := fun a ha => (affine_height_nat_cast_le a).trans (by
    rw [hu]; exact add_le_add (Nat.cast_le.2 ha) le_rfl)
  have key : ∀ a : ℕ, a ≤ m → ∀ b : ℕ, b ≤ m →
      IsAlgebraic ℚ ((Ψ.map (evalRingHom (a : ℂ))).eval (b : ℂ)) ∧
        affineHeight_1 ((Ψ.map (evalRingHom (a : ℂ))).eval (b : ℂ)) ≤ (3 * card_common_zeros_le_of_not_dvd + 2) * u ^ 2 := by
    intro a ha b hb
    have hr : ∀ z ∈ (Ψ.map (evalRingHom (a : ℂ))).roots.map ((b : ℂ) - ·),
        IsAlgebraic ℚ z ∧ affineHeight_1 z ≤ (3 * card_common_zeros_le_of_not_dvd + 2) * u := by
      intro z hz'
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz'
      have hR := hz _ _ ((mem_roots_specialize_iff Ψ hm _ _).1 hy)
      have hy := EllipticFunctionArithmetic.C.algebraic_relation_condition N _ _ hR (isAlgebraic_natCast a)
      refine ⟨(isAlgebraic_natCast b).sub hy, ?_⟩
      have shifted_commutator_sandwich_eq_zero := elliptic_extension_log_estimate b (-y) (isAlgebraic_natCast b) hy.neg
      have mul_106 := analytic_field_extension_property (-y) 2 hy.neg
      rw [Even.neg_zpow (by decide), analytic_field_extension_property y 2 hy] at mul_106
      norm_num at mul_106
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := (h2 N _ _ hR (isAlgebraic_natCast a)).trans
        (mul_le_mul_of_nonneg_left (c := 3 * u) (by linarith [log_height_nat_cast_le_finrank_mul a ha]) finite_group_eq.le)
      rw [sub_eq_add_neg]
      linarith [log_height_nat_cast_le_finrank_mul b hb, Real.log_two_lt_d9]
    rw [(IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (hm.map _)]
    refine ⟨(is_algebraic_of_mem_2 _).2 (multiset_prod_mem _ fun z hz => (is_algebraic_of_mem_2 _).1 (hr z hz).1),
      (affine_height_multiset_prod_le _ fun z hz => (hr z hz).1).trans
        ((Multiset.sum_le_card_nsmul _ ((3 * card_common_zeros_le_of_not_dvd + 2) * u) fun t ht => ?_).trans ?_)⟩
    · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 ht
      exact (hr z hz).2
    · have : (((Ψ.map (evalRingHom (a : ℂ))).roots.card : ℕ) : ℝ) ≤ m :=
        Nat.cast_le.2 ((card_roots' _).trans (natDegree_map_le.trans hd))
      rw [Multiset.card_map, Multiset.card_map, nsmul_eq_mul, mul_comm, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := hl m (Ψ.coeff i) (C * (3 * card_common_zeros_le_of_not_dvd + 3) * u ^ 4) (hd' i) (fun a ha => by
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := hl m _ _ (natDegree_map_le.trans hd) (key a ha) i
    rw [coeff_map, coe_evalRingHom] at shifted_commutator_sandwich_eq_zero mul_106
    refine ⟨shifted_commutator_sandwich_eq_zero, mul_106.trans ?_⟩
    rw [← hu]
    refine (mul_le_mul_of_nonneg_left (c := (3 * card_common_zeros_le_of_not_dvd + 3) * u ^ 2) ?_ (by positivity)).trans_eq
      (by ring)
    linarith [le_self_pow₀ u1 two_ne_zero]) j
  refine ⟨shifted_commutator_sandwich_eq_zero, mul_106.trans ?_⟩
  rw [← hu]
  refine (mul_le_mul_of_nonneg_left (c := (C * (3 * card_common_zeros_le_of_not_dvd + 3) + 1) * u ^ 4) ?_
    (by positivity)).trans_eq (by ring)
  linarith [le_self_pow₀ u1 four_ne_zero]

theorem exists_bounded_integer_relation_2 : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ N : ℕ, 1 ≤ N → ∃ (a : ℕ × ℕ → ℤ) (d D : ℕ), d ≤ N ^ 4 ∧
    D ≠ 0 ∧ (∀ j ≤ N ^ 4, a (d, j) = if j = 0 then (D : ℤ) else 0) ∧
    (∀ p, ((a p).natAbs : ℝ) ≤ Real.exp (κ * ((N ^ 4 : ℕ) + 1) ^ 8)) ∧ ∀ x y : ℂ,
      ∑ p ∈ Finset.range (N ^ 4 + 1) ×ˢ Finset.range (N ^ 4 + 1), a p * x ^ p.2 * y ^ p.1 = 0 ↔
        complex_polynomial_relation N x y := by
  obtain ⟨κ, hκ, hh⟩ := modular_coeff_algebraic_height_bound
  refine ⟨2 * κ, by positivity, fun N hN => ?_⟩
  obtain ⟨m, Φ, hm, hΦ, h1, h2, h3⟩ := PolynomialReduction_4.intermediate_field_relation_1 N hN
  obtain ⟨Ψ, w, hΨ, hd, hz, hw, hs⟩ := exists_minimal_prime_separators hΦ
  have hz' : ∀ x y, evalEval x y Ψ = 0 ↔ complex_polynomial_relation N x y := fun x y => (hz x y).trans (h3 x y)
  have d1 : Ψ.natDegree ≤ N ^ 4 := (natDegree_le_of_dvd hd hΦ.ne_zero).trans (h1.trans hm)
  have d2 : ∀ i, (Ψ.coeff i).natDegree ≤ N ^ 4 := swap_nat_degree_le_iff.1
    ((natDegree_le_of_dvd (map_dvd Bivariate.swap hd) (by simpa using hΦ.ne_zero)).trans
      (swap_nat_degree_le_iff.2 fun i => (h2 i).trans hm))
  have hc := hh N Ψ hΨ d1 d2 fun x y => (hz' x y).1
  choose r hr using fun p : ℕ × ℕ => EllipticFunctionArithmetic.C.elliptic_field_algebra_condition ℚ _ (hc p.1 p.2).1 fun σ =>
    (coeff_map _ _).symm.trans (congrArg (·.coeff p.2) (modular_polynomial_coeff_map hΨ hw hs hz' σ p.1))
  simp only [eq_ratCast] at hr
  generalize N ^ 4 = n at *
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (κ * (n + 1) ^ 6) := ⟨_, rfl⟩
  have decode_assignment : 1 ≤ E := hE ▸ Real.one_le_exp (by positivity)
  have hb : ∀ p, ((max (r p).num.natAbs (r p).den : ℕ) : ℝ) ≤ E := fun p => by
    have := (hc p.1 p.2).2
    rw [← hr, ArchimedeanHeights.affine_height_rat_cast_1, Rat.logHeight₁_eq_log_max] at this
    exact hE ▸ (Real.log_le_iff_le_exp (Nat.cast_pos.2 (lt_max_of_lt_right (r p).pos))).1 this
  obtain ⟨s, hs'⟩ : ∃ s, s = Finset.range (n + 1) ×ˢ Finset.range (n + 1) := ⟨_, rfl⟩
  have ha : ∀ p ∈ s, (((r p).num * (∏ q ∈ s.erase p, (r q).den : ℕ) : ℤ) : ℂ) =
      (∏ q ∈ s, (r q).den : ℕ) * (Ψ.coeff p.1).coeff p.2 := fun p hp => by
    rw [← hr, ← Finset.prod_erase_mul _ _ hp, Nat.cast_mul, mul_assoc, Int.cast_mul,
      Int.cast_natCast, mul_comm]
    congr 1
    exact_mod_cast (Rat.den_mul_eq_num (r p)).symm
  have hD : ∏ q ∈ s, (r q).den ≠ 0 := (Finset.prod_pos fun q _ => (r q).pos).ne'
  refine ⟨fun p => (r p).num * (∏ q ∈ s.erase p, (r q).den : ℕ), Ψ.natDegree, _, d1, hD,
    fun j hj => Int.cast_injective (α := ℂ) ?_, fun p => ?_, fun x y => ?_⟩
  · rw [ha _ (by simp [hs']; omega), hΨ.coeff_natDegree, coeff_one]
    split_ifs <;> simp
  · have shifted_commutator_sandwich_eq_zero : ∏ q ∈ s.erase p, ((r q).den : ℝ) ≤ E ^ ((n + 1) ^ 2) := by
      refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun q _ =>
        (Nat.cast_le.2 (le_max_right _ _)).trans (hb q)).trans ?_
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ decode_assignment (Finset.card_erase_le.trans (by simp [hs', sq]))
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul, Nat.cast_prod]
    refine (mul_le_mul (((Nat.cast_le.2 (le_max_left _ _)).trans (hb p)).trans
      (le_self_pow₀ decode_assignment (n := (n + 1) ^ 2) (by positivity))) shifted_commutator_sandwich_eq_zero (by positivity)
        (by positivity)).trans_eq ?_
    rw [hE, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  · rw [← hz', ← hs', Finset.sum_congr rfl fun p hp => by rw [ha p hp, mul_assoc, mul_assoc],
      ← Finset.mul_sum, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 hD), eval_eval_eq_map_eval_2,
      eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_map_le.trans d1)), hs', Finset.sum_product]
    refine Eq.congr_left (Finset.sum_congr rfl fun i _ => ?_)
    rw [coeff_map, coe_evalRingHom, eval_eq_sum_range' (Nat.lt_succ_of_le (d2 i)), Finset.sum_mul]
    simp only [mul_assoc]

theorem even_theta_compatibility_of_integral_extension : differential_continuity_condition_7.even_theta_relations_compatibility := by
  obtain ⟨κ, hκ, h⟩ := exists_bounded_integer_relation_2
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * (κ + 1)) one_lt_two
  choose! a d D h1 h2 h3 h4 h5 using h
  let Φ : ℕ → MvPolynomial (Fin 2) ℤ := fun N =>
    ∑ p ∈ Finset.range (N ^ 4 + 1) ×ˢ Finset.range (N ^ 4 + 1),
      MvPolynomial.monomial (Finsupp.single 0 p.2 + Finsupp.single 1 p.1) (a N p)
  have hΦ : ∀ (E : Type) [Field E] (N : ℕ) (u v : E), MvPolynomial.aeval ![u, v] (Φ N) =
      ∑ p ∈ Finset.range (N ^ 4 + 1) ×ˢ Finset.range (N ^ 4 + 1), a N p * u ^ p.2 * v ^ p.1 := by
    intro E _ N u v
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    simp [Fin.prod_univ_two, mul_assoc]
  refine ⟨k + 32, Φ, fun N hN => ⟨⟨?_, ?_⟩, fun x y => hΦ ℂ N x y ▸ h5 N hN x y,
    fun E _ _ u v huv => ?_⟩⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun p hp =>
      (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finset.mem_product, Finset.mem_range] at hp
    have shifted_commutator_sandwich_eq_zero : N ^ 4 ≤ (N + 1) ^ (k + 31) :=
      (Nat.pow_le_pow_left N.le_succ 4).trans (Nat.pow_le_pow_right N.succ_pos (by omega))
    have mul_106 : (N + 1) ^ (k + 31) * 2 ≤ (N + 1) ^ (k + 32) := by
      rw [pow_succ _ (k + 31)]
      exact Nat.mul_le_mul_left _ (Nat.succ_le_succ hN)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : p.2 + p.1 ≤ (N + 1) ^ (k + 31) * 2 := by
      generalize (N + 1) ^ (k + 31) = z at shifted_commutator_sandwich_eq_zero
      generalize N ^ 4 = n at hp shifted_commutator_sandwich_eq_zero
      omega
    simpa [Fin.sum_univ_two] using ad_mul_vec_eq_inclusion_mul_ad_mul_projection.trans mul_106
  · refine (G.WeierstrassCoordinates_2.coefficient_complexity_sum_le _ _).trans ((Nat.cast_le (α := ℝ)).1 ?_)
    simp only [G.WeierstrassCoordinates_2.coefficient_complexity_monomial]
    rw [Nat.cast_sum]
    refine (Finset.sum_le_card_nsmul _ _ _ fun p _ => h4 N hN p).trans ?_
    have shifted_commutator_sandwich_eq_zero : ((N ^ 4 : ℕ) : ℝ) + 1 ≤ ((N : ℝ) + 1) ^ 4 := by
      exact_mod_cast Nat.pow_lt_pow_left N.lt_succ_self four_ne_zero
    have mul_106 : (2 : ℝ) ≤ N + 1 := by exact_mod_cast Nat.succ_le_succ hN
    rw [Finset.card_product, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_succ,
      Nat.cast_pow 2, Nat.cast_ofNat, ← Real.exp_log two_pos, ← Real.exp_nat_mul]
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (N ^ 4 : ℕ) + 1 := ⟨_, rfl⟩
    have u1 : 1 ≤ u := hu ▸ le_add_of_nonneg_left (Nat.cast_nonneg _)
    rw [← hu] at shifted_commutator_sandwich_eq_zero ⊢
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : u * u ≤ Real.exp (u ^ 8) := by
      linarith [Real.add_one_le_exp (u ^ 8), pow_le_pow_right₀ u1 (by norm_num : 2 ≤ 8), sq u]
    refine (mul_le_mul_of_nonneg_right ad_mul_vec_eq_inclusion_mul_ad_mul_projection (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have scaled_product_le_scaled_sq : 2 * (κ + 1) * u ^ 8 ≤ ((N : ℝ) + 1) ^ (k + 32) := by
      rw [pow_add, show 32 = 4 * 8 from rfl, pow_mul]
      exact mul_le_mul (hk.le.trans (pow_le_pow_left₀ zero_le_two mul_106 k))
        (pow_le_pow_left₀ (by linarith) shifted_commutator_sandwich_eq_zero 8) (by positivity) (by positivity)
    push_cast
    have connected_invariant_open_comparison : 0 ≤ ((N : ℝ) + 1) ^ (k + 32) := by positivity
    nlinarith [Real.log_two_gt_d9]
  · let u' : IntermediateField.adjoin ℚ {u} := ⟨u, IntermediateField.mem_adjoin_simple_self ℚ u⟩
    refine ⟨∑ p ∈ Finset.range (N ^ 4 + 1) ×ˢ Finset.range (N ^ 4 + 1),
      monomial p.1 (a N p * u' ^ p.2), fun h0 => h2 N hN ?_, ?_⟩
    · have shifted_commutator_sandwich_eq_zero := congrArg (·.coeff (d N)) h0
      simp only [finset_sum_coeff, coeff_monomial, Finset.sum_product, coeff_zero] at shifted_commutator_sandwich_eq_zero
      rw [Finset.sum_eq_single_of_mem (d N) (by simpa [Nat.lt_succ_iff] using h1 N hN)
        (fun i _ hi => by simp [hi]), Finset.sum_eq_single_of_mem 0 (by simp) fun j hj hj0 => by
          simp [h3 N hN j (by simpa [Nat.lt_succ_iff] using hj), hj0]] at shifted_commutator_sandwich_eq_zero
      simpa [h3 N hN 0 (Nat.zero_le _)] using shifted_commutator_sandwich_eq_zero
    · rw [← huv, hΦ, map_sum]
      exact Finset.sum_congr rfl fun p _ => by simp [aeval_monomial, u']

end differential_continuity_condition_7.weighted_norm_bound
