import P.ValuationBoundOfFourTermRelation_M65069

noncomputable section
namespace w_arith.IntegralPoints_1
open w_arith.D hiding MonicPlanePolynomialData WeightedIrreducibilityBounds shifted_commutator_sandwich_eq_zero canonical_transform commutator_polynomial_prime_condition prime_polynomial_reduction_1 root_translation_condition section_polynomial_ideal_condition polynomial_ideal_condition polynomial_ideal_condition_3
open Polynomial

section Derivation
variable {K : Type} [Field K]

private theorem coeff_coefficient_derivative (u : K[X][X]) (n : ℕ) : (det_eq_vandermonde_sum u).coeff n = derivative (u.coeff n) := by
  unfold det_eq_vandermonde_sum
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem vandermonde_sum_additive (u v : K[X][X]) : det_eq_vandermonde_sum (u + v) = det_eq_vandermonde_sum u + det_eq_vandermonde_sum v := by
  ext1 n; simp only [coeff_coefficient_derivative, coeff_add, derivative_add]

private theorem coefficient_operator_neg (u : K[X][X]) : det_eq_vandermonde_sum (-u) = -det_eq_vandermonde_sum u := by
  ext1 n; simp only [coeff_coefficient_derivative, coeff_neg, derivative_neg]

private theorem vandermonde_derivation_product_rule (u v : K[X][X]) : det_eq_vandermonde_sum (u * v) = det_eq_vandermonde_sum u * v + u * det_eq_vandermonde_sum v := by
  ext1 n
  simp only [coeff_coefficient_derivative, coeff_add, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

private theorem vandermonde_operator_on_constants (f : K[X]) : det_eq_vandermonde_sum (C f) = C (derivative f) := by
  ext1 n; rw [coeff_coefficient_derivative, coeff_C, coeff_C]; split_ifs <;> simp

private theorem coordinate_reduction_add (G u v : K[X][X]) : adjoin_right_coordinate_eq_one G (u + v) = adjoin_right_coordinate_eq_one G u + adjoin_right_coordinate_eq_one G v := by
  simp only [adjoin_right_coordinate_eq_one, vandermonde_sum_additive, derivative_add]; ring

private theorem projection_mul_transpose_eq_submatrix (G u v : K[X][X]) : adjoin_right_coordinate_eq_one G (u - v) = adjoin_right_coordinate_eq_one G u - adjoin_right_coordinate_eq_one G v := by
  simp only [adjoin_right_coordinate_eq_one, sub_eq_add_neg, vandermonde_sum_additive, coefficient_operator_neg, derivative_add, derivative_neg]; ring

private theorem jacobian_zero (G : K[X][X]) : adjoin_right_coordinate_eq_one G 0 = 0 := by
  have h := coordinate_reduction_add G 0 0
  rw [add_zero] at h
  linear_combination -h

private theorem jacobian_sum (G : K[X][X]) (s : Finset ℕ) (f : ℕ → K[X][X]) :
    adjoin_right_coordinate_eq_one G (∑ i ∈ s, f i) = ∑ i ∈ s, adjoin_right_coordinate_eq_one G (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, jacobian_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, coordinate_reduction_add, ih]

private theorem coordinate_derivation_mul (G u v : K[X][X]) : adjoin_right_coordinate_eq_one G (u * v) = adjoin_right_coordinate_eq_one G u * v + u * adjoin_right_coordinate_eq_one G v := by
  simp only [adjoin_right_coordinate_eq_one, vandermonde_derivation_product_rule, derivative_mul]; ring

private theorem coordinate_reduction_self (G : K[X][X]) : adjoin_right_coordinate_eq_one G G = 0 := by
  simp only [adjoin_right_coordinate_eq_one]; ring

private theorem jacobian_constant (G : K[X][X]) (f : K[X]) : adjoin_right_coordinate_eq_one G (C f) = derivative G * C (derivative f) := by
  simp only [adjoin_right_coordinate_eq_one, vandermonde_operator_on_constants, derivative_C, mul_zero, sub_zero]

private theorem coordinate_derivation_successor_power (G u : K[X][X]) (k : ℕ) :
    adjoin_right_coordinate_eq_one G (u ^ (k + 1)) = ((k + 1 : ℕ) : K[X][X]) * u ^ k * adjoin_right_coordinate_eq_one G u := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, coordinate_derivation_mul, ih]; push_cast; ring

private theorem right_derivative_prime_power_zero (p : ℕ) [Fact p.Prime] [CharP K p] (G u : K[X][X]) : adjoin_right_coordinate_eq_one G (u ^ p) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
  have h0 : ((k + 1 : ℕ) : K[X][X]) = 0 := by rw [← hk]; exact CharP.cast_eq_zero _ p
  rw [hk, coordinate_derivation_successor_power, h0, zero_mul, zero_mul]

private theorem dvd_jacobian_of_dvd (G w : K[X][X]) (h : G ∣ w) : G ∣ adjoin_right_coordinate_eq_one G w := by
  obtain ⟨v, rfl⟩ := h
  rw [coordinate_derivation_mul, coordinate_reduction_self, zero_mul, zero_add]
  exact dvd_mul_right G _

private theorem jacobian_constant_mul_frobenius_power (p : ℕ) [Fact p.Prime] [CharP K p] (G : K[X][X]) (f : K[X]) (i : ℕ) :
    adjoin_right_coordinate_eq_one G (C f * X ^ (p * i)) = derivative G * C (derivative f) * X ^ (p * i) := by
  rw [coordinate_derivation_mul, jacobian_constant, show (X : K[X][X]) ^ (p * i) = (X ^ i) ^ p from pow_mul' _ _ _, right_derivative_prime_power_zero p]
  ring

end Derivation

private theorem derivative_ne_frobenius_multiple {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (m : K[X]) (hm : m ≠ 0) (f : K[X]) : derivative f ≠ X ^ (p - 1) * m ^ p := by
  intro h
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have h1 := congrArg (fun q => q.coeff (p * m.natDegree + (p - 1))) h
  rw [coeff_derivative, mul_comm (X ^ (p - 1)), coeff_mul_X_pow, coeff_pow_mul_natDegree] at h1
  have hc : ((p * m.natDegree + (p - 1) : ℕ) : K) + 1 = 0 := by
    rw [← Nat.cast_succ]
    refine (CharP.cast_eq_zero_iff K p _).2 ⟨m.natDegree + 1, ?_⟩
    zify [hp1]; ring
  rw [hc, mul_zero] at h1
  exact pow_ne_zero p (leadingCoeff_ne_zero.2 hm) h1.symm

private theorem irreducible_derivative_denominator_criterion {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (N : ℕ)
    (G : K[X][X]) (h_monic_17 : G.Monic) (exists_weighted_homogeneous_monic_relation : G.natDegree = N) (hirr : Irreducible G) (hN : 0 < N)
    (hg : derivative G ≠ 0) :
    (∀ u : K[X][X], ∃ h : K[X], h ≠ 0 ∧ ∃ f : ℕ → K[X],
      G ∣ C h * u - ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) ∧
    (∀ f : ℕ → K[X], G ∣ ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i) → ∀ i < N, f i = 0) ∧
    (∀ R' : K[X][X], ¬ G ∣ R' → ∃ S : K[X][X], ∃ n : K[X], n ≠ 0 ∧ G ∣ R' * S - C n) := by
  classical
  let F := FractionRing K[X]
  have : CharP F p := charP_of_injective_algebraMap (IsFractionRing.injective K[X] F) p
  have : ExpChar F p := ExpChar.prime (Fact.out : p.Prime)
  let φ : K[X] →+* F := algebraMap K[X] F
  have hφ : Function.Injective φ := IsFractionRing.injective K[X] F
  let linear_independent_and_pow_smul_mem_span : F[X] := G.map φ
  have h_monic_2 : linear_independent_and_pow_smul_mem_span.Monic := h_monic_17.map φ
  have h_loc_23966 : linear_independent_and_pow_smul_mem_span.natDegree = N := by rw [h_monic_17.natDegree_map]; exact exists_weighted_homogeneous_monic_relation
  have h_irred_42 : Irreducible linear_independent_and_pow_smul_mem_span := (h_monic_17.irreducible_iff_irreducible_map_fraction_map (K := F)).1 hirr
  have : Fact (Irreducible linear_independent_and_pow_smul_mem_span) := ⟨h_irred_42⟩
  have h_ne_zero_1061 : linear_independent_and_pow_smul_mem_span ≠ 0 := h_monic_2.ne_zero
  let L := AdjoinRoot linear_independent_and_pow_smul_mem_span
  let ι : K[X][X] →+* L := (AdjoinRoot.mk linear_independent_and_pow_smul_mem_span).comp (mapRingHom φ)
  have hι : ∀ w, ι w = 0 ↔ G ∣ w := by
    intro w
    change AdjoinRoot.mk linear_independent_and_pow_smul_mem_span (w.map φ) = 0 ↔ _
    rw [AdjoinRoot.mk_eq_zero]
    exact map_dvd_map φ hφ h_monic_17
  have h_loc_15184 : ∀ h : K[X], ι (C h) = algebraMap F L (φ h) := by
    intro h
    change AdjoinRoot.mk linear_independent_and_pow_smul_mem_span ((C h).map φ) = _
    rw [map_C, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  have h_loc_14221 : ι X = AdjoinRoot.root linear_independent_and_pow_smul_mem_span := by
    change AdjoinRoot.mk linear_independent_and_pow_smul_mem_span ((X : K[X][X]).map φ) = _
    rw [map_X, AdjoinRoot.mk_X]
  have has_deriv_at_radial_eval : derivative linear_independent_and_pow_smul_mem_span ≠ 0 := by
    rw [derivative_map]; exact (Polynomial.map_ne_zero_iff hφ).2 hg
  have hsep : linear_independent_and_pow_smul_mem_span.Separable := (separable_iff_derivative_ne_zero h_irred_42).2 has_deriv_at_radial_eval
  let s : L := AdjoinRoot.root linear_independent_and_pow_smul_mem_span
  have stable_subspace_of_commuting_span : minpoly F s = linear_independent_and_pow_smul_mem_span :=
    (minpoly.eq_of_irreducible_of_monic h_irred_42 (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) h_monic_2).symm
  have h_loc_6314 : IsSeparable F s := by unfold IsSeparable; rw [stable_subspace_of_commuting_span]; exact hsep
  have htop : IntermediateField.adjoin F {s ^ p} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable F L h_loc_6314 p]
    exact IntermediateField.adjoin_root_eq_top linear_independent_and_pow_smul_mem_span
  let pb := AdjoinRoot.powerBasis h_ne_zero_1061
  have : FiniteDimensional F L := pb.finite
  have hfin : Module.finrank F L = N := by rw [pb.finrank, AdjoinRoot.powerBasis_dim, h_loc_23966]
  have h_loc_25045 : IsIntegral F (s ^ p) := IsIntegral.of_finite F _
  have h_loc_23584 : (minpoly F (s ^ p)).natDegree = N := by
    rw [← IntermediateField.adjoin.finrank h_loc_25045, htop, IntermediateField.finrank_top', hfin]
  have hli : LinearIndependent F (fun i : Fin N => (s ^ p) ^ (i : ℕ)) := by
    have := linearIndependent_pow (K := F) (s ^ p)
    rw [h_loc_23584] at this; exact this
  have hcard : Fintype.card (Fin N) = Module.finrank F L := by rw [Fintype.card_fin, hfin]
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB : ∀ i, B i = (s ^ p) ^ (i : ℕ) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i
  have h_loc_11973 : ∀ f : ℕ → K[X], ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) =
      ∑ i : Fin N, φ (f i) • (s ^ p) ^ (i : ℕ) := by
    intro f
    rw [map_sum, Finset.sum_range]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul, map_pow, h_loc_15184, h_loc_14221, Algebra.smul_def, pow_mul]
  have hlo_136 : ∀ y : L, ∃ b : K[X], b ≠ 0 ∧ ∃ f : ℕ → K[X],
      algebraMap F L (φ b) * y = ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
    intro y
    obtain ⟨⟨b, hb⟩, hint⟩ :=
      IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors K[X]) (fun i : Fin N => B.repr y i)
    choose f hf using hint
    refine ⟨b, nonZeroDivisors.ne_zero hb, fun i => if h : i < N then f ⟨i, h⟩ else 0, ?_⟩
    rw [h_loc_11973]
    conv_lhs => rw [← B.sum_repr y]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]
    rw [hf i, hB]
    simp only [Algebra.smul_def, map_mul, φ]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro u
    obtain ⟨b, hb, f, hf⟩ := hlo_136 (ι u)
    refine ⟨b, hb, f, (hι _).1 ?_⟩
    rw [map_sub, map_mul, h_loc_15184, hf, sub_self]
  · intro f hf i hi
    rw [← hι, h_loc_11973] at hf
    have := Fintype.linearIndependent_iff.1 hli _ hf ⟨i, hi⟩
    exact hφ (this.trans (map_zero φ).symm)
  · intro R' hR'
    have eva_108 : ι R' ≠ 0 := fun h => hR' ((hι _).1 h)
    obtain ⟨b, hb, f, hf⟩ := hlo_136 (ι R')⁻¹
    refine ⟨∑ i ∈ Finset.range N, C (f i) * X ^ (p * i), b, hb, (hι _).1 ?_⟩
    rw [map_sub, map_mul, h_loc_15184, ← hf, mul_left_comm, mul_inv_cancel₀ eva_108, mul_one, sub_self]

theorem prime_field_integrality_property : prime_polynomial_reduction_1 := by
  intro K _ _ p _ _ a N G b c Δ hA hp R R' hR' height_ratio_le
  have hpp : p.Prime := Fact.out
  have lie_103 : 0 < N := by have := hA.N2; omega
  have h_lt_359 : N < p := by
    have h1 := hA.a1
    have h2 : N ≤ 30 * a * N ^ 2 := by
      calc N = 1 * 1 * N := by ring
        _ ≤ 30 * a * (N * N) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h1) (Nat.le_mul_of_pos_left N lie_103)
        _ = 30 * a * N ^ 2 := by ring
    omega
  have hg : derivative G ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q => q.coeff (N - 1)) h0
    simp only [coeff_derivative, coeff_zero] at h1
    have hN1 : N - 1 + 1 = N := by omega
    have hc : ((N - 1 : ℕ) : K[X]) + 1 = (N : K[X]) := by rw [← Nat.cast_succ]; exact congrArg Nat.cast hN1
    rw [hN1, hc, ← hA.deg, hA.monic.coeff_natDegree, one_mul, hA.deg] at h1
    have hdvd : p ∣ N := (CharP.cast_eq_zero_iff K[X] p N).1 h1
    exact absurd (Nat.le_of_dvd lie_103 hdvd) (by omega)
  have h_le_422 : ¬ G ∣ derivative G := by
    intro h
    have := natDegree_le_of_dvd h hg
    have := natDegree_derivative_lt (p := G) (by rw [hA.deg]; omega)
    omega
  have hlo_121 : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.1 hA.minimal_relation_of_independent_eval
  obtain ⟨hlo_136, hind, hinv⟩ := irreducible_derivative_denominator_criterion p N G hA.monic hA.deg hA.minimal_relation_of_independent_eval lie_103 hg
  obtain ⟨S, n, hn, hSn⟩ := hinv R' hR'
  obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by have := hpp.two_le; omega⟩
  have val_151 : p - 1 = k + 1 := by omega
  have hcast : ((k + 1 : ℕ) : K[X][X]) + 1 = 0 := by
    have h0 : ((p : ℕ) : K[X][X]) = 0 := CharP.cast_eq_zero _ p
    rw [hk] at h0; push_cast at h0 ⊢; linear_combination h0
  set u := R * R' ^ (p - 1) * S ^ p with hu
  have hdu : adjoin_right_coordinate_eq_one G u = S ^ p * R' ^ k * (R' * adjoin_right_coordinate_eq_one G R - R * adjoin_right_coordinate_eq_one G R') := by
    rw [hu, val_151, coordinate_derivation_mul, right_derivative_prime_power_zero p, coordinate_derivation_mul, coordinate_derivation_successor_power]
    linear_combination (R * R' ^ k * adjoin_right_coordinate_eq_one G R' * S ^ p) * hcast
  have exists_root_action_scalar : G ∣ adjoin_right_coordinate_eq_one G u - derivative G * sum_vanishes_iff_on_uniqueness_sets p * C n ^ p := by
    have e : adjoin_right_coordinate_eq_one G u - derivative G * sum_vanishes_iff_on_uniqueness_sets p * C n ^ p =
        S ^ p * R' ^ k * (R' * adjoin_right_coordinate_eq_one G R - R * adjoin_right_coordinate_eq_one G R' - derivative G * sum_vanishes_iff_on_uniqueness_sets p * R' ^ 2) +
          derivative G * sum_vanishes_iff_on_uniqueness_sets p * ((R' * S) ^ p - C n ^ p) := by
      have hlo_148 : R' ^ p = R' ^ k * R' ^ 2 := by rw [hk, pow_add]
      rw [hdu, mul_pow, hlo_148]; ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right height_ratio_le _)
      (dvd_mul_of_dvd_right (dvd_trans hSn (sub_dvd_pow_sub_pow _ _ p)) _)
  obtain ⟨h, hh, f, hf⟩ := hlo_136 u
  let f' : ℕ → K[X] := fun i => h ^ (p - 1) * f i
  have grading_compatibility_of_conjugation : G ∣ C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) := by
    have e : C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) =
        C (h ^ (p - 1)) * (C h * u - ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
      have h1 : C (h ^ (p - 1)) * (C h * u) = C (h ^ p) * u := by
        rw [← mul_assoc, ← map_mul, ← pow_succ, Nat.sub_add_cancel hpp.pos]
      rw [mul_sub, Finset.mul_sum, h1]
      refine congrArg (C (h ^ p) * u - ·) (Finset.sum_congr rfl (fun i _ => ?_))
      simp only [f', map_mul]; ring
    rw [e]; exact dvd_mul_of_dvd_right hf _
  have h_le_516 : G ∣ C (h ^ p) * adjoin_right_coordinate_eq_one G u -
      ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) := by
    have h_loc_5678 : adjoin_right_coordinate_eq_one G (C (h ^ p)) = 0 := by rw [map_pow]; exact right_derivative_prime_power_zero p G _
    have := dvd_jacobian_of_dvd G _ grading_compatibility_of_conjugation
    rwa [projection_mul_transpose_eq_submatrix, coordinate_derivation_mul, jacobian_sum, h_loc_5678, zero_mul, zero_add,
      Finset.sum_congr rfl (fun i _ => jacobian_constant_mul_frobenius_power p G (f' i) i)] at this
  have h_mem_1470 : G ∣ derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
      C (h ^ p * X ^ (p - 1) * n ^ p)) := by
    have e : derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
        C (h ^ p * X ^ (p - 1) * n ^ p)) =
        C (h ^ p) * (adjoin_right_coordinate_eq_one G u - derivative G * sum_vanishes_iff_on_uniqueness_sets p * C n ^ p) -
          (C (h ^ p) * adjoin_right_coordinate_eq_one G u - ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i)) := by
      have hs : ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) =
          derivative G * ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      rw [hs]; simp only [sum_vanishes_iff_on_uniqueness_sets, map_mul, map_pow]; ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right exists_root_action_scalar _) h_le_516
  have polynomial_differential_identity_impossible := (hlo_121.dvd_or_dvd h_mem_1470).resolve_left h_le_422
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  let e : ℕ → K[X] := fun i => if i = 0 then derivative (f' 0) - h ^ p * X ^ (p - 1) * n ^ p
    else derivative (f' i)
  have he : ∑ i ∈ Finset.range N, C (e i) * X ^ (p * i) =
      ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) - C (h ^ p * X ^ (p - 1) * n ^ p) := by
    rw [hM, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [e, ↓reduceIte, Nat.add_one_ne_zero, mul_zero, pow_zero, mul_one, map_sub]
    ring
  have h0 := hind e (he ▸ polynomial_differential_identity_impossible) 0 lie_103
  simp only [e, ↓reduceIte] at h0
  have h_loc_23187 : derivative (f' 0) = X ^ (p - 1) * (h * n) ^ p := by
    rw [mul_pow]; linear_combination h0
  exact derivative_ne_frobenius_multiple p (h * n) (mul_ne_zero hh hn) (f' 0) h_loc_23187

end w_arith.IntegralPoints_1
