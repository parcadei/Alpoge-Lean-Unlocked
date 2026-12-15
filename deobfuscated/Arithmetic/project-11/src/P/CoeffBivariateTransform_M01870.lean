import P.PolynomialRelationStep_M21349

noncomputable section
namespace ExplicitBounds_1.Curves_1
open Polynomial

section Derivation
variable {K : Type} [Field K]

private theorem coeff_bivariate_transform (u : K[X][X]) (n : ℕ) :
    (differentiate_coefficients u).coeff n = derivative (u.coeff n) := by
  rw [differentiate_coefficients, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem coeff_derivation_mul (u v : K[X][X]) : differentiate_coefficients (u * v) = differentiate_coefficients u * v + u * differentiate_coefficients v := by
  ext1 n
  simp only [coeff_bivariate_transform, coeff_add, coeff_mul, derivative_sum, derivative_mul,
    Finset.sum_add_distrib]

private theorem coeff_derivation_const (f : K[X]) : differentiate_coefficients (C f) = C (derivative f) := by
  ext1 n
  rw [coeff_bivariate_transform, coeff_C, coeff_C]
  split_ifs <;> simp

private def relation_derivation (G : K[X][X]) : K[X][X] →+ K[X][X] :=
  AddMonoidHom.mk' (polynomial_relation_step G) fun u v => by
    have : differentiate_coefficients (u + v) = differentiate_coefficients u + differentiate_coefficients v := by
      ext1 n; simp only [coeff_bivariate_transform, coeff_add, derivative_add]
    simp only [polynomial_relation_step, this, derivative_add]
    ring

private theorem relation_step_mul (G u v : K[X][X]) :
    polynomial_relation_step G (u * v) = polynomial_relation_step G u * v + u * polynomial_relation_step G v := by
  simp only [polynomial_relation_step, coeff_derivation_mul, derivative_mul]
  ring

private theorem relation_step_self (G : K[X][X]) : polynomial_relation_step G G = 0 := by
  rw [polynomial_relation_step]
  ring

private theorem relation_step_const (G : K[X][X]) (f : K[X]) :
    polynomial_relation_step G (C f) = derivative G * C (derivative f) := by
  simp only [polynomial_relation_step, coeff_derivation_const, derivative_C, mul_zero, sub_zero]

private theorem polynomial_relation_step_pow_succ (G u : K[X][X]) (k : ℕ) :
    polynomial_relation_step G (u ^ (k + 1)) = ((k + 1 : ℕ) : K[X][X]) * u ^ k * polynomial_relation_step G u := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, relation_step_mul, ih]; push_cast; ring

private theorem polynomial_step_frobenius_zero (p : ℕ) [Fact p.Prime] [CharP K p] (G u : K[X][X]) :
    polynomial_relation_step G (u ^ p) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 :=
    ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
  rw [hk, polynomial_relation_step_pow_succ, ← hk, CharP.cast_eq_zero, zero_mul, zero_mul]

private theorem dvd_relation_step {G w : K[X][X]} (h : G ∣ w) :
    G ∣ polynomial_relation_step G w := by
  obtain ⟨v, rfl⟩ := h
  rw [relation_step_mul, relation_step_self, zero_mul, zero_add]
  exact dvd_mul_right G _

private theorem relation_step_prime_mul_pow (p : ℕ) [Fact p.Prime] [CharP K p] (G : K[X][X])
    (f : K[X]) (i : ℕ) :
    polynomial_relation_step G (C f * X ^ (p * i)) = derivative G * C (derivative f) * X ^ (p * i) := by
  rw [relation_step_mul, relation_step_const, pow_mul', polynomial_step_frobenius_zero p]
  ring

end Derivation

private theorem derivative_ne_frobenius_multiple {K : Type} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {m : K[X]} (hm : m ≠ 0) (f : K[X]) : derivative f ≠ X ^ (p - 1) * m ^ p := by
  intro h
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have h1 := congrArg (coeff · (p * m.natDegree + (p - 1))) h
  rw [coeff_derivative, mul_comm (X ^ (p - 1)), coeff_mul_X_pow, coeff_pow_mul_natDegree] at h1
  have hc : ((p * m.natDegree + (p - 1) : ℕ) : K) + 1 = 0 := by
    rw [← Nat.cast_succ, CharP.cast_eq_zero_iff K p]
    exact ⟨m.natDegree + 1, by zify [hp1]; ring⟩
  rw [hc, mul_zero] at h1
  exact pow_ne_zero p (leadingCoeff_ne_zero.2 hm) h1.symm

private theorem irreducible_relation_denominator {K : Type} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {N : ℕ} {G : K[X][X]} (h_monic_17 : G.Monic) (exists_weighted_homogeneous_monic_relation : G.natDegree = N)
    (hirr : Irreducible G) (hN : 0 < N) (hg : derivative G ≠ 0) :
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
  have h_irred_42 : Irreducible linear_independent_and_pow_smul_mem_span := (h_monic_17.irreducible_iff_irreducible_map_fraction_map (K := F)).1 hirr
  have : Fact (Irreducible linear_independent_and_pow_smul_mem_span) := ⟨h_irred_42⟩
  let L := AdjoinRoot linear_independent_and_pow_smul_mem_span
  let ι : K[X][X] →+* L := (AdjoinRoot.mk linear_independent_and_pow_smul_mem_span).comp (mapRingHom φ)
  have hι : ∀ w, ι w = 0 ↔ G ∣ w := fun w => by
    change AdjoinRoot.mk linear_independent_and_pow_smul_mem_span (w.map φ) = 0 ↔ _
    rw [AdjoinRoot.mk_eq_zero]
    exact map_dvd_map φ hφ h_monic_17
  have h_loc_15184 : ∀ h : K[X], ι (C h) = algebraMap F L (φ h) := fun h => by
    change AdjoinRoot.mk linear_independent_and_pow_smul_mem_span ((C h).map φ) = _
    rw [map_C, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  let s : L := AdjoinRoot.root linear_independent_and_pow_smul_mem_span
  have hsep : linear_independent_and_pow_smul_mem_span.Separable := (separable_iff_derivative_ne_zero h_irred_42).2 <| by
    rw [derivative_map]; exact (Polynomial.map_ne_zero_iff hφ).2 hg
  have stable_subspace_of_commuting_span : minpoly F s = linear_independent_and_pow_smul_mem_span :=
    (minpoly.eq_of_irreducible_of_monic h_irred_42 (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
      h_monic_2).symm
  have htop : IntermediateField.adjoin F {s ^ p} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable F L
      (by rw [IsSeparable, stable_subspace_of_commuting_span]; exact hsep) p]
    exact IntermediateField.adjoin_root_eq_top linear_independent_and_pow_smul_mem_span
  let pb := AdjoinRoot.powerBasis h_monic_2.ne_zero
  have : FiniteDimensional F L := pb.finite
  have hfin : Module.finrank F L = N := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, h_monic_17.natDegree_map, exists_weighted_homogeneous_monic_relation]
  have h_loc_23584 : (minpoly F (s ^ p)).natDegree = N := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite F _), htop,
      IntermediateField.finrank_top', hfin]
  have hli : LinearIndependent F (fun i : Fin N => (s ^ p) ^ (i : ℕ)) :=
    h_loc_23584 ▸ linearIndependent_pow (s ^ p)
  have hcard : Fintype.card (Fin N) = Module.finrank F L := by rw [Fintype.card_fin, hfin]
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB : ∀ i, B i = (s ^ p) ^ (i : ℕ) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i
  have h_loc_11973 : ∀ f : ℕ → K[X], ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) =
      ∑ i : Fin N, φ (f i) • (s ^ p) ^ (i : ℕ) := fun f => by
    rw [map_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h_loc_14221 : ι X = s := by
      change AdjoinRoot.mk linear_independent_and_pow_smul_mem_span ((X : K[X][X]).map φ) = _
      rw [map_X, AdjoinRoot.mk_X]
    rw [map_mul, map_pow, h_loc_15184, h_loc_14221, Algebra.smul_def, pow_mul]
  have hlo_136 : ∀ y : L, ∃ b : K[X], b ≠ 0 ∧ ∃ f : ℕ → K[X],
      algebraMap F L (φ b) * y = ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
    intro y
    obtain ⟨⟨b, hb⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors K[X]) fun i : Fin N => B.repr y i
    choose f hf using hint
    refine ⟨b, nonZeroDivisors.ne_zero hb, fun i => if h : i < N then f ⟨i, h⟩ else 0, ?_⟩
    rw [h_loc_11973]
    conv_lhs => rw [← B.sum_repr y]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]
    rw [hf i, hB]
    simp only [Algebra.smul_def, map_mul, φ]
    ring
  refine ⟨fun u => ?_, fun f hf i hi => ?_, fun R' hR' => ?_⟩
  · obtain ⟨b, hb, f, hf⟩ := hlo_136 (ι u)
    exact ⟨b, hb, f, (hι _).1 (by rw [map_sub, map_mul, h_loc_15184, hf, sub_self])⟩
  · rw [← hι, h_loc_11973] at hf
    exact hφ ((Fintype.linearIndependent_iff.1 hli _ hf ⟨i, hi⟩).trans (map_zero φ).symm)
  · have eva_108 : ι R' ≠ 0 := fun h => hR' ((hι _).1 h)
    obtain ⟨b, hb, f, hf⟩ := hlo_136 (ι R')⁻¹
    refine ⟨∑ i ∈ Finset.range N, C (f i) * X ^ (p * i), b, hb, (hι _).1 ?_⟩
    rw [map_sub, map_mul, h_loc_15184, ← hf, mul_left_comm, mul_inv_cancel₀ eva_108, mul_one, sub_self]

theorem not_dvd_relation_step_product {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ}
    {G b c : K[X][X]} {Δ : K[X]} (hA : MonicDegreeHypotheses p a N G b c Δ) (hp : 12 * a * N ^ 2
      < p) {R R' : K[X][X]} (hR' : ¬ G ∣ R') :
    ¬ G ∣ R' * polynomial_relation_step G R - R * polynomial_relation_step G R' - derivative G * iterated_polynomial p
      * R' ^ 2 := by
  intro height_ratio_le
  have hpp : p.Prime := Fact.out
  have lie_103 : 0 < N := by have := hA.two_le; omega
  have h_lt_359 : N < p := by
    have : N ≤ 12 * a * N ^ 2 := by
      calc N = 1 * 1 * N := by ring
        _ ≤ 12 * a * (N * N) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hA.one_le) (Nat.le_mul_of_pos_left N lie_103)
        _ = 12 * a * N ^ 2 := by ring
    omega
  have hg : derivative G ≠ 0 := by
    intro h0
    have h1 := congrArg (coeff · (N - 1)) h0
    have hN1 : N - 1 + 1 = N := by omega
    simp only [coeff_derivative, coeff_zero, hN1] at h1
    rw [← Nat.cast_add_one, hN1, ← hA.natDegree_eq, hA.monic.coeff_natDegree, one_mul,
      hA.natDegree_eq, CharP.cast_eq_zero_iff K[X] p] at h1
    exact absurd (Nat.le_of_dvd lie_103 h1) (by omega)
  have h_le_422 : ¬ G ∣ derivative G := fun h => by
    have := natDegree_le_of_dvd h hg
    have := natDegree_derivative_lt (p := G) (by rw [hA.natDegree_eq]; omega)
    omega
  have hlo_121 : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.1 hA.irreducible
  obtain ⟨hlo_136, hind, hinv⟩ :=
    irreducible_relation_denominator p hA.monic hA.natDegree_eq hA.irreducible lie_103 hg
  obtain ⟨S, n, hn, hSn⟩ := hinv R' hR'
  obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by have := hpp.two_le; omega⟩
  have hcast : ((k + 1 : ℕ) : K[X][X]) + 1 = 0 := by
    have h0 : ((p : ℕ) : K[X][X]) = 0 := CharP.cast_eq_zero _ p
    rw [hk] at h0; push_cast at h0 ⊢; linear_combination h0
  set u := R * R' ^ (p - 1) * S ^ p with hu
  have hdu : polynomial_relation_step G u =
      S ^ p * R' ^ k * (R' * polynomial_relation_step G R - R * polynomial_relation_step G R') := by
    rw [hu, show p - 1 = k + 1 by omega, relation_step_mul, polynomial_step_frobenius_zero p,
      relation_step_mul, polynomial_relation_step_pow_succ]
    linear_combination (R * R' ^ k * polynomial_relation_step G R' * S ^ p) * hcast
  have exists_root_action_scalar : G ∣ polynomial_relation_step G u - derivative G * iterated_polynomial p * C n ^ p := by
    have e : polynomial_relation_step G u - derivative G * iterated_polynomial p * C n ^ p =
        S ^ p * R' ^ k * (R' * polynomial_relation_step G R - R * polynomial_relation_step G R' -
          derivative G * iterated_polynomial p * R' ^ 2) +
          derivative G * iterated_polynomial p * ((R' * S) ^ p - C n ^ p) := by
      rw [hdu, mul_pow, show R' ^ p = R' ^ k * R' ^ 2 by rw [hk, pow_add]]
      ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right height_ratio_le _)
      (dvd_mul_of_dvd_right (hSn.trans (sub_dvd_pow_sub_pow _ _ p)) _)
  obtain ⟨h, hh, f, hf⟩ := hlo_136 u
  let f' : ℕ → K[X] := fun i => h ^ (p - 1) * f i
  have grading_compatibility_of_conjugation : G ∣ C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) := by
    have e : C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) =
        C (h ^ (p - 1)) * (C h * u - ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
      have h1 : C (h ^ (p - 1)) * (C h * u) = C (h ^ p) * u := by
        rw [← mul_assoc, ← map_mul, ← pow_succ, Nat.sub_add_cancel hpp.pos]
      rw [mul_sub, Finset.mul_sum, h1]
      refine congrArg (C (h ^ p) * u - ·) (Finset.sum_congr rfl fun i _ => ?_)
      simp only [f', map_mul]; ring
    rw [e]; exact dvd_mul_of_dvd_right hf _
  have h_le_516 : G ∣ C (h ^ p) * polynomial_relation_step G u -
      ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) := by
    have h_loc_5678 : polynomial_relation_step G (C (h ^ p)) = 0 := by
      rw [map_pow]; exact polynomial_step_frobenius_zero p G _
    have := dvd_relation_step grading_compatibility_of_conjugation
    have hsum := map_sum (relation_derivation G) (fun i => C (f' i) * X ^ (p * i))
      (Finset.range N)
    have hsub := map_sub (relation_derivation G) (C (h ^ p) * u)
      (∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i))
    simp only [relation_derivation, AddMonoidHom.mk'_apply] at hsum hsub
    rwa [hsub, relation_step_mul, hsum, h_loc_5678, zero_mul, zero_add,
      Finset.sum_congr rfl fun i _ => relation_step_prime_mul_pow p G (f' i) i] at this
  have h_mem_1470 : G ∣ derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
      C (h ^ p * X ^ (p - 1) * n ^ p)) := by
    have e : derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
        C (h ^ p * X ^ (p - 1) * n ^ p)) =
        C (h ^ p) * (polynomial_relation_step G u - derivative G * iterated_polynomial p * C n ^ p) -
          (C (h ^ p) * polynomial_relation_step G u -
            ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i)) := by
      have hs : ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) =
          derivative G * ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      rw [hs]
      simp only [iterated_polynomial, map_mul, map_pow]
      ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right exists_root_action_scalar _) h_le_516
  have polynomial_differential_identity_impossible := (hlo_121.dvd_or_dvd h_mem_1470).resolve_left h_le_422
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  let e : ℕ → K[X] := fun i =>
    if i = 0 then derivative (f' 0) - h ^ p * X ^ (p - 1) * n ^ p else derivative (f' i)
  have he : ∑ i ∈ Finset.range N, C (e i) * X ^ (p * i) =
      ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
        C (h ^ p * X ^ (p - 1) * n ^ p) := by
    rw [hM, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [e, ↓reduceIte, Nat.add_one_ne_zero, mul_zero, pow_zero, mul_one, map_sub]
    ring
  have h0 := hind e (he ▸ polynomial_differential_identity_impossible) 0 lie_103
  simp only [e, ↓reduceIte] at h0
  exact derivative_ne_frobenius_multiple p (mul_ne_zero hh hn) (f' 0)
    (by rw [mul_pow]; linear_combination h0)

end ExplicitBounds_1.Curves_1
