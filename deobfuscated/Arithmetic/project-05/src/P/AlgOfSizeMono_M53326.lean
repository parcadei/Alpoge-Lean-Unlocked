module
public import P.MvPolynomialReductionCondition_M00728
public import P.Jump_M35996
public import P.ExistsFactorialMultipleMemSpan_M63887

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
open w_arith.V.weighted_order_bound.MatrixImplicationChain (exists_eventual_affine_exponent exists_joint_modular_model)
open Fintype (card)

private def iterated_polynomial_size {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem polynomial_size_eq_sum_of_support_subset {σ : Type} {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : iterated_polynomial_size P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.1 ha]; rfl

private theorem nested_polynomial_size_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    iterated_polynomial_size (P + Q) ≤ iterated_polynomial_size P + iterated_polynomial_size Q := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset support_add, polynomial_size_eq_sum_of_support_subset (P := P) Finset.subset_union_left,
    polynomial_size_eq_sum_of_support_subset (P := Q) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    have hc : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
    rw [hc]; exact Int.natAbs_add_le _ _

private theorem polynomial_size_sum_le_1 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    iterated_polynomial_size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, iterated_polynomial_size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterated_polynomial_size]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (nested_polynomial_size_add_le _ _).trans (by omega)

private theorem polynomial_size_monomial_le_1 {σ : Type} (a : σ →₀ ℕ) (c : ℤ) :
    iterated_polynomial_size (monomial a c) ≤ c.natAbs := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset support_monomial_subset, Finset.sum_singleton]; simp

private theorem nested_polynomial_size_mul_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    iterated_polynomial_size (P * Q) ≤ iterated_polynomial_size P * iterated_polynomial_size Q := by
  calc iterated_polynomial_size (P * Q)
      = iterated_polynomial_size (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial a (P.coeff a) * monomial b (Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support,
          iterated_polynomial_size (monomial a (P.coeff a) * monomial b (Q.coeff b)) :=
        (polynomial_size_sum_le_1 _ _).trans (Finset.sum_le_sum fun a _ => polynomial_size_sum_le_1 _ _)
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          rw [monomial_mul_monomial, ← Int.natAbs_mul]; exact polynomial_size_monomial_le_1 _ _
    _ = iterated_polynomial_size P * iterated_polynomial_size Q := by rw [iterated_polynomial_size, iterated_polynomial_size, Finset.sum_mul_sum]

private theorem polynomial_size_prod_le {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    iterated_polynomial_size (∏ i ∈ s, f i) ≤ ∏ i ∈ s, iterated_polynomial_size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [C_1] using polynomial_size_monomial_le_1 (σ := σ) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (nested_polynomial_size_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem polynomial_size_variable_pow_le {σ : Type} (i : σ) (e : ℕ) :
    iterated_polynomial_size (X i ^ e : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial]; exact polynomial_size_monomial_le_1 _ _

private theorem polynomial_size_variable_le_one {σ : Type} (i : σ) : iterated_polynomial_size (X i : MvPolynomial σ ℤ) ≤ 1 := by
  simpa using polynomial_size_variable_pow_le i 1

private theorem polynomial_size_neg_le {σ : Type} (P : MvPolynomial σ ℤ) :
    iterated_polynomial_size (-P) ≤ iterated_polynomial_size P := by
  have h : -P = monomial 0 (-1) * P := by rw [← C_apply, C_neg, C_1, neg_one_mul]
  rw [h]
  exact (nested_polynomial_size_mul_le _ _).trans
    (by simpa using Nat.mul_le_mul_right _ (polynomial_size_monomial_le_1 (σ := σ) 0 (-1)))

private theorem polynomial_size_rename_le_1 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    iterated_polynomial_size (rename f P) ≤ iterated_polynomial_size P := by
  calc iterated_polynomial_size (rename f P) = iterated_polynomial_size (∑ a ∈ P.support, rename f (monomial a (P.coeff a))) := by
        conv_lhs => rw [P.as_sum, map_sum]
    _ ≤ ∑ a ∈ P.support, iterated_polynomial_size (rename f (monomial a (P.coeff a))) := polynomial_size_sum_le_1 _ _
    _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs :=
        Finset.sum_le_sum fun a _ => by rw [rename_monomial]; exact polynomial_size_monomial_le_1 _ _
    _ = iterated_polynomial_size P := rfl

private theorem polynomial_size_pderiv_le {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) :
    iterated_polynomial_size (pderiv i P) ≤ P.totalDegree * iterated_polynomial_size P := by
  calc iterated_polynomial_size (pderiv i P) = iterated_polynomial_size (∑ a ∈ P.support, pderiv i (monomial a (P.coeff a))) := by
        conv_lhs => rw [P.as_sum, map_sum]
    _ ≤ ∑ a ∈ P.support, iterated_polynomial_size (pderiv i (monomial a (P.coeff a))) := polynomial_size_sum_le_1 _ _
    _ ≤ ∑ a ∈ P.support, P.totalDegree * (P.coeff a).natAbs := Finset.sum_le_sum fun a ha => by
        rw [pderiv_monomial]
        refine (polynomial_size_monomial_le_1 _ _).trans ?_
        rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
        exact Nat.mul_le_mul_right _
          ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree _ _))
    _ = P.totalDegree * iterated_polynomial_size P := by rw [iterated_polynomial_size, Finset.mul_sum]

private theorem total_degree_pderiv_le_of_le_succ {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun a ha => ?_
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  have := Finsupp.degree_mono (tsub_le_self : a - Finsupp.single i 1 ≤ a)
  simpa [Finsupp.degree_apply, Finsupp.sum] using this

private theorem derivation_mv_polynomial_aeval {K σ : Type} [Field K] [CharZero K] [Fintype σ]
    (D : Derivation ℚ K K) (u : σ → K) (P : MvPolynomial σ ℤ) :
    D (aeval u P) = ∑ i, aeval u (pderiv i P) * D (u i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h : aeval u (C c : MvPolynomial σ ℤ) = algebraMap ℚ K (c : ℚ) := by simp
    rw [h, D.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have h : ∀ i, aeval u (pderiv i (p * X j)) * D (u i) =
        aeval u (pderiv i p) * D (u i) * u j + if i = j then aeval u p * D (u j) else 0 := by
      intro i
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        aeval_X]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]; ring
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ j]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp,
      ← Finset.sum_mul]
    ring

private theorem polynomial_derivation_degree_bound {K σ : Type} [Field K] [CharZero K] [Fintype σ] (u : σ → K) {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (Q : Fin r → σ → MvPolynomial σ ℤ)
    (hQ : ∀ a l, aeval u (Q a l) = v a (u l)) (q R : ℕ) (hq : ∀ a l, (Q a l).totalDegree ≤ q)
    (hR : ∀ a l, iterated_polynomial_size (Q a l) ≤ R) (P : MvPolynomial σ ℤ) :
    ∀ (m : ℕ) (a : Fin m → Fin r), ∃ P' : MvPolynomial σ ℤ, P'.totalDegree ≤ P.totalDegree + m * q ∧
      iterated_polynomial_size P' ≤ iterated_polynomial_size P * (card σ * (P.totalDegree + m * q) * R) ^ m ∧
      aeval u P' = exists_eventual_affine_exponent (v ∘ a) (aeval u P) := by
  intro m
  induction m with
  | zero => intro a; exact ⟨P, by simp, by simp, by simp [exists_eventual_affine_exponent]⟩
  | succ m ih =>
    intro a
    obtain ⟨P', exists_weighted_homogeneous_monic_relation, hnorm, heq⟩ := ih (a ∘ Fin.succ)
    refine ⟨∑ i, pderiv i P' * Q (a 0) i, ?_, ?_, ?_⟩
    · refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
      have := total_degree_pderiv_le_of_le_succ i P'
      have := hq (a 0) i
      rw [add_mul, one_mul]
      omega
    · have hW : card σ * (P.totalDegree + m * q) * R ≤
          card σ * (P.totalDegree + (m + 1) * q) * R := by
        gcongr; omega
      have h_le_2070 : P'.totalDegree ≤ P.totalDegree + (m + 1) * q := by rw [add_mul]; omega
      calc iterated_polynomial_size (∑ i, pderiv i P' * Q (a 0) i)
          ≤ ∑ i : σ, P'.totalDegree * iterated_polynomial_size P' * R :=
            (polynomial_size_sum_le_1 _ _).trans (Finset.sum_le_sum fun i _ => (nested_polynomial_size_mul_le _ _).trans
              (Nat.mul_le_mul (polynomial_size_pderiv_le i P') (hR (a 0) i)))
        _ = card σ * (P'.totalDegree * iterated_polynomial_size P' * R) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ card σ * ((P.totalDegree + (m + 1) * q) *
              (iterated_polynomial_size P * (card σ * (P.totalDegree + (m + 1) * q) * R) ^ m) * R) := by
            gcongr
            exact hnorm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW m))
        _ = iterated_polynomial_size P * (card σ * (P.totalDegree + (m + 1) * q) * R) ^ (m + 1) := by ring
    · rw [map_sum]
      simp only [map_mul, hQ]
      rw [← derivation_mv_polynomial_aeval, heq, w_arith.V.weighted_order_bound.MatrixImplicationChain.SubspaceDegree.iterated_derivation_eq_head_tail]
      rfl

private theorem polynomial_size_one_le {σ : Type} : iterated_polynomial_size (1 : MvPolynomial σ ℤ) ≤ 1 := by
  rw [← C_1, C_apply]; exact polynomial_size_monomial_le_1 _ _

private theorem polynomial_size_prod_le_one {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, iterated_polynomial_size (f i) ≤ 1) : iterated_polynomial_size (∏ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polynomial_size_one_le (σ := σ)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    refine (nested_polynomial_size_mul_le _ _).trans ?_
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun l hl => h l (Finset.mem_insert_of_mem hl)
    calc iterated_polynomial_size (f i) * iterated_polynomial_size (∏ l ∈ s, f l) ≤ 1 * 1 := Nat.mul_le_mul h1 h2
      _ = 1 := rfl

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, ⟨hd, hn⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hn.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem exists_factorial_multiple_mem_span (G : ℕ → ℕ) (hG : Num_100 G) (hS : Pol_100.EquivariantRadialContraction G)
    (hD : prime_absolute_value_condition_4 G) (ScaledLaurentMonomialData : AnalyticLocalSection) (r g : ℕ) (v : Fin r → Derivation ℚ ScaledLaurentMonomialData.K ScaledLaurentMonomialData.K)
    (hX : ScaledLaurentMonomialData.Pol_100 g) (wed_100 : ScaledLaurentMonomialData.SeparatedBasisData g v) :
    ∃ (σ : Type) (_ : Fintype σ) (u : σ → ScaledLaurentMonomialData.K) (j : Fin ScaledLaurentMonomialData.s → σ)
      (Q : Fin r → σ → MvPolynomial σ ℤ),
      card σ ≤ g + g * g ∧ (∀ l, Alg_102 (G (G (G g))) ScaledLaurentMonomialData.y (u l)) ∧ (∀ i, u (j i) = ScaledLaurentMonomialData.T i) ∧
      (∀ a l, aeval u (Q a l) = v a (u l)) ∧ (∀ a l, (Q a l).totalDegree ≤ 2 * G (G g) + 3) ∧
      ∀ a l, iterated_polynomial_size (Q a l) ≤ (g + 1) * (G (G g) + 1) * 4 ^ G (G g) := by
  classical
  have hX' : Sized_1 g ScaledLaurentMonomialData.toFieldWithFinitelyGeneratedSubfield ScaledLaurentMonomialData.y ScaledLaurentMonomialData.c ScaledLaurentMonomialData.w := hX
  obtain ⟨hind, -, htop, hcard, hc, hw, hT⟩ := hX'
  let ξ := ScaledLaurentMonomialData.γ ⊕ ScaledLaurentMonomialData.ι ⊕ Fin ScaledLaurentMonomialData.s
  let x : ξ → ScaledLaurentMonomialData.K := Sum.elim ScaledLaurentMonomialData.c (Sum.elim ScaledLaurentMonomialData.w ScaledLaurentMonomialData.T)
  have h_loc_20051 : card ξ ≤ g := by
    simp only [ξ, Fintype.card_sum, Fintype.card_fin] at hcard ⊢; omega
  have hx : ∀ l, Alg_102 g ScaledLaurentMonomialData.y (x l) := by
    rintro (k | l | i)
    · exact hc k
    · exact hw l
    · exact hT i
  have hgen : ∀ f : ScaledLaurentMonomialData.K, f ∈ gen x := by
    intro f
    have hle : gen (Sum.elim ScaledLaurentMonomialData.c ScaledLaurentMonomialData.w) ≤ gen x := by
      refine IntermediateField.adjoin.mono ℚ _ _ ?_
      rintro _ ⟨k | l, rfl⟩
      · exact ⟨Sum.inl k, rfl⟩
      · exact ⟨Sum.inr (Sum.inl l), rfl⟩
    exact hle (htop ▸ IntermediateField.mem_top)
  let E : FinitelyIndexedField := { K := ScaledLaurentMonomialData.K, τ := Fin ScaledLaurentMonomialData.m ⊕ Fin ScaledLaurentMonomialData.s, y := ScaledLaurentMonomialData.y, indep := hind }
  obtain ⟨hr, hvf, -, -⟩ := hD ScaledLaurentMonomialData g (Fin r) v hX wed_100
  rw [Fintype.card_fin] at hr
  have h_le_7478 : g ≤ G g := (hG.weight_lt_of_boundary_bound g).le
  have hgd : g ≤ G (G g) := h_le_7478.trans (hG.weight_lt_of_boundary_bound _).le
  have extended_function_family : E.Inv_100 (G g) x := by
    refine ⟨?_, h_loc_20051.trans h_le_7478, fun l => alg_111 h_le_7478 (hx l)⟩
    show card (Fin ScaledLaurentMonomialData.m ⊕ Fin ScaledLaurentMonomialData.s) ≤ G g
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard ⊢; omega
  have hquot : ∀ a l, Quo_100 (G (G g)) x (v a (x l)) := fun a l =>
    hS.2.2.2.2.1 E (G g) ξ x (v a (x l)) extended_function_family (hvf a _ (hx l)) (hgen _)
  choose A B hA hB hB0 hAB using hquot
  obtain ⟨d, hd⟩ : ∃ d, d = G (G g) := ⟨_, rfl⟩
  rw [← hd] at hA hB hgd ⊢
  let σ := ξ ⊕ (Fin r × ξ)
  obtain ⟨u, hul, nonvanishing_on_closed_ball_of_preconnected⟩ : ∃ u : σ → ScaledLaurentMonomialData.K, (∀ l, u (Sum.inl l) = x l) ∧
      ∀ p : Fin r × ξ, u (Sum.inr p) = (aeval x (B p.1 p.2))⁻¹ :=
    ⟨Sum.elim x _, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨QL, h_loc_23428⟩ : ∃ QL : Fin r → ξ → MvPolynomial σ ℤ,
      ∀ a l, QL a l = rename Sum.inl (A a l) * X (Sum.inr (a, l)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨is_conjugate_at_level, hQR⟩ : ∃ is_conjugate_at_level : Fin r → Fin r × ξ → MvPolynomial σ ℤ, ∀ a p, is_conjugate_at_level a p =
      -(X (Sum.inr p) ^ 2 * ∑ l, rename Sum.inl (pderiv l (B p.1 p.2)) * QL a l) :=
    ⟨_, fun _ _ => rfl⟩
  have hxu : ∀ P : MvPolynomial ξ ℤ, aeval u (rename Sum.inl P) = aeval x P := fun P => by
    rw [aeval_rename, show u ∘ Sum.inl = x from funext hul]
  have hvx : ∀ a l, aeval u (QL a l) = v a (x l) := fun a l => by
    rw [h_loc_23428, map_mul, hxu, aeval_X, nonvanishing_on_closed_ball_of_preconnected, ← hAB, mul_right_comm, mul_inv_cancel₀ (hB0 a l), one_mul]
  have h_loc_306 : ∀ a p, aeval u (is_conjugate_at_level a p) = v a (u (Sum.inr p)) := fun a p => by
    rw [hQR, nonvanishing_on_closed_ball_of_preconnected, Derivation.leibniz_inv, derivation_mv_polynomial_aeval]
    simp only [map_neg, map_mul, map_pow, map_sum, hxu, aeval_X, nonvanishing_on_closed_ball_of_preconnected, hvx, smul_eq_mul, neg_mul]
  have h_monic_25 : ∀ p : Fin r × ξ, ∀ l,
      (rename Sum.inl (pderiv l (B p.1 p.2)) : MvPolynomial σ ℤ).totalDegree ≤ d ∧
      iterated_polynomial_size (rename Sum.inl (pderiv l (B p.1 p.2)) : MvPolynomial σ ℤ) ≤ d * 2 ^ d := fun p l =>
    ⟨(totalDegree_rename_le _ _).trans ((total_degree_pderiv_le_of_le_succ _ _).trans (hB p.1 p.2).1),
      (polynomial_size_rename_le_1 _ _).trans ((polynomial_size_pderiv_le _ _).trans
        (Nat.mul_le_mul (hB p.1 p.2).1 (hB p.1 p.2).2))⟩
  have h_ne_zero_1086 : ∀ a l, (QL a l).totalDegree ≤ d + 1 ∧ iterated_polynomial_size (QL a l) ≤ 2 ^ d := fun a l => by
    rw [h_loc_23428]
    refine ⟨(totalDegree_mul _ _).trans ?_, (nested_polynomial_size_mul_le _ _).trans ?_⟩
    · rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl : ξ → σ) (A a l)).trans (hA a l).1
      omega
    · have := (polynomial_size_rename_le_1 (Sum.inl : ξ → σ) (A a l)).trans (hA a l).2
      have := polynomial_size_variable_le_one (Sum.inr (a, l) : σ)
      calc _ ≤ 2 ^ d * 1 := Nat.mul_le_mul ‹_› ‹_›
        _ = 2 ^ d := mul_one _
  have h4 : (2 : ℕ) ^ d * 2 ^ d = 4 ^ d := by rw [← mul_pow]; norm_num
  have hRb : ∀ a p, (is_conjugate_at_level a p).totalDegree ≤ 2 * d + 3 ∧
      iterated_polynomial_size (is_conjugate_at_level a p) ≤ g * (d * 4 ^ d) := fun a p => by
    rw [hQR]
    refine ⟨?_, (polynomial_size_neg_le _).trans ((nested_polynomial_size_mul_le _ _).trans ?_)⟩
    · rw [totalDegree_neg]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X_pow]
      have : (∑ l, rename Sum.inl (pderiv l (B p.1 p.2)) * QL a l).totalDegree ≤ 2 * d + 1 :=
        totalDegree_finsetSum_le fun l _ => (totalDegree_mul _ _).trans (by
          have := (h_monic_25 p l).1; have := (h_ne_zero_1086 a l).1; omega)
      omega
    · calc iterated_polynomial_size (X (Sum.inr p) ^ 2 : MvPolynomial σ ℤ) *
            iterated_polynomial_size (∑ l, rename Sum.inl (pderiv l (B p.1 p.2)) * QL a l)
          ≤ 1 * ∑ l : ξ, d * 2 ^ d * 2 ^ d :=
            Nat.mul_le_mul (polynomial_size_variable_pow_le _ _) ((polynomial_size_sum_le_1 _ _).trans
              (Finset.sum_le_sum fun l _ => (nested_polynomial_size_mul_le _ _).trans
                (Nat.mul_le_mul (h_monic_25 p l).2 (h_ne_zero_1086 a l).2)))
        _ = card ξ * (d * 4 ^ d) := by
            rw [one_mul, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc, h4]
        _ ≤ g * (d * 4 ^ d) := Nat.mul_le_mul_right _ h_loc_20051
  refine ⟨σ, inferInstance, u, fun i => Sum.inl (Sum.inr (Sum.inr i)),
    fun a => Sum.elim (QL a) (is_conjugate_at_level a), ?_, ?_, fun i => hul _, ?_, ?_, ?_⟩
  · simp only [σ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact Nat.add_le_add h_loc_20051 (Nat.mul_le_mul (hr.trans
      (by simp only [Fintype.card_sum, Fintype.card_fin] at hcard; omega)) h_loc_20051)
  · rintro (l | p)
    · rw [hul]; exact alg_111 (hgd.trans (hG.weight_lt_of_boundary_bound _).le) (hx l)
    · rw [nonvanishing_on_closed_ball_of_preconnected]
      have hxd : ∀ l, Alg_102 d E.y (x l) := fun l => alg_111 hgd (hx l)
      have := (hS.2.1 E d ξ).1 x _ hxd ⟨1, B p.1 p.2,
        ⟨by simp, polynomial_size_one_le.trans Nat.one_le_two_pow⟩,
        hB p.1 p.2, hB0 p.1 p.2, by rw [map_one, mul_inv_cancel₀ (hB0 p.1 p.2)]⟩
      exact this
  · rintro a (l | p)
    · rw [hul]; exact hvx a l
    · exact h_loc_306 a p
  · rintro a (l | p)
    · exact (h_ne_zero_1086 a l).1.trans (by omega)
    · exact (hRb a p).1
  · have hR : 2 ^ d ≤ (g + 1) * (d + 1) * 4 ^ d := by
      calc 2 ^ d ≤ 1 * 1 * 4 ^ d := by
            rw [one_mul, one_mul, ← h4]; exact Nat.le_mul_of_pos_left _ (by positivity)
        _ ≤ _ := by gcongr <;> omega
    rintro a (l | p)
    · exact (h_ne_zero_1086 a l).2.trans hR
    · refine (hRb a p).2.trans ?_
      calc g * (d * 4 ^ d) ≤ (g + 1) * ((d + 1) * 4 ^ d) := by gcongr <;> omega
        _ = _ := by ring

private theorem iterate_lower_bounds_of_le {G : ℕ → ℕ} (hG : Num_100 G) {g b : ℕ} (hgb : g ≤ b) :
    2 * G (G g) + 3 ≤ G^[4] b ∧ (g + 1) * (G (G g) + 1) * 4 ^ G (G g) ≤ G^[5] b ∧
      g + g * g ≤ G^[2] b := by
  have hd : G (G g) ≤ G^[2] b := hG.iterate_le_size_add_mul (i := 2) le_rfl hgb
  have h_loc_21473 : 1000 ≤ G^[2] b := hG.thousand_le_majorant b
  have hg0 : g ≤ G^[0] b := hgb
  have hg2 : g ≤ G^[2] b := hG.up hg0 (by norm_num)
  have h2 : 2 ≤ G^[2] b := le_trans (by norm_num) h_loc_21473
  have h1 : 1 ≤ G^[2] b := le_trans (by norm_num) h_loc_21473
  have h4 : 4 ≤ G^[2] b := le_trans (by norm_num) h_loc_21473
  refine ⟨hG.lev_100 (hG.mat_101 h2 hd) (hG.up (le_trans (by norm_num) h_loc_21473) (by norm_num)), ?_,
    hG.lev_100 (hG.up hg0 (by norm_num)) (hG.mat_101 hg0 hg0)⟩
  exact hG.mat_101 (hG.mat_101 (hG.lev_100 hg2 h1) (hG.lev_100 hd h1))
    (hG.up (hG.pow_le_span_bounded_monomials h4 hd) (by norm_num))

theorem multivariate_polynomial_bound_1 : polynomial_relation_of_lift_and_prime_abs := by
  intro G G' hL hS hD ScaledLaurentMonomialData r g v hX wed_100
  classical
  have hG : Num_100 G := hL.1
  obtain ⟨σ, _, u, j, Q, hN, hsize, hj, hQ, hq, hR⟩ := exists_factorial_multiple_mem_span G hG hS hD ScaledLaurentMonomialData r g v hX wed_100
  obtain ⟨h_loc_9598, -, h_loc_19305⟩ := iterate_lower_bounds_of_le hG (le_refl g)
  let e := Fintype.equivFin σ
  refine ⟨card σ, u ∘ e.symm, hL.le (hN.trans h_loc_19305) (by norm_num),
    fun l => alg_111 ?_ (hsize _), fun n k m i a b => ?_⟩
  · exact hL.le (i := 3) (b := g) le_rfl (by norm_num)
  let P₀ : MvPolynomial σ ℤ := ∏ l, X (j (i l)) ^ (b l : ℕ)
  have hP₀ : aeval u P₀ = exists_joint_modular_model (ScaledLaurentMonomialData.T ∘ i) b := by
    simp only [P₀, exists_joint_modular_model, map_prod, map_pow, aeval_X, hj, Function.comp_apply]
  have h_le_521 : P₀.totalDegree ≤ n * k := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ l, (X (j (i l)) ^ (b l : ℕ) : MvPolynomial σ ℤ).totalDegree
        ≤ ∑ _l : Fin n, k := Finset.sum_le_sum fun l _ => by
          rw [totalDegree_X_pow]; exact (b l).2.le
      _ = n * k := by simp
  have h_le_8431 : iterated_polynomial_size P₀ ≤ 1 := polynomial_size_prod_le_one _ _ fun l _ => polynomial_size_variable_pow_le _ _
  obtain ⟨P', exists_weighted_homogeneous_monic_relation, hnorm, heq⟩ := polynomial_derivation_degree_bound u v Q hQ _ _ hq hR P₀ m a
  set q := 2 * G (G g) + 3
  set R := (g + 1) * (G (G g) + 1) * 4 ^ G (G g)
  set map_polynomial_family_comp := g + n + k + m
  obtain ⟨hqb, hRb, h_le_2509⟩ := iterate_lower_bounds_of_le hG (show g ≤ map_polynomial_family_comp by omega)
  have hn : n ≤ G^[0] map_polynomial_family_comp := show n ≤ map_polynomial_family_comp by omega
  have hk : k ≤ G^[0] map_polynomial_family_comp := show k ≤ map_polynomial_family_comp by omega
  have hm : m ≤ G^[0] map_polynomial_family_comp := show m ≤ map_polynomial_family_comp by omega
  have hnk : n * k ≤ G^[1] map_polynomial_family_comp := hG.mat_101 hn hk
  have parabolic_lie_automorphism_iff_real : m * q ≤ G^[5] map_polynomial_family_comp := hG.mat_101 (hG.up hm (by norm_num)) hqb
  have h_le_5616 : n * k + m * q ≤ G^[6] map_polynomial_family_comp := hG.lev_100 (hG.up hnk (by norm_num)) parabolic_lie_automorphism_iff_real
  have hW : card σ * (n * k + m * q) * R ≤ G^[8] map_polynomial_family_comp :=
    hG.mat_101 (hG.mat_101 (hG.up (hN.trans h_le_2509) (by norm_num)) h_le_5616) (hG.up hRb (by norm_num))
  have h_loc_23711 : (card σ * (n * k + m * q) * R) ^ m ≤ G^[9] map_polynomial_family_comp := hG.pow_le_span_bounded_monomials hW (hG.up hm (by norm_num))
  refine ⟨rename e P', ?_, ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_rename_le _ _).trans (exists_weighted_homogeneous_monic_relation.trans ?_)
    have := hL.le h_loc_9598 (by norm_num)
    have : m * q ≤ G' g * m := by rw [mul_comm]; exact Nat.mul_le_mul_right _ this
    omega
  · refine (totalDegree_rename_le _ _).trans (exists_weighted_homogeneous_monic_relation.trans ?_)
    exact (Nat.add_le_add_right h_le_521 _).trans (hL.le h_le_5616 (by norm_num))
  · show iterated_polynomial_size (rename e P') ≤ 2 ^ G' map_polynomial_family_comp
    refine (polynomial_size_rename_le_1 _ _).trans (hnorm.trans ?_)
    calc iterated_polynomial_size P₀ * (card σ * (P₀.totalDegree + m * q) * R) ^ m
        ≤ 1 * (card σ * (n * k + m * q) * R) ^ m := by gcongr
      _ ≤ G' map_polynomial_family_comp := by rw [one_mul]; exact hL.le h_loc_23711 (by norm_num)
      _ ≤ 2 ^ G' map_polynomial_family_comp := (Nat.lt_two_pow_self).le
  · rw [aeval_rename, show (u ∘ e.symm) ∘ e = u from funext fun l => by simp [e], heq, hP₀]

end w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
