import P.ModelLiftingPrinciples_M31198
import P.LaurentSeriesConditionPow_M98008

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance.PolynomialFieldExtension_1
open OppositeUnipotentFactorization LaurentSeriesSupport

variable {L : Type} [Field L]

private lemma order_and_leading_coeff {x : L⸨X⸩} {n : ℤ} (h1 : x.coeff n ≠ 0) (h2 : ∀ m < n, x.coeff m = 0) :
    x.order = n := by
  have hx : x ≠ 0 := fun h => h1 (by simp [h])
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h1) ?_
  by_contra h
  exact (HahnSeries.coeff_order_eq_zero.not.mpr hx) (h2 _ (not_le.mp h))

private lemma coeff_aeval_of_total_degree_le (p : Polynomial L) (Y : L⸨X⸩) (n : ℤ) :
    (Polynomial.aeval Y p).coeff n = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (Y ^ k).coeff n := by
  rw [Polynomial.aeval_eq_sum_range, HahnSeries.coeff_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Algebra.smul_def, Genus_1.algebra_map_eq_single_zero_3, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul,
      smul_eq_mul]

theorem laurent_aeval_leading_coeff {a : ℕ} (ha : 0 < a) {Y : L⸨X⸩} (hY : laurent_series_condition a Y) (p : Polynomial L) :
    (Polynomial.aeval Y p).coeff (-(a * p.natDegree : ℕ)) = p.leadingCoeff ∧
      ∀ m < -((a * p.natDegree : ℕ) : ℤ), (Polynomial.aeval Y p).coeff m = 0 := by
  have ten_101 : ∀ k, laurent_series_condition (a * k) (Y ^ k) := laurent_series_condition_pow hY
  constructor
  · rw [coeff_aeval_of_total_degree_le, Finset.sum_eq_single p.natDegree]
    · rw [(ten_101 _).1, mul_one]; rfl
    · intro k hk eva_108
      have hk' : k < p.natDegree := by
        have := Finset.mem_range.mp hk; omega
      rw [(ten_101 k).2 _ (by
        have : a * k < a * p.natDegree := Nat.mul_lt_mul_of_pos_left hk' ha
        push_cast; omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
  · intro m hm
    rw [coeff_aeval_of_total_degree_le]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [(ten_101 k).2 _ (by
      have : a * k ≤ a * p.natDegree := Nat.mul_le_mul_left a hk'
      push_cast at hm ⊢; omega), mul_zero]

theorem order_and_leading_coeff_aeval {a : ℕ} (ha : 0 < a) {Y : L⸨X⸩} (hY : laurent_series_condition a Y) {p : Polynomial L} (hp : p ≠ 0) :
    Polynomial.aeval Y p ≠ 0 ∧ (Polynomial.aeval Y p).order = -((a * p.natDegree : ℕ) : ℤ) ∧
      (Polynomial.aeval Y p).leadingCoeff = p.leadingCoeff := by
  obtain ⟨h1, h2⟩ := laurent_aeval_leading_coeff ha hY p
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have eva_108 : (Polynomial.aeval Y p).coeff (-((a * p.natDegree : ℕ) : ℤ)) ≠ 0 := by rw [h1]; exact hl
  have ho := order_and_leading_coeff eva_108 h2
  refine ⟨fun h => eva_108 (by simp [h]), ho, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, ho, h1]


theorem integral_relation_of_relatively_closed {g : ℕ} (hg : 0 < g) {Y Z : L⸨X⸩} (hY : laurent_series_condition (2 * g) Y)
    (int_109 : laurent_series_condition (2 * g + 1) Z) (p : Fin (2 * g) → Polynomial L)
    (h : ∑ i, Polynomial.aeval Y (p i) * Z ^ (i : ℕ) = 0) : ∀ i, p i = 0 := by
  classical
  have ha : 0 < 2 * g := by omega
  have h_loc_5629 : ∀ i, p i ≠ 0 → Polynomial.aeval Y (p i) * Z ^ (i : ℕ) ≠ 0 ∧
      (Polynomial.aeval Y (p i) * Z ^ (i : ℕ)).order = -((2 * g * (p i).natDegree + (2 * g + 1) * i : ℕ) : ℤ) ∧
      (Polynomial.aeval Y (p i) * Z ^ (i : ℕ)).leadingCoeff = (p i).leadingCoeff := by
    intro i hi
    obtain ⟨h0, ho, hl⟩ := order_and_leading_coeff_aeval ha hY hi
    obtain ⟨h_loc_8439, h_ne_208, h_le_1280⟩ := laurent_condition_iff.mp (laurent_series_condition_pow int_109 (i : ℕ))
    refine ⟨mul_ne_zero h0 h_loc_8439, ?_, ?_⟩
    · rw [HahnSeries.order_mul h0 h_loc_8439, ho, h_ne_208]; push_cast; ring
    · rw [HahnSeries.leadingCoeff_mul, hl, h_le_1280, mul_one]
  by_contra eva_108
  push Not at eva_108
  set s := Finset.univ.filter fun i => p i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := eva_108
    exact ⟨i, by simp [s, hi]⟩
  obtain ⟨i0, mul_vec_mem_kernel, stable_subspace_of_commuting_span⟩ := s.exists_max_image
    (fun i => (2 * g * (p i).natDegree + (2 * g + 1) * (i : ℕ) : ℕ)) hs
  have h_loc_4825 : p i0 ≠ 0 := (Finset.mem_filter.mp mul_vec_mem_kernel).2
  have hdist : ∀ i j : Fin (2 * g), 2 * g * (p i).natDegree + (2 * g + 1) * (i : ℕ) =
      2 * g * (p j).natDegree + (2 * g + 1) * (j : ℕ) → i = j := by
    intro i j hij
    have hi := i.2
    have hj := j.2
    have e1 : (2 * g * (p i).natDegree + (2 * g + 1) * (i : ℕ)) % (2 * g) = i := by
      rw [show 2 * g * (p i).natDegree + (2 * g + 1) * (i : ℕ) = (i : ℕ) + 2 * g * ((p i).natDegree + i) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    have e2 : (2 * g * (p j).natDegree + (2 * g + 1) * (j : ℕ)) % (2 * g) = j := by
      rw [show 2 * g * (p j).natDegree + (2 * g + 1) * (j : ℕ) = (j : ℕ) + 2 * g * ((p j).natDegree + j) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    exact Fin.ext (by rw [← e1, ← e2, hij])
  have hc := congrArg (fun x : L⸨X⸩ => x.coeff (-((2 * g * (p i0).natDegree + (2 * g + 1) * i0 : ℕ) : ℤ))) h
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hc
  rw [Finset.sum_eq_single i0] at hc
  · obtain ⟨_, ho, hl⟩ := h_loc_5629 i0 h_loc_4825
    rw [← ho, ← HahnSeries.leadingCoeff_eq, hl] at hc
    exact Polynomial.leadingCoeff_ne_zero.mpr h_loc_4825 hc
  · intro i _ hne'
    by_cases hpi : p i = 0
    · simp [hpi]
    · obtain ⟨_, ho, _⟩ := h_loc_5629 i hpi
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [ho]
      have hle := stable_subspace_of_commuting_span i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi⟩)
      have hne2 : 2 * g * (p i).natDegree + (2 * g + 1) * (i : ℕ) ≠
          2 * g * (p i0).natDegree + (2 * g + 1) * (i0 : ℕ) := fun e => hne' (hdist i i0 e)
      have hlt := lt_of_le_of_ne hle hne2
      exact neg_lt_neg (by exact_mod_cast hlt)
  · intro h'; exact absurd (Finset.mem_univ _) h'

theorem adjoin_eq_top_of_consecutive_orders (cells : CoreHypotheses) {L : Type} [Field L] {g : ℕ} (hg : 0 < g) (C : FixedPairDecomposition L g) (hC : C.theta_value_entry_nonvanishing)
    (Y Z : C.ring) (hY : laurent_series_condition (2 * g) Y.1) (int_109 : laurent_series_condition (2 * g + 1) Z.1) :
    IntermediateField.adjoin L {algebraMap C.ring (FractionRing C.ring) Y,
      algebraMap C.ring (FractionRing C.ring) Z} = ⊤ := by
  classical
  have h_loc_18099 : algebraMap C.ring (FractionRing C.ring) Y ∈ IntermediateField.adjoin L
      {algebraMap C.ring (FractionRing C.ring) Y, algebraMap C.ring (FractionRing C.ring) Z} :=
    IntermediateField.subset_adjoin L _ (Set.mem_insert _ _)
  have h_loc_8389 : algebraMap C.ring (FractionRing C.ring) Z ∈ IntermediateField.adjoin L
      {algebraMap C.ring (FractionRing C.ring) Y, algebraMap C.ring (FractionRing C.ring) Z} :=
    IntermediateField.subset_adjoin L _ (Set.mem_insert_of_mem _ rfl)
  generalize hE : IntermediateField.adjoin L
    {algebraMap C.ring (FractionRing C.ring) Y, algebraMap C.ring (FractionRing C.ring) Z} = E at h_loc_18099 h_loc_8389 ⊢
  have h_loc_16060 : ∀ q : Polynomial L, algebraMap C.ring (FractionRing C.ring) (Polynomial.aeval Y q) ∈ E := by
    intro q
    rw [← Polynomial.aeval_algebraMap_apply, Polynomial.aeval_eq_sum_range]
    exact E.sum_mem fun k _ => E.smul_mem (pow_mem h_loc_18099 k)
  obtain ⟨hfin, hrank⟩ := ((cells.specializes_to_endomorphism_polynomial.polynomial_linear_independence L g C.ring).2 C hC rfl).2.2 (2 * g) Y hY (by omega)
  have hA : ∀ x : C.ring, algebraMap C.ring (FractionRing C.ring) x ∈ E := by
    intro x
    let v : Fin (2 * g + 1) → C.ring := Fin.cons x fun i : Fin (2 * g) => Z ^ (i : ℕ)
    have hnot : ¬ LinearIndependent (Algebra.adjoin L {Y}) v := by
      intro hli
      have := hli.fintype_card_le_finrank
      rw [hrank, Fintype.card_fin] at this
      omega
    obtain ⟨c, hsum, hc⟩ := Fintype.not_linearIndependent_iff.mp hnot
    have exists_mvpolynomial_of_bivariate : ∀ i, ∃ q : Polynomial L, Polynomial.aeval Y q = (c i : C.ring) := by
      intro i
      have : (c i : C.ring) ∈ (Polynomial.aeval (R := L) Y).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval L Y]; exact (c i).2
      obtain ⟨q, hq⟩ := this
      exact ⟨q, hq⟩
    choose q hq using exists_mvpolynomial_of_bivariate
    rw [Fin.sum_univ_succ] at hsum
    simp only [v, Fin.cons_zero, Fin.cons_succ, Subalgebra.smul_def, smul_eq_mul] at hsum
    have hc0 : (c 0 : C.ring) ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_add] at hsum
      have tan_101 := integral_relation_of_relatively_closed hg hY int_109 (fun i => q i.succ) (by
        have := congrArg (fun w : C.ring => (w : L⸨X⸩)) hsum
        simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
          ZeroMemClass.coe_zero] at this
        rw [← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hq i.succ, Polynomial.aeval_subalgebra_coe])
      obtain ⟨i, hi⟩ := hc
      refine hi (Subtype.ext ?_)
      refine Fin.cases (by simpa using h0) (fun j => ?_) i
      rw [← hq j.succ, tan_101 j, map_zero]; rfl
    have hinj := IsFractionRing.injective C.ring (FractionRing C.ring)
    have h_ne_zero_1278 : algebraMap C.ring (FractionRing C.ring) (c 0) ≠ 0 := fun h => hc0 (hinj (by rw [h, map_zero]))
    have hK := congrArg (algebraMap C.ring (FractionRing C.ring)) hsum
    rw [map_add, map_mul, map_sum, map_zero] at hK
    have hx : algebraMap C.ring (FractionRing C.ring) x =
        -(∑ i : Fin (2 * g), algebraMap C.ring (FractionRing C.ring) (c i.succ * Z ^ (i : ℕ))) /
          algebraMap C.ring (FractionRing C.ring) (c 0) := by
      rw [eq_div_iff h_ne_zero_1278]
      linear_combination hK
    rw [hx]
    refine E.div_mem (E.neg_mem (E.sum_mem fun i _ => ?_)) (by rw [← hq 0]; exact h_loc_16060 _)
    rw [map_mul, map_pow, ← hq i.succ]
    exact E.mul_mem (h_loc_16060 _) (pow_mem h_loc_8389 _)
  refine eq_top_iff.mpr fun w _ => ?_
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective C.ring w
  exact E.div_mem (hA a) (hA b)

end w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance.PolynomialFieldExtension_1
