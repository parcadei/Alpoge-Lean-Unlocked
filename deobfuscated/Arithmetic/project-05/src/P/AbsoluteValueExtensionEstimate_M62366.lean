module
public import P.IsDedekindBound_M41487
public import P.Jump_M35996

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open MvPolynomial AbcStatement_1 w_arith.V.EffectiveForm_1

variable {F : Type} [Field F] [NumberField F]

private def binary_degree_bound (k B D : ℕ) (p : MvPolynomial (Fin 2) F) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (d : ι → Fin 2 →₀ ℕ) (c : ι → F), Fintype.card ι ≤ k ∧
    (∀ i, ht (c i) ≤ B) ∧ (∀ i, d i 0 + d i 1 ≤ D) ∧ p = ∑ i, monomial (d i) (c i)

private theorem binary_degree_bound.mono {k B D k' B' D' : ℕ} {p : MvPolynomial (Fin 2) F}
    (hp : binary_degree_bound k B D p) (hk : k ≤ k') (hB : B ≤ B') (hD : D ≤ D') :
    binary_degree_bound k' B' D' p := by
  obtain ⟨ι, _, d, c, hι, hc, hd, rfl⟩ := hp
  exact ⟨ι, _, d, c, hι.trans hk, fun i => (hc i).trans (by exact_mod_cast hB),
    fun i => (hd i).trans hD, rfl⟩

private theorem bounded_constant_polynomial {c : F} {B : ℕ} (hc : ht c ≤ B) : binary_degree_bound 1 B 0 (C c) :=
  ⟨Unit, inferInstance, fun _ => 0, fun _ => c, by simp, fun _ => hc, fun _ => by simp,
    by simp⟩

private theorem bivariate_bound_zero (B D : ℕ) : binary_degree_bound 0 B D (0 : MvPolynomial (Fin 2) F) :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, by simp, fun i => i.elim, fun i => i.elim,
    by simp⟩

private theorem binary_degree_bound.add {k k' B D : ℕ} {p q : MvPolynomial (Fin 2) F}
    (hp : binary_degree_bound k B D p) (hq : binary_degree_bound k' B D q) :
    binary_degree_bound (k + k') B D (p + q) := by
  obtain ⟨ι, _, d, c, hι, hc, hd, rfl⟩ := hp
  obtain ⟨κ, _, e, a, hκ, ha, he, rfl⟩ := hq
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim d e, Sum.elim c a, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum]
    omega
  · rintro (i | j)
    exacts [hc i, ha j]
  · rintro (i | j)
    exacts [hd i, he j]
  · rw [Fintype.sum_sum_type]
    rfl

private theorem binary_degree_bound.mul {k B D k' B' D' : ℕ} {p q : MvPolynomial (Fin 2) F}
    (hp : binary_degree_bound k B D p) (hq : binary_degree_bound k' B' D' q) :
    binary_degree_bound (k * k') (B + B') (D + D') (p * q) := by
  obtain ⟨ι, _, d, c, hι, hc, hd, rfl⟩ := hp
  obtain ⟨κ, _, e, a, hκ, ha, he, rfl⟩ := hq
  refine ⟨ι × κ, inferInstance, fun x => d x.1 + e x.2, fun x => c x.1 * a x.2, ?_,
    fun x => ?_, fun x => ?_, ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul hι hκ
  · push_cast
    exact (height_mul_le_2 _ _).trans (add_le_add (hc x.1) (ha x.2))
  · simp only [Finsupp.add_apply]
    have := hd x.1
    have := he x.2
    omega
  · rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    simp only [monomial_mul_monomial]

private theorem bivariate_bound_one : binary_degree_bound 1 0 0 (1 : MvPolynomial (Fin 2) F) := by
  simpa using bounded_constant_polynomial (c := (1 : F)) (B := 0) (by simp)

private theorem binary_degree_bound.pow {k B D : ℕ} {p : MvPolynomial (Fin 2) F}
    (hp : binary_degree_bound k B D p) (n : ℕ) : binary_degree_bound (k ^ n) (n * B) (n * D) (p ^ n) := by
  induction n with
  | zero => simpa using bivariate_bound_one
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact ih.mul hp

private theorem bivariate_bound_finset_sum {ι : Type} {k B D : ℕ} (s : Finset ι)
    {f : ι → MvPolynomial (Fin 2) F} (hf : ∀ i ∈ s, binary_degree_bound k B D (f i)) :
    binary_degree_bound (s.card * k) B D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bivariate_bound_zero B D
  | insert a s ha ih =>
    have h := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rwa [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]

private theorem hei_108 {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (ht (f i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [ht_add_le (f a) (∑ i ∈ s, f i)]

private theorem binary_degree_bound.absolute_value_extension_estimate {k B D : ℕ} {p : MvPolynomial (Fin 2) F}
    (hp : binary_degree_bound k B D p) :
    p.totalDegree ≤ D ∧ ∀ m, ht (p.coeff m) ≤ k * ((B : ℝ) + 1) := by
  obtain ⟨ι, _, d, c, hι, hc, hd, rfl⟩ := hp
  refine ⟨totalDegree_finsetSum_le fun i _ => (totalDegree_monomial_le _ _).trans ?_,
    fun m => ?_⟩
  · rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    exact hd i
  · have exh_100 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    rw [coeff_sum]
    simp only [coeff_monomial]
    refine (hei_108 _ _).trans ?_
    calc ∑ i, (ht (if d i = m then c i else 0) + Real.log 2) ≤ ∑ _i : ι, ((B : ℝ) + 1) := by
          refine Finset.sum_le_sum fun i _ => add_le_add ?_ exh_100
          split_ifs
          exacts [hc i, by simp]
      _ ≤ k * ((B : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          gcongr

omit [NumberField F] in
private theorem binary_support_degree_le {P : MvPolynomial (Fin 2) F} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ P.support) : m 0 + m 1 ≤ P.totalDegree := by
  have h := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

omit [NumberField F] in
private theorem card_support_le_of_homogeneous {P : MvPolynomial (Fin 2) F} {g : ℕ} (hP : P.totalDegree ≤ g) :
    P.support.card ≤ (g + 1) ^ 2 := by
  calc P.support.card ≤ (Finset.range (g + 1) ×ˢ Finset.range (g + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => (m 0, m 1)) ?_ ?_
        · intro m hm
          have := binary_support_degree_le (Finset.mem_coe.1 hm)
          simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
          omega
        · intro m _ m' _ h
          simp only [Prod.mk.injEq] at h
          ext i
          fin_cases i
          exacts [h.1, h.2]
    _ = (g + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range, sq]

private theorem bivariate_bound_of_genus_condition {g : ℕ} {P : MvPolynomial (Fin 2) F}
    (hP : genus_condition g P) : binary_degree_bound ((g + 1) ^ 2) g g P :=
  ⟨P.support, inferInstance, fun m => m.1, fun m => P.coeff m.1,
    by simpa using card_support_le_of_homogeneous hP.1, fun _ => hP.2 _,
    fun m => (binary_support_degree_le m.2).trans hP.1,
    by rw [Finset.sum_coe_sort P.support fun m => monomial m (P.coeff m)]; exact P.as_sum⟩

omit [NumberField F] in
private theorem bind_bivariate_eq_sum_support (P : MvPolynomial (Fin 2) F) (Q : Fin 2 → MvPolynomial (Fin 2) F) :
    bind₁ Q P = ∑ m ∈ P.support, C (P.coeff m) * (Q 0 ^ m 0 * Q 1 ^ m 1) := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [bind₁_monomial, Finset.prod_subset (Finset.subset_univ _), Fin.prod_univ_two]
  intro i _ hi
  rw [Finsupp.notMem_support_iff.1 hi, pow_zero]

theorem number_field_polynomial_assertion : number_field_orbit_condition := by
  intro G G' hG g F _ _ P Q hP hQ
  have h_loc_5629 : ∀ m ∈ P.support, binary_degree_bound (((g + 1) ^ 2) ^ g * ((g + 1) ^ 2) ^ g)
      (g + (g * g + g * g)) (g * g + g * g) (C (P.coeff m) * (Q 0 ^ m 0 * Q 1 ^ m 1)) := by
    intro m hm
    have exists_weighted_homogeneous_monic_relation := (binary_support_degree_le hm).trans hP.1
    have ten_101 (i : Fin 2) (hi : m i ≤ g) :
        binary_degree_bound (((g + 1) ^ 2) ^ g) (g * g) (g * g) (Q i ^ m i) :=
      ((bivariate_bound_of_genus_condition (hQ i)).pow (m i)).mono
        (Nat.pow_le_pow_right (by positivity) hi) (Nat.mul_le_mul_right _ hi)
        (Nat.mul_le_mul_right _ hi)
    exact ((bounded_constant_polynomial (hP.2 m)).mul ((ten_101 0 (by omega)).mul (ten_101 1 (by omega)))).mono
      (one_mul _).le le_rfl (zero_add _).le
  have hsum := ((bivariate_bound_finset_sum _ h_loc_5629).mono
    (Nat.mul_le_mul_right _ (card_support_le_of_homogeneous hP.1)) le_rfl le_rfl).absolute_value_extension_estimate
  rw [← bind_bivariate_eq_sum_support] at hsum
  have h := hG.1
  have c1 : 1 ≤ G^[2] g := le_trans (by norm_num) (h.thousand_le_majorant g)
  have c2 : 2 ≤ G^[2] g := le_trans (by norm_num) (h.thousand_le_majorant g)
  have hg : g ≤ G^[2] g := h.le_iterate_of_growth 2 g
  have hK : (g + 1) ^ 2 ≤ G^[4] g := h.pow_le_span_bounded_monomials (h.lev_100 hg c1) (h.up c2 (by norm_num))
  have h_le_2524 : ((g + 1) ^ 2) ^ g ≤ G^[5] g := h.pow_le_span_bounded_monomials hK (h.up hg (by norm_num))
  have hA : (g + 1) ^ 2 * (((g + 1) ^ 2) ^ g * ((g + 1) ^ 2) ^ g) ≤ G^[7] g :=
    h.mat_101 (h.up hK (by norm_num)) (h.mat_101 h_le_2524 h_le_2524)
  have hgg : g * g + g * g ≤ G^[4] g := h.lev_100 (h.mat_101 hg hg) (h.mat_101 hg hg)
  have hB : g + (g * g + g * g) + 1 ≤ G^[6] g :=
    h.lev_100 (h.lev_100 (h.up hg (by norm_num)) hgg) (h.up c1 (by norm_num))
  have hX := hG.le (h.mat_101 hA (h.up hB (by norm_num))) (by norm_num : 8 ≤ 99)
  have h_ne_zero_1198 : 0 < (g + 1) ^ 2 * (((g + 1) ^ 2) ^ g * ((g + 1) ^ 2) ^ g) := by positivity
  refine ⟨hsum.1.trans (le_trans ?_ hX), fun m => (hsum.2 m).trans ?_⟩
  · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ h_ne_zero_1198)
  · exact_mod_cast hX

end Corollaries_1.NumberFieldPolynomials_4
