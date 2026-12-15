module
public import P.FiniteIndexData_M81242

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial w_arith.V.EffectiveForm_1
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height)

namespace integral_absolute_value_bound_1

section Norm
variable {σ τ : Type}

theorem coefficient_height_eq_sum_of_support_subset (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    coefficient_height P = ∑ m ∈ s, (P.coeff m).natAbs := by
  unfold coefficient_height
  refine Finset.sum_subset h fun m _ hm => ?_
  simp [notMem_support_iff.mp hm]

theorem coefficient_height_add_le (P Q : MvPolynomial σ ℤ) : coefficient_height (P + Q) ≤ coefficient_height P + coefficient_height Q := by
  classical
  rw [coefficient_height_eq_sum_of_support_subset (P + Q) (P.support ∪ Q.support) support_add,
    coefficient_height_eq_sum_of_support_subset P (P.support ∪ Q.support) Finset.subset_union_left,
    coefficient_height_eq_sum_of_support_subset Q (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem coefficient_height_sum_le_2 {κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    coefficient_height (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coefficient_height (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coefficient_height]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coefficient_height_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem coefficient_height_monomial_le (m : σ →₀ ℕ) (c : ℤ) : coefficient_height (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, coefficient_height]
  · simp [coefficient_height, support_monomial, hc]

theorem coefficient_height_mul_le (P Q : MvPolynomial σ ℤ) : coefficient_height (P * Q) ≤ coefficient_height P * coefficient_height Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (coefficient_height_sum_le_2 _ _).trans ?_
  unfold coefficient_height
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun m _ => (coefficient_height_sum_le_2 _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [monomial_mul_monomial, coefficient_height_monomial_le, Int.natAbs_mul]

theorem coefficient_height_prod_le {κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    coefficient_height (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coefficient_height (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← C_1, ← monomial_zero', coefficient_height_monomial_le]
    rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (coefficient_height_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem coefficient_height_pow_le (P : MvPolynomial σ ℤ) (n : ℕ) : coefficient_height (P ^ n) ≤ coefficient_height P ^ n := by
  simpa using coefficient_height_prod_le (Finset.range n) fun _ => P

theorem degree_and_height_specialization_le {π : Type} (q : π → ℤ) {B d : ℕ} (hB : 1 ≤ B) (hq : ∀ k, (q k).natAbs ≤ B)
    (P : MvPolynomial (π ⊕ τ) ℤ) (hP : P.totalDegree ≤ d) :
    (aeval (Sum.elim (fun k => C (q k)) X) P).totalDegree ≤ d ∧
      coefficient_height (aeval (Sum.elim (fun k => C (q k)) X) P) ≤ coefficient_height P * B ^ d := by
  classical
  set f : π ⊕ τ → MvPolynomial τ ℤ := Sum.elim (fun k => C (q k)) X with hf
  have h_loc_13924 : ∀ v, (f v).totalDegree ≤ 1 := by
    rintro (k | t)
    · show (C (q k)).totalDegree ≤ 1
      rw [totalDegree_C]
      exact Nat.zero_le 1
    · show (X t : MvPolynomial τ ℤ).totalDegree ≤ 1
      rw [totalDegree_X]
  have h_le_7783 : ∀ v, coefficient_height (f v) ≤ B := by
    rintro (k | t)
    · show coefficient_height (C (q k)) ≤ B
      rw [← monomial_zero', coefficient_height_monomial_le]
      exact hq k
    · show coefficient_height (X t : MvPolynomial τ ℤ) ≤ B
      rw [X, coefficient_height_monomial_le]
      exact hB
  have h_loc_5629 : ∀ m ∈ P.support, (aeval f (monomial m (P.coeff m))).totalDegree ≤ d ∧
      coefficient_height (aeval f (monomial m (P.coeff m))) ≤ (P.coeff m).natAbs * B ^ d := by
    intro m hm
    have exists_weighted_homogeneous_monic_relation : ∑ v ∈ m.support, m v ≤ d := (le_totalDegree hm).trans hP
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun v _ => ?_).trans exists_weighted_homogeneous_monic_relation)
      refine (totalDegree_pow _ _).trans ?_
      simpa using Nat.mul_le_mul_left (m v) (h_loc_13924 v)
    · refine (coefficient_height_mul_le _ _).trans ?_
      rw [← monomial_zero', coefficient_height_monomial_le]
      refine Nat.mul_le_mul_left _ ?_
      refine (coefficient_height_prod_le _ _).trans ?_
      calc ∏ v ∈ m.support, coefficient_height (f v ^ m v) ≤ ∏ v ∈ m.support, B ^ m v :=
            Finset.prod_le_prod fun v _ => (coefficient_height_pow_le _ _).trans (Nat.pow_le_pow_left (h_le_7783 v) _)
        _ = B ^ ∑ v ∈ m.support, m v := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ B ^ d := Nat.pow_le_pow_right hB exists_weighted_homogeneous_monic_relation
  have hsum : aeval f P = ∑ m ∈ P.support, aeval f (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    exact map_sum _ _ _
  rw [hsum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => (h_loc_5629 m hm).1)
  · refine (coefficient_height_sum_le_2 _ _).trans ?_
    rw [coefficient_height, Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm => (h_loc_5629 m hm).2

end Norm

section DifferentialCoordinateSystem
variable {κ ι : Type} (φ : κ → MvPolynomial ι ℤ)

abbrev polynomial_support_sigma := Σ o : κ, (φ o).support

def tangent_finrank_eq_trdeg_of_adjoin_eq_top (o : κ) : MvPolynomial (polynomial_support_sigma φ ⊕ ι) ℤ :=
  ∑ m ∈ (φ o).support.attach, X (Sum.inl ⟨o, m⟩) * rename Sum.inr (monomial (m : ι →₀ ℕ) 1)

def exists_sum_mul_of_mem_gen (k : polynomial_support_sigma φ) : ℤ := (φ k.1).coeff k.2

theorem subst_tangent_eq_map (o : κ) :
    subst (fun k => (exists_sum_mul_of_mem_gen φ k : ℚ)) (tangent_finrank_eq_trdeg_of_adjoin_eq_top φ o) = map (Int.castRingHom ℚ) (φ o) := by
  conv_rhs => rw [as_sum (φ o), map_sum, ← Finset.sum_attach (φ o).support]
  rw [tangent_finrank_eq_trdeg_of_adjoin_eq_top, subst, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, Sum.elim_inl, aeval_monomial, map_monomial,
    monomial_eq (s := (m : ι →₀ ℕ))]
  simp [exists_sum_mul_of_mem_gen, Finsupp.prod]

theorem coefficient_product_eq_indicator_mul (k : polynomial_support_sigma φ) (m : ι →₀ ℕ) :
    (X (Sum.inl k) * rename Sum.inr (monomial m 1) : MvPolynomial (polynomial_support_sigma φ ⊕ ι) ℤ) =
      monomial (Finsupp.single (Sum.inl k) 1 + m.mapDomain Sum.inr) 1 := by
  rw [rename_monomial, X, monomial_mul_monomial, one_mul]

theorem coefficient_height_sum_monomials_le_card {α σ : Type} (t : Finset α) (e : α → σ →₀ ℕ) :
    coefficient_height (∑ j ∈ t, monomial (e j) (1 : ℤ)) ≤ t.card := by
  refine (coefficient_height_sum_le_2 _ _).trans ?_
  simp [coefficient_height_monomial_le]

theorem card_support_le_of_homogeneous [Fintype ι] {D : ℕ} (P : MvPolynomial ι ℤ) (h : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ m ∈ P.support, ∀ v, m v < D + 1 := by
    intro m hm v
    have h1 := le_totalDegree hm
    have h2 : m v ≤ m.sum fun _ e => e := by
      show m v ≤ ∑ v ∈ m.support, m v
      by_cases wed_100 : v ∈ m.support
      · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) wed_100
      · simp [Finsupp.notMem_support_iff.mp wed_100]
    omega
  calc P.support.card = Fintype.card P.support := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (ι → Fin (D + 1)) := Fintype.card_le_of_injective
        (fun m v => ⟨(m : ι →₀ ℕ) v, key m m.2 v⟩) (by
          intro m m' h
          apply Subtype.ext
          ext v
          simpa using congrArg Fin.val (congrFun h v))
    _ = (D + 1) ^ Fintype.card ι := by simp

theorem tangent_polynomial_degree_and_height_le (o : κ) {D : ℕ} (hD : (φ o).totalDegree ≤ D) :
    (tangent_finrank_eq_trdeg_of_adjoin_eq_top φ o).totalDegree ≤ D + 1 ∧ coefficient_height (tangent_finrank_eq_trdeg_of_adjoin_eq_top φ o) ≤ (φ o).support.card := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ?_) 1
    rw [totalDegree_monomial _ one_ne_zero]
    exact (le_totalDegree m.2).trans hD
  · have h : tangent_finrank_eq_trdeg_of_adjoin_eq_top φ o = ∑ m ∈ (φ o).support.attach,
        monomial (Finsupp.single (Sum.inl ⟨o, m⟩) 1 + (m : ι →₀ ℕ).mapDomain Sum.inr) (1 : ℤ) :=
      Finset.sum_congr rfl fun m _ => coefficient_product_eq_indicator_mul φ _ _
    rw [h]
    exact (coefficient_height_sum_monomials_le_card _ _).trans (Finset.card_attach).le

theorem sum_abs_tangent_coeff_le [Fintype ι] (a D : ℕ) (hι : Fintype.card ι ≤ 2 ^ (a + 2)) (o : κ)
    (hD : (φ o).totalDegree ≤ D) : Bounded_1 ((D + 1) * 2 ^ (a + 2)) (tangent_finrank_eq_trdeg_of_adjoin_eq_top φ o) := by
  obtain ⟨h1, h2⟩ := tangent_polynomial_degree_and_height_le φ o hD
  have hpos : 1 ≤ 2 ^ (a + 2) := Nat.one_le_two_pow
  refine ⟨h1.trans (Nat.le_mul_of_pos_right _ hpos), ?_⟩
  change coefficient_height (tangent_finrank_eq_trdeg_of_adjoin_eq_top φ o) ≤ _
  calc coefficient_height (tangent_finrank_eq_trdeg_of_adjoin_eq_top φ o) ≤ (D + 1) ^ Fintype.card ι := h2.trans (card_support_le_of_homogeneous _ hD)
    _ ≤ (D + 1) ^ 2 ^ (a + 2) := Nat.pow_le_pow_right (Nat.succ_pos D) hι
    _ ≤ (2 ^ (D + 1)) ^ 2 ^ (a + 2) := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    _ = 2 ^ ((D + 1) * 2 ^ (a + 2)) := (pow_mul _ _ _).symm

theorem map_aeval_int {π τ : Type} (q : π → ℤ) (P : MvPolynomial (π ⊕ τ) ℤ) :
    map (Int.castRingHom ℚ) (aeval (Sum.elim (fun k => C (q k)) X) P) = subst (fun k => (q k : ℚ)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [subst]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, subst, subst, subst, map_add]
  | mul_X P n hP =>
    rw [map_mul, map_mul, hP]
    simp only [subst, map_mul, aeval_X]
    cases n <;> simp

end DifferentialCoordinateSystem

section Growth

theorem self_le_tower (n : ℕ) : n ≤ 2 ^ 2 ^ n :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le)

theorem tower_monotone {p q : ℕ} (h : p ≤ q) : 2 ^ 2 ^ p ≤ 2 ^ 2 ^ q :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

theorem double_exp_succ (p : ℕ) : 2 ^ 2 ^ (p + 1) = 2 ^ 2 ^ p * 2 ^ 2 ^ p := by
  rw [pow_succ, pow_mul, sq]

theorem add_le_double_exp_succ {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x + y ≤ 2 ^ 2 ^ (p + 1) := by
  rw [double_exp_succ]
  have : 2 ≤ 2 ^ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ p := Nat.pow_le_pow_right two_pos Nat.one_le_two_pow
  nlinarith

theorem tower_mul {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x * y ≤ 2 ^ 2 ^ (p + 1) := by
  rw [double_exp_succ]
  exact Nat.mul_le_mul hx hy

theorem pow_le_double_exponential {x e p q : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (he : e ≤ 2 ^ q) : x ^ e ≤ 2 ^ 2 ^ (p + q) := by
  calc x ^ e ≤ (2 ^ 2 ^ p) ^ e := Nat.pow_le_pow_left hx e
    _ ≤ (2 ^ 2 ^ p) ^ 2 ^ q := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (p + q) := by rw [← pow_mul, ← pow_add]

theorem finrank_span_aeval_le (h_le_3110 : CoprimeSumHypotheses.siegel_generator_iteration_bounds) (a L : ℕ) :
    (size L + 1) * (CoprimeSumHypotheses.power_growth_bound (2 ^ (a + 1)))^[81] ((size L + 1) * 2 ^ (a + 2)) ≤ size (L + 900 * (a + 1)) := by
  have hD : size L + 1 ≤ 2 ^ 2 ^ (L + 1) := add_le_double_exp_succ le_rfl Nat.one_le_two_pow
  have hD' : size L + 1 ≤ 2 ^ 2 ^ (L + a + 2) := hD.trans (tower_monotone (by omega))
  have hA : 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + a + 2) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (tower_monotone (by omega))
  have hg : (size L + 1) * 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + a + 3) := tower_mul hD' hA
  have ha : 2 ^ (a + 1) ≤ 2 ^ 2 ^ (L + a + 3) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (tower_monotone (by omega))
  have hsum : 2 ^ (a + 1) + (size L + 1) * 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + a + 4) := add_le_double_exp_succ ha hg
  have htwo : 2 ≤ 2 ^ 2 ^ (L + a + 4) := (self_le_tower 2).trans (tower_monotone (by omega))
  have hbase : 2 ^ (a + 1) + (size L + 1) * 2 ^ (a + 2) + 2 ≤ 2 ^ 2 ^ (L + a + 5) := add_le_double_exp_succ hsum htwo
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (2 ^ (a + 1) + 11) ^ (2 * 81) ≤ 2 ^ ((a + 5) * 162) := by
    rw [pow_mul (2 : ℕ) (a + 5) 162]
    refine Nat.pow_le_pow_left ?_ _
    have : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
    have h : 2 ^ (a + 5) = 16 * 2 ^ (a + 1) := by rw [show a + 5 = (a + 1) + 4 by omega, pow_add]; ring
    omega
  have exists_strip_exp_power := ((h_le_3110 _).2.1 81 ((size L + 1) * 2 ^ (a + 2))).trans (pow_le_double_exponential hbase parabolic_lie_automorphism_exp_of_nilpotent_ad)
  have h_loc_10948 : size L + 1 ≤ 2 ^ 2 ^ (L + a + 5 + (a + 5) * 162) := hD.trans (tower_monotone (by omega))
  exact (tower_mul h_loc_10948 exists_strip_exp_power).trans (tower_monotone (by omega))

end Growth

end integral_absolute_value_bound_1

open integral_absolute_value_bound_1 in
theorem integral_absolute_value_bound_holds : integral_absolute_value_bound_1 := by
  classical
  intro h_le_3110 h_loc_5202 a X L K ι _ _ _ T ρ h x hι h_ne_zero_72 hX hρ hh h_mem_1411
  have hcast : ∀ {σ : Type} (P : MvPolynomial σ ℤ) (y : σ → K), aeval y (map (Int.castRingHom ℚ) P) = aeval y P := by
    intro σ P y
    rw [← algebraMap_int_eq, aeval_map_algebraMap]
  let φ : Option ι → MvPolynomial ι ℤ := fun o => o.elim h ρ
  have exists_weighted_homogeneous_monic_relation : ∀ o, (φ o).totalDegree ≤ size L := by
    rintro (_ | i)
    · exact hh.1
    · exact (hρ i).1
  have hnorm : ∀ o, coefficient_height (φ o) ≤ X ^ size L := by
    rintro (_ | i)
    · exact hh.2
    · exact (hρ i).2
  have hb := fun o => sum_abs_tangent_coeff_le φ a (size L) hι o (exists_weighted_homogeneous_monic_relation o)
  have h_loc_19955 : polynomial_coordinate_family_condition T (fun i => subst (fun k => (exists_sum_mul_of_mem_gen φ k : ℚ)) (tangent_finrank_eq_trdeg_of_adjoin_eq_top φ (some i))) x := by
    simp only [subst_tangent_eq_map]
    refine ⟨fun i hi => ?_, fun v wed_100 hrel => h_mem_1411.2 v wed_100 fun i hi => ?_⟩
    · rw [hcast]
      exact h_mem_1411.1 i hi
    · have := hrel i hi
      simpa [φ, pderiv_map, hcast] using this
  have hcard : Fintype.card ι ≤ 2 * 2 ^ (a + 1) := by
    rw [← pow_succ']
    exact hι
  obtain ⟨P, hPb, hP0, hPz⟩ := h_loc_5202 (2 ^ (a + 1)) ((size L + 1) * 2 ^ (a + 2)) ℚ K (polynomial_support_sigma φ) ι
    (fun k => (exists_sum_mul_of_mem_gen φ k : ℚ)) T (fun i => tangent_finrank_eq_trdeg_of_adjoin_eq_top φ (some i)) (tangent_finrank_eq_trdeg_of_adjoin_eq_top φ none) x hcard (fun i => hb (some i))
    (hb none) h_loc_19955
  set N := (CoprimeSumHypotheses.power_growth_bound (2 ^ (a + 1)))^[81] ((size L + 1) * 2 ^ (a + 2)) with hN
  have is_unit_of_matrix_base_change := map_aeval_int (exists_sum_mul_of_mem_gen φ) P
  have hB : ∀ k, (exists_sum_mul_of_mem_gen φ k).natAbs ≤ X ^ size L := fun k =>
    (Finset.single_le_sum (f := fun m => ((φ k.1).coeff m).natAbs) (fun _ _ => Nat.zero_le _) k.2.2).trans
      (hnorm k.1)
  have hX1 : 1 ≤ X ^ size L := Nat.one_le_pow _ _ (by omega)
  obtain ⟨h_loc_7783, h_loc_10099⟩ := degree_and_height_specialization_le (exists_sum_mul_of_mem_gen φ) hX1 hB P hPb.1
  have h_loc_18681 := finrank_span_aeval_le h_le_3110 a L
  rw [← hN] at h_loc_18681
  refine ⟨aeval (Sum.elim (fun k => C (exists_sum_mul_of_mem_gen φ k)) MvPolynomial.X) P, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h_ne_zero_368
    apply hP0
    rw [← is_unit_of_matrix_base_change, h_ne_zero_368, map_zero]
  · exact h_loc_7783.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans h_loc_18681)
  · calc _ ≤ coefficient_height P * (X ^ size L) ^ N := h_loc_10099
      _ ≤ 2 ^ N * (X ^ size L) ^ N := Nat.mul_le_mul_right _ hPb.2
      _ ≤ X ^ N * (X ^ size L) ^ N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hX _)
      _ = X ^ ((size L + 1) * N) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ X ^ size (L + 900 * (a + 1)) := Nat.pow_le_pow_right (by omega) h_loc_18681
  · have hh' : aeval x (subst (fun k => (exists_sum_mul_of_mem_gen φ k : ℚ)) (tangent_finrank_eq_trdeg_of_adjoin_eq_top φ none)) = aeval x h := by
      rw [subst_tangent_eq_map]
      exact hcast _ _
    rw [hh', ← is_unit_of_matrix_base_change, hcast] at hPz
    exact hPz

end w_arith.V.number_field_polynomial_2
