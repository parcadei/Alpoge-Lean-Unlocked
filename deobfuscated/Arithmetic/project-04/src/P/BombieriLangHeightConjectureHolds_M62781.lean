module
public import P.Bounded_M91216

@[expose] public section

noncomputable section

namespace IntegralPolynomials.EffectiveForm_1

open MvPolynomial Finset

variable {σ τ : Type}

private def iterated_polynomial_size (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem bounded_iff_degree_and_size {g : ℕ} {P : MvPolynomial σ ℤ} :
    Bounded_1 g P ↔ P.totalDegree ≤ g ∧ iterated_polynomial_size P ≤ 2 ^ g := Iff.rfl

private theorem polynomial_size_eq_sum_of_support_subset_2 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : iterated_polynomial_size P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem nested_polynomial_size_add_le (P Q : MvPolynomial σ ℤ) :
    iterated_polynomial_size (P + Q) ≤ iterated_polynomial_size P + iterated_polynomial_size Q := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset_2 (support_add (p := P) (q := Q)),
    polynomial_size_eq_sum_of_support_subset_2 (Finset.subset_union_left (s₂ := Q.support)),
    polynomial_size_eq_sum_of_support_subset_2 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem polynomial_size_neg_1 (P : MvPolynomial σ ℤ) : iterated_polynomial_size (-P) = iterated_polynomial_size P := by
  simp [iterated_polynomial_size, support_neg, Int.natAbs_neg]

private theorem polynomial_size_monomial_le (m : σ →₀ ℕ) (c : ℤ) :
    iterated_polynomial_size (monomial m c) = c.natAbs := by
  classical
  unfold iterated_polynomial_size
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem polynomial_size_one_1 : iterated_polynomial_size (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, polynomial_size_monomial_le]; rfl

private theorem polynomial_size_sum_le_1 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    iterated_polynomial_size (∑ j ∈ s, f j) ≤ ∑ j ∈ s, iterated_polynomial_size (f j) := by
  classical
  refine Finset.induction_on s (by simp [iterated_polynomial_size]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (nested_polynomial_size_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem nested_polynomial_size_mul_le (P Q : MvPolynomial σ ℤ) :
    iterated_polynomial_size (P * Q) ≤ iterated_polynomial_size P * iterated_polynomial_size Q := by
  calc iterated_polynomial_size (P * Q)
      = iterated_polynomial_size (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
        conv_lhs => rw [P.as_sum, Q.as_sum]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, iterated_polynomial_size (∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := polynomial_size_sum_le_1 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (polynomial_size_sum_le_1 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => polynomial_size_monomial_le _ _))
    _ = iterated_polynomial_size P * iterated_polynomial_size Q := by
        unfold iterated_polynomial_size
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

private theorem polynomial_size_pow_le (P : MvPolynomial σ ℤ) (k : ℕ) :
    iterated_polynomial_size (P ^ k) ≤ iterated_polynomial_size P ^ k := by
  induction k with
  | zero => simp [polynomial_size_one_1]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (nested_polynomial_size_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem polynomial_size_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    iterated_polynomial_size (∏ j ∈ s, f j) ≤ ∏ j ∈ s, iterated_polynomial_size (f j) := by
  classical
  refine Finset.induction_on s (by simp [polynomial_size_one_1]) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (nested_polynomial_size_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem polynomial_size_le_of_coeff_embedding {P : MvPolynomial τ ℤ} {R : MvPolynomial σ ℤ}
    {e : (τ →₀ ℕ) → σ →₀ ℕ} (he : Function.Injective e) (h : ∀ d, P.coeff d = R.coeff (e d)) :
    iterated_polynomial_size P ≤ iterated_polynomial_size R := by
  classical
  calc iterated_polynomial_size P = ∑ m ∈ P.support.image e, (R.coeff m).natAbs := by
        rw [Finset.sum_image fun a _ b _ hab => he hab]
        exact Finset.sum_congr rfl fun d _ => by rw [h]
    _ ≤ iterated_polynomial_size R := Finset.sum_le_sum_of_subset fun m hm => by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
        rw [mem_support_iff, ← h]
        exact mem_support_iff.mp hd

private theorem exponent_sum_mono {f g : σ →₀ ℕ} (h : f ≤ g) :
    (f.sum fun _ e => e) ≤ g.sum fun _ e => e := by
  have hg : g = f + (g - f) := (add_tsub_cancel_of_le h).symm
  conv_rhs => rw [hg]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_right _ _

private theorem coeff_le_degree_of_nonneg (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  have h := exponent_sum_mono (Finsupp.single_le_iff.mpr (le_refl (m i)))
  rwa [Finsupp.sum_single_index rfl] at h

private theorem total_degree_monomial_le (m : σ →₀ ℕ) (c : ℤ) :
    (monomial m c).totalDegree ≤ m.sum fun _ e => e := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [totalDegree_monomial _ hc]

private theorem sum_degree_and_size_bound {ι : Type} {g : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, Bounded_1 g (f i)) :
    (∑ i ∈ s, f i).totalDegree ≤ g ∧ iterated_polynomial_size (∑ i ∈ s, f i) ≤ s.card * 2 ^ g := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (hf i hi).1), ?_⟩
  refine (polynomial_size_sum_le_1 _ _).trans ?_
  rw [← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).2

private theorem aeval_monomial_degree_and_size_bound {b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, Bounded_1 b (Q i)) (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      iterated_polynomial_size (aeval Q (monomial m c)) ≤ c.natAbs * 2 ^ (b * m.sum fun _ e => e) := by
  rw [aeval_monomial, algebraMap_eq]
  have height_bound_prod : m.prod (fun i k => Q i ^ k) = ∏ i ∈ m.support, Q i ^ m i := rfl
  have exists_weighted_homogeneous_monic_relation : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [height_bound_prod, exists_weighted_homogeneous_monic_relation]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finset.mul_sum]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    rw [mul_comm b]
    exact Nat.mul_le_mul_left _ (hQ i).1
  · refine (nested_polynomial_size_mul_le _ _).trans ?_
    rw [C_apply, polynomial_size_monomial_le]
    refine Nat.mul_le_mul_left _ ((polynomial_size_prod_le _ _).trans ?_)
    calc ∏ i ∈ m.support, iterated_polynomial_size (Q i ^ m i) ≤ ∏ i ∈ m.support, (2 ^ b) ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (polynomial_size_pow_le _ _).trans (Nat.pow_le_pow_left (hQ i).2 _))
      _ = 2 ^ (b * ∑ i ∈ m.support, m i) := by
          simp_rw [← pow_mul]
          rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

private theorem sum_alg_equiv_monomial (m : σ ⊕ τ →₀ ℕ) (c : ℤ) :
    sumAlgEquiv ℤ σ τ (monomial m c) =
      monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn)
        (monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) c) := by
  simp only [sumAlgEquiv, AlgEquiv.trans_apply, ← single_eq_monomial]
  rw [AddMonoidAlgebra.domCongr_single, AddMonoidAlgebra.curryAlgEquiv_single]
  rfl

private theorem coeff_coeff_sum_alg_equiv (R : MvPolynomial (σ ⊕ τ) ℤ) (a : σ →₀ ℕ)
    (b : τ →₀ ℕ) : ((sumAlgEquiv ℤ σ τ R).coeff a).coeff b = R.coeff (a.sumElim b) := by
  classical
  induction R using MvPolynomial.induction_on' with
  | monomial m c =>
    have key : m = a.sumElim b ↔ m.comapDomain Sum.inl Sum.inl_injective.injOn = a ∧
        m.comapDomain Sum.inr Sum.inr_injective.injOn = b := by
      constructor
      · rintro rfl
        constructor <;> ext <;> simp
      · rintro ⟨rfl, rfl⟩
        ext (i | i) <;> simp
    rw [sum_alg_equiv_monomial, coeff_monomial]
    by_cases h1 : m.comapDomain Sum.inl Sum.inl_injective.injOn = a <;>
      by_cases h2 : m.comapDomain Sum.inr Sum.inr_injective.injOn = b <;>
      simp [key, h1, h2, coeff_monomial]
  | add p q hp hq => simp [hp, hq]

private theorem option_equiv_left_rename_some_1 (p : MvPolynomial σ ℤ) :
    optionEquivLeft ℤ σ (rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, optionEquivLeft_X_some]

private theorem option_polynomial_expansion (R : MvPolynomial (Option σ) ℤ) {n : ℕ}
    (hn : (optionEquivLeft ℤ σ R).natDegree < n) :
    R = ∑ k ∈ range n, rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k := by
  apply (optionEquivLeft ℤ σ).injective
  simp only [map_sum, map_mul, map_pow, option_equiv_left_rename_some_1, optionEquivLeft_X_none]
  exact Polynomial.as_sum_range_C_mul_X_pow' _ hn

private theorem le_pow_of_le_sq (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le

variable {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem bounded_of_lift (h : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem bounded_prod_var_pow (m : σ →₀ ℕ) (c : ℤ) (hm : (m.sum fun _ e => e) ≤ g)
    (hc : c.natAbs ≤ 2 ^ g) : Bounded_1 g (monomial m c) :=
  bounded_iff_degree_and_size.mpr ⟨(total_degree_monomial_le m c).trans hm, by rwa [polynomial_size_monomial_le]⟩

private theorem bounded_zero_1 : Bounded_1 g (0 : MvPolynomial σ ℤ) := by
  simpa using bounded_prod_var_pow (σ := σ) (g := g) 0 0 (by simp) (by simp)

private theorem degree_coeff_bound_variable (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  bounded_prod_var_pow _ _ (by simp) (by simp)

private theorem bounded_int_const (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded_1 g (C m : MvPolynomial σ ℤ) :=
  bounded_prod_var_pow _ _ (by simp) hm

private theorem bounded_neg (hP : Bounded_1 g P) : Bounded_1 g (-P) := by
  rw [bounded_iff_degree_and_size] at *
  exact ⟨by rw [totalDegree_neg]; exact hP.1, by rw [polynomial_size_neg_1]; exact hP.2⟩

private theorem bounded_add_2 (hP : Bounded_1 g P) (hQ : Bounded_1 g Q) : Bounded_1 (g + 1) (P + Q) := by
  rw [bounded_iff_degree_and_size] at *
  refine ⟨(totalDegree_add _ _).trans (max_le (hP.1.trans g.le_succ) (hQ.1.trans g.le_succ)),
    (nested_polynomial_size_add_le P Q).trans ?_⟩
  rw [pow_succ]
  omega

private theorem mv_polynomial_mul_bounded_add (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) := by
  rw [bounded_iff_degree_and_size] at *
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1), (nested_polynomial_size_mul_le _ _).trans ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul hP.2 hQ.2

private theorem bounded_pow_1 (hP : Bounded_1 g P) (k : ℕ) : Bounded_1 (k * g) (P ^ k) := by
  rw [bounded_iff_degree_and_size] at *
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (polynomial_size_pow_le P k).trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)⟩
  rw [← pow_mul, mul_comm]

private theorem bounded_pderiv_3 (hP : Bounded_1 g P) (i : σ) : Bounded_1 (2 * g) (pderiv i P) := by
  rw [bounded_iff_degree_and_size] at *
  have hsum : pderiv i P =
      ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (total_degree_monomial_le _ _).trans ((exponent_sum_mono tsub_le_self).trans ?_)
    exact (le_totalDegree hm).trans (hP.1.trans (by omega))
  · refine (polynomial_size_sum_le_1 _ _).trans ?_
    calc ∑ m ∈ P.support, iterated_polynomial_size (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * g := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [polynomial_size_monomial_le, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ ((coeff_le_degree_of_nonneg m i).trans ((le_totalDegree hm).trans hP.1))
      _ = iterated_polynomial_size P * g := by rw [iterated_polynomial_size, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hP.2 (le_pow_of_le_sq g)
      _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

private theorem bounded_rename_of_le (f : σ → τ) (hP : Bounded_1 g P) : Bounded_1 g (rename f P) := by
  rw [bounded_iff_degree_and_size] at *
  refine ⟨(totalDegree_rename_le f P).trans hP.1, le_trans ?_ hP.2⟩
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (polynomial_size_sum_le_1 _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, polynomial_size_monomial_le]

private theorem support_card_le_size (P : MvPolynomial σ ℤ) :
    P.support.card ≤ iterated_polynomial_size P := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun m hm => Int.natAbs_pos.mpr (mem_support_iff.mp hm)

private theorem degree_height_aeval_le (hP : Bounded_1 g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, Bounded_1 g' (f i)) : Bounded_1 (g + g * g') (aeval f P) := by
  have hsum : aeval f P = ∑ m ∈ P.support, aeval f (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  have hm : ∀ m ∈ P.support, g' * (m.sum fun _ e => e) ≤ g * g' := fun m hm => by
    rw [mul_comm g]
    exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hP.1)
  rw [bounded_iff_degree_and_size] at *
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hmem => ?_)
    exact ((aeval_monomial_degree_and_size_bound f hf m _).1.trans (hm m hmem)).trans (Nat.le_add_left _ _)
  · refine (polynomial_size_sum_le_1 _ _).trans ?_
    calc ∑ m ∈ P.support, iterated_polynomial_size (aeval f (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ (g * g') :=
          Finset.sum_le_sum fun m hmem => (aeval_monomial_degree_and_size_bound f hf m _).2.trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (hm m hmem)))
      _ = iterated_polynomial_size P * 2 ^ (g * g') := by rw [iterated_polynomial_size, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ (g * g') := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + g * g') := by rw [pow_add]

private theorem bounded_sum_of_card_le_pow_two {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded_1 g (f i)) : Bounded_1 (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨h1, h2⟩ := sum_degree_and_size_bound s f hf
  refine bounded_iff_degree_and_size.mpr ⟨h1.trans (Nat.le_add_right _ _), h2.trans ?_⟩
  rw [pow_add, mul_comm (2 ^ g)]
  exact Nat.mul_le_mul_right _ (le_pow_of_le_sq _)

private theorem bounded_finset_prod {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded_1 g (f i)) : Bounded_1 (s.card * g) (∏ i ∈ s, f i) := by
  refine bounded_iff_degree_and_size.mpr ⟨(totalDegree_finsetProd _ _).trans ?_, (polynomial_size_prod_le _ _).trans ?_⟩
  · rw [← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).1
  · calc ∏ i ∈ s, iterated_polynomial_size (f i) ≤ ∏ _i ∈ s, 2 ^ g :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i hi => (hf i hi).2
      _ = 2 ^ (s.card * g) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

private theorem bounded_det_2 [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, Bounded_1 g (M i j)) : Bounded_1 (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  have h_loc_5629 : ∀ p : Equiv.Perm τ,
      Bounded_1 (Fintype.card τ * g) (Equiv.Perm.sign p • ∏ i, M (p i) i) := by
    intro p
    have height_bound_prod := bounded_finset_prod Finset.univ (fun i => M (p i) i) fun i _ => hM _ _
    rw [Finset.card_univ] at height_bound_prod
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> rw [h]
    · simpa using height_bound_prod
    · rw [Units.neg_smul, one_smul]
      exact bounded_neg height_bound_prod
  rw [Matrix.det_apply]
  obtain ⟨h1, h2⟩ := sum_degree_and_size_bound Finset.univ _ fun p _ => h_loc_5629 p
  refine bounded_iff_degree_and_size.mpr ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)), h2.trans ?_⟩
  rw [Finset.card_univ, Fintype.card_perm]
  set n := Fintype.card τ
  calc n.factorial * 2 ^ (n * g) ≤ 2 ^ (n * n) * 2 ^ (n * g) := by
        refine Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans ?_)
        rw [pow_mul]
        exact Nat.pow_le_pow_left (le_pow_of_le_sq n) n
    _ = 2 ^ (n * (g + n)) := by rw [← pow_add, mul_add, add_comm]

private theorem bounded_sum_equiv_coeff_2 (R : MvPolynomial (σ ⊕ τ) ℤ) (hR : Bounded_1 g R)
    (a : σ →₀ ℕ) : Bounded_1 g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
  rw [bounded_iff_degree_and_size] at *
  refine ⟨Finset.sup_le fun b hb => ?_,
    (polynomial_size_le_of_coeff_embedding (e := a.sumElim) ?_ (coeff_coeff_sum_alg_equiv R a)).trans hR.2⟩
  · have hmem : a.sumElim b ∈ R.support := by
      rw [mem_support_iff, ← coeff_coeff_sum_alg_equiv]
      exact mem_support_iff.mp hb
    refine le_trans ?_ ((le_totalDegree hmem).trans hR.1)
    rw [Finsupp.sum_sumElim]
    exact Nat.le_add_left _ _
  · intro b b' h
    ext i
    simpa using DFunLike.congr_fun h (Sum.inr i)

private theorem height_bound_option_equiv_left_1 (R : MvPolynomial (Option σ) ℤ) (hR : Bounded_1 g R) :
    height_polynomial_bound g (optionEquivLeft ℤ σ R) := by
  rw [bounded_iff_degree_and_size] at hR
  refine ⟨?_, fun k => bounded_iff_degree_and_size.mpr
    ⟨(totalDegree_coeff_optionEquivLeft_le (p := R) (i := k)).trans hR.1,
      (polynomial_size_le_of_coeff_embedding (e := fun d => d.optionElim k) ?_
      fun d => optionEquivLeft_coeff_coeff (p := R) (m := k) (d := d)).trans hR.2⟩⟩
  · rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree R none).trans hR.1
  · intro d d' h
    ext i
    simpa using DFunLike.congr_fun h (some i)

private theorem bounded_of_option_height_bound_1 (R : MvPolynomial (Option σ) ℤ)
    (hq : height_polynomial_bound g (optionEquivLeft ℤ σ R)) : Bounded_1 (2 * g + 1) R := by
  rw [option_polynomial_expansion R (n := g + 1) (Nat.lt_succ_of_le hq.1), bounded_iff_degree_and_size]
  have hX : ∀ k, iterated_polynomial_size (X none ^ k : MvPolynomial (Option σ) ℤ) = 1 := fun k => by
    rw [X_pow_eq_monomial, polynomial_size_monomial_le]
    rfl
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    have := (totalDegree_rename_le some _).trans (hq.2 k).1
    have := Finset.mem_range.mp hk
    omega
  · refine (polynomial_size_sum_le_1 _ _).trans ?_
    calc ∑ k ∈ range (g + 1),
          iterated_polynomial_size (rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k)
        ≤ ∑ _k ∈ range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => by
          refine (nested_polynomial_size_mul_le _ _).trans ?_
          rw [hX, mul_one]
          exact (bounded_iff_degree_and_size.mp (bounded_rename_of_le some (hq.2 k))).2
      _ = (g + 1) * 2 ^ g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ (le_pow_of_le_sq _)
      _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; ring_nf

theorem bombieri_lang_height_conjecture_holds_1 : bombieri_lang_height_conjecture_1 := by
  intro σ τ g g' P Q
  refine ⟨bounded_of_lift, bounded_zero_1, degree_coeff_bound_variable, bounded_int_const, bounded_neg, bounded_add_2, mv_polynomial_mul_bounded_add,
    bounded_pow_1, bounded_pderiv_3, fun hP f => bounded_rename_of_le f hP,
    fun hP => (support_card_le_size P).trans (bounded_iff_degree_and_size.mp hP).2, degree_height_aeval_le,
    fun s f hf => ⟨bounded_sum_of_card_le_pow_two s f hf, bounded_finset_prod s f hf⟩, fun M hM => bounded_det_2 M hM,
    bounded_sum_equiv_coeff_2, height_bound_option_equiv_left_1, bounded_of_option_height_bound_1⟩

end IntegralPolynomials.EffectiveForm_1
