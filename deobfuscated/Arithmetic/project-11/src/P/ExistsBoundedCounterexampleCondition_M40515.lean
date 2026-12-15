import P.InvariantSiegelFamily_M34407

namespace ExplicitBounds_1.ArithmeticPolynomials

open MvPolynomial w_arith.V.EffectiveForm_1

variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private def iterated_polynomial_size (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem polynomial_size_eq_sum_of_support_subset_2 {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    iterated_polynomial_size P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.mp hm, Int.natAbs_zero]

private theorem nested_polynomial_size_add_le (P Q : MvPolynomial σ ℤ) :
    iterated_polynomial_size (P + Q) ≤ iterated_polynomial_size P + iterated_polynomial_size Q := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset_2 support_add,
    polynomial_size_eq_sum_of_support_subset_2 (Finset.subset_union_left (s₂ := Q.support)),
    polynomial_size_eq_sum_of_support_subset_2 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem polynomial_size_neg_1 (P : MvPolynomial σ ℤ) : iterated_polynomial_size (-P) = iterated_polynomial_size P := by
  simp [iterated_polynomial_size]

private theorem polynomial_size_monomial_le (m : σ →₀ ℕ) (c : ℤ) :
    iterated_polynomial_size (monomial m c) = c.natAbs := by
  classical
  rw [iterated_polynomial_size, support_monomial]
  split_ifs with h <;> simp [h]

private theorem polynomial_size_one_1 : iterated_polynomial_size (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, polynomial_size_monomial_le, Int.natAbs_one]

private theorem polynomial_size_sum_le_1 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    iterated_polynomial_size (∑ j ∈ s, f j) ≤ ∑ j ∈ s, iterated_polynomial_size (f j) :=
  Finset.le_sum_of_subadditive iterated_polynomial_size (by simp [iterated_polynomial_size]) nested_polynomial_size_add_le s f

private theorem nested_polynomial_size_mul_le (P Q : MvPolynomial σ ℤ) :
    iterated_polynomial_size (P * Q) ≤ iterated_polynomial_size P * iterated_polynomial_size Q := by
  calc iterated_polynomial_size (P * Q)
      = iterated_polynomial_size (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        (polynomial_size_sum_le_1 _ _).trans <| Finset.sum_le_sum fun a _ =>
          (polynomial_size_sum_le_1 _ _).trans_eq (Finset.sum_congr rfl fun b _ => polynomial_size_monomial_le _ _)
    _ = iterated_polynomial_size P * iterated_polynomial_size Q := by
        simp only [iterated_polynomial_size, Int.natAbs_mul, Finset.sum_mul_sum]

private theorem polynomial_size_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    iterated_polynomial_size (∏ j ∈ s, f j) ≤ ∏ j ∈ s, iterated_polynomial_size (f j) :=
  Finset.le_prod_of_submultiplicative iterated_polynomial_size polynomial_size_one_1.le nested_polynomial_size_mul_le s f

private theorem polynomial_size_pow_le (P : MvPolynomial σ ℤ) (k : ℕ) :
    iterated_polynomial_size (P ^ k) ≤ iterated_polynomial_size P ^ k := by
  simpa using polynomial_size_prod_le (Finset.range k) fun _ => P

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

private theorem support_card_le_size (P : MvPolynomial σ ℤ) :
    P.support.card ≤ iterated_polynomial_size P := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun m hm => Int.natAbs_pos.mpr (mem_support_iff.mp hm)

private theorem map_monomial_abs_bound {b : ℕ} (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, Bounded_1 b (f i)) (m : σ →₀ ℕ) (c : ℤ) :
    (aeval f (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      iterated_polynomial_size (aeval f (monomial m c)) ≤ c.natAbs * 2 ^ (b * m.sum fun _ e => e) := by
  have exists_weighted_homogeneous_monic_relation : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod, exists_weighted_homogeneous_monic_relation, Finset.mul_sum]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (totalDegree_pow _ _).trans (by rw [mul_comm b]; exact Nat.mul_le_mul_left _ (hf i).1)
  · refine (nested_polynomial_size_mul_le _ _).trans ?_
    rw [C_apply, polynomial_size_monomial_le, ← Finset.prod_pow_eq_pow_sum]
    refine Nat.mul_le_mul_left _ ((polynomial_size_prod_le _ _).trans ?_)
    refine Finset.prod_le_prod fun i _ => (polynomial_size_pow_le _ _).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (hf i).2 _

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
    R = ∑ k ∈ Finset.range n, rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k := by
  apply (optionEquivLeft ℤ σ).injective
  simp only [map_sum, map_mul, map_pow, option_equiv_left_rename_some_1, optionEquivLeft_X_none]
  exact Polynomial.as_sum_range_C_mul_X_pow' _ hn

theorem _root_.w_arith.V.EffectiveForm_1.Bounded_1.mono (hP : Bounded_1 g P) (h : g ≤ g') : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem _root_.w_arith.V.EffectiveForm_1.Bounded_1.graded_witt_substitution_bound (m : σ →₀ ℕ) (c : ℤ) (hm : (m.sum fun _ e => e) ≤ g)
    (hc : c.natAbs ≤ 2 ^ g) : Bounded_1 g (MvPolynomial.monomial m c) :=
  ⟨(totalDegree_monomial_le m c).trans hm, (polynomial_size_monomial_le m c).trans_le hc⟩

theorem _root_.w_arith.V.EffectiveForm_1.Bounded_1.exists_bounded_local_ideal_expansion (g : ℕ) : Bounded_1 g (0 : MvPolynomial σ ℤ) := by
  simp [Bounded_1]

theorem _root_.w_arith.V.EffectiveForm_1.Bounded_1.tendsto_of_flat_valuation_transfer (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, polynomial_size_one_1.trans_le Nat.one_le_two_pow⟩

theorem _root_.w_arith.V.EffectiveForm_1.Bounded_1.X (i : σ) : Bounded_1 1 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  Bounded_1.graded_witt_substitution_bound _ _ (by simp) (by simp)

theorem _root_.w_arith.V.EffectiveForm_1.Bounded_1.C {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) :
    Bounded_1 g (MvPolynomial.C m : MvPolynomial σ ℤ) :=
  Bounded_1.graded_witt_substitution_bound _ _ (by simp) hm

theorem _root_.w_arith.V.EffectiveForm_1.Bounded_1.exi_106 (hP : Bounded_1 g P) : Bounded_1 g (-P) :=
  ⟨(totalDegree_neg P).trans_le hP.1, (polynomial_size_neg_1 P).trans_le hP.2⟩

theorem _root_.w_arith.V.EffectiveForm_1.Bounded_1.add (hP : Bounded_1 g P) (hQ : Bounded_1 g Q) :
    Bounded_1 (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add _ _).trans (max_le (hP.1.trans g.le_succ) (hQ.1.trans g.le_succ)),
    (nested_polynomial_size_add_le P Q).trans ?_⟩
  have := hP.2
  have := hQ.2
  rw [pow_succ]
  unfold iterated_polynomial_size
  omega

theorem _root_.w_arith.V.EffectiveForm_1.Bounded_1.mul (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) :
    Bounded_1 (g + g') (P * Q) :=
  ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1),
    (nested_polynomial_size_mul_le _ _).trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add _ _ _).symm)⟩

theorem _root_.w_arith.V.EffectiveForm_1.Bounded_1.pow (hP : Bounded_1 g P) (k : ℕ) : Bounded_1 (k * g) (P ^ k) := by
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (polynomial_size_pow_le P k).trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)⟩
  rw [← pow_mul, mul_comm]

theorem _root_.w_arith.V.EffectiveForm_1.Bounded_1.bounded_of_pderiv_relations (hP : Bounded_1 g P) (i : σ) :
    Bounded_1 (2 * g) (MvPolynomial.pderiv i P) := by
  have hsum : MvPolynomial.pderiv i P =
      ∑ m ∈ P.support, MvPolynomial.monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ((Finsupp.degree_mono tsub_le_self).trans ?_)
    exact (le_totalDegree hm).trans (hP.1.trans (by omega))
  · refine (polynomial_size_sum_le_1 _ _).trans ?_
    calc ∑ m ∈ P.support,
          iterated_polynomial_size (MvPolynomial.monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * g := Finset.sum_le_sum fun m hm => by
          rw [polynomial_size_monomial_le, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _
            ((monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree P i).trans hP.1))
      _ = iterated_polynomial_size P * g := Finset.sum_mul .. |>.symm
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hP.2 Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

theorem _root_.w_arith.V.EffectiveForm_1.Bounded_1.rename (f : σ → τ) (hP : Bounded_1 g P) :
    Bounded_1 g (MvPolynomial.rename f P) := by
  refine ⟨(totalDegree_rename_le f P).trans hP.1, le_trans ?_ hP.2⟩
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (polynomial_size_sum_le_1 _ _).trans_eq (Finset.sum_congr rfl fun m _ => ?_)
  rw [rename_monomial, polynomial_size_monomial_le]

theorem _root_.w_arith.V.EffectiveForm_1.Bounded_1.card_support_le_of_homogeneous (hP : Bounded_1 g P) : P.support.card ≤ 2 ^ g :=
  (support_card_le_size P).trans hP.2

theorem _root_.w_arith.V.EffectiveForm_1.Bounded_1.aeval (hP : Bounded_1 g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, Bounded_1 g' (f i)) : Bounded_1 (g + g * g') (MvPolynomial.aeval f P) := by
  have hsum : MvPolynomial.aeval f P =
      ∑ m ∈ P.support, MvPolynomial.aeval f (MvPolynomial.monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  have hm : ∀ m ∈ P.support, g' * (m.sum fun _ e => e) ≤ g * g' := fun m hm => by
    rw [mul_comm g]
    exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hP.1)
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hmem => ?_)
    exact ((map_monomial_abs_bound f hf m _).1.trans (hm m hmem)).trans (Nat.le_add_left _ _)
  · refine (polynomial_size_sum_le_1 _ _).trans ?_
    calc ∑ m ∈ P.support, iterated_polynomial_size (MvPolynomial.aeval f (MvPolynomial.monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ (g * g') :=
          Finset.sum_le_sum fun m hmem => (map_monomial_abs_bound f hf m _).2.trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (hm m hmem)))
      _ = iterated_polynomial_size P * 2 ^ (g * g') := Finset.sum_mul .. |>.symm
      _ ≤ 2 ^ (g + g * g') := (Nat.mul_le_mul_right _ hP.2).trans_eq (pow_add _ _ _).symm

theorem _root_.w_arith.V.EffectiveForm_1.Bounded_1.pol_100 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded_1 g (f i)) : Bounded_1 (g + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i hi => (hf i hi).1.trans (Nat.le_add_right _ _)),
    (polynomial_size_sum_le_1 _ _).trans ?_⟩
  calc ∑ i ∈ s, iterated_polynomial_size (f i) ≤ s.card * 2 ^ g := Finset.sum_le_card_nsmul _ _ _ fun i hi =>
        (hf i hi).2
    _ ≤ 2 ^ s.card * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (g + s.card) := by rw [pow_add, mul_comm]

theorem _root_.w_arith.V.EffectiveForm_1.Bounded_1.witt_filtration_finset_prod {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded_1 g (f i)) : Bounded_1 (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd _ _).trans ?_, (polynomial_size_prod_le _ _).trans ?_⟩
  · exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).1
  · calc ∏ i ∈ s, iterated_polynomial_size (f i) ≤ ∏ _i ∈ s, 2 ^ g := Finset.prod_le_prod fun i hi => (hf i hi).2
      _ = 2 ^ (s.card * g) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

theorem _root_.w_arith.V.EffectiveForm_1.Bounded_1.det [Fintype τ] [DecidableEq τ]
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (hM : ∀ i j, Bounded_1 g (M i j)) :
    Bounded_1 (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  set n := Fintype.card τ
  have h_loc_5629 (p : Equiv.Perm τ) : Bounded_1 (n * g) (Equiv.Perm.sign p • ∏ i, M (p i) i) := by
    have height_bound_prod := Bounded_1.witt_filtration_finset_prod Finset.univ (fun i => M (p i) i) fun i _ => hM _ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h
    · simpa [h] using height_bound_prod
    · simpa [h] using height_bound_prod.exi_106
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ =>
    (h_loc_5629 p).1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))),
    (polynomial_size_sum_le_1 _ _).trans ?_⟩
  calc ∑ p : Equiv.Perm τ, iterated_polynomial_size (Equiv.Perm.sign p • ∏ i, M (p i) i)
      ≤ n.factorial * 2 ^ (n * g) :=
        (Finset.sum_le_card_nsmul _ _ _ fun p _ => (h_loc_5629 p).2).trans_eq
          (by rw [Finset.card_univ, Fintype.card_perm, smul_eq_mul])
    _ ≤ 2 ^ (n * n) * 2 ^ (n * g) := by
        refine Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans ?_)
        rw [pow_mul]
        exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
    _ = 2 ^ (n * (g + n)) := by rw [← pow_add, mul_add, add_comm]

theorem _root_.w_arith.V.EffectiveForm_1.Bounded_1.bounded_coeff_sum_equiv (R : MvPolynomial (σ ⊕ τ) ℤ)
    (hR : Bounded_1 g R) (a : σ →₀ ℕ) : Bounded_1 g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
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

theorem _root_.w_arith.V.EffectiveForm_1.Bounded_1.height_bound_option_equiv (R : MvPolynomial (Option σ) ℤ)
    (hR : Bounded_1 g R) : height_polynomial_bound g (optionEquivLeft ℤ σ R) := by
  refine ⟨?_, fun k => ⟨(totalDegree_coeff_optionEquivLeft_le (p := R) (i := k)).trans hR.1,
    (polynomial_size_le_of_coeff_embedding (e := fun d => d.optionElim k) ?_
      fun d => optionEquivLeft_coeff_coeff (p := R) (m := k) (d := d)).trans hR.2⟩⟩
  · rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree R none).trans hR.1
  · intro d d' h
    ext i
    simpa using DFunLike.congr_fun h (some i)

theorem _root_.w_arith.V.EffectiveForm_1.Bounded_1.bounded_of_option_height_bound_2 (R : MvPolynomial (Option σ) ℤ)
    (hR : height_polynomial_bound g (optionEquivLeft ℤ σ R)) : Bounded_1 (2 * g + 1) R := by
  rw [option_polynomial_expansion R (n := g + 1) (Nat.lt_succ_of_le hR.1)]
  have hX (k : ℕ) : iterated_polynomial_size (MvPolynomial.X none ^ k : MvPolynomial (Option σ) ℤ) = 1 := by
    rw [X_pow_eq_monomial, polynomial_size_monomial_le, Int.natAbs_one]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    have := (totalDegree_rename_le some _).trans (hR.2 k).1
    have := Finset.mem_range.mp hk
    omega
  · refine (polynomial_size_sum_le_1 _ _).trans ?_
    calc ∑ k ∈ Finset.range (g + 1), iterated_polynomial_size
          (MvPolynomial.rename some ((optionEquivLeft ℤ σ R).coeff k) * MvPolynomial.X none ^ k)
        ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ =>
          (nested_polynomial_size_mul_le _ _).trans (by rw [hX, mul_one]; exact ((hR.2 k).rename some).2)
      _ = (g + 1) * 2 ^ g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; ring_nf

theorem bombieri_lang_height_conjecture_holds : bombieri_lang_height_conjecture_1 := fun _ _ _ _ _ _ =>
  ⟨fun h hP => hP.mono h, .exists_bounded_local_ideal_expansion _, .X, fun _ => .C, .exi_106, .add, .mul, .pow, .bounded_of_pderiv_relations,
    fun hP f => hP.rename f, Bounded_1.card_support_le_of_homogeneous, Bounded_1.aeval,
    fun s f hf => ⟨.pol_100 s f hf, .witt_filtration_finset_prod s f hf⟩, fun M hM => .det M hM,
    Bounded_1.bounded_coeff_sum_equiv, Bounded_1.height_bound_option_equiv,
    Bounded_1.bounded_of_option_height_bound_2⟩

theorem _root_.w_arith.V.EffectiveForm_1.height_polynomial_bound.mono {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : height_polynomial_bound g q) (h : g ≤ g') : height_polynomial_bound g' q :=
  ⟨hq.1.trans h, fun k => (hq.2 k).mono h⟩

theorem _root_.w_arith.V.EffectiveForm_1.Exceptional_1.mono {F : Type} [CommRing F] {t : σ → F} {e e' : ℕ}
    (ht : Exceptional_1 e t) (h : e ≤ e') : Exceptional_1 e' t :=
  let ⟨H, hH, hb, hz⟩ := ht; ⟨H, hH, hb.mono h, hz⟩

theorem _root_.w_arith.V.EffectiveForm_1.Alg_102.mono {K : Type} [CommRing K] {y : τ → K} {x : K}
    (hx : Alg_102 g y x) (h : g ≤ g') : Alg_102 g' y x :=
  Exceptional_1.mono hx h

theorem _root_.w_arith.V.EffectiveForm_1.Quo_100.mono {K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : Quo_100 g w x) (h : g ≤ g') : Quo_100 g' w x :=
  let ⟨a, b, ha, hb, eva_108, he⟩ := hx; ⟨a, b, ha.mono h, hb.mono h, eva_108, he⟩

theorem _root_.w_arith.V.EffectiveForm_1.FinitelyIndexedField.Inv_100.mono (E : FinitelyIndexedField) {ι : Type} [Fintype ι] {w : ι → E.K}
    (hw : E.Inv_100 g w) (h : g ≤ g') : E.Inv_100 g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => (hw.2.2 l).mono h⟩

end ExplicitBounds_1.ArithmeticPolynomials
