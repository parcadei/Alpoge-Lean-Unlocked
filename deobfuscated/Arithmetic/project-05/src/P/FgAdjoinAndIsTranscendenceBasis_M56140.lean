module
public import P.Bounded_M51105
public import P.TotalDegreePderivLeOfLeSucc_M13932

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1
open MvPolynomial

section Norm
variable {σ : Type}

def coefficient_height (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coefficient_height_eq_sum {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    coefficient_height P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]

theorem coefficient_height_add_le (P Q : MvPolynomial σ ℤ) : coefficient_height (P + Q) ≤ coefficient_height P + coefficient_height Q := by
  classical
  rw [coefficient_height_eq_sum (s := P.support ∪ Q.support) support_add,
    coefficient_height_eq_sum (P := P) Finset.subset_union_left,
    coefficient_height_eq_sum (P := Q) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem coefficient_height_neg (P : MvPolynomial σ ℤ) : coefficient_height (-P) = coefficient_height P := by
  simp [coefficient_height, support_neg, Int.natAbs_neg]

theorem coefficient_height_sum_le_2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coefficient_height (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coefficient_height (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coefficient_height]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coefficient_height_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem coefficient_height_monomial_le (d : σ →₀ ℕ) (c : ℤ) : coefficient_height (monomial d c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [coefficient_height, hc]
  · simp [coefficient_height, support_monomial, hc]

theorem coefficient_height_monomial_mul_le (a : σ →₀ ℕ) (c : ℤ) (Q : MvPolynomial σ ℤ) :
    coefficient_height (monomial a c * Q) ≤ c.natAbs * coefficient_height Q := by
  classical
  have hs : (monomial a c * Q).support ⊆ Q.support.image (a + ·) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_monomial_mul'] at hm
    split_ifs at hm with ham
    · refine Finset.mem_image.2 ⟨m - a, ?_, add_tsub_cancel_of_le ham⟩
      rw [MvPolynomial.mem_support_iff]
      exact right_ne_zero_of_mul hm
    · exact absurd rfl hm
  rw [coefficient_height_eq_sum hs, Finset.sum_image fun x _ y _ h => add_left_cancel h, coefficient_height,
    Finset.mul_sum]
  exact (Finset.sum_congr rfl fun b _ => by rw [coeff_monomial_mul, Int.natAbs_mul]).le

theorem coefficient_height_mul_le (P Q : MvPolynomial σ ℤ) : coefficient_height (P * Q) ≤ coefficient_height P * coefficient_height Q := by
  calc coefficient_height (P * Q) = coefficient_height (∑ a ∈ P.support, monomial a (P.coeff a) * Q) := by
        rw [← Finset.sum_mul, ← as_sum]
    _ ≤ ∑ a ∈ P.support, coefficient_height (monomial a (P.coeff a) * Q) := coefficient_height_sum_le_2 _ _
    _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs * coefficient_height Q :=
        Finset.sum_le_sum fun a _ => coefficient_height_monomial_mul_le _ _ _
    _ = coefficient_height P * coefficient_height Q := by rw [← Finset.sum_mul]; rfl

theorem coefficient_height_rename_le {τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    coefficient_height (rename f P) ≤ coefficient_height P := by
  calc coefficient_height (rename f P) = coefficient_height (∑ a ∈ P.support, monomial (a.mapDomain f) (P.coeff a)) := by
        conv_lhs => rw [as_sum P]
        rw [map_sum]
        simp only [rename_monomial]
    _ ≤ ∑ a ∈ P.support, coefficient_height (monomial (a.mapDomain f) (P.coeff a)) := coefficient_height_sum_le_2 _ _
    _ = coefficient_height P := Finset.sum_congr rfl fun a _ => coefficient_height_monomial_le _ _

end Norm

section Bounded
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

theorem bounded_iff_degree_and_size : Bounded_1 g P ↔ P.totalDegree ≤ g ∧ coefficient_height P ≤ 2 ^ g := Iff.rfl

theorem Bounded_1.mono (h : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem bounded_zero_1 (g : ℕ) : Bounded_1 g (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

theorem bounded_int_const (c : ℤ) (hc : c.natAbs ≤ 2 ^ g) : Bounded_1 g (C c : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_C c).le.trans (Nat.zero_le g), ?_⟩
  change coefficient_height _ ≤ _
  rw [C_apply, coefficient_height_monomial_le]
  exact hc

theorem bounded_of_variable_or_constant (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  rw [← C_1]
  exact bounded_int_const 1 (by simpa using Nat.one_le_two_pow)

theorem bounded_var_pow (i : σ) (N : ℕ) : Bounded_1 N (X i ^ N : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X_pow], ?_⟩
  change coefficient_height _ ≤ _
  rw [X_pow_eq_monomial, coefficient_height_monomial_le]
  exact Nat.one_le_two_pow

theorem degree_coeff_bound_variable (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) := by
  simpa using bounded_var_pow i 1

theorem Bounded_1.exi_106 (hP : Bounded_1 g P) : Bounded_1 g (-P) := by
  rw [bounded_iff_degree_and_size] at hP ⊢
  rwa [totalDegree_neg, coefficient_height_neg]

theorem Bounded_1.add (hP : Bounded_1 g P) (hQ : Bounded_1 g Q) : Bounded_1 (g + 1) (P + Q) := by
  rw [bounded_iff_degree_and_size] at hP hQ ⊢
  refine ⟨(totalDegree_add P Q).trans
    (max_le (hP.1.trans (Nat.le_succ g)) (hQ.1.trans (Nat.le_succ g))), ?_⟩
  calc coefficient_height (P + Q) ≤ coefficient_height P + coefficient_height Q := coefficient_height_add_le P Q
    _ ≤ 2 ^ g + 2 ^ g := Nat.add_le_add hP.2 hQ.2
    _ = 2 ^ (g + 1) := by rw [pow_succ, mul_two]

theorem Bounded_1.fg_adjoin_and_is_transcendence_basis (hP : Bounded_1 g P) (hQ : Bounded_1 g Q) : Bounded_1 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.exi_106

theorem Bounded_1.mul (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) := by
  rw [bounded_iff_degree_and_size] at hP hQ ⊢
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  calc coefficient_height (P * Q) ≤ coefficient_height P * coefficient_height Q := coefficient_height_mul_le P Q
    _ ≤ 2 ^ g * 2 ^ g' := Nat.mul_le_mul hP.2 hQ.2
    _ = 2 ^ (g + g') := (pow_add 2 g g').symm

theorem Bounded_1.pol_100 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, Bounded_1 g (f i)) : Bounded_1 (g + s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_zero_1 g
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, ← add_assoc]
    exact ((h i (Finset.mem_insert_self i s)).mono (Nat.le_add_right g s.card)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Bounded_1.witt_filtration_finset_prod {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, Bounded_1 g (f i)) : Bounded_1 (s.card * g) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_of_variable_or_constant 0
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul,
      Nat.add_comm (s.card * g) g]
    exact (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Bounded_1.rename {τ : Type} (f : σ → τ) (hP : Bounded_1 g P) :
    Bounded_1 g (MvPolynomial.rename f P) := by
  rw [bounded_iff_degree_and_size] at hP ⊢
  exact ⟨(totalDegree_rename_le f P).trans hP.1, (coefficient_height_rename_le f P).trans hP.2⟩

theorem Bounded_1.bounded_of_pderiv_relations (i : σ) (hP : Bounded_1 g P) :
    Bounded_1 (2 * g) (MvPolynomial.pderiv i P) := by
  classical
  obtain ⟨exists_weighted_homogeneous_monic_relation, hsum⟩ := hP
  have h_loc_19942 : MvPolynomial.pderiv i P =
      ∑ a ∈ P.support, monomial (a - Finsupp.single i 1) (P.coeff a * a i) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    simp only [pderiv_monomial]
  have h_le_6178 : ∀ a ∈ P.support, Finsupp.degree a ≤ g :=
    fun a ha => (le_totalDegree ha).trans exists_weighted_homogeneous_monic_relation
  rw [h_loc_19942]
  refine ⟨totalDegree_finsetSum_le fun a ha => ?_, ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ((Finsupp.degree_mono tsub_le_self).trans ?_)
    exact (h_le_6178 a ha).trans (Nat.le_mul_of_pos_left g two_pos)
  · refine (coefficient_height_sum_le_2 _ _).trans ?_
    simp only [coefficient_height_monomial_le, Int.natAbs_mul, Int.natAbs_natCast]
    calc ∑ a ∈ P.support, (P.coeff a).natAbs * a i ≤ ∑ a ∈ P.support, (P.coeff a).natAbs * g :=
          Finset.sum_le_sum fun a ha =>
            Nat.mul_le_mul_left _ ((Finsupp.le_degree i a).trans (h_le_6178 a ha))
      _ = coefficient_height P * g := by rw [coefficient_height, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hsum Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

theorem Bounded_1.det {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded_1 g (M i j)) : Bounded_1 (Fintype.card n * (g + Fintype.card n)) M.det := by
  classical
  set N := Fintype.card n with hN
  have height_bound_prod : ∀ τ : Equiv.Perm n, Bounded_1 (N * g) (∏ i, M (τ i) i) := fun τ => by
    simpa using Bounded_1.witt_filtration_finset_prod Finset.univ (fun i => M (τ i) i) fun i _ => h _ _
  have h_loc_5629 : ∀ τ : Equiv.Perm n,
      Bounded_1 (N * g) (Equiv.Perm.sign τ • ∏ i, M (τ i) i) := fun τ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> rw [hs]
    · simpa using height_bound_prod τ
    · simpa [Units.neg_smul] using (height_bound_prod τ).exi_106
  have hfac : N.factorial ≤ 2 ^ (N * N) :=
    calc N.factorial ≤ N ^ N := Nat.factorial_le_pow _
      _ ≤ (2 ^ N) ^ N := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (N * N) := by rw [← pow_mul]
  rw [Matrix.det_apply]
  refine ⟨totalDegree_finsetSum_le fun τ _ => ?_, ?_⟩
  · exact (h_loc_5629 τ).1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  · refine (coefficient_height_sum_le_2 _ _).trans ?_
    calc _ ≤ ∑ h_arg_5252 : Equiv.Perm n, 2 ^ (N * g) := Finset.sum_le_sum fun τ _ => (h_loc_5629 τ).2
      _ = N.factorial * 2 ^ (N * g) := by simp [hN, Fintype.card_perm]
      _ ≤ 2 ^ (N * N) * 2 ^ (N * g) := Nat.mul_le_mul_right _ hfac
      _ = 2 ^ (N * (g + N)) := by rw [← pow_add, mul_add, add_comm]

theorem Bounded_1.option_equiv_coeff_constant {R : MvPolynomial (Option σ) ℤ} (hR : Bounded_1 g R)
    (k : ℕ) : Bounded_1 g ((optionEquivLeft ℤ σ R).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le (p := R) (i := k)).trans hR.1, ?_⟩
  set FinitelyGeneratedRelAlgClosedBase := (optionEquivLeft ℤ σ R).coeff k
  have hinj : Function.Injective fun d : σ →₀ ℕ => d.optionElim k :=
    Function.LeftInverse.injective (g := Finsupp.some) fun d => Finsupp.some_optionElim k d
  calc ∑ d ∈ FinitelyGeneratedRelAlgClosedBase.support, (FinitelyGeneratedRelAlgClosedBase.coeff d).natAbs
        = ∑ d ∈ FinitelyGeneratedRelAlgClosedBase.support, (R.coeff (d.optionElim k)).natAbs :=
          Finset.sum_congr rfl fun d _ => by rw [optionEquivLeft_coeff_coeff]
    _ = ∑ e ∈ FinitelyGeneratedRelAlgClosedBase.support.image fun d => d.optionElim k, (R.coeff e).natAbs :=
          (Finset.sum_image (f := fun e => (R.coeff e).natAbs) fun a _ b _ hab => hinj hab).symm
    _ ≤ ∑ e ∈ R.support, (R.coeff e).natAbs := by
          refine Finset.sum_le_sum_of_subset fun e he => ?_
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
          rw [MvPolynomial.mem_support_iff, ← optionEquivLeft_coeff_coeff]
          exact MvPolynomial.mem_support_iff.mp hd
    _ ≤ 2 ^ g := hR.2

theorem Bounded_1.exists_auxiliary_of_eval_zero {F : Type} [Field F] [CharZero F] {x : σ → F}
    (hP : Bounded_1 g P) (h0 : P ≠ 0) (hx : aeval x P = 0) (hg : g * (g + 1) ≤ g') :
    ∃ (H : MvPolynomial σ ℤ) (s : σ), Bounded_1 g' H ∧ aeval x H = 0 ∧
      aeval x (MvPolynomial.pderiv s H) ≠ 0 := by
  obtain ⟨H, s, hd, hc, hH, hs⟩ :=
    Corollaries_1.GeneratedCotangent_1.EffectiveForm_1.PolynomialVariables_1.exists_auxiliary_of_eval_zero x h0 hP.1 hP.2 hx
  refine ⟨H, s, ⟨hd.trans ((Nat.le_mul_of_pos_right g g.succ_pos).trans hg), hc.trans ?_⟩, hH,
    hs⟩
  calc 2 ^ g * g ^ g ≤ 2 ^ g * 2 ^ (g * g) := by
        rw [pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le g)
    _ = 2 ^ (g * (g + 1)) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ g' := Nat.pow_le_pow_right two_pos hg

end Bounded

section Mono
variable {g g' : ℕ}

theorem Exceptional_1.mono {σ F : Type} [CommRing F] {t : σ → F} (h : g ≤ g')
    (ht : Exceptional_1 g t) : Exceptional_1 g' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, hb.mono h, hz⟩

theorem Alg_102.mono {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x :=
  Exceptional_1.mono h hx

theorem Quo_100.mono {τ K : Type} [CommRing K] {w : τ → K} {x : K} (h : g ≤ g')
    (hx : Quo_100 g w x) : Quo_100 g' w x := by
  obtain ⟨p, q, hp, hq, eva_108, heq⟩ := hx
  exact ⟨p, q, hp.mono h, hq.mono h, eva_108, heq⟩

end Mono

end w_arith.V.EffectiveForm_1
