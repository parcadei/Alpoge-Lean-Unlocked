module
public import P.BoundedZero_M84983
public import P.PolynomialSizeSumLe_M49920
public import P.DedekindNumberFieldConditionHolds_M73496
public import P.MvPolynomialMulBoundedAdd_M89499

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.PolynomialSpecialization_14
open Polynomial w_arith.V.EffectiveForm_1
open w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1.Sized_1 (iterated_polynomial_size polynomial_size_mul_le_1 dedekind_number_field_condition_holds_2)

variable {σ : Type}

def Sized_1 (d b : ℕ) (F : (MvPolynomial σ ℤ)[X]) : Prop := F.natDegree ≤ d ∧ ∀ k, Bounded_1 b (F.coeff k)

theorem effective_form_bounded_mono_1 {b b' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 b P) (hb : b ≤ b') : Bounded_1 b' P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right (by norm_num) hb)⟩

theorem bounded_zero_2 (b : ℕ) : Bounded_1 b (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp⟩

theorem bounded_add {b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 b P) (hQ : Bounded_1 b Q) :
    Bounded_1 (b + 1) (P + Q) := by
  refine ⟨(MvPolynomial.totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ _)) (hQ.1.trans (Nat.le_succ _))),
    ?_⟩
  have h := dedekind_number_field_condition_holds_2 P Q
  have hP2 : iterated_polynomial_size P ≤ 2 ^ b := hP.2
  have h_le_3344 : iterated_polynomial_size Q ≤ 2 ^ b := hQ.2
  show iterated_polynomial_size (P + Q) ≤ 2 ^ (b + 1)
  rw [pow_succ]
  omega

theorem bounded_neg_1 {b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 b P) : Bounded_1 b (-P) := by
  refine ⟨by rw [MvPolynomial.totalDegree_neg]; exact hP.1, ?_⟩
  simpa [MvPolynomial.support_neg] using hP.2

theorem bounded_sub {b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 b P) (hQ : Bounded_1 b Q) :
    Bounded_1 (b + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact bounded_add hP (bounded_neg_1 hQ)

theorem bounded_mul_of_bounded_1 {b b' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 b P) (hQ : Bounded_1 b' Q) :
    Bounded_1 (b + b') (P * Q) :=
  w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1.Sized_1.prime_measure_reduction.mv_polynomial_mul_bounded_add polynomial_size_mul_le_1 hP hQ

theorem bounded_finset_sum_1 {ι : Type} (s : Finset ι) {b : ℕ} (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, Bounded_1 b (f i)) :
    Bounded_1 (b + s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_zero_2 b
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ← add_assoc]
    have h1 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h2 := effective_form_bounded_mono_1 (hf a (Finset.mem_insert_self a s)) (Nat.le_add_right b s.card)
    exact bounded_add h2 h1

theorem sized_mono {d d' b b' : ℕ} {F : (MvPolynomial σ ℤ)[X]} (h : Sized_1 d b F) (hd : d ≤ d') (hb : b ≤ b') :
    Sized_1 d' b' F := ⟨h.1.trans hd, fun k => effective_form_bounded_mono_1 (h.2 k) hb⟩

theorem sized_const {b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 b P) : Sized_1 0 b (C P) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [coeff_C]
  split_ifs
  · exact hP
  · exact bounded_zero_2 b

theorem variable_sized (b : ℕ) : Sized_1 1 b (X : (MvPolynomial σ ℤ)[X]) := by
  refine ⟨natDegree_X_le, fun k => ?_⟩
  rw [coeff_X]
  split_ifs
  · exact ⟨by simp, by simpa using Nat.one_le_two_pow⟩
  · exact bounded_zero_2 b

theorem sized_add {d b : ℕ} {F G : (MvPolynomial σ ℤ)[X]} (hF : Sized_1 d b F) (hG : Sized_1 d b G) :
    Sized_1 d (b + 1) (F + G) :=
  ⟨(natDegree_add_le F G).trans (max_le hF.1 hG.1), fun k => by rw [coeff_add]; exact bounded_add (hF.2 k) (hG.2 k)⟩

theorem sized_neg {d b : ℕ} {F : (MvPolynomial σ ℤ)[X]} (hF : Sized_1 d b F) : Sized_1 d b (-F) :=
  ⟨by rw [natDegree_neg]; exact hF.1, fun k => by rw [coeff_neg]; exact bounded_neg_1 (hF.2 k)⟩

theorem sized_sub {d b : ℕ} {F G : (MvPolynomial σ ℤ)[X]} (hF : Sized_1 d b F) (hG : Sized_1 d b G) :
    Sized_1 d (b + 1) (F - G) := by
  rw [sub_eq_add_neg]
  exact sized_add hF (sized_neg hG)

theorem sized_sum_univ {ι : Type} (s : Finset ι) {d b : ℕ} (f : ι → (MvPolynomial σ ℤ)[X])
    (hf : ∀ i ∈ s, Sized_1 d b (f i)) : Sized_1 d (b + s.card) (∑ i ∈ s, f i) := by
  refine ⟨natDegree_sum_le_of_forall_le s f fun i hi => (hf i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  exact bounded_finset_sum_1 s _ fun i hi => (hf i hi).2 k

theorem sized_mul {d d' b b' : ℕ} {F G : (MvPolynomial σ ℤ)[X]} (hF : Sized_1 d b F) (hG : Sized_1 d' b' G) :
    Sized_1 (d + d') (b + b' + (d + 1)) (F * G) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hF.1 hG.1), fun k => ?_⟩
  rw [coeff_mul]
  have h : Bounded_1 (b + b' + ((Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d)).card)
      (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d), F.coeff x.1 * G.coeff x.2) :=
    bounded_finset_sum_1 _ _ fun x _ => bounded_mul_of_bounded_1 (hF.2 _) (hG.2 _)
  have hsum : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, F.coeff x.1 * G.coeff x.2 =
      ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d), F.coeff x.1 * G.coeff x.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF.1 (not_le.mp hx)), zero_mul]
  rw [hsum]
  refine effective_form_bounded_mono_1 h (Nat.add_le_add_left ?_ _)
  calc ((Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d)).card
      ≤ (Finset.range (d + 1)).card := by
        refine Finset.card_le_card_of_injOn Prod.fst (fun x hx => ?_) (fun x hx y hy hxy => ?_)
        · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
          simp [Nat.lt_succ_of_le hx.2]
        · simp only [Finset.coe_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_ofPred_eq] at hx hy
          ext
          · exact hxy
          · omega
    _ = d + 1 := Finset.card_range _

theorem sized_pow {d b : ℕ} {F : (MvPolynomial σ ℤ)[X]} (hF : Sized_1 d b F) (k : ℕ) :
    Sized_1 (k * d) (k * (b + (k + 1) * (d + 1))) (F ^ k) := by
  induction k with
  | zero =>
    simp only [zero_mul]
    refine ⟨by simp, fun j => ?_⟩
    rw [pow_zero, coeff_one]
    split_ifs
    · exact w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1.Sized_1.prime_measure_reduction.bounded_of_variable_or_constant
    · exact bounded_zero_2 0
  | succ k ih =>
    rw [pow_succ]
    refine sized_mono (sized_mul ih hF) (by ring_nf; omega) ?_
    nlinarith

theorem sized_derivative {d b : ℕ} {F : (MvPolynomial σ ℤ)[X]} (hF : Sized_1 d b F) :
    Sized_1 d (b + d) (derivative F) := by
  refine ⟨(natDegree_derivative_le F).trans ((Nat.sub_le _ _).trans hF.1), fun k => ?_⟩
  rw [coeff_derivative]
  by_cases hk : k + 1 ≤ d
  · have h := hF.2 (k + 1)
    refine ⟨?_, ?_⟩
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [show ((k : MvPolynomial σ ℤ) + 1) = MvPolynomial.C ((k : ℤ) + 1) by simp,
        MvPolynomial.totalDegree_C]
      have := h.1
      omega
    · rw [show F.coeff (k + 1) * ((k : MvPolynomial σ ℤ) + 1) = ((k : ℤ) + 1) • F.coeff (k + 1) by
        rw [zsmul_eq_mul]; push_cast; ring]
      have h2 : iterated_polynomial_size (F.coeff (k + 1)) ≤ 2 ^ b := h.2
      show iterated_polynomial_size (((k : ℤ) + 1) • F.coeff (k + 1)) ≤ 2 ^ (b + d)
      have hs : iterated_polynomial_size (((k : ℤ) + 1) • F.coeff (k + 1)) ≤ (k + 1) * iterated_polynomial_size (F.coeff (k + 1)) := by
        unfold iterated_polynomial_size
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (MvPolynomial.support_smul) (fun _ _ _ => Nat.zero_le _)).trans
          (Finset.sum_le_sum fun a _ => ?_)
        rw [MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      have valuation_condition_of_analytic_hypotheses : k + 1 ≤ 2 ^ d := hk.trans (Nat.lt_two_pow_self).le
      calc _ ≤ (k + 1) * iterated_polynomial_size (F.coeff (k + 1)) := hs
        _ ≤ 2 ^ d * 2 ^ b := Nat.mul_le_mul valuation_condition_of_analytic_hypotheses h2
        _ = 2 ^ (b + d) := by rw [pow_add, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF.1 (by omega)), zero_mul]
    exact bounded_zero_2 _

theorem monic_remainder_size_bound {g d D b : ℕ} {W F : (MvPolynomial σ ℤ)[X]} (hW : W.Monic) (hWs : Sized_1 d g W)
    (hF : Sized_1 D b F) : Sized_1 d (b + (g + 1) * D + (D + 2)) (F %ₘ W) := by
  classical
  have hsplit : F %ₘ W = ∑ k ∈ Finset.range (D + 1), C (F.coeff k) * (X ^ k %ₘ W) := by
    conv_lhs => rw [F.as_sum_range' (D + 1) (Nat.lt_succ_of_le hF.1)]
    rw [← modByMonicHom_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [modByMonicHom_apply, ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul]
  rw [hsplit]
  have h_loc_5629 : ∀ k ∈ Finset.range (D + 1), Sized_1 d (b + (g + 1) * D + 1) (C (F.coeff k) * (X ^ k %ₘ W)) := by
    intro k hk
    have hk' : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine ⟨?_, fun j => ?_⟩
    · refine natDegree_C_mul_le _ _ |>.trans ?_
      by_cases polynomial_condition_6 : W = 1
      · subst polynomial_condition_6; simp
      · exact (natDegree_modByMonic_le _ hW).trans hWs.1
    · rw [coeff_C_mul]
      have h1 := w_arith.V.EffectiveForm_1.Pol_100.monic_remainder_bound σ g k W hW (fun i => hWs.2 i) j
      refine effective_form_bounded_mono_1 (bounded_mul_of_bounded_1 (hF.2 k) h1) ?_
      have : (g + 1) * k ≤ (g + 1) * D := Nat.mul_le_mul_left _ hk'
      omega
  have := sized_sum_univ _ _ h_loc_5629
  rw [Finset.card_range] at this
  exact sized_mono this le_rfl (by omega)

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.PolynomialSpecialization_14
