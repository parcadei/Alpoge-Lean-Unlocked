import P.ModelLiftingPrinciples_M15797

noncomputable section

open MvPolynomial w_arith.V.EffectiveForm_1

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition

private def monomial_weight {σ : Type} (m : σ →₀ ℕ) : ℕ := m.sum fun _ e => e

private lemma polynomial_transform_add_3 {σ : Type} (a b : σ →₀ ℕ) : monomial_weight (a + b) = monomial_weight a + monomial_weight b :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma multiindex_weight_option {σ : Type} (m : Option σ →₀ ℕ) : monomial_weight m = m none + monomial_weight m.some :=
  Finsupp.sum_option_index m _ (fun _ => rfl) (fun _ _ _ => rfl)

private def weighted_norm_mul_le {σ : Type} (c : ℕ) (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ m ∈ P.support, (P.coeff m).natAbs * c ^ monomial_weight m

private lemma weighted_norm_eq_sum {σ : Type} (c : ℕ) (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : weighted_norm_mul_le c P = ∑ m ∈ S, (P.coeff m).natAbs * c ^ monomial_weight m := by
  unfold weighted_norm_mul_le
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm]
  simp

private lemma weighted_norm_add_le_1 {σ : Type} (c : ℕ) (P Q : MvPolynomial σ ℤ) :
    weighted_norm_mul_le c (P + Q) ≤ weighted_norm_mul_le c P + weighted_norm_mul_le c Q := by
  classical
  rw [weighted_norm_eq_sum c (P + Q) (support_add (p := P) (q := Q)),
    weighted_norm_eq_sum c P Finset.subset_union_left, weighted_norm_eq_sum c Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp, ← add_mul]
  exact Nat.mul_le_mul_right _ (Int.natAbs_add_le _ _)

private lemma weighted_norm_zero {σ : Type} (c : ℕ) : weighted_norm_mul_le c (0 : MvPolynomial σ ℤ) = 0 := by
  simp [weighted_norm_mul_le]

private lemma weighted_norm_sum_le_1 {σ ι : Type} (c : ℕ) (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    weighted_norm_mul_le c (∑ i ∈ s, f i) ≤ ∑ i ∈ s, weighted_norm_mul_le c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weighted_norm_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (weighted_norm_add_le_1 c _ _).trans (Nat.add_le_add_left ih _)

private lemma weighted_norm_monomial_1 {σ : Type} (c : ℕ) (m : σ →₀ ℕ) (a : ℤ) :
    weighted_norm_mul_le c (monomial m a) = a.natAbs * c ^ monomial_weight m := by
  classical
  rw [weighted_norm_eq_sum c _ support_monomial_subset]
  simp

private lemma weight_neg {σ : Type} (c : ℕ) (P : MvPolynomial σ ℤ) : weighted_norm_mul_le c (-P) = weighted_norm_mul_le c P := by
  simp [weighted_norm_mul_le]

private lemma weighted_norm_mul_le_3 {σ : Type} (c : ℕ) (P Q : MvPolynomial σ ℤ) :
    weighted_norm_mul_le c (P * Q) ≤ weighted_norm_mul_le c P * weighted_norm_mul_le c Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (weighted_norm_sum_le_1 c _ _).trans ?_
  rw [weighted_norm_mul_le, weighted_norm_mul_le, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (weighted_norm_sum_le_1 c _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, weighted_norm_monomial_1, polynomial_transform_add_3, Int.natAbs_mul, pow_add]
  exact le_of_eq (by ring)

section Seminorm

variable {R σ : Type} [CommRing R] (γ : σ → R)

private def coefficient_index_set (a : R) : Set ℕ := {n | ∃ P : MvPolynomial σ ℤ, aeval γ P = a ∧ weighted_norm_mul_le 2 P ≤ n}

private lemma inf_size_le_of_aeval {a : R} {P : MvPolynomial σ ℤ} (h : aeval γ P = a) :
    sInf (coefficient_index_set γ a) ≤ weighted_norm_mul_le 2 P :=
  Nat.sInf_le ⟨P, h, le_rfl⟩

private lemma exists_minimal_representative (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) (a : R) :
    ∃ P : MvPolynomial σ ℤ, aeval γ P = a ∧ weighted_norm_mul_le 2 P ≤ sInf (coefficient_index_set γ a) := by
  obtain ⟨P, hP⟩ := hγ a
  exact Nat.sInf_mem (s := coefficient_index_set γ a) ⟨_, P, hP, le_rfl⟩

private lemma inf_lift_norm_neg_le (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) (a : R) :
    sInf (coefficient_index_set γ (-a)) ≤ sInf (coefficient_index_set γ a) := by
  obtain ⟨P, hP, hw⟩ := exists_minimal_representative γ hγ a
  refine (inf_size_le_of_aeval γ (P := -P) (by rw [map_neg, hP])).trans ?_
  rwa [weight_neg]

private def quotient_ring_seminorm (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) : RingSeminorm R where
  toFun a := ((sInf (coefficient_index_set γ a) : ℕ) : ℝ)
  map_zero' := by
    have h := inf_size_le_of_aeval γ (P := 0) (map_zero _)
    rw [weighted_norm_zero] at h
    simp [Nat.le_zero.mp h]
  add_le' a b := by
    obtain ⟨P, hP, hwP⟩ := exists_minimal_representative γ hγ a
    obtain ⟨Q, hQ, h_loc_20749⟩ := exists_minimal_representative γ hγ b
    have h := inf_size_le_of_aeval γ (P := P + Q) (by rw [map_add, hP, hQ])
    exact_mod_cast h.trans ((weighted_norm_add_le_1 2 P Q).trans (Nat.add_le_add hwP h_loc_20749))
  neg' a := by
    have h := inf_lift_norm_neg_le γ hγ (-a)
    rw [neg_neg] at h
    exact_mod_cast le_antisymm (inf_lift_norm_neg_le γ hγ a) h
  mul_le' a b := by
    obtain ⟨P, hP, hwP⟩ := exists_minimal_representative γ hγ a
    obtain ⟨Q, hQ, h_loc_20749⟩ := exists_minimal_representative γ hγ b
    have h := inf_size_le_of_aeval γ (P := P * Q) (by rw [map_mul, hP, hQ])
    exact_mod_cast h.trans ((weighted_norm_mul_le_3 2 P Q).trans (Nat.mul_le_mul hwP h_loc_20749))

private lemma quotient_size_eq_infimum (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) (a : R) :
    quotient_ring_seminorm γ hγ a = ((sInf (coefficient_index_set γ a) : ℕ) : ℝ) := rfl

end Seminorm

private lemma bounded_of_weighted_norm_le_pow {σ : Type} {P : MvPolynomial σ ℤ} {s : ℕ} (h : weighted_norm_mul_le 2 P ≤ 2 ^ s) :
    Bounded_1 s P := by
  refine ⟨Finset.sup_le fun m hm => ?_, ?_⟩
  · have hc : 1 ≤ (P.coeff m).natAbs := Int.natAbs_pos.mpr (mem_support_iff.mp hm)
    have hm' : 2 ^ monomial_weight m ≤ 2 ^ s :=
      calc 2 ^ monomial_weight m ≤ (P.coeff m).natAbs * 2 ^ monomial_weight m := Nat.le_mul_of_pos_left _ hc
        _ ≤ weighted_norm_mul_le 2 P := Finset.single_le_sum (f := fun m => (P.coeff m).natAbs * 2 ^ monomial_weight m)
            (fun _ _ => Nat.zero_le _) hm
        _ ≤ 2 ^ s := h
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hm'
  · refine le_trans (Finset.sum_le_sum fun m _ => ?_) h
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

private lemma option_monomial_eval_eq_mul {R σ : Type} [CommRing R] (x : σ → R) (t : R) (m : Option σ →₀ ℕ) :
    (m.prod fun o e => (fun o => o.elim t x) o ^ e) = t ^ m none * m.some.prod fun i e => x i ^ e :=
  Finsupp.prod_option_index m _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

private lemma aeval_homogenization_of_mul_eq_one {σ : Type} (N s : ℕ) (P : MvPolynomial (Option σ) ℤ) (hP : Bounded_1 s P) :
    ∃ P₀ : MvPolynomial σ ℤ, Bounded_1 (s * (N + 1)) P₀ ∧
      ∀ (R : Type) [CommRing R] (x : σ → R) (t : R), N * t = 1 →
        aeval x P₀ = N ^ s * aeval (fun o => o.elim t x) P := by
  have exists_weighted_homogeneous_monic_relation : ∀ m ∈ P.support, monomial_weight m ≤ s := fun m hm => (le_totalDegree hm).trans hP.1
  refine ⟨∑ m ∈ P.support, monomial m.some (P.coeff m * (N : ℤ) ^ (s - m none)), ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    have h := exists_weighted_homogeneous_monic_relation m hm
    rw [multiindex_weight_option] at h
    exact (show monomial_weight m.some ≤ s by omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · have hN : (N + 1) ^ s ≤ 2 ^ (N * s) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self) _
    have hw : weighted_norm_mul_le 1 (∑ m ∈ P.support, monomial m.some (P.coeff m * (N : ℤ) ^ (s - m none))) ≤
        (N + 1) ^ s * 2 ^ s := by
      refine (weighted_norm_sum_le_1 1 _ _).trans ?_
      calc ∑ m ∈ P.support, weighted_norm_mul_le 1 (monomial m.some (P.coeff m * (N : ℤ) ^ (s - m none)))
          ≤ ∑ m ∈ P.support, (N + 1) ^ s * (P.coeff m).natAbs := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [weighted_norm_monomial_1, one_pow, mul_one, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
              mul_comm]
            exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.le_succ N) _).trans
              (Nat.pow_le_pow_right (Nat.succ_pos N) (Nat.sub_le _ _)))
        _ = (N + 1) ^ s * ∑ m ∈ P.support, (P.coeff m).natAbs := by rw [Finset.mul_sum]
        _ ≤ (N + 1) ^ s * 2 ^ s := Nat.mul_le_mul_left _ hP.2
    have h1 : ∀ Q : MvPolynomial σ ℤ, ∑ a ∈ Q.support, (Q.coeff a).natAbs = weighted_norm_mul_le 1 Q := by
      intro Q; simp [weighted_norm_mul_le]
    rw [h1]
    refine hw.trans ((Nat.mul_le_mul_right _ hN).trans (le_of_eq ?_))
    rw [← pow_add]
    ring_nf
  · intro R _ x t h
    conv_rhs => rw [P.as_sum]
    simp only [map_sum, aeval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hk : m none ≤ s := by
      have := exists_weighted_homogeneous_monic_relation m hm
      rw [multiindex_weight_option] at this
      omega
    have key : (N : R) ^ s * t ^ m none = (N : R) ^ (s - m none) := by
      have hs : (N : R) ^ s = (N : R) ^ (s - m none) * (N : R) ^ m none := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      rw [hs, mul_assoc, ← mul_pow, h, one_pow, mul_one]
    rw [option_monomial_eval_eq_mul]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    linear_combination (-((P.coeff m : R) * m.some.prod fun i e => x i ^ e)) * key

theorem integral_polynomial_condition_holds_1 : bounded_polynomial_denominator_clearing := by
  refine ⟨fun R σ _ γ hγ => ⟨quotient_ring_seminorm γ hγ, ?_, fun i => ?_, fun a s ha => ?_⟩,
    fun σ N s P hP => aeval_homogenization_of_mul_eq_one N s P hP⟩
  · rw [quotient_size_eq_infimum]
    have h := inf_size_le_of_aeval γ (P := 1) (map_one _)
    have h1 : weighted_norm_mul_le 2 (1 : MvPolynomial σ ℤ) = 1 := by
      rw [← C_1, C_apply, weighted_norm_monomial_1]
      simp [monomial_weight]
    rw [h1] at h
    exact_mod_cast h
  · rw [quotient_size_eq_infimum]
    have h := inf_size_le_of_aeval γ (P := X i) (aeval_X γ i)
    have h2 : weighted_norm_mul_le 2 (X i : MvPolynomial σ ℤ) = 2 := by
      rw [X, weighted_norm_monomial_1]
      simp [monomial_weight]
    rw [h2] at h
    exact_mod_cast h
  · rw [quotient_size_eq_infimum] at ha
    obtain ⟨P, hP, hw⟩ := exists_minimal_representative γ hγ a
    have ha' : sInf (coefficient_index_set γ a) ≤ 2 ^ s := by exact_mod_cast ha
    refine ⟨P, ?_, hP⟩
    have hb := bounded_of_weighted_norm_le_pow (hw.trans ha')
    exact ⟨hb.1.trans (Nat.le_succ s), hb.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s))⟩

end w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition
