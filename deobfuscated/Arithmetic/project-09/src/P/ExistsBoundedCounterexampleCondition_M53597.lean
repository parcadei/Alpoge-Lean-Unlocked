import P.FinsumOverFiberEqBaseAddIte_M06603

noncomputable section

namespace w_arith.witt_homogeneous_certificate

open MvPolynomial

variable {ν F : Type} [Field F]

private def mv_polynomial_nat_condition (n : ℕ) (p : MvPolynomial ν F) : Prop :=
  ∀ d ∈ p.support, n ≤ Finsupp.degree d

private lemma degree_condition_zero (n : ℕ) : mv_polynomial_nat_condition n (0 : MvPolynomial ν F) := by
  intro d hd
  simp at hd

private lemma mv_polynomial_nat_condition.mono {m n : ℕ} {p : MvPolynomial ν F} (h : mv_polynomial_nat_condition n p) (hmn : m ≤ n) :
    mv_polynomial_nat_condition m p :=
  fun d hd => hmn.trans (h d hd)

private lemma mv_polynomial_nat_condition.add [DecidableEq ν] {n : ℕ} {p q : MvPolynomial ν F} (hp : mv_polynomial_nat_condition n p)
    (hq : mv_polynomial_nat_condition n q) : mv_polynomial_nat_condition n (p + q) := by
  intro d hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  exacts [hp d h, hq d h]

private lemma mv_polynomial_nat_condition.exi_106 {n : ℕ} {p : MvPolynomial ν F} (hp : mv_polynomial_nat_condition n p) :
    mv_polynomial_nat_condition n (-p) := by
  intro d hd
  rw [support_neg] at hd
  exact hp d hd

private lemma mv_polynomial_nat_condition.pol_100 [DecidableEq ν] {ι : Type} (s : Finset ι) (p : ι → MvPolynomial ν F) (n : ℕ)
    (h : ∀ i ∈ s, mv_polynomial_nat_condition n (p i)) : mv_polynomial_nat_condition n (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using degree_condition_zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

private lemma mv_polynomial_nat_condition.mul [DecidableEq ν] {m n : ℕ} {p q : MvPolynomial ν F} (hp : mv_polynomial_nat_condition m p)
    (hq : mv_polynomial_nat_condition n q) : mv_polynomial_nat_condition (m + n) (p * q) := by
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul p q hd)
  rw [map_add]
  exact Nat.add_le_add (hp a ha) (hq b hb)

private lemma degree_eq_of_homogeneous_coeff_ne_zero {n : ℕ} {p : MvPolynomial ν F} (h : p.IsHomogeneous n)
    {d : ν →₀ ℕ} (hd : p.coeff d ≠ 0) : Finsupp.degree d = n := by
  rw [Finsupp.degree_eq_weight_one]
  exact h hd

private lemma degree_condition_of_homogeneous {n : ℕ} {p : MvPolynomial ν F} (h : p.IsHomogeneous n) :
    mv_polynomial_nat_condition n p :=
  fun _ hd => (degree_eq_of_homogeneous_coeff_ne_zero h (mem_support_iff.1 hd)).ge

private lemma homogeneous_eq_zero_of_order_gt_degree {n : ℕ} {p : MvPolynomial ν F} (h : p.IsHomogeneous n)
    (ho : mv_polynomial_nat_condition (n + 1) p) : p = 0 := by
  refine MvPolynomial.ext _ _ fun d => ?_
  by_contra hd'
  have hd : p.coeff d ≠ 0 := by simpa using hd'
  have h1 := degree_eq_of_homogeneous_coeff_ne_zero h hd
  have h2 := ho d (mem_support_iff.2 hd)
  omega

private def polynomial_pair_approximation_condition (n : ℕ) (p p₀ : MvPolynomial ν F) : Prop :=
  p₀.IsHomogeneous n ∧ mv_polynomial_nat_condition (n + 1) (p - p₀)

private lemma polynomial_pair_approximation_condition.degree_condition_of_polynomial_relation [DecidableEq ν] {n : ℕ} {p p₀ : MvPolynomial ν F} (h : polynomial_pair_approximation_condition n p p₀) :
    mv_polynomial_nat_condition n p := by
  simpa using (degree_condition_of_homogeneous h.1).add (h.2.mono n.le_succ)

private lemma polynomial_pair_approximation_condition.mul [DecidableEq ν] {m n : ℕ} {p p₀ q q₀ : MvPolynomial ν F} (hp : polynomial_pair_approximation_condition m p p₀)
    (hq : polynomial_pair_approximation_condition n q q₀) : polynomial_pair_approximation_condition (m + n) (p * q) (p₀ * q₀) := by
  refine ⟨hp.1.mul hq.1, ?_⟩
  have e : p * q - p₀ * q₀ = (p - p₀) * q + p₀ * (q - q₀) := by ring
  rw [e]
  refine mv_polynomial_nat_condition.add ?_ ?_
  · have h := hp.2.mul hq.degree_condition_of_polynomial_relation
    rwa [show m + 1 + n = m + n + 1 by omega] at h
  · exact (degree_condition_of_homogeneous hp.1).mul hq.2

private lemma polynomial_relation_one [DecidableEq ν] : polynomial_pair_approximation_condition 0 (1 : MvPolynomial ν F) 1 :=
  ⟨isHomogeneous_one ν F, by simpa using degree_condition_zero 1⟩

private lemma polynomial_pair_approximation_condition.pow [DecidableEq ν] {n : ℕ} {p p₀ : MvPolynomial ν F} (h : polynomial_pair_approximation_condition n p p₀) (e : ℕ) :
    polynomial_pair_approximation_condition (e * n) (p ^ e) (p₀ ^ e) := by
  induction e with
  | zero => simpa using polynomial_relation_one
  | succ e ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul h

private lemma leading_term_finset_prod [DecidableEq ν] {ι : Type} (s : Finset ι) (p p₀ : ι → MvPolynomial ν F) (n : ι → ℕ)
    (h : ∀ i ∈ s, polynomial_pair_approximation_condition (n i) (p i) (p₀ i)) :
    polynomial_pair_approximation_condition (∑ i ∈ s, n i) (∏ i ∈ s, p i) (∏ i ∈ s, p₀ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polynomial_relation_one
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih fun i hi => h i (by simp [hi]))

private lemma order_one_of_eval_zero {p : MvPolynomial ν F} (h : eval 0 p = 0) :
    mv_polynomial_nat_condition 1 p := by
  intro d hd
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rw [Finsupp.degree_eq_zero_iff] at h0
  subst h0
  rw [eval_zero, constantCoeff_eq] at h
  exact mem_support_iff.1 hd h

private lemma constant_term_aeval [DecidableEq ν] (g : MvPolynomial ν F) (c : Polynomial F) :
    polynomial_pair_approximation_condition 0 (Polynomial.aeval g c) (C (c.eval (eval 0 g))) := by
  refine ⟨isHomogeneous_C _ _, order_one_of_eval_zero ?_⟩
  have e : eval 0 (Polynomial.aeval g c) = c.eval (eval 0 g) := by
    have e' : aeval (0 : ν → F) (Polynomial.aeval g c) = Polynomial.aeval (aeval (0 : ν → F) g) c :=
      (Polynomial.aeval_algHom_apply _ _ _).symm
    simpa [coe_aeval_eq_eval, Polynomial.coe_aeval_eq_eval] using e'
  rw [map_sub, eval_C, e, sub_self]

private def mv_polynomial_transform [Fintype ν] (p : MvPolynomial ν F) : MvPolynomial ν F :=
  ∑ j, C (p.coeff (Finsupp.single j 1)) * X j

private lemma linear_part_of_eval_zero [Fintype ν] [DecidableEq ν] {p : MvPolynomial ν F} (h : eval 0 p = 0) :
    polynomial_pair_approximation_condition 1 p (mv_polynomial_transform p) := by
  refine ⟨IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _, ?_⟩
  intro d hd
  by_contra hlt
  apply mem_support_iff.1 hd
  rw [coeff_sub, mv_polynomial_transform, coeff_sum]
  simp only [coeff_C_mul, coeff_X]
  rcases (show Finsupp.degree d = 0 ∨ Finsupp.degree d = 1 by omega) with h0 | h1
  · rw [Finsupp.degree_eq_zero_iff] at h0
    subst h0
    rw [eval_zero, constantCoeff_eq] at h
    simp [h]
  · obtain ⟨j, rfl⟩ : d ∈ Set.range fun a => Finsupp.single a 1 := by
      rw [Finsupp.range_single_one]
      exact h1
    simp [Finsupp.single_left_inj one_ne_zero]

private lemma eval_zero_pderiv_eq_linear_coeff [DecidableEq ν] (j : ν) (p : MvPolynomial ν F) :
    eval 0 (pderiv j p) = p.coeff (Finsupp.single j 1) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [pderiv_monomial, eval_zero, constantCoeff_monomial, coeff_monomial]
    by_cases hs : s = Finsupp.single j 1
    · subst hs
      simp
    · simp only [hs, ↓reduceIte]
      split_ifs with h0
      · have hle : s ≤ Finsupp.single j 1 := tsub_eq_zero_iff_le.1 h0
        have hsj : s j = 0 := by
          by_contra hsj
          apply hs
          ext i
          have hi := hle i
          by_cases hij : i = j
          · subst hij
            simp only [Finsupp.single_eq_same] at hi ⊢
            omega
          · simp only [Finsupp.single_eq_of_ne hij] at hi ⊢
            omega
        simp [hsj]
      · rfl
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    simp

private lemma aeval_injective_of_linear_det_ne_zero [Fintype ν] [DecidableEq ν] (f : ν → MvPolynomial ν F)
    (blo_104 : (Matrix.of fun i j => (f i).coeff (Finsupp.single j 1)).det ≠ 0) :
    Function.Injective (aeval (R := F) fun i => mv_polynomial_transform (f i)) := by
  set J := Matrix.of fun i j => (f i).coeff (Finsupp.single j 1)
  have hJK : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 blo_104)
  let back : MvPolynomial ν F →ₐ[F] MvPolynomial ν F := aeval (R := F) fun i => ∑ j, C (J⁻¹ i j) * X j
  have key : ∀ i, back (mv_polynomial_transform (f i)) = X i := by
    intro i
    simp only [back, mv_polynomial_transform, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    simp_rw [Finset.mul_sum, ← mul_assoc, ← C_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum]
    have h1 : ∀ m, ∑ j, (f i).coeff (Finsupp.single j 1) * J⁻¹ j m = (1 : Matrix ν ν F) i m := by
      intro m
      rw [← hJK, Matrix.mul_apply]
      rfl
    simp_rw [h1, Matrix.one_apply]
    simp
  have hcomp : back.comp (aeval (R := F) fun i => mv_polynomial_transform (f i)) = AlgHom.id F _ := by
    apply algHom_ext
    intro i
    simp [key]
  exact Function.LeftInverse.injective (g := back) fun p => by
    simpa using DFunLike.congr_fun hcomp p

private lemma polynomial_relation_of_invertible_linear_part [Fintype ν] [DecidableEq ν] (f : ν → MvPolynomial ν F)
    (g : MvPolynomial ν F) (P : MvPolynomial ν (Polynomial F)) (hP : P ≠ 0) (hf : ∀ i, eval 0 (f i) = 0)
    (blo_104 : (Matrix.of fun i j => (f i).coeff (Finsupp.single j 1)).det ≠ 0)
    (hR : eval₂ (Polynomial.aeval g).toRingHom f P = 0) :
    ∃ α, P.coeff α ≠ 0 ∧ (P.coeff α).eval (eval 0 g) = 0 := by
  obtain ⟨α₀, hα₀, stable_subspace_of_commuting_span⟩ := P.support.exists_min_image (fun α => Finsupp.degree α) (support_nonempty.2 hP)
  by_contra eva_108
  push Not at eva_108
  set k := Finsupp.degree α₀ with hk
  have h_loc_5629 : ∀ α ∈ P.support, polynomial_pair_approximation_condition (Finsupp.degree α)
      (Polynomial.aeval g (P.coeff α) * ∏ i ∈ α.support, f i ^ α i)
      (C ((P.coeff α).eval (eval 0 g)) * ∏ i ∈ α.support, mv_polynomial_transform (f i) ^ α i) := by
    intro α _
    have h := (constant_term_aeval g (P.coeff α)).mul (leading_term_finset_prod α.support (fun i => f i ^ α i)
      (fun i => mv_polynomial_transform (f i) ^ α i) (fun i => α i * 1) fun i _ => (linear_part_of_eval_zero (hf i)).pow (α i))
    have exists_weighted_homogeneous_monic_relation : Finsupp.degree α = ∑ i ∈ α.support, α i := rfl
    simp only [mul_one, zero_add] at h
    rw [exists_weighted_homogeneous_monic_relation]
    exact h
  set S := ∑ α ∈ P.support, if Finsupp.degree α = k then
    C ((P.coeff α).eval (eval 0 g)) * ∏ i ∈ α.support, mv_polynomial_transform (f i) ^ α i else 0 with h_loc_17124
  have h_loc_4940 : S.IsHomogeneous k := IsHomogeneous.sum _ _ _ fun α hα => by
    split_ifs with h
    · exact h ▸ (h_loc_5629 α hα).1
    · exact isHomogeneous_zero _ _ _
  have h_loc_17011 : mv_polynomial_nat_condition (k + 1) (0 - S) := by
    rw [← hR, eval₂_eq, ← Finset.sum_sub_distrib]
    refine mv_polynomial_nat_condition.pol_100 _ _ _ fun α hα => ?_
    split_ifs with h
    · have h2 := (h_loc_5629 α hα).2
      rw [h] at h2
      simpa using h2
    · rw [sub_zero]
      exact (h_loc_5629 α hα).degree_condition_of_polynomial_relation.mono (by have := stable_subspace_of_commuting_span α hα; omega)
  have hS : S = 0 := homogeneous_eq_zero_of_order_gt_degree h_loc_4940 (by simpa using h_loc_17011.exi_106)
  set Q : MvPolynomial ν F := ∑ α ∈ P.support, if Finsupp.degree α = k then
    monomial α ((P.coeff α).eval (eval 0 g)) else 0 with h_loc_22225
  have hQ : aeval (fun i => mv_polynomial_transform (f i)) Q = S := by
    rw [h_loc_22225, h_loc_17124, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    · simp
  have h_ne_zero_368 : Q = 0 := aeval_injective_of_linear_det_ne_zero f blo_104 (by rw [hQ, hS, map_zero])
  have hcoeff : Q.coeff α₀ = (P.coeff α₀).eval (eval 0 g) := by
    rw [h_loc_22225, coeff_sum, Finset.sum_eq_single α₀]
    · simp [hk]
    · intro β _ hβ
      split_ifs <;> simp [coeff_monomial, hβ]
    · intro h
      exact absurd hα₀ h
  exact eva_108 α₀ (mem_support_iff.1 hα₀) (by rw [← hcoeff, h_ne_zero_368]; simp)

private def shift (x : ν → F) : MvPolynomial ν F →ₐ[F] MvPolynomial ν F :=
  aeval fun i => X i + C (x i)

private lemma witt_shift_variable (x : ν → F) (i : ν) : shift x (X i) = X i + C (x i) :=
  aeval_X _ _

private lemma eval_zero_shift (x : ν → F) (p : MvPolynomial ν F) : eval 0 (shift x p) = eval x p := by
  have h : (eval 0).comp (shift x).toRingHom = eval x := by
    apply ringHom_ext
    · intro r
      simp [shift]
    · intro i
      simp [witt_shift_variable]
  exact DFunLike.congr_fun h p

private lemma pderiv_shift [DecidableEq ν] (x : ν → F) (j : ν) (p : MvPolynomial ν F) :
    pderiv j (shift x p) = shift x (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [shift]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, pderiv_mul, pderiv_mul, hp, witt_shift_variable]
    simp only [map_add, map_mul, witt_shift_variable, pderiv_C, add_zero, pderiv_X]
    by_cases hij : j = i
    · subst hij
      simp
    · simp [Ne.symm hij]

private lemma shift_eval_eq_eval_shift (x : ν → F) (f : ν → MvPolynomial ν F) (g : MvPolynomial ν F)
    (P : MvPolynomial ν (Polynomial F)) :
    shift x (eval₂ (Polynomial.aeval g).toRingHom f P) =
      eval₂ (Polynomial.aeval (shift x g)).toRingHom (fun i => shift x (f i)) P := by
  have h : (shift x : MvPolynomial ν F →+* MvPolynomial ν F).comp (Polynomial.aeval g).toRingHom =
      (Polynomial.aeval (shift x g)).toRingHom :=
    RingHom.ext fun c => (Polynomial.aeval_algHom_apply (shift x) g c).symm
  rw [← AlgHom.coe_toRingHom (shift x), hom_eval₂, h]
  rfl

theorem exists_bounded_vanishing_polynomial_1 : nonzero_coeff_vanishing_criterion := by
  intro ν F _ _ _ f g x P hP hf blo_104 hR
  have hJ' : (Matrix.of fun i j => (shift x (f i)).coeff (Finsupp.single j 1)).det ≠ 0 := by
    simp_rw [← eval_zero_pderiv_eq_linear_coeff, pderiv_shift, eval_zero_shift]
    exact blo_104
  obtain ⟨α, hα, h⟩ := polynomial_relation_of_invertible_linear_part (fun i => shift x (f i)) (shift x g) P hP
    (fun i => by rw [eval_zero_shift, hf]) hJ' (by rw [← shift_eval_eq_eval_shift, hR, map_zero])
  exact ⟨α, hα, by rwa [eval_zero_shift] at h⟩

end w_arith.witt_homogeneous_certificate
