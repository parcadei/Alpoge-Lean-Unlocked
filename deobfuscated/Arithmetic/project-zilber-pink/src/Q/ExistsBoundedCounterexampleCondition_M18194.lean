module
public import Q.LinearFactorPowDvdOfWeightGap_M32042

@[expose] public section

noncomputable section
namespace MultivariatePolynomial_2
open MvPolynomial
open scoped Polynomial ENNReal

variable {σ R : Type*} [CommRing R] {w : σ → ℕ}

namespace PolynomialRelations_4
theorem weight_single_one_1 {M : Type*} [AddCommMonoid M] (u : σ → M) (v : σ) :
    Finsupp.weight u (Finsupp.single v 1) = u v := by
  simp [Finsupp.weight_single]
theorem eq_zero_of_mem_constant_support {c : R} {a : σ →₀ ℕ} (ha : a ∈ (C c : MvPolynomial σ R).support) :
    a = 0 := by
  rw [C_apply] at ha; exact Finset.mem_singleton.mp (support_monomial_subset ha)
theorem support_variable_eq_single {v : σ} {a : σ →₀ ℕ} (ha : a ∈ (X v : MvPolynomial σ R).support) :
    a = Finsupp.single v 1 := by
  exact Finset.mem_singleton.mp (support_monomial_subset ha)
end PolynomialRelations_4

open PolynomialRelations_4

theorem weighted_polynomial_relation_1.mono {N N' : ℕ} {P : MvPolynomial σ R} (h : weighted_polynomial_relation_1 w N P) (hN : N ≤ N') : weighted_polynomial_relation_1 w N' P :=
  fun a ha => (h a ha).trans hN
theorem le_support_weight.mono {s s' : ℕ} {P : MvPolynomial σ R} (h : le_support_weight w s P) (hs : s' ≤ s) : le_support_weight w s' P :=
  fun a ha => hs.trans (h a ha)
theorem weighted_polynomial_relation_1.exists_bounded_local_ideal_expansion (N : ℕ) : weighted_polynomial_relation_1 w N (0 : MvPolynomial σ R) := by
  simp [weighted_polynomial_relation_1]
theorem le_support_weight.exists_bounded_local_ideal_expansion (s : ℕ) : le_support_weight w s (0 : MvPolynomial σ R) := by
  simp [le_support_weight]
theorem le_support_weight.box_parametrization_bot (P : MvPolynomial σ R) : le_support_weight w 0 P := fun _ _ => Nat.zero_le _
theorem weighted_polynomial_relation_1.C (N : ℕ) (c : R) : weighted_polynomial_relation_1 w N (C c : MvPolynomial σ R) :=
  fun a ha => by simp [eq_zero_of_mem_constant_support ha]
theorem weighted_polynomial_relation_1.add {N : ℕ} {P Q : MvPolynomial σ R} (h : weighted_polynomial_relation_1 w N P) (h' : weighted_polynomial_relation_1 w N Q) :
    weighted_polynomial_relation_1 w N (P + Q) := by
  classical
  exact fun a ha => (Finset.mem_union.mp (support_add ha)).elim (h a) (h' a)
theorem le_support_weight.add {s : ℕ} {P Q : MvPolynomial σ R} (h : le_support_weight w s P) (h' : le_support_weight w s Q) :
    le_support_weight w s (P + Q) := by
  classical
  exact fun a ha => (Finset.mem_union.mp (support_add ha)).elim (h a) (h' a)
theorem weighted_polynomial_relation_1.exi_106 {N : ℕ} {P : MvPolynomial σ R} (h : weighted_polynomial_relation_1 w N P) : weighted_polynomial_relation_1 w N (-P) :=
  fun a ha => h a (by simpa using ha)
theorem le_support_weight.exi_106 {s : ℕ} {P : MvPolynomial σ R} (h : le_support_weight w s P) : le_support_weight w s (-P) :=
  fun a ha => h a (by simpa using ha)
theorem weighted_polynomial_relation_1.smul {N : ℕ} {P : MvPolynomial σ R} (c : R) (h : weighted_polynomial_relation_1 w N P) : weighted_polynomial_relation_1 w N (c • P) :=
  fun a ha => h a (support_smul ha)
theorem le_support_weight.smul {s : ℕ} {P : MvPolynomial σ R} (c : R) (h : le_support_weight w s P) : le_support_weight w s (c • P) :=
  fun a ha => h a (support_smul ha)
theorem weighted_polynomial_relation_1.pol_100 {ι : Type*} {t : Finset ι} {N : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, weighted_polynomial_relation_1 w N (P i)) : weighted_polynomial_relation_1 w N (∑ i ∈ t, P i) :=
  Finset.sum_induction _ _ (fun _ _ => weighted_polynomial_relation_1.add) (weighted_polynomial_relation_1.exists_bounded_local_ideal_expansion N) h
theorem le_support_weight.pol_100 {ι : Type*} {t : Finset ι} {s : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, le_support_weight w s (P i)) : le_support_weight w s (∑ i ∈ t, P i) :=
  Finset.sum_induction _ _ (fun _ _ => le_support_weight.add) (le_support_weight.exists_bounded_local_ideal_expansion s) h
theorem weighted_polynomial_relation_1.mul {N N' : ℕ} {P Q : MvPolynomial σ R} (h : weighted_polynomial_relation_1 w N P) (h' : weighted_polynomial_relation_1 w N' Q) :
    weighted_polynomial_relation_1 w (N + N') (P * Q) := by
  classical
  intro c hc
  obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.mp (support_mul P Q hc)
  rw [map_add]; exact add_le_add (h d hd) (h' e he)
theorem le_support_weight.mul {s s' : ℕ} {P Q : MvPolynomial σ R} (h : le_support_weight w s P) (h' : le_support_weight w s' Q) :
    le_support_weight w (s + s') (P * Q) := by
  classical
  intro c hc
  obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.mp (support_mul P Q hc)
  rw [map_add]; exact add_le_add (h d hd) (h' e he)
theorem weighted_polynomial_relation_1.witt_filtration_finset_prod {ι : Type*} {t : Finset ι} {N : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, weighted_polynomial_relation_1 w (N i) (P i)) : weighted_polynomial_relation_1 w (∑ i ∈ t, N i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using weighted_polynomial_relation_1.C (w := w) 0 (1 : R)
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem le_support_weight.witt_filtration_finset_prod {ι : Type*} {t : Finset ι} {s : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, le_support_weight w (s i) (P i)) : le_support_weight w (∑ i ∈ t, s i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact le_support_weight.box_parametrization_bot _
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem weighted_relation_iff_degree_le (N : ℕ) (P : MvPolynomial σ R) : weighted_polynomial_relation_1 w N P ↔ weightedTotalDegree w P ≤ N :=
  Finset.sup_le_iff.symm
namespace PolynomialRelations_4
variable (w) in
def exists_homogenization : MvPolynomial σ R →ₐ[R] (MvPolynomial σ R)[X] :=
  aeval fun v => Polynomial.C (X v) * Polynomial.X ^ (w v)

theorem homogenization_monomial (a : σ →₀ ℕ) (c : R) :
    exists_homogenization w (monomial a c) = Polynomial.C (monomial a c) * Polynomial.X ^ Finsupp.weight w a := by
  rw [exists_homogenization, aeval_monomial, monomial_eq, Finsupp.weight_apply, Finsupp.sum,
    ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod, map_mul, map_prod, map_pow, mul_pow, ← pow_mul', Finset.prod_mul_distrib,
    smul_eq_mul, Polynomial.algebraMap_apply, algebraMap_eq, mul_assoc]
theorem homogenization_coeff (P : MvPolynomial σ R) (j : ℕ) :
    (exists_homogenization w P).coeff j = weightedHomogeneousComponent w j P := by
  induction P using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [homogenization_monomial, Polynomial.coeff_C_mul_X_pow]
    have hm := isWeightedHomogeneous_monomial w a c rfl
    split_ifs with e
    · subst e; exact hm.weightedHomogeneousComponent_same.symm
    · exact (hm.weightedHomogeneousComponent_ne _ e).symm
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
theorem zero_of_homogenization_zero {P : MvPolynomial σ R} (h : exists_homogenization w P = 0) : P = 0 := by
  ext d
  simpa [coeff_weightedHomogeneousComponent, h] using
    (congr_arg (·.coeff d) (homogenization_coeff (w := w) P (Finsupp.weight w d))).symm
theorem nat_degree_homogenization {P : MvPolynomial σ R} (hP : P ≠ 0) :
    (exists_homogenization w P).natDegree = weightedTotalDegree w P := by
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_)
    (Finset.sup_le fun d hd => Polynomial.le_natDegree_of_ne_zero ?_) <;> rw [homogenization_coeff]
  · exact weightedHomogeneousComponent_eq_zero (h := hj)
  · exact fun e => mem_support_iff.1 hd
      (by simpa [coeff_weightedHomogeneousComponent] using congr_arg (·.coeff d) e)
theorem weighted_degree_iff_pow_dvd (s : ℕ) (P : MvPolynomial σ R) :
    le_support_weight w s P ↔ Polynomial.X ^ s ∣ exists_homogenization w P := by
  rw [Polynomial.X_pow_dvd_iff]
  refine ⟨fun h d hd => ?_, fun h a ha => not_lt.1 fun hl => mem_support_iff.1 ha ?_⟩
  · rw [homogenization_coeff]
    exact weightedHomogeneousComponent_eq_zero' (h := fun a ha e => Nat.not_lt.2 (h a ha) (e ▸ hd))
  · simpa [coeff_weightedHomogeneousComponent] using
      congr_arg (·.coeff a) ((homogenization_coeff P _).symm.trans (h _ hl))
open Classical in
theorem mem_supported_iff_complement_weight_zero (t : Set σ) (P : MvPolynomial σ R) :
    P ∈ supported R t ↔ weighted_polynomial_relation_1 (fun v => if v ∈ t then 0 else 1) 0 P := by
  simp [mem_supported, weighted_polynomial_relation_1, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff,
    Set.subset_def, mem_vars_iff_mem_support]
  grind
end PolynomialRelations_4

theorem weighted_total_degree_mul [IsDomain R] {P Q : MvPolynomial σ R} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    weightedTotalDegree w (P * Q) = weightedTotalDegree w P + weightedTotalDegree w Q := by
  have h0 : ∀ {Q : MvPolynomial σ R}, Q ≠ 0 → exists_homogenization w Q ≠ 0 := fun h e => h (zero_of_homogenization_zero e)
  rw [← nat_degree_homogenization hP, ← nat_degree_homogenization hQ, ← nat_degree_homogenization (mul_ne_zero hP hQ), map_mul,
    Polynomial.natDegree_mul (h0 hP) (h0 hQ)]
theorem weighted_polynomial_relation_1.integral_condition_of_dvd [IsDomain R] {N : ℕ} {P Q : MvPolynomial σ R} (h : weighted_polynomial_relation_1 w N P) (hP : P ≠ 0)
    (hd : Q ∣ P) : weighted_polynomial_relation_1 w N Q := by
  obtain ⟨U, rfl⟩ := hd
  rw [weighted_relation_iff_degree_le] at h ⊢
  rw [weighted_total_degree_mul (left_ne_zero_of_mul hP) (right_ne_zero_of_mul hP)] at h
  omega
theorem le_support_weight.cancel_nonzero_differentiable_factor [IsDomain R] {s : ℕ} {P U : MvPolynomial σ R} (h : le_support_weight w s (U * P))
    (hU : constantCoeff U ≠ 0) : le_support_weight w s P := by
  rw [weighted_degree_iff_pow_dvd, map_mul] at h
  rw [weighted_degree_iff_pow_dvd]
  refine Polynomial.prime_X.pow_dvd_of_dvd_mul_left s ?_ h
  rw [Polynomial.X_dvd_iff, homogenization_coeff]
  exact fun e => hU (by
    simpa [coeff_weightedHomogeneousComponent, constantCoeff_eq] using congr_arg (·.coeff 0) e)
theorem mem_supported_of_dvd [IsDomain R] {t : Set σ} {P Q : MvPolynomial σ R} (h : P ∈ supported R t)
    (hP : P ≠ 0) (hd : Q ∣ P) : Q ∈ supported R t := by
  rw [mem_supported_iff_complement_weight_zero] at h ⊢; exact h.integral_condition_of_dvd hP hd
def weighted_polynomial_filtration_1 (R : Type*) [CommRing R] (u : σ → ℤ) : Mri_100 (MvPolynomial σ R) where
  F x := { carrier := {P | ∀ a ∈ P.support, Finsupp.weight u a ≤ x}
           zero_mem' := fun a ha => by simp at ha
           add_mem' := fun {P Q} hP hQ a ha => by
             classical
             rcases Finset.mem_union.mp (support_add ha) with h | h
             exacts [hP a h, hQ a h]
           neg_mem' := fun {P} hP a ha => hP a (by simpa using ha) }
  one := by
    show ∀ a ∈ (1 : MvPolynomial σ R).support, Finsupp.weight u a ≤ 0
    intro a ha
    rw [← C_1] at ha
    rw [eq_zero_of_mem_constant_support ha]; simp
  mul := by
    intro x y a b ha hb
    show ∀ c ∈ (a * b).support, Finsupp.weight u c ≤ x + y
    classical
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.mp (support_mul a b hc)
    rw [map_add]; exact add_le_add (ha d hd) (hb e he)
theorem mem_weight_filtration_iff_1 {u : σ → ℤ} {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ (weighted_polynomial_filtration_1 R u).F x ↔ ∀ a ∈ P.support, Finsupp.weight u a ≤ x := Iff.rfl
theorem monotone_weight_filtration (u : σ → ℤ) : Monotone (weighted_polynomial_filtration_1 R u).F :=
  fun _ _ hxy _ hP => mem_weight_filtration_iff_1.2 fun a ha => (mem_weight_filtration_iff_1.1 hP a ha).trans hxy
theorem constant_mem_weight_zero_2 (u : σ → ℤ) (c : R) : C c ∈ (weighted_polynomial_filtration_1 R u).F 0 :=
  mem_weight_filtration_iff_1.2 fun a ha => by simp [eq_zero_of_mem_constant_support ha]
theorem variable_mem_weighted_polynomial_filtration (u : σ → ℤ) (v : σ) : X v ∈ (weighted_polynomial_filtration_1 R u).F (u v) :=
  mem_weight_filtration_iff_1.2 fun a ha => by rw [support_variable_eq_single ha, weight_single_one_1]
theorem weight_int_cast (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v : ℤ)) a = (Finsupp.weight w a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum]
theorem mem_weighted_filtration_iff {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ (weighted_polynomial_filtration_1 R fun v => (w v : ℤ)).F N ↔ weighted_polynomial_relation_1 w N P := by
  simp [mem_weight_filtration_iff_1, weighted_polynomial_relation_1, weight_int_cast]
theorem mem_neg_filtration_iff {s : ℕ} {P : MvPolynomial σ R} :
    P ∈ (weighted_polynomial_filtration_1 R fun v => -(w v : ℤ)).F (-s) ↔ le_support_weight w s P := by
  have e (a : σ →₀ ℕ) :
      Finsupp.weight (fun v => -(w v : ℤ)) a = -Finsupp.weight (fun v => (w v : ℤ)) a := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  simp [mem_weight_filtration_iff_1, le_support_weight, e, weight_int_cast]
theorem Mri_100.pow {S : Type*} [CommRing S] (Φ : Mri_100 S) {x : ℤ} {a : S} (h : a ∈ Φ.F x) (r : ℕ) :
    a ^ r ∈ Φ.F (r * x) := by
  induction r with
  | zero => simpa using Φ.one
  | succ r ih => rw [pow_succ, Nat.cast_succ, add_one_mul]; exact Φ.mul ih h
theorem Mri_100.witt_filtration_finset_prod {S ι : Type*} [CommRing S] (Φ : Mri_100 S) {t : Finset ι} {x : ι → ℤ} {a : ι → S}
    (h : ∀ i ∈ t, a i ∈ Φ.F (x i)) : ∏ i ∈ t, a i ∈ Φ.F (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
theorem Mri_100.power_series_condition_map {S : Type*} [CommRing S] (Φ : Mri_100 S) (c : ℤ) : (c : S) ∈ Φ.F 0 := by
  simpa using zsmul_mem Φ.one c
namespace PolynomialRelations_4
theorem Mri_100.term {S : Type*} [CommRing S] [Algebra R S] (Φ : Mri_100 S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (a : σ →₀ ℕ) (ha : a ∈ P.support) :
    algebraMap R S (AddMonoidAlgebra.coeff P a) * ∏ i ∈ a.support, g i ^ a i ∈
      Φ.F (Finsupp.weight u a) := by
  have := Φ.mul (hR (AddMonoidAlgebra.coeff P a)) (Φ.witt_filtration_finset_prod fun i hi =>
    Φ.pow (hg i ((mem_vars_iff_mem_support i).2 ⟨a, ha, hi⟩)) (a i))
  simpa [Finsupp.weight_apply, Finsupp.sum] using this
end PolynomialRelations_4

theorem Mri_100.eval_mem_complexity_filtration {S : Type*} [CommRing S] [Algebra R S] (Φ : Mri_100 S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ)
    (P : MvPolynomial σ R) (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v))
    (hP : ∀ a ∈ P.support, Finsupp.weight u a = x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun a ha => by rw [← hP a ha]; exact Mri_100.term Φ hR u g P hg a ha
theorem Mri_100.aeval_mem_complexity_filtration {S : Type*} [CommRing S] [Algebra R S] (Φ : Mri_100 S) (hm : Monotone Φ.F)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (hP : ∀ a ∈ P.support, Finsupp.weight u a ≤ x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun a ha => hm (hP a ha) (Mri_100.term Φ hR u g P hg a ha)
end MultivariatePolynomial_2
