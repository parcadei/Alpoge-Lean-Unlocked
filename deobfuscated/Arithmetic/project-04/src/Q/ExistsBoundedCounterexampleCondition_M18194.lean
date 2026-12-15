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
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

theorem eq_zero_of_mem_constant_support {c : R} {a : σ →₀ ℕ} (ha : a ∈ (C c : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h0
  · exact h0.symm
  · exact absurd rfl ha

theorem support_variable_eq_single {v : σ} {a : σ →₀ ℕ} (ha : a ∈ (X v : MvPolynomial σ R).support) :
    a = Finsupp.single v 1 := by
  classical
  rw [mem_support_iff, coeff_X'] at ha
  split_ifs at ha with h0
  · exact h0.symm
  · exact absurd rfl ha
end PolynomialRelations_4

open PolynomialRelations_4

theorem weighted_polynomial_relation_1.mono {N N' : ℕ} {P : MvPolynomial σ R} (h : weighted_polynomial_relation_1 w N P) (hN : N ≤ N') : weighted_polynomial_relation_1 w N' P :=
  fun a ha => (h a ha).trans hN
theorem le_support_weight.mono {s s' : ℕ} {P : MvPolynomial σ R} (h : le_support_weight w s P) (hs : s' ≤ s) : le_support_weight w s' P :=
  fun a ha => hs.trans (h a ha)
theorem weighted_polynomial_relation_1.exists_bounded_local_ideal_expansion (N : ℕ) : weighted_polynomial_relation_1 w N (0 : MvPolynomial σ R) := fun a ha => by simp at ha
theorem le_support_weight.exists_bounded_local_ideal_expansion (s : ℕ) : le_support_weight w s (0 : MvPolynomial σ R) := fun a ha => by simp at ha
theorem le_support_weight.box_parametrization_bot (P : MvPolynomial σ R) : le_support_weight w 0 P := fun _ _ => Nat.zero_le _
theorem weighted_polynomial_relation_1.C (N : ℕ) (c : R) : weighted_polynomial_relation_1 w N (C c : MvPolynomial σ R) := fun a ha => by
  rw [eq_zero_of_mem_constant_support ha]; simp
theorem weighted_polynomial_relation_1.add {N : ℕ} {P Q : MvPolynomial σ R} (h : weighted_polynomial_relation_1 w N P) (h' : weighted_polynomial_relation_1 w N Q) : weighted_polynomial_relation_1 w N (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h1 | h1
  exacts [h a h1, h' a h1]
theorem le_support_weight.add {s : ℕ} {P Q : MvPolynomial σ R} (h : le_support_weight w s P) (h' : le_support_weight w s Q) : le_support_weight w s (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h1 | h1
  exacts [h a h1, h' a h1]
theorem weighted_polynomial_relation_1.exi_106 {N : ℕ} {P : MvPolynomial σ R} (h : weighted_polynomial_relation_1 w N P) : weighted_polynomial_relation_1 w N (-P) :=
  fun a ha => h a (by simpa using ha)
theorem le_support_weight.exi_106 {s : ℕ} {P : MvPolynomial σ R} (h : le_support_weight w s P) : le_support_weight w s (-P) :=
  fun a ha => h a (by simpa using ha)
theorem weighted_polynomial_relation_1.smul {N : ℕ} {P : MvPolynomial σ R} (c : R) (h : weighted_polynomial_relation_1 w N P) : weighted_polynomial_relation_1 w N (c • P) := by
  intro a ha; apply h; rw [mem_support_iff] at ha ⊢; intro h0; apply ha; simp [coeff_smul, h0]
theorem le_support_weight.smul {s : ℕ} {P : MvPolynomial σ R} (c : R) (h : le_support_weight w s P) : le_support_weight w s (c • P) := by
  intro a ha; apply h; rw [mem_support_iff] at ha ⊢; intro h0; apply ha; simp [coeff_smul, h0]
theorem weighted_polynomial_relation_1.pol_100 {ι : Type*} {t : Finset ι} {N : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, weighted_polynomial_relation_1 w N (P i)) : weighted_polynomial_relation_1 w N (∑ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using weighted_polynomial_relation_1.exists_bounded_local_ideal_expansion N
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
theorem le_support_weight.pol_100 {ι : Type*} {t : Finset ι} {s : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, le_support_weight w s (P i)) : le_support_weight w s (∑ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using le_support_weight.exists_bounded_local_ideal_expansion s
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
theorem weighted_polynomial_relation_1.mul {N N' : ℕ} {P Q : MvPolynomial σ R} (h : weighted_polynomial_relation_1 w N P) (h' : weighted_polynomial_relation_1 w N' Q) :
    weighted_polynomial_relation_1 w (N + N') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact add_le_add (h b hb) (h' c hc)
theorem le_support_weight.mul {s s' : ℕ} {P Q : MvPolynomial σ R} (h : le_support_weight w s P) (h' : le_support_weight w s' Q) :
    le_support_weight w (s + s') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact add_le_add (h b hb) (h' c hc)
theorem weighted_polynomial_relation_1.witt_filtration_finset_prod {ι : Type*} {t : Finset ι} {N : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, weighted_polynomial_relation_1 w (N i) (P i)) : weighted_polynomial_relation_1 w (∑ i ∈ t, N i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (weighted_polynomial_relation_1.C (w := w) 0 (1 : R))
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem le_support_weight.witt_filtration_finset_prod {ι : Type*} {t : Finset ι} {s : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, le_support_weight w (s i) (P i)) : le_support_weight w (∑ i ∈ t, s i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (le_support_weight.box_parametrization_bot (w := w) (1 : MvPolynomial σ R))
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem weighted_relation_iff_degree_le (N : ℕ) (P : MvPolynomial σ R) : weighted_polynomial_relation_1 w N P ↔ weightedTotalDegree w P ≤ N := by
  simp [weighted_polynomial_relation_1, weightedTotalDegree, Finset.sup_le_iff]

namespace PolynomialRelations_4
variable (w) in
def exists_homogenization : MvPolynomial σ R →ₐ[R] (MvPolynomial σ R)[X] :=
  aeval fun v => Polynomial.C (X v) * Polynomial.X ^ (w v)

theorem homogenization_monomial (a : σ →₀ ℕ) (c : R) :
    exists_homogenization w (monomial a c) = Polynomial.C (monomial a c) * Polynomial.X ^ Finsupp.weight w a := by
  classical
  rw [exists_homogenization, aeval_monomial, monomial_eq, Finsupp.weight_apply]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    map_mul, map_prod, map_pow, Polynomial.algebraMap_apply, algebraMap_eq, smul_eq_mul]
  rw [mul_assoc]; congr 3
  exact Finset.sum_congr rfl fun v _ => mul_comm _ _

theorem homogenization_coeff (P : MvPolynomial σ R) (j : ℕ) :
    (exists_homogenization w P).coeff j = weightedHomogeneousComponent w j P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Polynomial.finset_sum_coeff, weightedHomogeneousComponent_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [homogenization_monomial, Polynomial.coeff_C_mul_X_pow]
  by_cases h : Finsupp.weight w a = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem zero_of_homogenization_zero {P : MvPolynomial σ R} (h : exists_homogenization w P = 0) : P = 0 := by
  classical
  ext a
  have h1 := congrArg (fun q => q.coeff (Finsupp.weight w a)) h
  simp only [homogenization_coeff, Polynomial.coeff_zero] at h1
  have := coeff_congr_1 a h1
  simpa [coeff_weightedHomogeneousComponent] using this

theorem nat_degree_homogenization {P : MvPolynomial σ R} (hP : P ≠ 0) :
    (exists_homogenization w P).natDegree = weightedTotalDegree w P := by
  classical
  have eva_108 : P.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image P.support (Finsupp.weight w) eva_108
  have htop : weightedTotalDegree w P = Finsupp.weight w a :=
    le_antisymm (Finset.sup_le hmax) (le_weightedTotalDegree w ha)
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [homogenization_coeff]
    exact weightedHomogeneousComponent_eq_zero _ _ hj
  · rw [homogenization_coeff, htop]
    intro h0
    have := coeff_congr_1 a h0
    simp [coeff_weightedHomogeneousComponent] at this
    exact (mem_support_iff.1 ha) this

theorem weighted_degree_iff_pow_dvd (s : ℕ) (P : MvPolynomial σ R) :
    le_support_weight w s P ↔ Polynomial.X ^ s ∣ exists_homogenization w P := by
  classical
  rw [Polynomial.X_pow_dvd_iff]
  constructor
  · intro h d hd
    rw [homogenization_coeff]
    apply weightedHomogeneousComponent_eq_zero'
    intro a ha hw
    have := h a ha
    omega
  · intro h a ha
    by_contra hlt
    push_neg at hlt
    have h2 := h _ hlt
    rw [homogenization_coeff] at h2
    have := coeff_congr_1 a h2
    simp [coeff_weightedHomogeneousComponent] at this
    exact (mem_support_iff.1 ha) this

open Classical in
theorem mem_supported_iff_complement_weight_zero (t : Set σ) (P : MvPolynomial σ R) :
    P ∈ supported R t ↔ weighted_polynomial_relation_1 (fun v => if v ∈ t then 0 else 1) 0 P := by
  rw [mem_supported]
  constructor
  · intro h a ha
    rw [Nat.le_zero, Finsupp.weight_apply, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro v wed_100
    have : v ∈ t := h (Finset.mem_coe.2 ((mem_vars v).2 ⟨a, ha, wed_100⟩))
    simp [this]
  · intro h v wed_100
    obtain ⟨a, ha, hva⟩ := (mem_vars v).1 (Finset.mem_coe.1 wed_100)
    by_contra hvt
    have h1 := h a ha
    rw [Nat.le_zero, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at h1
    have h2 := h1 v hva
    simp [hvt] at h2
    exact (Finsupp.mem_support_iff.1 hva) h2
end PolynomialRelations_4

theorem weighted_total_degree_mul [IsDomain R] {P Q : MvPolynomial σ R} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    weightedTotalDegree w (P * Q) = weightedTotalDegree w P + weightedTotalDegree w Q := by
  rw [← nat_degree_homogenization (mul_ne_zero hP hQ), ← nat_degree_homogenization hP, ← nat_degree_homogenization hQ, map_mul]
  exact Polynomial.natDegree_mul (fun h => hP (zero_of_homogenization_zero h)) (fun h => hQ (zero_of_homogenization_zero h))
theorem weighted_polynomial_relation_1.integral_condition_of_dvd [IsDomain R] {N : ℕ} {P Q : MvPolynomial σ R} (h : weighted_polynomial_relation_1 w N P) (hP : P ≠ 0)
    (hd : Q ∣ P) : weighted_polynomial_relation_1 w N Q := by
  obtain ⟨S, rfl⟩ := hd
  have hQ : Q ≠ 0 := left_ne_zero_of_mul hP
  have hS : S ≠ 0 := right_ne_zero_of_mul hP
  rw [weighted_relation_iff_degree_le] at h ⊢
  rw [weighted_total_degree_mul hQ hS] at h
  omega
theorem le_support_weight.cancel_nonzero_differentiable_factor [IsDomain R] {s : ℕ} {P U : MvPolynomial σ R} (h : le_support_weight w s (U * P))
    (hU : constantCoeff U ≠ 0) : le_support_weight w s P := by
  rw [weighted_degree_iff_pow_dvd] at h ⊢
  rw [map_mul] at h
  refine Prime.pow_dvd_of_dvd_mul_left Polynomial.prime_X s ?_ h
  rw [Polynomial.X_dvd_iff, homogenization_coeff]
  intro h0
  have := coeff_congr_1 0 h0
  apply hU
  simpa [constantCoeff_eq, coeff_weightedHomogeneousComponent] using this
theorem mem_supported_of_dvd [IsDomain R] {t : Set σ} {P Q : MvPolynomial σ R} (h : P ∈ supported R t)
    (hP : P ≠ 0) (hd : Q ∣ P) : Q ∈ supported R t := by
  rw [mem_supported_iff_complement_weight_zero] at h ⊢
  exact h.integral_condition_of_dvd hP hd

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
theorem monotone_weight_filtration (u : σ → ℤ) : Monotone (weighted_polynomial_filtration_1 R u).F := fun x y hxy P hP =>
  mem_weight_filtration_iff_1.2 fun a ha => (mem_weight_filtration_iff_1.1 hP a ha).trans hxy
theorem constant_mem_weight_zero_2 (u : σ → ℤ) (c : R) : C c ∈ (weighted_polynomial_filtration_1 R u).F 0 :=
  mem_weight_filtration_iff_1.2 fun a ha => by rw [eq_zero_of_mem_constant_support ha]; simp
theorem variable_mem_weighted_polynomial_filtration (u : σ → ℤ) (v : σ) : X v ∈ (weighted_polynomial_filtration_1 R u).F (u v) :=
  mem_weight_filtration_iff_1.2 fun a ha => by rw [support_variable_eq_single ha, weight_single_one_1]
theorem weight_int_cast (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v : ℤ)) a = (Finsupp.weight w a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul]
theorem mem_weighted_filtration_iff {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ (weighted_polynomial_filtration_1 R fun v => (w v : ℤ)).F N ↔ weighted_polynomial_relation_1 w N P := by
  rw [mem_weight_filtration_iff_1]
  refine forall₂_congr fun a _ => ?_
  rw [weight_int_cast, Nat.cast_le]
theorem mem_neg_filtration_iff {s : ℕ} {P : MvPolynomial σ R} :
    P ∈ (weighted_polynomial_filtration_1 R fun v => -(w v : ℤ)).F (-s) ↔ le_support_weight w s P := by
  rw [mem_weight_filtration_iff_1]
  refine forall₂_congr fun a _ => ?_
  have : Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
    rw [← weight_int_cast]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
  rw [this, neg_le_neg_iff, Nat.cast_le]

theorem Mri_100.pow {S : Type*} [CommRing S] (Φ : Mri_100 S) {x : ℤ} {a : S} (h : a ∈ Φ.F x) (r : ℕ) :
    a ^ r ∈ Φ.F (r * x) := by
  induction r with
  | zero => simpa using Φ.one
  | succ r ih =>
    have := Φ.mul ih h
    rw [pow_succ]
    convert this using 2
    push_cast; ring
theorem Mri_100.witt_filtration_finset_prod {S ι : Type*} [CommRing S] (Φ : Mri_100 S) {t : Finset ι} {x : ι → ℤ} {a : ι → S}
    (h : ∀ i ∈ t, a i ∈ Φ.F (x i)) : ∏ i ∈ t, a i ∈ Φ.F (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
theorem Mri_100.power_series_condition_map {S : Type*} [CommRing S] (Φ : Mri_100 S) (c : ℤ) : (c : S) ∈ Φ.F 0 := by
  rw [← zsmul_one]
  exact AddSubgroup.zsmul_mem _ Φ.one c

namespace PolynomialRelations_4
theorem Mri_100.term {S : Type*} [CommRing S] [Algebra R S] (Φ : Mri_100 S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (a : σ →₀ ℕ) (ha : a ∈ P.support) :
    algebraMap R S (AddMonoidAlgebra.coeff P a) * ∏ i ∈ a.support, g i ^ a i ∈ Φ.F (Finsupp.weight u a) := by
  have h2 : ∏ i ∈ a.support, g i ^ a i ∈ Φ.F (∑ i ∈ a.support, (a i : ℤ) * u i) :=
    MultivariatePolynomial_2.Mri_100.witt_filtration_finset_prod Φ fun i hi => MultivariatePolynomial_2.Mri_100.pow Φ (hg i ((mem_vars i).2 ⟨a, ha, hi⟩)) (a i)
  have := Φ.mul (hR (AddMonoidAlgebra.coeff P a)) h2
  rw [zero_add] at this
  convert this using 2
  simp [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
end PolynomialRelations_4

theorem Mri_100.eval_mem_complexity_filtration {S : Type*} [CommRing S] [Algebra R S] (Φ : Mri_100 S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (hP : ∀ a ∈ P.support, Finsupp.weight u a = x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun a ha => ?_
  rw [← hP a ha]
  exact PolynomialRelations_4.Mri_100.term Φ hR u g P hg a ha
theorem Mri_100.aeval_mem_complexity_filtration {S : Type*} [CommRing S] [Algebra R S] (Φ : Mri_100 S) (hm : Monotone Φ.F)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (hP : ∀ a ∈ P.support, Finsupp.weight u a ≤ x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun a ha => ?_
  exact hm (hP a ha) (PolynomialRelations_4.Mri_100.term Φ hR u g P hg a ha)

end MultivariatePolynomial_2
