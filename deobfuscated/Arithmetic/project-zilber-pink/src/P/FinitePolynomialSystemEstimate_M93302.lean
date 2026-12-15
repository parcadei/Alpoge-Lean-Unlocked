import P.ExistsGluedResidueData_M36312

noncomputable section
namespace w_arith.AllDegreesForm_1
open MvPolynomial

variable {R : Type} [CommRing R] {r : ℕ}

private def affine_ratio_relations (R : Type) [CommRing R] (r k : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {p | ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0}
  add_mem' := by
    intro p q hp hq μ hμ
    simp [hp μ hμ, hq μ hμ]
  zero_mem' := by intro μ _; simp
  smul_mem' := by
    intro c p hp μ hμ
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
    rw [hp x.2 (by omega), mul_zero]

private lemma mem_filtration_iff_coeff_eq_zero {k : ℕ} {p : MvPolynomial (Fin r) R} :
    p ∈ affine_ratio_relations R r k ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0 := Iff.rfl

private lemma polynomial_congruence_iff_sub_mem {m : ℕ} {p q : MvPolynomial (Fin r) R} :
    polynomial_congruence m p q ↔ p - q ∈ affine_ratio_relations R r m := by
  simp only [polynomial_congruence, mem_filtration_iff_coeff_eq_zero, coeff_sub, sub_eq_zero]

private lemma affine_relations_antitone {k l : ℕ} (exists_compatible_local_transform : k ≤ l) : affine_ratio_relations R r l ≤ affine_ratio_relations R r k :=
  fun _ hp μ hμ => hp μ (lt_of_lt_of_le hμ exists_compatible_local_transform)

private lemma mem_affine_ratio_relations_zero (p : MvPolynomial (Fin r) R) : p ∈ affine_ratio_relations R r 0 :=
  fun _ hμ => absurd hμ (Nat.not_lt_zero _)

private lemma mul_mem_affine_ratio_relations {k l : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : p ∈ affine_ratio_relations R r k) (hq : q ∈ affine_ratio_relations R r l) : p * q ∈ affine_ratio_relations R r (k + l) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  rcases lt_or_ge x.1.degree k with h | h
  · rw [hp _ h, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private lemma variable_mem_affine_ratio_relations (i : Fin r) : (X i : MvPolynomial (Fin r) R) ∈ affine_ratio_relations R r 1 := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  exact coeff_zero_X i

private lemma constant_coeff_eq_zero_of_mem_ideal {p : MvPolynomial (Fin r) R} (hp : p ∈ affine_ratio_relations R r 1) :
    constantCoeff p = 0 :=
  hp 0 (by simp)

private lemma pow_mem_affine_relations {k : ℕ} {p : MvPolynomial (Fin r) R} (hp : p ∈ affine_ratio_relations R r k)
    (n : ℕ) : p ^ n ∈ affine_ratio_relations R r (n * k) := by
  induction n with
  | zero => simpa using mem_affine_ratio_relations_zero (1 : MvPolynomial (Fin r) R)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mul_mem_affine_ratio_relations ih hp

private lemma prod_pow_mem_filtration_3 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ affine_ratio_relations R r 1) (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j ∈ affine_ratio_relations R r (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mem_affine_ratio_relations_zero (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have h := pow_mem_affine_relations (hA j) (d j)
    rw [mul_one] at h
    exact mul_mem_affine_ratio_relations h ih

private lemma bind_mem_affine_relations {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ affine_ratio_relations R r 1) {k : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : p ∈ affine_ratio_relations R r k) : bind₁ A p ∈ affine_ratio_relations R r k := by
  rw [as_sum p, map_sum]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial]
  refine Ideal.mul_mem_left _ _ (affine_relations_antitone ?_ (prod_pow_mem_filtration_3 hA μ.support μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma pow_sub_pow_mem_succ {a x : MvPolynomial (Fin r) R}
    (ha : a ∈ affine_ratio_relations R r 1) (hx : x ∈ affine_ratio_relations R r 1) (hax : a - x ∈ affine_ratio_relations R r 2)
    (n : ℕ) : a ^ n - x ^ n ∈ affine_ratio_relations R r (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - x ^ (n + 1) = (a - x) * a ^ n + x * (a ^ n - x ^ n) := by ring
    rw [e]
    refine Ideal.add_mem _ (affine_relations_antitone ?_ (mul_mem_affine_ratio_relations hax (pow_mem_affine_relations ha n)))
      (affine_relations_antitone ?_ (mul_mem_affine_ratio_relations hx ih)) <;> omega

private lemma prod_pow_sub_mem_succ {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ affine_ratio_relations R r 1) (h_le_5470 : ∀ j, A j - X j ∈ affine_ratio_relations R r 2)
    (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j - ∏ j ∈ s, X j ^ d j ∈ affine_ratio_relations R r (∑ j ∈ s, d j + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e : A j ^ d j * ∏ i ∈ s, A i ^ d i - X j ^ d j * ∏ i ∈ s, X i ^ d i =
        (A j ^ d j - X j ^ d j) * ∏ i ∈ s, A i ^ d i +
          X j ^ d j * (∏ i ∈ s, A i ^ d i - ∏ i ∈ s, X i ^ d i) := by ring
    rw [e]
    have h1 := pow_sub_pow_mem_succ (hA j) (variable_mem_affine_ratio_relations j) (h_le_5470 j) (d j)
    have h2 := pow_mem_affine_relations (variable_mem_affine_ratio_relations (R := R) j) (d j)
    rw [mul_one] at h2
    refine Ideal.add_mem _ (affine_relations_antitone ?_ (mul_mem_affine_ratio_relations h1 (prod_pow_mem_filtration_3 hA s d)))
      (affine_relations_antitone ?_ (mul_mem_affine_ratio_relations h2 ih)) <;> omega

private lemma bind_sub_mem_succ {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ affine_ratio_relations R r 1) (h_le_5470 : ∀ j, A j - X j ∈ affine_ratio_relations R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ affine_ratio_relations R r k) :
    bind₁ A p - p ∈ affine_ratio_relations R r (k + 1) := by
  rw [as_sum p, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial, monomial_eq, Finsupp.prod, ← mul_sub]
  refine Ideal.mul_mem_left _ _ (affine_relations_antitone ?_ (prod_pow_sub_mem_succ hA h_le_5470 _ μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma bind_sub_bind_mem_ideal {I : Ideal (MvPolynomial (Fin r) R)}
    {A B : Fin r → MvPolynomial (Fin r) R} (hAB : ∀ i, A i - B i ∈ I)
    (p : MvPolynomial (Fin r) R) : bind₁ A p - bind₁ B p ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact I.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, bind₁_X_right, bind₁_X_right,
      show bind₁ A p * A i - bind₁ B p * B i =
        (bind₁ A p - bind₁ B p) * A i + bind₁ B p * (A i - B i) by ring]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hAB i))

private def local_derivation_defect (A : Fin r → MvPolynomial (Fin r) R) : Module.End R (MvPolynomial (Fin r) R) :=
  1 - (bind₁ A).toLinearMap

private lemma local_difference_eq (A : Fin r → MvPolynomial (Fin r) R) (p : MvPolynomial (Fin r) R) :
    local_derivation_defect A p = p - bind₁ A p := rfl

private lemma defect_pow_mem_filtration {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ affine_ratio_relations R r 1) (h_le_5470 : ∀ j, A j - X j ∈ affine_ratio_relations R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ affine_ratio_relations R r k) (n : ℕ) :
    (local_derivation_defect A ^ n) p ∈ affine_ratio_relations R r (k + n) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, local_difference_eq, ← neg_sub, ← add_assoc]
    exact neg_mem (bind_sub_mem_succ hA h_le_5470 ih)

private def weighted_polynomial_atlas (A : Fin r → MvPolynomial (Fin r) R) (m : ℕ) (i : Fin r) :
    MvPolynomial (Fin r) R :=
  (∑ n ∈ Finset.range m, local_derivation_defect A ^ n) (X i)

private lemma inverse_approx_mem_filtration {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ affine_ratio_relations R r 1) (h_le_5470 : ∀ j, A j - X j ∈ affine_ratio_relations R r 2) (m : ℕ)
    (i : Fin r) : weighted_polynomial_atlas A m i ∈ affine_ratio_relations R r 1 := by
  rw [weighted_polynomial_atlas, LinearMap.sum_apply]
  exact Ideal.sum_mem _ fun n _ =>
    affine_relations_antitone (by omega) (defect_pow_mem_filtration hA h_le_5470 (variable_mem_affine_ratio_relations i) n)

private lemma bind_inverse_approx_sub_mem {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ affine_ratio_relations R r 1) (h_le_5470 : ∀ j, A j - X j ∈ affine_ratio_relations R r 2) (m : ℕ)
    (i : Fin r) : bind₁ A (weighted_polynomial_atlas A m i) - X i ∈ affine_ratio_relations R r m := by
  have key := mul_neg_geom_sum (local_derivation_defect A) m
  rw [show (1 : Module.End R (MvPolynomial (Fin r) R)) - local_derivation_defect A = (bind₁ A).toLinearMap from
    sub_sub_cancel _ _] at key
  have h := LinearMap.congr_fun key (X i)
  simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply, LinearMap.sub_apply,
    Module.End.one_apply] at h
  rw [weighted_polynomial_atlas, h, sub_sub_cancel_left]
  simpa using neg_mem (defect_pow_mem_filtration hA h_le_5470 (mem_affine_ratio_relations_zero (X i)) m)

private lemma bind_approx_inverse_sub_mem {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ affine_ratio_relations R r 1) (h_le_5470 : ∀ j, A j - X j ∈ affine_ratio_relations R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ A (bind₁ (weighted_polynomial_atlas A m) y) - y ∈ affine_ratio_relations R r m := by
  have h := bind_sub_bind_mem_ideal (A := fun i => bind₁ A (weighted_polynomial_atlas A m i)) (B := X)
    (bind_inverse_approx_sub_mem hA h_le_5470 m) y
  rwa [bind₁_X_left, AlgHom.id_apply, ← bind₁_bind₁] at h

private lemma mem_of_bind_mem {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ affine_ratio_relations R r 1) (h_le_5470 : ∀ j, A j - X j ∈ affine_ratio_relations R r 2) {m : ℕ}
    {x : MvPolynomial (Fin r) R} (hx : bind₁ A x ∈ affine_ratio_relations R r m) : x ∈ affine_ratio_relations R r m := by
  suffices ∀ k ≤ m, x ∈ affine_ratio_relations R r k from this m le_rfl
  intro k
  induction k with
  | zero => exact fun _ => mem_affine_ratio_relations_zero x
  | succ k ih =>
    intro hk
    have e : x = bind₁ A x - (bind₁ A x - x) := by ring
    rw [e]
    exact Ideal.sub_mem _ (affine_relations_antitone hk hx)
      (bind_sub_mem_succ hA h_le_5470 (ih (by omega)))

private lemma inverse_approx_bind_sub_mem {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ affine_ratio_relations R r 1) (h_le_5470 : ∀ j, A j - X j ∈ affine_ratio_relations R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ (weighted_polynomial_atlas A m) (bind₁ A y) - y ∈ affine_ratio_relations R r m := by
  refine mem_of_bind_mem hA h_le_5470 ?_
  rw [map_sub]
  exact bind_approx_inverse_sub_mem hA h_le_5470 m (bind₁ A y)

private def finite_polynomial_system_estimate (i₁ : Fin r) (a : Fin r → R) (j : Fin r) : MvPolynomial (Fin r) R :=
  X j - C (a j) * X i₁

private lemma bind_neg_cancel {i₁ : Fin r} {a : Fin r → R} (ha : a i₁ = 0)
    (η : MvPolynomial (Fin r) R) : bind₁ (finite_polynomial_system_estimate i₁ a) (bind₁ (finite_polynomial_system_estimate i₁ (-a)) η) = η := by
  rw [bind₁_bind₁]
  have e : (fun i => bind₁ (finite_polynomial_system_estimate i₁ a) (finite_polynomial_system_estimate i₁ (-a) i)) = X := by
    funext i
    simp only [finite_polynomial_system_estimate, map_sub, map_mul, bind₁_X_right, bind₁_C_right, Pi.neg_apply, ha,
      map_zero, zero_mul, sub_zero, map_neg]
    ring
  rw [e, bind₁_X_left, AlgHom.id_apply]

private lemma coordinate_mem_affine_relations (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    finite_polynomial_system_estimate i₁ a j ∈ affine_ratio_relations R r 1 :=
  Ideal.sub_mem _ (variable_mem_affine_ratio_relations j) (Ideal.mul_mem_left _ _ (variable_mem_affine_ratio_relations i₁))

private lemma aeval_pivot_eq_bind (i₁ : Fin r) (a : Fin r → R) (h : Fin r → MvPolynomial (Fin r) R)
    (η : MvPolynomial (Fin r) R) :
    aeval (pivot_coordinate_polynomial i₁ a h) η = bind₁ (finite_polynomial_system_estimate i₁ a) (bind₁ (fun i => X i + h i) η) := by
  rw [aeval_eq_bind₁, bind₁_bind₁]
  rfl

theorem exists_polynomial_inverse_for_pivot : arithmetic_polynomial_descent := by
  intro R _ r m i₁ a h ha hh
  set F : Fin r → MvPolynomial (Fin r) R := fun i => X i + h i with hF
  have h2 : ∀ i, h i ∈ affine_ratio_relations R r 2 := fun i => by simpa using polynomial_congruence_iff_sub_mem.1 (hh i)
  have h_mem_1992 : ∀ i, F i - X i ∈ affine_ratio_relations R r 2 := fun i => by simpa [hF] using h2 i
  have dimension_eq : ∀ i, F i ∈ affine_ratio_relations R r 1 := fun i =>
    Ideal.add_mem _ (variable_mem_affine_ratio_relations i) (affine_relations_antitone (by omega) (h2 i))
  have hΨ := inverse_approx_mem_filtration dimension_eq h_mem_1992 m
  refine ⟨fun i => bind₁ (weighted_polynomial_atlas F m) (finite_polynomial_system_estimate i₁ (-a) i), ⟨fun i => ⟨?_, ?_⟩, fun η => ⟨?_, ?_⟩⟩⟩
  · exact constant_coeff_eq_zero_of_mem_ideal (bind_mem_affine_relations hΨ (coordinate_mem_affine_relations i₁ (-a) i))
  · exact constant_coeff_eq_zero_of_mem_ideal (bind_mem_affine_relations (coordinate_mem_affine_relations i₁ a) (dimension_eq i))
  · have e := bind_neg_cancel (i₁ := i₁) (a := -a) (by simp [ha]) (bind₁ F η)
    rw [neg_neg] at e
    rw [polynomial_congruence_iff_sub_mem, aeval_pivot_eq_bind, aeval_eq_bind₁, ← bind₁_bind₁, ← hF, e]
    exact inverse_approx_bind_sub_mem dimension_eq h_mem_1992 m η
  · have key := bind_mem_affine_relations (coordinate_mem_affine_relations i₁ a)
      (bind_approx_inverse_sub_mem dimension_eq h_mem_1992 m (bind₁ (finite_polynomial_system_estimate i₁ (-a)) η))
    rw [map_sub, bind_neg_cancel ha] at key
    rw [polynomial_congruence_iff_sub_mem, aeval_pivot_eq_bind, aeval_eq_bind₁, ← bind₁_bind₁, ← hF]
    exact key

end w_arith.AllDegreesForm_1
