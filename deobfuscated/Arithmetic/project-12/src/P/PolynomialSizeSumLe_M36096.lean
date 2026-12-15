module

public import P.MvPolynomialRelationCondition_M70657

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Pol_100
open MvPolynomial

namespace alg_of_size_of_scaled_root

def iterated_polynomial_size {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem polynomial_size_eq_sum_of_support_subset_2 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    iterated_polynomial_size P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [mem_support_iff, not_not] at ha; simp [ha]

theorem nested_polynomial_size_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) : iterated_polynomial_size (P + Q) ≤ iterated_polynomial_size P + iterated_polynomial_size Q := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset_2 (P + Q) support_add, polynomial_size_eq_sum_of_support_subset_2 P Finset.subset_union_left,
    polynomial_size_eq_sum_of_support_subset_2 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact Int.natAbs_add_le _ _

theorem polynomial_size_sum_le_1 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    iterated_polynomial_size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, iterated_polynomial_size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterated_polynomial_size]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (nested_polynomial_size_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem polynomial_size_monomial_le_1 {σ : Type} (m : σ →₀ ℕ) (r : ℤ) : iterated_polynomial_size (monomial m r) ≤ r.natAbs := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset_2 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem nested_polynomial_size_mul_le {σ : Type} (P Q : MvPolynomial σ ℤ) : iterated_polynomial_size (P * Q) ≤ iterated_polynomial_size P * iterated_polynomial_size Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (polynomial_size_sum_le_1 _ _).trans ?_
  rw [iterated_polynomial_size, iterated_polynomial_size, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => (polynomial_size_sum_le_1 _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [monomial_mul_monomial, ← Int.natAbs_mul]
  exact polynomial_size_monomial_le_1 _ _

theorem polynomial_size_pow_le {σ : Type} (P : MvPolynomial σ ℤ) (k : ℕ) : iterated_polynomial_size (P ^ k) ≤ iterated_polynomial_size P ^ k := by
  induction k with
  | zero =>
    have h := polynomial_size_monomial_le_1 (0 : σ →₀ ℕ) 1
    rwa [monomial_zero', C_1] at h
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (nested_polynomial_size_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

theorem polynomial_size_rename_le_1 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    iterated_polynomial_size (rename f P) ≤ iterated_polynomial_size P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (polynomial_size_sum_le_1 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [rename_monomial]
  exact polynomial_size_monomial_le_1 _ _

def ideal_height_bound_of_extension {τ : Type} (c : MvPolynomial τ ℤ) (W : Polynomial (MvPolynomial τ ℤ)) : MvPolynomial (Option τ) ℤ :=
  ∑ k ∈ Finset.range (W.natDegree + 1), rename some (W.coeff k * c ^ k) * X none ^ k

theorem hahn_series_scaled_eval {τ K : Type} [Field K] (y : τ → K) (c : MvPolynomial τ ℤ) (W : Polynomial (MvPolynomial τ ℤ))
    (x : K) : aeval (fun o : Option τ => o.elim x y) (ideal_height_bound_of_extension c W) = W.eval₂ (aeval y).toRingHom (aeval y c * x) := by
  rw [ideal_height_bound_of_extension, Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, map_pow, aeval_rename, aeval_X, mul_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [mul_assoc]
  rfl

theorem option_equiv_left_rename_some_1 {τ : Type} (p : MvPolynomial τ ℤ) :
    optionEquivLeft ℤ τ (rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem extension_polynomial_ne_zero_of_monic {τ : Type} {c : MvPolynomial τ ℤ} {W : Polynomial (MvPolynomial τ ℤ)} (hc : c ≠ 0)
    (hW : W.Monic) : ideal_height_bound_of_extension c W ≠ 0 := by
  intro h
  have h' := congrArg (fun R => (optionEquivLeft ℤ τ R).coeff W.natDegree) h
  simp only [ideal_height_bound_of_extension, map_sum, map_mul (optionEquivLeft ℤ τ), map_pow (optionEquivLeft ℤ τ),
    option_equiv_left_rename_some_1, optionEquivLeft_X_none, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    map_zero, Polynomial.coeff_zero, Finset.sum_ite_eq, Finset.mem_range, lt_add_one, ite_true,
    hW.coeff_natDegree, one_mul] at h'
  exact pow_ne_zero _ hc h'

theorem extension_polynomial_size_bound {τ : Type} {s : ℕ} {c : MvPolynomial τ ℤ} {W : Polynomial (MvPolynomial τ ℤ)}
    (hc : Bounded_1 s c) (hW : height_polynomial_bound s W) : Bounded_1 ((s + 2) ^ 2) (ideal_height_bound_of_extension c W) := by
  have hd := hW.1
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    have hk : k ≤ s := by rw [Finset.mem_range] at hk; omega
    have h1 := (hW.2 k).1
    have h2 : (c ^ k).totalDegree ≤ k * s := (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hc.1)
    calc (rename some (W.coeff k * c ^ k) * X none ^ k).totalDegree
        ≤ (rename some (W.coeff k * c ^ k)).totalDegree + (X (none : Option τ) ^ k : MvPolynomial _ ℤ).totalDegree :=
          totalDegree_mul _ _
      _ ≤ (W.coeff k).totalDegree + (c ^ k).totalDegree + k := by
          rw [totalDegree_X_pow]
          exact Nat.add_le_add_right ((totalDegree_rename_le _ _).trans (totalDegree_mul _ _)) _
      _ ≤ (s + 2) ^ 2 := by nlinarith
  · have h_loc_5629 : ∀ k ∈ Finset.range (W.natDegree + 1),
        iterated_polynomial_size (rename some (W.coeff k * c ^ k) * X none ^ k) ≤ 2 ^ s * 2 ^ (s * s) := by
      intro k hk
      have hk : k ≤ s := by rw [Finset.mem_range] at hk; omega
      have hX : iterated_polynomial_size (X (none : Option τ) ^ k : MvPolynomial _ ℤ) ≤ 1 := by
        rw [X_pow_eq_monomial]
        exact polynomial_size_monomial_le_1 _ _
      calc iterated_polynomial_size (rename some (W.coeff k * c ^ k) * X none ^ k)
          ≤ iterated_polynomial_size (W.coeff k) * iterated_polynomial_size c ^ k * 1 :=
            (nested_polynomial_size_mul_le _ _).trans (Nat.mul_le_mul ((polynomial_size_rename_le_1 _ _).trans
              ((nested_polynomial_size_mul_le _ _).trans (Nat.mul_le_mul_left _ (polynomial_size_pow_le _ _)))) hX)
        _ ≤ 2 ^ s * (2 ^ s) ^ s := by
            rw [mul_one]
            exact Nat.mul_le_mul (hW.2 k).2 ((Nat.pow_le_pow_left hc.2 k).trans
              (Nat.pow_le_pow_right (by positivity) hk))
        _ = 2 ^ s * 2 ^ (s * s) := by rw [← pow_mul]
    have hsum := (polynomial_size_sum_le_1 _ _).trans (Finset.sum_le_sum h_loc_5629)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    have hs : W.natDegree + 1 ≤ 2 ^ (s + 1) := (Nat.lt_two_pow_self).le.trans' (by omega)
    calc iterated_polynomial_size (ideal_height_bound_of_extension c W) ≤ (W.natDegree + 1) * (2 ^ s * 2 ^ (s * s)) := hsum
      _ ≤ 2 ^ (s + 1) * (2 ^ s * 2 ^ (s * s)) := Nat.mul_le_mul_right _ hs
      _ = 2 ^ (s + 1 + s + s * s) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ ((s + 2) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end alg_of_size_of_scaled_root

open alg_of_size_of_scaled_root in
theorem alg_of_size_of_scaled_root_proof : alg_of_size_of_scaled_root := by
  intro τ K _ y s c W x hc h_mem_2362 hW h_le_6269 scaled_root_bound
  have hc0 : c ≠ 0 := fun h => h_mem_2362 (by rw [h, map_zero])
  exact ⟨ideal_height_bound_of_extension c W, extension_polynomial_ne_zero_of_monic hc0 hW, extension_polynomial_size_bound hc h_le_6269, by rw [hahn_series_scaled_eval, scaled_root_bound]⟩

end w_arith.V.EffectiveForm_1.Pol_100
