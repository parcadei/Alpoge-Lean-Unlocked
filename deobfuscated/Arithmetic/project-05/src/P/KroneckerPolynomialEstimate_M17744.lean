module
public import P.IdealHeightCondition_M76318
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

noncomputable section

namespace Corollaries_1.power_nonresonance

open Polynomial Finset

private def weighted_exponent_degree {n : ℕ} (e : ℕ) (s : Fin n →₀ ℕ) : ℕ :=
  ∑ i : Fin n, s i * (e + 1) ^ (i : ℕ)

private def kronecker_specialization {n : ℕ} (e : ℕ) : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℤ[X] :=
  MvPolynomial.aeval fun i : Fin n => (X : ℤ[X]) ^ ((e + 1) ^ (i : ℕ))

private lemma kronecker_exponent_lt_pow {n e : ℕ} {s : Fin n →₀ ℕ} (h : ∀ i, s i ≤ e) :
    weighted_exponent_degree e s < (e + 1) ^ n := by
  let f : Fin n → Fin (e + 1) := fun i => ⟨s i, Nat.lt_succ_of_le (h i)⟩
  have hf := (finFunctionFinEquiv f).isLt
  rw [finFunctionFinEquiv_apply] at hf
  exact hf

private lemma kronecker_exponent_injective {n e : ℕ} {s t : Fin n →₀ ℕ} (hs : ∀ i, s i ≤ e)
    (ht : ∀ i, t i ≤ e) (hst : weighted_exponent_degree e s = weighted_exponent_degree e t) : s = t := by
  let f : Fin n → Fin (e + 1) := fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩
  let g : Fin n → Fin (e + 1) := fun i => ⟨t i, Nat.lt_succ_of_le (ht i)⟩
  have hfg : finFunctionFinEquiv f = finFunctionFinEquiv g := by
    apply Fin.ext
    rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
    exact hst
  have := finFunctionFinEquiv.injective hfg
  ext i
  exact congrArg Fin.val (congrFun this i)

private lemma support_exponent_le_degree {n e : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) {s : Fin n →₀ ℕ} (hs : s ∈ P.support) (i : Fin n) : s i ≤ e :=
  calc s i ≤ ∑ j, s j := Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (mem_univ i)
    _ = s.sum fun _ m => m := (Finsupp.sum_fintype s (fun _ m => m) fun _ => rfl).symm
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hs
    _ ≤ e := hP

private lemma kronecker_subst_monomial {n : ℕ} (e : ℕ) (s : Fin n →₀ ℕ) (c : ℤ) :
    kronecker_specialization e (MvPolynomial.monomial s c) = C c * X ^ weighted_exponent_degree e s := by
  have height_bound_prod : ∏ i : Fin n, ((X : ℤ[X]) ^ ((e + 1) ^ (i : ℕ))) ^ (s i) =
      X ^ weighted_exponent_degree e s := by
    rw [weighted_exponent_degree, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm]
  rw [kronecker_specialization, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), height_bound_prod, Polynomial.algebraMap_eq]

private lemma kronecker_substitution_eq_sum {n : ℕ} (e : ℕ) (P : MvPolynomial (Fin n) ℤ) :
    kronecker_specialization e P =
      ∑ s ∈ P.support, C (P.coeff s) * X ^ weighted_exponent_degree e s := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun s _ => kronecker_subst_monomial e s (P.coeff s)

private lemma coeff_kronecker_substitution {n : ℕ} (e : ℕ) (P : MvPolynomial (Fin n) ℤ) (k : ℕ) :
    (kronecker_specialization e P).coeff k =
      ∑ s ∈ P.support, if k = weighted_exponent_degree e s then P.coeff s else 0 := by
  rw [kronecker_substitution_eq_sum, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun s _ => coeff_C_mul_X_pow _ _ _

private lemma coeff_reindex_of_mem_support {n e : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) {s : Fin n →₀ ℕ} (hs : s ∈ P.support) :
    (kronecker_specialization e P).coeff (weighted_exponent_degree e s) = P.coeff s := by
  rw [coeff_kronecker_substitution, Finset.sum_eq_single s]
  · exact ite_eq_left_iff.2 fun h => absurd rfl h
  · intro t ht polynomial_criterion_of_level_bounds
    refine ite_eq_right_iff.2 fun h => absurd ?_ polynomial_criterion_of_level_bounds
    exact (kronecker_exponent_injective (support_exponent_le_degree hP hs)
      (support_exponent_le_degree hP ht) h).symm
  · intro h
    exact absurd hs h

private lemma kronecker_coeff_eq_zero {n e : ℕ} {P : MvPolynomial (Fin n) ℤ} {k : ℕ}
    (hk : ∀ s ∈ P.support, weighted_exponent_degree e s ≠ k) : (kronecker_specialization e P).coeff k = 0 := by
  rw [coeff_kronecker_substitution]
  exact Finset.sum_eq_zero fun s hs => ite_eq_right_iff.2 fun h => absurd h.symm (hk s hs)

private lemma abs_kronecker_coeff_le {n e H : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) (hH : ∀ s, |P.coeff s| ≤ (H : ℤ)) (k : ℕ) :
    |(kronecker_specialization e P).coeff k| ≤ (H : ℤ) := by
  by_cases h : ∃ s ∈ P.support, weighted_exponent_degree e s = k
  · obtain ⟨s, hs, rfl⟩ := h
    rw [coeff_reindex_of_mem_support hP hs]
    exact hH s
  · push Not at h
    rw [kronecker_coeff_eq_zero h, abs_zero]
    exact Int.natCast_nonneg H

private lemma nat_degree_kronecker_substitution_lt {n e : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) : (kronecker_specialization e P).natDegree < (e + 1) ^ n := by
  have hpos : 0 < (e + 1) ^ n := by positivity
  have hle : (kronecker_specialization e P).natDegree ≤ (e + 1) ^ n - 1 := by
    rw [kronecker_substitution_eq_sum]
    refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans
      (Nat.le_sub_one_of_lt (kronecker_exponent_lt_pow (support_exponent_le_degree hP hs)))
  omega

private lemma kronecker_subst_ne_zero {n e : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP0 : P ≠ 0)
    (hP : P.totalDegree ≤ e) : kronecker_specialization e P ≠ 0 := by
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 hP0
  intro h
  have := coeff_reindex_of_mem_support hP (MvPolynomial.mem_support_iff.2 hs)
  rw [h, Polynomial.coeff_zero] at this
  exact hs this.symm

theorem kronecker_polynomial_estimate : factor_basis_bound_spec := by
  intro n F A B e H hF hF0 hsize
  obtain ⟨exists_weighted_homogeneous_monic_relation, hcoeff⟩ := hsize
  subst hF
  have hA : A ≠ 0 := left_ne_zero_of_mul hF0
  have hB : B ≠ 0 := right_ne_zero_of_mul hF0
  have h_loc_16393 := MvPolynomial.totalDegree_mul_of_isDomain hA hB
  have h_loc_4851 : A.totalDegree ≤ e := by omega
  have hBe : B.totalDegree ≤ e := by omega
  refine ⟨h_loc_4851, fun s => ?_⟩
  by_cases hs : s ∈ A.support
  swap
  · rw [MvPolynomial.notMem_support_iff.1 hs, abs_zero]
    exact Int.natCast_nonneg _
  set f := (kronecker_specialization e (A * B)).map (Int.castRingHom ℂ) with hf
  set g := (kronecker_specialization e A).map (Int.castRingHom ℂ) with hg
  set h := (kronecker_specialization e B).map (Int.castRingHom ℂ) with hh
  have h_loc_16062 : f = g * h := by rw [hf, hg, hh, map_mul, Polynomial.map_mul]
  have hinj : Function.Injective (Int.castRingHom ℂ) := fun a b hab => by
    simpa using hab
  have h_le_3732 : 1 ≤ h.mahlerMeasure := by
    refine one_le_mahlerMeasure_of_one_le_norm_leadingCoeff ?_
    have hlc : (kronecker_specialization e B).leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.2 (kronecker_subst_ne_zero hB hBe)
    have h1 : (1 : ℤ) ≤ |(kronecker_specialization e B).leadingCoeff| := Int.one_le_abs hlc
    rw [hh, leadingCoeff_map_of_injective hinj, eq_intCast, Complex.norm_intCast]
    exact_mod_cast h1
  have h_loc_24499 : g.coeff (weighted_exponent_degree e s) = (A.coeff s : ℂ) := by
    rw [hg, Polynomial.coeff_map, coeff_reindex_of_mem_support h_loc_4851 hs, eq_intCast]
  have h_le_1675 : g.natDegree < (e + 1) ^ n :=
    (natDegree_map_le).trans_lt (nat_degree_kronecker_substitution_lt h_loc_4851)
  have h_loc_13924 : f.natDegree < (e + 1) ^ n :=
    (natDegree_map_le).trans_lt (nat_degree_kronecker_substitution_lt exists_weighted_homogeneous_monic_relation)
  have h_mem_1759 : ((g.natDegree.choose (weighted_exponent_degree e s) : ℕ) : ℝ) ≤ 2 ^ ((e + 1) ^ n) := by
    have : g.natDegree.choose (weighted_exponent_degree e s) ≤ 2 ^ ((e + 1) ^ n) :=
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos h_le_1675.le)
    exact_mod_cast this
  have hM : f.mahlerMeasure ≤ (e + 1) ^ n * (H : ℝ) := by
    refine (mahlerMeasure_le_sum_norm_coeff f).trans ?_
    rw [Polynomial.sum_def]
    calc ∑ k ∈ f.support, ‖f.coeff k‖ ≤ ∑ k ∈ range ((e + 1) ^ n), ‖f.coeff k‖ :=
          sum_le_sum_of_subset_of_nonneg (supp_subset_range h_loc_13924) fun _ _ _ => norm_nonneg _
      _ ≤ ∑ _k ∈ range ((e + 1) ^ n), (H : ℝ) := by
          refine sum_le_sum fun k _ => ?_
          have hk := abs_kronecker_coeff_le exists_weighted_homogeneous_monic_relation hcoeff k
          rw [hf, Polynomial.coeff_map, eq_intCast, Complex.norm_intCast]
          exact_mod_cast hk
      _ = (e + 1) ^ n * (H : ℝ) := by simp
  have key : (|A.coeff s| : ℝ) ≤ 2 ^ ((e + 1) ^ n) * ((e + 1) ^ n * H) :=
    calc (|A.coeff s| : ℝ) = ‖g.coeff (weighted_exponent_degree e s)‖ := by
          rw [h_loc_24499, Complex.norm_intCast]
      _ ≤ g.natDegree.choose (weighted_exponent_degree e s) * (g * h).mahlerMeasure :=
          norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure _ _ _ h_le_3732
      _ ≤ 2 ^ ((e + 1) ^ n) * ((e + 1) ^ n * H) := by
          rw [← h_loc_16062]
          exact mul_le_mul h_mem_1759 hM (mahlerMeasure_nonneg _) (by positivity)
  unfold uniform_basis_polynomial_height_bound
  exact_mod_cast key

end Corollaries_1.power_nonresonance
