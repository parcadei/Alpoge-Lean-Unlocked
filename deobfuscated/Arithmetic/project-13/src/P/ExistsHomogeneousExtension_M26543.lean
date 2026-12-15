import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.Div

section

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial

def bivariate_coordinate_polynomial {K : Type} [Field K] {q : ℕ} (g₀ : K) (θ : Fin q → K) (v : Fin q) :
    MvPolynomial (Fin 2) K :=
  C g₀ * ∏ w ∈ Finset.univ.erase v, (X 1 - C (θ w) * X 0)

def polynomial_atlas_condition : Prop :=
  ∀ (K : Type) [Field K] (q C N : ℕ) (g₀ : K) (θ : Fin q → K), 1 ≤ q → g₀ ≠ 0 →
      Function.Injective θ → q * C ≤ N →
    ∀ P : MvPolynomial (Fin 2) K, P.IsHomogeneous N →
      ∃ h : Fin q → MvPolynomial (Fin 2) K, (∀ v, (h v).IsHomogeneous (N - (q - 1) * C)) ∧
        P = ∑ v, h v * bivariate_coordinate_polynomial g₀ θ v ^ C

end w_arith.ridout_form_condition

end

end

section

noncomputable section
namespace w_arith.ridout_form_condition

open Finset

section OneVariable

open Polynomial

variable {K : Type} [Field K]

theorem exists_bounded_degree_product_expansion {q : ℕ} (e N : ℕ) (θ : Fin q → K) (v₀ : Fin q)
    (hθ : Function.Injective θ) (hN : q * e ≤ N) (p : K[X]) (hp : p.natDegree ≤ N) :
    ∃ r : Fin q → K[X], (∀ v, (r v).natDegree ≤ N - (q - 1) * e) ∧
      p = ∑ v, r v * ∏ w ∈ univ.erase v, (X - C (θ w)) ^ e := by
  classical
  have : Nonempty (Fin q) := ⟨v₀⟩
  have hq : 1 ≤ q := Fin.pos v₀
  have h_loc_5649 : (q - 1) * e + e = q * e := by
    conv_rhs => rw [show q = (q - 1) + 1 by omega]
    ring
  set L : Fin q → K[X] := fun w => (X - C (θ w)) ^ e
  have h_monic_17 : ∀ w, (L w).Monic := fun w => (monic_X_sub_C _).pow _
  have h_loc_20457 : ∀ w, (L w).natDegree = e := fun w => by simp [L]
  have hcop : Pairwise (Function.onFun IsCoprime L) := fun a b hab =>
    (pairwise_coprime_X_sub_C hθ hab).pow
  obtain ⟨μ, hμ⟩ := exists_sum_eq_one_iff_pairwise_coprime'.mpr hcop
  set f : Fin q → K[X] := fun v => ∏ w ∈ univ.erase v, L w
  have hμ' : ∑ v, μ v * f v = 1 := by simpa [f, Finset.compl_singleton] using hμ
  have h_monic_48 : ∀ v, (f v).Monic := fun v => monic_prod_of_monic _ _ fun w _ => h_monic_17 w
  have h_loc_13924 : ∀ v, (f v).natDegree = (q - 1) * e := fun v => by
    rw [natDegree_prod_of_monic _ _ fun w _ => h_monic_17 w]
    simp [h_loc_20457, Finset.card_erase_of_mem]
  have hF : ∀ v, L v * f v = ∏ w, L w := fun v => Finset.mul_prod_erase _ _ (mem_univ v)
  set R : Fin q → K[X] := fun v => (p * μ v) %ₘ L v
  set Q : Fin q → K[X] := fun v => (p * μ v) /ₘ L v
  set S : K[X] := (∑ v, Q v) * L v₀
  set r : Fin q → K[X] := fun v => R v + if v = v₀ then S else 0
  have hsum : p = ∑ v, r v * f v := by
    calc p = p * ∑ v, μ v * f v := by rw [hμ', mul_one]
      _ = ∑ v, (p * μ v) * f v := by
            rw [Finset.mul_sum]
            simp only [mul_assoc]
      _ = ∑ v, (R v + L v * Q v) * f v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [modByMonic_add_div]
      _ = ∑ v, R v * f v + (∑ v, Q v) * ∏ w, L w := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← hF v]; ring
      _ = ∑ v, r v * f v := by
            simp only [r, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
              Finset.sum_ite_eq', mem_univ, ite_true, S, ← hF v₀]
            ring
  have h_loc_23105 : ∀ v, (R v).natDegree + (q - 1) * e ≤ N := fun v => by
    by_cases h0 : R v = 0
    · rw [h0, natDegree_zero]; omega
    · have := natDegree_lt_natDegree h0 (degree_modByMonic_lt (p * μ v) (h_monic_17 v))
      rw [h_loc_20457] at this
      omega
  refine ⟨r, fun v => ?_, hsum⟩
  by_cases wed_100 : v = v₀
  · subst wed_100
    have h_mem_588 : r v * f v = p - ∑ w ∈ univ.erase v, R w * f w := by
      rw [eq_sub_iff_add_eq]
      conv_rhs => rw [hsum]
      rw [← Finset.add_sum_erase _ _ (mem_univ v)]
      congr 1
      refine Finset.sum_congr rfl fun w hw => ?_
      simp [r, Finset.ne_of_mem_erase hw]
    have hle : (r v * f v).natDegree ≤ N := by
      rw [h_mem_588]
      refine (natDegree_sub_le _ _).trans (max_le hp ?_)
      refine natDegree_sum_le_of_forall_le _ _ fun w _ => ?_
      exact (natDegree_mul_le).trans (by rw [h_loc_13924]; exact h_loc_23105 w)
    by_cases h0 : r v = 0
    · rw [h0, natDegree_zero]; exact Nat.zero_le _
    · rw [natDegree_mul h0 (h_monic_48 v).ne_zero, h_loc_13924] at hle
      omega
  · have : r v = R v := by simp [r, wed_100]
    rw [this]
    have := h_loc_23105 v
    omega

end OneVariable

open MvPolynomial

variable {K : Type} [Field K]

def atlas_endomorphism : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  aeval ![1, Polynomial.X]

def exists_homogeneous_extension (M : ℕ) : Polynomial K →ₗ[K] MvPolynomial (Fin 2) K where
  toFun p := ∑ i ∈ range (M + 1), C (p.coeff i) * X 0 ^ (M - i) * X 1 ^ i
  map_add' p p' := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c p := by simp [Finset.mul_sum, smul_eq_C_mul, mul_assoc]

theorem homogenization_eq_sum_1 (M : ℕ) (p : Polynomial K) :
    exists_homogeneous_extension M p = ∑ i ∈ range (M + 1), C (p.coeff i) * X 0 ^ (M - i) * X 1 ^ i := rfl

theorem homogenize_is_homogeneous (M : ℕ) (p : Polynomial K) : (exists_homogeneous_extension M p).IsHomogeneous M := by
  rw [homogenization_eq_sum_1]
  refine IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi' : i ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have := ((isHomogeneous_C (Fin 2) (p.coeff i)).mul
      (isHomogeneous_X_pow (R := K) (0 : Fin 2) (M - i))).mul
    (isHomogeneous_X_pow (R := K) (1 : Fin 2) i)
  convert this using 1
  omega

theorem dehomogenize_homogeneous_extension {M : ℕ} {p : Polynomial K} (hp : p.natDegree ≤ M) :
    atlas_endomorphism (exists_homogeneous_extension M p) = p := by
  rw [homogenization_eq_sum_1, map_sum]
  conv_rhs => rw [p.as_sum_range' (M + 1) (Nat.lt_succ_of_le hp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [atlas_endomorphism, Polynomial.C_mul_X_pow_eq_monomial]

theorem nat_degree_atlas_endomorphism_le_1 (M : ℕ) (p : Polynomial K) :
    (atlas_endomorphism (exists_homogeneous_extension M p)).natDegree ≤ M := by
  rw [homogenization_eq_sum_1, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simpa [atlas_endomorphism, Polynomial.C_eq_algebraMap] using
    (Polynomial.natDegree_C_mul_X_pow_le (p.coeff i) i).trans hi'

theorem homogenize_dehomogenize {M : ℕ} {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous M) :
    exists_homogeneous_extension M (atlas_endomorphism P) = P := by
  classical
  conv_rhs => rw [P.as_sum]
  conv_lhs => rw [P.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : d 0 + d 1 = M := by
    have := hP (mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa [Fin.sum_univ_two] using this
  have h_loc_21642 : atlas_endomorphism (monomial d (P.coeff d)) =
      Polynomial.C (P.coeff d) * Polynomial.X ^ (d 1) := by
    simp [atlas_endomorphism, aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two,
        Polynomial.C_eq_algebraMap]
  rw [h_loc_21642, homogenization_eq_sum_1, Finset.sum_eq_single (d 1)]
  · simp only [Polynomial.coeff_C_mul_X_pow, ite_true]
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      show M - d 1 = d 0 by omega, mul_assoc]
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (mem_range.mpr (by omega)) h

theorem nat_degree_atlas_endomorphism_le {M : ℕ} {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous M) :
    (atlas_endomorphism P).natDegree ≤ M := by
  rw [← homogenize_dehomogenize hP]
  exact nat_degree_atlas_endomorphism_le_1 M _

theorem dehomogenize_lagrange_basis {q : ℕ} (g₀ : K) (θ : Fin q → K) (v : Fin q) :
    atlas_endomorphism (bivariate_coordinate_polynomial g₀ θ v) =
      Polynomial.C g₀ * ∏ w ∈ univ.erase v, (Polynomial.X - Polynomial.C (θ w)) := by
  simp [atlas_endomorphism, bivariate_coordinate_polynomial, map_prod, Polynomial.C_eq_algebraMap]

theorem lagrange_basis_is_homogeneous {q : ℕ} (g₀ : K) (θ : Fin q → K) (v : Fin q) :
    (bivariate_coordinate_polynomial g₀ θ v).IsHomogeneous (q - 1) := by
  have coefficient_linear_map_3 : ∀ w, (X 1 - C (θ w) * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 := fun w =>
    (isHomogeneous_X K 1).sub (by simpa using (isHomogeneous_C (Fin 2) (θ w)).mul
                                    (isHomogeneous_X K 0))
  have := (isHomogeneous_C (Fin 2) g₀).mul (IsHomogeneous.prod (univ.erase v)
      (fun w => X 1 - C (θ w) * X 0) (fun _ => 1) fun w _ => coefficient_linear_map_3 w)
  unfold bivariate_coordinate_polynomial
  convert this using 1
  simp [Finset.card_erase_of_mem]

theorem polynomial_coprimality_property : polynomial_atlas_condition := by
  intro K _ q e N g₀ θ hq hg₀ hθ hN P hP
  classical
  set v₀ : Fin q := ⟨0, hq⟩
  obtain ⟨r, hr, hsum⟩ := exists_bounded_degree_product_expansion e N θ v₀ hθ hN (atlas_endomorphism P)
    (nat_degree_atlas_endomorphism_le hP)
  set h : Fin q → MvPolynomial (Fin 2) K :=
    fun v => exists_homogeneous_extension (N - (q - 1) * e) (Polynomial.C (g₀ ^ e)⁻¹ * r v) with hh
  refine ⟨h, fun v => homogenize_is_homogeneous _ _, ?_⟩
  have exists_weighted_homogeneous_monic_relation : ∀ v, (Polynomial.C (g₀ ^ e)⁻¹ * r v).natDegree ≤ N - (q - 1) * e := fun v =>
    (Polynomial.natDegree_C_mul_le _ _).trans (hr v)
  have h_loc_15115 : (∑ v, h v * bivariate_coordinate_polynomial g₀ θ v ^ e).IsHomogeneous N := by
    refine IsHomogeneous.sum _ _ _ fun v _ => ?_
    have := (homogenize_is_homogeneous (N - (q - 1) * e) (Polynomial.C (g₀ ^ e)⁻¹ * r v)).mul
      ((lagrange_basis_is_homogeneous g₀ θ v).pow e)
    convert this using 1
    have : (q - 1) * e ≤ q * e := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    omega
  rw [← homogenize_dehomogenize hP, ← homogenize_dehomogenize h_loc_15115]
  congr 1
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have eva_108 : g₀ ^ e ≠ 0 := pow_ne_zero _ hg₀
  rw [map_mul, map_pow, hh, dehomogenize_homogeneous_extension (exists_weighted_homogeneous_monic_relation v), dehomogenize_lagrange_basis, mul_pow,
    Finset.prod_pow, ← Polynomial.C_pow, mul_comm (Polynomial.C (g₀ ^ e)⁻¹) (r v), mul_assoc,
    ← mul_assoc (Polynomial.C (g₀ ^ e)⁻¹), ← Polynomial.C_mul, inv_mul_cancel₀ eva_108, Polynomial.C_1,
    one_mul]

end w_arith.ridout_form_condition

end

end
