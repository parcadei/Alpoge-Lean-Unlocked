module

public import P.SpecializedRootHeightBound_M59607
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

namespace Corollaries_1

open MvPolynomial
open scoped Matrix

private lemma coeff_bivariate_monomial (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (m : Fin 2 →₀ ℕ) : (bivariate_of_coeffs D b).coeff m =
      ∑ k, if Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ) = m then b k else 0 := by
  classical
  unfold bivariate_of_coeffs
  rw [coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial]

private lemma bivariate_exponent_injective {D : ℕ} {k k' : Fin (D + 1) × Fin (D + 1)}
    (h : Finsupp.single (0 : Fin 2) (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ) =
      Finsupp.single 0 (k'.1 : ℕ) + Finsupp.single 1 (k'.2 : ℕ)) : k = k' := by
  have h0 : (k.1 : ℕ) = k'.1 := by simpa using congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
  have h1 : (k.2 : ℕ) = k'.2 := by simpa using congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

private lemma bivariate_coeff_height_bound {D : ℕ} (w : Fin (D + 1) × Fin (D + 1) → ℤ)
    {H : ℝ} (hH : 0 ≤ H) (hw : ∀ k, |(w k : ℝ)| ≤ H) :
    bivariate_height_bound_1 H (bivariate_of_coeffs D fun k => (w k : ℚ)) := by
  classical
  intro m
  by_cases hm : ∃ k : Fin (D + 1) × Fin (D + 1),
      Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ) = m
  · obtain ⟨k₀, hk₀⟩ := hm
    refine ⟨w k₀, ?_, hw k₀⟩
    rw [coeff_bivariate_monomial, Finset.sum_eq_single k₀]
    · simp [hk₀]
    · intro k _ hk
      exact ite_eq_right_iff.mpr fun h => absurd (bivariate_exponent_injective (h.trans hk₀.symm)) hk
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine ⟨0, ?_, by simpa using hH⟩
    rw [coeff_bivariate_monomial, Int.cast_zero]
    exact Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun h => (hm ⟨k, h⟩).elim

private lemma bivariate_degree_of_le (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (i : Fin 2) : (bivariate_of_coeffs D b).degreeOf i ≤ D := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  rw [mem_support_iff, coeff_bivariate_monomial] at hm
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hk' : Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ) = m := by
    by_contra h
    exact hk (ite_eq_right_iff.mpr fun h' => (h h').elim)
  subst hk'
  have h1 := Nat.lt_succ_iff.mp k.1.isLt
  have h2 := Nat.lt_succ_iff.mp k.2.isLt
  fin_cases i <;> simp [h1, h2]

private lemma bivariate_of_coeffs_sum_smul {D n : ℕ} (c : Fin n → ℚ)
    (v : Fin n → Fin (D + 1) × Fin (D + 1) → ℚ) :
    bivariate_of_coeffs D (∑ j, c j • v j) = ∑ j, C (c j) * bivariate_of_coeffs D (v j) := by
  unfold bivariate_of_coeffs
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]
  ring

private lemma factor_count_le_total_degree (B : MvPolynomial (Fin 2) ℚ) (hB : B ≠ 0) :
    (UniqueFactorizationMonoid.factors B).card ≤ B.totalDegree := by
  have key : ∀ s : Multiset (MvPolynomial (Fin 2) ℚ), (∀ f ∈ s, Irreducible f) →
      s.card ≤ s.prod.totalDegree := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      have ha := hs a (Multiset.mem_cons_self a s)
      have hs' : ∀ f ∈ s, Irreducible f := fun f hf => hs f (Multiset.mem_cons_of_mem hf)
      have height_bound_prod : s.prod ≠ 0 := Multiset.prod_ne_zero fun h => not_irreducible_zero (hs' 0 h)
      rw [Multiset.card_cons, Multiset.prod_cons, totalDegree_mul_of_isDomain ha.ne_zero height_bound_prod]
      have h1 : 1 ≤ a.totalDegree := by
        by_contra h
        have hC := totalDegree_eq_zero_iff_eq_C.mp (Nat.lt_one_iff.mp (not_le.mp h))
        apply ha.not_isUnit
        rw [hC]
        refine IsUnit.map C (isUnit_iff_ne_zero.mpr fun h0 => ha.ne_zero ?_)
        rw [hC, h0, map_zero]
      have := ih hs'
      omega
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hB
  have hdvd : (UniqueFactorizationMonoid.factors B).prod ∣ B := ⟨u, hu.symm⟩
  exact (key _ fun f hf => UniqueFactorizationMonoid.irreducible_of_factor f hf).trans
    (totalDegree_le_of_dvd_of_isDomain hdvd hB)

private lemma total_degree_le_twice_bound {B : MvPolynomial (Fin 2) ℚ} {d : ℕ}
    (h : ∀ i, B.degreeOf i ≤ d) : B.totalDegree ≤ 2 * d := by
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  have h0 := (monomial_le_degreeOf 0 hm).trans (h 0)
  have h1 := (monomial_le_degreeOf 1 hm).trans (h 1)
  omega

private lemma exists_rel_prime_linear_combination {n : ℕ} (P : Fin n → MvPolynomial (Fin 2) ℚ)
    (B : MvPolynomial (Fin 2) ℚ) (hB : B ≠ 0)
    (hP : ∀ g, Irreducible g → g ∣ B → ¬ ∀ j, g ∣ P j) :
    ∃ t : ℕ, t ≤ (UniqueFactorizationMonoid.factors B).card * n ∧
      IsRelPrime (∑ j : Fin n, (t : MvPolynomial (Fin 2) ℚ) ^ (j : ℕ) * P j) B := by
  classical
  set F := UniqueFactorizationMonoid.factors B with hF
  set Q : ℕ → MvPolynomial (Fin 2) ℚ :=
    fun t => ∑ j : Fin n, (t : MvPolynomial (Fin 2) ℚ) ^ (j : ℕ) * P j with hQ
  by_contra h_ne_zero_207
  have eva_108 : ∀ t ≤ F.card * n, ¬IsRelPrime (Q t) B := fun t ht h => h_ne_zero_207 ⟨t, ht, h⟩
  have h_loc_9509 : ∀ t ∈ Finset.range (F.card * n + 1), ∃ g ∈ F.toFinset, g ∣ Q t := by
    intro t ht
    have h := eva_108 t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
    simp only [IsRelPrime, not_forall, exists_prop] at h
    obtain ⟨d, h_loc_1230, h_loc_15222, hdu⟩ := h
    have has_matrix_derivative_at_ratio : d ≠ 0 := by
      rintro rfl
      exact hB (zero_dvd_iff.mp h_loc_15222)
    obtain ⟨f, hf, hfd⟩ := WfDvdMonoid.exists_irreducible_factor hdu has_matrix_derivative_at_ratio
    obtain ⟨g, hg, hfg⟩ :=
      UniqueFactorizationMonoid.exists_mem_factors_of_dvd hB hf (hfd.trans h_loc_15222)
    exact ⟨g, Multiset.mem_toFinset.mpr hg, hfg.symm.dvd.trans (hfd.trans h_loc_1230)⟩
  choose! G h_loc_24264 h_arg_111 using h_loc_9509
  have hcard : F.toFinset.card * n < (Finset.range (F.card * n + 1)).card := by
    rw [Finset.card_range]
    have := Nat.mul_le_mul_right n (Multiset.toFinset_card_le F)
    omega
  obtain ⟨g, hg, hlo_133⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to h_loc_24264 hcard
  obtain ⟨T, h_mem_2282, hTcard⟩ := Finset.exists_subset_card_eq hlo_133.le
  let τ := T.orderEmbOfFin hTcard
  have hτ : ∀ j, g ∣ Q (τ j) := by
    intro j
    have hmem := Finset.mem_filter.mp (h_mem_2282 (T.orderEmbOfFin_mem hTcard j))
    rw [← hmem.2]
    exact h_arg_111 _ hmem.1
  let v : Fin n → ℚ := fun j => (τ j : ℚ)
  have wed_100 : Function.Injective v := fun a b h => τ.injective (Nat.cast_injective h)
  let V : Matrix (Fin n) (Fin n) (MvPolynomial (Fin 2) ℚ) :=
    (C : ℚ →+* MvPolynomial (Fin 2) ℚ).mapMatrix (Matrix.vandermonde v)
  have dif_105 : IsUnit V.det := by
    rw [← RingHom.map_det]
    exact (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr wed_100)).map C
  have h_loc_17346 : V *ᵥ P = fun j => Q (τ j) := by
    funext j
    simp [V, v, Q, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
  have h_loc_19951 : P = V⁻¹ *ᵥ (V *ᵥ P) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ dif_105, Matrix.one_mulVec]
  have constantH_1 := Multiset.mem_toFinset.mp hg
  refine hP g (UniqueFactorizationMonoid.irreducible_of_factor g constantH_1)
    (UniqueFactorizationMonoid.dvd_of_mem_factors constantH_1) fun j => ?_
  have h_loc_21592 : P j = ∑ i, V⁻¹ j i * Q (τ i) := by
    conv_lhs => rw [h_loc_19951, h_loc_17346]
    rfl
  rw [h_loc_21592]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hτ i) _

private lemma rational_matrix_height_estimate {p n K : ℕ} (hp : 2 ≤ p)
    (hn : n ≤ (2 * 10 ^ 8 + 1) * (2 * 10 ^ 8 + 1)) (hK : K ≤ 2 * 10 ^ 5) :
    (n : ℝ) * ((K * n + 1 : ℕ) : ℝ) ^ n *
      ((((4 * (3 * 10 ^ 15) : ℕ) : ℝ) + 1) * (p : ℝ) ^ (10 * (3 * 10 ^ 15))) ^ (4 * (3 * 10 ^ 15))
      ≤ (p : ℝ) ^ 10 ^ 33 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hn' : n ≤ 2 ^ 56 := hn.trans (by norm_num)
  have h1 : (n : ℝ) ≤ (p : ℝ) ^ 56 := by
    calc (n : ℝ) ≤ ((2 ^ 56 : ℕ) : ℝ) := by exact_mod_cast hn'
      _ = (2 : ℝ) ^ 56 := by norm_num
      _ ≤ (p : ℝ) ^ 56 := pow_le_pow_left₀ (by norm_num) hp2 _
  have h_ne_zero_472 : K * n + 1 ≤ 2 ^ 75 := by
    have h := Nat.mul_le_mul hK hn
    have h' : 2 * 10 ^ 5 * ((2 * 10 ^ 8 + 1) * (2 * 10 ^ 8 + 1)) + 1 ≤ 2 ^ 75 := by norm_num
    omega
  have h2 : ((K * n + 1 : ℕ) : ℝ) ^ n ≤ (p : ℝ) ^ (75 * 2 ^ 56) := by
    calc ((K * n + 1 : ℕ) : ℝ) ^ n ≤ ((p : ℝ) ^ 75) ^ n := by
          refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
          calc ((K * n + 1 : ℕ) : ℝ) ≤ ((2 ^ 75 : ℕ) : ℝ) := by exact_mod_cast h_ne_zero_472
            _ = (2 : ℝ) ^ 75 := by norm_num
            _ ≤ (p : ℝ) ^ 75 := pow_le_pow_left₀ (by norm_num) hp2 _
      _ = (p : ℝ) ^ (75 * n) := by rw [← pow_mul]
      _ ≤ (p : ℝ) ^ (75 * 2 ^ 56) := pow_le_pow_right₀ hp1 (by omega)
  have h3 : (((4 * (3 * 10 ^ 15) : ℕ) : ℝ) + 1) ≤ (p : ℝ) ^ 54 := by
    calc (((4 * (3 * 10 ^ 15) : ℕ) : ℝ) + 1) = ((4 * (3 * 10 ^ 15) + 1 : ℕ) : ℝ) := by
          push_cast; ring
      _ ≤ ((2 ^ 54 : ℕ) : ℝ) := by exact_mod_cast (by norm_num : 4 * (3 * 10 ^ 15) + 1 ≤ 2 ^ 54)
      _ = (2 : ℝ) ^ 54 := by norm_num
      _ ≤ (p : ℝ) ^ 54 := pow_le_pow_left₀ (by norm_num) hp2 _
  have h4 : ((((4 * (3 * 10 ^ 15) : ℕ) : ℝ) + 1) * (p : ℝ) ^ (10 * (3 * 10 ^ 15))) ^
      (4 * (3 * 10 ^ 15)) ≤ (p : ℝ) ^ ((54 + 10 * (3 * 10 ^ 15)) * (4 * (3 * 10 ^ 15))) := by
    calc ((((4 * (3 * 10 ^ 15) : ℕ) : ℝ) + 1) * (p : ℝ) ^ (10 * (3 * 10 ^ 15))) ^
          (4 * (3 * 10 ^ 15))
        ≤ ((p : ℝ) ^ 54 * (p : ℝ) ^ (10 * (3 * 10 ^ 15))) ^ (4 * (3 * 10 ^ 15)) :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h3 (by positivity)) _
      _ = (p : ℝ) ^ ((54 + 10 * (3 * 10 ^ 15)) * (4 * (3 * 10 ^ 15))) := by
          rw [← pow_add, ← pow_mul]
  calc _ ≤ (p : ℝ) ^ 56 * (p : ℝ) ^ (75 * 2 ^ 56) *
        (p : ℝ) ^ ((54 + 10 * (3 * 10 ^ 15)) * (4 * (3 * 10 ^ 15))) :=
        mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h4 (by positivity)
          (by positivity)
    _ = (p : ℝ) ^ (56 + 75 * 2 ^ 56 + (54 + 10 * (3 * 10 ^ 15)) * (4 * (3 * 10 ^ 15))) := by
        rw [pow_add, pow_add]
    _ ≤ (p : ℝ) ^ 10 ^ 33 := pow_le_pow_right₀ hp1 (by norm_num)

theorem vandermonde_polynomial_bound : number_field_place_condition_9 := by
  classical
  intro h_arg_7081 h_mem_1609 h_arg_14534 h_le_3861 h_le_3085 h_loc_1261 h_arg_12781 p B hp exists_ad_nilpotent_eigenvector_of_row_pairings hB exists_weighted_homogeneous_monic_relation
  obtain ⟨h_loc_8448, h_arg_10940, h_arg_7703⟩ :=
    h_le_3085 h_arg_7081 h_le_3861 p (2 * 10 ^ 8) (3 * 10 ^ 15) hp exists_ad_nilpotent_eigenvector_of_row_pairings (by norm_num) (by norm_num)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hH : (1 : ℝ) ≤ (p : ℝ) ^ (10 * (3 * 10 ^ 15)) := one_le_pow₀ hp1
  obtain ⟨s, hs, hlo_136⟩ := h_loc_1261 _ _ h_loc_8448 _ hH h_arg_10940
  obtain ⟨b, h_arg_8354, h_arg_2525⟩ := h_arg_12781 h_arg_7081 h_mem_1609 h_arg_14534 h_le_3861 h_le_3085 p B hp exists_ad_nilpotent_eigenvector_of_row_pairings hB exists_weighted_homogeneous_monic_relation
  have h_loc_21399 := hlo_136 b ((h_arg_7703 b).2 h_arg_8354)
  obtain ⟨c, h_arg_1879, h_loc_25108, h_le_7693⟩ :=
    (Submodule.mem_span_set_iff_exists_finsupp_le_finrank).mp h_loc_21399
  set n := c.support.card with hn
  let e : Fin n ≃ c.support := c.support.equivFin.symm
  have hmem : ∀ j, ∃ v ∈ s, (fun k => (v k : ℚ)) = ((e j : _) : Fin (2 * 10 ^ 8 + 1) ×
      Fin (2 * 10 ^ 8 + 1) → ℚ) := fun j => h_loc_25108 (e j).2
  choose u hus huv using hmem
  have hb : b = ∑ j, c (e j) • (fun k => (u j k : ℚ)) := by
    rw [← h_le_7693, Finsupp.sum, ← Finset.sum_coe_sort, ← Equiv.sum_comp e]
    simp only [huv]
  set P : Fin n → MvPolynomial (Fin 2) ℚ :=
    fun j => bivariate_of_coeffs (2 * 10 ^ 8) fun k => (u j k : ℚ) with h_loc_20177
  have hP : ∀ g, Irreducible g → g ∣ B → ¬ ∀ j, g ∣ P j := by
    intro g hg hgB h_loc_5630
    refine hg.not_isUnit (h_arg_2525 ?_ hgB)
    rw [hb, bivariate_of_coeffs_sum_smul]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (h_loc_5630 j) _
  obtain ⟨t, ht, hrel⟩ := exists_rel_prime_linear_combination P B hB hP
  set K := (UniqueFactorizationMonoid.factors B).card with hK
  have h_le_1590 : K ≤ 2 * 10 ^ 5 :=
    (factor_count_le_total_degree B hB).trans (total_degree_le_twice_bound fun i => (exists_weighted_homogeneous_monic_relation i).le)
  have hnle : n ≤ (2 * 10 ^ 8 + 1) * (2 * 10 ^ 8 + 1) := by
    refine h_arg_1879.trans ((Submodule.finrank_le _).trans ?_)
    simp [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]
  let w : Fin (2 * 10 ^ 8 + 1) × Fin (2 * 10 ^ 8 + 1) → ℤ := ∑ j : Fin n, ((t : ℤ) ^ (j : ℕ)) • u j
  have hwq : (fun k => (w k : ℚ)) = ∑ j : Fin n, ((t : ℚ) ^ (j : ℕ)) • fun k => (u j k : ℚ) := by
    funext k
    simp [w, Finset.sum_apply]
  have hwr : ∀ k, (w k : ℝ) = ∑ j : Fin n, (t : ℝ) ^ (j : ℕ) * (u j k : ℝ) := by
    intro k
    simp [w, Finset.sum_apply]
  have hA : bivariate_of_coeffs (2 * 10 ^ 8) (fun k => (w k : ℚ)) =
      ∑ j : Fin n, (t : MvPolynomial (Fin 2) ℚ) ^ (j : ℕ) * P j := by
    rw [hwq, bivariate_of_coeffs_sum_smul]
    simp only [map_pow, map_natCast, h_loc_20177]
  have h_loc_2200 : h_loc_8448 *ᵥ w = 0 := by
    simp only [w]
    rw [Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [Matrix.mulVec_smul, (hs _ (hus j)).1, smul_zero]
  have h_loc_11916 : h_loc_8448.map (Int.cast : ℤ → ℚ) *ᵥ (fun k => (w k : ℚ)) = 0 := by
    funext i
    have h := (Int.castRingHom ℚ).map_mulVec h_loc_8448 w i
    rw [h_loc_2200] at h
    simpa [Function.comp_def] using h.symm
  have hwk : ∀ k, |(w k : ℝ)| ≤ (n : ℝ) * ((K * n + 1 : ℕ) : ℝ) ^ n *
      ((((4 * (3 * 10 ^ 15) : ℕ) : ℝ) + 1) * (p : ℝ) ^ (10 * (3 * 10 ^ 15))) ^
        (4 * (3 * 10 ^ 15)) := by
    intro k
    rw [hwr k]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin n, |(t : ℝ) ^ (j : ℕ) * (u j k : ℝ)|
        ≤ ∑ _j : Fin n, ((K * n + 1 : ℕ) : ℝ) ^ n *
          ((((4 * (3 * 10 ^ 15) : ℕ) : ℝ) + 1) * (p : ℝ) ^ (10 * (3 * 10 ^ 15))) ^
            (4 * (3 * 10 ^ 15)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_pow, Nat.abs_cast]
          refine mul_le_mul ?_ ((hs _ (hus j)).2 k) (abs_nonneg _)
            (pow_nonneg (Nat.cast_nonneg _) _)
          calc (t : ℝ) ^ (j : ℕ) ≤ ((K * n + 1 : ℕ) : ℝ) ^ (j : ℕ) :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega)) _
            _ ≤ ((K * n + 1 : ℕ) : ℝ) ^ n :=
                pow_le_pow_right₀ (by exact_mod_cast (by omega)) j.isLt.le
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  refine ⟨bivariate_of_coeffs (2 * 10 ^ 8) (fun k => (w k : ℚ)),
    bivariate_degree_of_le _ _, ?_, (h_arg_7703 _).1 h_loc_11916, ?_⟩
  · exact bivariate_coeff_height_bound w (by positivity)
      fun k => (hwk k).trans (rational_matrix_height_estimate hp.two_le hnle h_le_1590)
  · rw [hA]
    exact hrel

end Corollaries_1
