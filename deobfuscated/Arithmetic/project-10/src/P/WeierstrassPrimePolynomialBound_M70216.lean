module
public import P.FinitePrimeConditionOfWeierstrass_M83014

namespace Corollaries_1

open WeierstrassCurve

private lemma curve_of_invariants_is_elliptic {A B : ℤ} (h : weierstrass_invariant A B ≠ 0) :
    (curve_of_invariants A B).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have hΔ : (curve_of_invariants A B).Δ = -16 * (weierstrass_invariant A B : ℚ) := by
    simp [curve_of_invariants, weierstrass_invariant, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  exact mul_ne_zero (by norm_num) (by exact_mod_cast h)

private lemma add_order_le_torsion_card {A B : ℤ} (h : weierstrass_invariant A B ≠ 0) {P : weierstrass_model A B}
    (hP : IsOfFinAddOrder P) :
    addOrderOf P ≤ Nat.card (AddCommGroup.torsion (weierstrass_model A B)) := by
  have := curve_of_invariants_is_elliptic h
  have : Finite (AddCommGroup.torsion (weierstrass_model A B)) := Affine.finite_torsion
  rw [← AddSubgroup.addOrderOf_mk P (show P ∈ AddCommGroup.torsion (weierstrass_model A B) from hP)]
  exact addOrderOf_le_card

private lemma not_affine_prime_nsmul (h_lt_325 : finite_prime_weierstrass_polynomial_condition) {A B : ℤ}
    (hd : weierstrass_invariant A B ≠ 0) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {Q : weierstrass_model A B}
    (hQ : ¬ affine_point_prime_condition p Q) (m : ℕ) : ¬ affine_point_prime_condition p (m • Q) := by
  have h0 : ¬ affine_point_prime_condition p (0 : weierstrass_model A B) := fun h => h
  have hneg : ¬ affine_point_prime_condition p (-Q) := by
    simpa using h_lt_325 A B hd p hp h5 0 Q h0 hQ
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    rw [succ_nsmul, ← sub_neg_eq_add]
    exact h_lt_325 A B hd p hp h5 _ _ ih hneg

private lemma not_prime_condition_factorial_multiple (h_lt_325 : finite_prime_weierstrass_polynomial_condition)
    (coefficient_norm_4 : weierstrass_relation_condition) (hL2 : weierstrass_height_condition) {A B : ℤ} (hd : weierstrass_invariant A B ≠ 0)
    (hr : szpiro_pair_condition A B) {p : ℕ} (hp : p ∈ exceptional_indices_2 A B) (P : weierstrass_model A B)
    (m : ℕ) : ¬ affine_point_prime_condition p (m • (58).factorial • P) := by
  simp only [exceptional_indices_2, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hpp, hdvd, -⟩, h5, h_le_210⟩ := hp
  have h_loc_24136 : (p : ℤ) ∣ weierstrass_invariant A B := Int.natCast_dvd.mpr hdvd
  by_cases hA : (p : ℤ) ∣ A
  · have h12 := hL2 A B hd p hpp h5 h_loc_24136 hA (hr p hpp) P
    obtain ⟨c, hc⟩ : 12 ∣ (58).factorial := Nat.dvd_factorial (by norm_num) (by norm_num)
    have he : m • (58).factorial • P = (m * c) • (12 • P) := by
      rw [smul_smul, smul_smul, hc]
      congr 1
      ring
    rw [he]
    exact not_affine_prime_nsmul h_lt_325 hd hpp h5 h12 _
  · have hmul := coefficient_norm_4 A B hd p hpp h5 h_loc_24136 hA P
    obtain ⟨c, hc⟩ : (padicValInt p (weierstrass_invariant A B) + 2).factorial ∣ (58).factorial :=
      Nat.factorial_dvd_factorial (by omega)
    have he : m • (58).factorial • P =
        (m * c) • ((padicValInt p (weierstrass_invariant A B) + 2).factorial • P) := by
      rw [smul_smul, smul_smul, hc]
      congr 1
      ring
    rw [he]
    exact not_affine_prime_nsmul h_lt_325 hd hpp h5 hmul _

private lemma square_le_four_pow (c : ℕ) :
    (160 * c + 2) * (160 * c + 2) ≤ 4 ^ (160 * c + 1) := by
  have h := Nat.lt_two_pow_self (n := 160 * c + 1)
  have h4 : (4 : ℕ) ^ (160 * c + 1) = 2 ^ (160 * c + 1) * 2 ^ (160 * c + 1) := by
    rw [← mul_pow]
    norm_num
  rw [h4]
  exact Nat.mul_le_mul h h

private lemma quadratic_le_square (c : ℕ) :
    160 * c * (160 * c + 2) + 2 ≤ (160 * c + 2) * (160 * c + 2) := by
  nlinarith

private lemma chain_count_bound {N c j J BoundedProjectionData ChainMatrixConditions S : ℝ} (hN : 160 * c * j + 2 ≤ N) (hc : 0 ≤ c)
    (hj : 0 ≤ j) (blo_104 : 0 ≤ J) (hCf : ChainMatrixConditions ≤ c) (h_loc_18941 : J / 20 - BoundedProjectionData ≤ S)
    (h_loc_7384 : N * (N - 1) / 2 * S ≤ ChainMatrixConditions * (4 * N) * j * J) : J ≤ 20 * N * |BoundedProjectionData| := by
  have hcj : 0 ≤ c * j := mul_nonneg hc hj
  have hN1 : 1 ≤ N - 1 := by nlinarith
  have ha : 0 ≤ N * (N - 1) / 2 := by nlinarith
  have h_le_1119 : 0 < N := by linarith
  have h1 : N * (N - 1) / 2 * (J / 20 - BoundedProjectionData) ≤ c * (4 * N) * j * J := by
    calc N * (N - 1) / 2 * (J / 20 - BoundedProjectionData) ≤ N * (N - 1) / 2 * S :=
          mul_le_mul_of_nonneg_left h_loc_18941 ha
      _ ≤ ChainMatrixConditions * (4 * N) * j * J := h_loc_7384
      _ ≤ c * (4 * N) * j * J := by
        have : 0 ≤ (4 * N) * j * J := by positivity
        nlinarith
  have h2 : (N - 1) / 2 * (J / 20 - BoundedProjectionData) ≤ c * 4 * j * J := by
    have : N * ((N - 1) / 2 * (J / 20 - BoundedProjectionData)) ≤ N * (c * 4 * j * J) := by nlinarith
    exact le_of_mul_le_mul_left this h_le_1119
  have hCs : (N - 1) / 2 * BoundedProjectionData ≤ (N - 1) / 2 * |BoundedProjectionData| :=
    mul_le_mul_of_nonneg_left (le_abs_self BoundedProjectionData) (by linarith)
  have h_le_3306 : 0 ≤ c * j * J := mul_nonneg hcj blo_104
  have h3 : J / 40 ≤ (N - 1) / 2 * |BoundedProjectionData| := by nlinarith
  nlinarith [abs_nonneg BoundedProjectionData]

public theorem weierstrass_prime_polynomial_bound : weierstrass_form_condition := by
  intro int_109 h_arg_5372 h_lt_325 coefficient_norm_4 hL2 h_arg_11794 h_arg_14240
  obtain ⟨ChainMatrixConditions, hCf⟩ := h_arg_5372
  obtain ⟨BoundedProjectionData, hCs⟩ := h_arg_11794
  set c : ℕ := ⌈|ChainMatrixConditions|⌉₊ with h_arg_3144
  set j : ℕ := 160 * c + 2 with h_arg_2561
  set n : ℕ := 4 ^ (j - 1) with h_arg_13580
  have hj1 : j - 1 = 160 * c + 1 := by omega
  have hnj : j * j ≤ n := by rw [h_arg_13580, hj1]; exact square_le_four_pow c
  set J₀ : ℝ := 20 * n * |BoundedProjectionData| with h_arg_6701
  set R : ℕ := ⌈Real.exp J₀⌉₊ with h_arg_11316
  let box : Finset (ℤ × ℤ) := Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R
  let f : ℤ × ℤ → ℕ := fun q => Nat.card (AddCommGroup.torsion (weierstrass_model q.1 q.2))
  refine ⟨max ((58).factorial * (2 * 4 ^ j)) (box.sup f), ?_⟩
  intro A B hd hr P hP
  by_cases blo_104 : weierstrass_height_1 A B ≤ J₀
  ·
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans (add_order_le_torsion_card hd hP) ?_
    refine Finset.le_sup (f := f) (b := (A, B)) ?_
    have hmax : max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2 ≤ Real.exp J₀ := by
      rw [← Real.log_le_iff_le_exp (by positivity)]
      exact blo_104
    have h_loc_23339 : Real.exp J₀ ≤ R := Nat.le_ceil _
    have complex_derivative_eq : (|(A : ℝ)|) ≤ |(A : ℝ)| ^ 3 := by
      rcases eq_or_ne A 0 with h0 | h0
      · simp [h0]
      · have : (1 : ℝ) ≤ |(A : ℝ)| := by exact_mod_cast Int.one_le_abs h0
        exact le_self_pow₀ this (by norm_num)
    have submodule_independence : |(B : ℝ)| ≤ (B : ℝ) ^ 2 := by
      have := Int.le_self_sq (|B|)
      rw [sq_abs] at this
      exact_mod_cast this
    have h_le_1577 : |A| ≤ (R : ℤ) := by
      have : |(A : ℝ)| ≤ ((R : ℤ) : ℝ) := by
        push_cast
        linarith [le_max_left ((|(A : ℝ)|) ^ 3) ((B : ℝ) ^ 2),
          le_max_left (max ((|(A : ℝ)|) ^ 3) ((B : ℝ) ^ 2)) 2]
      exact_mod_cast this
    have h_loc_22355 : |B| ≤ (R : ℤ) := by
      have : |(B : ℝ)| ≤ ((R : ℤ) : ℝ) := by
        push_cast
        linarith [le_max_right ((|(A : ℝ)|) ^ 3) ((B : ℝ) ^ 2),
          le_max_left (max ((|(A : ℝ)|) ^ 3) ((B : ℝ) ^ 2)) 2]
      exact_mod_cast this
    simp only [box, Finset.mem_product, Finset.mem_Icc]
    exact ⟨abs_le.mp h_le_1577, abs_le.mp h_loc_22355⟩
  ·
    replace blo_104 := not_le.mp blo_104
    refine le_trans ?_ (le_max_left _ _)
    set Q : weierstrass_model A B := (58).factorial • P with h_arg_4172
    have hQ : IsOfFinAddOrder Q := hP.nsmul
    have h_loc_9470 : 0 < addOrderOf Q := hQ.addOrderOf_pos
    have h_le_3657 : addOrderOf Q ≤ 2 * 4 ^ j := by
      by_contra hlt
      replace hlt := not_le.mp hlt
      let e := Fintype.equivFin (Fin j → Fin 4)
      have hcard : Fintype.card (Fin j → Fin 4) = 4 ^ j := by simp
      have hidx : ∀ b, (e b : ℕ) + 1 ≤ 4 ^ j := fun b => by
        have := (e b).isLt
        omega
      let homogeneous_system_of_integral_extension : (Fin j → Fin 4) → weierstrass_model A B := fun b => ((e b : ℕ) + 1) • Q
      have eva_108 : ∀ b, homogeneous_system_of_integral_extension b ≠ 0 := fun b =>
        nsmul_ne_zero_of_lt_addOrderOf (by omega) (by have := hidx b; omega)
      have hinj : Function.Injective (fun b => (homogeneous_system_of_integral_extension b).xRep) := by
        intro b b' hxy
        rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxy with h | h
        · have h' : (e b : ℕ) + 1 = (e b' : ℕ) + 1 :=
            nsmul_injOn_Iio_addOrderOf (by have := hidx b; simp only [Set.mem_Iio]; omega)
              (by have := hidx b'; simp only [Set.mem_Iio]; omega) h
          exact e.injective (Fin.ext (by omega))
        · have h0 : ((e b : ℕ) + 1 + ((e b' : ℕ) + 1)) • Q = 0 := by
            rw [add_nsmul]
            exact eq_neg_iff_add_eq_zero.mp h
          have := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h0)
          have := hidx b
          have := hidx b'
          omega
      have hT : ∀ p ∈ exceptional_indices_2 A B, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ weierstrass_invariant A B ∧
          ∀ b (i : ℕ), ¬ affine_point_prime_condition p ((2 ^ i) • homogeneous_system_of_integral_extension b) := by
        intro p hp
        have hp' := hp
        simp only [exceptional_indices_2, Finset.mem_filter, Nat.mem_primeFactors] at hp'
        refine ⟨hp'.1.1, hp'.2.1, Int.natCast_dvd.mpr hp'.1.2.1, fun b i => ?_⟩
        have he : (2 ^ i) • homogeneous_system_of_integral_extension b = (2 ^ i * ((e b : ℕ) + 1)) • (58).factorial • P := by
          simp only [homogeneous_system_of_integral_extension, h_arg_4172, smul_smul]
          rw [mul_assoc]
        rw [he]
        exact not_prime_condition_factorial_multiple h_lt_325 coefficient_norm_4 hL2 hd hr hp P _
      have h_loc_7384 := hCf A B hd j (by omega) homogeneous_system_of_integral_extension eva_108 hinj (exceptional_indices_2 A B) hT
      have house_zero_2 : ∑ b, binary_map_height (homogeneous_system_of_integral_extension b) = 0 :=
        Finset.sum_eq_zero fun b _ => (int_109 A B hd (homogeneous_system_of_integral_extension b)).2 hQ.nsmul
      rw [house_zero_2, mul_zero, zero_add] at h_loc_7384
      have h4 : (4 : ℝ) ^ j = 4 * (n : ℝ) := by
        rw [h_arg_13580]
        push_cast
        rw [← pow_succ', show j - 1 + 1 = j by omega]
      have h_loc_2751 : (4 : ℝ) ^ (j - 1) = (n : ℝ) := by rw [h_arg_13580]; push_cast; rfl
      rw [h4, h_loc_2751] at h_loc_7384
      have h_le_7275 : 160 * c * j + 2 ≤ n := le_trans (quadratic_le_square c) hnj
      have log_size_le : 160 * (c : ℝ) * (j : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h_le_7275
      have h_le_6743 : ChainMatrixConditions ≤ (c : ℝ) := (le_abs_self ChainMatrixConditions).trans (Nat.le_ceil _)
      have h_loc_16021 : 0 ≤ weierstrass_height_1 A B :=
        Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
      have := chain_count_bound log_size_le (Nat.cast_nonneg c) (Nat.cast_nonneg j) h_loc_16021 h_le_6743
        (hCs A B hd hr) h_loc_7384
      linarith
    have hdvd : addOrderOf P ∣ (58).factorial * addOrderOf Q := by
      apply addOrderOf_dvd_of_nsmul_eq_zero
      rw [mul_comm, ← smul_smul, ← h_arg_4172, addOrderOf_nsmul_eq_zero]
    exact (Nat.le_of_dvd (by positivity) hdvd).trans (Nat.mul_le_mul_left _ h_le_3657)

end Corollaries_1
