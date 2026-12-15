import Mathlib
import P.DifferentialGeneratingSystem_M24674
import P.PolynomialNormMulLe_M72770

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.E

namespace ValuedPolynomial_3

open MvPolynomial residue_matrix_condition_6.G

noncomputable def exists_polynomial_gl_curve_of_nilpotent (z N : ℕ) (α : Fin z → Fin (N + 1)) : Fin 10 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if h : i.val < z then (α ⟨i.val, h⟩ : ℕ) else 0)

theorem extended_exponent_apply (z N : ℕ) (α : Fin z → Fin (N + 1)) (i : Fin 10) :
    exists_polynomial_gl_curve_of_nilpotent z N α i = if h : i.val < z then (α ⟨i.val, h⟩ : ℕ) else 0 := by
  simp [exists_polynomial_gl_curve_of_nilpotent]

theorem bounded_exponent_map_injective (z N : ℕ) (hz : z ≤ 10) : Function.Injective (exists_polynomial_gl_curve_of_nilpotent z N) := by
  intro α α' h
  funext i
  have := DFunLike.congr_fun h ⟨i.val, by omega⟩
  rw [extended_exponent_apply, extended_exponent_apply] at this
  simp only [i.2, dite_true] at this
  exact Fin.ext this

theorem exponent_sum_le_ten_mul (z N : ℕ) (α : Fin z → Fin (N + 1)) :
    ((exists_polynomial_gl_curve_of_nilpotent z N α).sum fun _ e => e) ≤ 10 * N := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ i : Fin 10, exists_polynomial_gl_curve_of_nilpotent z N α i ≤ ∑ _i : Fin 10, N := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [extended_exponent_apply]
        split_ifs with h
        · exact Nat.lt_succ_iff.mp (α ⟨i.val, h⟩).2
        · exact Nat.zero_le _
    _ = 10 * N := by simp

theorem polynomial_exp_support_subset_digit_indices (z N : ℕ) (α : Fin z → Fin (N + 1)) :
    (exists_polynomial_gl_curve_of_nilpotent z N α).support ⊆ digit_indices z := by
  intro i hi
  rw [Finsupp.mem_support_iff, extended_exponent_apply] at hi
  simp only [digit_indices, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra h
  exact hi (dif_neg h)

theorem coefficient_complexity_pow_le_1 {σ : Type} (f : MvPolynomial σ ℤ) (β n : ℕ) (hf : coefficient_complexity f ≤ 2 ^ β) :
    coefficient_complexity (f ^ n) ≤ 2 ^ (β * n) :=
  le_trans (WeierstrassCoordinates_2.coefficient_complexity_pow_le f n)
    (le_trans (Nat.pow_le_pow_left hf n) (by rw [← pow_mul]))

theorem sq_le_valuation_degree_bound (δ : ℕ) (hδ : 1024 ≤ δ) : δ ^ 2 ≤ scaled_adjoint_representation_bound δ := by
  unfold scaled_adjoint_representation_bound lie_representation_of_adjoint_generation
  have h1 : δ ^ 2 ≤ δ ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc δ ^ 2 ≤ δ ^ 10 := h1
    _ ≤ 11 ^ 10 * δ ^ 10 := Nat.le_mul_of_pos_left _ (by positivity)

theorem valuation_degree_mul_le (δ γ : ℕ) (hδ : 1024 ≤ δ) : 11 * (scaled_adjoint_representation_bound δ * γ) ≤ δ ^ 14 * γ := by
  unfold scaled_adjoint_representation_bound lie_representation_of_adjoint_generation
  have h4 : 11 ^ 11 ≤ δ ^ 4 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
  have : 11 * (11 ^ 10 * δ ^ 10 * γ) = 11 ^ 11 * δ ^ 10 * γ := by ring
  rw [this, show δ ^ 14 = δ ^ 4 * δ ^ 10 by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4)

theorem degree_bound_strict_growth (z δ γ P : ℕ) (hz : z ≤ 10) (hP : P ≤ δ ^ 10) :
    1 * P * (11 * (scaled_adjoint_representation_bound δ * γ) + 0 * 1 + 1) ^ z < (scaled_adjoint_representation_bound δ * γ + 1) ^ z * (scaled_adjoint_representation_bound δ + 1) := by
  have h1 : (11 * (scaled_adjoint_representation_bound δ * γ) + 0 * 1 + 1) ^ z ≤ 11 ^ 10 * (scaled_adjoint_representation_bound δ * γ + 1) ^ z := by
    calc (11 * (scaled_adjoint_representation_bound δ * γ) + 0 * 1 + 1) ^ z ≤ (11 * (scaled_adjoint_representation_bound δ * γ + 1)) ^ z :=
          Nat.pow_le_pow_left (by omega) z
      _ = 11 ^ z * (scaled_adjoint_representation_bound δ * γ + 1) ^ z := mul_pow _ _ _
      _ ≤ 11 ^ 10 * (scaled_adjoint_representation_bound δ * γ + 1) ^ z :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hz)
  have hk : scaled_adjoint_representation_bound δ = 11 ^ 10 * δ ^ 10 := by unfold scaled_adjoint_representation_bound lie_representation_of_adjoint_generation; rfl
  have hpos : 0 < (scaled_adjoint_representation_bound δ * γ + 1) ^ z := by positivity
  calc 1 * P * (11 * (scaled_adjoint_representation_bound δ * γ) + 0 * 1 + 1) ^ z
        ≤ δ ^ 10 * (11 ^ 10 * (scaled_adjoint_representation_bound δ * γ + 1) ^ z) := by
          rw [one_mul]; exact Nat.mul_le_mul hP h1
    _ = scaled_adjoint_representation_bound δ * (scaled_adjoint_representation_bound δ * γ + 1) ^ z := by rw [hk]; ring
    _ < (scaled_adjoint_representation_bound δ * γ + 1) ^ z * (scaled_adjoint_representation_bound δ + 1) := by nlinarith

end ValuedPolynomial_3

open MvPolynomial residue_matrix_condition_6.G ValuedPolynomial_3 in
theorem polynomial_condition_of_degree_bound (h4 : bounded_polynomial_relation_mod_power) : indicator_homogeneous_relation := by
  classical
  intro z δ γ β m u v hz hδ hγ hβ h_loc_16003 hdu h_loc_17015 h_loc_6260 h_loc_21909
  set k := scaled_adjoint_representation_bound δ with hk
  let I := (Fin z → Fin (k * γ + 1)) × Fin (k + 1)
  let Ψ : I → MvPolynomial (Fin 10) ℤ := fun ι =>
    monomial (exists_polynomial_gl_curve_of_nilpotent z (k * γ) ι.1) (1 : ℤ) * u ^ (k - ι.2.val) * v ^ ι.2.val
  have exists_weighted_homogeneous_monic_relation : ∀ ι, (Ψ ι).totalDegree ≤ 11 * (k * γ) := by
    intro ι
    have hi := Nat.lt_succ_iff.mp ι.2.2
    calc (Ψ ι).totalDegree ≤ (monomial (exists_polynomial_gl_curve_of_nilpotent z (k * γ) ι.1) (1 : ℤ)).totalDegree +
          (k - ι.2.val) * u.totalDegree + ι.2.val * v.totalDegree := by
          refine le_trans (totalDegree_mul _ _) (add_le_add (le_trans (totalDegree_mul _ _)
            (add_le_add le_rfl (totalDegree_pow _ _))) (totalDegree_pow _ _))
      _ ≤ 10 * (k * γ) + (k - ι.2.val) * γ + ι.2.val * γ := by
          gcongr
          exact le_trans (totalDegree_monomial_le _ _) (exponent_sum_le_ten_mul _ _ _)
      _ = 10 * (k * γ) + (k - ι.2.val + ι.2.val) * γ := by ring
      _ = 11 * (k * γ) := by rw [Nat.sub_add_cancel hi]; ring
  have hnorm : ∀ ι, coefficient_complexity (Ψ ι) ≤ 2 ^ (β * k) := by
    intro ι
    have hi := Nat.lt_succ_iff.mp ι.2.2
    calc coefficient_complexity (Ψ ι) ≤ coefficient_complexity (monomial (exists_polynomial_gl_curve_of_nilpotent z (k * γ) ι.1) (1 : ℤ)) *
          coefficient_complexity (u ^ (k - ι.2.val)) * coefficient_complexity (v ^ ι.2.val) :=
          le_trans (WeierstrassCoordinates_2.polynomial_norm_mul_le _ _)
            (Nat.mul_le_mul_right _ (WeierstrassCoordinates_2.polynomial_norm_mul_le _ _))
      _ ≤ 1 * 2 ^ (β * (k - ι.2.val)) * 2 ^ (β * ι.2.val) := by
          gcongr
          · rw [WeierstrassCoordinates_2.coefficient_complexity_monomial]; rfl
          · exact coefficient_complexity_pow_le_1 _ _ _ h_loc_6260
          · exact coefficient_complexity_pow_le_1 _ _ _ h_loc_21909
      _ = 2 ^ (β * k) := by
          rw [one_mul, ← pow_add, ← mul_add, Nat.sub_add_cancel hi]
  have h_loc_5390 : ∀ j : Fin 10, z ≤ j.val → m j ≠ 0 := by
    intro j hj h0
    have := (h_loc_16003 j hj).1.1.2
    rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact this rfl
  have lattice_period_condition_holds : ∀ j : Fin 10, z ≤ j.val →
      ∑ i ∈ (Polynomial.C (m j)).support, coefficient_complexity ((Polynomial.C (m j)).coeff i) ≤ 2 ^ (β * k) := by
    intro j hj
    rw [Polynomial.support_C (h_loc_5390 j hj), Finset.sum_singleton, Polynomial.coeff_C_zero]
    refine le_trans (h_loc_16003 j hj).2.2 (Nat.pow_le_pow_right (by norm_num) ?_)
    exact le_trans (sq_le_valuation_degree_bound δ hδ) (Nat.le_mul_of_pos_left _ hβ)
  have hP : ∏ j ∈ selected_indices_1 (n := 10) z, ((Polynomial.C (m j)).coeff 0).totalDegree ≤ δ ^ 10 := by
    calc ∏ j ∈ selected_indices_1 (n := 10) z, ((Polynomial.C (m j)).coeff 0).totalDegree
          ≤ δ ^ (selected_indices_1 (n := 10) z).card := by
          refine Finset.prod_le_pow_card _ _ _ fun j hj => ?_
          rw [Polynomial.coeff_C_zero]
          exact (h_loc_16003 j (Finset.mem_filter.mp hj).2).2.1
      _ ≤ δ ^ 10 := by
          refine Nat.pow_le_pow_right (by omega) ?_
          exact le_trans (Finset.card_filter_le _ _) (by simp)
  have hcard : Fintype.card I = (k * γ + 1) ^ z * (k + 1) := by
    simp [I, Fintype.card_prod]
  obtain ⟨w, hw0, hwb, A, h_mem_1346, -, hrel⟩ := h4 10 z 1 0 (11 * (k * γ)) (β * k)
    (fun j => Polynomial.C (m j)) I Ψ
    (fun j hj => by rw [Polynomial.coeff_C_zero]; exact (h_loc_16003 j hj).1)
    (fun j _ i hi => by
      rw [Polynomial.coeff_C, if_neg (by omega)]; simp)
    exists_weighted_homogeneous_monic_relation hnorm lattice_period_condition_holds
    (by rw [hcard]; exact degree_bound_strict_growth z δ γ _ hz hP)
  have h_le_634 : Fintype.card I + 10 * 1 * (11 * (k * γ) + 0 * 1 + 1) ^ 10 ≤ valuation_size_bound_1 z δ γ := by
    unfold valuation_size_bound_1
    rw [hcard, ← hk]
    have := valuation_degree_mul_le δ γ hδ
    rw [← hk] at this
    gcongr
    omega
  have hB : ∀ ι, |w ι| ≤ (algebraic_coordinate_condition z δ γ β : ℤ) := by
    intro ι
    refine le_trans (hwb ι) ?_
    unfold algebraic_coordinate_condition
    push_cast
    refine pow_le_pow_right₀ (by norm_num) ?_
    rw [← hk]
    gcongr
  let b : Fin (k + 1) → MvPolynomial (Fin 10) ℤ := fun i =>
    ∑ α : Fin z → Fin (k * γ + 1), monomial (exists_polynomial_gl_curve_of_nilpotent z (k * γ) α) (w (α, i))
  have hcoeff : ∀ i α, (b i).coeff (exists_polynomial_gl_curve_of_nilpotent z (k * γ) α) = w (α, i) := by
    intro i α
    simp only [b, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single α]
    · simp
    · intro α' _ eva_108
      rw [if_neg]
      exact fun h => eva_108 (bounded_exponent_map_injective z (k * γ) hz h)
    · simp
  refine ⟨b, ?_, ?_, ?_⟩
  · obtain ⟨ι, hι⟩ := Function.ne_iff.mp hw0
    refine ⟨ι.2, fun h0 => hι ?_⟩
    have := hcoeff ι.2 ι.1
    rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    rw [← this]
    rfl
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · refine le_trans (vars_sum_subset _ _) (Finset.biUnion_subset.mpr fun α _ => ?_)
      by_cases hc : w (α, i) = 0
      · rw [hc, monomial_zero]; simp
      · rw [vars_monomial hc]; exact polynomial_exp_support_subset_digit_indices _ _ _
    · refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun α _ => ?_)
      refine le_trans (totalDegree_monomial_le _ _) (le_trans (exponent_sum_le_ten_mul _ _ _) ?_)
      have := valuation_degree_mul_le δ γ hδ
      rw [← hk] at this
      omega
    · intro mon
      by_cases hex : ∃ α, exists_polynomial_gl_curve_of_nilpotent z (k * γ) α = mon
      · obtain ⟨α, rfl⟩ := hex
        rw [hcoeff]; exact hB _
      · have hex := not_exists.mp hex
        have : (b i).coeff mon = 0 := by
          simp only [b, coeff_sum, coeff_monomial]
          exact Finset.sum_eq_zero fun α _ => if_neg (hex α)
        rw [this, abs_zero]; exact Nat.cast_nonneg _
  · refine ⟨fun j => (A j).coeff 0, fun j => ?_, ?_⟩
    · show ((A j).coeff 0).totalDegree ≤ _
      have := h_mem_1346 j 0
      have h2 := valuation_degree_mul_le δ γ hδ
      rw [← hk] at h2
      omega
    · have h0 := hrel 0 (by norm_num)
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff] at h0
      simp only [Polynomial.coeff_mul_C] at h0
      rw [← sub_eq_zero, ← h0]
      congr 1
      simp only [b, Ψ, Finset.sum_mul]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_mul_assoc, ← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]

end residue_matrix_condition_6.E
