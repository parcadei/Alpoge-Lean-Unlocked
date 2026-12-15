module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
open MvPolynomial

namespace PolynomialEquivalence

theorem binary_monomial_eq_mul_aeval (m : Fin 2 →₀ ℕ) (a : ℚ) :
    (monomial m a : BinaryPolynomial_1) = X 1 ^ m 1 * Polynomial.aeval (X 0) (Polynomial.monomial (m 0) a) := by
  have hm : m = Finsupp.single 1 (m 1) + Finsupp.single 0 (m 0) :=
    Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
  rw [Polynomial.aeval_monomial, algebraMap_eq, X_pow_eq_monomial, X_pow_eq_monomial,
    C_mul_monomial, monomial_mul_monomial, mul_one, one_mul, ← hm]

theorem coeff_weighted_slice (f : BinaryPolynomial_1) (lam μ : ℚ) (m : Fin 2 →₀ ℕ) (hm : wt lam m = μ) :
    (divided_difference_bound f lam μ).coeff (m 0) = f.coeff m := by
  unfold divided_difference_bound
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b hb dedekind_bound_of_eliminant
    split_ifs with h
    · exfalso
      apply dedekind_bound_of_eliminant
      have hw := (Finset.mem_filter.mp hb).2
      unfold wt at hw hm
      rw [h] at hw
      have h1 : (b 1 : ℚ) = m 1 := by linarith
      exact Finsupp.ext (Fin.forall_fin_two.mpr ⟨h, by exact_mod_cast h1⟩)
    · rfl
  · intro hm'
    split_ifs with h
    · by_contra hc
      exact hm' (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc, hm⟩)
    · rfl

theorem affine_chart_of_stalk_condition (f : BinaryPolynomial_1) (lam : ℚ) (htop : NonvanishingThetaIndex f lam 2) (homogeneous_pred : 0 < lam)
    (trace_bound_of_entry_bounds : (divided_difference_bound f lam 2).natTrailingDegree = 0) :
    ∃ (c : ℚ) (b g : Polynomial ℚ), c ≠ 0 ∧
      f = C c * X 1 ^ 2 + X 1 * Polynomial.aeval (X 0) b + Polynomial.aeval (X 0) g := by
  obtain ⟨hle, m₀, hm₀, hwt⟩ := htop
  have h2 : wt lam (Finsupp.single 1 2) = 2 := by simp [wt]
  have hc : f.coeff (Finsupp.single 1 2) ≠ 0 := by
    have eva_108 : divided_difference_bound f lam 2 ≠ 0 := by
      intro h0
      have h := coeff_weighted_slice f lam 2 m₀ hwt
      rw [h0, Polynomial.coeff_zero] at h
      exact (mem_support_iff.mp hm₀) h.symm
    have h := coeff_weighted_slice f lam 2 _ h2
    have hz : (Finsupp.single (1 : Fin 2) 2) 0 = 0 := by simp
    rw [hz] at h
    rcases Polynomial.natTrailingDegree_eq_zero.mp trace_bound_of_entry_bounds with h' | h'
    · exact absurd h' eva_108
    · rwa [h] at h'
  have hsup : ∀ m ∈ f.support, m 1 ≤ 2 ∧ (m 1 = 2 → m 0 = 0) := by
    intro m hm
    have h := hle m hm
    unfold wt at h
    have h0 : (0 : ℚ) ≤ (m 0 : ℚ) * lam := mul_nonneg (Nat.cast_nonneg _) homogeneous_pred.le
    refine ⟨by exact_mod_cast (show (m 1 : ℚ) ≤ 2 by linarith), fun h1 => ?_⟩
    rw [h1] at h
    push_cast at h
    by_contra eva_108
    have hpos : (0 : ℚ) < m 0 := by exact_mod_cast Nat.pos_of_ne_zero eva_108
    have := mul_pos hpos homogeneous_pred
    linarith
  refine ⟨f.coeff (Finsupp.single 1 2),
    ∑ m ∈ f.support.filter (fun m => m 1 = 1), Polynomial.monomial (m 0) (f.coeff m),
    ∑ m ∈ (f.support.filter (fun m => ¬ m 1 = 1)).filter (fun m => m 1 = 0),
      Polynomial.monomial (m 0) (f.coeff m), hc, ?_⟩
  have hA : ∑ m ∈ f.support.filter (fun m => m 1 = 1), monomial m (f.coeff m) =
      X 1 * Polynomial.aeval (X 0)
        (∑ m ∈ f.support.filter (fun m => m 1 = 1), Polynomial.monomial (m 0) (f.coeff m)) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [binary_monomial_eq_mul_aeval, (Finset.mem_filter.mp hm).2, pow_one]
  have hB : ∑ m ∈ (f.support.filter (fun m => ¬ m 1 = 1)).filter (fun m => m 1 = 0),
      monomial m (f.coeff m) = Polynomial.aeval (X 0)
        (∑ m ∈ (f.support.filter (fun m => ¬ m 1 = 1)).filter (fun m => m 1 = 0),
          Polynomial.monomial (m 0) (f.coeff m)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [binary_monomial_eq_mul_aeval, (Finset.mem_filter.mp hm).2, pow_zero, one_mul]
  have hC : ∑ m ∈ (f.support.filter (fun m => ¬ m 1 = 1)).filter (fun m => ¬ m 1 = 0),
      monomial m (f.coeff m) = C (f.coeff (Finsupp.single 1 2)) * X 1 ^ 2 := by
    rw [C_mul_X_pow_eq_monomial]
    refine Finset.sum_eq_single _ (fun m hm eva_108 => ?_) (fun hn => ?_)
    · exfalso
      apply eva_108
      simp only [Finset.mem_filter] at hm
      obtain ⟨⟨h_loc_8925, h1⟩, h0⟩ := hm
      obtain ⟨par_101, h_arg_13802⟩ := hsup m h_loc_8925
      have h12 : m 1 = 2 := by omega
      exact Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp [h_arg_13802 h12], by simp [h12]⟩)
    · exfalso
      exact hn (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc, by simp⟩, by simp⟩)
  conv_lhs => rw [f.as_sum, ← Finset.sum_filter_add_sum_filter_not f.support (fun m => m 1 = 1),
    ← Finset.sum_filter_add_sum_filter_not (f.support.filter fun m => ¬ m 1 = 1)
      (fun m => m 1 = 0)]
  rw [hA, hB, hC]
  ring

def finite_polynomial_system_estimate (D : BinaryPolynomial_1) : BinaryPolynomial_1 →ₐ[ℚ] BinaryPolynomial_1 := aeval ![X 0, X 1 + D]

theorem shear_first_variable (D : BinaryPolynomial_1) : finite_polynomial_system_estimate D (X 0) = X 0 := by simp [finite_polynomial_system_estimate]

theorem shear_second_variable (D : BinaryPolynomial_1) : finite_polynomial_system_estimate D (X 1) = X 1 + D := by simp [finite_polynomial_system_estimate]

theorem polynomial_estimate_constant (D : BinaryPolynomial_1) (r : ℚ) : finite_polynomial_system_estimate D (C r) = C r := by simp [finite_polynomial_system_estimate, algebraMap_eq]

theorem substitution_fixes_aeval_first (D : BinaryPolynomial_1) (p : Polynomial ℚ) :
    finite_polynomial_system_estimate D (Polynomial.aeval (X 0) p) = Polynomial.aeval (X 0) p := by
  rw [← Polynomial.aeval_algHom_apply, shear_first_variable]

theorem aeval_homogeneous_shift (d : Polynomial ℚ) :
    (finite_polynomial_system_estimate (Polynomial.aeval (X 0) d)).comp (finite_polynomial_system_estimate (Polynomial.aeval (X 0) (-d))) =
      AlgHom.id ℚ BinaryPolynomial_1 := by
  refine algHom_ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, shear_first_variable]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, shear_second_variable, map_add, substitution_fixes_aeval_first, map_neg]
    ring

theorem aeval_ternary_specialization (z : Fin 2 → ℚ) (p : Polynomial ℚ) :
    eval z (Polynomial.aeval (X 0) p) = p.eval (z 0) := by
  have h := Polynomial.aeval_algHom_apply (aeval z : BinaryPolynomial_1 →ₐ[ℚ] ℚ) (X 0) p
  rw [aeval_X, Polynomial.coe_aeval_eq_eval] at h
  rw [← coe_aeval_eq_eval]
  exact h.symm

theorem exists_field_model_of_saturation (c : ℚ) (b g : Polynomial ℚ) (hc : c ≠ 0) :
    binary_polynomial_condition (C c * X 1 ^ 2 + X 1 * Polynomial.aeval (X 0) b + Polynomial.aeval (X 0) g) := by
  set d : Polynomial ℚ := Polynomial.C (2 * c)⁻¹ * (b - Polynomial.C (b.eval 0)) with hd
  have h2 : (2 : Polynomial ℚ) * Polynomial.C c * Polynomial.C (2 * c)⁻¹ = 1 := by
    rw [← map_ofNat Polynomial.C 2, ← map_mul, ← map_mul,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero hc), map_one]
  have hb : b = Polynomial.C (b.eval 0) + 2 * Polynomial.C c * d := by
    rw [hd]
    linear_combination -(b - Polynomial.C (b.eval 0)) * h2
  have hB : Polynomial.aeval (X 0 : BinaryPolynomial_1) b =
      C (b.eval 0) + 2 * C c * Polynomial.aeval (X 0) d := by
    conv_lhs => rw [hb]
    simp only [map_add, map_mul, Polynomial.aeval_C, map_ofNat, algebraMap_eq]
  have has_matrix_derivative_at_ratio : d.eval 0 = 0 := by simp [hd]
  let σ : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1 := AlgEquiv.ofAlgHom (finite_polynomial_system_estimate (Polynomial.aeval (X 0) (-d)))
    (finite_polynomial_system_estimate (Polynomial.aeval (X 0) d)) (by simpa using aeval_homogeneous_shift (-d)) (aeval_homogeneous_shift d)
  have hσ : ∀ p, σ p = finite_polynomial_system_estimate (Polynomial.aeval (X 0) (-d)) p := fun _ => rfl
  refine ⟨σ, c, b.eval 0, g + Polynomial.C c * d ^ 2 - b * d, ?_, ?_⟩
  · simp only [energy_gap_le_perturbed_norm_sq, hσ, shear_first_variable, shear_second_variable, ev, map_add, eval_X, aeval_ternary_specialization]
    simp [has_matrix_derivative_at_ratio]
  · rw [hσ]
    simp only [map_add, map_mul, map_pow, map_sub, map_neg, polynomial_estimate_constant, shear_second_variable, substitution_fixes_aeval_first,
      Polynomial.aeval_C, algebraMap_eq]
    rw [hB]
    ring

end PolynomialEquivalence

theorem polynomial_values_pairing_condition_holds : polynomial_values_pairing_condition := by
  intro f lam htop homogeneous_pred trace_bound_of_entry_bounds
  obtain ⟨c, b, g, hc, rfl⟩ := PolynomialEquivalence.affine_chart_of_stalk_condition f lam htop homogeneous_pred trace_bound_of_entry_bounds
  exact PolynomialEquivalence.exists_field_model_of_saturation c b g hc

end w_arith.Deduction_1.BinaryValues_1
