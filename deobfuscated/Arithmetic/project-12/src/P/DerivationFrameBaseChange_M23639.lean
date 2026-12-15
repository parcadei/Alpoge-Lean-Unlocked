import P.ExistsUniformValuationBoundOfIsAlgebra_M67911

noncomputable section
namespace w_arith.distance_configuration_condition.DiscreteValuation
open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1 Equiv

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F} {v : Valuation F Γ}
  {b : Fin 4 → F} {κ t : F}

section
variable {σ : Type} [SetLike σ F] [SubringClass σ F] {O : σ} (hD : ∀ g ∈ O, D g ∈ O) (hl : lam D b ∈ O)
  (ho : def_101 D b ∈ O) (hκ : κ ∈ O) (h7 : (7 : F)⁻¹ ∈ O) (hw : wt b ∈ O)
include hD hl ho hκ h7 hw in
omit [CharZero F] in
theorem derivation_frame_base_change : bilinear_indexed_matrix D b ∈ O ∧ ZeroFreePolydisc D b κ ∈ O := by
  have a1 := hD _ hl
  have a2 := hD _ ho
  simp only [bilinear_indexed_matrix, ZeroFreePolydisc, hypersurface_coefficient_family, eval_append_rename_right, div_eq_mul_inv]
  exact ⟨by vr, by vr⟩
end

omit [CharZero F] in
theorem exists_embedding_transcendental_image {R : Subalgebra K F} [CharZero K] (hD : ∀ g ∈ R, D g ∈ R) (hb : ∀ i, b i ∈ R ∧ (b i)⁻¹ ∈ R)
    (hκ : κ ∈ R) : (def_101 D b + κ) ^ 7 ∈ R ∧ homogeneous_triple_comparison D b κ ∈ R ∧ bilinear_indexed_matrix D b ∈ R ∧ ZeroFreePolydisc D b κ ∈ R := by
  have r : ∀ i j, b i / b j ∈ R := fun i j => div_eq_mul_inv (b i) _ ▸ mul_mem (hb i).1 (hb j).2
  have o : ∀ i j, exists_integral_adjoint_separator D (b i / b j) ∈ R := fun i j => by
    rw [exists_integral_adjoint_separator, div_eq_mul_inv (D _), inv_div]; exact mul_mem (hD _ (r i j)) (r j i)
  have a : (def_101 D b + κ) ^ 7 ∈ R := pow_mem (add_mem (o 0 1) hκ) 7
  refine ⟨a, ?_, derivation_frame_base_change hD (o 1 3) (o 0 1) hκ (by simpa only [map_inv₀, map_ofNat] using R.algebraMap_mem (7 : K)⁻¹) ?_⟩
  · rw [homogeneous_triple_comparison, div_eq_mul_inv (_ * _), inv_div]
    exact mul_mem (mul_mem (mul_mem (r 0 3) (r 1 3)) (r 3 2)) a
  · rw [wt, div_eq_mul_inv (_ ^ 2), ← inv_pow, inv_div]
    exact mul_mem (r 0 1) (mul_mem (pow_mem (r 1 3) 2) (pow_mem (r 3 2) 3))

variable (wed_100 : Place_1 K v) (ht : sum_109 (v t) = 1) (hE : ∀ g ∈ v.valuationSubring, D g ∈ v.valuationSubring)
  (hb : ∀ i, b i ≠ 0) (hκ : κ ∈ v.valuationSubring)

include hE in
omit [CharZero F] in
theorem log_derivative_integral_of_unit {g : F} (h : v g = 1) : exists_integral_adjoint_separator D g ∈ v.valuationSubring := by
  rw [exists_integral_adjoint_separator, div_eq_mul_inv]; exact mul_mem (hE g h.le) (exists_inverse_with_denominator_1 h)

include wed_100 ht hE hb hκ
omit [CharZero F] in
theorem valuation_triple_comparison_le_one (h2 : v (b 2 / b 3) = 1) (h : ∀ i, sum_109 (v (b i / b 3)) = 0 ∨ 7 ≤ sum_109 (v (b i / b 3))) :
    v (homogeneous_triple_comparison D b κ) ≤ 1 := by
  have n := fun i => div_ne_zero (hb i) (hb 3)
  have p := fun i => coordinate_pow_mem_of_homogeneous_system (E := D) wed_100 ht hE (n i) (Int.toNat_of_nonneg (by have := h i; omega)).symm
  have le : ∀ i, v (b i / b 3) ≤ 1 := fun i => (valuation_le_one_iff_nonneg wed_100).2 (by have := h i; omega)
  have e : def_101 D b = exists_integral_adjoint_separator D (b 0 / b 3) - exists_integral_adjoint_separator D (b 1 / b 3) := by
    rw [def_101, integral_adjoint_separator_div_2 (hb 0) (hb 1), integral_adjoint_separator_div_2 (hb 0) (hb 3), integral_adjoint_separator_div_2 (hb 1) (hb 3)]; ring
  have a : v (t * (def_101 D b + κ)) ≤ 1 := by
    rw [e, mul_add, mul_sub]
    exact (add_mem (sub_mem (p 0).2.2.2.1 (p 1).2.2.2.1) (mul_mem (p 0).1.le hκ) : _ ∈ v.valuationSubring)
  have exi_138 : ∀ i, 7 ≤ sum_109 (v (b i / b 3)) → v (b i / b 3) * v (def_101 D b + κ) ^ 7 ≤ 1 := fun i z => by
    rw [(p i).2.1]
    refine (mul_le_mul' (pow_le_pow_of_le_one zero_le' (p i).1.le (show 7 ≤ _ by omega)) le_rfl).trans ?_
    rw [← mul_pow, ← map_mul]
    exact pow_le_one₀ zero_le' a
  rw [homogeneous_triple_comparison, map_mul, map_div₀ v (_ * _), map_mul, map_pow, h2, div_one]
  rcases h 0 with z0 | z0
  · rw [mul_assoc]
    refine mul_le_one' (le 0) ((h 1).elim (fun map_zeta_ratio_inv_action => mul_le_one' (le 1) (pow_le_one₀ zero_le' ?_)) (exi_138 1))
    rw [e]
    exact (add_mem (sub_mem (log_derivative_integral_of_unit hE (valuation_linear_fraction_eq_one wed_100 (n 0) z0)) (log_derivative_integral_of_unit hE (valuation_linear_fraction_eq_one wed_100 (n 1) map_zeta_ratio_inv_action))) hκ :
      _ ∈ v.valuationSubring)
  · rw [mul_right_comm]
    exact mul_le_one' (exi_138 0 z0) (le 1)

theorem ratio_order_dichotomy (h1 : v (b 1 / b 3) = 1) (h2 : v (b 2 / b 3) = 1)
    (h : sum_109 (v (b 0 / b 1)) = 0 ∨ 7 ≤ sum_109 (v (b 0 / b 1))) : v (ZeroFreePolydisc D b κ) ≤ 1 ∧
    (v (ZeroFreePolydisc D b κ) = 1 → sum_109 (v (b 0 / b 1)) = 0 ∨ sum_109 (v (b 0 / b 1)) = 8) ∧
    (sum_109 (v (b 0 / b 1)) = 8 → v (lam D b) = 1 → (∃ c : K, v (b 1 / b 3 - algebraMap K F c) < 1) →
      v (hypersurface_coefficient_family D b 1 - eval_append_rename_right D b κ - first_variable_not_mem_ideal D b) < v (first_variable_not_mem_ideal D b)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, sum_109 (v (b 0 / b 1)) = m := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  have symmetric_shear_conjugation := div_ne_zero (hb 0) (hb 1)
  have l : lam D b ∈ v.valuationSubring := log_derivative_integral_of_unit hE h1
  have l' := hE _ l
  have inv_seven_mem_valuation_subring : (7 : F)⁻¹ ∈ v.valuationSubring := by simpa using inv_nat_cast_mem_valuation_subring wed_100 7
  obtain ⟨a1, a2, a3⟩ := lead wed_100 ht hE symmetric_shear_conjugation hm (X := hypersurface_coefficient_family D b 1 - eval_append_rename_right D b κ) l
    (show lam D b ^ 2 - D (lam D b) - 12 * 7⁻¹ * lam D b * κ ∈ _ by vr)
    (show -(6 * 7⁻¹ * lam D b * κ ^ 2) ∈ _ by vr) (by simp only [hypersurface_coefficient_family, eval_append_rename_right, def_101]; ring) (by omega)
  have e : v (ZeroFreePolydisc D b κ) = v (b 0 / b 1 * (hypersurface_coefficient_family D b 1 - eval_append_rename_right D b κ) ^ 4) := by
    rw [ZeroFreePolydisc, wt, map_mul, map_mul, map_div₀ v (_ ^ 2), map_pow, map_pow v _ 3, h1, h2, map_mul]; simp
  rw [e, hm]
  refine ⟨a1, fun z => (Classical.em (m = 0)).imp (by omega) fun y => by have := a2 y z; omega, ?_⟩
  rintro number_field_eq l1 ⟨c, hc⟩
  obtain rfl : m = 8 := by omega
  refine (a3 rfl (.inl ?_)).1
  have d1 : v (D (b 1 / b 3 - algebraMap K F c)) = 1 := by
    rw [lam, exists_integral_adjoint_separator, map_div₀, h1, div_one] at l1
    rwa [map_sub, D.map_algebraMap, sub_zero]
  generalize b 1 / b 3 - algebraMap K F c = s at hc d1
  have s0 : s ≠ 0 := fun z => by simp [z] at d1
  have t0 : t ≠ 0 := fun z => by simp [z, sum_compl_eq_zero_of_nonneg] at ht
  have zero_dependent_over_transport := (valuation_le_one_iff_nonneg wed_100).1 hc.le
  have s1 : sum_109 (v s) = 1 := by
    have p : v (t * exists_integral_adjoint_separator D s) ≤ 1 := (coordinate_pow_mem_of_homogeneous_system (E := D) wed_100 ht hE s0 (Int.toNat_of_nonneg zero_dependent_over_transport).symm).2.2.2.1
    rw [exists_integral_adjoint_separator, map_mul, map_div₀, d1, mul_one_div, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 s0)),
      valuation_entry_le_factor_mul_norm_sq wed_100 t0 s0, ht] at p
    have : sum_109 (v s) ≠ 0 := fun z => hc.ne (valuation_linear_fraction_eq_one wed_100 s0 z)
    omega
  have f1 : v (b 0 / b 1 / s ^ 8) = 1 :=
    period_jacobian_relation (pow_ne_zero 8 s0) (by rw [map_pow]; exact (coordinate_pow_mem_of_homogeneous_system (E := D) wed_100 s1 hE symmetric_shear_conjugation hm).2.1)
  have c1 : ∀ n : ℕ, n ≠ 0 → v (n : F) = 1 := fun n z =>
    valuation_linear_fraction_eq_one wed_100 (Nat.cast_ne_zero.2 z) (by simpa using wed_100.2 (n : K))
  have polynomial_criterion_of_valuation_bounds : v (8 * D s) = 1 := by rw [map_mul, d1, mul_one]; simpa using c1 8 (by norm_num)
  have h_loc_5450 : v 56 = 1 := by simpa using c1 56 (by norm_num)
  have subgroup_image_eq_orbit : v (s * exists_integral_adjoint_separator D (b 0 / b 1)) = 1 := by
    have : s * exists_integral_adjoint_separator D (b 0 / b 1) = 8 * D s + s * exists_integral_adjoint_separator D (b 0 / b 1 / s ^ 8) := by
      rw [integral_adjoint_separator_div_2 symmetric_shear_conjugation (pow_ne_zero 8 s0), exists_integral_adjoint_separator, exists_integral_adjoint_separator, D.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; field_simp; ring
    rw [this, Valuation.map_add_eq_of_lt_left, polynomial_criterion_of_valuation_bounds]
    rw [polynomial_criterion_of_valuation_bounds, map_mul]
    exact (drop rfl (log_derivative_integral_of_unit hE f1)).trans_lt hc
  rw [show b 0 / b 1 * (lam D b * exists_integral_adjoint_separator D (b 0 / b 1) ^ 2 / 56) ^ 4 =
    b 0 / b 1 / s ^ 8 * (lam D b * (s * exists_integral_adjoint_separator D (b 0 / b 1)) ^ 2 / 56) ^ 4 by field_simp, map_mul, map_pow,
    map_div₀ v (_ * _), map_mul, map_pow, f1, l1, subgroup_image_eq_orbit, h_loc_5450]
  simp

end w_arith.distance_configuration_condition.DiscreteValuation
