import P.ExistsFieldExtensionOfIntegral_M16617

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

open NumberField Height Module Polynomial

namespace abs_value_of_polynomial_eval

theorem exists_splitting_generator (f : ℤ[X]) (d : ℕ) (hf : f.natDegree = d) :
    ∃ α : Fin d → ℂ, is_root_family f α := by
  have hinj : Function.Injective (algebraMap ℤ ℂ) := (algebraMap ℤ ℂ).injective_int
  set p := f.map (algebraMap ℤ ℂ) with h_loc_5588
  have hcard : Multiset.card p.roots = d := by
    rw [IsAlgClosed.card_roots_eq_natDegree, h_loc_5588, natDegree_map_eq_of_injective hinj, hf]
  have hp : C p.leadingCoeff * (p.roots.map fun a => X - C a).prod = p :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  set l := p.roots.toList with h_arg_66
  have hl : l.length = d := by rw [h_arg_66, Multiset.length_toList, hcard]
  subst hl
  clear_value l
  have hroots : p.roots = (l : Multiset ℂ) := by rw [h_arg_66, Multiset.coe_toList]
  refine ⟨fun i => l[(i : ℕ)], ?_⟩
  unfold is_root_family
  rw [← leadingCoeff_map_of_injective hinj]
  show p = C p.leadingCoeff * ∏ i : Fin l.length, (X - C l[(i : ℕ)])
  conv_lhs => rw [← hp]
  congr 1
  rw [hroots, Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_getElem]
  exact Fintype.prod_equiv (finCongr (List.length_map _)) _ _ fun i => by simp

end abs_value_of_polynomial_eval

open abs_value_of_polynomial_eval in
theorem abs_value_of_polynomial_eval : place_comparison_condition := by
  intro discr hsize transform finite_index_condition_55 number_field_polynomial_condition_156 d hd ε hε
  obtain ⟨cs, h_le_4627, hcs⟩ := hsize.2 d
  obtain ⟨cc, h_loc_16871, hcc⟩ := finite_index_condition_55 d (by omega)
  obtain ⟨compact_domain_coordinate_bound, hBD⟩ := number_field_polynomial_condition_156 d ε hε
  refine ⟨cc * cs ^ (d - 2) * compact_domain_coordinate_bound, ?_⟩
  intro f hf hD x y V hxy hV hV0
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    simp at hf
    omega
  obtain ⟨α, hα⟩ := exists_splitting_generator f d hf
  obtain ⟨h_loc_2894, g, β, hg, hgl, h_mem_12, hβ, h_lt_1081⟩ := transform f d x y V α hf hα hxy hV hV0
  have eva_108 : ∀ i, (x : ℂ) - α i * y ≠ 0 := by
    intro i h
    apply hV0
    have : (V : ℂ) = 0 := by
      rw [h_loc_2894, Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero]
    exact_mod_cast this
  obtain ⟨a, b, hab⟩ := hcc α x y eva_108
  obtain ⟨-, hdisc⟩ := discr ℤ ℂ f d α eq_zero_of_rat_mul_integral hα
  set P := ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ with h_loc_20177
  have hsq : √|(f.discr : ℝ)| = |(f.leadingCoeff : ℝ)| ^ (d - 1) * P := by
    have h1 : |(f.discr : ℝ)| = (|(f.leadingCoeff : ℝ)| ^ (d - 1) * P) ^ 2 := by
      have := congrArg norm hdisc
      simp only [algebraMap_int_eq, eq_intCast, norm_mul, norm_pow, Complex.norm_intCast,
        norm_prod] at this
      rw [this, mul_pow, ← pow_mul, show 2 * d - 2 = (d - 1) * 2 by omega, h_loc_20177]
      simp_rw [Finset.prod_pow]
    rw [h1, Real.sqrt_sq (by positivity)]
  obtain ⟨hs1, -, -, -, hM, -⟩ := hcs f eq_zero_of_rat_mul_integral hf
  have hM' := hM α hα
  have h_ne_zero_664 : g.discr ≠ 0 := h_mem_12 ▸ hD
  have hdiam := (hBD g hg h_ne_zero_664 (β a) (hβ a) (β b) (hβ b)).2
  rw [hgl, h_mem_12] at hdiam
  rw [← h_lt_1081 a b, Complex.norm_intCast, Complex.norm_intCast] at hab
  have hVn : |(V : ℝ)| = |(f.leadingCoeff : ℝ)| * ∏ i, ‖(x : ℂ) - α i * y‖ := by
    have := congrArg norm h_loc_2894
    rwa [norm_mul, norm_prod, Complex.norm_intCast, Complex.norm_intCast] at this
  set s := √|(f.discr : ℝ)| with h_arg_579
  have hs0 : 0 < s := Real.sqrt_pos.2 (abs_pos.2 (by exact_mod_cast hD))
  have stable_subspace_of_commuting_span : min |(f.discr : ℝ)| (inv_product_pos_and_le_inv_mul_pow f.discr * s) = s * min (inv_product_pos_and_le_inv_mul_pow f.discr) s := by
    rw [← Real.mul_self_sqrt (abs_nonneg (f.discr : ℝ)), ← h_arg_579, mul_comm s (min _ _),
      min_mul_of_nonneg _ _ hs0.le, min_comm, mul_comm (inv_product_pos_and_le_inv_mul_pow _) s]
  rw [stable_subspace_of_commuting_span] at hdiam
  set A := |(f.leadingCoeff : ℝ)|
  set H := max |(x : ℝ)| |(y : ℝ)|
  set ThetaOrbitSeparation := ∏ i, max 1 ‖α i‖
  set Lp := ∏ i, ‖(x : ℂ) - α i * y‖
  set differential_growth_estimate := ‖β a - β b‖
  have hA : 0 ≤ A := abs_nonneg _
  have hMp : 0 ≤ ThetaOrbitSeparation := Finset.prod_nonneg fun i _ => le_trans zero_le_one (le_max_left _ _)
  have exists_normalized_moment_derivative : d - 1 = (d - 2) + 1 := by omega
  have key : s * H ^ (d - 2) ≤ s * (cc * cs ^ (d - 2) * compact_domain_coordinate_bound * inv_product_pos_and_le_inv_mul_pow V * min (inv_product_pos_and_le_inv_mul_pow f.discr) s *
      PolynomialLinearAlgebra_1.size f ^ (d - 2) * inv_product_pos_and_le_inv_mul_pow (V * f.discr) ^ ε) := by
    calc s * H ^ (d - 2) = A ^ (d - 1) * (H ^ (d - 2) * P) := by rw [hsq]; ring
      _ ≤ A ^ (d - 1) * (cc * ThetaOrbitSeparation ^ (d - 2) * Lp * differential_growth_estimate) := by gcongr
      _ = cc * (A * ThetaOrbitSeparation) ^ (d - 2) * ((A * Lp) * differential_growth_estimate) := by rw [exists_normalized_moment_derivative]; ring
      _ ≤ cc * (cs * PolynomialLinearAlgebra_1.size f) ^ (d - 2) * (|(V : ℝ)| * differential_growth_estimate) := by
          rw [← hVn]; gcongr
      _ ≤ cc * (cs * PolynomialLinearAlgebra_1.size f) ^ (d - 2) *
          (compact_domain_coordinate_bound * inv_product_pos_and_le_inv_mul_pow V * (s * min (inv_product_pos_and_le_inv_mul_pow f.discr) s) * inv_product_pos_and_le_inv_mul_pow (V * f.discr) ^ ε) := by
          gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left key hs0

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
