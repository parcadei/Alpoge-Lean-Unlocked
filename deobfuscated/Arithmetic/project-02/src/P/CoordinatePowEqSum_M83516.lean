module
public import P.PolynomialDataOfCore_M61433

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Mie_100 k K] {σ : ValuativeRankOneBounds} {ξ υ : K}
  {x : σ.ChartCoefficientIndex → k}

namespace ValuativeRankOneBounds
omit [IsAlgClosed k] [Mie_100 k K] in
private theorem valuation_const_le_one (P : PadicComplexValuation k K) (a : k) : P.1 (algebraMap k K a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (P.2.2 a ha).le

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem valuation_coefficient_map_le_pow (P : PadicComplexValuation k K) {μ : ℤᵐ⁰} (d : ℕ) (q : k[X][Y]) {w u v : K}
    (hw : P.1 w ≤ μ) (hu : P.1 u ≤ μ) (wed_100 : P.1 v ≤ μ) : P.1 (polynomial_map_of_coefficients d q w u v) ≤ μ ^ d := by
  unfold polynomial_map_of_coefficients
  refine Valuation.map_sum_le _ fun j hj => Valuation.map_sum_le _ fun i hi => ?_
  simp only [Finset.mem_range] at hi hj
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
  calc _ ≤ 1 * μ ^ i * μ ^ j * μ ^ (d - i - j) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' (valuation_const_le_one P _) (pow_le_pow_left' hu i))
          (pow_le_pow_left' wed_100 j)) (pow_le_pow_left' hw _)
    _ = μ ^ d := by rw [one_mul, ← pow_add, ← pow_add]; congr 1; omega

private theorem eq_right_of_mul_ge {a b A B : ℤᵐ⁰} (ha : a ≤ A) (hb : b ≤ B) (hA : A ≠ 0) (h : A * B ≤ a * b) :
    b = B := by
  by_contra eva_108
  have hlt : A * b < A * B := (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hA)).2 (lt_of_le_of_ne hb eva_108)
  exact (h.trans (mul_le_mul' ha le_rfl)).not_gt hlt

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem Core.coordinate_pow_eq_sum (h : Core x) (hc : σ.MonicFamilyConditions ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x)) (b : Fin 2)
    (j : Fin 3) :
    σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) (σ.base b) j ^ (4 * σ.eight_times_genus_sub_one + 1) =
      ∑ b', polynomial_map_of_coefficients (3 * σ.eight_times_genus_sub_one + 1) (indexed_bivariate_entry x b j b')
          (σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) (σ.base b') 0)
          (σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) (σ.base b') 1)
          (σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) (σ.base b') 2) *
        (σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) (σ.base b') 0 *
          polynomial_map_of_coefficients (σ.eight_times_genus_sub_one - 1) (derivative (exists_local_hypersurface_presentation x (σ.base b')))
            (σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) (σ.base b') 0)
            (σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) (σ.base b') 1)
            (σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) (σ.base b') 2)) := by
  have hn : 1 ≤ σ.eight_times_genus_sub_one := by have := σ.two_le; unfold eight_times_genus_sub_one; omega
  have hb := hc.presentation_derivative_ne_zero
  have key := (hb.1.bivariate_eval_eq_iff_dvd_sub hb.2.1 σ.eight_times_genus_sub_one (4 * (4 * σ.eight_times_genus_sub_one + 1)) _ _).2 (h.cover b j)
  have hF : ∀ c d q, bivariate_eval_term ξ υ (exists_local_hypersurface_presentation x σ.subfield_degree_condition_holds_1) σ.eight_times_genus_sub_one (4 * d) (σ.polynomial_coordinate_value (section_polynomial x) c d q) =
      polynomial_map_of_coefficients d q (σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c 0)
        (σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c 1) (σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c 2) :=
    fun c d q => hc.chart_coordinate_evaluation c d q
  rw [show 4 * (4 * σ.eight_times_genus_sub_one + 1) = (4 * σ.eight_times_genus_sub_one + 1) * 4 by ring, bivariate_eval_term_pow] at key
  refine key.trans ?_
  rw [show (4 * σ.eight_times_genus_sub_one + 1) * 4 = 4 * (3 * σ.eight_times_genus_sub_one + 1) + (4 + 4 * (σ.eight_times_genus_sub_one - 1)) by omega]
  rw [← Finset.sum_congr rfl fun b' _ => one_smul k (σ.polynomial_coordinate_value (section_polynomial x) (σ.base b') (3 * σ.eight_times_genus_sub_one + 1)
    (indexed_bivariate_entry x b j b') * (section_polynomial x (σ.s (σ.base b') 0) * σ.bivariate_polynomial_1 (exists_local_hypersurface_presentation x) (section_polynomial x) (σ.base b'))),
    bivariate_eval_sum_smul]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [one_smul, bivariate_eval_term_mul, bivariate_eval_term_mul, hF]
  exact congrArg _ (congrArg _ (hF _ _ _))

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem chart_coordinate_specialization (hc : σ.MonicFamilyConditions ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x)) (c : σ.Γ) :
    σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c 0 *
        polynomial_map_of_coefficients (σ.eight_times_genus_sub_one - 1) (derivative (exists_local_hypersurface_presentation x c))
          (σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c 0)
          (σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c 1)
          (σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c 2) =
      σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c 0 ^ σ.eight_times_genus_sub_one *
        aevalAeval (σ.x_coord ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c) (σ.affine_y ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c)
          (derivative (exists_local_hypersurface_presentation x c)) := by
  have hn : 1 ≤ σ.eight_times_genus_sub_one := by have := σ.two_le; unfold eight_times_genus_sub_one; omega
  have hp := hc.chart_coordinate_eval_1 c
  have hF := hc.chart_coordinate_evaluation c (σ.eight_times_genus_sub_one - 1) (derivative (exists_local_hypersurface_presentation x c))
  unfold eval_bivariate_triple at hp
  rw [hc.natDegree_eq] at hp
  rw [← hp, ← hF]
  simp only [bivariate_polynomial_value]
  rw [show 4 * σ.eight_times_genus_sub_one = 4 + 4 * (σ.eight_times_genus_sub_one - 1) by omega, bivariate_eval_term_mul]
  rfl

omit [IsAlgClosed k] [Mie_100 k K] in
theorem Core.section_condition_at_either_base (h : Core x) (hc : σ.MonicFamilyConditions ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x)) (P : PadicComplexValuation k K) :
    σ.valuation_class_condition ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) (σ.base 0) P ∨
      σ.valuation_class_condition ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) (σ.base 1) P := by
  classical
  have hn : 1 ≤ σ.eight_times_genus_sub_one := by have := σ.two_le; unfold eight_times_genus_sub_one; omega
  let S : Fin 2 → Fin 3 → K := fun b j => σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) (σ.base b) j
  obtain ⟨⟨b, j⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 2 × Fin 3))
    (fun p => P.1 (S p.1 p.2)) Finset.univ_nonempty
  have hle : ∀ b' j', P.1 (S b' j') ≤ P.1 (S b j) := fun b' j' => hmax ⟨b', j'⟩ (Finset.mem_univ _)
  have hμ : P.1 (S b j) ≠ 0 := by
    intro h0
    have h_loc_19828 := le_antisymm ((hle 0 0).trans h0.le) zero_le
    exact hc.ne_zero _ ((Valuation.zero_iff _).1 h_loc_19828)
  have ten_101 : ∀ m, P.1 (S b j) ^ m ≠ 0 := fun m => pow_ne_zero _ hμ
  have local_valuation_transfer_of_variable_family := h.coordinate_pow_eq_sum hc b j
  have hex : ∃ b', P.1 (S b j) ^ (4 * σ.eight_times_genus_sub_one + 1) ≤
      P.1 (polynomial_map_of_coefficients (3 * σ.eight_times_genus_sub_one + 1) (indexed_bivariate_entry x b j b') (S b' 0) (S b' 1) (S b' 2) *
        (S b' 0 * polynomial_map_of_coefficients (σ.eight_times_genus_sub_one - 1) (derivative (exists_local_hypersurface_presentation x (σ.base b'))) (S b' 0) (S b' 1) (S b' 2))) := by
    by_contra eva_108
    simp only [not_exists, not_le] at eva_108
    have hlt := Valuation.map_sum_lt (P.1) (s := Finset.univ) (ten_101 _) fun b' _ => eva_108 b'
    rw [← local_valuation_transfer_of_variable_family, map_pow] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨b', hb'⟩ := hex
  have hH := valuation_coefficient_map_le_pow P (3 * σ.eight_times_genus_sub_one + 1) (indexed_bivariate_entry x b j b') (hle b' 0) (hle b' 1) (hle b' 2)
  have hQ := valuation_coefficient_map_le_pow P (σ.eight_times_genus_sub_one - 1) (derivative (exists_local_hypersurface_presentation x (σ.base b'))) (hle b' 0) (hle b' 1)
    (hle b' 2)
  rw [map_mul, map_mul] at hb'
  rw [show P.1 (S b j) ^ (4 * σ.eight_times_genus_sub_one + 1) =
      P.1 (S b j) ^ (3 * σ.eight_times_genus_sub_one + 1) * (P.1 (S b j) * P.1 (S b j) ^ (σ.eight_times_genus_sub_one - 1)) by
    rw [← pow_succ', ← pow_add]; congr 1; omega] at hb'
  have h1 := eq_right_of_mul_ge hH (mul_le_mul' (hle b' 0) hQ) (ten_101 _) hb'
  have h2 : P.1 (S b' 0) = P.1 (S b j) := by
    refine eq_right_of_mul_ge hQ (hle b' 0) (ten_101 _) ?_
    rw [mul_comm _ (P.1 (S b' 0)), h1, mul_comm]
  have h3 : P.1 (polynomial_map_of_coefficients (σ.eight_times_genus_sub_one - 1) (derivative (exists_local_hypersurface_presentation x (σ.base b'))) (S b' 0) (S b' 1) (S b' 2)) =
      P.1 (S b j) ^ (σ.eight_times_genus_sub_one - 1) := by
    refine eq_right_of_mul_ge (hle b' 0) hQ hμ ?_
    rw [h1]
  have hS0 : S b' 0 ≠ 0 := fun h0 => hμ (by rw [← h2, h0, map_zero])
  have mem_adjoint_orbit_approximation_1 := chart_coordinate_specialization hc (σ.base b')
  have hsplit : ∀ z : K, z ^ σ.eight_times_genus_sub_one = z * z ^ (σ.eight_times_genus_sub_one - 1) := fun z => by
    rw [← pow_succ']; congr 1; omega
  rw [hsplit, mul_assoc] at mem_adjoint_orbit_approximation_1
  have h_loc_20245 := mul_left_cancel₀ hS0 mem_adjoint_orbit_approximation_1
  have hlo_168 : σ.valuation_class_condition ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) (σ.base b') P := by
    refine ⟨?_, ?_⟩
    · change P.1 (S b' 1 / S b' 0) ≤ 1
      rw [map_div₀, h2]
      exact (div_le_one₀ (zero_lt_iff.2 hμ)).2 (hle b' 1)
    · have wed_100 := congrArg P.1 h_loc_20245
      rw [h3, map_mul, map_pow, h2] at wed_100
      exact (mul_eq_left₀ (ten_101 _)).1 wed_100.symm
  fin_cases b'
  · exact Or.inl hlo_168
  · exact Or.inr hlo_168

theorem Core.auxiliary_transform_representation (h : Core x) (hc : σ.MonicFamilyConditions ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x)) (c : σ.Γ)
    (s : σ.FilteredRationalSection) : σ.section_value ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) s =
      σ.weighted_bivariate_value ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c (σ.wt s) (auxiliary_variable_polynomial_transform x c s) :=
  (hc.affine_chart_sections_iff_eval_eq c _ (auxiliary_transform_degree_bound x c s)).1 (h.transition c s)

theorem Core.section_mem_power_span (h : Core x) (hc : σ.MonicFamilyConditions ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x)) (s : σ.FilteredRationalSection) :
    σ.section_value ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) s ∈ power_span_1 k ξ (σ.wt s) :=
  hc.bivariate_value_change_of_coordinates (h.section_condition_at_either_base hc) (h.auxiliary_transform_representation hc _ s)

theorem Core.chart_coordinate_relative_derivation (h : Core x) (hc : σ.MonicFamilyConditions ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x)) {c : σ.Γ}
    {P : PadicComplexValuation k K} (hP : σ.valuation_class_condition ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c P) :
    derivation_regular_at (((4 : ℕ) : ℤ) • relative_derivation_at k ξ) (σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c 0) P := by
  have com_102 := hc.affine_valuation_estimate hP (σ.wt (σ.s c 0)) (auxiliary_variable_polynomial_transform x c (σ.s c 0))
  rw [← h.auxiliary_transform_representation hc c (σ.s c 0)] at com_102
  have h_loc_2874 : σ.section_value ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) (σ.s c 0) =
      σ.chart_coordinate ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c 0 := by
    change σ.bivariate_polynomial_value ξ υ (exists_local_hypersurface_presentation x) (σ.wt (σ.s c 0)) _ = σ.bivariate_polynomial_value ξ υ (exists_local_hypersurface_presentation x) 4 _
    rw [σ.weight_eq_four]
  rw [h_loc_2874, σ.weight_eq_four] at com_102
  unfold derivation_regular_at
  rw [com_102]
  have mat_106 := hc.energy_gap_le_perturbed_norm_sq c
  have hx := hP.1
  have hy := valuation_le_one_of_monic P mat_106.monic mat_106.aeval_eq_zero hx
  obtain ⟨q, hq⟩ := h.unit c
  have he := congrArg (aevalAeval (σ.x_coord ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c)
    (σ.affine_y ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c)) hq
  rw [map_sub, map_mul, map_mul, mat_106.aeval_eq_zero, zero_mul, sub_eq_zero, map_pow] at he
  have h1 : P.1 (aevalAeval (σ.x_coord ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c) (σ.affine_y ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c)
      (auxiliary_variable_polynomial_transform x c (σ.s c 0))) * P.1 (aevalAeval (σ.x_coord ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c)
      (σ.affine_y ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c) (chart_bivariate_polynomial x c)) = 1 := by
    rw [← map_mul, he, map_pow, hP.2, one_pow]
  have hN := le_antisymm (bivariate_evaluation_valuation_le_one P hx hy _)
    (h1.symm.le.trans (mul_le_of_le_one_right' (bivariate_evaluation_valuation_le_one P hx hy _)))
  rw [hN, one_mul]

end ValuativeRankOneBounds

end w_arith.scalar_extension_condition_1
