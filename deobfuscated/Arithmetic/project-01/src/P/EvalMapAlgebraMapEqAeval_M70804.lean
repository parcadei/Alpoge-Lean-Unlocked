import P.ExistsProjectiveEquationsOverBase_M48895
import P.WeightFiltrationComparison_M19995
import P.EquationsBaseChange_M72915
import P.InitialSpaceEqSpan_M36124
import P.PrimitiveDerivationOfSmoothPresentatio_M80292

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3

variable {k : Type} [Field k] [Algebra k ℂ] {N : ℕ}

omit [Algebra k ℂ] in
theorem polynomial_value_sum_smul {K : Type} [Field K] [Algebra k K] {ι : Type} (t : Finset ι) (c : ι → K)
    (w : ι → polynomial_data_5 k K) (y : K) :
    polynomial_value_at (∑ i ∈ t, c i • w i) y = ∑ i ∈ t, c i * polynomial_value_at (w i) y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [polynomial_value_at]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [polynomial_value_at, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
    ring

theorem eval_map_algebra_map_eq_aeval_1 (y : Fin N → ℂ) (F : MvPolynomial (Fin N) k) :
    MvPolynomial.eval y (map (algebraMap k ℂ) F) = aeval y F := by
  rw [MvPolynomial.eval_map, aeval_def]

end w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3

namespace w_arith.Hyperbolic_1.Log_1

open PolynomialValuations_3

theorem basic_compatibility_condition_holds : basic_compatibility_condition := by
  intro intermediate_field_matrix_2 _ h_loc_15221 h_mem_2241 k K _ _ _ _ Y₀ Y n s d g hK hg exh_100
  have : CharZero k := (algebraMap k ℂ).charZero
  choose eval2_smul_of_is_homogeneous b₀ hb₀ hloc using fun b => projective_image_polynomial_condition.local exh_100 b
  have hS : SmoothHomogeneousPresentation Y₀ Y g d n b₀ := ⟨hK, hg, eval2_smul_of_is_homogeneous, hb₀, hloc⟩
  obtain ⟨D⟩ := weight_filtration_comparison hS h_loc_15221 h_mem_2241
  obtain ⟨C₀, G, hG, h_ne_zero_1114, hC₀⟩ := exists_projective_equations_over_base Y hK eval2_smul_of_is_homogeneous
  have h_mem_1423 : ∀ y ∈ C₀.homogeneous_system_of_integral_extension, y ≠ 0 ∧ ∀ (F : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ),
      F.IsHomogeneous e → aeval Y.x F = 0 → aeval y F = 0 := fun y hy => (hC₀ y).1 hy
  have h_exists_114 : ∀ i l, ∃ A : Fin D.S → MvPolynomial (Fin (Y.M + 1)) ℂ, ∀ y ∈ C₀.homogeneous_system_of_integral_extension,
      MvPolynomial.eval y (∑ j, map (algebraMap k ℂ) (D.σ i j) *
        pderiv j (map (algebraMap k ℂ) (D.B l))) =
      MvPolynomial.eval y (∑ l', A l' * map (algebraMap k ℂ) (D.B l')) := by
    intro i l
    obtain ⟨A, hA, hAx⟩ := D.the_104 i l
    refine ⟨fun l' => map (algebraMap k ℂ) (A l'), fun y hy => ?_⟩
    have hH : (∑ j, D.σ i j * pderiv j (D.B l) - ∑ l', A l' * D.B l').IsHomogeneous
        (D.e + D.eB - 1) := by
      have h1 := D.one_le_exponent
      have h2 := D.arithmetic_bound_1
      refine IsHomogeneous.sub ?_ ?_
      · refine IsHomogeneous.sum _ _ _ fun j _ => ?_
        have := (D.indexed_polynomial_eq i j).mul ((D.nonzero_family l).pderiv (i := j))
        convert this using 1
        omega
      · refine IsHomogeneous.sum _ _ _ fun l' _ => ?_
        have := (hA l').mul (D.nonzero_family l')
        convert this using 1
        omega
    have := (h_mem_1423 y hy).2 _ _ hH (by rw [map_sub, hAx, sub_self])
    rw [map_sub, sub_eq_zero] at this
    have e1 : (∑ j, map (algebraMap k ℂ) (D.σ i j) * pderiv j (map (algebraMap k ℂ) (D.B l))) =
        map (algebraMap k ℂ) (∑ j, D.σ i j * pderiv j (D.B l)) := by
      simp only [map_sum, map_mul, pderiv_map]
    have e2 : (∑ l', map (algebraMap k ℂ) (A l') * map (algebraMap k ℂ) (D.B l')) =
        map (algebraMap k ℂ) (∑ l', A l' * D.B l') := by
      simp only [map_sum, map_mul]
    rw [e1, e2, eval_map_algebra_map_eq_aeval_1, eval_map_algebra_map_eq_aeval_1]
    exact this
  let C : Pair (Y.M + 1) n :=
    { toCone := C₀, R := D.R, P := D.P, s := D.S, e := D.e, k := D.kf
      field := fun i l => map (algebraMap k ℂ) (D.σ i l)
      value := fun i a => map (algebraMap k ℂ) (D.θ i a)
      euler := fun a => map (algebraMap k ℂ) (D.u a)
      transform_ideal_list_2 := fun l => map (algebraMap k ℂ) (D.B l)
      degrees := ⟨fun i l => (D.indexed_polynomial_eq i l).map _, fun i a => (D.homogeneous_mul_x_pow_identity i a).map _,
        fun a => (D.homogeneous_degree_identity a).map _⟩
      the_104 := h_exists_114
      fibre := equations_base_change intermediate_field_matrix_2 hS D C₀ G hG h_ne_zero_1114 hC₀ }
  refine ⟨C, fun a => (D.ω a).comp (LinearMap.inl K _ _), fun a => D.ω a (0, 1),
    ⟨hC₀, D.σ, D.θ, D.u, fun i l => rfl, fun i a => rfl, fun a => ⟨rfl, (D.valuation_one_sub_mul_eq_one a).symm⟩, ?_⟩,
    augmented_frame_matrix_identity hS D, ?_⟩
  · intro E
    obtain ⟨c, hc⟩ := exists_frame_expansion_of_derivation hS D E
    refine ⟨c, fun l => ?_, fun a => ?_⟩
    · have := congrArg (fun w : polynomial_data_5 k K => polynomial_value_at w (Y.x l)) hc
      simp only [polynomial_value_sum_smul] at this
      simp only [D.coefficient_eq]
      rw [this]
      simp [polynomial_value_at]
    · rw [show ((D.ω a).comp (LinearMap.inl K _ _)) E = D.ω a (E, 0) from rfl, ← hc, map_sum]
      simp only [D.indexed_row_identity, map_smul, smul_eq_mul]
      rfl
  · rintro y ⟨hy, hB⟩
    exact primitive_derivation_of_smooth_presentation hS D y (h_mem_1423 y hy).2 (h_mem_1423 y hy).1 hB

end w_arith.Hyperbolic_1.Log_1
