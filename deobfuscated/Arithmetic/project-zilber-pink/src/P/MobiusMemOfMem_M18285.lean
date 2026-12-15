import Mathlib
import P.NumberFieldCoordinateConditions_M83901
import P.DerivationVanishesOnGenerated_M89722
import P.DifferentiableOnMvpolynomialEval_M28778
import P.PositiveCoordinateScaling_M04142
import P.BetaMemCompatiblePoints_M51130

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.I.ContinuousPolynomialFamilies

open Filter Topology Metric
open scoped MatrixGroups

noncomputable section

theorem countable_modular_group : Countable SL(2, ℤ) := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

theorem is_open_matrix_point_locus : IsOpen EllipticFunctionArithmetic.matrix_point_compatibility := by
  show IsOpen {u : ℂ | 0 < u.im}
  exact isOpen_lt continuous_const Complex.continuous_im

theorem open_nonempty_not_countable {O : Set ℂ} (h : IsOpen O) (eva_108 : O.Nonempty) : ¬ O.Countable :=
  fun hc => (h.measure_pos MeasureTheory.volume eva_108).ne' (hc.measure_zero MeasureTheory.volume)

theorem mobius_mem_of_mem (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ EllipticFunctionArithmetic.matrix_point_compatibility) : EllipticFunctionArithmetic.exists_polynomial_mobius_transform g z ∈ EllipticFunctionArithmetic.matrix_point_compatibility := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  show EllipticFunctionArithmetic.exists_polynomial_mobius_transform g (τ : ℂ) ∈ EllipticFunctionArithmetic.matrix_point_compatibility
  rw [EllipticFunctionArithmetic.I.mobius_transform_eq_smul]
  exact (g • τ).2

theorem fractional_transform_comp (g h : SL(2, ℤ)) {z : ℂ} (hz : z ∈ EllipticFunctionArithmetic.matrix_point_compatibility) :
    EllipticFunctionArithmetic.exists_polynomial_mobius_transform (g * h) z = EllipticFunctionArithmetic.exists_polynomial_mobius_transform g (EllipticFunctionArithmetic.exists_polynomial_mobius_transform h z) := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  show EllipticFunctionArithmetic.exists_polynomial_mobius_transform (g * h) (τ : ℂ) = EllipticFunctionArithmetic.exists_polynomial_mobius_transform g (EllipticFunctionArithmetic.exists_polynomial_mobius_transform h (τ : ℂ))
  rw [EllipticFunctionArithmetic.I.mobius_transform_eq_smul, EllipticFunctionArithmetic.I.mobius_transform_eq_smul, EllipticFunctionArithmetic.I.mobius_transform_eq_smul, mul_smul]

theorem mobius_one_apply (z : ℂ) : EllipticFunctionArithmetic.exists_polynomial_mobius_transform 1 z = z := by
  simp [EllipticFunctionArithmetic.exists_polynomial_mobius_transform]

theorem mobius_apply_inverse_1 (h : SL(2, ℤ)) {w : ℂ} (hw : w ∈ EllipticFunctionArithmetic.matrix_point_compatibility) : EllipticFunctionArithmetic.exists_polynomial_mobius_transform h (EllipticFunctionArithmetic.exists_polynomial_mobius_transform h⁻¹ w) = w := by
  rw [← fractional_transform_comp _ _ hw, mul_inv_cancel, mobius_one_apply]

theorem continuous_on_mobius_transform (g : SL(2, ℤ)) : ContinuousOn (EllipticFunctionArithmetic.exists_polynomial_mobius_transform g) EllipticFunctionArithmetic.matrix_point_compatibility := by
  unfold EllipticFunctionArithmetic.exists_polynomial_mobius_transform
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro z hz
  exact modular_denominator_ne_zero_3 g hz

theorem beta_matrix_point_compatibility {n : ℕ} (P : EllipticFunctionArithmetic.FinitePadicDifferentialData n) (k : Fin n) :
    ContinuousOn (fun u => P.β u k) EllipticFunctionArithmetic.matrix_point_compatibility := by
  have hee : Continuous EllipticFunctionArithmetic.eval_product_coeff_relation := by
    unfold EllipticFunctionArithmetic.eval_product_coeff_relation
    fun_prop
  have h2 : ContinuousOn (fun u => P.φ k (EllipticFunctionArithmetic.eval_product_coeff_relation u)) EllipticFunctionArithmetic.matrix_point_compatibility :=
    (P.diff k).continuousOn.comp hee.continuousOn (fun u hu => EllipticFunctionArithmetic.P.PolynomialDifferentials_1.place_parameter_mem_unit_ball hu)
  show ContinuousOn (fun u => (P.e k : ℂ) * u + P.φ k (EllipticFunctionArithmetic.eval_product_coeff_relation u)) EllipticFunctionArithmetic.matrix_point_compatibility
  exact (by fun_prop : Continuous fun u : ℂ => (P.e k : ℂ) * u).continuousOn.add h2

theorem transformed_matrix_point_compatibility {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : EllipticFunctionArithmetic.FinitePadicDifferentialData n) (i : Fin n) :
    ContinuousOn (fun u => EllipticFunctionArithmetic.I.modular_coordinate_family γ P u i) EllipticFunctionArithmetic.matrix_point_compatibility := by
  show ContinuousOn (fun u => EllipticFunctionArithmetic.exists_polynomial_mobius_transform (γ i) (P.β u i)) EllipticFunctionArithmetic.matrix_point_compatibility
  exact (continuous_on_mobius_transform (γ i)).comp (beta_matrix_point_compatibility P i)
    (fun u hu => EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points P hu i)

theorem exists_modular_transformation_data (hJ1 : EllipticFunctionArithmetic.P.complex_sequence_estimate) (h_arg_11898 : EllipticFunctionArithmetic.P.local_evaluation_statistic_eq_zero) (h_loc_23523 : EllipticFunctionArithmetic.I.polynomial_derivative_condition_6) (h2 : EllipticFunctionArithmetic.I.two_mul_I_ne_zero)
    {n : ℕ} (X : EllipticFunctionArithmetic.I.ResidueDerivationData n) (i : Fin n) (hi : i ∈ X.S0) (h : SL(2, ℤ)) :
    ∃ (γ : Fin n → SL(2, ℤ)) (P : EllipticFunctionArithmetic.FinitePadicDifferentialData n) (m : ℤ), EllipticFunctionArithmetic.Over P X.C ∧
      EllipticFunctionArithmetic.I.Num_100 X.α0 (EllipticFunctionArithmetic.I.modular_coordinate_family γ P) ∧ 0 < P.e i ∧ γ i = h * ModularGroup.T ^ m := by
  classical
  have hiS : i ∈ X.C.S := X.initial_subset hi
  obtain ⟨Y, B, h_finite_41, h_arg_403, h_arg_8879, -⟩ := h_arg_11898 n X.C i hiS
  let U : Set ℂ := EllipticFunctionArithmetic.matrix_point_compatibility ∩ EllipticFunctionArithmetic.exists_polynomial_mobius_transform h⁻¹ ⁻¹' {w | Y < w.im}
  have hUo : IsOpen U := (continuous_on_mobius_transform h⁻¹).isOpen_inter_preimage is_open_matrix_point_locus
    (isOpen_lt continuous_const Complex.continuous_im)
  let t : ℂ := ((|Y| + 1 : ℝ) : ℂ) * Complex.I
  have ht : t ∈ EllipticFunctionArithmetic.matrix_point_compatibility := by
    show 0 < t.im
    simp only [t, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, zero_mul, add_zero]
    positivity
  have hw0 : EllipticFunctionArithmetic.exists_polynomial_mobius_transform h t ∈ U := by
    refine ⟨mobius_mem_of_mem h ht, ?_⟩
    show Y < (EllipticFunctionArithmetic.exists_polynomial_mobius_transform h⁻¹ (EllipticFunctionArithmetic.exists_polynomial_mobius_transform h t)).im
    rw [← fractional_transform_comp _ _ ht, inv_mul_cancel, mobius_one_apply]
    simp only [t, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, zero_mul, add_zero]
    linarith [le_abs_self Y]
  have nonvanishing_on_closed_ball_of_frequently := h2 n X i hiS (mobius_mem_of_mem h ht)
  obtain ⟨z, h_loc_11508, hz⟩ := mem_closure_iff.1 nonvanishing_on_closed_ball_of_frequently U hUo hw0
  simp only [Set.mem_iUnion, Set.mem_image] at hz
  obtain ⟨α, ⟨h_arg_24, h_arg_13819⟩, u0, hu0, rfl⟩ := hz
  obtain ⟨h_arg_2939, h_arg_2452, h_arg_14375, rfl⟩ := h_arg_24
  let O : Set ℂ := EllipticFunctionArithmetic.matrix_point_compatibility ∩ (fun v => EllipticFunctionArithmetic.I.modular_coordinate_family h_arg_2939 h_arg_2452 v i) ⁻¹' U
  have hOo : IsOpen O := (transformed_matrix_point_compatibility h_arg_2939 h_arg_2452 i).isOpen_inter_preimage is_open_matrix_point_locus hUo
  have h_loc_9101 : ¬ O.Countable := open_nonempty_not_countable hOo ⟨u0, hu0, h_loc_11508⟩
  have h_mem_1416 : ∀ v ∈ O, ∃ x : (Fin n → SL(2, ℤ)) × B,
      x.1 i ∈ Subgroup.zpowers ModularGroup.T ∧ ∃ v' ∈ EllipticFunctionArithmetic.matrix_point_compatibility,
        EllipticFunctionArithmetic.I.modular_coordinate_family (Function.update x.1 i (h * x.1 i)) x.2.1 v' = EllipticFunctionArithmetic.I.modular_coordinate_family h_arg_2939 h_arg_2452 v := by
    intro v wed_100
    have h_mem_40 : v ∈ EllipticFunctionArithmetic.matrix_point_compatibility := wed_100.1
    have ha : ∀ k, EllipticFunctionArithmetic.I.modular_coordinate_family h_arg_2939 h_arg_2452 v k ∈ EllipticFunctionArithmetic.matrix_point_compatibility :=
      fun k => mobius_mem_of_mem _ (EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points h_arg_2452 h_mem_40 k)
    let z' : Fin n → ℂ :=
      Function.update (EllipticFunctionArithmetic.I.modular_coordinate_family h_arg_2939 h_arg_2452 v) i (EllipticFunctionArithmetic.exists_polynomial_mobius_transform h⁻¹ (EllipticFunctionArithmetic.I.modular_coordinate_family h_arg_2939 h_arg_2452 v i))
    have hz' : ∀ k, z' k ∈ EllipticFunctionArithmetic.matrix_point_compatibility := by
      intro k
      by_cases hk : k = i
      · rw [hk]
        simp only [z', Function.update_self]
        exact mobius_mem_of_mem _ (ha i)
      · simp only [z', Function.update_of_ne hk]
        exact ha k
    have h_loc_6635 : EllipticFunctionArithmetic.complex_coordinate_transform_1 z' = EllipticFunctionArithmetic.complex_coordinate_transform_1 (h_arg_2452.β v) := by
      funext k
      by_cases hk : k = i
      · rw [hk]
        simp only [EllipticFunctionArithmetic.complex_coordinate_transform_1, z', Function.update_self]
        rw [EllipticFunctionArithmetic.P.PolynomialDifferentials_1.differential_factor_mobius_invariant hJ1 _ (ha i)]
        exact EllipticFunctionArithmetic.P.PolynomialDifferentials_1.differential_factor_mobius_invariant hJ1 _ (EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points h_arg_2452 h_mem_40 i)
      · simp only [EllipticFunctionArithmetic.complex_coordinate_transform_1, z', Function.update_of_ne hk]
        exact EllipticFunctionArithmetic.P.PolynomialDifferentials_1.differential_factor_mobius_invariant hJ1 _ (EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points h_arg_2452 h_mem_40 k)
    have hzV : EllipticFunctionArithmetic.complex_coordinate_transform_1 z' ∈ X.C.V := by
      rw [h_loc_6635]
      exact h_arg_14375.1 v h_mem_40
    have h_lt_201 : Y < (z' i).im := by
      simp only [z', Function.update_self]
      exact wed_100.2.2
    obtain ⟨β, hβ, u', hu', γ', hγ', hzeq⟩ := h_arg_8879 z' hz' hzV h_lt_201
    have h_mem_1784 : u' ∈ EllipticFunctionArithmetic.matrix_point_compatibility := EllipticFunctionArithmetic.subset_matrix_point_compatibility hu'
    refine ⟨(γ', ⟨β, hβ⟩), hγ', u', h_mem_1784, ?_⟩
    funext k
    have e1 : z' k = EllipticFunctionArithmetic.exists_polynomial_mobius_transform (γ' k) (β.β u' k) := congrFun hzeq k
    by_cases hk : k = i
    · rw [hk] at e1 ⊢
      simp only [z', Function.update_self] at e1
      show EllipticFunctionArithmetic.exists_polynomial_mobius_transform (Function.update γ' i (h * γ' i) i) (β.β u' i) = EllipticFunctionArithmetic.I.modular_coordinate_family h_arg_2939 h_arg_2452 v i
      rw [Function.update_self, fractional_transform_comp _ _ (EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points β h_mem_1784 i), ← e1,
        mobius_apply_inverse_1 h (ha i)]
    · simp only [z', Function.update_of_ne hk] at e1
      show EllipticFunctionArithmetic.exists_polynomial_mobius_transform (Function.update γ' i (h * γ' i) k) (β.β u' k) = EllipticFunctionArithmetic.I.modular_coordinate_family h_arg_2939 h_arg_2452 v k
      rw [Function.update_of_ne hk, ← e1]
  have : Countable SL(2, ℤ) := countable_modular_group
  have : Countable B := h_finite_41.countable.to_subtype
  obtain ⟨x0, -⟩ := h_mem_1416 u0 ⟨hu0, h_loc_11508⟩
  have : Nonempty ((Fin n → SL(2, ℤ)) × B) := ⟨x0⟩
  let spec : ℂ → (Fin n → SL(2, ℤ)) × B → Prop := fun v x =>
    x.1 i ∈ Subgroup.zpowers ModularGroup.T ∧ ∃ v' ∈ EllipticFunctionArithmetic.matrix_point_compatibility,
      EllipticFunctionArithmetic.I.modular_coordinate_family (Function.update x.1 i (h * x.1 i)) x.2.1 v' = EllipticFunctionArithmetic.I.modular_coordinate_family h_arg_2939 h_arg_2452 v
  let pick : ℂ → (Fin n → SL(2, ℤ)) × B := fun v =>
    if wed_100 : ∃ x, spec v x then Classical.choose wed_100 else Classical.arbitrary _
  have h_mem_2091 : ∀ v ∈ O, spec v (pick v) := by
    intro v wed_100
    have hex : ∃ x, spec v x := h_mem_1416 v wed_100
    simp only [pick, dif_pos hex]
    exact Classical.choose_spec hex
  let A : (Fin n → SL(2, ℤ)) × B → ℂ → Fin n → ℂ := fun x =>
    EllipticFunctionArithmetic.I.modular_coordinate_family (Function.update x.1 i (h * x.1 i)) x.2.1
  have hA : ∀ x, EllipticFunctionArithmetic.I.matrix_orbit_condition X.C (A x) := fun x => ⟨_, x.2.1, (h_arg_403 x.2.1 x.2.2).1, rfl⟩
  have h_loc_18314 := h_loc_23523 n X.C X.α0 (EllipticFunctionArithmetic.I.modular_coordinate_family h_arg_2939 h_arg_2452) ⟨i, hiS⟩ ⟨h_arg_2939, h_arg_2452, h_arg_14375, rfl⟩ h_arg_13819
    ((Fin n → SL(2, ℤ)) × B) A hA ∅ O pick Set.countable_empty (fun v wed_100 => wed_100.1)
    (fun v wed_100 _ => (h_mem_2091 v wed_100).2)
  obtain ⟨v, h_iff_47, h_arg_8542⟩ : ∃ v ∈ O, EllipticFunctionArithmetic.I.Num_100 X.α0 (A (pick v)) := by
    by_contra hcon
    push Not at hcon
    apply h_loc_9101
    refine Set.Countable.mono ?_ h_loc_18314
    intro v wed_100
    exact ⟨wed_100, Or.inr (hcon v wed_100)⟩
  obtain ⟨hT, -⟩ := h_mem_2091 v h_iff_47
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hT
  refine ⟨Function.update (pick v).1 i (h * (pick v).1 i), (pick v).2.1, m,
    (h_arg_403 _ (pick v).2.2).1, h_arg_8542, (h_arg_403 _ (pick v).2.2).2, ?_⟩
  rw [Function.update_self, hm]

end

end EllipticFunctionArithmetic.I.ContinuousPolynomialFamilies

namespace EllipticFunctionArithmetic.I

open scoped MatrixGroups

theorem elliptic_integral_estimate (hJ1 : EllipticFunctionArithmetic.P.complex_sequence_estimate) (h_arg_11898 : EllipticFunctionArithmetic.P.local_evaluation_statistic_eq_zero) (h_loc_23523 : EllipticFunctionArithmetic.I.polynomial_derivative_condition_6) (h2 : EllipticFunctionArithmetic.I.two_mul_I_ne_zero) :
    EllipticFunctionArithmetic.I.derivative_condition := by
  intro n X i hi
  constructor
  · obtain ⟨γ, P, m, h_loc_8341, hg, he, hγ⟩ := ContinuousPolynomialFamilies.exists_modular_transformation_data hJ1 h_arg_11898 h_loc_23523 h2 X i hi 1
    refine ⟨γ, P, h_loc_8341, hg, (P.e i : ℚ), by exact_mod_cast he, ?_⟩
    simp only [EllipticFunctionArithmetic.I.rational_differential_coordinates]
    rw [hγ, one_mul, ModularGroup.coe_T_zpow]
    ext j
    fin_cases j <;> simp [EllipticFunctionArithmetic.I.sq_le_sum_norm_pow_sq]
  · obtain ⟨γ, P, m, h_loc_8341, hg, he, hγ⟩ :=
      ContinuousPolynomialFamilies.exists_modular_transformation_data hJ1 h_arg_11898 h_loc_23523 h2 X i hi ModularGroup.S
    refine ⟨γ, P, h_loc_8341, hg, (P.e i : ℚ), by exact_mod_cast he, ?_⟩
    simp only [EllipticFunctionArithmetic.I.rational_differential_coordinates]
    rw [hγ, Matrix.SpecialLinearGroup.coe_mul,
      ModularGroup.coe_S, ModularGroup.coe_T_zpow]
    ext j
    fin_cases j <;> simp [EllipticFunctionArithmetic.I.sq_le_sum_norm_pow_sq, Matrix.mul_apply, Fin.sum_univ_two]

theorem differential_polynomial_of_finite_condition (h_loc_16653 : EllipticFunctionArithmetic.I.derivative_condition) : EllipticFunctionArithmetic.I.rational_triple_projection_surjectivity :=
  EllipticFunctionArithmetic.I.differential_condition_of_finite_data EllipticFunctionArithmetic.I.elliptic_finite_set_criterion EllipticFunctionArithmetic.I.elliptic_differential_criterion h_loc_16653

end EllipticFunctionArithmetic.I
