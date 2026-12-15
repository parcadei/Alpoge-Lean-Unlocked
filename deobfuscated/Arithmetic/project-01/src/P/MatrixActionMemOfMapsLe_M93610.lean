import Mathlib
import P.NumberFieldCoordinateConditions_M83901
import P.BetaMemCompatiblePoints_M51130
import P.IsOpenMatrixCompatibility_M54433

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.I.MatrixDifferentiation

open Metric Topology Filter
open scoped MatrixGroups

theorem det_den_ne_zero (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ matrix_point_compatibility) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have hz' : 0 < z.im := hz
  have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h
  have twisted_real_part_cosine_bound := congrArg Complex.re h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, Complex.zero_re, sub_zero] at has_fderiv_at_im_of_has_deriv_at twisted_real_part_cosine_bound
  have hc : (g 1 0 : ℝ) = 0 := by
    rcases mul_eq_zero.1 has_fderiv_at_im_of_has_deriv_at with h1 | h1
    · exact h1
    · linarith
  have hc' : g 1 0 = 0 := by exact_mod_cast hc
  rw [hc, zero_mul, zero_add] at twisted_real_part_cosine_bound
  have hd : g 1 1 = 0 := by exact_mod_cast twisted_real_part_cosine_bound
  have dif_105 := Matrix.SpecialLinearGroup.det_coe g
  rw [Matrix.det_fin_two, hc', hd] at dif_105
  simp at dif_105

theorem mobius_mem_of_mem (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ matrix_point_compatibility) : exists_polynomial_mobius_transform g z ∈ matrix_point_compatibility := by
  have h : exists_polynomial_mobius_transform g z = ((g • (⟨z, hz⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    EllipticFunctionArithmetic.I.mobius_transform_eq_smul g ⟨z, hz⟩
  show 0 < (exists_polynomial_mobius_transform g z).im
  rw [h]
  exact UpperHalfPlane.im_pos _

theorem mobius_injective_on (g : SL(2, ℤ)) {z w : ℂ} (hz : z ∈ matrix_point_compatibility) (hw : w ∈ matrix_point_compatibility) (h : exists_polynomial_mobius_transform g z = exists_polynomial_mobius_transform g w) :
    z = w := by
  have h1 : exists_polynomial_mobius_transform g z = ((g • (⟨z, hz⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    EllipticFunctionArithmetic.I.mobius_transform_eq_smul g ⟨z, hz⟩
  have h2 : exists_polynomial_mobius_transform g w = ((g • (⟨w, hw⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    EllipticFunctionArithmetic.I.mobius_transform_eq_smul g ⟨w, hw⟩
  rw [h1, h2] at h
  have h3 := (smul_left_cancel_iff g).1 (UpperHalfPlane.ext h)
  exact congrArg UpperHalfPlane.coe h3

theorem differentiable_at_mobius_transform (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ matrix_point_compatibility) : DifferentiableAt ℂ (exists_polynomial_mobius_transform g) z := by
  show DifferentiableAt ℂ
    (fun w : ℂ => ((g 0 0 : ℂ) * w + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * w + (g 1 1 : ℂ))) z
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (det_den_ne_zero g hz)

theorem matrix_action_mem_of_maps_le {n : ℕ} (γ : Fin n → SL(2, ℤ)) {z : Fin n → ℂ} (hz : z ∈ complex_coordinate_locus n) :
    arithmeticAction_1 γ z ∈ complex_coordinate_locus n :=
  Set.mem_univ_pi.2 fun k => mobius_mem_of_mem (γ k) (Set.mem_univ_pi.1 hz k)

theorem differentiable_on_arithmetic_action_1 {n : ℕ} (γ : Fin n → SL(2, ℤ)) : DifferentiableOn ℂ (arithmeticAction_1 γ) (complex_coordinate_locus n) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  rw [differentiableAt_pi]
  intro k
  exact (differentiable_at_mobius_transform (γ k) (Set.mem_univ_pi.1 hz k)).comp z (differentiableAt_apply k z)

theorem differentiable_product_coeff : Differentiable ℂ eval_product_coeff_relation := fun u => by unfold eval_product_coeff_relation; fun_prop

theorem differentiable_at_beta {n : ℕ} (P : FinitePadicDifferentialData n) {u : ℂ} (hu : u ∈ matrix_point_compatibility) (k : Fin n) :
    DifferentiableAt ℂ (fun u => P.β u k) u := by
  have h1 : DifferentiableAt ℂ (P.φ k) (eval_product_coeff_relation u) :=
    (P.diff k).differentiableAt (isOpen_ball.mem_nhds (EllipticFunctionArithmetic.P.PolynomialDifferentials_1.place_parameter_mem_unit_ball hu))
  show DifferentiableAt ℂ (fun u => (P.e k : ℂ) * u + P.φ k (eval_product_coeff_relation u)) u
  exact (differentiableAt_id.const_mul _).add (h1.comp u (differentiable_product_coeff u))

theorem differentiable_at_modular_coordinates {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : FinitePadicDifferentialData n) {u : ℂ} (hu : u ∈ matrix_point_compatibility) :
    DifferentiableAt ℂ (modular_coordinate_family γ P) u := by
  rw [differentiableAt_pi]
  intro k
  exact (differentiable_at_mobius_transform (γ k) (EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points P hu k)).comp u (differentiable_at_beta P hu k)

theorem modular_coordinate_mem {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : FinitePadicDifferentialData n) {u : ℂ} (hu : u ∈ matrix_point_compatibility) :
    modular_coordinate_family γ P u ∈ complex_coordinate_locus n :=
  Set.mem_univ_pi.2 fun k => mobius_mem_of_mem (γ k) (EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points P hu k)

theorem integral_model_reindex {n : ℕ} {C : FixedPairDecomposition n} {α : ℂ → Fin n → ℂ} (hα : matrix_orbit_condition C α)
    {F : (Fin n → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (complex_coordinate_locus n)) :
    DifferentiableOn ℂ (fun u => F (α u)) matrix_point_compatibility := by
  obtain ⟨γ, P, _, rfl⟩ := hα
  exact hF.comp (fun u hu => (differentiable_at_modular_coordinates γ P hu).differentiableWithinAt)
    (fun u hu => modular_coordinate_mem γ P hu)

theorem eq_zero_of_uncountable_zeros {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f matrix_point_compatibility) {T : Set ℂ}
    (hT : T ⊆ matrix_point_compatibility) (hme_102 : ¬ T.Countable) (h0 : ∀ u ∈ T, f u = 0) : ∀ u ∈ matrix_point_compatibility, f u = 0 := by
  by_contra h
  push Not at h
  obtain ⟨p, hp, hfp⟩ := h
  have hsub : T ⊆ {u | u ∈ matrix_point_compatibility ∧ f u = 0} := fun u hu => ⟨hT hu, h0 u hu⟩
  exact hme_102 ((EllipticFunctionArithmetic.A.LogarithmicDerivative.countable_elliptic_zero_set f hf p hp hfp).mono hsub)

theorem vanishing_under_parametrization {n : ℕ} {C : FixedPairDecomposition n} {α α' : ℂ → Fin n → ℂ} (hα' : matrix_orbit_condition C α')
    (hI : ¬ (α '' matrix_point_compatibility ∩ α' '' matrix_point_compatibility).Countable) (F : (Fin n → ℂ) → ℂ)
    (hF : DifferentiableOn ℂ F (complex_coordinate_locus n)) (h : ∀ u ∈ matrix_point_compatibility, F (α u) = 0) :
    ∀ u ∈ matrix_point_compatibility, F (α' u) = 0 := by
  refine eq_zero_of_uncountable_zeros (integral_model_reindex hα' hF) (T := {u | u ∈ matrix_point_compatibility ∧ α' u ∈ α '' matrix_point_compatibility})
    (fun u hu => hu.1) ?_ ?_
  · intro hc
    apply hI
    refine (hc.image α').mono ?_
    rintro z ⟨⟨v, wed_100, h_loc_12225⟩, ⟨u, hu, rfl⟩⟩
    exact ⟨u, ⟨hu, v, wed_100, h_loc_12225⟩, rfl⟩
  · rintro u ⟨_, v, wed_100, hvu⟩
    rw [← hvu]
    exact h v wed_100

theorem countable_modular_coordinate_fiber {n : ℕ} {C : FixedPairDecomposition n} (γ : Fin n → SL(2, ℤ)) (P : FinitePadicDifferentialData n) (hP : Over P C)
    {i : Fin n} (hi : i ∈ C.S) (z : ℂ) : {u | u ∈ matrix_point_compatibility ∧ modular_coordinate_family γ P u i = z}.Countable := by
  by_cases eva_108 : {u | u ∈ matrix_point_compatibility ∧ modular_coordinate_family γ P u i = z}.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 eva_108]
    exact Set.countable_empty
  obtain ⟨u0, hu0, hz⟩ := eva_108
  have hex : ∃ p ∈ matrix_point_compatibility, P.β p i - P.β u0 i ≠ 0 := by
    by_contra h
    push Not at h
    exact hP.2.2 i hi ⟨P.β u0 i, fun u hu => sub_eq_zero.1 (h u hu)⟩
  obtain ⟨p, hp, hpne⟩ := hex
  refine (EllipticFunctionArithmetic.A.LogarithmicDerivative.countable_elliptic_zero_set (fun u => P.β u i - P.β u0 i) ?_ p hp hpne).mono ?_
  · intro u hu
    exact ((differentiable_at_beta P hu i).sub_const _).differentiableWithinAt
  · rintro u ⟨hu, h_loc_19454⟩
    refine ⟨hu, ?_⟩
    show P.β u i - P.β u0 i = 0
    rw [sub_eq_zero]
    exact mobius_injective_on (γ i) (EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points P hu i)
      (EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points P hu0 i) (h_loc_19454.trans hz.symm)

theorem countable_matrix_point_fiber {n : ℕ} {C : FixedPairDecomposition n} {α : ℂ → Fin n → ℂ} (hα : matrix_orbit_condition C α)
    (hS : C.S.Nonempty) (z : Fin n → ℂ) : {u | u ∈ matrix_point_compatibility ∧ α u = z}.Countable := by
  obtain ⟨γ, P, hP, rfl⟩ := hα
  obtain ⟨i, hi⟩ := hS
  have hsub : {u | u ∈ matrix_point_compatibility ∧ modular_coordinate_family γ P u = z} ⊆ {u | u ∈ matrix_point_compatibility ∧ modular_coordinate_family γ P u i = z i} :=
    fun u hu => ⟨hu.1, congrFun hu.2 i⟩
  exact (countable_modular_coordinate_fiber γ P hP hi (z i)).mono hsub

theorem mobius_mul_translation (g : SL(2, ℤ)) (m : ℤ) (z : ℂ) :
    exists_polynomial_mobius_transform (g * ModularGroup.T ^ m) z = exists_polynomial_mobius_transform g (z + m) := by
  simp only [exists_polynomial_mobius_transform, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  congr 1 <;> ring

theorem modular_coordinate_translate_one {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : FinitePadicDifferentialData n) (u : ℂ) :
    modular_coordinate_family (fun k => γ k * ModularGroup.T ^ (P.e k : ℤ)) P u = modular_coordinate_family γ P (u + 1) := by
  funext k
  show exists_polynomial_mobius_transform (γ k * ModularGroup.T ^ (P.e k : ℤ)) (P.β u k) = exists_polynomial_mobius_transform (γ k) (P.β (u + 1) k)
  rw [mobius_mul_translation, FinitePadicDifferentialData.beta_add_one]
  push_cast
  rfl

end EllipticFunctionArithmetic.I.MatrixDifferentiation

namespace EllipticFunctionArithmetic.I

open EllipticFunctionArithmetic.I.MatrixDifferentiation

theorem modular_action_condition_1 : differential_specialization_condition := by
  intro n C α0 α α' hα hα' hI
  have hI' : ¬ (α' '' matrix_point_compatibility ∩ α '' matrix_point_compatibility).Countable := by rwa [Set.inter_comm]
  have key : ∀ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F (complex_coordinate_locus n) →
      ((∀ u ∈ matrix_point_compatibility, F (α u) = 0) ↔ ∀ u ∈ matrix_point_compatibility, F (α' u) = 0) :=
    fun F hF => ⟨vanishing_under_parametrization hα' hI F hF, vanishing_under_parametrization hα hI' F hF⟩
  exact ⟨fun h F hF => (key F hF).symm.trans (h F hF), fun h F hF => (key F hF).trans (h F hF)⟩

theorem finite_differential_property_3 : polynomial_differential_condition_2 := fun _ _ _ hα hS z => countable_matrix_point_fiber hα hS z

theorem countable_exceptional_set_of_locus_lifts : polynomial_derivative_condition_6 := by
  intro n C α0 α hS hα hg ι _ A hA W O pick hW hO h_mem_2091
  have hT : ∀ m ∈ {m : ι | ¬ Num_100 α0 (A m)}, {u | u ∈ matrix_point_compatibility ∧ α u ∈ A m '' matrix_point_compatibility}.Countable := by
    intro m hm
    by_contra hc
    apply hm
    refine (modular_action_condition_1 n C α0 α (A m) hα (hA m) ?_).1 hg
    intro hI
    apply hc
    refine (hI.biUnion fun z _ => countable_matrix_point_fiber hα hS z).mono ?_
    intro u hu
    exact Set.mem_biUnion (x := α u) ⟨⟨u, hu.1, rfl⟩, hu.2⟩ ⟨hu.1, rfl⟩
  have h_cont_42 : (⋃ z ∈ W, {u | u ∈ matrix_point_compatibility ∧ α u = z}).Countable :=
    hW.biUnion fun z _ => countable_matrix_point_fiber hα hS z
  have hBc : (⋃ m ∈ {m : ι | ¬ Num_100 α0 (A m)}, {u | u ∈ matrix_point_compatibility ∧ α u ∈ A m '' matrix_point_compatibility}).Countable :=
    (Set.to_countable _).biUnion hT
  refine (h_cont_42.union hBc).mono ?_
  rintro u ⟨h_mem_540, hu⟩
  by_cases h_loc_18684 : α u ∈ W
  · exact Or.inl (Set.mem_biUnion h_loc_18684 ⟨hO h_mem_540, rfl⟩)
  · have h_loc_9509 : ¬ Num_100 α0 (A (pick u)) := hu.resolve_left h_loc_18684
    obtain ⟨v, wed_100, hvu⟩ := h_mem_2091 u h_mem_540 h_loc_18684
    exact Or.inr (Set.mem_biUnion (x := pick u) h_loc_9509 ⟨hO h_mem_540, v, wed_100, hvu⟩)

theorem differential_matrix_condition_4 : differential_comparison_condition_2 := by
  intro n α0 γ α hα h_ne_170 α' hα' F hF
  have hF' : DifferentiableOn ℂ (fun z => F (arithmeticAction_1 γ z)) (complex_coordinate_locus n) :=
    hF.comp (differentiable_on_arithmetic_action_1 γ) (fun z hz => matrix_action_mem_of_maps_le γ hz)
  exact ((hα' _ hF').trans (hα _ hF').symm).trans (h_ne_170 F hF)

theorem differential_group_condition : derivative_growth_bound := by
  intro n α0 γ P h F hF
  refine Iff.trans ?_ (h F hF)
  constructor
  · intro h1 u hu
    have hu' : u - 1 ∈ matrix_point_compatibility := by
      show 0 < (u - 1).im
      simp only [Complex.sub_im, Complex.one_im, sub_zero]
      exact hu
    have := h1 (u - 1) hu'
    rwa [modular_coordinate_translate_one, sub_add_cancel] at this
  · intro h1 u hu
    rw [modular_coordinate_translate_one]
    have hu' : u + 1 ∈ matrix_point_compatibility := by
      show 0 < (u + 1).im
      simp only [Complex.add_im, Complex.one_im, add_zero]
      exact hu
    exact h1 (u + 1) hu'

end EllipticFunctionArithmetic.I
