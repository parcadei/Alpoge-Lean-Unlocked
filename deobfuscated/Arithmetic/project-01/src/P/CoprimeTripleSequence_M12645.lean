import Mathlib
import P.AffineLieMorphism_M37506
import P.MetricDifferentialCondition_M79220
import P.MatrixActionMemOfMapsLe_M93610
import P.MobiusMemOfMem_M18285
import P.EllipticArithmeticBound_M03644
import P.PushAdd_M46485
import P.RationalBoxApproximationHolds_M29849
import P.ArithmeticScaleBounds_M27417

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.I.MatrixDifferential_1

open Metric Filter Topology
open scoped MatrixGroups

noncomputable section

theorem differentiable_subspace_weight {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) :
    Differentiable ℂ (fun z : Fin n → ℂ => subspace_weight θ (z i) (z k)) := by
  simp only [subspace_weight, quadratic_eval, complex_coordinate_transform_2, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  fun_prop

theorem differentiable_projective_residue {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) :
    DifferentiableOn ℂ (fun z : Fin n → ℂ => projective_residue_value θ (z i) (z k)) (complex_coordinate_locus n) := by
  have hD : DifferentiableOn ℂ complex_factor matrix_point_compatibility := EllipticFunctionArithmetic.J.elliptic_complex_sequence_estimate.1.2
  have hi : DifferentiableOn ℂ (fun z : Fin n → ℂ => complex_factor (z i)) (complex_coordinate_locus n) :=
    hD.comp (differentiable_apply i).differentiableOn (fun z hz => Set.mem_univ_pi.1 hz i)
  have hk : DifferentiableOn ℂ (fun z : Fin n → ℂ => complex_factor (z k)) (complex_coordinate_locus n) :=
    hD.comp (differentiable_apply k).differentiableOn (fun z hz => Set.mem_univ_pi.1 hz k)
  exact (((differentiable_subspace_weight θ i k).differentiableOn.pow 6).mul hi).mul hk


theorem residue_coordinate_rigidity {n : ℕ} (X : ResidueDerivationData n) {i k : Fin n} (hi : i ∈ X.S0) (hk : k ∈ X.S0) (hik : i ≠ k)
    (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (h_loc_19016 : ∀ p r, θ (exists_integral_commutator_expansion p r) = exists_integral_commutator_expansion (θ p) (θ r))
    (hθ : ∀ ξ ∈ rational_coordinate_triples X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩))
    (P : FinitePadicDifferentialData n) (γ γ' : Fin n → SL(2, ℤ)) (hg : Num_100 X.α0 (modular_coordinate_family γ P))
    (hg' : Num_100 X.α0 (modular_coordinate_family γ' P)) {u : ℂ} (hu : u ∈ matrix_point_compatibility) :
    transformed_component θ i k (modular_coordinate_family γ' P) u = transformed_component θ i k (modular_coordinate_family γ P) u := by
  have hcomp : ∀ v ∈ matrix_point_compatibility, arithmeticAction_1 (γ' * γ⁻¹) (modular_coordinate_family γ P v) = modular_coordinate_family γ' P v := by
    intro v wed_100
    rw [MatrixAction_1.modular_coordinate_action_mul (γ' * γ⁻¹) γ P wed_100, inv_mul_cancel_right]
  have hlo_168 : Num_100 X.α0 (fun v => arithmeticAction_1 (γ' * γ⁻¹) (modular_coordinate_family γ P v)) :=
    MatrixAction_1.lie_word_functional_congr X.α0 hg' (fun v wed_100 => (hcomp v wed_100).symm)
  have hΓ : modular_coordinate_condition_3 X.α0 (γ' * γ⁻¹) := differential_matrix_condition_4 n X.α0 (γ' * γ⁻¹) (modular_coordinate_family γ P) hg hlo_168
  have h_loc_9639 := matrix_group_reduction elliptic_arithmetic_bound n X i hi k hk hik θ h_loc_19016 hθ (γ' * γ⁻¹) hΓ
  have h_loc_7979 := complex_matrix_compatibility θ.toLinearMap ((γ' * γ⁻¹) i) ((γ' * γ⁻¹) k) (fun p => h_loc_9639 p)
  have hz := EllipticFunctionArithmetic.I.MatrixDifferentiation.modular_coordinate_mem γ P hu
  show projective_residue_value θ (modular_coordinate_family γ' P u i) (modular_coordinate_family γ' P u k) = projective_residue_value θ (modular_coordinate_family γ P u i) (modular_coordinate_family γ P u k)
  rw [← hcomp u hu]
  exact h_loc_7979 _ (Set.mem_univ_pi.1 hz i) _ (Set.mem_univ_pi.1 hz k)

theorem residue_coordinate_relation {n : ℕ} (X : ResidueDerivationData n) {i k : Fin n} (hi : i ∈ X.S0) (hk : k ∈ X.S0)
    (hik : i ≠ k) (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (h_loc_19016 : ∀ p r, θ (exists_integral_commutator_expansion p r) = exists_integral_commutator_expansion (θ p) (θ r))
    (hθ : ∀ ξ ∈ rational_coordinate_triples X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩))
    (P : FinitePadicDifferentialData n) (γ : Fin n → SL(2, ℤ)) (hg : Num_100 X.α0 (modular_coordinate_family γ P)) {u : ℂ} (hu : u ∈ matrix_point_compatibility) :
    transformed_component θ i k (modular_coordinate_family γ P) (u + 1) = transformed_component θ i k (modular_coordinate_family γ P) u := by
  have hg1 := differential_group_condition n X.α0 γ P hg
  rw [← residue_coordinate_rigidity X hi hk hik θ h_loc_19016 hθ P γ _ hg hg1 hu]
  simp only [transformed_component, EllipticFunctionArithmetic.I.MatrixDifferentiation.modular_coordinate_translate_one]

def CoprimeTripleSequence {n : ℕ} (α0 : FinitePadicDifferentialData n) (𝓑 : Set (FinitePadicDifferentialData n)) (α : ℂ → Fin n → ℂ) : Set ℂ :=
  {u | u ∈ matrix_point_compatibility ∧ ¬ ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), Num_100 α0 (modular_coordinate_family γ' β) ∧
    ∃ u' ∈ R, α u = modular_coordinate_family γ' β u'}

theorem countable_differential_factor_fiber_1 (c : ℂ) : {w | w ∈ matrix_point_compatibility ∧ complex_differential_factor w = c}.Countable := by
  by_cases h : {w | w ∈ matrix_point_compatibility ∧ complex_differential_factor w = c}.Nonempty
  · obtain ⟨wei_121, hw0, hj0⟩ := h
    have := EllipticFunctionArithmetic.I.ContinuousPolynomialFamilies.countable_modular_group
    refine (Set.countable_range fun g : SL(2, ℤ) => exists_polynomial_mobius_transform g wei_121).mono ?_
    rintro w ⟨hw, hj⟩
    have h_loc_15441 : modular_function (⟨wei_121, hw0⟩ : UpperHalfPlane) = modular_function ⟨w, hw⟩ := by
      rw [← complex_restrict_upper_half_plane, ← complex_restrict_upper_half_plane]
      exact hj0.trans hj.symm
    obtain ⟨g, hg⟩ := EllipticFunctionArithmetic.J.elliptic_differential_property _ _ h_loc_15441
    refine ⟨g, ?_⟩
    show exists_polynomial_mobius_transform g ((⟨wei_121, hw0⟩ : UpperHalfPlane) : ℂ) = w
    rw [EllipticFunctionArithmetic.I.mobius_transform_eq_smul, ← hg]
  · rw [Set.not_nonempty_iff_eq_empty.1 h]
    exact Set.countable_empty

theorem differential_cover_transform {n : ℕ} (C : FixedPairDecomposition n) (𝓑 : Set (FinitePadicDifferentialData n)) (vanish_of_mul_vec_eq_zero : Set (Fin n → ℂ))
    (hcov : C.V ⊆ vanish_of_mul_vec_eq_zero ∪ ⋃ β ∈ 𝓑, complex_coordinate_transform_1 '' (β.β '' R)) (γ : Fin n → SL(2, ℤ)) (P : FinitePadicDifferentialData n)
    (hP : Over P C) {u : ℂ} (hu : u ∈ matrix_point_compatibility) (hW : modular_coordinate_family γ P u ∉
      {z : Fin n → ℂ | (∀ j, z j ∈ matrix_point_compatibility) ∧ complex_coordinate_transform_1 z ∈ vanish_of_mul_vec_eq_zero}) :
    ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), ∃ u' ∈ R, modular_coordinate_family γ P u = modular_coordinate_family γ' β u' := by
  have hz : ∀ j, modular_coordinate_family γ P u j ∈ matrix_point_compatibility := Set.mem_univ_pi.1 (EllipticFunctionArithmetic.I.MatrixDifferentiation.modular_coordinate_mem γ P hu)
  have hV : complex_coordinate_transform_1 (modular_coordinate_family γ P u) ∈ C.V := by
    have e : complex_coordinate_transform_1 (modular_coordinate_family γ P u) = complex_coordinate_transform_1 (P.β u) :=
      EllipticFunctionArithmetic.P.PolynomialDifferentials_1.complex_transform_action_invariant EllipticFunctionArithmetic.J.elliptic_complex_sequence_estimate γ (fun j => EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points P hu j)
    rw [e]
    exact hP.1 u hu
  have hV0 : complex_coordinate_transform_1 (modular_coordinate_family γ P u) ∉ vanish_of_mul_vec_eq_zero := fun h => hW ⟨hz, h⟩
  rcases hcov hV with h | h
  · exact absurd h hV0
  · simp only [Set.mem_iUnion, Set.mem_image] at h
    obtain ⟨β, hβ, x, ⟨u', h_arg_6261, rfl⟩, hx⟩ := h
    have h_loc_18213 : ∀ j, ∃ g : SL(2, ℤ), modular_coordinate_family γ P u j = exists_polynomial_mobius_transform g (β.β u' j) := by
      intro j
      have hb := EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points β (subset_matrix_point_compatibility h_arg_6261) j
      have h_loc_15441 : modular_function (⟨β.β u' j, hb⟩ : UpperHalfPlane) = modular_function ⟨modular_coordinate_family γ P u j, hz j⟩ := by
        rw [← complex_restrict_upper_half_plane, ← complex_restrict_upper_half_plane]
        exact congrFun hx j
      obtain ⟨g, hg⟩ := EllipticFunctionArithmetic.J.elliptic_differential_property _ _ h_loc_15441
      refine ⟨g, ?_⟩
      show modular_coordinate_family γ P u j = exists_polynomial_mobius_transform g ((⟨β.β u' j, hb⟩ : UpperHalfPlane) : ℂ)
      rw [EllipticFunctionArithmetic.I.mobius_transform_eq_smul, ← hg]
    choose γ' hγ' using h_loc_18213
    exact ⟨β, hβ, γ', u', h_arg_6261, funext hγ'⟩

theorem finite_coordinate_cover {n : ℕ} (X : ResidueDerivationData n) (𝓑 : Set (FinitePadicDifferentialData n)) (h_arg_9960 : 𝓑.Finite)
    (h_loc_8341 : ∀ β ∈ 𝓑, Over β X.C) (vanish_of_mul_vec_eq_zero : Set (Fin n → ℂ)) (hV0 : vanish_of_mul_vec_eq_zero.Finite)
    (hcov : X.C.V ⊆ vanish_of_mul_vec_eq_zero ∪ ⋃ β ∈ 𝓑, complex_coordinate_transform_1 '' (β.β '' R)) (γ : Fin n → SL(2, ℤ)) (P : FinitePadicDifferentialData n)
    (hP : Over P X.C) (hg : Num_100 X.α0 (modular_coordinate_family γ P)) : (CoprimeTripleSequence X.α0 𝓑 (modular_coordinate_family γ P)).Countable := by
  classical
  have := EllipticFunctionArithmetic.I.ContinuousPolynomialFamilies.countable_modular_group
  have : Countable 𝓑 := h_arg_9960.countable.to_subtype
  set W : Set (Fin n → ℂ) := {z | (∀ j, z j ∈ matrix_point_compatibility) ∧ complex_coordinate_transform_1 z ∈ vanish_of_mul_vec_eq_zero} with h_loc_14994
  have hW : W.Countable := by
    refine (hV0.countable.biUnion fun v _ =>
      Set.countable_pi (fun j => countable_differential_factor_fiber_1 (v j))).mono ?_
    rintro z ⟨hz, hzV⟩
    simp only [Set.mem_iUnion]
    exact ⟨complex_coordinate_transform_1 z, hzV, fun j => ⟨hz j, rfl⟩⟩
  let ι : Type := Option ((Fin n → SL(2, ℤ)) × 𝓑)
  let A : ι → ℂ → Fin n → ℂ := fun m => Option.elim m (modular_coordinate_family γ P) (fun p => modular_coordinate_family p.1 p.2.1)
  have hA : ∀ m, matrix_orbit_condition X.C (A m) := by
    intro m
    rcases m with _ | p
    · exact ⟨γ, P, hP, rfl⟩
    · exact ⟨p.1, p.2.1, h_loc_8341 _ p.2.2, rfl⟩
  let determinant_product_equations : ℂ → Prop := fun u => ∃ p : (Fin n → SL(2, ℤ)) × 𝓑, ∃ v ∈ R,
    modular_coordinate_family γ P u = modular_coordinate_family p.1 p.2.1 v
  have h_loc_4299 : ∀ u ∈ matrix_point_compatibility, modular_coordinate_family γ P u ∉ W → determinant_product_equations u := by
    intro u hu hW'
    obtain ⟨β, hβ, γ', u', h_arg_6261, he⟩ := differential_cover_transform X.C 𝓑 vanish_of_mul_vec_eq_zero hcov γ P hP hu hW'
    exact ⟨(γ', ⟨β, hβ⟩), u', h_arg_6261, he⟩
  let pick : ℂ → ι := fun u => if h : determinant_product_equations u then some (Classical.choose h) else none
  have h_loc_5057 : ∀ u, (h : determinant_product_equations u) → pick u = some (Classical.choose h) := by
    intro u h
    simp only [pick, dif_pos h]
  have h_mem_2091 : ∀ u ∈ matrix_point_compatibility, modular_coordinate_family γ P u ∉ W → ∃ v ∈ matrix_point_compatibility, A (pick u) v = modular_coordinate_family γ P u := by
    intro u hu hW'
    have h := h_loc_4299 u hu hW'
    obtain ⟨v, h_mem_2323, wed_100⟩ := Classical.choose_spec h
    refine ⟨v, subset_matrix_point_compatibility h_mem_2323, ?_⟩
    rw [h_loc_5057 u h]
    exact wed_100.symm
  have hS : X.C.S.Nonempty := X.initial_set_nonempty.mono X.initial_subset
  have hc := countable_exceptional_set_of_locus_lifts n X.C X.α0 (modular_coordinate_family γ P) hS ⟨γ, P, hP, rfl⟩ hg ι A hA W matrix_point_compatibility pick hW
    subset_rfl h_mem_2091
  refine hc.mono ?_
  rintro u ⟨hu, hnot⟩
  refine ⟨hu, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hW', hlo_168⟩ := hcon
  have h := h_loc_4299 u hu hW'
  obtain ⟨v, h_mem_2323, wed_100⟩ := Classical.choose_spec h
  rw [h_loc_5057 u h] at hlo_168
  exact hnot ⟨(Classical.choose h).2.1, (Classical.choose h).2.2, (Classical.choose h).1, hlo_168,
    v, h_mem_2323, wed_100⟩


theorem elliptic_condition_of_differential_bound (hC : metric_differential_condition_1) : EllipticFunctionArithmetic.I.projective_modification_condition := by
  intro n X i hi k hk hik θ h_loc_19016 hθ
  classical
  have hS : X.C.S.Nonempty := X.initial_set_nonempty.mono X.initial_subset
  obtain ⟨𝓑, h_arg_14045, h_loc_8341, vanish_of_mul_vec_eq_zero, hV0, hcov⟩ := EllipticFunctionArithmetic.P.exists_embedding_of_discriminant_dvd n X.C hS
  set G : Set (FinitePadicDifferentialData n) := {β | β ∈ 𝓑 ∧ ∃ γ, Num_100 X.α0 (modular_coordinate_family γ β)} with h_loc_7129
  have hGf : G.Finite := h_arg_14045.subset fun β h => h.1
  let h_loc_3605 : FinitePadicDifferentialData n → Fin n → SL(2, ℤ) := fun β =>
    if h : ∃ γ, Num_100 X.α0 (modular_coordinate_family γ β) then Classical.choose h else 1
  have hγs : ∀ β ∈ G, Num_100 X.α0 (modular_coordinate_family (h_loc_3605 β) β) := by
    intro β hβ
    simp only [h_loc_3605, dif_pos hβ.2]
    exact Classical.choose_spec hβ.2
  have h_exists_147 : ∀ β ∈ G, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
      ∀ u ∈ matrix_point_compatibility, g (eval_product_coeff_relation u) = transformed_component θ i k (modular_coordinate_family (h_loc_3605 β) β) u := by
    intro β hβ
    obtain ⟨K, hK, -⟩ := transformed_component_bound θ i k (h_loc_3605 β) β
    exact hC _ K (EllipticFunctionArithmetic.I.MatrixDifferentiation.integral_model_reindex ⟨_, β, h_loc_8341 β hβ.1, rfl⟩ (differentiable_projective_residue θ i k))
      (fun u hu => residue_coordinate_relation X hi hk hik θ h_loc_19016 hθ β (h_loc_3605 β) (hγs β hβ) hu) hK
  choose! g hgd has_independent_restrictions using h_exists_147
  set r : ℝ := Real.exp (-2 * Real.pi) with hr
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (show -2 * Real.pi < 0 by linarith only [Real.pi_pos])
    rwa [Real.exp_zero] at h
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hmax : ∀ β ∈ G, ∃ q ∈ closedBall (0 : ℂ) r, IsMaxOn (norm ∘ g β) (closedBall 0 r) q :=
    fun β hβ => (isCompact_closedBall 0 r).exists_isMaxOn (nonempty_closedBall.2 hr0)
      ((hgd β hβ).continuousOn.mono (closedBall_subset_ball hr1)).norm
  choose! q hq h_loc_19374 using hmax
  have h_loc_1738 : ¬ matrix_point_compatibility.Countable :=
    EllipticFunctionArithmetic.I.ContinuousPolynomialFamilies.open_nonempty_not_countable EllipticFunctionArithmetic.I.ContinuousPolynomialFamilies.is_open_matrix_point_locus ⟨Complex.I, by simp [matrix_point_compatibility]⟩
  have h_loc_8825 : Num_100 X.α0 (modular_coordinate_family 1 X.α0) := by rw [modular_coordinate_one]; exact prime_power_window_beta X.α0
  have h_loc_18931 : G.Nonempty := by
    have hc := finite_coordinate_cover X 𝓑 h_arg_14045 h_loc_8341 vanish_of_mul_vec_eq_zero hV0 hcov 1 X.α0 X.over_object h_loc_8825
    have hns : ¬ matrix_point_compatibility ⊆ CoprimeTripleSequence X.α0 𝓑 (modular_coordinate_family 1 X.α0) := fun h => h_loc_1738 (hc.mono h)
    rw [Set.not_subset] at hns
    obtain ⟨u, hu, valuation_polynomial_data⟩ := hns
    have : ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), Num_100 X.α0 (modular_coordinate_family γ' β) ∧
        ∃ u' ∈ R, modular_coordinate_family 1 X.α0 u = modular_coordinate_family γ' β u' := by
      by_contra hcon
      exact valuation_polynomial_data ⟨hu, hcon⟩
    obtain ⟨β, hβ, γ', hg', -⟩ := this
    exact ⟨β, hβ, γ', hg'⟩
  obtain ⟨h_le_6287, h_le_1699, h_arg_9817⟩ := Set.exists_max_image G (fun β => ‖g β (q β)‖) hGf h_loc_18931
  set M : ℝ := ‖g h_le_6287 (q h_le_6287)‖ with hM
  have h_le_182 : ∀ β ∈ G, ∀ u' ∈ R, ‖transformed_component θ i k (modular_coordinate_family (h_loc_3605 β) β) u'‖ ≤ M := by
    intro β hβ u' hu'
    rw [← has_independent_restrictions β hβ u' (subset_matrix_point_compatibility hu')]
    have hq' : eval_product_coeff_relation u' ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall, dist_zero_right, norm_q_param_1, hr]
      apply Real.exp_le_exp.mpr
      have : 1 ≤ u'.im := hu'.2.2
      nlinarith only [this, Real.pi_pos]
    exact (h_loc_19374 β hβ hq').trans (h_arg_9817 β hβ)
  have h_loc_18578 : ∀ (γ : Fin n → SL(2, ℤ)) (P : FinitePadicDifferentialData n), ∀ u ∈ matrix_point_compatibility,
      u ∉ CoprimeTripleSequence X.α0 𝓑 (modular_coordinate_family γ P) → ‖transformed_component θ i k (modular_coordinate_family γ P) u‖ ≤ M := by
    intro γ P u hu valuation_polynomial_data
    have : ∃ β ∈ 𝓑, ∃ γ' : Fin n → SL(2, ℤ), Num_100 X.α0 (modular_coordinate_family γ' β) ∧
        ∃ u' ∈ R, modular_coordinate_family γ P u = modular_coordinate_family γ' β u' := by
      by_contra hcon
      exact valuation_polynomial_data ⟨hu, hcon⟩
    obtain ⟨β, hβ, γ', hg', u', h_arg_6261, he⟩ := this
    have h_mem_1191 : β ∈ G := ⟨hβ, γ', hg'⟩
    have e1 : transformed_component θ i k (modular_coordinate_family γ P) u = transformed_component θ i k (modular_coordinate_family γ' β) u' := by
      simp only [transformed_component, he]
    rw [e1, residue_coordinate_rigidity X hi hk hik θ h_loc_19016 hθ β (h_loc_3605 β) γ' (hγs β h_mem_1191) hg' (subset_matrix_point_compatibility h_arg_6261)]
    exact h_le_182 β h_mem_1191 u' h_arg_6261
  have h_loc_9509 := finite_coordinate_cover X 𝓑 h_arg_14045 h_loc_8341 vanish_of_mul_vec_eq_zero hV0 hcov (h_loc_3605 h_le_6287) h_le_6287 (h_loc_8341 h_le_6287 h_le_1699.1) (hγs h_le_6287 h_le_1699)
  have hball : ∀ q0 ∈ ball (0 : ℂ) 1, ‖g h_le_6287 q0‖ ≤ M := by
    intro q0 tan_101
    by_contra hlt
    push Not at hlt
    have h_loc_10351 : ({0} ∪ eval_product_coeff_relation '' CoprimeTripleSequence X.α0 𝓑 (modular_coordinate_family (h_loc_3605 h_le_6287) h_le_6287) : Set ℂ).Countable :=
      (Set.countable_singleton 0).union (h_loc_9509.image eval_product_coeff_relation)
    have hopen : IsOpen (ball (0 : ℂ) 1 ∩ (norm ∘ g h_le_6287) ⁻¹' Set.Ioi M) :=
      (hgd h_le_6287 h_le_1699).continuousOn.norm.isOpen_inter_preimage isOpen_ball isOpen_Ioi
    obtain ⟨definable_formula_exists_arrays, ⟨h_arg_14837, h_arg_7311⟩, h_arg_5331⟩ :=
      (h_loc_10351.dense_compl ℂ).inter_open_nonempty _ hopen ⟨q0, tan_101, hlt⟩
    have h_ne_zero_132 : definable_formula_exists_arrays ≠ 0 := fun h => h_arg_5331 (Or.inl h)
    set mem_subfield_of_algebraic_sequence := Function.Periodic.invQParam 1 definable_formula_exists_arrays with h_arg_9454
    have he : eval_product_coeff_relation mem_subfield_of_algebraic_sequence = definable_formula_exists_arrays := by
      rw [eval_product_eq_q_param]
      exact Function.Periodic.qParam_right_inv one_ne_zero h_ne_zero_132
    have hu2 : mem_subfield_of_algebraic_sequence ∈ matrix_point_compatibility := by
      show 0 < mem_subfield_of_algebraic_sequence.im
      rw [h_arg_9454, Function.Periodic.im_invQParam]
      have h1 : ‖definable_formula_exists_arrays‖ < 1 := by simpa [mem_ball, dist_zero_right] using h_arg_14837
      have h2 : 0 < ‖definable_formula_exists_arrays‖ := norm_pos_iff.2 h_ne_zero_132
      have h3 : Real.log ‖definable_formula_exists_arrays‖ < 0 := Real.log_neg h2 h1
      have h4 : 0 < 2 * Real.pi := by positivity
      have h5 : -(1 : ℝ) / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (by norm_num) h4
      nlinarith only [h3, h5]
    have h_loc_17445 : mem_subfield_of_algebraic_sequence ∉ CoprimeTripleSequence X.α0 𝓑 (modular_coordinate_family (h_loc_3605 h_le_6287) h_le_6287) := fun h => h_arg_5331 (Or.inr ⟨mem_subfield_of_algebraic_sequence, h, he⟩)
    have hb := h_loc_18578 (h_loc_3605 h_le_6287) h_le_6287 mem_subfield_of_algebraic_sequence hu2 h_loc_17445
    rw [← has_independent_restrictions h_le_6287 h_le_1699 mem_subfield_of_algebraic_sequence hu2, he] at hb
    exact absurd h_arg_7311 (not_lt.2 hb)
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
    isOpen_ball (hgd h_le_6287 h_le_1699) (closedBall_subset_ball hr1 (hq h_le_6287 h_le_1699)) (fun q hq => hball q hq)
  set κ : ℂ := g h_le_6287 (q h_le_6287) with hκ
  have h_mem_1113 : ∀ u ∈ matrix_point_compatibility, transformed_component θ i k (modular_coordinate_family (h_loc_3605 h_le_6287) h_le_6287) u = κ := by
    intro u hu
    rw [← has_independent_restrictions h_le_6287 h_le_1699 u hu]
    exact hconst (EllipticFunctionArithmetic.P.PolynomialDifferentials_1.place_parameter_mem_unit_ball hu)
  let F : (Fin n → ℂ) → ℂ := fun z => projective_residue_value θ (z i) (z k) - κ
  have hF : DifferentiableOn ℂ F (complex_coordinate_locus n) := (differentiable_projective_residue θ i k).sub_const κ
  have h0 : ∀ u ∈ matrix_point_compatibility, F (X.α0.β u) = 0 := by
    refine ((hγs h_le_6287 h_le_1699) F hF).1 fun u hu => ?_
    show transformed_component θ i k (modular_coordinate_family (h_loc_3605 h_le_6287) h_le_6287) u - κ = 0
    rw [h_mem_1113 u hu, sub_self]
  obtain ⟨⟨h_mem_1711, scaled_corrections_mem_valuation_subring, -, hg1, e1, he1, hx1⟩, -⟩ := elliptic_arithmetic_bound n X i hi
  have h1 : ∀ u ∈ matrix_point_compatibility, transformed_component θ i k (modular_coordinate_family h_mem_1711 scaled_corrections_mem_valuation_subring) u = κ := by
    intro u hu
    have := ((hg1 F hF).2 h0) u hu
    exact sub_eq_zero.1 this
  have five_dimensional_bracket : 1 ≤ scaled_corrections_mem_valuation_subring.e i := by
    have h := congrFun hx1 0
    simp only [rational_differential_coordinates, sq_le_sum_norm_pow_sq, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul] at h
    by_contra hlt
    have h_loc_23187 : scaled_corrections_mem_valuation_subring.e i = 0 := by omega
    rw [h_loc_23187] at h
    simp at h
    linarith only [h, he1]
  obtain ⟨K, -, hK⟩ := transformed_component_bound θ i k h_mem_1711 scaled_corrections_mem_valuation_subring
  have h_loc_8506 : κ = 0 := by
    have hb : ∀ y : ℝ, 0 < y → ‖κ‖ ≤ K * Real.exp (-y) := by
      intro y hy
      have hu : (y : ℂ) * Complex.I ∈ matrix_point_compatibility := by simp [matrix_point_compatibility, hy]
      have := hK five_dimensional_bracket _ hu (by simp)
      rw [h1 _ hu] at this
      simpa using this
    have ht : Tendsto (fun y : ℝ => K * Real.exp (-y)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K
    have : ‖κ‖ ≤ 0 :=
      ge_of_tendsto ht (eventually_atTop.2 ⟨1, fun y hy => hb y (by linarith only [hy])⟩)
    exact norm_le_zero_iff.1 this
  intro u hu
  have := h0 u hu
  simp only [F, h_loc_8506, sub_zero] at this
  exact this

end

end EllipticFunctionArithmetic.I.MatrixDifferential_1
