import Mathlib
import P.MatrixActionMemOfMapsLe_M93610
import P.DerivEqSubBaseValue_M40863

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.I.MatrixDifferentiation

open Metric Topology Filter
open scoped MatrixGroups

def point_valuation_condition_1 {n : ℕ} (X : ResidueDerivationData n) (i : Fin n) : Set ℂ :=
  ⋃ (α : ℂ → Fin n → ℂ) (_ : matrix_orbit_condition X.C α ∧ Num_100 X.α0 α), (fun u => α u i) '' matrix_point_compatibility

theorem open_nonempty_uncountable {O : Set ℂ} (hO : IsOpen O) (eva_108 : O.Nonempty) : ¬ O.Countable := by
  intro hc
  obtain ⟨x, hx1, hx2⟩ := (hc.dense_compl ℂ).inter_open_nonempty O hO eva_108
  exact hx2 hx1

theorem continuous_on_modular_coordinate {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : FinitePadicDifferentialData n) (i : Fin n) :
    ContinuousOn (fun u => modular_coordinate_family γ P u i) matrix_point_compatibility :=
  fun u hu => ((differentiableAt_pi.1 (differentiable_at_modular_coordinates γ P hu) i).continuousAt).continuousWithinAt

theorem mobius_one (w : ℂ) : exists_polynomial_mobius_transform 1 w = w := by simp [exists_polynomial_mobius_transform]

theorem exists_ball_subset_closure (h_arg_10170 : EllipticFunctionArithmetic.P.exists_reverse_compatibility_same_weight) {n : ℕ} (X : ResidueDerivationData n) {i : Fin n} (hi : i ∈ X.C.S)
    {z0 : ℂ} (h_loc_8439 : z0 ∈ matrix_point_compatibility) (hK : z0 ∈ closure (point_valuation_condition_1 X i)) :
    ∃ ρ > 0, ball z0 ρ ⊆ closure (point_valuation_condition_1 X i) := by
  obtain ⟨ρ, hρ, 𝓑, hfin, over_object, hcov, hsurj⟩ := h_arg_10170 n X.C i hi z0 h_loc_8439
  obtain ⟨b, h_subset_15, hb⟩ := Metric.mem_closure_iff.1 hK ρ hρ
  have h_mem_2146 : b ∈ ⋃ (α : ℂ → Fin n → ℂ) (_ : matrix_orbit_condition X.C α ∧ Num_100 X.α0 α),
      (fun u => α u i) '' matrix_point_compatibility := h_subset_15
  obtain ⟨α, ⟨hα, hlo_168⟩, h_arg_9872⟩ := Set.mem_iUnion₂.1 h_mem_2146
  obtain ⟨u1, hu1, rfl⟩ := h_arg_9872
  obtain ⟨γ, P, hP, rfl⟩ := hα
  set N : Set ℂ := matrix_point_compatibility ∩ (fun u => modular_coordinate_family γ P u i) ⁻¹' ball z0 ρ with hN
  have h_loc_4955 : IsOpen N :=
    (continuous_on_modular_coordinate γ P i).isOpen_inter_preimage EllipticFunctionArithmetic.A.LogarithmicDerivative.is_open_matrix_compatibility isOpen_ball
  have h_mem_1691 : u1 ∈ N := ⟨hu1, by rw [Set.mem_preimage, mem_ball, dist_comm]; exact hb⟩
  have h_loc_6384 := countable_modular_coordinate_fiber γ P hP hi z0
  set O : Set ℂ := N \ {u | u ∈ matrix_point_compatibility ∧ modular_coordinate_family γ P u i = z0} with hO
  have h_loc_9101 : ¬ O.Countable := by
    intro hc
    apply open_nonempty_uncountable h_loc_4955 ⟨u1, h_mem_1691⟩
    refine (hc.union h_loc_6384).mono ?_
    intro u hu
    by_cases h : u ∈ {u | u ∈ matrix_point_compatibility ∧ modular_coordinate_family γ P u i = z0}
    · exact Or.inr h
    · exact Or.inl ⟨hu, h⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ u ∈ O, ∃ β ∈ 𝓑, ∃ u' ∈ R, ∃ γ' : Fin n → SL(2, ℤ), γ' i = 1 ∧
      modular_coordinate_family γ P u = arithmeticAction_1 γ' (β.β u') := by
    intro u hu
    have huH : u ∈ matrix_point_compatibility := hu.1.1
    have eva_108 : modular_coordinate_family γ P u i ≠ z0 := fun h => hu.2 ⟨huH, h⟩
    have hball : dist (modular_coordinate_family γ P u i) z0 < ρ := hu.1.2
    apply hcov
    · exact Set.mem_univ_pi.1 (modular_coordinate_mem γ P huH)
    · show complex_coordinate_transform_1 (arithmeticAction_1 γ (P.β u)) ∈ X.C.V
      rw [EllipticFunctionArithmetic.P.PolynomialDifferentials_1.complex_transform_action_invariant EllipticFunctionArithmetic.J.elliptic_complex_sequence_estimate γ
        (fun k => EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points P huH k)]
      exact hP.1 u huH
    · exact norm_pos_iff.2 (sub_ne_zero.2 eva_108)
    · rw [← dist_eq_norm]; exact hball
  have : Countable 𝓑 := hfin.countable.to_subtype
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  have : Countable SL(2, ℤ) := Subtype.countable
  let A : (𝓑 × (Fin n → SL(2, ℤ))) → ℂ → Fin n → ℂ := fun m => modular_coordinate_family m.2 m.1.1
  have hA : ∀ m, matrix_orbit_condition X.C (A m) := fun m => ⟨m.2, m.1.1, over_object _ m.1.2, rfl⟩
  have hloc : ∀ u ∈ O, ∃ m : 𝓑 × (Fin n → SL(2, ℤ)), m.2 i = 1 ∧
      ∃ v ∈ matrix_point_compatibility, A m v = modular_coordinate_family γ P u := by
    intro u hu
    obtain ⟨β, hβ, u', hu', γ', hγ', heq⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings u hu
    exact ⟨(⟨β, hβ⟩, γ'), hγ', u', subset_matrix_point_compatibility hu', heq.symm⟩
  obtain ⟨u0, hu0⟩ : O.Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun h => h_loc_9101 (h ▸ Set.countable_empty)
  obtain ⟨m0, -⟩ := hloc u0 hu0
  have hex : ∀ u, ∃ m : 𝓑 × (Fin n → SL(2, ℤ)), u ∈ O →
      (m.2 i = 1 ∧ ∃ v ∈ matrix_point_compatibility, A m v = modular_coordinate_family γ P u) := by
    intro u
    by_cases h : u ∈ O
    · obtain ⟨m, hm⟩ := hloc u h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨m0, fun h' => absurd h' h⟩
  choose pick h_mem_2091 using hex
  have hc := EllipticFunctionArithmetic.I.countable_exceptional_set_of_locus_lifts n X.C X.α0 (modular_coordinate_family γ P) ⟨i, hi⟩ ⟨γ, P, hP, rfl⟩ hlo_168
    (𝓑 × (Fin n → SL(2, ℤ))) A hA ∅ O pick Set.countable_empty (fun u hu => hu.1.1)
    (fun u hu _ => (h_mem_2091 u hu).2)
  obtain ⟨u, h_mem_540, hgu⟩ : ∃ u ∈ O, Num_100 X.α0 (A (pick u)) := by
    by_contra h
    push Not at h
    have hsub : O ⊆ {u | u ∈ O ∧ (modular_coordinate_family γ P u ∈ (∅ : Set (Fin n → ℂ)) ∨
        ¬ Num_100 X.α0 (A (pick u)))} := fun u hu => ⟨hu, Or.inr (h u hu)⟩
    exact h_loc_9101 (hc.mono hsub)
  refine ⟨ρ, hρ, fun w hw => ?_⟩
  by_cases hw0 : w = z0
  · rw [hw0]; exact hK
  · obtain ⟨v, wed_100, hvw⟩ := hsurj (pick u).1.1 (pick u).1.2 w (norm_pos_iff.2 (sub_ne_zero.2 hw0))
      (by rw [← dist_eq_norm]; exact hw)
    apply subset_closure
    show w ∈ ⋃ (α : ℂ → Fin n → ℂ) (_ : matrix_orbit_condition X.C α ∧ Num_100 X.α0 α), (fun u => α u i) '' matrix_point_compatibility
    refine Set.mem_iUnion₂.2 ⟨A (pick u), ⟨hA _, hgu⟩, v, wed_100, ?_⟩
    show exists_polynomial_mobius_transform ((pick u).2 i) ((pick u).1.1.β v i) = w
    rw [(h_mem_2091 u h_mem_540).1, hvw]
    exact mobius_one w

theorem mem_interior_closure (h_arg_10170 : EllipticFunctionArithmetic.P.exists_reverse_compatibility_same_weight) {n : ℕ} (X : ResidueDerivationData n) {i : Fin n} (hi : i ∈ X.C.S)
    {z : ℂ} (hz : z ∈ matrix_point_compatibility) (hK : z ∈ closure (point_valuation_condition_1 X i)) : z ∈ interior (closure (point_valuation_condition_1 X i)) := by
  obtain ⟨ρ, hρ, hball⟩ := exists_ball_subset_closure h_arg_10170 X hi hz hK
  exact mem_interior.2 ⟨ball z ρ, hball, isOpen_ball, mem_ball_self hρ⟩

end EllipticFunctionArithmetic.I.MatrixDifferentiation

namespace EllipticFunctionArithmetic.I

open EllipticFunctionArithmetic.I.MatrixDifferentiation

theorem two_mul_imaginary_unit_ne_zero_1 (h_arg_10170 : EllipticFunctionArithmetic.P.exists_reverse_compatibility_same_weight) : two_mul_I_ne_zero := by
  intro n X i hi
  show matrix_point_compatibility ⊆ closure (point_valuation_condition_1 X i)
  have hsub : closure (interior (closure (point_valuation_condition_1 X i))) ∩ matrix_point_compatibility ⊆ interior (closure (point_valuation_condition_1 X i)) := by
    rintro z ⟨hz, h_mem_2001⟩
    exact mem_interior_closure h_arg_10170 X hi h_mem_2001
      (closure_minimal interior_subset isClosed_closure hz)
  have hI : Complex.I ∈ matrix_point_compatibility := by
    show 0 < Complex.I.im
    simp
  have h_mem_2001 : X.α0.β Complex.I i ∈ matrix_point_compatibility := EllipticFunctionArithmetic.P.PolynomialDifferentials_1.beta_mem_compatible_points _ hI i
  have h_loc_11508 : X.α0.β Complex.I i ∈ point_valuation_condition_1 X i := by
    show _ ∈ ⋃ (α : ℂ → Fin n → ℂ) (_ : matrix_orbit_condition X.C α ∧ Num_100 X.α0 α), (fun u => α u i) '' matrix_point_compatibility
    exact Set.mem_iUnion₂.2
      ⟨X.α0.β, ⟨orbit_condition_of_over X.C X.α0 X.over_object, prime_power_window_beta X.α0⟩, Complex.I, hI, rfl⟩
  have eva_108 : (matrix_point_compatibility ∩ interior (closure (point_valuation_condition_1 X i))).Nonempty :=
    ⟨_, h_mem_2001, mem_interior_closure h_arg_10170 X hi h_mem_2001 (subset_closure h_loc_11508)⟩
  exact (EllipticFunctionArithmetic.A.LogarithmicDerivative.is_preconnected_matrix_point_locus.subset_of_closure_inter_subset isOpen_interior eva_108
    hsub).trans interior_subset

end EllipticFunctionArithmetic.I

