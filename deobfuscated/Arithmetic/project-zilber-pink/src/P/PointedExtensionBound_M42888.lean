import P.WeightPairingOfTwistedConjugacy_M52665

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z.PolynomialExpressionBound
open Matrix MvPolynomial Filter Topology finite_scale_index.H
open SiegelGeometry.F (Alg_100 exists_intermediate_field_with_indep_generators)
open is_admissible_matrix (ultrafilter_limit_condition)
open is_admissible_matrix.galois_equivariant_correspondence_growth (complex_vector_height field_height_constant)
open Module (finrank)
variable (h0 : is_admissible_matrix.galois_equivariant_correspondence_growth.integral_differential_tensor_lattice) {k : Equ_100} [NumberField k]
theorem field_height_constant_nonneg_2 (k : Equ_100) [NumberField k] : 0 ≤ field_height_constant k := div_nonneg (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _) (Nat.cast_nonneg _)
include h0
theorem complex_height_eq_normalized_height {κ : Type} [Fintype κ] {w : κ → k} (n : w ≠ 0) : complex_vector_height (fun i => (w i : ℂ)) * finrank ℚ k = Height.logHeight w := by
  have d : (finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [((h0.1 κ fun i => (w i : ℂ)).1 (Height.logHeight w / finrank ℚ k)
    ⟨k, ‹_›, w, 1, one_ne_zero, n, fun i => (one_mul _).symm, (div_mul_cancel₀ _ d).symm⟩).1, div_mul_cancel₀ _ d]
theorem pointed_extension_bound {κ : Type} [Fintype κ] {w : κ → k} {c : κ} (e : w c = 1) (b : κ) :
    Height.logHeight₁ (w b) / finrank ℚ k ≤ complex_vector_height fun i => (w i : ℂ) := by
  have d : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  rw [div_le_iff₀ d, complex_height_eq_normalized_height h0 (fun z => one_ne_zero (e.symm.trans (congrFun z c))), Height.logHeight₁_eq_logHeight, ← e]
  exact le_of_eq_of_le (congrArg _ (funext fun i => by fin_cases i <;> rfl)) (Height.logHeight_comp_le ![b, c] w)
theorem submodule_polynomial_base_change (map_ring_bifiltration_exp_mul_exp : MatrixSubmoduleGeometry.binary_cubic_value_1) {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {y : complex_coordinate_condition D.n ℝ} (h : C.GeneratedFunctionAlgebra k y) {c₁ : Fin (C.r 3)} (n : C.θ 3 y c₁ ≠ 0) {η : ℝ}
    (eta_pos : 0 ≤ η) (b : complex_vector_height (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ y) * finrank ℚ k ≤ η) : C.arithmetic_point_condition k y η := by
  obtain ⟨w, hw⟩ : ∃ w : Fin (C.r 3) → k, exists_intermediate_field_with_indep_generators (C.θ 3) c₁ y = fun i => (w i : ℂ) := ⟨fun i => ⟨_, h.2.2.2 i c₁⟩, rfl⟩
  have wei_121 : w ≠ 0 := fun z => div_ne_zero n n ((congrFun hw c₁).trans (by rw [z]; rfl))
  obtain ⟨s, s0, hs⟩ := map_ring_bifiltration_exp_mul_exp k _ w wei_121
  rw [hw, complex_height_eq_normalized_height h0 wei_121] at b
  refine ⟨eta_pos, s / C.θ 3 y c₁, div_ne_zero (fun z => s0 (Subtype.ext z)) n, fun i => ?_⟩
  have e : s / C.θ 3 y c₁ * C.θ 3 y i = algebraMap k ℂ (s * w i) := by
    rw [map_mul, div_mul_eq_mul_div, mul_div_assoc]
    exact congrArg _ (congrFun hw i)
  rw [e]
  exact ⟨(s * w i).2, map_isIntegral_int _ (hs i).1, fun σ => ((hs i).2 (σ.toRingHom.comp (algebraMap k ℂ))).trans (Real.exp_le_exp.2 b)⟩

end finite_scale_index.Z.PolynomialExpressionBound
