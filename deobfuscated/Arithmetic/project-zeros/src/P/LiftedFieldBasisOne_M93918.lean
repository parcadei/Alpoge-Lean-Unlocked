module

public import P.ResidueRingMatrixCondition_M21139
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.AdjointRelationOfTraceSqEq_M13756
public import P.SquareCornerBounds_M94311
public import P.MatrixFamilyPairingComm_M10674
public import P.SmulEqLeftMulMatrix_M44585
public import P.ExistsBoundAfterMatrixMap_M75375

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

private theorem eq_of_square_corner_bounds (lim : prime_measure_square_corner_bounds) {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (PrimeLocalAnalysis.padic_matrix_set_transform p)} {x y : M.F}
    (C : ℝ) (h : ∀ ε > 0, SquareCornerBounds x y (C * ε)) : x = y := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (lim p M fun _ => x).2.1 x y ⟨0, .of_forall fun D => SquareCornerBounds.exists_root_reflection_matrix x (by simp)⟩ ⟨C, .of_forall fun D => ?_⟩
  have e := h (1 / (p : ℝ) ^ D) (by positivity)
  rwa [mul_one_div] at e

private theorem torsion_action_estimate {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (PrimeLocalAnalysis.padic_matrix_set_transform p)} {x y : M.F} {c : ℝ} (t : ℝ≥0) (h : SquareCornerBounds x y c) : SquareCornerBounds (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.nnreal_zero_smul, MetricCone.nnreal_zero_smul]
    exact SquareCornerBounds.exists_root_reflection_matrix _ (by simp)
  have tpos : (0 : ℝ) < t := by positivity
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [Mri_100.smul_step_bounds ht, Mri_100.smul_step_bounds ht]
  · convert h.1 (a / t) using 2
    field_simp
  · convert h.2 (a / t) using 2
    field_simp

private theorem lifted_field_basis_one {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    IntegralDifferentialBasis (1 : Matrix σ σ (witt_vector_ring p)) := by
  have e : (fun α l => ((1 : Matrix σ σ (witt_vector_ring p)) α l).coeff 0) = fun α => Pi.basisFun (PrimeLocalAnalysis.padic_matrix_set_transform p) σ α := by
    ext α l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    split_ifs <;> simp
  unfold IntegralDifferentialBasis
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

theorem residue_matrix_condition_holds_3 : local_residue_of_independence := by
  intro lim p _ _ W n ζ ξ κ _ _ ex rule tr
  obtain ⟨κ₁, l, z⟩ := ex.zeta
  classical
  refine ⟨fun {A σ} _ _ _ Z w a b int_109 hw => ?_, fun {A σ} _ _ _ Z w t a int_109 hw => ?_⟩
  · obtain ⟨E, hE, mab_100⟩ := tr (I := Fin 3) (τ := fun _ => σ) Z w (fun _ => 1) ![a, b, a + b] int_109 hw
      fun _ => lifted_field_basis_one
    refine eq_of_square_corner_bounds lim 3 fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := mab_100 ε hε
    have n0 := hN 0
    have n1 := hN 1
    have power_growth_estimate_of_le_pow := hN 2
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, rule.base E _ hE, z.add E a b hE] at n0 n1 power_growth_estimate_of_le_pow
    rw [induced_element_map, Fin_101.map_binary_sum] at power_growth_estimate_of_le_pow
    have := power_growth_estimate_of_le_pow.symm.trans (n0.box n1)
    exact this.mono (by linarith)
  · obtain ⟨E, hE, mab_100⟩ := tr (I := Fin 2) (τ := fun _ => σ) Z w (fun _ => 1) ![a, t • a] int_109 hw
      fun _ => lifted_field_basis_one
    refine eq_of_square_corner_bounds lim (1 + t) fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := mab_100 ε hε
    have n0 := hN 0
    have n1 := hN 1
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, rule.base E _ hE,
      z.smul E t a hE] at n0 n1
    rw [induced_element_map, Fin_101.map_cone_smul] at n1
    have := n1.symm.trans (torsion_action_estimate t n0)
    exact this.mono (by nlinarith)

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
