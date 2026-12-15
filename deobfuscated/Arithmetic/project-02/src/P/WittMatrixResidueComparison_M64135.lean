import P.PrimeCongruenceCondition_M78966
import P.LiftedBasisRowTransform_M90449

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

namespace has_root_mod_prime

variable {p : ℕ} [Fact p.Prime]

theorem injective_of_injective_mod {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective fun v => (N v : ZMod p)) :
    Function.Injective fun v => residue_point_over_closure (N v : ZMod p) := by
  intro v v' h
  refine hN ?_
  have h' : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v') := Option.some_injective _ h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective h'

theorem residue_interpolant_identity {W : PrimeLocalAnalysis.prime_measure_space_2 p} {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective fun v => (N v : ZMod p)) (u z : Fin k → W.M.F) (s : OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    dist (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) u s) (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) z s) ≤
      ∑ v, dist (u v) (z v) := by
  classical
  have hi := injective_of_injective_mod hN
  refine (PrimeLocalAnalysis.dist_finite_modification_le p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hi.injOn]
  simp only [hi.extend_apply]

theorem witt_matrix_residue_comparison [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n} {ξ : local_measure_index W n} {κ : ℝ}
    (hR : SumPullbackCompatibility ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → characteristic_locus → ZMod (p ^ n)) {w w' : Matrix σ A (witt_vector_ring p)} (a : σ × Fin n → ℝ≥0) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω))
    (hw : IntegralDifferentialBasis w) (hw' : IntegralDifferentialBasis w') : isi_100 (ξ Z w a) = isi_100 (ξ Z w' a) := by
  have h := hR.gram Z w a a int_109 hw
  have h' := hR.gram Z w' a a int_109 hw'
  rw [ContinuousWeights.pairing_self_eq_norm_sq] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (ContinuousWeights.matrix_norm_nonneg _) (ContinuousWeights.matrix_norm_nonneg _) two_ne_zero).1 h

end has_root_mod_prime

open has_root_mod_prime in
theorem exists_root_mod_prime : has_root_mod_prime := by
  intro p _ _ W n ξ κ ζ hR hE A σ B _ _ _ _ _ Z w a top bot k N u s int_109 hw hinj hI hN hs
  set z : witt_vector_ring p → W.M.F := fun t => ξ Z (paired_row_transform top bot t w) a
  set X := isi_100 (ξ Z w a)
  have hX : 0 ≤ X := ContinuousWeights.matrix_norm_nonneg _
  have hzs : isi_100 (z s) = X :=
    witt_matrix_residue_comparison hR Z a int_109 (NumberFieldPrimeSets.prime_ramification_condition_2.lifted_basis_row_transform hinj s hw) hw
  have hex := hE Z w a top bot k N s int_109 hw hinj hI hN hs
  have hd := residue_interpolant_identity hN u (fun v => z (N v : witt_vector_ring p)) (witt_to_projective_point s)
  have hip := pairing_sub_le_dist_mul_norm (z s) (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) (fun v => z (N v : witt_vector_ring p)) (witt_to_projective_point s))
    (perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) u (witt_to_projective_point s))
  rw [matrix_family_pairing_comm (z s), matrix_family_pairing_comm (z s), hzs, dist_comm] at hip
  have hsum : ∑ v, X * (X - dist (u v) (z (N v : witt_vector_ring p))) = k * X ^ 2 - X * ∑ v, dist (u v) (z (N v : witt_vector_ring p)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
    ring
  change ∑ v, X * (X - dist (u v) (z (N v : witt_vector_ring p))) - weighted_edge_functional κ top bot a ≤ _
  rw [hsum]
  have := mul_le_mul_of_nonneg_left hd hX
  unfold weighted_edge_functional at hex ⊢
  linarith

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
