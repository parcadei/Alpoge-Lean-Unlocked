import P.ExistsChartForParameterFiber_M85863
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.IntermediateFieldDescent_M98796
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.Q
open Matrix Complex finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration finite_scale_index.RankedValueSpace.K finite_scale_index.L Filter Topology
variable {D : IsHypersurfacePresentation} {s : HomogeneousMonomialCircuit} {E : DifferentialGeneratingSystem s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q : transform_compatible s.s.N ℂ} {x y : complex_coordinate_condition D.n ℝ}
  {Z Z' a : complex_coordinate_condition s.s.N ℂ} {Λ : growth_subalgebra.IntegralLieBracketBasis s.l} {U : RootCorootAxioms D.n} {t : complex_coordinate_condition D.n ℤ}
variable {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p} {P : WittCoordinateLift e}
theorem prime_matrix_field_condition : intermediate_field_extension_condition_4 := fun _ _ gt matrix_reduction_of_auxiliary_bounds jacobian_matrix_identity mul_le_small_rpow D C g complexity_select_option => by
  obtain ⟨c₁, h, h₁⟩ := matrix_reduction_of_auxiliary_bounds D C g complexity_select_option
  obtain ⟨c₂, -, h₂⟩ := jacobian_matrix_identity D C g complexity_select_option
  obtain ⟨c₃, -, h₃⟩ := mul_le_small_rpow g.toHomogeneousMonomialCircuit
  refine ⟨c₁ + c₂ + c₃, by omega, fun p _ e o c U t Λ P b γ η j ϱ G A B r a a' t1 t2 matrix_submodule_bound_combined integral_base_of_positive_level => ?_⟩
  obtain ⟨n, n0, k⟩ := h₂ p e o (by omega) U t Λ P b γ η j G A B r a a'
  have u := h₁ p e o (by omega) P b γ η j t B r (ad_mul_vec_eq_zero_of_mem G.1.2.2 fun z m => by rw [ad_mul_vec_eq_neg_swap, G.2.2.1 z m, neg_zero]) a
  have w := gt D _ U t _ Λ _ (analytic_condition_of_polynomial_data B G A)
  refine h₃ p e.toLoc (congrArg LocalSubgroupData.toHomogeneousMonomialCircuit o) (by omega) Λ b j ϱ n n0 B.2.2.2.2.2 t1 t2 matrix_submodule_bound_combined integral_base_of_positive_level r.2.2 fun z m =>
    (w z).2 ⟨?_, k z m⟩
  replace m := ((w _).1 m).1
  clear k n0
  induction n with
  | zero => rwa [pow_zero, one_mulVec] at m
  | succ n ih => exact ih ((u _).2 (by rwa [mulVec_mulVec z, ← pow_succ']))
end finite_scale_index.PadicLieComparison.Q
