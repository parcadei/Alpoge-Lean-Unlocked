module
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.ExistsIntegralBasisBound_M54887

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.NumberFieldMeasure_4
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.GaloisAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure WittGaloisParameters (E : BlowupSequenceOpenCover L) (m r : ℕ) (F : ℕ → BlowupSequenceOpenCover.PolynomialListBounds L) (c : ℕ) where
  scaled_pair_sum : ℕ → (L ≃ₐ[ℚ] L)
  G : IntegralBasisPrimeParameters (E.w.is_transcendence_basis_sum_elim 1) E.w.extension_set_of_finset
  C : GaloisBallFamily E.g m G.n scaled_pair_sum (((G.q₀ : ℕ) : ℝ) * (1 - 1 / E.sc.T))
  base_prime_eq : (G.q₀ : ℕ) = E.P
  n_eq : G.n = r
  level_eq_mul_next : G.N = 2
  proj_eq_iff_eventually_eq : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)
  M_eq : G.M 0 = E.top
  frame_eq_eigenvalue_data : ∀ i ≤ G.n, C.frame_vanishing_and_independence i = E.exists_multiple_of_eigenvalue_mem (F i)
  val_111 : GaloisPrimeCompatibility E.w G c (RationalUltrascale.depth E.sc m) E.g E.p scaled_pair_sum
  inertia_action_of_finite_order : ∀ i ≤ G.n, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (C.frame_vanishing_and_independence i)
  adm : ∀ k < G.n, SmallRangeSequence E.w E.sc m (G.MonotoneOrbitBounds k) ∧ SmallRangeSequence E.w E.sc m (G.M k)
  g : Fin 2 → residue_coordinate_space
  mv : ∀ j : Fin 2, ∀ k < G.n,
    prime_power_lift_condition_reindex (g j) (G.X k) = E.w.galois_translate 1 (G.X k) fun o => G.scaled_coordinate_measure k * E.w.conjugate_integer_family 1 (G.admissible_parameter_pair j.1) o
  Ê : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r)
  H : Fin 2 → characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)
  eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 fun ω => (Ê ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)
  agree : ∀ j : Fin 2, thi_100 (fun ω =>
    E.w.conjugate_integer_family 1 (prime_power_lift_condition_reindex (g j) fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (G.M 0) (G.exi_138 0 ω)) ω ≠
      E.w.conjugate_integer_family 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.conjugate_integer_family 1 (H j) ω) ≤ E.sc.τ / 4

end ExtendedRiemannHypothesis_1.NumberFieldMeasure_4

end
