import P.ValMapRingHom_M33879
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.BoundedProductCondition_M94339
import P.EventuallyAndOfFieldExtensions_M26016
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.X
open Matrix IsHypersurfacePresentation K BoundedLieFiltration MvPolynomial
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses AnalyticLocalSection Over)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L L' N d : ℕ} {a a' : AnalyticLocalSection e.w 𝒞 e.s L}
  {b b' : AnalyticLocalSection e.w 𝒞 e.s L'} {κ κ' : transform_compatible D.n (EventuallyRingHom p)} {A B : Type} [CommRing A] [CommRing B] {j : e.W →+* A} {x : a.R →+* A}
  {x' : a'.R →+* A} {Γ : transform_compatible e.s.N A} {η : b.R →+* a.R} {η' : b'.R →+* a'.R} {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
  {α α' : transform_compatible D.n ℚ}
variable (h3 : 3 < p) (m : κ ∈ exists_subgroup_matrix_decomposition D p 3) (m' : κ' ∈ exists_subgroup_matrix_decomposition D p 3) (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (exi_119 : 3 ∣ L') (h : WeightedPullbackData D D d α)
  (h' : WeightedPullbackData D D d α') (o : Over a b η g α) (o' : Over a' b' η' g' α') (t : κ' * skew_adjoint_of_hermitian_contraction p α = skew_adjoint_of_hermitian_contraction p α' * κ)
include h3 m m' c l exi_119 h h' o o' t
omit h3 m m' c l exi_119 h h' o o' t
theorem polynomial_nat_bound : prime_ideal_condition_7 := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up ( local_coefficient_bound_3.mono fun _ h3 _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ β => ⟨homogeneous_component_map β, matrix_point_compatibility_descend β, fun s r h i f t =>
  mem_ideal_power_of_constant_mul_mem s r i _ (val_map_ring_hom β f ▸ h i f t)⟩, fun h => ⟨fun _ _ β => map_bounded_degree_polynomial β h, fun P => ⟨matrix_compatibility_of_subspace_weight P h, ring_bifiltration_of_point_compatibility (matrix_compatibility_of_subspace_weight P h)⟩,
    fun _ c => subspace_weight_mono c h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ m' c l exi_119 m k k' o o' t => subspace_weight_of_specializations h3 m m' c l exi_119 k k' o o' t h⟩⟩)
end finite_scale_index.RankedValueSpace.X
