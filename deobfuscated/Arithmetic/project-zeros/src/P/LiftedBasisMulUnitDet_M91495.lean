module

public import P.FiniteMatrixCondition_M52442
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.AdjointRelationOfTraceSqEq_M13756

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

namespace translated_frame_of_entrywise_congruence

variable {p : ℕ} [Fact p.Prime]

theorem constant_coeff_eq_of_prime_power_dvd {n : ℕ} (hn : 0 < n) {x y : witt_vector_ring p} (hxy : (p : witt_vector_ring p) ^ n ∣ x - y) :
    WittVector.constantCoeff x = WittVector.constantCoeff y := by
  obtain ⟨c, hc⟩ := hxy
  have hp : WittVector.constantCoeff (p : witt_vector_ring p) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero _ p
  have h := congrArg (WittVector.constantCoeff (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p)) hc
  rw [map_sub, map_mul, map_pow, hp, zero_pow hn.ne', zero_mul] at h
  exact sub_eq_zero.mp h

theorem matrix_constant_coeff_eq_of_congruent {B : Type} {n : ℕ} (hn : 0 < n) {g h : Matrix B B (witt_vector_ring p)}
    (hgh : ∀ a b, (p : witt_vector_ring p) ^ n ∣ g a b - h a b) :
    g.map WittVector.constantCoeff = h.map WittVector.constantCoeff :=
  Matrix.ext fun a b => constant_coeff_eq_of_prime_power_dvd hn (hgh a b)

theorem constant_coeff_of_vanishing_coordinates {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (witt_vector_ring p)) :
    WittVector.constantCoeff g.det = (g.map WittVector.constantCoeff).det := by
  rw [RingHom.map_det]; rfl

theorem lifted_basis_mul_unit_det {B σ : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (witt_vector_ring p)} {g : Matrix B B (witt_vector_ring p)}
    (hL : IntegralDifferentialBasis L) (hg : IsUnit g.det) : IntegralDifferentialBasis (L * g) := by
  set g' := g.map (WittVector.constantCoeff (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p))
  have hg' : IsUnit g' := by
    rw [Matrix.isUnit_iff_isUnit_det, ← constant_coeff_of_vanishing_coordinates]; exact hg.map _
  have hrows : (fun α l => ((L * g) α l).coeff 0) =
      fun α => Matrix.vecMulLinear g' (fun l => (L α l).coeff 0) := by
    funext α l
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply, g', Matrix.map_apply,
      ← WittVector.constantCoeff_apply, map_sum, map_mul]
  unfold IntegralDifferentialBasis
  rw [hrows]
  refine LinearIndependent.map' hL _ (LinearMap.ker_eq_bot.mpr ?_)
  exact Matrix.vecMul_injective_iff_isUnit.mpr hg'

theorem prime_power_dvd_left_mul_sub {B σ : Type} [Fintype B] {n : ℕ} (L : Matrix σ B (witt_vector_ring p)) {g h : Matrix B B (witt_vector_ring p)}
    (hgh : ∀ a b, (p : witt_vector_ring p) ^ n ∣ g a b - h a b) (α : σ) (l : B) :
    (p : witt_vector_ring p) ^ n ∣ (L * g) α l - (L * h) α l := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (hgh k l) _

end translated_frame_of_entrywise_congruence

open translated_frame_of_entrywise_congruence in
theorem finite_matrix_condition_valid : translated_frame_of_entrywise_congruence := by
  intro p _ _ W n ζ ξ κ hn _ _ hξ B _ _ g h hgh hg
  obtain ⟨dif_105, homogeneous_component_mem_move⟩ := hg
  refine ⟨?_, fun Z I τ _ _ L a int_109 hL => ?_⟩
  · refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, constant_coeff_of_vanishing_coordinates, ← matrix_constant_coeff_eq_of_congruent hn hgh, ← constant_coeff_of_vanishing_coordinates]
    exact (dif_105.map WittVector.constantCoeff).ne_zero
  · obtain ⟨E, hE, h_loc_19040⟩ := homogeneous_component_mem_move Z L a int_109 hL
    refine ⟨E, hE, fun ε hε => ?_⟩
    obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h_mem_1423⟩ := h_loc_19040 ε hε
    refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun i => ?_⟩
    have hc := hξ.congr Z (L i * g) (L i * h) (a i) int_109 (lifted_basis_mul_unit_det (hL i) dif_105) (prime_power_dvd_left_mul_sub (L i) hgh)
    have hi : SquareCornerBounds (induced_element_map hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε := h_mem_1423 i
    rw [hc] at hi
    exact hi

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
