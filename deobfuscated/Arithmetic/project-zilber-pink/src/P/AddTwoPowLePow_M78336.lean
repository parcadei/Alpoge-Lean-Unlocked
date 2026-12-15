import P.ExistsFactorialUnitThresholdOfStd_M38972
import P.BoundedArithmeticThetaMonoCongr_M22109
set_option autoImplicit false
noncomputable section

namespace finite_scale_index.idempotent_component_hom.Q
open Matrix Complex finite_scale_index.Z.Ari_100
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition)
open W (aeval_eq_zero_iff_of_prime_relation bounded_presentation_embedding valuative_differential_condition BoundedArithmeticTheta BoundedAlgebraicInteger bounded_complex_family Le LieFactorIsomorphism TaggedMatrixPreservation integral_matrix_candidates AnalyticLocalSection differential_anticommutes_with_action)
open polynomial_differentiation_condition_1 (has_valuation_pullback_bounds)
open W.PolynomialDifferentials_4 (polynomial_differentiation_property)
open indexed_polynomial_row (ThetaOrbitSeparation local_test_polynomial_differential_condition)
variable {D₀ D : IsHypersurfacePresentation} {κ κ' : Type} [Fintype κ] [Fintype κ'] {B B' : ℝ}

theorem weighted_family_bound_of_pos {A : Type} {X : Set A} {w w₀ k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} {c : A → κ' → ℂ} {d ρ : ℂ} (h : BoundedArithmeticTheta X B w a b)
    (h' : ∀ i, BoundedArithmeticTheta X B' w₀ (fun x => d * (ρ • b x) i ^ k) c) (com_109 : 0 < k) (wei_121 : 0 < w₀) :
    BoundedArithmeticTheta X (k * B + w * B') (w * w₀) (fun x => d ^ w * (ρ ^ w * a x) ^ k) c :=
  (polynomial_differentiation_property _ _ _ _ _ B' _ _ _ _ c wei_121 ((polynomial_differentiation_property _ _ κ _ _ 0 _ _ _ _ 0 com_109 (polynomial_differentiation_property _ _ κ _ _ 0 _ _ _ _ 0 com_109
    ((polynomial_differentiation_property _ _ κ _ _ 0 _ _ _ _ 0 com_109 h).2.2.2.2 fun _ => ρ)).2.1).2.2.2.2 fun _ => d)).1 h'
theorem coordinate_bound_mono_1 {z : κ → ℂ} (h : bounded_complex_family B z) (l : B ≤ B') : bounded_complex_family B' z := h.imp_right (.imp fun _ a => ⟨a.1, fun i => W.IntegralLinearIndependence.mono (a.2 i) l⟩)
theorem tagged_coordinates_ne_zero {r M w Δ : ℕ} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (h : TaggedMatrixPreservation D M w z Δ) {x} (q : x ∈ D.X) : z x ≠ 0 :=
  (h.exists_nilpotent_stabilizer x q).elim fun a h e => h.1 (by rw [e, dotProduct_zero])
theorem tagged_preservation_mono {r M w Δ Δ' : ℕ} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (h : TaggedMatrixPreservation D M w z Δ) (l : Δ ≤ Δ') : TaggedMatrixPreservation D M w z Δ' :=
  ⟨⟨h.pos.1, h.pos.2.1, h.pos.2.2.1, h.pos.2.2.2.1, h.pos.2.2.2.2.trans l⟩, h.exists_valuation_comparison_family, h.sep, h.scalar_eq_zero_of_tangent_relation, h.int, fun M' k n f a b c =>
    (h.dim M' k n f a b c).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l)), h.homogeneous_dehomogenization_bound, h.exists_nilpotent_stabilizer, h.valuation_bound_of_matrix_estimates⟩
theorem analytic_local_section_mono {z : complex_coordinate_condition D.n ℝ → κ → ℂ} {Ξ s 𝔇} (h : AnalyticLocalSection D z Ξ B s 𝔇) (l : B ≤ B') : AnalyticLocalSection D z Ξ B' s 𝔇 :=
  ⟨h.1.imp fun _ a => ⟨fun i j => (a.1 i j).trans (Real.exp_le_exp.2 l), a.2⟩, h.2.1.imp fun _ a => ⟨a.1, W.IntegralLinearIndependence.mono a.2.1 l,
    fun i => bounded_arithmetic_theta_mono_congr_1 (a.2.2 i) l fun _ _ => rfl⟩, h.2.2.1.trans l, h.2.2.2.1, fun μ => W.IntegralLinearIndependence.mono (h.2.2.2.2.1 μ) l, h.2.2.2.2.2⟩
theorem theta_separation_mono {α : ThetaOrbitSeparation D₀ D} {N N' X X' : ℕ} (h : bounded_presentation_embedding D₀ D α N X) (l : N ≤ N') (l' : X ≤ X') : bounded_presentation_embedding D₀ D α N' X' :=
  ⟨h.1.imp fun _ a => ⟨a.1, a.2.1.trans l, a.2.2⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Int.ofNat_le.2 l'), h.2.2.2.2.2⟩
theorem bounded_embedding_of_den_dvd {α : transform_compatible D.n ℚ} {N : ℕ} (h : D.OrderedFamilyIso D α) (p : 0 < N) (d : ∀ i j, (α i j).den ∣ N) :
    bounded_presentation_embedding D D α N ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3) := ⟨⟨N, p, le_rfl, d⟩, h.1, h.2.2.1, h.2.2.2, by push_cast; omega, fun v _ =>
  Submodule.subset_span ⟨1, α⁻¹ *ᵥ v, fun _ => (one_mul _).trans (mul_one _).symm, by
    rw [one_mulVec, mulVec_mulVec, mul_nonsing_inv _ (is_unit_det_of_ordered_family_iso h), one_mulVec]⟩⟩
theorem identity_presentation_embedding : bounded_presentation_embedding D D 1 ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3) ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 3) :=
  bounded_embedding_of_den_dvd ordered_family_iso_one (by omega) (denominator_dvd_of_integral_smul (by omega) (nsmul_mem (one_mem _) _))
theorem uniform_polynomial_relations {t : ℝ} (h : 2 ≤ t) (a : ℕ) : (a : ℝ) + 1 ≤ t ^ a := by
  linarith [one_add_mul_sub_le_pow (show -1 ≤ t by linarith) a, le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t - 1 by linarith)]
theorem add_two_pow_le_pow {t : ℝ} (h : 2 ≤ t) (a b c : ℕ) : (b + 1) * (t + a) ^ c ≤ t ^ (b + (a + 1) * c) := by
  rw [pow_add, pow_mul]
  refine mul_le_mul (uniform_polynomial_relations h b) (pow_le_pow_left₀ (by positivity) ?_ c) (by positivity) (by positivity)
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right (uniform_polynomial_relations h a) (show 0 ≤ t by linarith), le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t by linarith)]

end finite_scale_index.idempotent_component_hom.Q
