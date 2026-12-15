import P.NormalizedWeightCoordinates_M71329
import P.ExistsMonicDivisionDegreeBound_M25418
import P.ContDiffAndPolynomialOfLinearGenerator_M90223
import P.SemilinearDegreeTransfer_M63646
import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.GradedPolynomialFractions
open finite_scale_index finite_scale_index.fib_100 finite_scale_index.fib_100.int_102 Matrix
open PolynomialMethods (ThetaOrbitSeparation ContainsSpecialLinear_1 GradedFractionGenerators bounded_automorphy_condition)
variable {D D' E E' : IsHypersurfacePresentation} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem direct_sum_pairing (h : analytic_polynomial_principle e) (x y : complex_coordinate_condition D.n ℚ) (x' y' : complex_coordinate_condition D'.n ℚ) :
    thi_100 e x x' ⬝ᵥ scaled_mul_mem_filtration E.L ℚ *ᵥ thi_100 e y y' = x ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ y + x' ⬝ᵥ scaled_mul_mem_filtration D'.L ℚ *ᵥ y' := by
  rw [L.dot_killing_mul_vec_eq_trace_2, L.dot_killing_mul_vec_eq_trace_2, L.dot_killing_mul_vec_eq_trace_2, h.1, h.1, block_diagonal_adjoint_mul, trace, ← e.sum_comp, Fintype.sum_sum_type]
  simp only [diag_apply, block_diagonal_adjoint_apply, fromBlocks_apply₁₁, fromBlocks_apply₂₂, trace]
theorem exists_rational_shift_diagonal {e' : Fin D.n ⊕ Fin E.n ≃ Fin E'.n} (h : analytic_polynomial_principle e) (h' : analytic_polynomial_principle e') :
    ∃ U : RootCorootAxioms E'.n, E'.Sub U ∧ E'.subalgebra_compatibility U 2 ∧ ∀ a b c, thi_100 e' a (thi_100 e b c) ∈ derivation_residue_set U ↔ a = b := by
  obtain ⟨U, m⟩ : ∃ U : RootCorootAxioms E'.n, ∀ a b c, thi_100 e' a (thi_100 e b c) ∈ U ↔ a = b :=
    ⟨LinearMap.eqLocus (LinearMap.funLeft ℚ ℚ fun i => e' (.inl i)) (LinearMap.funLeft ℚ ℚ fun i => e' (.inr (e (.inl i)))), fun a b c => by
      simp only [LinearMap.mem_eqLocus, funext_iff, LinearMap.funLeft_apply, int_102.frame_matrix_inl, int_102.frame_right_apply]⟩
  have o : ∀ {α : Type} (z : complex_coordinate_condition E'.n α), ∃ a b c, z = thi_100 e' a (thi_100 e b c) := fun z => by
    obtain ⟨a, y, rfl⟩ := exists_frame_coordinates (e := e') z
    obtain ⟨b, c, rfl⟩ := exists_frame_coordinates (e := e) y
    exact ⟨a, b, c, rfl⟩
  refine ⟨U, fun x p x' p' => ?_, ⟨two_pos, fun z => ?_⟩, fun a b c => ?_⟩
  · obtain ⟨a, b, c, rfl⟩ := o x
    obtain ⟨a', b', c', rfl⟩ := o x'
    rw [h'.1, block_diagonal_mul_vec_1, h.1, block_diagonal_mul_vec_1, m, (m _ _ _).1 p, (m _ _ _).1 p']
  · obtain ⟨a, b, c, rfl⟩ := o z
    have k : ∀ a b c, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (thi_100 e' a (thi_100 e b c)) = thi_100 e' (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) (thi_100 e (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero c)) := fun a b c =>
      (integral_realization_map_1 Int.cast).trans (congrArg _ (integral_realization_map_1 Int.cast))
    refine ⟨thi_100 e' (a + b) (thi_100 e (a + b) (c + c)), by rw [k, m], fun x p => ?_⟩
    obtain ⟨a', b', c', rfl⟩ := o x
    rw [show _ - _ = thi_100 e' (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) (thi_100 e (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) 0) from funext fun i => by
      obtain ⟨j | j, rfl⟩ := e'.surjective i
      · simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, int_102.frame_matrix_inl]; ring
      · obtain ⟨j | j, rfl⟩ := e.surjective j <;> simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, int_102.frame_matrix_inl, int_102.frame_right_apply] <;> ring, direct_sum_pairing h', direct_sum_pairing h, (m _ _ _).1 p]
    simp only [sub_dotProduct, zero_dotProduct]
    ring
  · simp only [L.mem_real_span_of_rational_duals, integral_realization_map_1, m]
    exact ⟨fun k => funext fun i => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
      rw [map_sub]; exact sub_eq_zero.2 (congrFun (k φ) i)), fun k φ => by rw [k]⟩
theorem algebraic_independent_of_generation {α : Matrix (Fin D'.n) (Fin D.n) ℚ} (h : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (k : ∀ y ∈ D.X, exists_positive_trace_ratio α *ᵥ y + 0 ∈ D'.X) :
    ThetaOrbitSeparation D D' α 0 := by
  refine ⟨h, ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩, k⟩
  have b : D'.Sub ⊥ := fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨b, zero_mem _⟩ : D'.subobject_of_weighted_submodule 0 ≤ ⊥) u), mulVec_zero]
theorem dependent_indicator {R : ℕ} (b : ContainsSpecialLinear_1 R) (p : Prop) [Decidable p] : PolynomialMethods.is_dependent_over_set R (if p then 1 else 0 : ℚ) := by
  have : 1 ≤ R := le_trans (by decide) b
  split_ifs
  exacts [by simpa using PolynomialMethods.AckermannBounds_1.exists_int_eq_coordinate (K := ℚ) (c := 1) (by simpa using this) this, PolynomialMethods.AckermannBounds_1.zero_is_dependent this]
theorem exists_dense_bounded_degree_sequence (y : complex_coordinate_condition D.n ℝ) : exists_positive_trace_ratio (1 : transform_compatible D.n ℚ) *ᵥ y + 0 = y := by simp [exists_positive_trace_ratio]
theorem frame_matrix_recovers_point (h : analytic_polynomial_principle e) : ∃ α : Matrix (Fin D'.n) (Fin E.n) ℚ, ThetaOrbitSeparation E D' α 0 ∧ (∀ R, ContainsSpecialLinear_1 R → PolynomialMethods.IteratedIdealBounds R α) ∧
    ∀ x x', exists_positive_trace_ratio α *ᵥ thi_100 e x x' + 0 = x' := by
  obtain ⟨α, a⟩ : ∃ α : Matrix (Fin D'.n) (Fin E.n) ℚ, ∀ i j, α i j = if e (.inr i) = j then 1 else 0 := ⟨of _, fun _ _ => rfl⟩
  have k : ∀ x x', α *ᵥ thi_100 e x x' = x' := fun x x' => funext fun i => by simp [a, mulVec, dotProduct, int_102.frame_right_apply]
  have k' : ∀ x x', exists_positive_trace_ratio α *ᵥ thi_100 e x x' + 0 = x' := fun x x' => funext fun i => by
    simp [a, exists_positive_trace_ratio, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ), int_102.frame_right_apply]
  refine ⟨α, algebraic_independent_of_generation (fun x => ext_iff_mulVec.2 fun z => ?_) fun y u => ?_, fun R b i j => a i j ▸ dependent_indicator b _, k'⟩
  · obtain ⟨x, x', rfl⟩ := exists_frame_coordinates (e := e) x
    obtain ⟨z, z', rfl⟩ := exists_frame_coordinates (e := e) z
    rw [← mulVec_mulVec, ← mulVec_mulVec, h.1, block_diagonal_mul_vec_1, k, k, k]
  · obtain ⟨x, x', rfl⟩ := exists_frame_coordinates (e := e) y
    rw [k']
    exact ((h.2.1 _ _).1 u).2
open PolynomialMethods.K
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable {F : ℕ → ℕ} (g : GradedFractionGenerators F) {R : ℕ} (b : ContainsSpecialLinear_1 R) {κ ι a c d : Type} [Fintype κ] [Fintype ι] [Fintype a] [Fintype c] [Fintype d]
include g b
theorem bounded_multiindex_family (n1 : Fintype.card κ ≤ R) (power_growth_estimate_of_le_pow : Fintype.card ι ≤ R) (polynomial_bound_by_sixth_power : Fintype.card a ≤ R) (eight_mul_sq_le_add_three_cube : Fintype.card c ≤ R) (mixed_sum_le_cube : Fintype.card d ≤ R)
    (α : ι → κ →₀ ℕ) (n : ∀ i k, α i k ≤ R) {H : (κ × d → ℂ) → Prop} {G : (d → ℂ) × (a → ℂ) → Prop} {G' : (d → ℂ) × (c → ℂ) → Prop}
    (h : bounded_automorphy_condition R H) (k : bounded_automorphy_condition R G) (k' : bounded_automorphy_condition R G') : bounded_automorphy_condition (F^[40] R) fun z : (ι × a → ℂ) × (c → ℂ) => ∃ (u : κ → ℂ) (v : d → ℂ) (w : a → ℂ),
      H (fun i => u i.1 * v i.2) ∧ G (v, w) ∧ G' (v, z.2) ∧ ∀ i, z.1 i = (∏ k ∈ (α i.1).support, u k ^ α i.1 k) * w i.2 := by
  have := automorphic_norm_condition.product_coordinate_model_of_automorphic_norm box_parametrization_principle.number_field_valuation_condition_holds_6 g b
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) (Fintype.card κ) 0 := ⟨n1⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) (Fintype.card ι) 0 := ⟨power_growth_estimate_of_le_pow⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) (Fintype.card a) 0 := ⟨polynomial_bound_by_sixth_power⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) (Fintype.card c) 0 := ⟨eight_mul_sq_le_add_three_cube⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) (Fintype.card d) 0 := ⟨mixed_sum_le_cube⟩
  have : ∀ i k, ScaleDominates (product_coordinate_model_of_automorphic_norm g b) (α i k) 0 := fun i k => ⟨n i k⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := product_coordinate_model_of_automorphic_norm g b) h).comp
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := product_coordinate_model_of_automorphic_norm g b) k).comp
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := product_coordinate_model_of_automorphic_norm g b) k').comp
  exact quotient_mem_of_not_exceptional (product_coordinate_model_of_automorphic_norm g b) 40
theorem bounded_automorphy_projection (n1 : Fintype.card κ ≤ R) (eight_mul_sq_le_add_three_cube : Fintype.card c ≤ R) {G : (κ → ℂ) × (c → ℂ) → Prop} (k : bounded_automorphy_condition R G) :
    bounded_automorphy_condition (F^[9] R) fun x => ∃ y, G (x, y) := by
  have := automorphic_norm_condition.product_coordinate_model_of_automorphic_norm box_parametrization_principle.number_field_valuation_condition_holds_6 g b
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) (Fintype.card κ) 0 := ⟨n1⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) (Fintype.card c) 0 := ⟨eight_mul_sq_le_add_three_cube⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := product_coordinate_model_of_automorphic_norm g b) k).comp
  exact quotient_mem_of_not_exceptional (product_coordinate_model_of_automorphic_norm g b) 9
end ArithmeticAlgebra.GradedPolynomialFractions
