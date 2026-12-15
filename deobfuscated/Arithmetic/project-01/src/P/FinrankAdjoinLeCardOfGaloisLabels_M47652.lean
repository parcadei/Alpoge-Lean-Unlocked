import P.TrdegOfIndependentCoordinatePolynomial_M63759
import P.GermValueMul_M27053
import P.SignedLevelActionGrowthBounds_M80857
import P.LevelSubgroupOfMatrixAndPolynomial_M71871

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix Complex SiegelGeometry SiegelGeometry.number_field_prime_condition_16 IntermediateField
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100 GeneratedFunctionAlgebra multivariate_polynomial_condition_29 polynomial_backward_orbit_and exponential_is_primitive_root)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem exists_simple_lie_algebra_realization (p : Polynomial ℕ) : ∃ c, ∀ x, p.eval x ≤ (x + 2) ^ c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b + 1, fun x => ?_⟩
    have := (ha x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have := (hb x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [Polynomial.eval_add, pow_succ, mul_add]
    omega
  | monomial k a =>
    refine ⟨a + k, fun x => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left (by omega) k)

theorem congruent_iff_eq_add_smul {N : ℕ} {A B : upper_half_plane_relation g ℤ} : congruent_at_prime N A B ↔ ∃ K, A = B + N • K := by
  refine ⟨fun h => ?_, fun ⟨K, h⟩ i j => ⟨K i j, by rw [h, add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]⟩⟩
  choose K hK using h
  refine ⟨Matrix.of K, eq_add_of_sub_eq' ?_⟩
  ext i j; rw [hK, Matrix.smul_apply, nsmul_eq_mul, of_apply]
theorem derivation_extension_add_multiple {N : ℕ} {A B : upper_half_plane_relation g ℤ} (h : congruent_at_prime N A B) : ∃ K, satisfies_polynomial_system_1 K ∧ exists_derivation_over_algebraic_extension A = exists_derivation_over_algebraic_extension B + (N : ℚ) • K := by
  obtain ⟨K, rfl⟩ := congruent_iff_eq_add_smul.1 h
  exact ⟨finite_type_countable_fibre_relations K, integer_matrix_satisfies_system K, by rw [← fibre_relations_nsmul]; exact fibre_count_add _ _⟩
def galois_coordinate_compatibility (σ : ℂ ≃+* ℂ) (τ : WittCoordinateLift g) : Prop := ∃ (τ' : WittCoordinateLift g) (u : _) (γ : GermExpressionBound g), GaloisLevelCompatibility σ τ τ' u ∧ arithmeticAction_1 γ.1 τ' = τ

theorem symplectic_similitude_product_transport (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (a1 : unlikely_intersection_height_bound_2) {σ : ℂ ≃+* ℂ} {τ : WittCoordinateLift g} {u : ℕ → upper_half_plane_relation g ℤ} (h : GaloisLevelCompatibility σ τ τ u) {α : upper_half_plane_relation g ℚ}
    (hα : α ∈ symplecticGroup (Fin g) ℚ) {N₀ : ℕ} (h0 : 0 < N₀) (hs : ∀ N, 0 < N → N₀ ∣ N → satisfies_polynomial_system_1 (α * exists_derivation_over_algebraic_extension (u N) * α⁻¹)) :
    galois_coordinate_compatibility σ (upper_half_plane_action α τ) := by
  obtain ⟨M, hM, a1⟩ := a1 g
  obtain ⟨τ', v, wed_100, -⟩ := a1 M hM dvd_rfl σ _ (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic hα h.src).1
  obtain ⟨β, hβ, ⟨D, A, B, hD, hA, hB, hc⟩, rfl⟩ := group_condition_of_nondegenerate_matrix l1 exists_square_decomposition_of_quartic g σ τ τ τ' u v α hα h wed_100
  obtain ⟨w, -, hw⟩ := (galois_level_compatibility_iff.1 wed_100).2.2.exi_104 (approximate_translations_of_small_range l1 wed_100.tgt)
  obtain ⟨δ, hδ, e⟩ : ∃ δ ∈ symplecticGroup (Fin g) ℚ, δ * β = α :=
    ⟨_, (⟨α, hα⟩ * (⟨β, hβ⟩ : symplecticGroup (Fin g) ℚ)⁻¹).2,
      congrArg Subtype.val (inv_mul_cancel_right (⟨α, hα⟩ : symplecticGroup (Fin g) ℚ) ⟨β, hβ⟩)⟩
  have z : satisfies_polynomial_system_1 δ := by
    obtain ⟨a, a0, norm_sub_real_le_one_add_im⟩ := exists_nat_smul_matrix δ
    obtain ⟨b, exi_122, analytic_action_of_algebraic_data⟩ := exists_nat_smul_matrix α⁻¹
    have is_compatible_lie_extension : 0 < D * (N₀ * (a * b)) := by positivity
    have s := hs _ is_compatible_lie_extension ((Dvd.intro _ rfl).mul_left D)
    obtain ⟨K, h_le_8508, e1⟩ := derivation_extension_add_multiple (hc _ is_compatible_lie_extension)
    obtain ⟨K', h_arg_394, e2⟩ := derivation_extension_add_multiple (conjugate_period_lattice_iff_local.2 (((lie_representation_of_adjoint_generation _).map_mul _ _).trans ((hw _ is_compatible_lie_extension).2.trans (lie_representation_of_adjoint_generation _).map_one.symm)))
    rw [germ_value_mul, show exists_derivation_over_algebraic_extension (1 : upper_half_plane_relation g ℤ) = 1 from matrix_transfer_one] at e2
    rw [germ_value_mul, germ_value_mul, hA, hB, Nat.cast_mul, mul_smul, mul_smul_comm, smul_mul_assoc, ← smul_add] at e1
    replace e1 := smul_right_injective _ (by exact_mod_cast hD.ne' : (D : ℚ) ≠ 0) e1
    have mixed_monomial_reconstruction : satisfies_polynomial_system_1 (exists_derivation_over_algebraic_extension (w (D * (N₀ * (a * b))))) := integer_matrix_satisfies_system _
    generalize exists_derivation_over_algebraic_extension (v _) = x, exists_derivation_over_algebraic_extension (u _) = y, exists_derivation_over_algebraic_extension (w _) = x' at *
    have spe_100 : δ * x = α * y * α⁻¹ + (N₀ : ℚ) • (((a : ℚ) • δ) * K * ((b : ℚ) • α⁻¹)) := by
      rw [← mul_nonsing_inv_cancel_right α x (SymplecticGroup.symplectic_det hα), e1, ← mul_assoc, mul_add, add_mul,
        ← mul_assoc, e]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Nat.cast_mul, mul_comm (b : ℚ)]
    have finite_prime_condition_of_max_valuation_diff : δ = δ * x * x' - ((D * (N₀ * b) : ℕ) : ℚ) • (((a : ℚ) • δ) * K') := by
      rw [mul_assoc, e2, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, ← Nat.cast_mul,
        show D * (N₀ * b) * a = D * (N₀ * (a * b)) by ring, add_sub_cancel_right]
    rw [finite_prime_condition_of_max_valuation_diff, spe_100]
    exact ((s.add (((norm_sub_real_le_one_add_im.mul h_le_8508).mul analytic_action_of_algebraic_data).smul _)).mul mixed_monomial_reconstruction).fg_adjoin_and_is_transcendence_basis ((norm_sub_real_le_one_add_im.mul h_arg_394).smul _)
  obtain ⟨γ, rfl⟩ := z.ex
  refine ⟨_, v, ⟨γ, SymplecticGroup.mem_iff'.2 (matrix_transfer_injective ?_)⟩, wed_100, ?_⟩
  · rw [map_int_matrix_mul_1, map_int_matrix_mul_1, rationalize_integral_lattice]; exact SymplecticGroup.mem_iff'.1 hδ
  · rw [(exists_square_decomposition_of_quartic g).1, ← e]; exact ((((exists_square_decomposition_of_quartic g).2.2.2 β hβ).2 τ h.src).2.2 _ hδ).symm

theorem ideal_degree_of_generated_algebra {M : ℕ} {k : Equ_100} {τ : WittCoordinateLift g} (h : GeneratedFunctionAlgebra M k τ) : complex_polynomial_ideal_degree_condition ⊥ M (Module.finrank ℚ k) τ := by
  have := h.2.1
  let L : IntermediateField (⊥ : Subfield ℂ) ℂ := k.toSubfield.toIntermediateField fun q => bot_le (a := k.toSubfield) q.2
  have e : Module.finrank ℚ k = Module.finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  exact ⟨L, Module.finite_of_finrank_pos (e ▸ Module.finrank_pos), e.ge, h.2.2.2⟩

theorem finrank_adjoin_le_card_of_galois_labels (base : SiegelGeometry.absolute_value_hypothesis) (integral_base_of_positive_level : multivariate_polynomial_condition_29) (g : ℕ) : ThresholdIndexedPath fun M => ∃ C : ℕ, ∀ (k : Equ_100) (τ : WittCoordinateLift g), FiniteDimensional ℚ k →
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → galois_coordinate_compatibility σ τ) → ∃ k₁, GeneratedFunctionAlgebra M k₁ τ ∧ Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k := by
  obtain ⟨M₀, h0, H⟩ := base g 1 one_pos
  refine ⟨M₀, h0, fun M hM d => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := H M hM d
  obtain ⟨C, integral_base_of_positive_level⟩ := integral_base_of_positive_level g M 1 𝒯 b hM
  have sum_imaginary_smul_eq : IsIntegral ℚ _ := ((exponential_is_primitive_root hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional sum_imaginary_smul_eq
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, fun k τ f h => ?_⟩
  obtain ⟨k₁, a, b⟩ := integral_base_of_positive_level τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => by
      obtain ⟨τ', u, γ, x, y⟩ := h σ fun a m => s a (le_sup_right (b := k) m)
      exact ⟨τ', u, γ, x, Finset.mem_singleton.2 y⟩
  refine ⟨k₁, a, b.trans ?_⟩
  rw [Finset.card_singleton, mul_one, mul_right_comm]
  exact Nat.mul_le_mul_right _ (finrank_sup_le _ _)

theorem den (exists_affine_fourth_power_repr : exponential_coordinate_list) (polynomial_continuity_2 : polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : lie_normalizer_reduction_2) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) (eval_eq_zero_of_mapped_theta_vanishing : minimal_prime_count_and_generator_bounds) (base : SiegelGeometry.absolute_value_hypothesis) (integral_base_of_positive_level : multivariate_polynomial_condition_29) (exists_linear_matrix_bound : SiegelGeometry.theta_relations_field_condition) (g : ℕ) :
    ∃ c : ℕ, ∀ (k : Equ_100) (τ : WittCoordinateLift g) (𝔩 : Lie g), FiniteDimensional ℚ k → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → galois_coordinate_compatibility σ τ) →
      ultrafilter_bounded 𝔩 τ → 𝔩 ≤ SiegelGeometry.subobject_of_weighted_submodule τ → ∃ N ≤ (Module.finrank ℚ k + 2) ^ c, subalgebra_compatibility (𝔩 : Set (upper_half_plane_relation g ℚ)) N := by
  obtain ⟨M, hM, H⟩ := polynomial_backward_orbit_and (finrank_adjoin_le_card_of_galois_labels base integral_base_of_positive_level g) (exists_linear_matrix_bound g)
  obtain ⟨⟨C, dg⟩, a, b, valuation_det_le_of_span⟩ := H M hM dvd_rfl
  obtain ⟨e, eval_eq_zero_of_mapped_theta_vanishing⟩ := eval_eq_zero_of_mapped_theta_vanishing g
  obtain ⟨c, hc⟩ := exists_simple_lie_algebra_realization (((Polynomial.C a * (Polynomial.C C * Polynomial.X) ^ b + 2) ^ e + 2) ^ e)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat] at hc
  refine ⟨c, fun k τ 𝔩 f s t m => ?_⟩
  obtain ⟨k₁, i, d⟩ := dg k τ f s
  obtain ⟨𝔥, N, h1, h2, h3, h4⟩ := valuation_det_le_of_span _ τ i.1 (ideal_degree_of_generated_algebra i)
  obtain ⟨m1, dot_product_singleton_words⟩ := (exists_affine_fourth_power_repr g).2.2.2.2 τ i.1
  have n1 := ((polynomial_matrix_data_5 g τ).2.1 _ h1).1
  have power_growth_estimate_of_le_pow := ((polynomial_matrix_data_5 g τ).2.1 _ m1).1
  have mono : ∀ {x y : Lie g}, x ≤ y → analytic_sequence_of_auxiliary_hypotheses x τ ⊆ analytic_sequence_of_auxiliary_hypotheses y τ := fun l _ p =>
    ⟨p.1, Submodule.span_mono (Set.image_mono l) p.2⟩
  have w : analytic_sequence_of_auxiliary_hypotheses (SiegelGeometry.subobject_of_weighted_submodule τ) τ = analytic_sequence_of_auxiliary_hypotheses 𝔥 τ := ((((polynomial_continuity_2 g _ τ power_growth_estimate_of_le_pow).2.2.2.1 _ n1).2 (mono (dot_product_singleton_words _ h1.2.2))).2 h2.le)
  obtain ⟨h_arg_5483, def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1⟩ := (lie_normalizer_reduction_1 g 𝔥 τ).1 n1
  obtain ⟨-, p1, p2⟩ := (lie_normalizer_reduction_1 g h_arg_5483 τ).2 ist_100
  obtain ⟨-, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (lie_normalizer_reduction_1 g 𝔩 τ).2 t
  obtain ⟨N₁, r1, r2⟩ := eval_eq_zero_of_mapped_theta_vanishing 𝔥 h_arg_5483 τ N n1 ist_100.1 def_101 parameter_product_le_1 p1 h3
  obtain ⟨N₂, add_le_mul_add_div, mul_pow_add_sq_le⟩ := eval_eq_zero_of_mapped_theta_vanishing h_arg_5483 𝔩 τ N₁ ist_100.1 t.1 (definable_formula_exists_arrays _ τ ist_100.1 (by rw [matrix_criterion_of_valuation_reduction, ← w]; exact mono m))
    ((p2 _ τ power_growth_estimate_of_le_pow (by rw [matrix_criterion_of_valuation_reduction, w])).trans (dot_product_singleton_words _ (((exists_affine_fourth_power_repr g).2.2.1 𝔩 _).2 t.1.2.2))) bracket_quadratic_form_le r2
  refine ⟨N₂, add_le_mul_add_div.trans (le_trans ?_ (hc _)), mul_pow_add_sq_le⟩
  gcongr
  refine r1.trans ?_
  gcongr
  refine h4.trans ?_
  gcongr

end finite_scale_index.ClosedProjectiveEmbedding
