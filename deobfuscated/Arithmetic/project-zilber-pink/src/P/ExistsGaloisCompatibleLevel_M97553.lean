import P.FinrankAdjoinLeCardOfGaloisLabels_M47652
import P.IntegralBaseOfPositiveLevel_M92028
import P.PowerBasisDifferentBound_M17474

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix Complex SiegelGeometry SiegelGeometry.finite_place_chordal_distance_properties IntermediateField
variable {g : ℕ}

open SiegelGeometry.finite_place_chordal_distance_properties.T in
theorem finite_dimensional_lift_estimate (h2 : nondegenerate_matrix_conditions) (d1 : integral_extension_condition_3) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) {M : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) :
    ∃ C : ℕ, ∀ (τ : WittCoordinateLift g) (k : Equ_100) (S : Finset (WittCoordinateLift g)), FiniteDimensional ℚ k → ex (1 / (8 * M ^ 2)) ∈ k →
      (∀ σ, bou_100 k σ → ∃ (τ' : WittCoordinateLift g) (u : _) (γ : GermExpressionBound g), GaloisLevelCompatibility σ τ τ' u ∧ arithmeticAction_1 γ.1 τ' ∈ S) →
        ∃ k₁, k ≤ k₁ ∧ GeneratedFunctionAlgebra M k₁ τ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (C * S.card) := by
  classical
  have arithmetic_polynomial_condition_5 : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (FiniteRelationWitnesses g M → FiniteRelationWitnesses g M)) ×ˢ
    Fintype.piFinset fun _ : FiniteRelationWitnesses g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  refine ⟨F.card, fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, le_one_sub_inv_mul⟩ := f1 k (FiniteRelationWitnesses g M × FiniteRelationWitnesses g M) (fun p => tangent_minor_cross_identity M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * number_field_evaluation_estimate M w.2 (w.1.1 p.2) / (w.1.2 p.1 * number_field_evaluation_estimate M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, h_ne_zero_319, v⟩ := m.val
      obtain ⟨π, ζ, map_zeta_ratio_inv_action, -, determinant_product_equations_of_fintype⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := determinant_product_equations_of_fintype τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff arithmetic_polynomial_condition_5.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 deformed_anticommutator using fun c : FiniteRelationWitnesses g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (number_field_evaluation_estimate M τ c) = κ / s * (ξ c / ζ (f c) * number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using map_zeta_ratio_inv_action (f c)
        rw [deformed_anticommutator] at this
        rw [s2, show σ (number_field_evaluation_estimate M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), arithmeticAction_1 γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset arithmetic_polynomial_condition_5 _).2 (by rw [div_pow, x1, map_zeta_ratio_inv_action, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [tangent_minor_cross_identity, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero h_ne_zero_319 s0)]
  exact ⟨k₁, a2, ⟨m.src, a1, a2 hζ, fun c₀ c => le_one_sub_inv_mul (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩

open MatrixSubmoduleGeometry in
theorem exists_galois_compatible_level (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (base : SiegelGeometry.absolute_value_hypothesis) (a1 : unlikely_intersection_height_bound_2) (le_one_sub_inv_mul : height_condition) (d : integral_extension_condition_3) (c2 : automorphic_period_and_dual_lattice_laws) (g : ℕ) :
    ThresholdIndexedPath fun M => ∀ (τ : WittCoordinateLift g) k σ, GeneratedFunctionAlgebra M k τ → bou_100 k σ → ∃ u, GaloisLevelCompatibility σ τ τ u ∧ SiegelGeometry.congruent_at_prime M (u M) 1 := by
  refine backward_orbit_mono (polynomial_backward_orbit_and (base g 1 one_pos) (a1 g)) ?_
  rintro M hM ⟨⟨number_field_polynomial_data_2, 𝒯, B⟩, a1⟩ τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast ex_one_div_is_primitive_root (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (root_eq_zero_or_mem hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), ex_int_div] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : SiegelGeometry.congruent_at_prime (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, h_ne_zero_319, h⟩ := mk.val
  replace h : ∀ c, σ (number_field_evaluation_estimate M τ c) = κ * number_field_evaluation_estimate M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [period_action_zero] at p
    rw [theta_series_coordinate_formula d hk.1, theta_series_coordinate_formula d mk.tgt, ← complex_series_rational_argument d hk.1, h M _ (by positivity) dvd_rfl, complex_series_rational_argument d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := MatrixSubmoduleGeometry.congruent_iff_eq_add_smul.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, dist_le_of_rare_residue_error, dist_le_of_rare_residue_error, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, adjoint_relation_of_local_coordinates⟩ := B.exists_bounded_eliminant_of_invariant_family τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 adjoint_relation_of_local_coordinates c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * number_field_evaluation_estimate M τ c₀ / σ (number_field_evaluation_estimate M τ c₀), div_ne_zero (mul_ne_zero h_ne_zero_319 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [tangent_minor_cross_identity, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have h_loc_13857 := (B.symplectic_phase_eq γ hγ).imp (congruent_of_dvd (number_field_polynomial_data_2.mul_left 2)) (congruent_of_dvd (number_field_polynomial_data_2.mul_left 2))
  have analytic_complexity_bound : M ∣ 2 * M ^ 2 := (dvd_pow_self M two_ne_zero).mul_left 2
  have u4 := (congruent_iff_reduction_eq_1.1 (mk.cyclotomic_exponents_compatible M _ (by positivity) analytic_complexity_bound)).trans (congruent_iff_reduction_eq_1.1 (congruent_of_dvd analytic_complexity_bound u1))
  have m1 := (le_one_sub_inv_mul g).1 σ _ _ _ _ _ _ mk ((le_one_sub_inv_mul g).2 γ τ' mk.tgt h_loc_13857)
  obtain e | e := (B.symplectic_phase_eq γ hγ).imp (congruent_of_dvd (Dvd.intro_left 2 rfl)) (congruent_of_dvd (Dvd.intro_left 2 rfl))
  · exact ⟨_, m1, by simpa only [congruent_iff_reduction_eq_1, map_mul, u4, map_one, mul_one] using e⟩
  · have dot_product_singleton_words := (le_one_sub_inv_mul g).2 ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ _ hk.1 (.inr (congruent_iff_reduction_eq_1.2 rfl))
    rw [(exists_square_decomposition_of_quartic g).1 (Subtype.val (⟨-1, _⟩ : GermExpressionBound g)), show exists_derivation_over_algebraic_extension (-1 : upper_half_plane_relation g ℤ) = -1 from (fibre_relation_neg _).trans (congrArg _ matrix_transfer_one),
      ((exists_square_decomposition_of_quartic g).2.2.1 _).2] at dot_product_singleton_words
    exact ⟨_, (le_one_sub_inv_mul g).1 σ _ _ _ _ _ _ m1 dot_product_singleton_words, by
      simp only [congruent_iff_reduction_eq_1, map_mul, u4, congruent_iff_reduction_eq_1.1 e, map_one, map_neg, mul_one, neg_mul_neg]⟩

theorem uniform_witt_coordinate_bound (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (base : SiegelGeometry.absolute_value_hypothesis) (a1 : unlikely_intersection_height_bound_2) (pulled_back_operator_condition : integral_extension_condition_3) (c2 : MatrixSubmoduleGeometry.automorphic_period_and_dual_lattice_laws) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (g : ℕ) :
    ∃ C : ℕ, ∀ (k : Equ_100) (τ : WittCoordinateLift g) (S : Finset (WittCoordinateLift g)), FiniteDimensional ℚ k →
      (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ (τ' : WittCoordinateLift g) (u : _) (γ : GermExpressionBound g), GaloisLevelCompatibility σ τ τ' u ∧ arithmeticAction_1 γ.1 τ' ∈ S) →
        ∃ k' : Equ_100, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ C * Module.finrank ℚ k * S.card ∧
          ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k', σ a = a) → ∃ v, GaloisLevelCompatibility σ τ τ v ∧ SiegelGeometry.congruent_at_prime 3 (v 3) 1 := by
  obtain ⟨M₀, h0, H⟩ := polynomial_backward_orbit_and (base g 1 one_pos) (exists_galois_compatible_level exists_square_decomposition_of_quartic base a1 (number_field_prime_condition_16.ring_property_of_nondegenerate l1 exists_square_decomposition_of_quartic) pulled_back_operator_condition c2 g)
  have hM : 0 < 3 * M₀ := by omega
  obtain ⟨⟨-, 𝒯, b⟩, lift_compatibility_of_intertwining⟩ := H _ hM (Dvd.intro_left 3 rfl)
  have d3 : 3 ∣ 3 * M₀ := Dvd.intro _ rfl
  generalize 3 * M₀ = M at *
  obtain ⟨C, integral_base_of_positive_level⟩ := finite_dimensional_lift_estimate exists_square_decomposition_of_quartic pulled_back_operator_condition f1 b hM
  have sum_imaginary_smul_eq : IsIntegral ℚ _ := ((exponential_is_primitive_root hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional sum_imaginary_smul_eq
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, fun k τ S f h => ?_⟩
  obtain ⟨k₁, a, b, c⟩ := integral_base_of_positive_level τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) S inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => h σ fun a m => s a (le_sup_right (b := k) m)
  refine ⟨k₁, le_sup_right.trans a, b.2.1, c.trans ?_, fun σ s => ?_⟩
  · exact (Nat.mul_le_mul_right _ (finrank_sup_le _ k)).trans (le_of_eq (by ring))
  · obtain ⟨v, x, y⟩ := lift_compatibility_of_intertwining τ k₁ σ b s
    exact ⟨v, x, congruent_iff_reduction_eq_1.2 ((congruent_iff_reduction_eq_1.1 (x.cyclotomic_exponents_compatible 3 M hM d3)).trans (congruent_iff_reduction_eq_1.1 (congruent_of_dvd d3 y)))⟩

end finite_scale_index.ClosedProjectiveEmbedding
