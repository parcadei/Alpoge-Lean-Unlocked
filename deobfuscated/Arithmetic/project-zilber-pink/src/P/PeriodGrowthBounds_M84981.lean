import P.PairingConditionOfAbsDetLe_M15173
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.PolynomialMatrixReduction
open Matrix Complex Filter Topology finite_scale_index.L PolynomialMatrixEvaluation_1 ResidueMatrices
variable {D : IsHypersurfacePresentation} {N M : ℕ} {u v : transform_compatible D.n ℤ} {γ β : matrix_transformation_group D.n} {y : complex_coordinate_condition D.n ℝ}

theorem exists_embedding_transcendental_image (c2 : F.card_common_zeros_le_of_not_dvd) (h : γ ∈ D.norm_kronecker_eq_mul 3) (hy : y ∈ D.X) (e : arithmeticAction_1 γ y = y) : γ = 1 := by
  have b : derivation_residue_set (⊥ : RootCorootAxioms D.n) = ⊥ := le_bot_iff.1 (mul_vec_mem_of_generators.2 fun x a => by
    rw [show x = 0 from a]; exact funext fun _ => Rat.cast_zero)
  have w : D.analytic_sequence_of_auxiliary_hypotheses ⊥ y = {y} := Set.ext fun x => ⟨fun a => sub_eq_zero.1 (b.le a.2), fun a => by
    rw [show x = y from a]; exact ⟨hy, by rw [sub_self]; exact zero_mem _⟩⟩
  have := (c2 D ⊥ y γ h ⟨⟨hy, fun x a z _ => by rw [show x = 0 from a, ad_zero_2, zero_mulVec]; rfl, fun x a => by
    rw [show cartier_operator_of_perfect_field x = 0 from b.le (rational_cast_mem_real_span a), mulVec_zero]; exact zero_mem _⟩, fun _ _ _ => bot_le⟩ (by rw [w, Set.image_singleton, e])).2
  exact Units.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ((mulVec_injective (funext fun z => (this z (mem_matrix_centralizer_iff.2 fun x a => by
    rw [show x = 0 from a, ad_zero_2, zero_mulVec])).trans (one_mulVec z).symm)).trans matrix_lift_one.symm))
def PeriodGrowthBounds (D : IsHypersurfacePresentation) (a : complex_coordinate_condition D.n ℤ) : Prop := ∀ x ∈ D.X, ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = 0
def directional_polynomial_function_condition {R : Type} [CommRing R] (z : transform_compatible D.n R) : Prop := finite_scale_index.N.ProductFieldAutomorphism D z ∧ ∀ a, PeriodGrowthBounds D a → z *ᵥ (Int.castRingHom R ∘ a) = Int.castRingHom R ∘ a
section
variable {R : Type} [CommRing R] {z z' : transform_compatible D.n R}
theorem directional_polynomial_function_condition.mul (a : directional_polynomial_function_condition z) (b : directional_polynomial_function_condition z') : directional_polynomial_function_condition (z * z') := ⟨matrix_map_action_mul_1 a.1 b.1, fun x h => by rw [← mulVec_mulVec, b.2 x h, a.2 x h]⟩
theorem directional_polynomial_function_condition.exi_104 (a : directional_polynomial_function_condition z) : directional_polynomial_function_condition z⁻¹ := ⟨inv_action_action_eq_self a.1, fun x h => by
  conv_lhs => rw [← a.2 x h, mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec]⟩
theorem differential_condition_of_level_mem (el : orthogonal_splitting_polynomial_estimate) (h : γ ∈ D.norm_kronecker_eq_mul 3) : directional_polynomial_function_condition (pairing_condition_of_abs_det_le R γ.1) :=
  ⟨product_field_automorphism_map_1 _ ⟨(isUnit_iff_isUnit_det _).1 γ.isUnit, (((canonical_heights D 3).1 γ).1 h).1.1⟩, fun a k => by
    have := ((el D).2.2.1 γ h).2 (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) k
    rw [map_matrix_mul_vec_1, show γ.1 *ᵥ a = a from funext fun i => Int.cast_injective (α := ℚ)
      ((congrFun (map_matrix_mul_vec_1 (Int.castRingHom ℚ) γ.1 a) i).symm.trans (congrFun this i))]⟩
end
theorem modular_condition_iff_unit : directional_polynomial_function_condition (pairing_condition_of_abs_det_le (ZMod N) u) ↔ IsUnit (pairing_condition_of_abs_det_le (ZMod N) u) ∧ ∀ a, ConjugatePeriodLattice N (u * ad D.L ℤ a) (ad D.L ℤ (u *ᵥ a) * u) ∧
    (PeriodGrowthBounds D a → ∀ i, (N : ℤ) ∣ (u *ᵥ a - a) i) := by
  have k : ∀ a, pairing_condition_of_abs_det_le (ZMod N) u *ᵥ (Int.castRingHom _ ∘ a) = Int.castRingHom _ ∘ a ↔ ∀ i, (N : ℤ) ∣ (u *ᵥ a - a) i := fun a => by
    rw [map_matrix_mul_vec_1, funext_iff]
    exact forall_congr' fun i => eq_comm.trans (ZMod.intCast_eq_intCast_iff_dvd_sub (a i) _ N)
  refine ⟨fun h => ⟨is_unit_of_product_field_automorphism h.1, fun a => ⟨conjugate_period_lattice_iff_local.2 (by rw [map_mul, map_mul, map_matrix_ad, map_matrix_ad, ← map_matrix_mul_vec_1, h.1.2]), fun c => (k a).1 (h.2 a c)⟩⟩,
    fun h => ⟨⟨(isUnit_iff_isUnit_det _).1 h.1, (MatrixIdeal_1.map_lie_automorphism_iff _ u).2 fun j => conjugate_period_lattice_iff_local.1 (h.2 _).1⟩, fun a c => (k a).2 ((h.2 a).2 c)⟩⟩
theorem exists_witness_of_equiv_pullbacks (h : γ ∈ D.norm_kronecker_eq_mul 3) (e : pairing_condition_of_abs_det_le (ZMod N) γ.1 = 1) : γ ∈ D.norm_kronecker_eq_mul N :=
  ((canonical_heights D N).1 γ).2 ⟨(((canonical_heights D 3).1 γ).1 h).1, conjugate_period_lattice_iff_local.2 (e.trans (map_one _).symm)⟩
theorem exists_prime_le_of_derivative_det_not_mem (h : M ∣ N) (e : pairing_condition_of_abs_det_le (ZMod N) u = pairing_condition_of_abs_det_le (ZMod N) v) : pairing_condition_of_abs_det_le (ZMod M) u = pairing_condition_of_abs_det_le (ZMod M) v :=
  conjugate_period_lattice_iff_local.1 fun i j => (Int.natCast_dvd_natCast.2 h).trans (conjugate_period_lattice_iff_local.2 e i j)

theorem exists_finite_level_transforms (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (norm_sq_mul_pow_le_sum_of_squares : MatrixNorms_1.compact_domain_coordinate_bound) (f670928 : idempotent_component_hom) (real_matrix_estimate_1 : analytic_continuity_condition_6) (D : IsHypersurfacePresentation) : ∃ (N₁ : ℕ) (ι : Type) (_ : Fintype ι) (γ : ι → matrix_transformation_group D.n), 0 < N₁ ∧
    (∀ i, γ i ∈ D.norm_kronecker_eq_mul 3) ∧ ∀ M u v, directional_polynomial_function_condition (pairing_condition_of_abs_det_le (ZMod (N₁ * M)) u) → directional_polynomial_function_condition (pairing_condition_of_abs_det_le (ZMod (N₁ * M)) v) → (∀ i, ∃ b : transform_compatible D.n (ZMod (N₁ * M)),
      pairing_condition_of_abs_det_le (ZMod (N₁ * M)) u * pairing_condition_of_abs_det_le (ZMod (N₁ * M)) (γ i).1 = b * pairing_condition_of_abs_det_le (ZMod (N₁ * M)) u ∧
        pairing_condition_of_abs_det_le (ZMod (N₁ * M)) v * pairing_condition_of_abs_det_le (ZMod (N₁ * M)) (γ i).1 = b * pairing_condition_of_abs_det_le (ZMod (N₁ * M)) v) → ConjugatePeriodLattice M u v := by
  obtain ⟨e, he, -⟩ := f670928 D
  obtain ⟨V, t, s, sp⟩ := norm_sq_mul_pow_le_sum_of_squares D 3 three_pos dvd_rfl
  obtain ⟨π, h, weierstrass_invariants_and_torsion_mem⟩ := weighted_derivative_sequence count_le_succ_height_mul_pi f670928 real_matrix_estimate_1 he t s
  choose n c g hg using fun i => Submodule.mem_span_set'.1 (sp _ (weierstrass_invariants_and_torsion_mem (Pi.single i 1)))
  choose γ h_mem_1711 h_loc_19751 using fun i j => (g i j).2
  obtain ⟨⟨b, exi_122⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (Sum.elim (fun p : Σ i, Fin (n i) => c p.1 p.2) fun p : Fin D.n × Fin D.n => π p.1 p.2)
  choose z hz using hb
  have com_109 : (scaled_mul_mem_filtration D.L ℤ).det ≠ 0 := fun k => killing_det_ne_zero (R := ℚ) D.mem (by
    rw [show scaled_mul_mem_filtration D.L ℚ = pairing_condition_of_abs_det_le ℚ (scaled_mul_mem_filtration D.L ℤ) from rfl, ← RingHom.map_det, k, map_zero])
  have is_compatible_lie_extension := Int.natAbs_pos.2 (mul_ne_zero com_109 (nonZeroDivisors.ne_zero exi_122))
  refine ⟨_, Σ i, Fin (n i), inferInstance, fun p => γ p.1 p.2, is_compatible_lie_extension, fun p => h_mem_1711 _ _, fun M u v hu wed_100 H l i => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : complex_coordinate_condition D.n ℤ, Int.castRingHom ℚ ∘ a = b • π *ᵥ Pi.single i 1 :=
    ⟨fun k => z (.inr (k, i)), funext fun k => (hz _).trans (by simp)⟩
  have a1 : ad D.L ℤ a = ∑ j, z (.inl ⟨i, j⟩) • ((γ i j).1 - 1) := Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
    show pairing_condition_of_abs_det_le ℚ _ = pairing_condition_of_abs_det_le ℚ _
    rw [map_matrix_ad, ha, ad_eq_structure_matrix, map_zsmul, ← ad_eq_structure_matrix, ← hg, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_zsmul, map_sub, map_one, ← h_loc_19751, ← smul_assoc, ← Int.cast_smul_eq_zsmul ℚ (z _)]
      exact congrArg (· • _) (hz (.inl ⟨i, j⟩)).symm)
  have a2 : PeriodGrowthBounds D (b • Pi.single i 1 - a) := fun y hy => by
    have e0 : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (b • Pi.single i 1 - a) = (1 - π) *ᵥ (b • Pi.single i 1) := by
      rw [sub_mulVec, one_mulVec, mulVec_smul, ← ha, ← map_combined_theta_data (Int.castRingHom ℚ)]
      exact funext fun k => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
    have := (he.2 (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (b • Pi.single i 1 - a)))).2 y hy
    rwa [show e *ᵥ _ = 0 by rw [e0, ← lifted_matrix_mul_vec, mulVec_mulVec, show exists_positive_trace_ratio (1 - π) = exists_positive_trace_ratio 1 - exists_positive_trace_ratio π from map_sub (minpoly_eq_of_monic_irreducible ℝ) _ _, trace_ratio_one, mul_sub,
      mul_one, h.f670928, sub_self, zero_mulVec], sub_zero] at this
  refine Int.dvd_of_mul_dvd_mul_left (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne') ?_
  rw [← Nat.cast_mul, Int.natCast_natAbs, ← abs_dvd_abs, abs_mul, abs_abs, ← abs_mul, abs_dvd_abs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  generalize ((scaled_mul_mem_filtration D.L ℤ).det * b).natAbs * M = N at *
  have w := wed_100.exi_104.mul hu
  have wei_121 := mul_nonsing_inv_cancel_left _ (pairing_condition_of_abs_det_le (ZMod N) u) wed_100.1.1
  have tez_100 : ∀ j, (pairing_condition_of_abs_det_le (ZMod N) v)⁻¹ * pairing_condition_of_abs_det_le (ZMod N) u * pairing_condition_of_abs_det_le (ZMod N) (γ i j).1 = pairing_condition_of_abs_det_le (ZMod N) (γ i j).1 * ((pairing_condition_of_abs_det_le (ZMod N) v)⁻¹ * pairing_condition_of_abs_det_le (ZMod N) u) := fun j =>
    (is_unit_of_product_field_automorphism wed_100.1).mul_left_cancel (by
      obtain ⟨c, c1, c2⟩ := H ⟨i, j⟩
      rw [← mul_assoc, wei_121, ← mul_assoc, c1, c2, mul_assoc, wei_121])
  generalize (pairing_condition_of_abs_det_le (ZMod N) v)⁻¹ * pairing_condition_of_abs_det_le (ZMod N) u = x at *
  have twm_100 : ad D.L (ZMod N) ((x - 1) *ᵥ (Int.castRingHom _ ∘ a)) = 0 := by
    rw [sub_mulVec, one_mulVec, ad_sub_1, sub_eq_zero]
    refine (is_unit_of_product_field_automorphism w.1).mul_right_cancel ?_
    rw [← w.1.2, ← map_matrix_ad, a1, map_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_zsmul, map_sub, map_one, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, tez_100, mul_one, one_mul]
  have analytic_tensor_entry : (x - 1) *ᵥ (Int.castRingHom _ ∘ a) = b • (x - 1) *ᵥ Pi.single i 1 := by
    have := w.2 _ a2
    rw [show Int.castRingHom (ZMod N) ∘ (b • Pi.single i 1 - a) = b • Pi.single i 1 - Int.castRingHom _ ∘ a from by
      rw [← map_combined_theta_data (Int.castRingHom (ZMod N))]; exact funext fun k => by simp, mulVec_sub, sub_eq_sub_iff_sub_eq_sub] at this
    rw [← mulVec_smul, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec, this]
  have invariant_period_coefficient := congrArg (fun t => (pairing_condition_of_abs_det_le (ZMod N) v *ᵥ (scaled_mul_mem_filtration D.L (ZMod N)).adjugate *ᵥ t) l)
    (show scaled_mul_mem_filtration D.L (ZMod N) *ᵥ (b • (x - 1) *ᵥ Pi.single i 1) = 0 from funext fun k => by
      rw [← single_one_dotProduct k (_ *ᵥ _), dot_killing_mul_vec_eq_trace_2, ← analytic_tensor_entry, twm_100, mul_zero, trace_zero]; rfl)
  simp only [mulVec_zero] at invariant_period_coefficient
  rw [mulVec_mulVec _ (adjugate _), adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul, mulVec_smul, mulVec_mulVec, mul_sub, wei_121,
    mul_one, ← map_sub, mulVec_single_one, show scaled_mul_mem_filtration D.L (ZMod N) = pairing_condition_of_abs_det_le (ZMod N) (scaled_mul_mem_filtration D.L ℤ) from rfl, ← RingHom.map_det] at invariant_period_coefficient
  simpa [mul_assoc] using invariant_period_coefficient

theorem exists_primitive_residue_multiple (T : Set ℂ) (f : T.Finite) (h : ∀ z ∈ T, IsAlgebraic ℚ z) :
    ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ z ∈ T, σ z = z := by
  haveI := f.to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ T) := IntermediateField.finiteDimensional_adjoin fun z hz => (h z hz).isIntegral
  obtain ⟨ζ, hζ⟩ := Field.exists_primitive_element ℚ (IntermediateField.adjoin ℚ T)
  refine ⟨ζ, (Algebra.IsAlgebraic.isAlgebraic ζ).algHom (IntermediateField.val _), fun τ hτ z hz => ?_⟩
  have f : ∀ z : IntermediateField.adjoin ℚ T, τ z = z := fun z => by
    have hz : z ∈ IntermediateField.adjoin ℚ {ζ} := hζ ▸ trivial
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx => rw [hx]; exact hτ
    | algebraMap q => simp
    | add x y _ _ hx hy => rw [IntermediateField.coe_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [IntermediateField.coe_mul, map_mul, hx, hy]
    | inv x _ hx => rw [IntermediateField.coe_inv, map_inv₀, hx]
  exact f ⟨z, IntermediateField.subset_adjoin _ _ hz⟩

end finite_scale_index.analytic_matrix_data.PolynomialMatrixReduction
