import P.NormSqMulPowLeSumOfSquares_M44676
import P.ComplexMatrixHypotheses_M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.RootCorootAxioms
open Matrix NumberField valuative_approximation
open L (SurjectiveParabolicLieEndomorphism affine_map_intertwines ad_mul_vec_eq_neg_swap ad_smul_of_comm_ring ad_sub_1 ad_add_3 ad_sum_1 ad_zero_2 scaled_pairing_comm transpose_ad_mul_eq_neg_mul_ad)
open E (Equ_100)
open polynomial_differentiation_condition_1 (com_124 quadratic_forms_eq_sum_embeddings)
open W (aeval_eq_zero_iff_of_prime_relation)
section
variable {n m : ℕ} {L : IntegralLieBracket n} {L₁ : IntegralLieBracket m} {T : Submodule ℂ (complex_coordinate_condition n ℂ)} (R : EquivariantProjection L T) {e ε π : transform_compatible n ℂ}
  {J : Matrix (Fin m) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin m) ℂ} (p : LieBracketRetractConditions L L₁ J J' ε) {Y : complex_coordinate_condition m ℂ} {u : complex_coordinate_condition n ℂ}
include p
end
variable {D D' : IsHypersurfacePresentation} {i : GeneratedFunctionAlgebra D D'} {c q c₁ C C' q₁ : ℕ} {s : AbelianUniformizationData_1 i c q} {τ : LocalModelCompatibility s} (κ : IntegralHypersurfaceExtension τ c₁ C C' q₁)
theorem scalar_extension_of_regularity [PolynomialMethods.T.Sc] (weighted_monomial_mem : finite_scale_index.finitary_prime_condition.T.tagged_matrix_inverse_separation_condition) (intermediate_field_comparison_holds : intermediate_field_comparison_2) (valuation_condition_of_degree_bounds : kernel_generator_valuation_condition_1) (quadratic_form_eq_neg_trace : differential_regularity) : finite_scale_index.finitary_prime_condition.T.scalar_extension_condition_1 := by
  intro c c₁
  refine (weighted_monomial_mem c₁).projective_point_condition_mono fun C₀ h C C' hC => (h C hC).elim fun E sp => ⟨2 * E + 3 + 2, ?_⟩
  intro D D' i q s τ q₁ κ q₂ a y y' tr e padic_value_prime_zpow pa cont_diff_at_smul_fderiv_apply
  replace sp := fun l m k h => (sp _ _ _ _ _ _ _ _ _ (κ.d l m) k h).2
  clear h
  have := fderiv_block_component s
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have p := lie_bracket_retract_conditions κ.b s.mul_ad_eq_zero_of_weights.1.fa.2.2.1
  have q0 := κ.b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1
  have coordinate_local_weight : com_124 (ad κ.D₁.L ℚ y') = ad κ.D₁.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y')) := map_matrix_ad (Rat.castHom ℂ) y'
  have log_growth_bound_1 : IsNilpotent (ad κ.D₁.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y'))) := coordinate_local_weight ▸ padic_value_prime_zpow.map (Rat.castHom ℂ).mapMatrix
  have ce := ad_annihilates_of_nilpotent_projection s.R' p (specialize_integer_variables s quadratic_form_eq_neg_trace) log_growth_bound_1 (coordinate_local_weight ▸ pa)
  have sY : ∀ σ : ℂ ≃+* ℂ, σ ∘ (κ.b.J' *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y')) = κ.b.J'.map σ *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y') := fun σ =>
    (comp_mul_vec_eq_map_mul_vec σ _ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y'))).trans (congrArg _ (funext fun k => map_ratCast σ (y' k)))
  have ar := fun (σ : ℂ ≃+* ℂ) k => embedding_norm_bound_of_galois_bounds s.R' (p.map σ) (r := cartier_operator_of_perfect_field y') (x := κ.x')
    (connectedComponentIn_subset _ _ (κ.b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1.2.2.2.1 _ s.definable_coordinate_bounds.2.1.pt.1.1)) (by
      rw [IntegralHypersurfaceExtension.x', aeval_eq_zero_iff_of_prime_relation, L.complexify_mul_vec_1, show Matrix.map _ Complex.ofReal = (finite_type_countable_fibre_relations ℂ κ.b.ι).map σ from Matrix.ext fun x y => by simp [finite_type_countable_fibre_relations],
        mulVec_mulVec, ← valuation_matrix_mul, matrix_factor_eq_of_mul_eq p κ.b.sec_103.2.2.2.1]
      exact mem_of_pairing_eq_zero s.R' (p.map σ).e (L.mem_cell_iff_scaled_bounds.2 fun φ =>
        L.mem_real_span_of_rational_duals.1 s.definable_coordinate_bounds.2.1.pt.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    (chain_of_injective_reindexing s κ.b.rat.1 σ) (chain_of_injective_reindexing s κ.b.rat.2.1 σ) k (s.definable_coordinate_bounds.2.1.pr k).2.2.2.2.1
  have nonarchimedean_sum_le_one_mul : ∀ (l : IntegralFieldRealization) (σ : ℂ ≃+* ℂ) j, (τ.v l).ν (hermitian_pairing_eq_twice_norm_sq D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y'))) ≤
      ((τ.v l).ν q₁)⁻¹ ^ 3 * (((τ.v l).ν q₁)⁻¹ ^ E * ((τ.v l).ν q₂)⁻¹) ^ 2 := fun l σ j => by
    have o : ∀ N : ℕ, 0 < N → 1 ≤ ((τ.v l).ν N)⁻¹ := fun N h => by rw [Adj_101.inv_padic_norm_eq_prime_pow _ h]; exact one_le_pow₀ (exists_quartic_decomposition l)
    have h_loc_19286 : Ari_100 (exists_homogeneous_polynomial_over_algebra l) 1 (Rat.castHom ℚ_[l] ∘ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero y) := fun k => (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
    have specialize_coefficients : Rat.castHom ℚ_[l] ∘ y' = (admissible_polynomial_family_estimate l a).1 *ᵥ (Rat.castHom ℚ_[l] ∘ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero y) := e ▸ comp_mul_vec_eq_map_mul_vec _ _ _
    rw [show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y') = (τ.v l).κ ∘ Rat.castHom ℚ_[l] ∘ y' from funext fun k => (map_ratCast (τ.v l).κ (y' k)).symm] at ce ⊢
    by_cases m : l ∈ τ.𝓛
    · obtain ⟨k, polynomial_degree_bound_1, kK⟩ := (tr.2.2 l).2 m
      rw [(κ.on l m).2.1] at kK
      refine ad_product_vanishing κ valuation_condition_of_degree_bounds m (by positivity) ce (fun z => monomial_circuit_antitone (sp l m k ((κ.on l m).2.2.1 ▸ polynomial_degree_bound_1) _ z ?_) ?_) σ j
      · rw [specialize_coefficients, mulVec_mulVec]; exact one_mul (1 : ℝ) ▸ SeparatingLevelCoordinates.exi_110 kK.1.2.1.1 h_loc_19286 one_pos.le one_pos.le
      · rw [pow_mul', ← Adj_101.inv_padic_norm_eq_prime_pow (τ.v l) q0]; exact le_mul_of_one_le_right (by positivity) (o _ tr.2.1)
    · refine norm_sq_mul_pow_le_sum_of_squares κ valuation_condition_of_degree_bounds _ (by positivity) (fun k => ((τ.v l).nm _).trans_le ?_) σ j
      rw [specialize_coefficients]
      refine (SeparatingLevelCoordinates.exi_110 ((tr.2.2 l).1 m).1 h_loc_19286 (by positivity) one_pos.le k).trans ?_
      rw [mul_one, ← one_le_mul_frobenius_valuation (τ.v l)]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (o _ q0))
  have z : ∀ j, s.R'.π j *ᵥ κ.b.J' *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y') = 0 := fun j => (ar (.refl ℂ) j).2 (by_contra fun o => by
    have mat_105 : ∀ k, (κ.b.J' *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y')) k ∈ s.L ⊔ s.L' ⊔ i.F :=
      exi_104 (fun a b => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 a b)) fun k => SubfieldClass.ratCast_mem _ (y' k)
    let η : ↥(s.L ⊔ s.L' ⊔ i.F) := ⟨q₁ ^ (2 * E + 3) * q₂ ^ 2 * hermitian_pairing_eq_twice_norm_sq D.L (s.R'.π j) (κ.b.J' *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y')),
      mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (natCast_mem _ _) _)) (sum_mem (t := Finset.univ) fun k _ => mul_mem (mat_105 k)
        (exi_104 (A := scaled_mul_mem_filtration D.L ℂ) (fun _ _ => intCast_mem _ _) (exi_104 (fun a b => (le_sup_right.trans le_sup_left : s.L' ≤ s.L ⊔ s.L' ⊔ i.F)
          ((s.definable_coordinate_bounds.2.1.pr j).2.2.1 a b)) mat_105) k))⟩
    have f : ∀ φ : ↥(s.L ⊔ s.L' ⊔ i.F) →+* ℂ, ∃ (σ : ℂ ≃+* ℂ) (k : _),
        φ η = q₁ ^ (2 * E + 3) * q₂ ^ 2 * hermitian_pairing_eq_twice_norm_sq D.L (s.R'.π k) (κ.b.J'.map σ *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y')) := fun φ => by
      obtain ⟨σ, h⟩ := indexed_polynomial_row.EventuallyRingHom.exists_complex_automorphism_between_embeddings (algebraMap _ ℂ) φ
      obtain ⟨k, hk⟩ := (s.definable_coordinate_bounds.2.1.pr j).2.2.2.2.2 σ
      exact ⟨σ, k, (h η).symm.trans ((map_mul σ _ _).trans (by
        rw [map_hermitian_pairing, hk, sY, map_mul, map_pow, map_pow, map_natCast, map_natCast]))⟩
    have n0 : 0 ≤ quadratic_forms_eq_sum_embeddings κ.D₁ κ.x' (cartier_operator_of_perfect_field y') := (norm_nonneg _).trans (ar (.refl ℂ) j).1
    have n1 : ∀ N : ℕ, 0 < N → (N : ℂ) ≠ 0 := fun N h => Nat.cast_ne_zero.2 h.ne'
    have := intermediate_field_comparison_holds _ η 1 _ (fun h => mul_ne_zero (mul_ne_zero (pow_ne_zero _ (n1 _ q0)) (pow_ne_zero _ (n1 _ tr.2.1))) o
      (congrArg Subtype.val h)) one_ne_zero (fun φ => show _ ≤ ((q₁ : ℝ) + q₂) ^ (2 * E + 3 + 2) * quadratic_forms_eq_sum_embeddings κ.D₁ κ.x' (cartier_operator_of_perfect_field y') by
        obtain ⟨σ, k, h⟩ := f φ
        rw [h, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast, pow_add _ (2 * E + 3)]
        exact mul_le_mul (by gcongr <;> simp) (ar σ k).1 (norm_nonneg _) (by positivity)) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, by
        rw [Rat.cast_one, norm_one]
        refine Finset.prod_le_one₀ (fun φ _ => AbsoluteValue.nonneg _ _) fun φ _ => ?_
        obtain ⟨σ, k, h⟩ := f φ
        have a1 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ q0)
        have a2 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ tr.2.1)
        rw [h, map_mul, map_mul, map_pow, map_pow]
        exact (mul_le_mul_of_nonneg_left (nonarchimedean_sum_le_one_mul ⟨l, Fact.out⟩ σ k) (by positivity)).trans_eq (by simp only [inv_pow]; field_simp; ring)⟩
    rw [Rat.cast_one, abs_one] at this
    exact (pow_lt_one₀ (by positivity) cont_diff_at_smul_fderiv_apply Module.finrank_pos.ne').not_ge this)
  have t := pow_mul_mem_of_span_mul_le s.R' _ (s.R'.dec _).1 fun k h => (h (z k)).elim
  have u : κ.b.J' *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y') = 0 := L.eq_zero_of_ad_eq_zero D.mem (matrix_ext_on_generators s.R' (fun b w => by rw [zero_mulVec, (s.R'.isolate_weight_component _ t).1 b w]) fun k => by
    rw [zero_mulVec, ((s.R'.isolate_weight_component _ t).2 k).1, nil' p log_growth_bound_1 (s.R'.proj_comp_smul_add k).1 ((s.R'.isolate_weight_component _ t).2 k).1, zero_smul])
  have : y' = 0 := funext fun k => Rat.cast_eq_zero.1 (Complex.ofReal_eq_zero.1
    (congrFun (exists_prime_vanishing_ideal_1 κ.b fun σ => by rw [← sY, u, Adj_101.torsion_valuation_of_unit_order]) k))
  have : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero y = 0 := by rw [← one_mulVec (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero y), ← a.inv_mul, ← mulVec_mulVec, ← e, this, mulVec_zero]
  exact funext fun k => Int.cast_eq_zero.1 (congrFun this k)
end finite_scale_index.finitary_prime_condition.RootCorootAxioms
