import P.IntegralValuationPresentation_M93984
import P.ExistsIntermediateFieldWithIndepGenera_M72272
import P.IsIntegralOfPrimeLocalTests_M26928
import P.ValuationPolynomialOfDehomogenization_M82185
import P.ValuationExtensionOfDehomogenization_M50604
set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.B
open MvPolynomial SmoothHypersurfaces_1 prime_local_pairing_lower_bounds
theorem prime_local_pairing_lower_bounds.pow_dvd_of_mem_sup_span {N : ℕ} {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra L F] {O : ValuationSubring Ω} {π : O.comap (algebraMap L Ω)}
    [IsDiscreteValuationRing (O.comap (algebraMap L Ω))] (ir : Irreducible π) {J : Ideal (is_polynomial_map N (O.comap (algebraMap L Ω)))} {y : Fin N → F} {V : ValuationSubring F} (g : IntegralValuationPresentation π J y V)
    {l : Fin N} (one : y l = 1) {σ : Ω → Ω} (i : preserves_valuation_subring O σ) {A : F ≃+* F} (hy : ∀ i, A (y i) = y i)
    (h : ∀ c, ∃ c', σ (algebraMap L Ω c) = algebraMap L Ω c' ∧ A (algebraMap L F c) = algebraMap L F c') : (∀ c ∈ O.comap (algebraMap L Ω), algebraMap L F c ∈ V) ∧ preserves_valuation_subring V A := by
  have m : ∀ c ∈ O.comap (algebraMap L Ω), algebraMap L F c ∈ V := fun c hc => by simpa using (g.2.2.1 (C ⟨c, hc⟩) 0 l (isHomogeneous_C _ _)).1
  refine ⟨m, valuation_congruence_of_fixed_coordinates hy (fun c hc => ?_) (fun f r hf => by simpa only [one, one_pow, div_one] using g.2.2.1 f r l hf) g.2.2.2⟩
  obtain ⟨c', a, b⟩ := h c
  rw [b, ← map_sub]
  exact valuation_comparison_of_uniformizer ir g.2.1.2.1 m (by rw [map_sub, ← a]; exact i _ hc)
theorem height_one_of_ideal_algebra : ArithmeticAtlasHypotheses → finite_fiber_dedekind_condition → dedekind_field_condition_8 → local_section_derivative_bound → local_ideal_condition_1 → dedekind_field_condition_10 → automorphism_eq_of_ratio_constraints := by
  intro o admissible_polynomial_family_estimate _ ge is_unit_det_of_mem_group tt N n d K Ω R _ _ _ _ _ _ _ _ S I I' x x' O σ α β g_of_lefschetz_and_symmetric_operators valuation_derivation_estimate_1 f f' u i h k
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  rw [Nat.cast_mul, map_mul] at u
  have n1 := fun a : ℕ => (O.valuation_le_one_iff _).2 (natCast_mem O a)
  replace u := And.intro ((exists_adjoin_coeffs_of_valuation_cover O).1 ((n1 _).antisymm (u.ge.trans (mul_le_of_le_one_right' (n1 _))))) ((exists_adjoin_coeffs_of_valuation_cover O).1 ((n1 _).antisymm (u.ge.trans (mul_le_of_le_one_left' (n1 _)))))
  rcases (o.height_one_condition_4.2 K).1 (O.comap (algebraMap K Ω)) with e | ⟨v, e⟩
  · have s : ∀ c, σ c = c := fun c => (O.mem_or_inv_mem c).elim (fun a => sub_eq_zero.1 (triv e (i c a))) fun a => inv_injective ((map_inv₀ σ c).symm.trans (sub_eq_zero.1 (triv e (i _ a))))
    exact (prime_local_pairing_lower_bounds.ext (β := .refl R) f.2 (fun c => (h c).1.trans (congrArg _ (s c))) (by rintro _ ⟨a, b, rfl⟩; exact (k a b).1)).trans
      (prime_local_pairing_lower_bounds.ext (β := .refl R) f'.2 (fun c => (h c).2.trans (congrArg _ (s c))) (by rintro _ ⟨a, b, rfl⟩; exact (k a b).2)).symm
  have wed_100 : v ∉ S := fun m => (o.height_one_condition_4.2 K).2 S v m ((exists_adjoin_coeffs_of_valuation_cover _).2 ⟨Nat.cast_ne_zero.2 (Nat.cast_ne_zero.1 u.2.1), natCast_mem _ _, by
    rw [← e, ValuationSubring.mem_comap, map_inv₀, map_natCast]; exact u.2.2.2⟩)
  obtain ⟨J, z, l, m, cont_diff_at_smul_fderiv_apply, h_arg_985, one, fx, t, hz⟩ := adjoin_embedding_of_generators o.move o.ideal_field_of_smooth_hypersurface o.exists_bihomogeneous_coordinates (fun _ _ a => special_linear_polynomial_differential_condition.scalar_of_preserves_annihilator a) g_of_lefschetz_and_symmetric_operators wed_100 f (α := α) (fun c => (h _).1.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).1
  obtain ⟨J', z', l', m', exists_bounded_lie_data_of_finite_index, -, one', fx', t', hz'⟩ := adjoin_embedding_of_generators o.move o.ideal_field_of_smooth_hypersurface o.exists_bihomogeneous_coordinates (fun _ _ a => special_linear_polynomial_differential_condition.scalar_of_preserves_annihilator a) valuation_derivation_estimate_1 wed_100 f' (α := β) (fun c => (h _).2.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).2
  rw [← e] at cont_diff_at_smul_fderiv_apply exists_bounded_lie_data_of_finite_index
  obtain ⟨L, F, _, _, _, _, _, _, _, j, y, y', A, B, hj, ⟨rfl, ty, hA⟩, ⟨rfl, ty', hB⟩, hc, exists_uniform_valuation_bound_of_is_algebraic, fin⟩ := bounded_generated_family_transfer t t' h fx fx'
  have : NumberField L := NumberField.of_module_finite K L
  replace one : y l = 1 := j.injective (one.trans (map_one j).symm)
  replace one' : y' l' = 1 := j.injective (one'.trans (map_one j).symm)
  have exists_monic_division_degree_bound : IsDiscreteValuationRing (O.comap (algebraMap L Ω)) := by
    obtain ⟨w, q⟩ := ((o.height_one_condition_4.2 L).1 (O.comap (algebraMap L Ω))).resolve_left fun q => (valuation_of_independent_coordinates v).2 (by
      rw [← e, IsScalarTower.algebraMap_eq K L Ω, ← ValuationSubring.comap_comap, q]; rfl)
    rw [q]
    exact (valuation_of_independent_coordinates w).1
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible (O.comap (algebraMap L Ω))
  obtain ⟨a1, a2, a3⟩ := exists_prime_le_of_derivative_det_not_mem o.sat o.field o.closure o.exists_bihomogeneous_coordinates hj O m cont_diff_at_smul_fderiv_apply one ty hz
  obtain ⟨evr_100, blm_100, def_100⟩ := exists_prime_le_of_derivative_det_not_mem o.sat o.field o.closure o.exists_bihomogeneous_coordinates hj O m' exists_bounded_lie_data_of_finite_index one' ty' hz'
  obtain ⟨total_degree_aeval_le_sq, h_arg_5388⟩ := prime_local_pairing_lower_bounds.differential_dependence_of_paired_bounds o.gen o.field (valuation_polynomial_of_dehomogenization o.toReductionAndAtlasHypotheses o.toUniformDehomogenizationBounds o.finite_ring_of_reduction) (valuation_extension_of_dehomogenization o.toReductionAndAtlasHypotheses o.toUniformDehomogenizationBounds) admissible_polynomial_family_estimate m h_arg_985 (Function.ne_iff.2 ⟨l, one.trans_ne one_ne_zero⟩) a3
  obtain ⟨V, g⟩ := ge N n d L F _ π _ y exists_monic_division_degree_bound ir a1 a2 a3
  obtain ⟨V', g'⟩ := ge N n d L F _ π _ y' exists_monic_division_degree_bound ir evr_100 blm_100 def_100
  obtain rfl := is_unit_det_of_mem_group N n d L F _ π _ y exists_monic_division_degree_bound ir a1 a2 a3 d _ y' V V' evr_100 blm_100 def_100 total_degree_aeval_le_sq h_arg_5388 g g'
  obtain ⟨mem_range_iff_mul_vec_eq, iA⟩ := prime_local_pairing_lower_bounds.pow_dvd_of_mem_sup_span ir g one i hA fun c => (hc c).imp fun _ a => ⟨a.1, a.2.1⟩
  obtain ⟨-, mem_period_index_set⟩ := prime_local_pairing_lower_bounds.pow_dvd_of_mem_sup_span ir g' one' i hB fun c => (hc c).imp fun _ a => ⟨a.1, a.2.2⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap L F).injective
  refine fin (tt F V _ _ _ g.1 g.2.1 ((hc π).elim fun c a => A.symm_apply_eq.2 (a.2.2.trans a.2.1.symm)) (valuation_eval_degree_bound iA mem_period_index_set) exists_uniform_valuation_bound_of_is_algebraic
    ((exists_adjoin_coeffs_of_valuation_cover V).2 ⟨Nat.cast_ne_zero.2 (Nat.cast_ne_zero.1 u.1.1), natCast_mem _ _, ?_⟩))
  rw [← map_natCast (algebraMap L F), ← map_inv₀]
  exact mem_range_iff_mul_vec_eq _ (by rw [ValuationSubring.mem_comap, map_inv₀, map_natCast]; exact u.1.2.2)
end ProjectiveVarieties_1.B
