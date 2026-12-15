import P.ReductionAndAtlasHypotheses_M18148
import P.ValuationSpecialization_M64026
import P.GOfLefschetzAndSymmetricOperators_M27906

set_option autoImplicit false

namespace ProjectiveVarieties_1
open MvPolynomial SmoothHypersurfaces_1 UniformBounds_1 UniformBounds_1.ValuationRestriction_4 ProjectiveVarieties_1.ValuedDifferentials

theorem polynomial_condition_of_atlas_and_valuation : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → valuative_descent_condition_1 → intermediate_field_valuation_comparison_1 := by
  intro _ u hL E R τ κ' _ _ _ _ _ _ _ _ _ _ t y D even_coordinate_form tb exists_valuation_comparison_family ge gt va q κ w
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero Alg_100 E
  obtain ⟨m, hm, c, l, r, b, ψ, bi, hb⟩ := u.exists_integral_commutator_expansion E R τ κ' t y D even_coordinate_form tb exists_valuation_comparison_family ge gt
  obtain ⟨s₀, hs⟩ := va r ψ bi
  obtain ⟨B, _, _, j, pj⟩ := u.pow.1 E R exists_valuation_comparison_family.fg (Fin s₀ × Fin r)
  let _ : Algebra Alg_100 B := ((algebraMap E B).comp (algebraMap Alg_100 E)).toAlgebra
  have : IsScalarTower Alg_100 E B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let z : Equiv.Perm (Fin s₀ × Fin r) → B := fun π => exists_integral_commutator_expansion ψ (j ∘ π) / exists_integral_commutator_expansion ψ j
  obtain ⟨P, n, n0, P0, hP⟩ := hL Alg_100 B _ _ z (algebraMap E B ∘ Sum.elim b w) fun i => hs B j pj _
  obtain ⟨g, symmetric_shear_conjugation, hg⟩ := hb (Fin (c * n + κ * (n * m)) × Fin s₀)
  obtain ⟨L, _, _, ι, p'⟩ := u.pow.1 E R exists_valuation_comparison_family.fg (Fin (Fintype.card ((Fin (c * n + κ * (n * m)) × Fin s₀) × Fin r)))
  let _ : Algebra Alg_100 L := ((algebraMap E L).comp (algebraMap Alg_100 E)).toAlgebra
  have : IsScalarTower Alg_100 E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨ε⟩ : Nonempty ((Fin (c * n + κ * (n * m)) × Fin s₀) × Fin r ≃ Fin _) := ⟨Fintype.equivFin _⟩
  have h_loc_9164 := derivation_embedding_family_comp_equiv p' ε
  choose α β hα hα' hβ using exists_map_of_embedding_families (F := Alg_100) u.pow u.associated_valuation exists_valuation_comparison_family.fg ge bi pj h_loc_9164
  have exi_122 : exists_integral_commutator_expansion ψ (ι ∘ ε) ≠ 0 := (u.associated_valuation Alg_100 E R exists_valuation_comparison_family.fg ge r ψ bi _ L _ h_loc_9164).1
  have map_zeta_ratio_inv_action : z 1 = 1 := div_self (u.associated_valuation Alg_100 E R exists_valuation_comparison_family.fg ge r ψ bi _ B _ pj).1
  refine ⟨_, n * m, L, inferInstance, inferInstance, inferInstance, inferInstance, ι, (g • exists_integral_commutator_expansion ψ (ι ∘ ε)) ^ n * ∏ ν, α ν (aeval z P),
    Nat.mul_pos n0 hm, p', mul_ne_zero (pow_ne_zero _ (smul_ne_zero symmetric_shear_conjugation exi_122)) (Finset.prod_ne_zero_iff.2 fun ν _ =>
      (map_ne_zero_iff _ (α ν).toRingHom.injective).2 P0), fun D' specialize_bivariate_coeffs_2 i O o => ?_⟩
  have ex : ∀ ν, ∃ π, O.valuation (α ν (z π)) = ht ((α ν : B →+* L) ∘ z) O := fun ν => by
    obtain ⟨x, hx, -, e⟩ := exists_valuation_eq_height ((α ν : B →+* L) ∘ z) O
    rcases hx with rfl | ⟨π, rfl⟩
    · exact ⟨1, by rw [map_zeta_ratio_inv_action, map_one, e]⟩
    · exact ⟨π, e⟩
  choose π hπ using ex
  obtain ⟨v, wed_100, le⟩ := valuation_matrix_reindex ε (valuation_matrix_reindex (bounded_pow π) (hg L _ (derivation_embedding_family_comp_equiv h_loc_9164 (bounded_pow π)))) D' specialize_bivariate_coeffs_2 O o
  have e1 : g • exists_integral_commutator_expansion ψ ((ι ∘ ε) ∘ bounded_pow π) = g • exists_integral_commutator_expansion ψ (ι ∘ ε) * ∏ ν, α ν (z (π ν)) := by
    rw [prod_map_permuted_ratio α hα π, smul_mul_assoc, mul_div_cancel₀ _ exi_122]
  rw [e1, map_mul, map_prod] at le
  refine ⟨v, wed_100, ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_prod]
  refine valuation_specialization (H := ht (algebraMap E L ∘ Sum.elim b w) O) (dot_one_pos_of_nonneg _ _) (log_height_monomials_le_1 ?_) ?_ (fun ν => ?_) le
  · rintro _ ⟨a, rfl⟩
    exact ⟨.inl a, rfl⟩
  · refine Fin.cases ?_ (fun a => log_height_le_of_comparison (algebraMap E L ∘ Sum.elim b w) O (.inr a)) i
    rw [show tendsto_of_flat_valuation_transfer w 0 = 1 from rfl, map_one, map_one]
    exact one_le_height _ _
  · have := ValuedDifferentials.move (α ν : B →+* L) O (hP _ fun a => by
      show α ν (algebraMap Alg_100 B a) ∈ O
      rw [(α ν).commutes]
      exact o.2 a)
    rw [show (α ν : B →+* L) ∘ algebraMap E B ∘ Sum.elim b w = algebraMap E L ∘ Sum.elim b w from _root_.funext fun a => hα' ν _] at this
    rw [hπ]
    exact this

end ProjectiveVarieties_1
