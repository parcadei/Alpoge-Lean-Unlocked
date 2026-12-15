import P.MemValuationSubringIffOrderNonneg_M36664
import P.ExistsAnalyticInverseAdd_M59825

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field
open Genus_1 Genus_1.OppositeUnipotentFactorization

theorem ResidueFieldSpecialization.specialization_or_swap_of_order_one {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}
    (D : ResidueFieldSpecialization F K g) {j : K →ₐ[F] F⸨X⸩} (ht : ∃ t, (j t).order = 1) : D.residue_specialization_compatible j ∨ D.swap.residue_specialization_compatible j := by
  have hi := order_inv_eq_neg_order j D.φ.1
  have h0 : D.φ.1 ≠ 0 := fun h => by simpa [h] using D.valuation_generator_eq_one
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ho | ho | ho := lt_trichotomy (j D.φ.1).order 0
  · refine ⟨ht, (show 0 ≤ (j D.φ.1⁻¹).order by omega), ?_⟩
    change (j D.φ.1⁻¹).coeff 0 ∈ D.O
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega)]
    exact zero_mem _
  · have ho' : 0 ≤ (j D.φ.1⁻¹).order := by omega
    have e := map_mul (constant_coeff_hom j) ⟨_, mem_valuation_subring_iff_order_nonneg.2 ho'⟩ ⟨_, mem_valuation_subring_iff_order_nonneg.2 ho.ge⟩
    rw [show (⟨_, mem_valuation_subring_iff_order_nonneg.2 ho'⟩ * ⟨_,      mem_valuation_subring_iff_order_nonneg.2 ho.ge⟩ : valuation_subring_of_subalgebra j) = 1 from
      Subtype.ext (inv_mul_cancel₀ h0), map_one, residue_eq_constant_coeff, residue_eq_constant_coeff] at e
    refine ⟨ht, ho', ((D.mem _).1).2 ?_⟩
    change D.w ((j D.φ.1⁻¹).coeff 0) ≤ 1
    rw [eq_inv_of_mul_eq_one_left e.symm, map_inv₀]
    exact inv_le_one_of_one_le₀ (not_le.1 fun hw => h ⟨ht, ho.ge, ((D.mem _).1).2 hw⟩).le
  · exact (h ⟨ht, ho.le, by rw [HahnSeries.coeff_eq_zero_of_lt_order ho]; exact zero_mem _⟩).elim

theorem dedekind_number_field_criterion_4 : dedekind_global_reduction := by
  intro c card_mul_error_le pointwise_stabilizer_1 model F K _ _ _ _ g j hg hK ht
  obtain ⟨h1, h2, -⟩ := card_mul_error_le F K g j hK ht
  obtain ⟨C, hC, -, e⟩ := (c.specializes_to_endomorphism_polynomial.polynomial_linear_independence F g _).1 h1.1 h1.2
  refine ⟨h1, ⟨C, hC, pointwise_stabilizer_1 F g C hC (e ▸ h2), e⟩, fun w ⟨V, κ, L, _, _, _, ρ, φ, hV, ho, hc, hL, hφ⟩ => ?_⟩
  let O : Subring F :=
    { carrier := {a | w a ≤ 1}
      mul_mem' := fun ha hb => (map_mul w _ _).trans_le ((mul_le_of_le_one_left (apply_nonneg _ _) ha).trans hb)
      one_mem' := (map_one w).le
      add_mem' := fun ha hb => (w.add_le _ _).trans (max_le ha hb)
      zero_mem' := (map_zero w).trans_le zero_le_one
      neg_mem' := fun ha => (map_neg_eq_map w _).trans_le ha }
  let D : ResidueFieldSpecialization F K g := ⟨w, O, V, κ, L, ρ, φ, fun a => ⟨Iff.rfl, hV a⟩, ho, hc, ⟨hK, hL⟩, hφ⟩
  obtain h | h := D.specialization_or_swap_of_order_one ht <;> obtain ⟨C, μ, Φ, H⟩ := model F K g _ j hg h <;>
    exact ⟨O, C, μ, Φ, fun _ => Iff.rfl, H⟩

end w_arith.PolynomialLinearAlgebra_1.Field
