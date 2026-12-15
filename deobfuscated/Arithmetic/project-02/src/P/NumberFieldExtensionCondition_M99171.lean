import P.EffectiveFormBoundMono_M90605
import P.BasicCondition_M46707
import P.NumberFieldPolynomialCriterion_M94796

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries_1.LogCotangent_1
  w_arith.V.EffectiveForm_1

open ArithmeticGeometry_3 in
theorem number_field_extension_condition_85 : frame_bound_condition := by
  intro uniform_basis_bound presentation geometric_polynomial_criterion G G' blo_104 resize approx g K _ θ A r c hc n σ e hn h_le_7544 h_ne_zero_788 F _ h P z hz eva_108 V
  obtain ⟨m, ρ, ω, G₁, f, L, _, _, o, ζ, hρ, span, closed, hΛ, hlo_122, h_loc_23921, hgen, hf⟩ :=
    exists_homogeneous_chart_system uniform_basis_bound presentation geometric_polynomial_criterion resize hc
  letI : Algebra K F := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic_1 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_mem_195 := (hf P _).2 hz
  have h_loc_8439 : z ≠ 0 := fun h0 => h_mem_195.local_factor_congruence (funext fun l => by simp [h0])
  have hzρ : ∀ i, aeval z (ρ i) = 0 := fun i => by
    have h1 := h_mem_195.polynomial_window_estimate hρ i
    rw [show (fun l => (z l : Algebraic_1)) = algebraMap F Algebraic_1 ∘ z from rfl, aeval_algebraMap_apply] at h1
    exact (algebraMap F Algebraic_1).injective (h1.trans (map_zero _).symm)
  have hg := lem_100 blo_104 g
  have hA := approx (G g) K θ r (Fin m) ρ hρ ω G₁ span closed hΛ hlo_122 (polynomial_size_mono hg h_loc_23921) L o ζ hgen
    (Fin n) σ e h_le_7544 (by rw [Fintype.card_fin]; omega) (fun i => sized_mono hg (h_ne_zero_788 i)) F z h_loc_8439 hzρ eva_108 V
  refine hA.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right ?_ (logHeight_nonneg z))
    (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _)))
    (mul_le_mul_of_nonneg_right ?_ (by linarith [w_arith.V.ValuationIntegralityCriterion.log_abs_number_field_discr_nonneg_1 F])))
  · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hg 1)
  · exact_mod_cast double_apply_le_theta_bound blo_104 g
  · exact_mod_cast nested_growth_le blo_104 g _

end AbelianSetting_1
