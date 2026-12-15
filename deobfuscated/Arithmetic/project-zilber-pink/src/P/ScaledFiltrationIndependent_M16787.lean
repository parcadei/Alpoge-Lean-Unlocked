import P.FieldRangeLeOfRatiosGenerate_M97992

set_option autoImplicit false
namespace PolynomialMethods.M
open finite_scale_index
variable {F : ℕ → ℕ} (g : GradedFractionGenerators F) {D : IsHypersurfacePresentation} {R : ℕ} (s : HeightGrowthBounds D R)
include g s
theorem scaled_filtration_independent (i j) : is_dependent_over_set (F R) (scaled_mul_mem_filtration D.L ℂ i j) := by
  have := g.exi_103 s.1
  have r : (D.n : ℤ) ≤ R := Int.ofNat_le.2 s.2.1.1
  have a : ∀ (f : Fin D.n → ℤ) (b : ℤ), 0 ≤ b → (∀ x, |f x| ≤ b) → |∑ x, f x| ≤ R * b := fun f b p h =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun x _ => h x).trans (by
      rw [Finset.card_fin, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right r p))
  refine AckermannBounds_1.exists_int_eq_coordinate ((a _ _ (by positivity) fun x => a _ (R * R) (by positivity) fun y => (abs_mul _ _).trans_le
    (mul_le_mul (s.2.1.2 ..) (s.2.1.2 ..) (abs_nonneg _) (by positivity))).trans ?_) (by omega)
  exact_mod_cast (show R * (R * (R * R)) = R ^ 4 by ring).trans_le (g.pow R)
theorem nat_abs_det_le_1 : (scaled_mul_mem_filtration D.L ℤ).det.natAbs ≤ F (F R) := by
  have := g.exi_103 s.1
  have := s.2.1.1
  have := ((PolynomialMethods.K.box_parametrization_principle.arithmetic_valuation_condition_holds _ _ (g.analytic_at_det_of_entries (scaled_filtration_independent g s) (by rw [Fintype.card_fin]; omega))).2.2.2.2.2.2 ((scaled_mul_mem_filtration D.L ℤ).det : ℤ)
    (((Int.castRingHom ℂ).map_det (scaled_mul_mem_filtration D.L ℤ)).symm.trans (Rat.cast_intCast _).symm)).2
  rwa [Rat.num_intCast, ← Int.natCast_natAbs, Nat.cast_le] at this
end PolynomialMethods.M
