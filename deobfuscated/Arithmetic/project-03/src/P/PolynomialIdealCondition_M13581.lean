module
public import P.DedekindExtensionCondition_M77853

noncomputable section

namespace w_arith.AbelianHeights_1.Neron_1.exists_smooth_local_coordinates

open IsLocalRing

public theorem polynomial_ideal_condition_4 : dedekind_arithmetic_hypothesis_7 := by
  intro V O _ _ _ _ _ _ h
  refine ⟨fun y => ?_⟩
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨q, tan_101, tangent_size_one_of_height_axioms⟩ := h x
  have exi_115 : ∀ p : Polynomial V, Polynomial.aeval (residue O x) (p.map (algebraMap V (ResidueField V))) =
      residue O (Polynomial.aeval x p) := fun p => by
    rw [Polynomial.aeval_map_algebraMap]
    exact Polynomial.aeval_algebraMap_apply (B := ResidueField O) x p
  have scaled_root_bound : Polynomial.aeval (residue O x) (q.map (algebraMap V (ResidueField V))) = 0 := by
    rw [exi_115, IsLocalRing.residue_eq_zero_iff]; exact tan_101
  have has_deriv_at_radial_eval : Polynomial.aeval (residue O x)
      (Polynomial.derivative (q.map (algebraMap V (ResidueField V)))) ≠ 0 := by
    rw [Polynomial.derivative_map, exi_115, IsLocalRing.residue_ne_zero_iff_isUnit]; exact tangent_size_one_of_height_axioms
  have eva_108 : q.map (algebraMap V (ResidueField V)) ≠ 0 := by
    intro h0; rw [h0, Polynomial.derivative_zero, map_zero] at has_deriv_at_radial_eval; exact has_deriv_at_radial_eval rfl
  have hint : IsIntegral (ResidueField V) (residue O x) :=
    IsAlgebraic.isIntegral (⟨_, eva_108, scaled_root_bound⟩ : IsAlgebraic (ResidueField V) (residue O x))
  obtain ⟨r, hr⟩ := minpoly.dvd (ResidueField V) (residue O x) scaled_root_bound
  refine (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 fun h0 => has_deriv_at_radial_eval ?_
  rw [hr, Polynomial.derivative_mul, h0, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]

end w_arith.AbelianHeights_1.Neron_1.exists_smooth_local_coordinates
