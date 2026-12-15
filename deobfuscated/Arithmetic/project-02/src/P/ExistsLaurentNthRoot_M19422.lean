import P.ExistsRingModelOfGaloisRatFunc_M69287

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

theorem exists_laurent_nth_root {k : Type} [Field k] (n : ℕ) (F : k⸨X⸩) (c : k)
    (hn : (n : k) ≠ 0) (hc : c ≠ 0) (h_loc_11950 : F.order = 0) (hcoeff : F.coeff 0 = c ^ n) :
    ∃ g : k⸨X⸩, g ^ n = F ∧ g.order = 0 ∧ g.coeff 0 = c := by
  have form_nonneg_of_mem : n ≠ 0 := by rintro rfl; simp at hn
  set P := F.powerSeriesPart with h_loc_20177
  have hP : HahnSeries.ofPowerSeries ℤ k P = F := by
    rw [h_loc_20177, LaurentSeries.ofPowerSeries_powerSeriesPart, h_loc_11950]; simp
  have hP0 : PowerSeries.constantCoeff P = c ^ n := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h_loc_20177,
      LaurentSeries.powerSeriesPart_coeff, h_loc_11950]
    simpa using hcoeff
  have := IsAdicComplete.henselianRing (PowerSeries k) (Ideal.span {PowerSeries.X})
  obtain ⟨a, ha, hsub⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X})
    (Polynomial.X ^ n - Polynomial.C P) (monic_X_pow_sub_C P form_nonneg_of_mem) (PowerSeries.C c) (by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
      simp [hP0]) (by
      apply IsUnit.map
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_natCast,
        eval_pow, eval_X, map_mul, map_pow, map_natCast, PowerSeries.constantCoeff_C]
      exact (IsUnit.mk0 _ hn).mul ((IsUnit.mk0 _ hc).pow _))
  have han : a ^ n = P := by
    have := ha; simp only [Polynomial.IsRoot, eval_sub, eval_pow, eval_X, eval_C] at this
    exact sub_eq_zero.mp this
  have ha0 : PowerSeries.constantCoeff a = c := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at hsub
    simpa [sub_eq_zero] using hsub
  refine ⟨HahnSeries.ofPowerSeries ℤ k a, ?_, ?_, ?_⟩
  · rw [← map_pow, han, hP]
  · have h := HahnSeries.order_pow (HahnSeries.ofPowerSeries ℤ k a) n
    rw [← map_pow, han, hP, h_loc_11950, nsmul_eq_mul] at h
    rcases mul_eq_zero.mp h.symm with h1 | h1
    · exact absurd (by exact_mod_cast h1) form_nonneg_of_mem
    · exact h1
  · simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply, ha0] using
      LaurentSeries.coeff_coe_powerSeries a 0

theorem number_field_absolute_value_condition_77 : number_field_place_bound_condition := by
  intro k K K' _ _ _ _ _ _ _ n f w j c hn scaled_root_bound hc h_loc_11950 hcoeff
  obtain ⟨hw, htop, hrank⟩ := scaled_root_bound
  have form_nonneg_of_mem : n ≠ 0 := by rintro rfl; simp at hn
  have : FiniteDimensional K K' := Module.finite_of_finrank_pos (by omega)
  have hint : IsIntegral K w := IsIntegral.of_finite K w
  have stable_subspace_of_commuting_span : minpoly K w = X ^ n - C f :=
    (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (monic_X_pow_sub_C f form_nonneg_of_mem)
      (minpoly.dvd K w (by simp [hw])) (by
        rw [natDegree_X_pow_sub_C, ← IntermediateField.adjoin.finrank hint, htop,
          IntermediateField.finrank_top', hrank])).symm
  obtain ⟨g, hg, h_loc_20591, mem_bot_of_is_algebraic⟩ := exists_laurent_nth_root n (j f) c hn hc h_loc_11950 hcoeff
  let e : AdjoinRoot (minpoly K w) ≃ₐ[K] K' :=
    (IntermediateField.adjoinRootEquivAdjoin K hint).trans
      ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)
  have he : e (AdjoinRoot.root _) = w := by
    simp [e, IntermediateField.adjoinRootEquivAdjoin_apply_root]
  have hr : (minpoly K w).eval₂ (j : K →+* k⸨X⸩) g = 0 := by
    rw [stable_subspace_of_commuting_span]; simp [hg]
  let φ : K' →+* k⸨X⸩ := (AdjoinRoot.lift (j : K →+* k⸨X⸩) g hr).comp e.symm.toRingHom
  have h_loc_7227 : ∀ y, φ (algebraMap K K' y) = j y := by
    intro y
    simp [φ, AdjoinRoot.algebraMap_eq]
  have hφw : φ w = g := by
    rw [← he]; simp [φ]
  refine ⟨{ φ with commutes' := fun a => ?_ }, h_loc_7227, ?_, ?_⟩
  · change φ (algebraMap k K' a) = _
    rw [IsScalarTower.algebraMap_apply k K K', h_loc_7227, j.commutes]
  · change (φ w).order = 0; rw [hφw, h_loc_20591]
  · change (φ w).coeff 0 = c; rw [hφw, mem_bot_of_is_algebraic]

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
