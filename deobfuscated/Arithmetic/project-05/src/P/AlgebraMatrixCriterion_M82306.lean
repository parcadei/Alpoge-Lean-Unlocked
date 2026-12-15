module
public import P.IntermediateFieldHypothesis_M26425
public import P.SchemeIntegrality_M34960
public import P.IntegralGeometryBound_M27954

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry ProperIntegralSchemeData

attribute [-instance] ProperIntegralSchemeData.witt_vector_char_zero

private lemma exterior_power_const_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (hn : n = 1) (c : R) (u : M) :
    c • exteriorPower.ιMulti R n (fun _ : Fin n => u) =
      exteriorPower.ιMulti R n (fun _ : Fin n => c • u) := by
  subst hn
  apply (exteriorPower.oneEquiv R M).injective
  simp [exteriorPower.oneEquiv_ιMulti]

private lemma exterior_power_const_ne_zero_of_one {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (hn : n = 1) {u : M} (hu : u ≠ 0) :
    exteriorPower.ιMulti R n (fun _ : Fin n => u) ≠ 0 := by
  subst hn
  intro h
  apply hu
  simpa [exteriorPower.oneEquiv_ιMulti] using congrArg (exteriorPower.oneEquiv R M) h

theorem algebra_matrix_criterion : point_relations_of_stalk_value := by
  intro F _ _ P s x hs hx
  have exc_101 : (base_field_element : rational_proper_integral_scheme.K) ≠ 0 := scheme_integrality
  have hD : KaehlerDifferential.D ℚ rational_proper_integral_scheme.K base_field_element ≠ 0 :=
    integral_geometry_bound
  have mem_base_of_mem_dvr_localizations : (base_field_element : rational_proper_integral_scheme.K) - 1 ≠ 0 := by
    intro h
    apply hD
    rw [sub_eq_zero.mp h]
    exact Derivation.map_one_eq_zero _
  have com_102 : ∀ i, (![1, x] : Fin 2 → F) i =
      P.iso ((rational_proper_integral_scheme.X.residue P.pt).hom
        ((![1, s] : Fin 2 → rational_proper_integral_scheme.X.presheaf.stalk P.pt) i)) := by
    intro i
    fin_cases i
    · simp
    · simp [hx]
  have hunit : ∃ i, IsUnit ((![1, s] : Fin 2 → rational_proper_integral_scheme.X.presheaf.stalk P.pt) i) :=
    ⟨0, by simp⟩
  constructor
  · have hc : ∀ i : Fin 2, function_field_coordinates i =
        algebraMap (rational_proper_integral_scheme.X.presheaf.stalk P.pt) rational_proper_integral_scheme.K
          ((![1, s] : Fin 2 → rational_proper_integral_scheme.X.presheaf.stalk P.pt) i) •
            (1 : rational_proper_integral_scheme.K) := by
      intro i
      fin_cases i
      · simp only [function_field_coordinates, Fin.zero_eta, Matrix.cons_val_zero, map_one, one_smul]
        rfl
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
          mul_one]
        rw [hs]
        rfl
    exact ⟨1, ![1, s], one_ne_zero, hc, hunit, com_102⟩
  · have hw : top_differential_form_2 0 ≠ 0 := by
      simp only [top_differential_form_2, Matrix.cons_val_zero]
      exact exterior_power_const_ne_zero_of_one rfl (smul_ne_zero (inv_ne_zero (mul_ne_zero exc_101 mem_base_of_mem_dvr_localizations)) hD)
    refine ⟨top_differential_form_2 0, ![1, s], hw, ?_, hunit, com_102⟩
    intro i
    fin_cases i
    · simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hs]
      simp only [top_differential_form_2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [exterior_power_const_smul (n := rational_proper_integral_scheme.dim) rfl, smul_smul]
      congr 3
      field_simp

end w_arith.V.SchemeSetting_1
