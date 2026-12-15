import P.BoundedLatticePairsOfMem_M14448
import P.TranscendentalOfDerivationEqOne_M98768
import P.ArchimedeanBoundHolds_M70413
import P.PrimeSpecializationOfUniformizer_M88125
import P.PlaceExtOfRingEq_M70075
import P.PrimeSpecializationOfUniformizer_M58363
noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open Module NumberField KaehlerDifferential SmoothCurve_1
open Scheme (EquivariantDomainMap)
open scoped ENNReal NNReal
open DynamicalSetting_1 IntermediateFieldIndependence_2
namespace valuation_on_intermediate_field
variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K] {d : Derivation E K K} {t : K}
theorem lift (k : NormalLevelSubgroup) (hK : IsFunctionField_1 E K) (d1 : d t = 1) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra E base_field)
    (_ : Algebra K Ω) (_ : Algebra base_field Ω) (_ : Algebra E Ω) (_ : IsScalarTower E K Ω) (_ : IsScalarTower E base_field Ω)
    (_ : IsCurveFunctionField base_field Ω) (X : Frame base_field Ω), IntermediateField.adjoin base_field (Set.range (algebraMap K Ω)) = ⊤ ∧
      X.x ∈ Set.range (algebraMap K Ω) ∧ ∀ a, X.D (algebraMap K Ω a) = algebraMap K Ω (d a) := by
  obtain ⟨Ω, ist_101, ite_101, _, ite_102, fou_104, _, iterate_five_apply, _, iterate_six_apply, mul_le_two_pow, _, _, parameter_product_le_degree_1, X, -, -, hadj, hx, hD, -⟩ :=
    Scheme.intermediate_valuation_of_number_field k.has_100 k.toAri_101 E E K K (RingHom.id K) t d d hK hK (fun _ => rfl) (by simp) d1 d1
  exact ⟨Ω, ist_101, ite_101, fou_104, ite_102, iterate_five_apply, iterate_six_apply, mul_le_two_pow, parameter_product_le_degree_1, X, hadj, ⟨t, hx.symm⟩, hD⟩
theorem exists_local_chart_coefficients (k : NormalLevelSubgroup) (hK : IsFunctionField_1 E K) (d1 : d t = 1) :
    (∀ m, ∃ (n : ℕ) (s : Fin n → K), Dua_100 d m s) ∧ ∀ (g : ℕ) (s : Fin g → K), Dua_100 d 1 s → 2 ≤ g →
      ∀ m ≥ 2, ∃ e : Fin ((2 * m - 1) * (g - 1)) → K, Dua_100 d m e := by
  obtain ⟨Ω, _, _, _, _, _, _, _, _, X, hadj, hx, hD⟩ := lift k hK d1
  have hG := Scheme.archimedean_bound_holds_2 k.toAri_101
  have hR := Scheme.abs_bound_of_valuation k.has_100 k.toAri_101
  have hind := (hG E K hK Ω X d hadj hx hD).2.2
  have hB := Scheme.local_height_condition_holds_5 k.has_100 hG hR E K hK Ω X d hadj hx hD
  refine ⟨fun w => ?_, fun g s hs hg m hm => ?_⟩
  · let S : Submodule E K := ((X.R w 0).restrictScalars E).comap (IsScalarTower.toAlgHom E K Ω).toLinearMap
    have hS : ∀ φ, EquivariantDomainMap d w φ ↔ φ ∈ S := hR E K hK Ω X d hadj hx hD w
    have : FiniteDimensional base_field (X.R w 0) := k.has_100.field_algebra_condition_18 base_field Ω _
    have hfin : FiniteDimensional E S := by
      by_contra hinf
      obtain ⟨e, he⟩ := exists_linearIndependent_of_le_rank (R := E) (M := S) (n := finrank base_field (X.R w 0) + 1)
        ((Cardinal.natCast_lt_aleph0).le.trans (not_lt.1 fun h => hinf (Module.rank_lt_aleph0_iff.1 h)))
      have hi := hind _ _ (he.map' S.subtype S.ker_subtype)
      have wed_100 : LinearIndependent base_field fun i => (⟨algebraMap K Ω (e i), (e i).2⟩ : X.R w 0) :=
        LinearIndependent.of_comp (X.R w 0).subtype hi
      simpa using wed_100.fintype_card_le_finrank
    let b := Module.finBasis E S
    refine ⟨_, S.subtype ∘ b, b.linearIndependent.map' S.subtype S.ker_subtype, fun φ => ?_⟩
    rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top, hS]
  · have h_loc_4613 : {φ | EquivariantDomainMap d 1 φ} = (Submodule.span E (Set.range s) : Set K) := Set.ext hs.2
    have h1 := (hB 1).1
    rw [Nat.cast_one] at h1
    obtain rfl : g = prime_matrix_condition_of_siegel_geometry base_field Ω := by
      rw [← (hB 1).2.1, h1, h_loc_4613, Scheme.polynomial_bound_of_ideal.span_scalar_tower, ← Set.range_comp, finrank_span_eq_card (hind _ s hs.1),
        Fintype.card_fin]
    exact (hB m).2.2 hm hg
end valuation_on_intermediate_field
theorem valuation_on_intermediate_field : global_place_condition := fun k _ _ _ _ _ _ hK _ _ m _ d1 _ _ => (valuation_on_intermediate_field.exists_local_chart_coefficients k hK d1).1 m
end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
