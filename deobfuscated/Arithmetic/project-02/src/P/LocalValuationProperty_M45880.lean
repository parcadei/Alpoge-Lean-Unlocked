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
namespace local_valuation_property_2
variable {E K L K' : Type} [Field E] [Field K] [Field L] [Field K'] [Algebra E K] [Algebra E L]
  [Algebra K K'] [Algebra L K'] [Algebra E K'] [IsScalarTower E K K'] [IsScalarTower E L K']
theorem exists_projective_cover_equiv [Algebra.IsPushout E K L K'] (τ : L →+* ℂ) :
    ∃ e : ProjectiveCoordinateCover K' τ ≃ ProjectiveCoordinateCover K (τ.comp (algebraMap E L)), ∀ χ, (e χ).1 = χ.1.comp (algebraMap K K') := by
  let _ : Algebra E ℂ := (τ.comp (algebraMap E L)).toAlgebra
  have hc : ∀ χ : ProjectiveCoordinateCover K' τ, ∀ a, χ.1 (algebraMap E K' a) = algebraMap E ℂ a := fun χ a => by
    rw [IsScalarTower.algebraMap_apply E L K']
    exact RingHom.congr_fun χ.2 _
  refine ⟨Equiv.ofBijective (fun χ => ⟨χ.1.comp (algebraMap K K'), RingHom.ext fun a => ?_⟩)
    ⟨fun χ χ' h => ?_, fun ψ => ?_⟩, fun χ => rfl⟩
  · rw [RingHom.comp_apply, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
    exact hc χ a
  · have h1 : ({ χ.1 with commutes' := hc χ } : K' →ₐ[E] ℂ) = { χ'.1 with commutes' := hc χ' } :=
      Algebra.IsPushout.algHom_ext (R := E) (S := K) (R' := L) K'
        (AlgHom.ext fun a => (RingHom.congr_fun χ.2 a).trans (RingHom.congr_fun χ'.2 a).symm)
        (AlgHom.ext fun a => RingHom.congr_fun (congrArg Subtype.val h) a)
    exact Subtype.ext (RingHom.ext fun a => AlgHom.congr_fun h1 a)
  · let f : K →ₐ[E] ℂ := { ψ.1 with commutes' := fun a => RingHom.congr_fun ψ.2 a }
    let g : L →ₐ[E] ℂ := { τ with commutes' := fun a => rfl }
    exact ⟨⟨(Algebra.pushoutDesc K' f g fun x y => mul_comm _ _).toRingHom,
      RingHom.ext (Algebra.pushoutDesc_right K' f g fun x y => mul_comm _ _)⟩,
      Subtype.ext (RingHom.ext (Algebra.pushoutDesc_left K' f g fun x y => mul_comm _ _))⟩
end local_valuation_property_2
theorem local_valuation_property_2 : valuation_height_condition := by
  intro k E K _ _ _ _ hK d t m ht d1 hd hm L K' _ _ _ _ _ _ _ _ _ d' ha hd' hD'
  have : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  obtain ⟨h_loc_12400, hK', trace_bound_of_entry_bounds⟩ := k.algebra_condition E K L K' hK inferInstance ha
  have h_loc_24591 : ∀ a, algebraMap K K' (algebraMap E K a) = algebraMap L K' (algebraMap E L a) := fun a => by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  refine ⟨⟨hK', (trace_bound_of_entry_bounds t ht).1⟩, fun O φ h W hW => ?_, fun n s => ⟨fun hs => ?_, fun τ => ?_⟩⟩
  · obtain ⟨c, hc, u, rfl⟩ := h (W.comap (algebraMap K K')) fun a => by
      rw [ValuationSubring.mem_comap, h_loc_24591, hW, ValuationSubring.mem_comap]
    exact ⟨_, hc, algebraMap K K' u, by rw [map_mul, map_pow, map_div₀, hd']⟩
  · obtain ⟨Ω, _, _, _, _, _, _, _, _, _, _, _, _, _, X, -, hi, hadj, hx, h_loc_8654, h_le_6526⟩ :=
      Scheme.intermediate_valuation_of_number_field k.has_100 k.toAri_101 E L K K' (algebraMap K K') t d d' hK hK' h_loc_24591 ha d1 (by rw [hd', d1, map_one])
    have hx0 : X.x ∈ Set.range (algebraMap K Ω) := ⟨t, hx.symm⟩
    have hadj1 : IntermediateField.adjoin base_field (Set.range (algebraMap K' Ω)) = ⊤ := by
      rw [eq_top_iff, ← hadj]
      apply IntermediateField.adjoin.mono
      rintro _ ⟨b, rfl⟩
      exact ⟨_, hi b⟩
    have hx1 : X.x ∈ Set.range (algebraMap K' Ω) := ⟨_, by rw [hi, hx]⟩
    have hG := Scheme.archimedean_bound_holds_2 k.toAri_101
    have hR := Scheme.abs_bound_of_valuation k.has_100 k.toAri_101
    have hcomp : algebraMap K Ω ∘ s = algebraMap K' Ω ∘ fun j => algebraMap K K' (s j) := funext fun j => (hi _).symm
    have hli : LinearIndependent L fun j => algebraMap K K' (s j) := by
      have h := ((hG E K hK Ω X d hadj hx0 h_loc_8654).2.2 n s hs.1).restrict_scalars' L
      rw [hcomp] at h
      exact LinearIndependent.of_comp (IsScalarTower.toAlgHom L K' Ω).toLinearMap h
    have h_loc_4613 : {φ | EquivariantDomainMap d m φ} = (Submodule.span E (Set.range s) : Set K) := Set.ext hs.2
    refine ⟨hli, fun φ => ?_⟩
    rw [hR L K' hK' Ω X d' hadj1 hx1 h_le_6526 m φ, (Scheme.local_height_condition_holds_5 k.has_100 hG hR E K hK Ω X d hadj hx0 h_loc_8654 m).1, h_loc_4613,
      Scheme.polynomial_bound_of_ideal.span_scalar_tower, ← Set.range_comp, hcomp]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra h'
      have h2 := (hG L K' hK' Ω X d' hadj1 hx1 h_le_6526).2.2 _ _ (linearIndependent_finCons.2 ⟨hli, h'⟩)
      rw [Fin.comp_cons] at h2
      exact (linearIndependent_finCons.1 h2).2 h
    · rw [Set.range_comp, ← Scheme.polynomial_bound_of_ideal.span_scalar_tower (E := L)]
      exact Submodule.subset_span ⟨φ, h, rfl⟩
  · obtain ⟨e, he⟩ := local_valuation_property_2.exists_projective_cover_equiv (E := E) (K := K) (K' := K') τ
    funext c
    refine MeasureTheory.lintegral_congr fun T => ?_
    rw [← (e.subtypeEquiv (p := fun χ => χ.1 (algebraMap K K' t) = T) (q := fun ψ => ψ.1 t = T)
      fun χ => by rw [he, RingHom.comp_apply]).tsum_eq]
    refine tsum_congr fun χ => ?_
    simp only [Equiv.subtypeEquiv_apply, he, RingHom.comp_apply]
end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
