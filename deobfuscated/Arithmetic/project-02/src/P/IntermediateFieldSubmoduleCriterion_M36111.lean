module
public import P.MapMemSpanRange_M42101
public import P.FiniteDerivationApply_M91697
public import P.ExistsPolynomialOnPrincipalOpen_M90439

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open intermediate_number_field_condition_3 intermediate_field_criterion_3

theorem intermediate_field_submodule_criterion : intermediate_field_criterion_3 := by
  intro hCK h_loc_6248 h_loc_9999 k _ _ r ι ρ hρ ω G hSp h_le_1259 hΛ E K _ _ _ _ _ _ _ o ξ h hξ F hF hd
  haveI : IsAlgClosed E := IsAlgClosure.isAlgClosed k
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨⟨m, e, he⟩, C, hN, h_le_3171⟩ := hCK k r ι ρ hρ ω hSp h_le_1259 E K o ξ h hξ
  have hN' : ∀ D : Derivation E K K, derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0 := hN
  have lie_bracket_eq_zero_of_ne : ∀ t, (∃ D, derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) D ∧ derivation_coordinates_1 ω o ξ D = t) ↔
      t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := he
  obtain ⟨p, lam, homogeneous_pred⟩ := positive_degree_specialization (K := K) e
  have h_lt_1248 : ∀ t : Fin ω.g → K, (∀ i, ∑ a, lam i a • t a = 0) →
      ∃ D, derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) D ∧ derivation_coordinates_1 ω o ξ D = t :=
    fun t ht => (lie_bracket_eq_zero_of_ne t).2 ((homogeneous_pred t).1 ht)
  by_cases szp_100 : ∀ D' : Derivation E C C, D' = 0
  · have h_loc_5765 : ∀ D : Derivation E K K, derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) D := fun D => (hN' D).2 fun f hf => by
      obtain ⟨c, hc⟩ := exists_scalar_preimage (C := C)
        (IntegralExtensions_2.is_algebraic_of_derivations_zero (K := C) (x := ⟨f, hf⟩) fun D' => by rw [szp_100 D']; rfl)
      have hfc : f = algebraMap E K c := by
        rw [IsScalarTower.algebraMap_apply E C K, hc]
        rfl
      rw [hfc, D.map_algebraMap]
    refine ⟨m, e, fun t => ?_⟩
    rw [← lie_bracket_eq_zero_of_ne t]
    exact ⟨fun ⟨D, _, hD⟩ => ⟨D, h_loc_5765 D, hD⟩, fun ⟨D, _, hD⟩ => ⟨D, trivial, hD⟩⟩
  · push_neg at szp_100
    obtain ⟨D', hD'⟩ := szp_100
    have hmax : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
      intro f hf
      refine ⟨⟨f, h_le_3171 f fun D hD => ?_⟩, rfl⟩
      obtain ⟨v, wed_100⟩ := IntegralExtensions_2.specialization_comparison (C := C) D fun c => (hN' D).1 hD _ c.2
      rw [← wed_100]
      exact hf v
    have h_loc_15940 : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value_1 a o ξ v = 0 := by
      intro v i
      have h_le_8635 : derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) (v.restrictScalars E) :=
        (hN' _).2 fun f hf => v.map_algebraMap ⟨f, hf⟩
      exact (homogeneous_pred _).2 ((lie_bracket_eq_zero_of_ne _).1 ⟨_, h_le_8635, rfl⟩) i
    obtain ⟨n, o', y, hn, hy, hrel⟩ := h_loc_6248 k r ι ρ hρ ω G h_le_1259 E C K o ξ h hξ hmax p lam h_loc_15940
    obtain ⟨F', hF', hd'⟩ := adjoin_finite_family_criterion ξ hξ y F hF hd
    refine (h_loc_9999 k r ι ρ hρ ω hΛ E C o' y hy p lam ⟨D', hD'⟩
      (fun _ hw => derivation_eq_zero_of_vanish (w' := fun D i => ∑ a, lam i a • ω.value_1 a o' y D) hN' h_lt_1248 hn hrel hSp h hξ hw)
      (fun _ hs => derivation_eq_zero_of_coordinates (w' := fun D i => ∑ a, lam i a • ω.value_1 a o' y D) hN' h_lt_1248 hn hrel hSp
        h_le_1259 h hξ hs) F' hF' hd').elim

end Corollaries_1.LogCotangent_1
