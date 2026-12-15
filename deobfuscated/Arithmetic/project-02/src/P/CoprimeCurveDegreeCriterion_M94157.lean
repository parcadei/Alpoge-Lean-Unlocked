import P.CommuteOrBoundedCommonMultiple_M03498
import P.NumberFieldCoordinateConditions_M92955

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace valuation_of_mv_polynomial

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

theorem coprime_curve_degree_criterion (hl : field_extension_parameter_condition) : Nonempty (Place_1 Ω F) := by
  obtain ⟨x, hx, -⟩ := (inferInstance : IsCurveFunctionField Ω F).group_scheme_of_fiber_conditions
  have hm : four_term_relation Ω [x] := by
    intro u hu c e
    simp only [List.mem_singleton] at hu
    subst hu
    exact hx (e ▸ isAlgebraic_algebraMap c)
  have hd := ((hl Ω F).2.2 x hm).2
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : exists_monic_division_degree_bound Ω ({1, x} : Finset F) = 0 := Finsupp.ext fun P => (IsEmpty.false P).elim
  rw [h0] at hd
  simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels] at hd

theorem exists_theta_translate (hb : Base) (hl : field_extension_parameter_condition) (E : CartierDivisor Ω F)
    (hE : 2 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) ≤ E.finrank_adjoin_le_card_of_galois_labels) :
    ∃ S₀ : Finset F, polynomial_family_relation S₀ ∧ Submodule.span Ω (S₀ : Set F) = galois_double_theta_translate Ω E ∧
      exists_monic_division_degree_bound Ω S₀ = E := by
  have := hb.1.field_algebra_condition_18 Ω F E
  have hiff := hb.1.algebraic_extension_condition_1 Ω F
  obtain ⟨P₀⟩ := coprime_curve_degree_criterion (Ω := Ω) (F := F) hl
  set b := Module.finBasis Ω (galois_double_theta_translate Ω E)
  set S₀ : Finset F := Finset.univ.image fun i => ((b i : galois_double_theta_translate Ω E) : F) with h_loc_5334
  have hmem : ∀ s ∈ S₀, s ∈ galois_double_theta_translate Ω E := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    exact (b i).2
  have hlo_136 : Submodule.span Ω (S₀ : Set F) = galois_double_theta_translate Ω E := by
    apply le_antisymm (Submodule.span_le.2 hmem)
    intro f hf
    have h1 : (⟨f, hf⟩ : galois_double_theta_translate Ω E) ∈ Submodule.span Ω (Set.range b) := by
      rw [b.span_eq]; trivial
    have h2 := Submodule.mem_map_of_mem (f := (galois_double_theta_translate Ω E).subtype) h1
    rw [← Submodule.span_image] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hrank := (hb.1.finsupp_condition Ω F E P₀ hE)
  have hnz : polynomial_family_relation S₀ := by
    have hpos : 0 < Module.finrank Ω (galois_double_theta_translate Ω E) := by omega
    let i : Fin (Module.finrank Ω (galois_double_theta_translate Ω E)) := ⟨0, hpos⟩
    refine ⟨(b i : F), Finset.mem_image_of_mem _ (Finset.mem_univ i), fun h => b.ne_zero i ?_⟩
    exact Subtype.ext h
  refine ⟨S₀, hnz, hlo_136, ?_⟩
  obtain ⟨h_le_2234, -, hei_109⟩ := (hl Ω F).1 S₀ hnz
  ext P
  apply le_antisymm
  · obtain ⟨s, hs, hs0, h_loc_11950⟩ := (hei_109 P).2
    rcases (hiff E s).1 (hmem s hs) P with h | h
    · exact absurd h hs0
    · omega
  · by_contra hlt
    rw [not_le] at hlt
    have hsub : ∀ s ∈ S₀, s ∈ galois_double_theta_translate Ω (E - Finsupp.single P 1) := by
      intro s hs
      refine (hiff _ s).2 fun P' => ?_
      rcases eq_or_ne P' P with rfl | eva_108
      · rcases (hiff _ s).1 (h_le_2234 s hs) P' with h | h
        · exact Or.inl h
        · right
          simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same]
          omega
      · rcases (hiff E s).1 (hmem s hs) P' with h | h
        · exact Or.inl h
        · right
          simpa [Finsupp.single_apply, eva_108.symm] using h
    have := hb.1.field_algebra_condition_18 Ω F (E - Finsupp.single P 1)
    have hle : galois_double_theta_translate Ω E ≤ galois_double_theta_translate Ω (E - Finsupp.single P 1) := hlo_136 ▸ Submodule.span_le.2 hsub
    have h1 := Submodule.finrank_mono hle
    have h2 := hb.1.finsupp_condition Ω F E P hE
    omega

end valuation_of_mv_polynomial

theorem valuation_of_mv_polynomial : valued_intermediate_field_finiteness := by
  intro hb hl Ω F _ _ _ _ J _ S hS
  obtain ⟨P⟩ := valuation_of_mv_polynomial.coprime_curve_degree_criterion (Ω := Ω) (F := F) hl
  have hsum : 0 ≤ ∑ j, (exists_monic_division_degree_bound Ω (S j)).finrank_adjoin_le_card_of_galois_labels := Finset.sum_nonneg fun j _ => (hS j).2.le
  have hE : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.single P (2 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) + ∑ j, (exists_monic_division_degree_bound Ω (S j)).finrank_adjoin_le_card_of_galois_labels) :
      CartierDivisor Ω F) = 2 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) + ∑ j, (exists_monic_division_degree_bound Ω (S j)).finrank_adjoin_le_card_of_galois_labels := weight_single_1 _ _
  obtain ⟨S₀, hnz, hlo_136, h_loc_17015⟩ := valuation_of_mv_polynomial.exists_theta_translate hb hl _ (by rw [hE]; omega)
  refine ⟨S₀, fun j => ⟨hnz, (hS j).1, by rw [h_loc_17015, hlo_136], (hS j).2, ?_⟩⟩
  rw [h_loc_17015, hE]
  have := Finset.single_le_sum (f := fun j => (exists_monic_division_degree_bound Ω (S j)).finrank_adjoin_le_card_of_galois_labels)
    (fun j _ => (hS j).2.le) (Finset.mem_univ j)
  omega

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
