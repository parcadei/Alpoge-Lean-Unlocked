import P.ProjectiveSpecializationBound_M89480
import P.DistLeOfRareResidueError_M95360
import P.ValuationSubringAlgebraMap_M96433

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.ValuationCoordinates
open IntermediateField GT ValuedFieldExtensions_6 Set MvPolynomial

theorem exists_bounded_specializations (exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) : UniformBounds_1.projective_box_power_comparison := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j complex_function_space arithmetic_parameter_bound_3 ge fr τ σ _ _ _ _ h_loc_21430 u i z exists_monic_division_degree_bound un tb
  obtain ⟨bounded_complexity_of_uniform_implication, lattice_span_locus_mono, -, -, -, derivation_residue_set⟩ := dvd_of_frequently_pow_dvd k F arithmetic_parameter_bound_3 τ h_loc_21430 u i exists_monic_division_degree_bound
  let _ : Algebra k h_loc_21430 := ((algebraMap k F).codRestrict h_loc_21430 bounded_complexity_of_uniform_implication.2).toAlgebra
  obtain ⟨L', _, _, _, _, j', fr'⟩ := exists_ring_model_of_product_independence.2 k K complex_function_space (IsLocalRing.ResidueField h_loc_21430)
  obtain ⟨O, hc, hP, hs⟩ := valuation_subring_algebra_map j j' h_loc_21430 (fun _ => rfl) ⟨IsLocalRing.residue h_loc_21430, fun _ => rfl⟩
    (fun a h => (IsLocalRing.residue_eq_zero_iff a).2 ((h_loc_21430.valuation_lt_one_iff a).2 h))
    (exists_ring_model_of_product_independence.1 k F L K j complex_function_space ge fr).2.1 (exists_ring_model_of_product_independence.1 k _ L' K j' complex_function_space ge fr').2.1
  have E : h_loc_21430.valuation.IsEquiv (O.valuation.comap (algebraMap F L)) := Valuation.isEquiv_of_val_le_one (by
    intro x
    rw [h_loc_21430.valuation_le_one_iff, Valuation.comap_apply, O.valuation_le_one_iff, ← hc]
    rfl)
  have le : ∀ a b, h_loc_21430.valuation a ≤ h_loc_21430.valuation b ↔ O.valuation (algebraMap F L a) ≤ O.valuation (algebraMap F L b) := E
  have lt : ∀ a, h_loc_21430.valuation a < 1 ↔ O.valuation (algebraMap F L a) < 1 := fun a => by
    simpa only [map_one] using lt_iff_lt_of_le_iff_le (le 1 a)
  have eigenvalue_valuation_eq_of_integral_left_mul : ∀ p ∈ Algebra.adjoin F (range j), ∃ a, O.valuation p = O.valuation (algebraMap F L a) := fun p hp => by
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (mem_span_image_basis j hp)
    obtain ⟨a, -, e, -⟩ := hs _ c.support c _ (Module.Basis.ofVectorSpace k K).linearIndependent
    exact ⟨a, e⟩
  refine ⟨O, hc, ⟨is_transcendence_basis_tower exists_monic_division_degree_bound.1 (RestrictedValuations.transcendence_under_algebraic_extension fr.1 fr.2 tb), (lt _).1 exists_monic_division_degree_bound.2.1, fun P P0 wed_100 => ?_⟩,
    ⟨(map_ne_zero _).2 un.1, (lt _).1 un.2.1, fun x hx => ?_⟩, fun ι _ a f hf => ?_⟩
  · have w := (derivation_residue_set (IsLocalRing.ResidueField h_loc_21430) (IsLocalRing.residue h_loc_21430) (fun n => IsLocalRing.residue h_loc_21430 ⟨u n.1, lattice_span_locus_mono _⟩)
      IsLocalRing.residue_surjective inferInstance (fun c => ⟨bounded_complexity_of_uniform_implication.2 c, rfl⟩) fun n => ⟨lattice_span_locus_mono _, rfl⟩).2
    obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range P (Sum.map (Subtype.val : {n // n ≠ i} → τ) (id : σ → σ))
      (Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩) (by
        rintro (n | n) m
        · exact ⟨.inl ⟨n, fun e => wed_100 (e ▸ m)⟩, rfl⟩
        · exact ⟨.inr n, rfl⟩)
    have := hP {n // n ≠ i} σ (fun n => ⟨u n.1, lattice_span_locus_mono _⟩) z Q fun h => P0 (by
      rw [algebraicIndependent_iff.1 (is_transcendence_basis_tower w (RestrictedValuations.transcendence_under_algebraic_extension fr'.1 fr'.2 tb)).1 Q h, map_zero])
    rw [aeval_rename, Sum.elim_comp_map]
    exact this
  · obtain ⟨p, hp, q, hq, rfl⟩ := mem_adjoin_iff_div.1 (fr.1.ge (mem_top (x := x)))
    obtain ⟨a, complex_linear_part_basis⟩ := eigenvalue_valuation_eq_of_integral_left_mul p hp
    obtain ⟨b, antilinear_part_eq⟩ := eigenvalue_valuation_eq_of_integral_left_mul q hq
    have e : O.valuation (p / q) = O.valuation (algebraMap F L (a / b)) := by rw [map_div₀, map_div₀, map_div₀, complex_linear_part_basis, antilinear_part_eq]
    rw [e] at hx ⊢
    exact (le _ _).1 (un.2.2 _ ((lt _).2 hx))
  · obtain ⟨a₀, h0, e, m⟩ := hs ι Finset.univ a f hf
    rw [e]
    refine le_antisymm ?_ (Finset.sup_le m)
    rcases h0 with rfl | ⟨l, rfl⟩
    · rw [map_zero, map_zero]; exact zero_le
    · exact valuation_le_sup_1 O (algebraMap F L ∘ a) l

end UniformBounds_1.ValuationCoordinates
