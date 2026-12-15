import P.ValuationLtOneIffMem_M00801

noncomputable section
namespace w_arith.UniformTestBounds.PolynomialValuations_2
open IsLocalRing Polynomial has_bounded_polynomial_representation.V

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem valuation_subring_of_carrier_eq {S : Set L} {U : ValuationSubring L} (h : (U : Set L) = S) : exists_bounded_galois_extension S = U := by
  have e : ∃ U : ValuationSubring L, (U : Set L) = S := ⟨U, h⟩
  rw [exists_bounded_galois_extension, dif_pos e]; exact SetLike.coe_injective (e.choose_spec.trans h.symm)

theorem valuation_decomposition_via_residue (b : PolynomialIdentityWitness L W) : ∃ U : ValuationSubring L, b.ring = U ∧ ∀ x,
    (x ∈ U ↔ x ∈ b.1.V ∧ b.2.1 (b.1.dist_le_of_rare_residue_error x) ≤ 1) ∧
      (U.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.dist_le_of_rare_residue_error x) < 1) := by
  obtain ⟨V, P⟩ := b
  obtain ⟨U, hU⟩ := exists_composite_valuation_subring V.V (residue V.V) (fun a ha => by
      rw [← V.dist_le_of_rare_residue_error_eq_residue, V.valuation_bound_of_cusp_coeffs a.2, valuation_lt_one_iff_mem_1]; exact ⟨a.2, .inr ha⟩) P.1
  have hm : ∀ x, (x ∈ U ↔ x ∈ V.V ∧ P.1 (V.dist_le_of_rare_residue_error x) ≤ 1) := fun x => by
    rw [(hU x).1]
    exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [V.residue_map_eq_residue_of_mem h]⟩,
      fun ⟨h, h'⟩ => ⟨h, by rwa [V.residue_map_eq_residue_of_mem h] at h'⟩⟩
  refine ⟨U, valuation_subring_of_carrier_eq (Set.ext fun x => hm x), fun x => ⟨hm x, ?_⟩⟩
  rw [(hU x).2]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [V.residue_map_eq_residue_of_mem h]⟩,
    fun ⟨h, h'⟩ => ⟨h, by rwa [V.residue_map_eq_residue_of_mem h] at h'⟩⟩

theorem valuation_ring_composition_iff [IsAlgClosed (ResidueField W)] (b : PolynomialIdentityWitness L W) [Mie_100 (ResidueField W) b.1.extended_coordinate_values] :
    UniformSectionFrameBounds W b.ring ∧ ∀ x, ¬ TranslatedFrame K b.ring x ∧ (x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.dist_le_of_rare_residue_error x) ≤ 1) ∧
      (b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.dist_le_of_rare_residue_error x) < 1) := by
  obtain ⟨U, hb, hU⟩ := valuation_decomposition_via_residue b
  rw [hb]
  refine ⟨fun a => ⟨fun h => (b.1.above a).1 ((hU _).1.1 h).1, fun h => ?_⟩,
    fun x => ⟨fun ⟨hx, hm⟩ => ?_, (hU x).1, (hU x).2⟩⟩
  · lift a to W using h
    refine (hU _).1.2 ⟨(b.1.above a).2 a.2, ?_⟩
    rw [b.1.map_algebra_map_eq_algebra_map_residue]; exact valuation_algebra_map_le_one_3 b.2 _
  · obtain ⟨hxV, hxP⟩ := (hU x).1.1 hx
    obtain ⟨a, ha⟩ := residue_surjective (b.2.ev (b.1.dist_le_of_rare_residue_error x))
    have h_subset_92 := (b.1.above a).2 a.2
    have hlt : U.valuation (x - algebraMap K L a) < 1 := by
      refine (hU _).2.2 ⟨sub_mem hxV h_subset_92, ?_⟩
      rw [b.1.red_sub hxV h_subset_92, b.1.map_algebra_map_eq_algebra_map_residue, ha]; exact b.2.from_spec_eval_of_is_affine_open hxP
    exact absurd (hm a) (not_le.2 hlt)

theorem exists_etale_valuation_factorization [IsAlgClosed K] [Mie_100 K L] (Q : PadicComplexValuation K L) : ∃ U : ValuationSubring L, exists_etale_factorization_1 W Q = U ∧ ∀ x,
    (x ∈ U ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) ∧
      (U.valuation x < 1 ↔ Q.1 x ≤ 1 ∧ W.valuation (Q.ev x) < 1) := by
  obtain ⟨φ, hφ⟩ := Q.map_ev
  obtain ⟨U, hU⟩ := exists_composite_valuation_subring Q.1.valuationSubring φ (fun a ha => by
      rw [hφ, Q.ev_eq_zero_iff_valuation_lt_one ((Valuation.mem_valuationSubring_iff _ _).1 a.2)]
      have h1 : 1 < Q.1 (a : L)⁻¹ := not_le.1 fun h => ha ((Valuation.mem_valuationSubring_iff _ _).2 h)
      rw [map_inv₀] at h1
      rcases eq_or_ne (Q.1 a) 0 with h0 | h0
      · rw [h0]; exact zero_lt_one
      · exact (one_lt_inv₀ (zero_lt_iff.2 h0)).1 h1) W.valuation
  have hm : ∀ x, (x ∈ U ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) := fun x => by
    rw [(hU x).1]
    exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [hφ, W.valuation_le_one_iff] at h'⟩,
      fun ⟨h, h'⟩ => ⟨h, by rwa [hφ, W.valuation_le_one_iff]⟩⟩
  refine ⟨U, valuation_subring_of_carrier_eq (Set.ext fun x => hm x), fun x => ⟨hm x, ?_⟩⟩
  rw [(hU x).2]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [hφ] at h'⟩, fun ⟨h, h'⟩ => ⟨h, by rwa [hφ]⟩⟩

theorem composite_valuation_lt_one_iff_1 [IsAlgClosed K] [Mie_100 K L] (Q : PadicComplexValuation K L) : UniformSectionFrameBounds W (exists_etale_factorization_1 W Q) ∧ ∀ x, ¬ TranslatedFrame K (exists_etale_factorization_1 W Q) x ∧
    (x ∈ exists_etale_factorization_1 W Q ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) ∧
    ((exists_etale_factorization_1 W Q).valuation x < 1 ↔ Q.1 x ≤ 1 ∧ W.valuation (Q.ev x) < 1) := by
  obtain ⟨U, hs, hU⟩ := exists_etale_valuation_factorization (W := W) Q
  rw [hs]
  refine ⟨fun a => ?_, fun x => ⟨fun ⟨hx, hm⟩ => ?_, (hU x).1, (hU x).2⟩⟩
  · rw [(hU _).1, Q.eval_eq_quadratic_remainder (f := algebraMap K L a) (a := a) (by simp)]
    exact ⟨fun h => h.2, fun h => ⟨valuation_algebra_map_le_one_3 Q a, h⟩⟩
  · obtain ⟨hxQ, -⟩ := (hU x).1.1 hx
    have hlt : U.valuation (x - algebraMap K L (Q.ev x)) < 1 := by
      refine (hU _).2.2 ⟨(Q.from_spec_eval_of_is_affine_open hxQ).le, ?_⟩
      rw [(Q.ev_eq_zero_iff_valuation_lt_one (Q.from_spec_eval_of_is_affine_open hxQ).le).2 (Q.from_spec_eval_of_is_affine_open hxQ), map_zero]; exact zero_lt_one
    exact absurd (hm _) (not_le.2 hlt)

end w_arith.UniformTestBounds.PolynomialValuations_2
