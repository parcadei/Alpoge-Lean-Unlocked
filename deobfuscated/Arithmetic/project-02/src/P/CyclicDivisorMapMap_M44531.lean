import P.ModelLiftingPrinciples_M30599

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance.FieldAlgebra_2
open Genus_1
open HahnSeries (single)

theorem cyclic_divisor_map_map {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g n : ℕ} (M : CyclicInvariantDivisor R g n)
    (ρ : R →+* R') (ρ' : R' →+* R'') : (M.map ρ).map ρ' = M.map (ρ'.comp ρ) := by
  rfl

theorem exists_gap_basis_decomposition (finite_condition_of_radial_contraction : ArithmeticProductHypotheses) (finite_valuation_data : ResidueMetricCompatibility)
    {R ι : Type} [CommRing R] {g n : ℕ} (M : CyclicInvariantDivisor R g n) (C' : ι → FixedPairDecomposition R g) (hg : 0 < g)
    (h_loc_18716 : IsUnit (small g : R)) (hM : M.theta_value_entry_nonvanishing) (exists_bounded_automorphy_factor_1 : M.toFixedPairDecomposition.pair_decomposition_compatibility C') :
    ∃ p : ι → Fin n → ℕ → R, M.pair_decomposition_compatibility fun a => ⟨C' a, p a⟩ := by
  have hS := finite_condition_of_radial_contraction.cells.specializes_to_endomorphism_polynomial
  have key : ∀ a, ∃ (b : Fin (2 * g) → R) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), M.toFixedPairDecomposition.pair_decomposition_compatible_1 (C' a).card_mul_error_le b (C' a) ∧
      M.toFixedPairDecomposition.OrderedFamilyIso (C' a) 1 Φ ∧ Φ (M.fif_100 b) = single (-(2 * g : ℕ) : ℤ) 1 := by
    intro a
    obtain ⟨b, hb⟩ := exists_bounded_automorphy_factor_1.1 a
    obtain ⟨Φ, hΦ, hlo_115⟩ := hb.1.2.2.2
    exact ⟨b, Φ, hb, hΦ, hlo_115⟩
  choose b Φ hme_100 hiso hlo_115 using key
  have grading_compatibility_of_conjugation : ∀ a (i : Fin n), ∃ q : ℕ → R, DifferentialGenericPoint (C' a) q ∧ ∀ j, M.val i j = value_1 q (Φ a (M.f j)) := by
    intro a i
    obtain ⟨q, hq, -⟩ := ((finite_valuation_data R g M.toFixedPairDecomposition hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 (C' a) 1 (Φ a)
      (hme_100 a).1.2.1 (hiso a) |>.1
    exact ⟨q, hq⟩
  choose q hq hqv using grading_compatibility_of_conjugation
  refine ⟨q, fun a => ⟨b a, hme_100 a, ⟨(hme_100 a).1.2.1, fun i => hq a i⟩, Φ a, ⟨hiso a, fun i j => hqv a i j⟩, hlo_115 a⟩,
    fun L _ ρ S b' D hD => ?_⟩
  obtain ⟨a, h_loc_21159⟩ := exists_bounded_automorphy_factor_1.2 L ρ S b' D.toFixedPairDecomposition hD.1
  refine ⟨a, ?_⟩
  have hva : (C' a).theta_value_entry_nonvanishing := (hme_100 a).1.2.1
  have hML := (hS.core_identity_2 R g M.toFixedPairDecomposition hM.1).2.2.2.2.2.1 L ρ
  have intermediate_field_matrix_2 := (hS.core_identity_2 R g (C' a) hva).2.2.2.2.2.1 L ρ
  obtain ⟨Φ', h_analytic_55, hcomm⟩ := (((hS.submodule_eq_2 R).2 1).2 (Φ a) (hiso a).1).2.2.1 L ρ
  have h_loc_19058 : (M.toFixedPairDecomposition.map ρ).OrderedFamilyIso ((C' a).map ρ) (Units.map (ρ : R →* L) 1) Φ' :=
    hML.2.2.2.2 (C' a) 1 (Φ a) Φ' hva (hiso a) h_analytic_55 hcomm
  rw [map_one] at h_loc_19058
  obtain ⟨Φ₁, hΦ₁, -⟩ := hD.2.2
  have h_loc_3776 : (small g : L) ≠ 0 := by
    have := (h_loc_18716.map ρ).ne_zero
    simpa using this
  have h_loc_1929 : Φ₁ = Φ' := by
    have h1 : (M.toFixedPairDecomposition.map ρ).OrderedFamilyIso ((C' a).map ρ) 1 Φ₁ := by
      rw [← h_loc_21159]
      exact hΦ₁.1
    exact (finite_condition_of_radial_contraction.cells.finite_integer_condition_3 L g (M.toFixedPairDecomposition.map ρ) 1 hML.1).1 _ _ _ hg h_loc_3776 h1 h_loc_19058
  have com_102 : ∀ i, D.val i = ρ ∘ q a i := by
    intro i
    have hP := (finite_valuation_data R g M.toFixedPairDecomposition hM.1).2 (M.val i) (hM.2 i)
    have hPL := (finite_valuation_data L g (M.toFixedPairDecomposition.map ρ) hML.1).2 (ρ ∘ M.val i) (hP.2.2.2.2.1 L ρ).1
    have huniq := (hPL.2.2.2.2.2 ((C' a).map ρ) 1 Φ' intermediate_field_matrix_2.1 h_loc_19058).1
    have hQ := (finite_valuation_data R g (C' a) hva).2 (q a i) (hq a i)
    refine huniq.unique ⟨?_, fun j => ?_⟩ ⟨(hQ.2.2.2.2.1 L ρ).1, fun j => ?_⟩
    · rw [← h_loc_21159]
      exact hD.2.1.2 i
    · rw [← h_loc_1929]
      exact hΦ₁.2 i j
    · change ρ (M.val i j) = _
      rw [hqv a i j, ← (hQ.2.2.2.2.1 L ρ).2, ← hcomm]
      rfl
  cases D with
  | mk C v =>
    change C = (C' a).map ρ at h_loc_21159
    subst h_loc_21159
    change (⟨(C' a).map ρ, v⟩ : CyclicInvariantDivisor L g n) = ⟨(C' a).map ρ, fun i => ρ ∘ q a i⟩
    congr 1
    funext i
    exact com_102 i

theorem gap_basis_of_compatible_decomposition (admissibility_condition_2 : pairing_absolute_value_hypothesis) {K K' ι : Type} [Field K] [Field K'] (ρ : K →+* K')
    {g n : ℕ} (hg : 0 < g) {M : CyclicInvariantDivisor K g n} {M' : ι → CyclicInvariantDivisor K g n} (hM : M.theta_value_entry_nonvanishing)
    (h : M.pair_decomposition_compatibility M') : (M.map ρ).pair_decomposition_compatibility (fun a => (M' a).map ρ) := by
  refine ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩
  · obtain ⟨b, hb⟩ := h.1 a
    exact ⟨ρ ∘ b, ((admissibility_condition_2 K g n M hg hM).2.2.2.2.2.2 K' ρ).2.1 _ _ _ hb⟩
  · rw [cyclic_divisor_map_map] at hD
    obtain ⟨a, ha⟩ := h.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, by rw [ha, cyclic_divisor_map_map]⟩

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance.FieldAlgebra_2
