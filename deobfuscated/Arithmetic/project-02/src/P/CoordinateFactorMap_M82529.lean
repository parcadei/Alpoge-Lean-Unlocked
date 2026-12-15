import P.ModelLiftingPrinciples_M30599
import P.CyclicDivisorMapMap_M44531
import P.ScaleHierarchyUnique_M43320
import P.LaurentConditionSingle_M73083
import P.ValueSingleNeg_M52180

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
open Genus_1 FieldAlgebra_2 FiniteValuation_1 IdealGenerators ValuationIdeal_2

private theorem coordinate_factor_map {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : CyclicInvariantDivisor R g n) (ρ : R →+* R')
    (p : sta_100 n) : (M.map ρ).eval2_pderiv_sum_smul_map p = ρ (M.eval2_pderiv_sum_smul_map p) := by
  rcases p with p | p <;> rfl

private theorem one_le_weight_of_ne_zero_1 {g n : ℕ} (hg : 0 < g) {p : sta_100 n} (hp : p ∈ standard_monomials g n) : 1 ≤ p.weighted_norm_mul_le := by
  rcases p with p | p
  · rw [standard_monomials, Finset.inl_mem_disjSum, Genus_1.standard_monomials, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    exact hp.2.1
  · rw [standard_monomials, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc] at hp
    change (1 : ℤ) ≤ (p.2 : ℤ)
    have := hp.2.1
    omega

private theorem exists_fraction_ring_lift {O K O' : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] [CommRing O'] [IsDomain O'] (ρ : O →+* O') (hρ : Function.Injective ρ) :
    ∃ h_loc_21869 : K →+* FractionRing O', ∀ o, h_loc_21869 (algebraMap O K o) = algebraMap O' (FractionRing O') (ρ o) := by
  exact ⟨IsLocalization.map (M := nonZeroDivisors O) (T := nonZeroDivisors O') (FractionRing O') ρ
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective ρ hρ), fun o => IsLocalization.map_eq _ _⟩

private theorem fraction_field_base_change {O K O' K' : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Field K'] [Algebra O' K'] [IsFractionRing O' K'] (ρ : O →+* O')
    (h_loc_21869 : K →+* K') (hcomm : ∀ o, h_loc_21869 (algebraMap O K o) = algebraMap O' K' (ρ o)) {x : K}
    (hx : h_loc_21869 x ∈ algebraMap O' K' '' (maximalIdeal O' : Set O')) : x ∈ algebraMap O K '' (maximalIdeal O : Set O) := by
  by_cases hx0 : x = 0
  · exact ⟨0, Ideal.zero_mem _, by rw [hx0, map_zero]⟩
  obtain ⟨p, hp, hpx⟩ := hx
  rcases ValuationRing.isInteger_or_isInteger O x with ⟨o, ho⟩ | ⟨o, ho⟩
  · refine ⟨o, ?_, ho⟩
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    rw [← ho, hcomm] at hpx
    rw [IsFractionRing.injective O' K' hpx] at hp
    exact (IsLocalRing.mem_maximalIdeal _).1 hp (hu.map ρ)
  · exfalso
    have h1 : algebraMap O' K' (p * ρ o) = algebraMap O' K' 1 := by
      rw [map_mul, hpx, ← hcomm, ho, ← map_mul, mul_inv_cancel₀ hx0, map_one, map_one]
    have h2 := IsFractionRing.injective O' K' h1
    have hu : IsUnit p := ⟨⟨p, ρ o, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).1 hp hu


theorem valuation_ideal_criterion_6 : abstract_property := by
  intro finite_condition_of_radial_contraction finite_valuation_data auxiliary_condition_16 admissibility_condition_2 initial_condition_2
  refine ⟨fun R ι _ g n M C' hg h_loc_18716 hM exists_bounded_automorphy_factor_1 => exists_gap_basis_decomposition finite_condition_of_radial_contraction finite_valuation_data M C' hg h_loc_18716 hM exists_bounded_automorphy_factor_1,
    ?_⟩
  intro O K ι _ _ _ _ _ _ g n M M' μ hg h_loc_18716 hM exists_bounded_automorphy_factor_1 hint h_loc_15676
  obtain ⟨a₀, ha₀⟩ := hint
  obtain ⟨a, D, Φ, hD, hDs, h_loc_14651⟩ :=
    gap_basis_over_dvr finite_condition_of_radial_contraction finite_valuation_data auxiliary_condition_16 admissibility_condition_2 initial_condition_2 hg h_loc_18716 hM exists_bounded_automorphy_factor_1 a₀ ha₀
  by_contra hno
  have h_loc_9509 : (D.map (residue O)).CoprimeTripleSequence := by
    by_contra hnb
    exact hno ⟨a, D, hD, hDs, hnb⟩
  obtain ⟨Ψ, y, L, hΨ, hy, h_loc_22616, hL, h_loc_23892, h_loc_4295⟩ := exists_lift_of_coprime_gap_basis finite_condition_of_radial_contraction finite_valuation_data hg h_loc_18716 hD h_loc_9509
  obtain ⟨O', _, _, _, ρ, hρ, hle⟩ := (finite_condition_of_radial_contraction.cells.extensions O).2 ((4 * g + 2) ^ 2)
  obtain ⟨h_loc_21869, hcomm⟩ := exists_fraction_ring_lift (K := K) ρ hρ
  obtain ⟨π, ν, E, Θ, hπ, h_loc_7486, hE, hDE, ⟨z, hz, hzw⟩, com_102⟩ :=
    gap_basis_of_local_map finite_condition_of_radial_contraction finite_valuation_data hD ρ hle hΨ hy h_loc_22616 hL h_loc_23892 h_loc_4295
  have h_le_3517 : IsUnit (small g : O') := by simpa using h_loc_18716.map ρ
  have h_loc_17076 : (D.map (algebraMap O K)).theta_value_entry_nonvanishing := ((admissibility_condition_2 O g n D hg hD).2.2.2.2.2.2 K (algebraMap O K)).1
  have h_loc_7959 := (admissibility_condition_2 K g n M hg hM).2.2.2.2.2.2 _ h_loc_21869
  obtain ⟨Φ', h_analytic_55⟩ := h_loc_7959.2.2 _ μ Φ h_loc_17076 h_loc_14651
  have is_unit_of_matrix_base_change : (D.map (algebraMap O K)).map h_loc_21869 = D.map ((algebraMap O' (FractionRing O')).comp ρ) := by
    have h : h_loc_21869.comp (algebraMap O K) = (algebraMap O' (FractionRing O')).comp ρ := RingHom.ext hcomm
    rw [← h]
    rfl
  rw [is_unit_of_matrix_base_change] at h_analytic_55
  have h_loc_7527 : (D.map ((algebraMap O' (FractionRing O')).comp ρ)).theta_value_entry_nonvanishing :=
    ((admissibility_condition_2 O g n D hg hD).2.2.2.2.2.2 _ _).1
  have hCE := ((admissibility_condition_2 _ g n (M.map h_loc_21869) hg h_loc_7959.1).2.2.2.1 _ _ _ h_loc_7527 h_analytic_55).2.2.2 E ν Θ hE hDE
  obtain ⟨a', D₃, -, h_arg_95⟩ := valuation_ideal_of_small_unit finite_condition_of_radial_contraction finite_valuation_data auxiliary_condition_16 admissibility_condition_2 initial_condition_2 hg
    h_le_3517 h_loc_7959.1 (gap_basis_of_compatible_decomposition admissibility_condition_2 h_loc_21869 hg hM exists_bounded_automorphy_factor_1) hE hCE hz hzw com_102
  obtain ⟨p, hp, hpn⟩ := h_loc_15676 a'
  apply hpn
  apply fraction_field_base_change ρ h_loc_21869 hcomm
  have hw := one_le_weight_of_ne_zero_1 hg hp
  obtain ⟨m, hm⟩ : ∃ m : ℕ, p.weighted_norm_mul_le = m := ⟨p.weighted_norm_mul_le.toNat, by omega⟩
  have h3 := h_arg_95.2 p
  rw [coordinate_factor_map, coordinate_factor_map, hm] at h3
  refine ⟨π ^ m * D₃.eval2_pderiv_sum_smul_map p, Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hπ _ (by omega)), ?_⟩
  rw [hm, map_mul, map_pow, h3, map_mul, map_zpow₀, zpow_natCast, zpow_natCast]
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.coe_map, MonoidHom.coe_coe, mul_pow]
  calc algebraMap O' (FractionRing O') π ^ m * ((h_loc_21869 μ) ^ m * (ν : FractionRing O') ^ m * h_loc_21869 ((M' a').eval2_pderiv_sum_smul_map p))
      = (algebraMap O' (FractionRing O') π * ν) ^ m * ((h_loc_21869 μ) ^ m * h_loc_21869 ((M' a').eval2_pderiv_sum_smul_map p)) := by ring
    _ = (h_loc_21869 μ) ^ m * h_loc_21869 ((M' a').eval2_pderiv_sum_smul_map p) := by rw [h_loc_7486, one_pow, one_mul]

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
