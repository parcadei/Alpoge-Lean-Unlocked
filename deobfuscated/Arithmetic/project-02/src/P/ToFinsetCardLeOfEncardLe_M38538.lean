module
public import P.PolynomialExpressionBoundMapOfMonomial_M05195

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.nonarchimedean_valuation_condition
open MvPolynomial cone_polynomial_condition_2

theorem to_finset_card_le_of_encard_le {Γ : Type} {s : Set Γ} (hs : s.Finite) {N : ℕ} (h : s.encard ≤ N) :
    hs.toFinset.card ≤ N := by
  rw [hs.encard_eq_coe_toFinset_card] at h
  exact_mod_cast h

theorem chart_automorphism_family_bound {S : SmoothHomogeneousPresentation} {O : ValuationSubring S.E} (R : AnalyticSubgroupChart S O)
    (hunit : O.valuation (R.n : S.E) = 1) (p : ℕ) (hp : p.Prime) (h_loc_17970 : O.valuation (p : S.E) < 1)
    (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    (h_loc_20058 : valuation_inertia_condition O p I) (w : S.G.FieldValuedPoint S.E) (a : ℕ) (hG : w ∈ R.G₀) (hw : R.projective_point_field_condition w)
        (hpa : p ^ a • w = 0)
    (hτ : ∀ τ ∈ I, S.arithmeticAction_1 τ w - w ∈ R.S₀) : (R.n * p ^ h_loc_20058.toFinset.card) • w ∈ R.S₀ := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hpn : ¬ p ∣ R.n := by
    rintro ⟨t, ht⟩
    have h : O.valuation (R.n : S.E) < 1 := by
      rw [ht, Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_subring_nat_cast_le_one_1 O t)) h_loc_17970
    rw [hunit] at h
    exact lt_irrefl _ h
  set X : ℕ → S.G.FieldValuedPoint S.E := fun i => p ^ i • w with h_loc_21112
  have h_loc_4101 : ∀ i, X i ∈ R.G₀ := fun i => R.G₀.nsmul_mem hG _
  have hXs : ∀ i, R.projective_point_field_condition (X i) := fun i => (AnalyticLocalSection.projective_point_field_condition.local_data_add_nsmul _ hw _).1
  have h_loc_13668 : ∀ i, X (i + 1) = p • X i := fun i => by
    simp only [h_loc_21112, pow_succ, smul_smul, mul_comm]
  have h_loc_1030 : ∀ i, ∀ τ ∈ I, S.arithmeticAction_1 τ (X i) - X i ∈ R.S₀ := fun i τ h_loc_13156 => by
    simp only [h_loc_21112, map_nsmul, ← nsmul_sub]
    exact R.S₀.nsmul_mem (hτ τ h_loc_13156) _
  obtain ⟨t, ht⟩ : p ^ a ∣ R.n ^ (p ^ a).totient - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ R.n_ne_zero))).1
      (Nat.ModEq.pow_totient (Nat.Coprime.pow_right a
        (Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 hpn)))).symm
  have hj : (p ^ a).totient ≠ 0 := (Nat.totient_pos.2 (pow_pos hp.pos a)).ne'
  have hper : ∀ i, (R.n ^ (p ^ a).totient) • X i = X i := fun i => by
    have h1 : R.n ^ (p ^ a).totient = p ^ a * t + 1 := by
      have := Nat.one_le_iff_ne_zero.2 (pow_ne_zero (p ^ a).totient R.n_ne_zero)
      omega
    rw [h1, add_nsmul, one_nsmul, mul_comm, ← smul_smul, h_loc_21112]
    simp only [smul_comm (p ^ a) (p ^ i) w, hpa, smul_zero, zero_add]
  set V : ℕ → O.ValueGroup := fun i => R.field_tower_derivation_property_of_uniformity (X i) with h_arg_13208
  have hn : ∀ i, R.field_tower_derivation_property_of_uniformity (R.n • X i) = R.field_tower_derivation_property_of_uniformity (X i) := fun i => R.torsion_measure_nsmul_eq_of_periodic (hXs i) (h_loc_4101 i) hj
      (hper i)
  have exists_square_parameter_configuration : ∀ i, V (i + 1) ≤ max (O.valuation (p : S.E)) (V i) * V i := fun i => by
    have h := R.torsion_measure_nsmul_le_max_mul (hXs i) (h_loc_4101 i) p
    rw [← h_loc_13668, hn (i + 1)] at h
    exact h
  have h_lt_299 : ∀ i, V i < 1 := fun i => lt_of_le_of_lt (R.adjacent_norm_difference_le (hXs i) (h_loc_4101 i)) (hXs i).size_lt_one
  have h_mem_1416 : ∀ i, V i ≠ 0 → V (i + 1) < V i := fun i h0 =>
    lt_of_le_of_lt (exists_square_parameter_configuration i) (by
      simpa using mul_lt_mul_of_pos_right (max_lt h_loc_17970 (h_lt_299 i)) (zero_lt_iff.2 h0))
  have hz : ∀ i, V i = 0 → V (i + 1) = 0 := fun i h0 =>
    le_antisymm (by simpa [h0] using exists_square_parameter_configuration i) zero_le
  have product_index_transfer : ∀ i, a ≤ i → V i = 0 := fun i hi => by
    have h_loc_24386 : X i = 0 := by
      simp only [h_loc_21112]
      rw [show p ^ i = p ^ (i - a) * p ^ a by rw [← pow_add, Nat.sub_add_cancel hi], ← smul_smul,
          hpa,
        smul_zero]
    simp only [h_arg_13208, h_loc_24386, R.torsion_measure_zero]
  have h_loc_3939 : O.valuation (p : S.E) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact_mod_cast hp.ne_zero
  have hei_109 : ∀ i, V i ≠ 0 → O.valuation (p : S.E) ≤ V i := by
    intro i h0
    by_contra hcon
    push Not at hcon
    have key : ∀ k, V (i + k) ≠ 0 ∧ V (i + k) < O.valuation (p : S.E) := by
      intro k
      induction k with
      | zero => exact ⟨h0, hcon⟩
      | succ k ih =>
        have hl := R.valuation_mul_measure_le_measure_nsmul (hXs (i + k)) (h_loc_4101 (i + k)) p (hn (i + k)) ih.2
        rw [← h_loc_13668, hn (i + k + 1)] at hl
        refine ⟨fun h_loc_8439 => ?_, lt_trans (h_mem_1416 _ ih.1) ih.2⟩
        have : O.valuation (p : S.E) * V (i + k) = 0 := le_antisymm (h_loc_8439 ▸ hl) zero_le
        rcases mul_eq_zero.1 this with h | h
        · exact h_loc_3939 h
        · exact ih.1 h
    exact (key a).1 (product_index_transfer (i + a) (by omega))
  have hmem : ∀ i, V i ≠ 0 → V i ∈ {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧
      ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = γ} := fun i h0 =>
    ⟨hei_109 i h0, (h_lt_299 i).le, R.exists_invariant_representative I hI (hXs i) (h_loc_4101 i) (h_loc_1030 i)⟩
  have hK := eq_zero_at_card_of_strict_descent V _ h_loc_20058 hmem h_mem_1416 hz
  set K := h_loc_20058.toFinset.card
  have hps := R.bounded_degree_map_size_le (hXs K) (h_loc_4101 K)
  have h0 : R.exists_bounded_degree_map (X K) = 0 := AnalyticLocalSection.projective_point_field_condition.eq_zero_of_size_eq_zero _ hps.1 hK
  have h := (R.bounded_degree_map_spec (hXs K) (h_loc_4101 K)).2
  rw [h0, zero_sub, neg_mem_iff] at h
  rw [← smul_smul]
  exact h

end Corollaries_1.LogCotangent_1.nonarchimedean_valuation_condition
