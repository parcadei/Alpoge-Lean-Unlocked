import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

namespace ValuationIdeal

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

private theorem map_mem_place_ring_iff (φ : SemilinearFieldEquiv k F F') (P : Place_1 k F) (a : F) :
    φ.σ a ∈ (P.eventually_siegel_family_estimate φ).R ↔ a ∈ P.R := by
  change φ.σ a ∈ P.R.comap φ.σ.symm.toRingHom ↔ _
  rw [ValuationSubring.mem_comap]
  simp

private def place_ring_equiv (φ : SemilinearFieldEquiv k F F') (P : Place_1 k F) :
    P.R ≃+* (P.eventually_siegel_family_estimate φ).R where
  toFun x := ⟨φ.σ x, (map_mem_place_ring_iff φ P x).mpr x.2⟩
  invFun y := ⟨φ.σ.symm y, by
    have hy := y.2
    change (y : F') ∈ P.R.comap φ.σ.symm.toRingHom at hy
    rw [ValuationSubring.mem_comap] at hy
    simpa using hy⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp

private theorem valuation_index_transport (φ : SemilinearFieldEquiv k F F') (P : Place_1 k F) (a : F) :
    (P.eventually_siegel_family_estimate φ).valuation_index (φ.σ a) = P.valuation_index a := by
  unfold Place_1.valuation_index
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  have ten_101 : ∀ ha : a ∈ P.R, (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ n ↔
      place_ring_equiv φ P ⟨a, ha⟩ ∈ IsLocalRing.maximalIdeal (P.eventually_siegel_family_estimate φ).R ^ n := by
    intro ha
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal (place_ring_equiv φ P), ← Ideal.map_pow]
    exact Ideal.apply_mem_of_equiv_iff.symm
  constructor
  · rintro ⟨h, hn⟩
    have ha : a ∈ P.R := (map_mem_place_ring_iff φ P a).mp h
    exact ⟨ha, (ten_101 ha).mpr hn⟩
  · rintro ⟨ha, hn⟩
    exact ⟨(map_mem_place_ring_iff φ P a).mpr ha, (ten_101 ha).mp hn⟩

private theorem valuation_exponent_transport (φ : SemilinearFieldEquiv k F F') (P : Place_1 k F) (a : F) :
    (P.eventually_siegel_family_estimate φ).valuation_pow_degree_le_of_total_degree_le (φ.σ a) = P.valuation_pow_degree_le_of_total_degree_le a := by
  unfold Place_1.valuation_pow_degree_le_of_total_degree_le
  rw [show (φ.σ a)⁻¹ = φ.σ a⁻¹ from (map_inv₀ φ.σ a).symm, valuation_index_transport, valuation_index_transport]
  simp only [map_mem_place_ring_iff]

private theorem finrank_bound_transport_iff (φ : SemilinearFieldEquiv k F F') (P : Place_1 k F) (n : ℤ) (a : F) :
    (P.eventually_siegel_family_estimate φ).finrank_le_sum_local_contributions n (φ.σ a) ↔ P.finrank_le_sum_local_contributions n a := by
  unfold Place_1.finrank_le_sum_local_contributions
  rw [valuation_exponent_transport]
  simp

private theorem residue_scalar_unique_1 [IsCurveFunctionField k F] (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    (P : Place_1 k F) {a : F} {c d : k} (hc : P.finrank_le_sum_local_contributions 1 (a - algebraMap k F c))
    (hd : P.finrank_le_sum_local_contributions 1 (a - algebraMap k F d)) : c = d := by
  have h := P.local_bound_sub hM hA hd hc
  have h2 : a - algebraMap k F d - (a - algebraMap k F c) = algebraMap k F (c - d) := by
    rw [map_sub]; ring
  rw [h2] at h
  exact sub_eq_zero.mp (P.constant_eq_zero_of_vanishing hC h)

private theorem transport_place_val [IsCurveFunctionField k F] (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    (φ : SemilinearFieldEquiv k F F') (P : Place_1 k F) (a : F) :
    (P.eventually_siegel_family_estimate φ).val (φ.σ a) = φ.τ (P.val a) := by
  have hcong : ∀ c : k, (P.eventually_siegel_family_estimate φ).finrank_le_sum_local_contributions 1 (φ.σ a - algebraMap k F' c) ↔
      P.finrank_le_sum_local_contributions 1 (a - algebraMap k F (φ.τ.symm c)) := by
    intro c
    have hs : φ.σ a - algebraMap k F' c = φ.σ (a - algebraMap k F (φ.τ.symm c)) := by
      rw [map_sub, φ.comm, RingEquiv.apply_symm_apply]
    rw [hs, finrank_bound_transport_iff]
  unfold Place_1.val
  by_cases h : ∃ c : k, P.finrank_le_sum_local_contributions 1 (a - algebraMap k F c)
  · have h' : ∃ c : k, (P.eventually_siegel_family_estimate φ).finrank_le_sum_local_contributions 1 (φ.σ a - algebraMap k F' c) := by
      obtain ⟨c, hc⟩ := h
      exact ⟨φ.τ c, (hcong _).mpr (by simpa using hc)⟩
    rw [dite_eq_left h, dite_eq_left h',
      residue_scalar_unique_1 hM hA hC P (Classical.choose_spec h) ((hcong _).mp (Classical.choose_spec h'))]
    simp
  · have h' : ¬∃ c : k, (P.eventually_siegel_family_estimate φ).finrank_le_sum_local_contributions 1 (φ.σ a - algebraMap k F' c) :=
      fun ⟨c, hc⟩ => h ⟨_, (hcong c).mp hc⟩
    rw [dite_eq_right h, dite_eq_right h', map_zero]

end ValuationIdeal

theorem valuation_extension_estimate_2 : intermediate_field_valuation_condition_5 := by
  intro hM hA hC _ k F F' _ _ _ _ _ _ φ P f
  exact ⟨ValuationIdeal.valuation_exponent_transport φ P f, ValuationIdeal.transport_place_val hM hA hC φ P f⟩

end w_arith.IntermediateFieldIndependence_2
