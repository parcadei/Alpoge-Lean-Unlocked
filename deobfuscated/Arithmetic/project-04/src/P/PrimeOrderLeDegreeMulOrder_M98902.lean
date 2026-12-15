module
public import P.IsScalarMatrix_M39924
import P.PrincipalNatIdealNorm_M73806

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem prime_order_le_degree_mul_order {L : Type} [Field L] [NumberField L] (E : IntermediateField ℚ L)
    {w : HeightOneSpectrum (𝓞 L)} {l : ℕ} (hl : l.Prime) {x : L} (hx : x ∈ E) (h : 0 < finite_place_order w x) :
    finite_place_order w (l : L) ≤ finrank ℚ E * finite_place_order w x := by
  let u : HeightOneSpectrum (𝓞 E) :=
    ⟨w.asIdeal.under (𝓞 E), Ideal.IsPrime.under _ _, Ideal.IsIntegral.under_ne_bot (𝓞 E) w.ne_bot⟩
  have : w.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  have h_loc_11950 (y : E) : finite_place_order w (algebraMap E L y) =
      (u.asIdeal.ramificationIdx' w.asIdeal : ℤ) * finite_place_order u y := by
    simp only [finite_place_order, ← HeightOneSpectrum.valuation_liesOver L u w y, WithZero.log_pow,
      nsmul_eq_mul, mul_neg]
  set e : ℕ := u.asIdeal.ramificationIdx' w.asIdeal
  have hx' : finite_place_order w x = e * finite_place_order u ⟨x, hx⟩ := h_loc_11950 ⟨x, hx⟩
  have hl' : finite_place_order w (l : L) = e * finite_place_order u (l : E) := by rw [← h_loc_11950, map_natCast]
  have hpos : 0 < finite_place_order u ⟨x, hx⟩ := by
    rw [hx'] at h
    exact pos_of_mul_pos_right h (by positivity)
  have hle : finite_place_order u (l : E) ≤ finrank ℚ E := by
    by_cases hlu : (l : 𝓞 E) ∈ u.asIdeal
    · exact (finite_place_order_prime_bounds u hl hlu).2
    · have h0 : finite_place_order u (l : E) = 0 := by
        rw [finite_place_order, ← map_natCast (algebraMap (𝓞 E) E) l, HeightOneSpectrum.valuation_of_algebraMap,
          HeightOneSpectrum.intValuation_eq_one_iff.2 hlu, WithZero.log_one, neg_zero]
      rw [h0]
      positivity
  rw [hl', hx']
  have he : (0 : ℤ) ≤ e := by positivity
  calc (e : ℤ) * finite_place_order u (l : E) ≤ e * finrank ℚ E := mul_le_mul_of_nonneg_left hle he
    _ ≤ e * (finrank ℚ E * finite_place_order u ⟨x, hx⟩) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hpos) he
    _ = finrank ℚ E * (e * finite_place_order u ⟨x, hx⟩) := by ring

theorem exists_small_field_of_two_images {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] (a b : F →+* L) (x : F) :
    ∃ E : IntermediateField ℚ L, a x ∈ E ∧ b x ∈ E ∧ finrank ℚ E ≤ finrank ℚ F ^ 2 := by
  let a' := a.toRatAlgHom
  let b' := b.toRatAlgHom
  refine ⟨a'.fieldRange ⊔ b'.fieldRange, (le_sup_left : a'.fieldRange ≤ _) ⟨x, rfl⟩,
    (le_sup_right : b'.fieldRange ≤ _) ⟨x, rfl⟩, ?_⟩
  refine (IntermediateField.finrank_sup_le _ _).trans (le_of_eq ?_)
  rw [← a'.equivFieldRange.toLinearEquiv.finrank_eq, ← b'.equivFieldRange.toLinearEquiv.finrank_eq,
    sq]

end Corollaries_1.SubspaceDegree
