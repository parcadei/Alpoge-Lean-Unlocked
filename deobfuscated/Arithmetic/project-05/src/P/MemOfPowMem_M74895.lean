module
public import P.WittLiftSubtractionCompatibility_M59692
public import P.WittCoordinateLiftNaturality_M79857
public import P.VanishingOfFieldPoints_M72263

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial

namespace additive_model_transfer
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}

theorem mem_of_pow_mem_1 {L : Type} [Field L] (O : ValuationSubring L) {a : L} {n : ℕ} (hn : n ≠ 0) (h : a ^ n ∈ O) :
    a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff hn).1 h

theorem base_change_subgroup_compatibility {T : PolynomialGroupFunctor ρ} (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.AnalyticGroupCoordinatesAtOne b) {L : Type} [Field L] [Algebra k L]
    {O : ValuationSubring L} {G : ω.CompleteProjectiveAdditionLaws} (e : T.WittCoordinateLift L ≃+ G.FieldValuedPoint L) (he : ∀ P x, (e P).BaseChangeCompatibility x ↔ T.BaseChangeCompatibility P x)
    {H : AddSubgroup (G.FieldValuedPoint L)} (hH : ∀ P x, P.BaseChangeCompatibility x → (P ∈ H ↔ IntegralAt_1 ω.Λ O x)) {Q : T.WittCoordinateLift L}
    {j : Fin (r + 1)} {z : Fin (r + 1) → L} (hj : T.AnalyticGroupCoordinatesAtOne j) (hz : T.EtaleSolution Q j z) (hO : ∀ l, z l ∈ O) :
    e Q ∈ H := by
  have h1 : z j = 1 := (T.etale_solution_reindex_iff hz).1
  have h_loc_10457 : (e Q).BaseChangeCompatibility z := (he Q z).2 ⟨j, by rw [h1]; exact one_ne_zero, by rwa [h1, inv_one, one_smul]⟩
  exact (hH _ _ h_loc_10457).2 ⟨j, (hΛ j).2 hj, by rw [h1]; exact one_ne_zero, fun l => by rw [h1, div_one]; exact hO l⟩

theorem valued_point_subgroup_compatibility {T : PolynomialGroupFunctor ρ} (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.AnalyticGroupCoordinatesAtOne b) {L : Type} [Field L]
    [Algebra k L] {O : ValuationSubring L} {G : ω.CompleteProjectiveAdditionLaws} (e : T.WittCoordinateLift L ≃+ G.FieldValuedPoint L)
    (he : ∀ P x, (e P).BaseChangeCompatibility x ↔ T.BaseChangeCompatibility P x) {H : AddSubgroup (G.FieldValuedPoint L)}
    (hH : ∀ P x, P.BaseChangeCompatibility x → (P ∈ H ↔ IntegralAt_1 ω.Λ O x)) {Q : T.WittCoordinateLift L} (hQ : e Q ∈ H) :
    ∃ o y, T.EtaleSolution Q o y ∧ ∀ l, y l ∈ O := by
  obtain ⟨w, hw⟩ : ∃ w, (e Q).BaseChangeCompatibility w := ⟨(e Q).1.rep, (e Q).1.rep_nonzero, (e Q).1.mk_rep⟩
  obtain ⟨o, ho, hwo, h_loc_8144⟩ := (hH _ _ hw).1 hQ
  obtain ⟨j, h_loc_4901, hat⟩ := (he Q w).1 hw
  refine ⟨o, _, T.smul (u := w j / w o) ((hΛ o).1 ho) hat (by simp [field]), fun l => ?_⟩
  have : ((w j / w o) • (w j)⁻¹ • w) l = w l / w o := by
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [this]
  exact h_loc_8144 l

end additive_model_transfer

open additive_model_transfer in
theorem additive_model_transfer_holds : additive_model_transfer := by
  intro k _ r ι ρ hρ T hT t X r' ι' ρ' h_loc_17569 T' φ hφ ω G hΛ he
  classical
  obtain ⟨T₁, h₁⟩ := valuation_subgroup_exists k r' ι' ρ' h_loc_17569 ω G
  obtain ⟨T₂, h₂⟩ := witt_coordinate_lift_naturality hT X T' φ hφ
  obtain ⟨T₃, h₃⟩ := witt_coordinate_lift_equivalence X T' φ hφ
  obtain ⟨h_le_4594, h₄⟩ := witt_lift_natural_equivalence X T' φ hφ
  refine ⟨T₁ ∪ T₂ ∪ T₃ ∪ h_le_4594, fun L _ _ O hO n P x y hn hx hy hny => ?_⟩
  obtain ⟨H, hH⟩ := h₁ L O fun c hc => hO c (by simp [hc])
  obtain ⟨e, he⟩ := he L
  obtain ⟨Q, u, hPQ, j, z, hj, hz, h_mem_1253⟩ := h₂ L O (fun c hc => hO c (by simp [hc])) ((φ L).symm (e.symm P))
  have hQ : e (φ L Q) ∈ H := base_change_subgroup_compatibility hΛ e he hH hj hz h_mem_1253
  have hsum : P = e (φ L Q) + e (φ L (X.witt_transform_of_linear_independent (.ofMul u))) := by
    rw [← map_add, ← map_add, ← hPQ]
    simp
  have h_loc_6260 : e (φ L (X.witt_transform_of_linear_independent (.ofMul (u ^ n)))) ∈ H := by
    have ht : e (φ L (X.witt_transform_of_linear_independent (.ofMul u))) = P - e (φ L Q) := by
      rw [hsum, add_sub_cancel_left]
    rw [ofMul_pow, map_nsmul, map_nsmul, map_nsmul, ht, nsmul_sub]
    exact H.sub_mem ((hH _ _ hy).2 hny) (H.nsmul_mem hQ n)
  obtain ⟨o, y', hy', h_mem_1167⟩ := valued_point_subgroup_compatibility hΛ e he hH h_loc_6260
  have hunit : ∀ i, (u i : L) ∈ O ∧ (u i : L)⁻¹ ∈ O := fun i => by
    obtain ⟨h1, h2⟩ := h₄ L O (fun c hc => hO c (by simp [hc])) (u ^ n) o y' hy' h_mem_1167 i
    simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, ← inv_pow] at h1 h2
    exact ⟨mem_of_pow_mem_1 O hn h1, mem_of_pow_mem_1 O hn h2⟩
  obtain ⟨j', z', hj', hz', h_mem_991⟩ := h₃ L O (fun c hc => hO c (by simp [hc])) u hunit
  have hP : P ∈ H := by
    rw [hsum]
    exact H.add_mem hQ (base_change_subgroup_compatibility hΛ e he hH hj' hz' h_mem_991)
  exact (hH _ _ hx).1 hP

end Corollaries_1.LogCotangent_1
