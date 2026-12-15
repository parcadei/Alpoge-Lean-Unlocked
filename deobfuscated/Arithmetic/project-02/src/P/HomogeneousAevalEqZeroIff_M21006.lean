module
public import P.NonarchimedeanPlaceBound_M37235
public import P.HomogeneousMapSymmCancel_M65939

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.has_normalized_valuation
open w_arith.V.EffectiveForm_1 MvPolynomial HomogeneousCoefficientSystem

theorem map_eq_self_of_coeff_fixed {E n : Type} [CommRing E] (τ : E →+* E) {V : Finset E} (hτ : ∀ t ∈ V, τ t = t)
    {q : MvPolynomial n E} (hq : ∀ α, q.coeff α ∈ V) : map τ q = q := by
  ext α
  rw [coeff_map, hτ _ (hq α)]

theorem polynomial_system_coefficient_bound {E L n : Type} [Field E] [Field L] [Algebra E L] {s : Finset (MvPolynomial n E)}
    {V : Finset E} (hV : ∀ q ∈ s, ∀ α, q.coeff α ∈ V) {b : n → L}
    (hs : ∀ (L' : Type) [Field L'] [Algebra E L'] (x : n → L'), (∀ q ∈ s, aeval x q = 0) ↔ is_specialization_over E b x)
    (τ : E →+* E) (hτ : ∀ t ∈ V, τ t = t) (q : MvPolynomial n E) (hq : aeval b q = 0) :
    aeval b (map τ q) = 0 := by
  have e : ∀ p : MvPolynomial n E,
      @aeval E L n _ _ ((algebraMap E L).comp τ).toAlgebra b p = aeval b (map τ p) := fun p => by
    show eval₂ ((algebraMap E L).comp τ) b p = _
    rw [aeval_def, eval₂_map]
  have hb : ∀ p ∈ s, aeval b p = 0 := (hs L b).2 fun p hp => hp
  have h := (@hs L _ ((algebraMap E L).comp τ).toAlgebra b).1 fun p hp => by
    rw [e, map_eq_self_of_coeff_fixed τ hτ (hV p hp)]
    exact hb p hp
  rw [← e]
  exact h q hq

theorem homogeneous_aeval_eq_zero_iff {S : SmoothHomogeneousPresentation} {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    {P : S.G.FieldValuedPoint L} {x : Fin (S.r + 1) → L} (h : P.BaseChangeCompatibility x) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  have := FieldValuedPoint.BaseChangeCompatibility.affine_ratio_cover_compatibility (σ := fun _ : Unit => q) (fun _ => ⟨e, hq⟩) h
  exact ⟨fun h0 => this.1 (fun _ => h0) (), fun h0 => this.2 (fun _ => h0) ()⟩

theorem torsion_point_coordinate_bound {G : ℕ → ℕ} (torsion_points : galois_valuation_condition_1 G) {S : SmoothHomogeneousPresentation} {m : ℕ} {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] [IsScalarTower S.k S.E L] {δ : S.G.FieldValuedPoint L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L}
    {T : Finset (Fin (S.r + 1))} (hδ : S.field_point_coordinate_condition_1 m δ o b T) (hm : 2 * (S.r + 1) ≤ m) :
    ∃ V : Finset S.E, bounded_exceptional_finset (G m) V ∧ ∀ τ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V, τ t = t) →
      ∀ x, x ∈ S.binary_witt_polynomials δ ↔ S.arithmeticAction_1 τ x ∈ S.binary_witt_polynomials δ := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  obtain ⟨-, hb, hind, hsize⟩ := hδ
  have hcard : Fintype.card (Fin (S.r + 1)) + Fintype.card T ≤ m := by
    have hT := T.card_le_univ
    simp only [Fintype.card_fin, Fintype.card_coe] at hT ⊢
    omega
  obtain ⟨V, s, hV, -, hs, h_loc_11894⟩ := torsion_points m (Fin (S.r + 1)) T S.E L (fun t : T => b t) b hcard hind hsize
  have hK : ∀ σ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V, σ t = t) → ∀ q, aeval b q = 0 →
      aeval b (map (σ : S.E →+* S.E) q) = 0 := fun σ hσ q hq =>
    polynomial_system_coefficient_bound (fun q hq => (hs q hq).2) h_loc_11894 (σ : S.E →+* S.E) (fun t ht => hσ t ht) q hq
  refine ⟨V, hV, fun τ hτ x => ?_⟩
  have hτ' : ∀ t ∈ V, τ.symm t = t := fun t ht => by
    rw [AlgEquiv.symm_apply_eq, hτ t ht]
  have hx := number_field_valuation_estimate.base_change_arithmetic_action S τ x
  constructor
  · intro hl q e hq h0
    have h1 := hK τ.symm hτ' q ((homogeneous_aeval_eq_zero_iff hb hq).1 h0)
    have h2 := hl _ e (hq.map _) ((homogeneous_aeval_eq_zero_iff hb (hq.map _)).2 h1)
    refine (homogeneous_aeval_eq_zero_iff hx hq).2 ?_
    rw [← number_field_valuation_estimate.homogeneous_map_symm_cancel S τ q, number_field_valuation_estimate.aeval_map_automorphism_1, h2, map_zero]
  · intro hl q e hq h0
    have h1 := hK τ hτ q ((homogeneous_aeval_eq_zero_iff hb hq).1 h0)
    have h2 := hl _ e (hq.map _) ((homogeneous_aeval_eq_zero_iff hb (hq.map _)).2 h1)
    rw [homogeneous_aeval_eq_zero_iff hx (hq.map _), number_field_valuation_estimate.aeval_map_automorphism_1] at h2
    simpa using h2

end Corollaries_1.LogCotangent_1.has_normalized_valuation
