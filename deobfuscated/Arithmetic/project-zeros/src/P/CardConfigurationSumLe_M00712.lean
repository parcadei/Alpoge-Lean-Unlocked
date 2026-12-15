module

public import P.WittCoordinateBound_M20223
public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueWeights

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open Classical

theorem weighted_count_nonneg_1 {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) {E : ℝ} (hh : 0 ≤ h)
    (hη : 0 < η) (hE : 0 ≤ E) : 0 ≤ weighted_count_estimate h η m f e E := by
  have hw : ∀ α : Λ × Fin (m + 1), 0 ≤ RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) := fun α =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
  unfold weighted_count_estimate
  refine add_nonneg (mul_nonneg hh (Finset.sum_nonneg fun α _ => ?_)) (mul_nonneg (mul_nonneg hh (Nat.cast_nonneg _)) hE)
  exact mul_nonneg (mul_nonneg (hw α) (Nat.cast_nonneg _)) (Real.log_nonneg (by norm_num))

theorem weighted_count_single_exception {h η : ℝ} {m r : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] (f : Λ → ℤ → ℕ) (e₀ side : ℕ)
    (E : ℝ) (hf : ∀ ℓ k, f ℓ k ≤ m) (hr : r < m) :
    weighted_count_estimate h η m f (fun s => if s = 0 then e₀ else side) E =
      h * (∑ α : indexed_configuration m r Λ, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (induced_integer_profile f α)) η m 0 (integer_scale η)) * (side * Real.log 2) +
        h * (∑ i : witt_coordinate_bound_3 m r Λ, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (extend_configuration_weights f (Sum.inr i))) η m 0 (integer_scale η)) *
          (side * Real.log 2) +
        h * Fintype.card (Λ × Fin (m + 1)) * E := by
  have h_loc_14190 : ∀ α : Λ × Fin (m + 1), RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) *
      ((if (α.2 : ℕ) = 0 then e₀ else side : ℕ) : ℝ) * Real.log 2 =
      (if m ≤ (α.2 : ℕ) + r then RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) * (side * Real.log 2) else 0) +
      (if 1 ≤ (α.2 : ℕ) ∧ (α.2 : ℕ) + r < m then
        RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) * (side * Real.log 2) else 0) := by
    intro α
    by_cases h0 : (α.2 : ℕ) = 0
    · have hd : ∀ k, shifted_multiplicity m f α k = 0 := fun k => by
        simp only [shifted_multiplicity]
        have := hf α.1 k
        omega
      have hz : RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) = 0 := by
        unfold indexed_root_certificate
        simp only [RootEnumerationCertificate.wt, RootEnumerationCertificate.exists_refined_invariant_approximation, hd]
        simp
      rw [hz]
      simp
    · rw [if_neg h0]
      by_cases hk : m ≤ (α.2 : ℕ) + r
      · rw [if_pos hk, if_neg (by omega)]
        ring
      · rw [if_neg hk, if_pos (by omega)]
        ring
  have hK : ∑ α ∈ Finset.univ.filter (fun α : Λ × Fin (m + 1) => m ≤ (α.2 : ℕ) + r),
      RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) * (side * Real.log 2) =
      (∑ α : indexed_configuration m r Λ, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (induced_integer_profile f α)) η m 0 (integer_scale η)) * (side * Real.log 2) := by
    rw [Finset.sum_mul, Finset.sum_subtype (p := fun α : Λ × Fin (m + 1) => m ≤ (α.2 : ℕ) + r) _
      (fun α => by simp)]
    rfl
  have hD : ∑ α ∈ Finset.univ.filter (fun α : Λ × Fin (m + 1) => 1 ≤ (α.2 : ℕ) ∧ (α.2 : ℕ) + r < m),
      RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) * (side * Real.log 2) =
      (∑ i : witt_coordinate_bound_3 m r Λ, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (extend_configuration_weights f (Sum.inr i))) η m 0 (integer_scale η)) * (side * Real.log 2) := by
    rw [Finset.sum_mul, Finset.sum_subtype (p := fun α : Λ × Fin (m + 1) => 1 ≤ (α.2 : ℕ) ∧ (α.2 : ℕ) + r < m) _
      (fun α => by simp)]
    rfl
  have hsum : ∑ α : Λ × Fin (m + 1), RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) *
      ((if (α.2 : ℕ) = 0 then e₀ else side : ℕ) : ℝ) * Real.log 2 =
      (∑ α : indexed_configuration m r Λ, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (induced_integer_profile f α)) η m 0 (integer_scale η)) * (side * Real.log 2) +
      (∑ i : witt_coordinate_bound_3 m r Λ, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (extend_configuration_weights f (Sum.inr i))) η m 0 (integer_scale η)) * (side * Real.log 2) := by
    rw [Finset.sum_congr rfl (fun α _ => h_loc_14190 α), Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter, hK, hD]
  unfold weighted_count_estimate
  rw [hsum]
  ring

theorem card_configuration_sum_le (m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] :
    Fintype.card (indexed_configuration m r Λ ⊕ witt_coordinate_bound_3 m r Λ) ≤ Fintype.card (Λ × Fin (m + 1)) := by
  refine Fintype.card_le_of_injective (Sum.elim Subtype.val Subtype.val) ?_
  rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) hab <;> simp only [Sum.elim_inl, Sum.elim_inr] at hab
  · subst hab
    rfl
  · subst hab
    omega
  · subst hab
    omega
  · subst hab
    rfl

theorem configuration_card_bound {cp : ℝ} (hcp : 0 < cp) {m r : ℕ} (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (hm : cp * m ≤ 3 * r) (hr : r < m) :
    (Fintype.card (indexed_configuration m r Λ ⊕ witt_coordinate_bound_3 m r Λ) : ℝ) ≤ 3 / cp * Fintype.card (indexed_configuration m r Λ) := by
  have hL : (0 : ℝ) ≤ Fintype.card Λ := Nat.cast_nonneg _
  have h1 : (Fintype.card (indexed_configuration m r Λ ⊕ witt_coordinate_bound_3 m r Λ) : ℝ) ≤ (m + 1) * Fintype.card Λ := by
    have h := card_configuration_sum_le m r Λ
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    have h' : (Fintype.card (indexed_configuration m r Λ ⊕ witt_coordinate_bound_3 m r Λ) : ℝ) ≤ ((Fintype.card Λ * (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    linarith
  have h2 : ((r : ℝ) + 1) * Fintype.card Λ ≤ Fintype.card (indexed_configuration m r Λ) := by
    have hinj : Function.Injective (fun p : Λ × Fin (r + 1) =>
        (⟨(p.1, ⟨m - r + p.2, by have := p.2.isLt; omega⟩), by
          show m ≤ m - r + (p.2 : ℕ) + r
          omega⟩ : indexed_configuration m r Λ)) := by
      intro p q h
      have h1 := congrArg (fun x : indexed_configuration m r Λ => x.1.1) h
      have h2 := congrArg (fun x : indexed_configuration m r Λ => (x.1.2 : ℕ)) h
      simp only at h1 h2
      exact Prod.ext h1 (Fin.ext (by omega))
    have h := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    have h' : ((Fintype.card Λ * (r + 1) : ℕ) : ℝ) ≤ Fintype.card (indexed_configuration m r Λ) := by exact_mod_cast h
    push_cast at h'
    linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hrm : (r : ℝ) < m := by exact_mod_cast hr
  have h_lt_392 : cp < 3 := by
    by_contra hc
    push_neg at hc
    have := mul_le_mul_of_nonneg_right hc hm0.le
    linarith
  have h3 : cp * ((m + 1) * Fintype.card Λ) ≤ 3 * ((r + 1) * Fintype.card Λ) := by
    have h4 : cp * (m + 1) ≤ 3 * (r + 1) := by linarith
    have := mul_le_mul_of_nonneg_right h4 hL
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hcp]
  have h5 := mul_le_mul_of_nonneg_right h1 hcp.le
  linarith

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueWeights
