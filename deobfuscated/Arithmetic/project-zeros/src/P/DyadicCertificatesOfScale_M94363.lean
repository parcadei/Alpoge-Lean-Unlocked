module
public import P.RootWeightBounds_M47732
public import P.ExistsFiniteRationalRepresentatives_M90396
public import P.NumberFieldApproximationData_M04769
public import P.InvariantApproximationCastEq_M92972
public import P.ResidueConditionMono_M52460
public import P.IntegrableIndicatorInvIoc_M45220
public import P.SumExpSubExp_M36977

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.WeightCutoffs

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.CutOutInWeight_1.LieSubalgebraReduction ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}

def scale_index_equiv (β : ℝ) (r h₀ N₂ : ℕ) (Φ : Type) :
    (Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1) ≃ (AdmissibleScale Φ β r × Fin N₂) × Fin (2 ^ h₀) where
  toFun a := ((((a.1.2.1, Fin.rev a.2), (LatticeSpanningWitness.representative_index_equiv β r h₀ a.1.1).1), a.1.2.2), (LatticeSpanningWitness.representative_index_equiv β r h₀ a.1.1).2)
  invFun x := (((LatticeSpanningWitness.representative_index_equiv β r h₀).symm (x.1.1.2, x.2), (x.1.1.1.1, x.1.2)), Fin.rev x.1.1.1.2)
  left_inv a := by
    obtain ⟨⟨t, φ, n⟩, s⟩ := a
    simp
  right_inv x := by
    obtain ⟨⟨⟨⟨φ, i⟩, l⟩, n⟩, lv⟩ := x
    simp

theorem dyadic_certificates_of_scale (hN : FiniteScaleParameters h η β r k₀) {h₀ N₂ : ℕ}
    (a : (Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) :
    dyadic_root_certificates h₀ (fun p : AdmissibleScale Φ β r × Fin N₂ => root_certificate_of_scale_2 (β := β) h η p.1) (scale_index_equiv β r h₀ N₂ Φ a) =
      matrix_sequence_bound_1.indexed_root_certificate r (fun t : Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂) => LatticeSpanningWitness.integer_scale_index η β r h₀ t.1) a := by
  obtain ⟨⟨t, φ, n⟩, s⟩ := a
  show dyadic_root_certificates h₀ (root_certificate_of_scale_2 (Φ := Φ) (β := β) (r := r) h η)
      (((φ, Fin.rev s), (LatticeSpanningWitness.representative_index_equiv β r h₀ t).1), (LatticeSpanningWitness.representative_index_equiv β r h₀ t).2) = _
  rw [dyadic_root_certificate_apply hN φ (Fin.rev s) (LatticeSpanningWitness.representative_index_equiv β r h₀ t).1 (LatticeSpanningWitness.representative_index_equiv β r h₀ t).2]
  unfold matrix_sequence_bound_1.indexed_root_certificate matrix_sequence_bound_1.shifted_multiplicity LatticeSpanningWitness.integer_scale_index
  congr 1
  funext k
  have hs := s.isLt
  simp only [Prod.mk.eta, Fin.val_rev]
  omega

theorem exp_integer_scale_mul_le_two {η : ℝ} (hη : 0 < η) (h_le_3447 : η ≤ 1 / 20) :
    Real.exp ((matrix_sequence_bound_1.integer_scale η : ℝ) * η) ≤ 2 := by
  have h1 : ((matrix_sequence_bound_1.integer_scale η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    unfold matrix_sequence_bound_1.integer_scale
    exact Int.ceil_lt_add_one _
  have h2 : (matrix_sequence_bound_1.integer_scale η : ℝ) * η < Real.log 1.8 + η := by
    have := mul_lt_mul_of_pos_right h1 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h3 : Real.exp η < 1 / (1 - η) := Real.exp_bound_div_one_sub_of_interval' hη (by linarith)
  have h4 : 1 / (1 - η) ≤ 20 / 19 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - η)]
    linarith
  have h5 : Real.exp ((matrix_sequence_bound_1.integer_scale η : ℝ) * η) ≤ 1.8 * Real.exp η := by
    calc Real.exp ((matrix_sequence_bound_1.integer_scale η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.2 h2.le
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
  have h_le_5742 : (1.8 : ℝ) = 9 / 5 := by norm_num
  rw [h_le_5742] at h5
  linarith

theorem exp_step_sub_nonneg {η : ℝ} (hη : 0 < η) (k : ℤ) : 0 ≤ Real.exp ((k + 1) * η) - Real.exp (k * η) :=
  sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))

theorem root_weight_nonneg (P : RootEnumerationCertificate) {η : ℝ} (hη : 0 < η) (m : ℕ) (k₁ : ℤ) : 0 ≤ RootEnumerationCertificate.wt P η m 0 k₁ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun k _ => mul_nonneg (P _ k).2 (exp_step_sub_nonneg hη k)

theorem root_weight_le {P : RootEnumerationCertificate} (hP : ∀ j k, P j k ≤ 1) {η : ℝ} (hη : 0 < η) (h_le_3447 : η ≤ 1 / 20) (m : ℕ) :
    RootEnumerationCertificate.wt P η m 0 (matrix_sequence_bound_1.integer_scale η) ≤ m := by
  have hK : (0 : ℤ) ≤ matrix_sequence_bound_1.integer_scale η := by
    unfold matrix_sequence_bound_1.integer_scale
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have h1 : RootEnumerationCertificate.wt P η m 0 (matrix_sequence_bound_1.integer_scale η) ≤ ∑ _j ∈ Finset.range m, ∑ k ∈ Finset.Ico (0 : ℤ) (matrix_sequence_bound_1.integer_scale η),
      (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
    unfold RootEnumerationCertificate.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    have h' : (P j k : ℝ) ≤ 1 := by exact_mod_cast hP j k
    exact mul_le_of_le_one_left (exp_step_sub_nonneg hη k) h'
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, DiscreteScaleBounds.local_sum_add_base_le_bound.OrthogonalIdempotentDecomposition_1.sum_exp_sub_exp η _ hK] at h1
  have h2 := exp_integer_scale_mul_le_two hη h_le_3447
  nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    (by linarith : (0 : ℝ) ≤ 2 - Real.exp ((matrix_sequence_bound_1.integer_scale η : ℝ) * η))]

theorem admissible_scale_certificates (hN : FiniteScaleParameters h η β r k₀) {h₀ N₂ e : ℕ} {D R o ε : ℝ}
    (s : RationalBoxApproximation w sc h η (dyadic_root_certificates h₀ fun p : AdmissibleScale Φ β r × Fin N₂ => root_certificate_of_scale_2 (β := β) h η p.1) (fun _ => 2 ^ e) D R o ε) :
    Nonempty (RationalBoxApproximation w sc h η (matrix_sequence_bound_1.indexed_root_certificate r fun t : Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂) => LatticeSpanningWitness.integer_scale_index η β r h₀ t.1)
      (fun _ => 2 ^ e) D R o ε) := by
  obtain ⟨s', -⟩ := rational_box_reindex (scale_index_equiv β r h₀ N₂ Φ) s
  obtain ⟨s'', -⟩ := RationalBoxApproximation.exists_box_approximation_of_eq (funext fun a => dyadic_certificates_of_scale hN a) s'
  exact ⟨s''⟩

theorem integer_scale_index_apply (hN : FiniteScaleParameters h η β r k₀) {h₀ N₂ : ℕ} (α : (Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) :
    (matrix_sequence_bound_1.indexed_root_certificate r (fun t : Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂) => LatticeSpanningWitness.integer_scale_index η β r h₀ t.1) α).AffineRelationSystem r 0
        (matrix_sequence_bound_1.integer_scale η) ∧
      0 ≤ RootEnumerationCertificate.wt (matrix_sequence_bound_1.indexed_root_certificate r (fun t : Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂) => LatticeSpanningWitness.integer_scale_index η β r h₀ t.1) α) η r 0
        (matrix_sequence_bound_1.integer_scale η) ∧
      RootEnumerationCertificate.wt (matrix_sequence_bound_1.indexed_root_certificate r (fun t : Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂) => LatticeSpanningWitness.integer_scale_index η β r h₀ t.1) α) η r 0
        (matrix_sequence_bound_1.integer_scale η) ≤ r := by
  have hη := hN.inv_sq_pos
  have h_le_3447 : η ≤ 1 / 20 := by
    have := hN.scale_eq_4
    have := hN.beta_le_one_twentieth
    linarith
  have h_loc_2816 : (matrix_sequence_bound_1.indexed_root_certificate r (fun t : Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂) => LatticeSpanningWitness.integer_scale_index η β r h₀ t.1) α).AffineRelationSystem r 0
      (matrix_sequence_bound_1.integer_scale η) := by
    have h := dyadic_root_affine_relation_1 h₀ (P := fun p : AdmissibleScale Φ β r × Fin N₂ => root_certificate_of_scale_2 (β := β) h η p.1)
      (fun p => root_certificate_of_admissible_scale hN p.1) (scale_index_equiv β r h₀ N₂ Φ α)
    rwa [dyadic_certificates_of_scale hN α] at h
  exact ⟨h_loc_2816, root_weight_nonneg _ hη r _, root_weight_le h_loc_2816.2.1 hη h_le_3447 r⟩

theorem sum_admissible_scale_weights (hN : FiniteScaleParameters h η β r k₀) {h₀ N₂ : ℕ} :
    (2 : ℝ) ^ h₀ * ∑ p : AdmissibleScale Φ β r × Fin N₂, RootEnumerationCertificate.wt (root_certificate_of_scale_2 (β := β) h η p.1) η r 0 (matrix_sequence_bound_1.integer_scale η) ≤
      ∑ α : (Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
          RootEnumerationCertificate.wt (matrix_sequence_bound_1.indexed_root_certificate r (fun t : Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂) => LatticeSpanningWitness.integer_scale_index η β r h₀ t.1) α) η r 0
            (matrix_sequence_bound_1.integer_scale η) +
        r * Fintype.card (AdmissibleScale Φ β r × Fin N₂) := by
  have hη := hN.inv_sq_pos
  have h_le_3447 : η ≤ 1 / 20 := by
    have := hN.scale_eq_4
    have := hN.beta_le_one_twentieth
    linarith
  have hK : (0 : ℤ) ≤ matrix_sequence_bound_1.integer_scale η := by
    unfold matrix_sequence_bound_1.integer_scale
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have hE := exp_integer_scale_mul_le_two hη h_le_3447
  have h_loc_8850 : ∀ p : AdmissibleScale Φ β r × Fin N₂, (root_certificate_of_scale_2 (β := β) h η p.1).AffineRelationSystem r 0 (matrix_sequence_bound_1.integer_scale η) :=
    fun p => root_certificate_of_admissible_scale hN p.1
  have hP1 : ∀ p : AdmissibleScale Φ β r × Fin N₂, ∀ j k, root_certificate_of_scale_2 (β := β) h η p.1 j k ≤ 1 := fun p => (h_loc_8850 p).2.1
  have exists_square_parameter_configuration : ∀ p : AdmissibleScale Φ β r × Fin N₂, (2 : ℝ) ^ h₀ * RootEnumerationCertificate.wt (root_certificate_of_scale_2 (β := β) h η p.1) η r 0 (matrix_sequence_bound_1.integer_scale η) ≤
      ∑ l : Fin (2 ^ h₀), RootEnumerationCertificate.wt (dyadic_root_certificates h₀ (fun p : AdmissibleScale Φ β r × Fin N₂ => root_certificate_of_scale_2 (β := β) h η p.1) (p, l)) η r 0
        (matrix_sequence_bound_1.integer_scale η) + r := by
    intro p
    have h1 := sum_dyadic_root_weight h₀ (m := r) (k₀ := 0) (k₁ := matrix_sequence_bound_1.integer_scale η)
      (P := fun p : AdmissibleScale Φ β r × Fin N₂ => root_certificate_of_scale_2 (β := β) h η p.1) hP1 η p
    have h2 := dyadic_weight_error h₀ (P := fun p : AdmissibleScale Φ β r × Fin N₂ => root_certificate_of_scale_2 (β := β) h η p.1)
      h_loc_8850 hη.le hK p
    simp only [Int.cast_zero, zero_mul, Real.exp_zero] at h2
    try dsimp only at h1 h2
    have h3 := mul_le_mul_of_nonneg_left (by linarith : Real.exp ((matrix_sequence_bound_1.integer_scale η : ℝ) * η) - 1 ≤ 1)
      (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
    linarith
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => exists_square_parameter_configuration p
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have e1 : ∑ x : (AdmissibleScale Φ β r × Fin N₂) × Fin (2 ^ h₀),
        RootEnumerationCertificate.wt (dyadic_root_certificates h₀ (fun p : AdmissibleScale Φ β r × Fin N₂ => root_certificate_of_scale_2 (β := β) h η p.1) x) η r 0 (matrix_sequence_bound_1.integer_scale η) =
      ∑ p : AdmissibleScale Φ β r × Fin N₂, ∑ l : Fin (2 ^ h₀),
        RootEnumerationCertificate.wt (dyadic_root_certificates h₀ (fun p : AdmissibleScale Φ β r × Fin N₂ => root_certificate_of_scale_2 (β := β) h η p.1) (p, l)) η r 0 (matrix_sequence_bound_1.integer_scale η) :=
    Fintype.sum_prod_type _
  have e2 : ∑ a : (Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        RootEnumerationCertificate.wt (dyadic_root_certificates h₀ (fun p : AdmissibleScale Φ β r × Fin N₂ => root_certificate_of_scale_2 (β := β) h η p.1) (scale_index_equiv β r h₀ N₂ Φ a)) η r 0
          (matrix_sequence_bound_1.integer_scale η) =
      ∑ x : (AdmissibleScale Φ β r × Fin N₂) × Fin (2 ^ h₀),
        RootEnumerationCertificate.wt (dyadic_root_certificates h₀ (fun p : AdmissibleScale Φ β r × Fin N₂ => root_certificate_of_scale_2 (β := β) h η p.1) x) η r 0 (matrix_sequence_bound_1.integer_scale η) :=
    Equiv.sum_comp (scale_index_equiv β r h₀ N₂ Φ)
      (fun x => RootEnumerationCertificate.wt (dyadic_root_certificates h₀ (fun p : AdmissibleScale Φ β r × Fin N₂ => root_certificate_of_scale_2 (β := β) h η p.1) x) η r 0 (matrix_sequence_bound_1.integer_scale η))
  have spe_100 : ∑ a : (Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        RootEnumerationCertificate.wt (dyadic_root_certificates h₀ (fun p : AdmissibleScale Φ β r × Fin N₂ => root_certificate_of_scale_2 (β := β) h η p.1) (scale_index_equiv β r h₀ N₂ Φ a)) η r 0
          (matrix_sequence_bound_1.integer_scale η) =
      ∑ a : (Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        RootEnumerationCertificate.wt (matrix_sequence_bound_1.indexed_root_certificate r (fun t : Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂) => LatticeSpanningWitness.integer_scale_index η β r h₀ t.1) a) η r 0
          (matrix_sequence_bound_1.integer_scale η) :=
    Finset.sum_congr rfl fun a _ => by rw [dyadic_certificates_of_scale hN a]
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.WeightCutoffs
