module
public import P.ScaleStepHypotheses_M34784
public import P.FiniteFamilyType_M31606
public import P.DyadicRootCertificates_M44890
public import P.RootCertificateAffineRelations_M94009
public import P.ScaleRootAffineRelationSystem_M49854
public import P.ScaleRootCertificateLeOne_M60501
public import P.FamilyCoordinateLeRank_M49100
public import P.ExpIntegerScaleMulLeTwo_M79288
public import P.IffLtCardFilterOfAntitone_M19731

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.FiniteResidueFamilies_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.CutOutInWeight_1 ExtendedRiemannHypothesis_1.CutOutInWeight_1.LieSubalgebraReduction ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem affine_relations_of_support {P : RootEnumerationCertificate} {m : ℕ} {a b a' b' : ℤ} (hP : P.AffineRelationSystem m a b)
    (hs : ∀ j k, P j k ≠ 0 → a' ≤ k ∧ k < b') : P.AffineRelationSystem m a' b' :=
  ⟨hP.1, hP.2.1, hP.2.2.1, hs⟩

theorem affine_system_of_integer_scale {P : RootEnumerationCertificate} {m : ℕ} {a b a' b' : ℤ} (hP : P.AffineRelationSystem m a b) (ha : a' ≤ a) (hb : b ≤ b') :
    P.AffineRelationSystem m a' b' :=
  affine_relations_of_support hP fun j k eva_108 => ⟨ha.trans (hP.2.2.2 j k eva_108).1, lt_of_lt_of_le (hP.2.2.2 j k eva_108).2 hb⟩

theorem integer_scale_le_threshold (hη : 0 < η) : matrix_sequence_bound_1.integer_scale η ≤ integer_threshold η := by
  unfold matrix_sequence_bound_1.integer_scale integer_threshold
  exact Int.ceil_mono (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by norm_num)) hη.le)

theorem lt_integer_scale_of_exp_le (hη : 0 < η) {k : ℤ} (he : Real.exp ((k + 1) * η) ≤ 8 / 5) : k < matrix_sequence_bound_1.integer_scale η := by
  have h_loc_11678 : (8 / 5 : ℝ) < 1.8 := by norm_num
  have h_le_5742 : Real.exp ((k + 1) * η) < Real.exp (Real.log 1.8) := by
    rw [Real.exp_log (by norm_num)]
    linarith
  have h3 : ((k : ℝ) + 1) * η < Real.log 1.8 := Real.exp_lt_exp.1 h_le_5742
  have h4 : (k : ℝ) < Real.log 1.8 / η := by
    rw [lt_div_iff₀ hη]
    linarith
  unfold matrix_sequence_bound_1.integer_scale
  exact Int.lt_ceil.2 h4

theorem admissible_scale_index_bounds (hη : 0 < η) {k : ℤ} (hk : matrix_family_prime_weight_condition.admissible_scale_index η k) : 0 ≤ k ∧ k < matrix_sequence_bound_1.integer_scale η := by
  obtain ⟨h1, h2⟩ := hk
  refine ⟨?_, lt_integer_scale_of_exp_le hη h2⟩
  have e : Real.exp 0 < Real.exp (k * η) := by
    rw [Real.exp_zero]
    linarith
  have e' : (0 : ℝ) < k * η := Real.exp_lt_exp.1 e
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by
    by_contra hc
    push_neg at hc
    nlinarith
  exact_mod_cast matrix_comparison_of_local_data.le

theorem weight_index_bounds_1 (hN : FiniteScaleParameters h η β r k₀) {k : ℤ} (hk : interval_index_condition h η β k) : 0 ≤ k ∧ k < matrix_sequence_bound_1.integer_scale η := by
  refine ⟨(FiniteWeights_7.exponential_index_window_bounds hN hk).1.1, ?_⟩
  have hh := hN.h_pos
  have hη := hN.inv_sq_pos
  have hβ' := hN.beta_le_one_twentieth
  have h2 := hk.2
  unfold scale_by_seven_fifths is_term_mul at h2
  have hb := mul_le_mul_of_nonneg_left hβ' hh.le
  have e1 : h * Real.exp ((k + 1) * η) ≤ h * (8 / 5) := by nlinarith
  exact lt_integer_scale_of_exp_le hη (le_of_mul_le_mul_left e1 hh)

theorem measure_weight_eq_zero_of_zero (hh : 0 < h) {ω : RootEnumerationCertificate} {l j : ℕ} {k : ℤ} (h0 : ω j k = 0) : matrix_constraint_submodule h η β r ω l j k = 0 := by
  have hμ : 0 < is_term_mul h η k := mul_pos hh (Real.exp_pos _)
  unfold matrix_constraint_submodule combine_root_certificates_1 measure_error_bound
  rw [Real.toNNReal_eq_zero]
  simp only [h0, NNReal.coe_zero, NNReal.coe_mul, mul_zero, zero_mul, add_zero, zero_add, zero_div, sub_zero,
    zero_sub, min_eq_left hμ.le]
  rw [max_eq_left (by linarith)]
  simp

theorem adjoint_separator_le_one (i j : ℕ) (k : ℤ) : matrix_family_prime_weight_condition.exists_integral_adjoint_separator r i j k ≤ 1 := by
  unfold matrix_family_prime_weight_condition.exists_integral_adjoint_separator
  rw [Real.toNNReal_le_one]
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  linarith

theorem to_nnreal_sub_of_nonneg {a : ℝ≥0} {t : ℝ} (ht : 0 ≤ t) : Real.toNNReal ((a : ℝ) - t) = a - t.toNNReal := by
  apply NNReal.eq
  rw [Real.coe_toNNReal', NNReal.coe_sub_def, Real.coe_toNNReal _ ht]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.FiniteResidueFamilies_1

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.CutOutInWeight_1.LieSubalgebraReduction ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate

open Classical

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
  {q q₁ : ℕ} [NeZero q] [NeZero q₁] {h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate} {k₀ : ℤ}
  {D R o ν lo U δ δ₁ S Λ e : ℝ}

theorem affine_relation_at_zero (hN : FiniteScaleParameters h η β r k₀)
    (hc : matrix_family_prime_weight_condition.RootScaleBounds w sc h η β r Φ q q₁ h_loc_23096 k₀ D R o ν lo U δ δ₁ S Λ e) (α : Φ × Fin (r + 1)) :
    (h_loc_23096 α).AffineRelationSystem r 0 (matrix_sequence_bound_1.integer_scale η) := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (by have := hN.one_le_rank; omega)
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · have hs := hc.le_mul_successive_sub α j k
    have h0 : (0 : ℝ) ≤ h_loc_23096 α (j + 1) k := (h_loc_23096 α (j + 1) k).2
    have : ((h_loc_23096 α (j + 1) k : ℝ)) ≤ h_loc_23096 α j k := by nlinarith
    exact_mod_cast this
  · exact (hc.bound_eq α j k).trans (ResidueLimits.scale_root_certificate_le_one r η k₀ α.2 j k)
  · exact le_antisymm ((hc.bound_eq α j k).trans_eq ((FiniteWeights_7.scale_root_affine_relation_system hN α.2).2.2.1 j k hj)) zero_le
  · by_cases hb : matrix_family_prime_weight_condition.admissible_scale_index η k
    · exact FiniteResidueFamilies_1.admissible_scale_index_bounds hN.inv_sq_pos hb
    · exact absurd (hc.index_compatibility α j k hb) eva_108

theorem sequence_decay_bound (hN : FiniteScaleParameters h η β r k₀) (hω : ∀ α, (h_loc_23096 α).AffineRelationSystem r 0 (matrix_sequence_bound_1.integer_scale η)) (x : AdmissibleScale Φ β r) :
    (root_certificate_at_admissible_scale (β := β) h η h_loc_23096 x).AffineRelationSystem r 0 (matrix_sequence_bound_1.integer_scale η) := by
  have h_loc_2816 := threshold_affine_relation hN (FiniteResidueFamilies_1.affine_system_of_integer_scale (hω x.1) hN.initial_index_nonpos (FiniteResidueFamilies_1.integer_scale_le_threshold hN.inv_sq_pos)) (Fin.is_le x.2)
  refine FiniteResidueFamilies_1.affine_relations_of_support h_loc_2816 fun j k eva_108 => ?_
  by_cases h0 : h_loc_23096 x.1 j k = 0
  · exact absurd (FiniteResidueFamilies_1.measure_weight_eq_zero_of_zero hN.h_pos h0) eva_108
  · exact (hω x.1).2.2.2 j k h0

theorem affine_relation_scale_family {σ : Type} {P : σ → RootEnumerationCertificate} {m : ℕ} {k₁ k₂ : ℤ} (θ : ℝ≥0) (hP : ∀ x, (P x).AffineRelationSystem m k₁ k₂)
    (x : σ) : (scale_root_certificates_1 θ P x).AffineRelationSystem m k₁ k₂ := by
  obtain ⟨ha, h1, hz, hs⟩ := hP x
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · exact min_le_min_right θ (ha k hj)
  · exact (min_le_left _ _).trans (h1 j k)
  · show min (P x j k) θ = 0
    rw [hz j k hj]
    exact min_eq_left zero_le
  · refine hs j k fun h0 => eva_108 ?_
    show min (P x j k) θ = 0
    rw [h0]
    exact min_eq_left zero_le

theorem root_certificate_of_admissible_scale (hN : FiniteScaleParameters h η β r k₀) (x : AdmissibleScale Φ β r) :
    (root_certificate_of_scale_2 (Φ := Φ) (β := β) (r := r) h η x).AffineRelationSystem r 0 (matrix_sequence_bound_1.integer_scale η) := by
  have h_loc_2816 := root_certificate_of_nonpos (Φ := Φ) hN.h_pos hN.inv_sq_pos hN.beta_condition hN.beta_le_one_twentieth hN.one_le_rank hN.initial_index_nonpos x
  refine FiniteResidueFamilies_1.affine_relations_of_support h_loc_2816 fun j k eva_108 => ?_
  by_cases hI : interval_index_condition h η β k
  · exact FiniteResidueFamilies_1.weight_index_bounds_1 hN hI
  · exact absurd (show root_certificate_of_scale_2 (Φ := Φ) (β := β) (r := r) h η x j k = 0 by
      unfold root_certificate_of_scale_2 projections_preserve_neg_eigenspace
      rw [if_neg hI]) eva_108

theorem iterated_measure_bound_mem_interval (hN : FiniteScaleParameters h η β r k₀) : 1 / 2 ≤ iterated_measure_bound β r ∧ iterated_measure_bound β r ≤ 1 := by
  have hβ := hN.beta_condition
  have hβ' := hN.beta_le_one_twentieth
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_rank
  have hW : 60 * (r : ℝ) / β ≤ coordinates_of_weight_operator β r := Nat.le_ceil _
  have hW' : 1200 * (r : ℝ) ≤ coordinates_of_weight_operator β r := by
    have : 1200 * (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      nlinarith
    linarith
  have hρ : (scale_threshold β r : ℝ) = coordinates_of_weight_operator β r + 2 * r := by
    unfold scale_threshold
    push_cast
    ring
  have h_ne_zero_699 : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
  have h_lt_112 : (0 : ℝ) < 3 * scale_threshold β r := by
    rw [hρ]
    linarith
  unfold iterated_measure_bound
  constructor
  · rw [le_div_iff₀ h_lt_112, hρ]
    nlinarith [mul_le_mul_of_nonneg_right hβ' h_ne_zero_699]
  · rw [div_le_one h_lt_112, hρ]
    nlinarith [mul_nonneg hβ.le h_ne_zero_699]

theorem admissible_root_weight_bound (hN : FiniteScaleParameters h η β r k₀) (h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate) :
    ∑ x : AdmissibleScale Φ β r, RootEnumerationCertificate.wt (root_certificate_at_admissible_scale (β := β) h η h_loc_23096 x) η r 0 (matrix_sequence_bound_1.integer_scale η) =
      (∑ l, (operator_coordinate_weight β r l : ℝ)) * ∑ α, RootEnumerationCertificate.wt (h_loc_23096 α) η r 0 (matrix_sequence_bound_1.integer_scale η) := by
  unfold RootEnumerationCertificate.wt
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [root_certificate_at_admissible_scale]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, coordinate_weight_sum_estimate hN, ← Finset.sum_mul, mul_assoc]

theorem admissible_scale_root_certificate (hN : FiniteScaleParameters h η β r k₀)
    (hc : matrix_family_prime_weight_condition.RootScaleBounds w sc h η β r Φ q q₁ h_loc_23096 k₀ D R o ν lo U δ δ₁ S Λ e) (x : AdmissibleScale Φ β r) (j : ℕ) (k : ℤ) :
    root_certificate_at_admissible_scale (β := β) h η h_loc_23096 x j k - (iterated_measure_bound β r).toNNReal = root_certificate_of_scale_2 (Φ := Φ) (β := β) (r := r) h η x j k := by
  have hθ : 0 ≤ iterated_measure_bound β r := le_trans (by norm_num) (iterated_measure_bound_mem_interval hN).1
  have e := (certificate_difference_to_nnreal hN (ω := h_loc_23096 x.1) (i := x.1.2)
    (fun j k => (hc.bound_eq x.1 j k).trans (ResidueLimits.scale_root_certificate_le_one r η k₀ x.1.2 j k))
    (fun j k hk => hc.index_eq_1 x.1 j k hk) (Fin.is_le x.2) j k).1
  rw [FiniteResidueFamilies_1.to_nnreal_sub_of_nonneg hθ] at e
  exact e

theorem admissible_measure_apply (hN : FiniteScaleParameters h η β r k₀) (x : AdmissibleScale Φ β r) (j : ℕ) (k : ℤ) :
    root_enumeration_of_admissible_scale (Φ := Φ) (β := β) (r := r) h η k₀ x j k - (iterated_measure_bound β r).toNNReal =
      root_certificate_of_scale_2 (Φ := Φ) (β := β) (r := r) h η x j k := by
  have hθ : 0 ≤ iterated_measure_bound β r := le_trans (by norm_num) (iterated_measure_bound_mem_interval hN).1
  have e := (certificate_difference_to_nnreal hN (ω := matrix_family_prime_weight_condition.exists_integral_adjoint_separator r x.1.2) (i := x.1.2) (fun j k => FiniteResidueFamilies_1.adjoint_separator_le_one _ j k)
    (fun j k _ => rfl) (Fin.is_le x.2) j k).2
  rw [FiniteResidueFamilies_1.to_nnreal_sub_of_nonneg hθ] at e
  exact e

theorem iterated_measure_root_certificate (hN : FiniteScaleParameters h η β r k₀)
    (hc : matrix_family_prime_weight_condition.RootScaleBounds w sc h η β r Φ q q₁ h_loc_23096 k₀ D R o ν lo U δ δ₁ S Λ e) :
    ∑ x : AdmissibleScale Φ β r, RootEnumerationCertificate.wt (scale_root_certificates_1 (iterated_measure_bound β r).toNNReal (root_certificate_at_admissible_scale (β := β) h η h_loc_23096) x) η r 0 (matrix_sequence_bound_1.integer_scale η) +
        ∑ x : AdmissibleScale Φ β r, RootEnumerationCertificate.wt (root_certificate_of_scale_2 (Φ := Φ) (β := β) (r := r) h η x) η r 0 (matrix_sequence_bound_1.integer_scale η) =
      ∑ x : AdmissibleScale Φ β r, RootEnumerationCertificate.wt (root_certificate_at_admissible_scale (β := β) h η h_loc_23096 x) η r 0 (matrix_sequence_bound_1.integer_scale η) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold RootEnumerationCertificate.wt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← add_mul, ← admissible_scale_root_certificate hN hc x j k]
  congr 1
  have : min (root_certificate_at_admissible_scale (β := β) h η h_loc_23096 x j k) (iterated_measure_bound β r).toNNReal +
      (root_certificate_at_admissible_scale (β := β) h η h_loc_23096 x j k - (iterated_measure_bound β r).toNNReal) = root_certificate_at_admissible_scale (β := β) h η h_loc_23096 x j k := by
    rw [add_comm]
    exact tsub_add_min
  exact_mod_cast this

theorem root_weight_at_log_scale (hN : FiniteScaleParameters h η β r k₀)
    (hc : matrix_family_prime_weight_condition.RootScaleBounds w sc h η β r Φ q q₁ h_loc_23096 k₀ D R o ν lo U δ δ₁ S Λ e) (α : Φ × Fin (r + 1)) :
    RootEnumerationCertificate.wt (h_loc_23096 α) η r 0 (matrix_sequence_bound_1.integer_scale η) = RootEnumerationCertificate.wt (h_loc_23096 α) η r 0 ⌈Real.log 1.9 / η⌉ := by
  unfold RootEnumerationCertificate.wt
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : Finset.Ico 0 (matrix_sequence_bound_1.integer_scale η) ⊆ Finset.Ico 0 ⌈Real.log 1.9 / η⌉ :=
    Finset.Ico_subset_Ico le_rfl (Int.ceil_mono (div_le_div_of_nonneg_right
      (Real.log_le_log (by norm_num) (by norm_num)) hN.inv_sq_pos.le))
  refine Finset.sum_subset hsub fun k hk hk' => ?_
  have hz : h_loc_23096 α j k = 0 := by
    by_contra eva_108
    have := (affine_relation_at_zero hN hc α).2.2.2 j k eva_108
    exact hk' (Finset.mem_Ico.2 ⟨this.1, this.2⟩)
  rw [hz]
  simp

theorem root_weight_bounds {P : RootEnumerationCertificate} {m : ℕ} (hη : 0 < η) (complex_coordinates : η ≤ 1 / 10 ^ 4) (hP : ∀ j k, P j k ≤ 1) :
    0 ≤ RootEnumerationCertificate.wt P η m 0 (matrix_sequence_bound_1.integer_scale η) ∧ RootEnumerationCertificate.wt P η m 0 (matrix_sequence_bound_1.integer_scale η) ≤ m := by
  refine ⟨Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _)
    (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))), ?_⟩
  exact matrix_family_prime_weight_condition.PrimeWeightCounts.weight_at_integer_scale_le P hP hη (le_of_le_of_eq complex_coordinates (by norm_num)) m

theorem coordinate_weight_le_add_one (hN : FiniteScaleParameters h η β r k₀) : ∑ l, (operator_coordinate_weight β r l : ℝ) ≤ coordinates_of_weight_operator β r + 1 := by
  have h1 : ∀ l : Fin (coordinates_of_weight_operator β r + 1), (operator_coordinate_weight β r l : ℝ) ≤ 1 := by
    intro l
    have hle : (coordinates_of_weight_operator β r - l + r : ℕ) ≤ scale_threshold β r := by
      unfold scale_threshold
      omega
    have hle' : ((coordinates_of_weight_operator β r - l + r : ℕ) : ℝ≥0) ≤ (scale_threshold β r : ℝ≥0) := by exact_mod_cast hle
    have hw : operator_coordinate_weight β r l ≤ 1 := div_le_one_of_le₀ hle' zero_le
    exact_mod_cast hw
  calc ∑ l, (operator_coordinate_weight β r l : ℝ) ≤ ∑ _l : Fin (coordinates_of_weight_operator β r + 1), (1 : ℝ) := Finset.sum_le_sum fun l _ => h1 l
    _ = coordinates_of_weight_operator β r + 1 := by simp

theorem dyadic_root_certificate_apply {h₀ : ℕ} (hN : FiniteScaleParameters h η β r k₀) (φ : Φ) (i : Fin (r + 1)) (l : Fin (coordinates_of_weight_operator β r + 1))
    (lv : Fin (2 ^ h₀)) :
    dyadic_root_certificates h₀ (root_certificate_of_scale_2 (Φ := Φ) (β := β) (r := r) h η) (((φ, i), l), lv) =
      RootEnumerationCertificate.exists_refined_invariant_approximation (fun k => dyadic_coordinate_index η β r h₀ (l, lv) k - i) := by
  exact FiniteIndexCriteria.dyadic_root_certificate_of_scale hN φ i l lv

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1
