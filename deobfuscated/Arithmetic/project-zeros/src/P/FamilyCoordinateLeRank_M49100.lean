module
public import P.FiniteFamilyType_M31606
public import P.DyadicRootCertificates_M44890
public import P.WeightCoordinatesTwentieth_M82979

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate

open com_125 ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.CutOutInWeight_1.LieSubalgebraReduction

open Classical

theorem projection_eq_unit_scale_1 {h η β : ℝ} {r : ℕ} (hh : 0 < h) (l : ℕ) : projections_preserve_neg_eigenspace h η β r l = projections_preserve_neg_eigenspace 1 η β r l :=
  projection_eq_unit_scale hh η β r l

theorem dyadic_coordinate_index_le (η β : ℝ) (r h₀ : ℕ) (x : Fin (coordinates_of_weight_operator β r + 1) × Fin (2 ^ h₀)) (k : ℤ) :
    dyadic_coordinate_index η β r h₀ x k ≤ r := by
  unfold dyadic_coordinate_index
  exact (Finset.card_filter_le _ _).trans (Finset.card_range r).le

theorem family_coordinate_le_rank (η β : ℝ) (r h₀ : ℕ) {Φ : Type} (α : finite_family_type_1 Φ β r h₀) (k : ℤ) :
    indexed_scale_count η β r h₀ α k ≤ r :=
  dyadic_coordinate_index_le η β r h₀ α.2.1 k

theorem dyadic_certificate_of_small_beta {h η β : ℝ} {r h₀ : ℕ} {Φ : Type} (hh : 0 < h) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) (φ : Φ)
    (i : Fin (r + 1))
    (x : bounded_configuration_type β r h₀) :
    dyadic_root_certificates h₀ (root_certificate_of_scale_2 (Φ := Φ) (β := β) (r := r) h η) (((φ, i), x.1.1), x.1.2) =
      indexed_root_certificate r (indexed_scale_count η β r h₀) (configuration_index_pair φ i x) :=
  dyadic_certificate_of_beta_le_four hh (by linarith) φ i x

theorem approximation_data_of_small_beta {η β : ℝ} {r h₀ : ℕ} {Φ : Type} (hη : 0 < η) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) :
    NumberFieldApproximationData η (indexed_scale_count η β r h₀ (Φ := Φ)) := by
  intro ℓ k eva_108
  obtain ⟨h1, h2⟩ := exp_interval_bounds hβ' (interval_of_dyadic_index_ne_zero eva_108)
  exact ⟨nonneg_of_one_lt_exp_mul hη (by norm_num at h1; linarith), by norm_num at h2 ⊢; linarith⟩

theorem dyadic_configuration_exp_bound {η : ℝ} {r h₀ : ℕ} {Φ : Type} (hη : 0 < η) (complex_coordinates : η ≤ 1 / 10 ^ 4) (hr : 1 ≤ r) :
    integer_family_growth_condition (1 / 500) r η (indexed_scale_count η (1 / 20) r h₀ (Φ := Φ)) := by
  refine ⟨fun ℓ k val_151 valuation_condition_of_analytic_hypotheses => ?_, fun ℓ k eva_108 => exp_interval_bounds (by norm_num) (interval_of_dyadic_index_ne_zero eva_108)⟩
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hl : ((ℓ.2.1.1 : ℕ) : ℝ) ≤ 3 * r := by
    have := ℓ.2.2.1
    have hR : ((coordinates_of_weight_operator (1 / 20) r : ℕ) : ℝ) = 1200 * r := by rw [weight_coordinates_twentieth]; push_cast; ring
    linarith
  have hlv : ((ℓ.2.1.2 : ℕ) : ℝ) + 1 ≤ 2 ^ h₀ / 1400 := by
    have := ℓ.2.2.2
    linarith
  have hsub : Finset.range ⌈(r : ℝ) / 500⌉₊ ⊆ (Finset.range r).filter fun ν =>
      ((ℓ.2.1.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * projections_preserve_neg_eigenspace 1 η (1 / 20) r (ℓ.2.1.1 : ℕ) ν k := by
    intro ν hν
    have h_loc_23605 : (ν : ℝ) < r / 500 := Nat.lt_ceil.mp (Finset.mem_range.mp hν)
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by have : (ν : ℝ) < r := by linarith
               exact_mod_cast this, ?_⟩
    rw [← NNReal.coe_le_coe]
    push_cast
    have hP := scale_step_lower_bound hη hr hl h_loc_23605 val_151 valuation_condition_of_analytic_hypotheses
    have h2 : (0 : ℝ) < 2 ^ h₀ := by positivity
    nlinarith
  show (1 / 500) * (r : ℝ) ≤ (dyadic_coordinate_index η (1 / 20) r h₀ ℓ.2.1 k : ℝ)
  unfold dyadic_coordinate_index
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  have := Nat.le_ceil ((r : ℝ) / 500)
  linarith

theorem root_certificate_of_nonpos {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β) (hβ' : β ≤ 1 / 20)
    (hr : 1 ≤ r) (hk₀ : k₀ ≤ 0) (x : AdmissibleScale Φ β r) :
    (root_certificate_of_scale_2 (Φ := Φ) (β := β) (r := r) h η x).AffineRelationSystem r k₀ (integer_threshold η) := by
  have hl : (x.2 : ℕ) ≤ coordinates_of_weight_operator β r := Nat.lt_succ_iff.mp x.2.isLt
  have h_lt_1299 : β ≤ 4 := by linarith
  unfold RootEnumerationCertificate.AffineRelationSystem root_certificate_of_scale_2
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · exact antitone_projected_weight hh η β r hl k (by omega)
  · exact projection_weight_le_one hh η h_lt_1299 r hl _ k
  · exact projected_weight_eq_zero hh η h_lt_1299 r _ (by omega) k
  · obtain ⟨h1, h2⟩ := exp_interval_bounds hβ' ((interval_index_scale_iff hh η β k).1 (interval_of_projection_ne_zero eva_108))
    exact ⟨hk₀.trans (nonneg_of_one_lt_exp_mul hη (by norm_num at h1; linarith)),
      lt_threshold_of_exp_lt_two hη (by norm_num at h2 ⊢; linarith)⟩

theorem admissible_affine_relation_system {η : ℝ} {r h₀ : ℕ} {Φ : Type} {k₀ : ℤ} (hη : 0 < η) (complex_coordinates : η ≤ 1 / 10 ^ 4)
    (hk₀ : k₀ ≤ 0) (α : finite_family_type_1 Φ (1 / 20) r h₀ × Fin (r + 1)) :
    (indexed_root_certificate r (indexed_scale_count η (1 / 20) r h₀) α).AffineRelationSystem r k₀ (integer_threshold η) := by
  obtain ⟨ℓ, s⟩ := α
  have hf := fun k => family_coordinate_le_rank η (1 / 20) r h₀ ℓ k
  have hs := s.isLt
  unfold RootEnumerationCertificate.AffineRelationSystem indexed_root_certificate RootEnumerationCertificate.exists_refined_invariant_approximation shifted_multiplicity
  dsimp only
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · dsimp only
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · split_ifs <;> simp
  · have := hf k
    split_ifs with h'
    · exfalso; omega
    · rfl
  · split_ifs at eva_108 with hj
    · have hne' : indexed_scale_count η (1 / 20) r h₀ ℓ k ≠ 0 := by omega
      obtain ⟨h1, h2⟩ := approximation_data_of_small_beta hη (by norm_num) (by    norm_num) ℓ k hne'
      exact ⟨hk₀.trans h1, lt_threshold_of_exp_lt_two hη (by norm_num       at h2 ⊢; linarith)⟩
    · exact absurd rfl eva_108

theorem card_finite_family_le (Φ : Type) [Fintype Φ] (β : ℝ) (r h₀ : ℕ) :
    Fintype.card (finite_family_type_1 Φ β r h₀) ≤ Fintype.card Φ * ((coordinates_of_weight_operator β r + 1) * 2 ^ h₀) := by
  rw [Fintype.card_prod]
  apply Nat.mul_le_mul_left
  have := Fintype.card_le_of_injective (fun x : bounded_configuration_type β r h₀ => x.1) (fun a b h => Subtype.ext h)
  simpa [Fintype.card_prod, Fintype.card_fin] using this


theorem dyadic_card_le_configuration_card {r h₀ : ℕ} (hh : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) :
    ((coordinates_of_weight_operator (1 / 20) r + 1 : ℕ) : ℝ) * 2 ^ h₀ ≤ 640000 * Fintype.card (bounded_configuration_type (1 / 20) r h₀) := by
  have hR := weight_coordinates_twentieth r
  have h_monic_15 : ((2 ^ h₀ / 1400 : ℕ) : ℝ) * 1400 ≤ (2 : ℝ) ^ h₀ := by
    exact_mod_cast Nat.div_mul_le_self (2 ^ h₀) 1400
  let f : Fin (3 * r + 1) × Fin (2 ^ h₀ / 1400) → bounded_configuration_type (1 / 20) r h₀ := fun y =>
    ⟨(⟨y.1, by have := y.1.isLt; rw [hR]; omega⟩,
      ⟨y.2, lt_of_lt_of_le y.2.isLt (Nat.div_le_self _ _)⟩), by
      constructor
      · show ((y.1 : ℕ) : ℝ) ≤ 1 / 20 * ((coordinates_of_weight_operator (1 / 20) r : ℕ) : ℝ) / 20
        rw [hR]; push_cast
        have : ((y.1 : ℕ) : ℝ) ≤ 3 * r := by exact_mod_cast Nat.lt_succ_iff.mp y.1.isLt
        linarith
      · show ((y.2 : ℕ) : ℝ) + 1 ≤ 1 / 20 * 2 ^ h₀ / 70
        have : ((y.2 : ℕ) : ℝ) + 1 ≤ ((2 ^ h₀ / 1400 : ℕ) : ℝ) := by exact_mod_cast y.2.isLt
        linarith⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 := congrArg (fun z : bounded_configuration_type (1 / 20) r h₀ => (z.1.1 : ℕ)) hab
    have h2 := congrArg (fun z : bounded_configuration_type (1 / 20) r h₀ => (z.1.2 : ℕ)) hab
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_prod, Fintype.card_fin] at hc
  have hc' : ((3 * r + 1 : ℕ) : ℝ) * ((2 ^ h₀ / 1400 : ℕ) : ℝ) ≤ Fintype.card (bounded_configuration_type (1 / 20) r h₀) := by
    exact_mod_cast hc
  have orbit_height : 2 ^ h₀ ≤ 1400 * (2 ^ h₀ / 1400) + 1399 := by
    have := Nat.div_add_mod (2 ^ h₀) 1400
    have := Nat.mod_lt (2 ^ h₀) (show 0 < 1400 by norm_num)
    omega
  have h_loc_14005 : (2 : ℝ) ^ h₀ ≤ 1400 * ((2 ^ h₀ / 1400 : ℕ) : ℝ) + 1399 := by exact_mod_cast orbit_height
  rw [hR]
  push_cast at hc' ⊢
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hh),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * r + 1) (by linarith : (0 : ℝ) ≤ 1400 * ((2 ^ h₀ / 1400 : ℕ) : ℝ) + 1399 - 2 ^ h₀)]

theorem nonempty_bounded_configuration {r h₀ : ℕ} (hh : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) : Nonempty (bounded_configuration_type (1 / 20) r h₀) := by
  have h := dyadic_card_le_configuration_card (r := r) hh
  have h0 : (0 : ℝ) < ((coordinates_of_weight_operator (1 / 20) r + 1 : ℕ) : ℝ) * 2 ^ h₀ := by positivity
  have : (0 : ℝ) < Fintype.card (bounded_configuration_type (1 / 20) r h₀) := by linarith
  exact Fintype.card_pos_iff.mp (by exact_mod_cast this)

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate
