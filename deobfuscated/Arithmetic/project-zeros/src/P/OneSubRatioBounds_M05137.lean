module

public import P.DiscretizedProfile_M23841

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace reindexed_fiber_set

theorem refined_approximation_weight_le_one (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation g) h η j μ ≤ 1 := by
  unfold RootEnumerationCertificate.concatenate_intervals RootEnumerationCertificate.exists_refined_invariant_approximation
  split_ifs <;> simp

theorem local_weight_apply {N n : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (t : Fin N) (j : ℕ) (μ : ℝ) :
    (local_weight_1 (n := n) f h η t j μ : ℝ) ≤ n := by
  have hle : local_weight_1 (n := n) f h η t j μ ≤ (n : ℝ≥0) := by
    unfold local_weight_1
    rw [Finset.sum_apply, Finset.sum_apply]
    calc _ ≤ ∑ h_arg_11156 : Fin n, (1 : ℝ≥0) := Finset.sum_le_sum fun k' _ => refined_approximation_weight_le_one _ _ _ _ _
      _ = n := by simp
  exact_mod_cast hle

theorem coordinate_weight_zero_or_one {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (β : Fin N × Fin n × Fin M) (j : ℕ) (μ : ℝ) :
    coordinate_weight_family f h η β j μ = 0 ∨ coordinate_weight_family f h η β j μ = 1 := by
  unfold coordinate_weight_family RootEnumerationCertificate.concatenate_intervals RootEnumerationCertificate.exists_refined_invariant_approximation
  split_ifs <;> simp

theorem coordinate_weight_support_3 {N n M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (h_mem_156 : ∀ t, integer_count_condition β₀ η n (f t))
    (hh : 0 < h) (hη : 0 < η) (β : Fin N × Fin n × Fin M) {j : ℕ} {μ : ℝ} (eva_108 : coordinate_weight_family f h η β j μ ≠ 0) :
    h < μ ∧ μ ≤ h * Real.exp β₀ := by
  by_cases hμ : 0 < μ
  swap
  · exact absurd (by simp [coordinate_weight_family, RootEnumerationCertificate.concatenate_intervals, hμ]) eva_108
  by_cases hj : j < f β.1 (⌈Real.log (μ / h) / η⌉ - 1) - β.2.1
  swap
  · exact absurd (by simp [coordinate_weight_family, RootEnumerationCertificate.concatenate_intervals, RootEnumerationCertificate.exists_refined_invariant_approximation, hμ, hj]) eva_108
  have hf : f β.1 (⌈Real.log (μ / h) / η⌉ - 1) ≠ 0 := by omega
  obtain ⟨hK0, h_loc_2817⟩ := (h_mem_156 β.1).2 _ hf
  have hx0 : 0 < Real.log (μ / h) / η := Int.ceil_pos.1 (by omega)
  have exh_100 : Real.log (μ / h) = Real.log (μ / h) / η * η := by field_simp
  have h_loc_8422 : Real.log (μ / h) ≤ β₀ := by
    have h1 : (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) = (⌈Real.log (μ / h) / η⌉ : ℝ) := by push_cast; ring
    rw [h1] at h_loc_2817
    rw [exh_100]
    exact le_trans (mul_le_mul_of_nonneg_right (Int.le_ceil _) hη.le) h_loc_2817
  constructor
  · by_contra hle
    push_neg at hle
    have h2 : Real.log (μ / h) ≤ 0 := Real.log_nonpos (div_nonneg hμ.le hh.le) ((div_le_one hh).2 hle)
    have h3 : 0 < Real.log (μ / h) / η * η := mul_pos hx0 hη
    linarith
  · have h2 : μ / h ≤ Real.exp β₀ := by
      rw [← Real.log_le_iff_le_exp (div_pos hμ hh)]
      exact h_loc_8422
    rwa [div_le_iff₀ hh, mul_comm] at h2

theorem one_sub_ratio_bounds {β₀ h μ : ℝ} (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h) (h1 : h < μ) (h2 : μ ≤ h * Real.exp β₀) :
    (32 / 100 : ℝ) ≤ 1 - 2 * μ / (3 * h) ∧ 1 - 2 * μ / (3 * h) ≤ 1 / 3 := by
  have he : Real.exp β₀ ≤ Real.exp (1 / 100) := Real.exp_le_exp.2 hβ₀
  have intertwine_transformed_operator : Real.exp (1 / 100) < 1 / (1 - 1 / 100) :=
    Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
  have hr : μ / h ≤ 100 / 99 := by
    rw [div_le_iff₀ hh]
    have : Real.exp β₀ ≤ 100 / 99 := by norm_num at intertwine_transformed_operator; linarith
    nlinarith
  have hr1 : 1 < μ / h := (one_lt_div hh).2 h1
  have heq : 2 * μ / (3 * h) = 2 / 3 * (μ / h) := by field_simp
  rw [heq]
  constructor <;> linarith

theorem slice_eq_one_of_threshold {D : ℕ} {Θ : ℝ} (hΘ : 0 < Θ) (hD : 0 < D) {a : ℕ → ℝ → ℝ≥0} {α j : ℕ} {μ x : ℝ}
    (ha : x ≤ (a j μ : ℝ)) (hα : ((α : ℝ) + 1) * Θ / D ≤ x) : slice D Θ a α j μ = 1 := by
  have h_loc_9630 : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 : (α : ℝ) + 1 ≤ D * a j μ / Θ := by
    rw [le_div_iff₀ hΘ]
    rw [div_le_iff₀ h_loc_9630] at hα
    nlinarith
  unfold slice
  apply min_eq_left
  rw [← Real.toNNReal_one]
  exact Real.toNNReal_le_toNNReal (by linarith)

theorem slice_zero_of_le_threshold {D : ℕ} {Θ : ℝ} (hΘ : 0 < Θ) (hD : 0 < D) {a : ℕ → ℝ → ℝ≥0} {α j : ℕ} {μ x : ℝ}
    (ha : (a j μ : ℝ) ≤ x) (hα : x ≤ (α : ℝ) * Θ / D) : slice D Θ a α j μ = 0 := by
  have h_loc_9630 : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 : D * a j μ / Θ ≤ α := by
    rw [div_le_iff₀ hΘ]
    rw [le_div_iff₀ h_loc_9630] at hα
    nlinarith
  unfold slice
  rw [Real.toNNReal_of_nonpos (by linarith)]
  simp

end reindexed_fiber_set

section FiniteIndexData_1

variable {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}

theorem coordinate_weight_slice_bound (h_mem_156 : ∀ t, integer_count_condition β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h) (hη : 0 < η)
    {r : ℕ} (hr : r = 50 * k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (hi : 4 * (i : ℕ) ≤ r)
    {D : ℕ} {Θ : ℝ} (hΘ : 0 < Θ) (hD : 0 < D) (α : ℕ) (hα : 22 * (k : ℝ) ≤ α * Θ / D)
    (hα' : (α + 1) * Θ / D ≤ 29 * (k : ℝ)) :
    slice D Θ (indexed_sign_order (n := k) f h η r h β i) α = coordinate_weight_family f h η β := by
  funext j μ
  have hr' : (r : ℝ) = 50 * k := by exact_mod_cast hr
  have hi' : 4 * ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast hi
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases reindexed_fiber_set.coordinate_weight_zero_or_one f h η β j μ with hb | hb
  · rw [hb]
    refine reindexed_fiber_set.slice_zero_of_le_threshold hΘ hD (x := 22 * k) ?_ hα
    simp only [indexed_sign_order, sign_order_of_profiles, hb, mul_zero, add_zero]
    exact (reindexed_fiber_set.local_weight_apply f h η β.1 j μ).trans (by linarith)
  · rw [hb]
    refine reindexed_fiber_set.slice_eq_one_of_threshold hΘ hD (x := 29 * k) ?_ hα'
    obtain ⟨hμ1, h_le_8774⟩ := reindexed_fiber_set.coordinate_weight_support_3 h_mem_156 hh hη β (by rw [hb]; exact one_ne_zero)
    obtain ⟨hc1, -⟩ := reindexed_fiber_set.one_sub_ratio_bounds hβ₀ hh hμ1 h_le_8774
    simp only [indexed_sign_order, sign_order_of_profiles, hb, mul_one, NNReal.coe_add]
    have hρ : 25 / 2 * (k : ℝ) ≤ ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i := by
      unfold ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation
      linarith
    have hm := mul_le_mul hc1 hρ (by positivity) (by linarith)
    have hT : 29 * (k : ℝ) ≤ (((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i).toNNReal : ℝ) := by
      rw [Real.coe_toNNReal']
      apply le_max_of_le_left
      linarith
    have hc : (0 : ℝ) ≤ (local_weight_1 (n := k) f h η β.1 j μ : ℝ) := NNReal.coe_nonneg _
    linarith

theorem indexed_coordinate_slice_estimate (h_mem_156 : ∀ t, integer_count_condition β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h) (hη : 0 < η)
    {r : ℕ} (hr : r = 50 * k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (hi : 4 * (i : ℕ) ≤ r)
    {D : ℕ} {Θ : ℝ} (hΘ : 0 < Θ) (hD : 0 < D) (α : ℕ) (hα : 22 * (k : ℝ) ≤ α * Θ / D) :
    slice D Θ (indexed_sign_order (n := k) f h η r h β (Fin.rev i)) α = 0 := by
  funext j μ
  simp only [Pi.zero_apply]
  have hr' : (r : ℝ) = 50 * k := by exact_mod_cast hr
  have hi' : 4 * ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast hi
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcc := reindexed_fiber_set.local_weight_apply (n := k) f h η β.1 j μ
  refine reindexed_fiber_set.slice_zero_of_le_threshold hΘ hD (x := 22 * k) ?_ hα
  rcases reindexed_fiber_set.coordinate_weight_zero_or_one f h η β j μ with hb | hb
  · simp only [indexed_sign_order, sign_order_of_profiles, hb, mul_zero, add_zero]
    linarith
  · obtain ⟨hμ1, h_le_8774⟩ := reindexed_fiber_set.coordinate_weight_support_3 h_mem_156 hh hη β (by rw [hb]; exact one_ne_zero)
    obtain ⟨hc1, -⟩ := reindexed_fiber_set.one_sub_ratio_bounds hβ₀ hh hμ1 h_le_8774
    simp only [indexed_sign_order, sign_order_of_profiles, hb, mul_one, NNReal.coe_add]
    have hir : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.2
    have h_loc_12697 : (((Fin.rev i : Fin (r + 1)) : ℕ) : ℝ) = r - i := by
      rw [Fin.val_rev, show r + 1 - ((i : ℕ) + 1) = r - (i : ℕ) by omega, Nat.cast_sub hir]
    have hρ : ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r (Fin.rev i) ≤ -(25 / 2 * (k : ℝ)) := by
      unfold ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation
      rw [h_loc_12697]
      linarith
    have h_lt_505 : ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r (Fin.rev i) ≤ 0 := by linarith
    have hm : (1 - 2 * μ / (3 * h)) * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r (Fin.rev i) ≤ 32 / 100 * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r (Fin.rev i) := by
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hc1) h_lt_505
      nlinarith
    have hT : (((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r (Fin.rev i)).toNNReal : ℝ) ≤ 21 * k := by
      rw [Real.coe_toNNReal']
      exact max_le (by linarith) (by positivity)
    linarith

open Classical in
def threshold_index_pairs (k r D : ℕ) (Θ : ℝ) : Finset (Fin (r + 1) × Fin D) :=
  Finset.univ.filter fun x => 4 * (x.1 : ℕ) ≤ r ∧ 22 * (k : ℝ) ≤ (x.2 : ℕ) * Θ / D ∧
    ((x.2 : ℕ) + 1) * Θ / D ≤ 29 * (k : ℝ)

theorem card_compl_threshold_pairs_le {r D : ℕ} (hk : 1 ≤ k) (hr : r = 50 * k) (hD : 2 ^ 10 ≤ D) :
    (Finset.univ \ threshold_index_pairs k r D (64 * k)).card ≤ 60 * (threshold_index_pairs k r D (64 * k)).card := by
  classical
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hD0 : 0 < D := by omega
  have h_loc_9630 : (0 : ℝ) < D := by exact_mod_cast hD0
  have hhi : 29 * D / 64 ≤ D := by omega
  let g1 : Fin (r / 4 + 1) → Fin (r + 1) := fun a => ⟨a, by have := a.isLt; omega⟩
  let g2 : Fin (29 * D / 64 - (22 * D + 63) / 64) → Fin D :=
    fun b => ⟨(22 * D + 63) / 64 + b, by have := b.isLt; omega⟩
  have hg1 : Function.Injective g1 := fun a b hab => Fin.ext (by simpa [g1] using congrArg Fin.val hab)
  have hg2 : Function.Injective g2 := fun a b hab => Fin.ext (by
    have := congrArg Fin.val hab
    simp only [g2] at this
    omega)
  have hsub : (Finset.univ.image g1) ×ˢ (Finset.univ.image g2) ⊆ threshold_index_pairs k r D (64 * k) := by
    rintro ⟨x1, deformed_anticommutator⟩ hx
    simp only [Finset.mem_product, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hx
    simp only [threshold_index_pairs, Finset.mem_filter, Finset.mem_univ, true_and]
    have hb := b.isLt
    refine ⟨?_, ?_, ?_⟩
    · show 4 * (a : ℕ) ≤ r
      have := a.isLt
      omega
    · show 22 * (k : ℝ) ≤ (((22 * D + 63) / 64 + b : ℕ) : ℝ) * (64 * k) / D
      rw [le_div_iff₀ h_loc_9630]
      have h1 : 22 * D ≤ 64 * ((22 * D + 63) / 64 + b) := by omega
      have h2 : (22 * D : ℝ) ≤ 64 * (((22 * D + 63) / 64 + b : ℕ) : ℝ) := by exact_mod_cast h1
      nlinarith
    · show ((((22 * D + 63) / 64 + b : ℕ) : ℝ) + 1) * (64 * k) / D ≤ 29 * k
      rw [div_le_iff₀ h_loc_9630]
      have h1 : 64 * ((22 * D + 63) / 64 + b + 1) ≤ 29 * D := by omega
      have h2 : 64 * ((((22 * D + 63) / 64 + b : ℕ) : ℝ) + 1) ≤ 29 * D := by exact_mod_cast h1
      nlinarith
  have hK : (r / 4 + 1) * (29 * D / 64 - (22 * D + 63) / 64) ≤ (threshold_index_pairs k r D (64 * k)).card := by
    have := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_image_of_injective _ hg1, Finset.card_image_of_injective _ hg2,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at this
    exact this
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  have h1 : 256 * D ≤ 61 * (64 * (29 * D / 64 - (22 * D + 63) / 64)) := by omega
  have hR : r + 1 ≤ 4 * (r / 4 + 1) := by omega
  generalize (threshold_index_pairs k r D (64 * k)).card = K at hK ⊢
  generalize r / 4 + 1 = R at hK hR
  generalize 29 * D / 64 - (22 * D + 63) / 64 = A at hK h1
  have e1 := Nat.mul_le_mul_right D hR
  have e2 := Nat.mul_le_mul_left (4 * R) h1
  have spe_100 : (r + 1) * D ≤ 61 * K := by nlinarith
  generalize (r + 1) * D = T at spe_100 ⊢
  omega

end FiniteIndexData_1

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
