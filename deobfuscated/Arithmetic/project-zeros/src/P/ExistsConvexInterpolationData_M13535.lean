module

public import P.IntegralLieMatrixRealization_M45919
public import P.MatrixSequenceEntryZero_M01872
public import P.LogPowMono_M01312
public import P.StepIncrementLeSq_M10210
public import P.RatioMultiplierMono_M87874

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

namespace PolynomialDeterminants

namespace PolynomialMatrixIndices

variable {A : DenseRationalPlaceSystem} {k : ℕ}

theorem rank_configuration_subspaces {b : ℕ} (U : Fin k → Fin (2 * b) → A.M.Sub Unit) :
    Fin_101.eta_100 (assemble_coordinate_subspaces U) = ∑ v, ∑ m, Fin_101.eta_100 (U v m) := by
  unfold assemble_coordinate_subspaces
  rw [Fin_101.product_dimension_eq_sum]
  simp only [weighted_atlas_transform.rank_direct_sum_eq_sum]

theorem sum_fin_two (f : Fin (2 * 1) → ℝ) : ∑ m, f m = f ⟨0, by norm_num⟩ + f ⟨1, by norm_num⟩ :=
  Fin.sum_univ_two f

def paired_model_subobjects (z : Fin k → A.M.F) : Fin k → Fin (2 * 1) → A.M.Sub Unit :=
  fun v m => if (m : ℕ) = 0 then ⊥ else (z v).step 0

def paired_submodule_family : Fin k → Fin (2 * 1) → A.M.Sub Unit :=
  fun _ m => if (m : ℕ) = 0 then ⊥ else ⊤

def coordinate_subspace_family (z : Fin k → A.M.F) : Fin k → Fin (2 * 1) → A.M.Sub Unit :=
  fun v m => (z v).step (((1 : ℕ) : ℝ) - m)

theorem block_subspace_one (z : Fin k → A.M.F) : paired_block_subspace z 1 = assemble_coordinate_subspaces (coordinate_subspace_family z) := rfl

theorem step_zero_rank_bounds (z : Fin k → A.M.F) :
    Fin_101.eta_100 (assemble_coordinate_subspaces (coordinate_subspace_family z)) = ∑ v, (Fin_101.eta_100 ((z v).step 1) + Fin_101.eta_100 ((z v).step 0)) ∧
    Fin_101.eta_100 (assemble_coordinate_subspaces (paired_model_subobjects z)) = ∑ v, Fin_101.eta_100 ((z v).step 0) ∧
    Fin_101.eta_100 (assemble_coordinate_subspaces (paired_submodule_family (A := A) (k := k))) = ∑ _v : Fin k, (1 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rank_configuration_subspaces]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sum_fin_two]
    simp [coordinate_subspace_family]
  · rw [rank_configuration_subspaces]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sum_fin_two]
    simp [paired_model_subobjects, Fin_101.bottom_weight_eq_zero]
  · rw [rank_configuration_subspaces]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sum_fin_two]
    simp [paired_submodule_family, Fin_101.bottom_weight_eq_zero, Fin_101.rank_top_eq_card, A.toNormalizedMeasureAction.mass]

theorem step_rank_le_one (y : A.M.F) (a : ℝ) : Fin_101.eta_100 (y.step a) ≤ 1 := by
  calc Fin_101.eta_100 (y.step a) ≤ Fin_101.eta_100 (⊤ : A.M.Sub Unit) := Fin_101.ratio_multiplier_mono le_top
    _ = 1 := by simp [Fin_101.rank_top_eq_card, A.toNormalizedMeasureAction.mass]

theorem exists_convex_interpolation_data (z : Fin k → A.M.F) (hz : ∀ v, A.type_a_weight_parity_condition (z v)) :
    (∀ v, Monotone (coordinate_subspace_family z v)) ∧ (∀ v, Monotone (paired_model_subobjects z v)) ∧ (∀ v, Monotone (paired_submodule_family (A := A) (k := k) v)) ∧
    (∀ v m, paired_model_subobjects z v m ≤ coordinate_subspace_family z v m) ∧ (∀ v m, paired_model_subobjects z v m ≤ paired_submodule_family (A := A) (k := k) v m) ∧
    (∀ v m, A.GeneratedSublattice (coordinate_subspace_family z v m)) ∧ (∀ v m, A.GeneratedSublattice (paired_model_subobjects z v m)) ∧ (∀ v m, A.GeneratedSublattice (paired_submodule_family (A := A) (k := k) v m)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v m m' h
    show (z v).step _ ≤ (z v).step _
    apply (z v).anti
    have : ((m : ℕ) : ℝ) ≤ ((m' : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  · intro v m m' h
    have h' : (m : ℕ) ≤ m' := h
    simp only [paired_model_subobjects]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  · intro v m m' h
    have h' : (m : ℕ) ≤ m' := h
    simp only [paired_submodule_family]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  · intro v m
    simp only [paired_model_subobjects, coordinate_subspace_family]
    split_ifs with h1
    · exact bot_le
    · apply (z v).anti
      have : (1 : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h1
      push_cast
      linarith
  · intro v m
    simp only [paired_model_subobjects, paired_submodule_family]
    split_ifs
    · exact le_rfl
    · exact le_top
  · intro v m
    exact (hz v).2 _
  · intro v m
    simp only [paired_model_subobjects]
    split_ifs
    · exact DenseRationalPlaceSystem.generated_sublattice_bot_1
    · exact (hz v).2 _
  · intro v m
    simp only [paired_submodule_family]
    split_ifs
    · exact DenseRationalPlaceSystem.generated_sublattice_bot_1
    · exact DenseRationalPlaceSystem.generated_sublattice_top_1

end PolynomialMatrixIndices

open PolynomialMatrixIndices

theorem exists_uniform_integral_filtration_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (k : ℕ) (node : Fin k → ℤ) (H R : ℕ)
    (z : Fin k → A.M.F), Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → (∀ v, A.type_a_weight_parity_condition (z v)) →
    (∀ v, is_bounded_integral_filtration (z v) R) →
      subspace_weight node d 1 (paired_block_subspace z 1) ≤ C * k * Real.log (2 * H) * ∑ v, isi_100 (z v) ^ 2 + C * scaled_observable_preserves_invariant_tensors (6 * k) := by
  obtain ⟨C0, analytic_geometry⟩ := weighted_fibre_sum_difference
  refine ⟨2 * max C0 0, by positivity, fun A d k node H R z hinj hH ind_103 hz hR => ?_⟩
  have h_le_7456 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have exh_100 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have exists_homogeneous_specialization : 0 ≤ scaled_observable_preserves_invariant_tensors (6 * k) := reciprocal_integral_bound_nonneg _
  have h_loc_24617 : 0 ≤ max C0 0 := le_max_right _ _
  have h_ne_zero_802 : C0 ≤ max C0 0 := le_max_left _ _
  obtain ⟨h_loc_8925, hmM, h_le_1496, h_le_3549, h_loc_10168, h_loc_23872, h_mem_1975, hwB⟩ := exists_convex_interpolation_data z hz
  have h1 := analytic_geometry A d k node H 1 (coordinate_subspace_family z) (paired_model_subobjects z) hinj hH ind_103 le_rfl h_loc_8925 hmM h_le_3549 h_loc_23872 h_mem_1975
  have h2 := analytic_geometry A d k node H 1 (paired_submodule_family (A := A)) (paired_model_subobjects z) hinj hH ind_103 le_rfl h_le_1496 hmM h_loc_10168 hwB h_mem_1975
  have h0 : subspace_weight node d 1 (assemble_coordinate_subspaces (paired_submodule_family (A := A) (k := k))) = 0 := degree_two_coordinate_flag_zero node d hinj
  obtain ⟨lift_of_bounded_product, exists_uniform_length_of_degree_growth, h_le_5680⟩ := step_zero_rank_bounds z
  rw [lift_of_bounded_product, exists_uniform_length_of_degree_growth] at h1
  rw [h_le_5680, exists_uniform_length_of_degree_growth] at h2
  have hA : ∑ v, (Fin_101.eta_100 ((z v).step 1) + Fin_101.eta_100 ((z v).step 0)) - ∑ v, Fin_101.eta_100 ((z v).step 0) =
      ∑ v, Fin_101.eta_100 ((z v).step 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hB : ∑ _v : Fin k, (1 : ℝ) - ∑ v, Fin_101.eta_100 ((z v).step 0) = ∑ v, (1 - Fin_101.eta_100 ((z v).step 0)) := by
    rw [← Finset.sum_sub_distrib]
  rw [hA] at h1
  rw [hB] at h2
  simp only [Nat.cast_one, mul_one] at h1 h2
  have h_loc_21736 := (abs_le.1 h1).2
  have h2' := (abs_le.1 h2).1
  rw [h0] at h2'
  have ha : 0 ≤ ∑ v, Fin_101.eta_100 ((z v).step 1) := Finset.sum_nonneg fun v _ => Fin_101.subspace_measure_nonneg_1 _
  have hb : 0 ≤ ∑ v, (1 - Fin_101.eta_100 ((z v).step 0)) :=
    Finset.sum_nonneg fun v _ => by linarith [step_rank_le_one (z v) 0]
  have hD : ∑ v, Fin_101.eta_100 ((z v).step 1) + ∑ v, (1 - Fin_101.eta_100 ((z v).step 0)) ≤ ∑ v, isi_100 (z v) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have := IntegrableBounds.step_increment_le_sq (hR v)
    linarith
  have hN : 0 ≤ ∑ v, isi_100 (z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hK : C0 * k * Real.log (2 * H) ≤ max C0 0 * k * Real.log (2 * H) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_ne_zero_802 hk) exh_100
  have hK0 : 0 ≤ max C0 0 * k * Real.log (2 * H) := by positivity
  have e1 := mul_le_mul_of_nonneg_left hK (add_nonneg ha hb)
  have e2 := mul_le_mul_of_nonneg_right hD hK0
  have spe_100 := mul_le_mul_of_nonneg_right h_ne_zero_802 exists_homogeneous_specialization
  have finite_prime_condition_of_max_valuation_diff := mul_nonneg hN hK0
  rw [block_subspace_one]
  nlinarith [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, h_loc_21736, h2']

end PolynomialDeterminants

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
