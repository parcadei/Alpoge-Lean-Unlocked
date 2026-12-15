import P.PrimeLipschitzCriteria_M12104
import P.ShiftFiltrationBound_M65033
import P.AevalPreservesCongruence_M34102
import P.MaskedCoefficientBot_M86432
import P.DistNormalizeLeOfZero_M88122

open scoped NNReal
noncomputable section
namespace ExplicitBounds_1.PrimeCounting_1
open Ari_102 Ari_102.DenseRationalPlaceSystem MetricCone

private theorem sum_ioc_split (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
    Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

private theorem sum_ioc_add_right (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

private theorem shifted_step_apply_1 {A : DenseRationalPlaceSystem} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [number_field_zeta_condition.NumberFieldApproximationData.shift_filtration_step]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

private theorem filtration_step_sum_bound {A : DenseRationalPlaceSystem} {y : A.M.F} {R : ℕ}
    (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) (a : ℤ) (L : ℕ) (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ c, χ (y.step c) = (∫ c, χ ((number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
  set z := number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y
  set N := R + L + a.natAbs
  have hN : (N : ℤ) = R + L + |a| := by simp only [N, Nat.cast_add, Int.natCast_natAbs]
  have ha := abs_nonneg a
  have dependent_of_height_axioms := neg_abs_le a
  have hau := le_abs_self a
  rw [(hy.hei_100 (by omega : R ≤ N)).integral_step_eq_sum_1 χ h₀ h₁,
    ((number_field_zeta_condition.NumberFieldApproximationData.shift_filtration_bound a L hy).hei_100 (by omega : R + L ≤ N)).integral_step_eq_sum_1 χ h₀ h₁, hN]
  set M : ℤ := R + L + |a|
  have high : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℝ) < j := by exact_mod_cast (show (R : ℤ) < j by grind)
      rw [hy.exists_computable_growth_exponent.high _ hj, h₀]
  have below : ∑ i ∈ Finset.Ioc (-M) a, χ (z.step (i : ℝ)) =
      ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
    Finset.sum_congr rfl fun i hi => by simp [z, shifted_step_apply_1, (Finset.mem_Ioc.1 hi).2]
  have above : ∑ i ∈ Finset.Ioc a M, χ (z.step (i : ℝ)) =
      ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
    Finset.sum_congr rfl fun i hi => by
      simp [z, shifted_step_apply_1, not_le.2 (Finset.mem_Ioc.1 hi).1]
  have := sum_ioc_add_right (fun j => χ (y.step (j : ℝ))) a M L
  have := sum_ioc_split (fun i => χ (y.step (i : ℝ))) (by omega : -M ≤ a) (by omega : a ≤ M)
  have := sum_ioc_split (fun i => χ (y.step (i : ℝ))) (by omega : a ≤ a + L)
    (by omega : a + L ≤ M)
  have := sum_ioc_split (fun i => χ (y.step (i : ℝ))) (by omega : a + L ≤ M)
    (by omega : M ≤ M + L)
  have := sum_ioc_split (fun i => χ (z.step (i : ℝ))) (by omega : -M ≤ a) (by omega : a ≤ M)
  linarith

private theorem truncate_constant_filtration {A : DenseRationalPlaceSystem} (a c : ℝ) (k : ℝ≥0) :
    number_field_zeta_condition.NumberFieldApproximationData.com_108 a k (Mri_100.const c : A.M.F) = Mri_100.const (max (min c a) (c - k)) := by
  ext1
  funext t
  simp only [number_field_zeta_condition.NumberFieldApproximationData.shift_filtration_step, Mri_100.const_step]
  have hk : (0 : ℝ) ≤ k := k.coe_nonneg
  split_ifs <;> grind

theorem prime_residual_independence_condition_holds : prime_residual_independence_condition := by
  intro A d q n y R L a hn hfin outside_exceptional_primes hL
  have h_loc_19877 := filtration_step_sum_bound outside_exceptional_primes a L d.deg d.degree_bound_of_coordinates_mem d.degree_top_1
  have regroup_matrix_sum := filtration_step_sum_bound outside_exceptional_primes a L (fun S => A.local_subspace_mass q S n)
    (masked_coefficient_bot q n) (top_coeff_eq_zero_of_density_eq_zero q hn)
  set z := number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y
  have hz : A.type_a_weight_parity_condition z := hfin.sub_le_sub_of_step number_field_zeta_condition.NumberFieldApproximationData.comap_measure_bound
  have hm : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.mass
  have weight_sequence_bounds : ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => d.nonpos _ (hfin.2 _)
  refine ⟨hz, number_field_zeta_condition.NumberFieldApproximationData.shift_filtration_bound a L outside_exceptional_primes, ?_, ?_, fun P => ?_, ?_⟩
  · simp only [SubspaceDegree.D]
    linarith
  · have center : dist y (Mri_100.const (Mri_100.mul_volume_ball_le_lintegral_of_circle_average y)) = isi_100 y.exists_maximal_ideal_of_valuation := by
      have e := Mri_100.squared_distance_expansion hm y (Mri_100.mul_volume_ball_le_lintegral_of_circle_average y)
      rw [sub_self, zero_pow two_ne_zero, add_zero] at e
      exact (pow_left_inj₀ dist_nonneg (matrix_norm_nonneg _) two_ne_zero).1 e
    calc isi_100 z.exists_maximal_ideal_of_valuation
        ≤ dist z (Mri_100.const (max (min (Mri_100.mul_volume_ball_le_lintegral_of_circle_average y) (a : ℝ)) (Mri_100.mul_volume_ball_le_lintegral_of_circle_average y - (L : ℝ≥0)))) :=
          Mri_100.valuation_bound_le_dist_const hm _ _
      _ = dist z (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) (Mri_100.const (Mri_100.mul_volume_ball_le_lintegral_of_circle_average y) : A.M.F)) := by
          rw [truncate_constant_filtration]
      _ ≤ dist y (Mri_100.const (Mri_100.mul_volume_ball_le_lintegral_of_circle_average y)) := number_field_zeta_condition.NumberFieldApproximationData.comap_dist_le _ _
      _ = isi_100 y.exists_maximal_ideal_of_valuation := center
  · ext1
    funext c
    rw [DenseRationalPlaceSystem.map_to_residue_field_step, number_field_zeta_condition.NumberFieldApproximationData.shift_filtration_step, number_field_zeta_condition.NumberFieldApproximationData.shift_filtration_step]
    split_ifs <;> rfl
  · obtain ⟨c, hc, exists_integral_tuple_of_valuation_bounds⟩ := (Finset.Ioc a (a + L)).exists_max_image
      (fun j : ℤ => masked_submodule_weight d q n (y.step (j : ℝ))) ⟨a + L, by simp [hL]⟩
    refine ⟨c, (Finset.mem_Ioc.1 hc).1, (Finset.mem_Ioc.1 hc).2, ?_⟩
    have total := Finset.sum_le_card_nsmul _ _ _ exists_integral_tuple_of_valuation_bounds
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at total
    simp only [masked_submodule_weight, Finset.sum_add_distrib, ← Finset.mul_sum] at total
    simp only [prime_fiber_weight, masked_submodule_weight, SubspaceDegree.D]
    rw [eq_step_integral_of_vanishing q hz.1 hn, eq_step_integral_of_vanishing q hfin.1 hn, regroup_matrix_sum, mul_add]
    linarith

end ExplicitBounds_1.PrimeCounting_1
