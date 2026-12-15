module
public import P.FiniteCoordinateAction_M81204
public import P.LocalComponentLifting_M51577
import P.ModularEstimateOfDomination_M58996
import P.DistLeOfObservableFamilyClose_M80661
import P.EntropyLeOfObservable_M67268
import P.PrimePowerLiftConditionReindex_M74183
import P.ExistsUniformTraceBound_M17797
import P.EventFunctionalMono_M01722
import P.UniformCriterionIffCongruent_M26108
import P.FiniteCoordinateStabilizerFinite_M94947
import P.FinitePolynomialSystemEstimate_M25480
import P.EventuallyNormSubFderivLeSecondVariabl_M49789
import P.MatrixFamilyPairingComm_M10674
import P.ExistsIterateStablePrimeSubset_M08252

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

def theta_measure_condition (S : DerivationEmbeddingInvariance D) (n : ℕ) (I₀ : Finset prime_measure_index) (E : Fin 2 → characteristic_locus → ZMod (p ^ n)) (η ϱ : ℝ) : Prop :=
  ∀ a c : ℕ → ℝ → ℝ≥0, nonnegative_function_family_bound n a → nonnegative_function_family_bound n c → (∀ i μ, (a i μ : ℝ) ≤ ϱ) → (∀ i μ, (c i μ : ℝ) ≤ ϱ) →
    ∀ v : ℤ, measure_threshold_condition I₀ η (sum_filtration_increments S n a (fun o => E 0 o + (v : ZMod (p ^ n)) * E 1 o) ⊞₂ sum_filtration_increments S n c (E 1))

theorem nonempty_closed_convex_closed_ball {X : Type*} [MetricSpace X] [Had_100 X] (x : X) {r : ℝ} (hr : 0 ≤ r) :
    Had_100.NonemptyClosedConvexSet (Metric.closedBall x r) := by
  refine ⟨Metric.isClosed_closedBall, ?_, ⟨x, Metric.mem_closedBall_self hr⟩⟩
  intro y hy z hz t ht
  rw [Metric.mem_closedBall] at hy hz ⊢
  have h := Had_100.dist_sq_geodesic_le y z x ht
  have hy2 : dist x y ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hy 2
  have hz2 : dist x z ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hz 2
  have exc_101 : 0 ≤ t := ht.1
  have mem_base_of_mem_dvr_localizations : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hm : 0 ≤ t * (1 - t) * dist y z ^ 2 := mul_nonneg (mul_nonneg exc_101 mem_base_of_mem_dvr_localizations) (sq_nonneg _)
  have hsq : dist x (Had_100.exists_iterate_stable_prime_subset y z t) ^ 2 ≤ r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hy2 mem_base_of_mem_dvr_localizations, mul_le_mul_of_nonneg_left hz2 exc_101]
  rw [dist_comm]
  exact (pow_le_pow_iff_left₀ dist_nonneg hr two_ne_zero).1 hsq

theorem entropy_le_binary_entropy_add {n : ℕ} {Isr_100 : characteristic_locus → ZMod (p ^ n)} (hD : Loc Isr_100) {τ : ℝ} (hτ : τ ≤ 1 / 8)
    (hq : thi_100 (fun o => Isr_100 o ≠ 0) ≤ 4 * τ) :
    H Isr_100 ≤ Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p) := by
  have h := entropy_le_bin_entropy_add_mul_log hD (0 : ZMod (p ^ n))
  have tan_101 : 0 ≤ thi_100 (fun o => Isr_100 o ≠ 0) := ResidueSums.frame_weight_nonneg _
  have hcard : Real.log (Fintype.card (ZMod (p ^ n)) : ℝ) = n * Real.log p := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have hmono : Real.binEntropy (thi_100 fun o => Isr_100 o ≠ 0) ≤ Real.binEntropy (4 * τ) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨tan_101, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩ hq
  have exh_100 : 0 ≤ (n : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  rw [hcard] at h
  nlinarith [mul_le_mul_of_nonneg_right hq exh_100]

theorem prime_power_residue_error_bound (S : DerivationEmbeddingInvariance D) {n : ℕ} {I₀ : Finset prime_measure_index} {V : Fin 2 → characteristic_locus → ℤ}
    (hV : ∀ i, DependsOn (V i) (I₀ : Set prime_measure_index)) {E : Fin 2 → characteristic_locus → ZMod (p ^ n)} {τ : ℝ} (hE : prime_power_residue_condition_1 τ E V)
    (hτ : τ ≤ 1 / 8) {ϱ : ℝ} (h_loc_1054 : 0 ≤ ϱ) :
    theta_measure_condition S n I₀ E (8 * ϱ * Real.sqrt (Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p))) ϱ := by
  unfold theta_measure_condition
  intro a c ha hc hab hcb v
  have h_loc_892 : (fun o α => E α o) = fun o α => ![E 0, E 1] α o := by
    funext o α; fin_cases α <;> rfl
  have hP : siegel_uniformization_1 (exi_114 (E 0) (E 1)) := uniformization_pair_of_ne.1 (h_loc_892 ▸ hE.1)
  set L : characteristic_locus → ZMod (p ^ n) := fun o => E 0 o + (v : ZMod (p ^ n)) * E 1 o with h_loc_21268
  have hL : siegel_uniformization_1 L := (hP.siegel_uniformization_add_right_function fun y => (v : ZMod (p ^ n)) * y).exists_level_three_translate
  have number_field_polynomial_4 : siegel_uniformization_1 (E 1) := hP.snd
  set B := Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p)
  have h_loc_5433 : ((ϱ.toNNReal : ℝ≥0) : ℝ) = ϱ := Real.coe_toNNReal _ h_loc_1054
  have h_le_4907 : 0 ≤ τ := le_trans (ResidueSums.frame_weight_nonneg _) (hE.2 0)
  have h_mem_798 : ∀ α, Loc (E α) := fun α => Loc.comp hE.1.1 (fun e : Fin 2 → ZMod (p ^ n) => e α)
  have homogeneous_component_mem_move : ∀ g : residue_coordinate_space, prime_power_lift_condition_reindex g (fin_110 I₀) = fin_110 I₀ → ∀ α,
      thi_100 (fun o => E α o ≠ prime_power_lift_condition_reindex g (E α) o) ≤ 2 * τ := by
    intro g hg α
    have h_loc_3394 : prime_power_lift_condition_reindex g (V α) = V α := FiniteSetMeasure.reindex_fixed_of_fixed (FiniteSetMeasure.trace_bound_observable_of_projection (hV α)) hg
    have hV' : ∀ o, V α (g.1.symm o) = V α o := fun o => congrFun h_loc_3394 o
    have hloc : Loc (fun o => E α o ≠ derivation_residue_set (p ^ n) (V α) o) :=
      ResidueSums.loc_map_two (h_mem_798 α) ⟨I₀, hV α⟩ (fun x y => x ≠ (y : ZMod (p ^ n)))
    have hC : thi_100 (fun o => prime_power_lift_condition_reindex g (E α) o ≠ derivation_residue_set (p ^ n) (V α) o) =
        thi_100 (fun o => E α o ≠ derivation_residue_set (p ^ n) (V α) o) := by
      rw [← frame_matrix_reindex_eq g hloc]
      congr 1
      funext o
      simp only [prime_power_lift_condition_reindex, Function.comp_apply, derivation_residue_set, hV']
    calc thi_100 (fun o => E α o ≠ prime_power_lift_condition_reindex g (E α) o)
        ≤ thi_100 (fun o => E α o ≠ derivation_residue_set (p ^ n) (V α) o) + thi_100 (fun o => prime_power_lift_condition_reindex g (E α) o ≠ derivation_residue_set (p ^ n) (V α) o) :=
          ResidueSums.measure_le_add_of_cover fun o h1 h2 h3 => h3 ((not_not.1 h1).trans (not_not.1 h2).symm)
      _ ≤ 2 * τ := by rw [hC]; linarith [hE.2 α]
  have orbit_height : ∀ {b : ℕ → ℝ → ℝ≥0}, nonnegative_function_family_bound n b → (∀ i μ, (b i μ : ℝ) ≤ ϱ) →
      ∀ {F F' : characteristic_locus → ZMod (p ^ n)}, siegel_uniformization_1 F → siegel_uniformization_1 F' → thi_100 (fun o => F o - F' o ≠ 0) ≤ 4 * τ →
      dist (sum_filtration_increments S n b F) (sum_filtration_increments S n b F') ≤ 4 * ϱ * √B := by
    intro b hb h_arg_8347 F F' hF hF' hq
    have hle : Le (sum_filtration_increments S n b) fun E => ϱ.toNNReal • witt_lift_matrix_condition W E :=
      Cone.filtration_increments_le S hb fun μ _ => by
        rw [← NNReal.coe_le_coe, h_loc_5433]; exact h_arg_8347 0 μ
    have h := dist_le_of_observable_family_close (Cone.equivariant_sum_filtration_increments S hb).eqv (valuation_le_iff_inv_mul_mem_comap.1 hle) hF hF'
    have hloc : Loc (fun o => F o - F' o) := ResidueSums.loc_map_two hF.1 hF'.1 (fun x y => x - y)
    have hH : √(H fun o => F o - F' o) ≤ √B := Real.sqrt_le_sqrt (entropy_le_binary_entropy_add hloc hτ hq)
    rw [h_loc_5433] at h
    have := mul_le_mul_of_nonneg_left hH (by linarith : (0 : ℝ) ≤ 4 * ϱ)
    linarith
  have hlo_102 : ∀ g : residue_coordinate_space, prime_power_lift_condition_reindex g (fin_110 I₀) = fin_110 I₀ →
      dist (sum_filtration_increments S n a L ⊞₂ sum_filtration_increments S n c (E 1)) (g • (sum_filtration_increments S n a L ⊞₂ sum_filtration_increments S n c (E 1))) ≤
        8 * ϱ * √B := by
    intro g hg
    have h0 := homogeneous_component_mem_move g hg 0
    have h1 := homogeneous_component_mem_move g hg 1
    rw [smul_box_add, (Cone.equivariant_sum_filtration_increments S ha).eqv g L hL, (Cone.equivariant_sum_filtration_increments S hc).eqv g (E 1) number_field_polynomial_4]
    have h_loc_433 : thi_100 (fun o => L o - prime_power_lift_condition_reindex g L o ≠ 0) ≤ 4 * τ := by
      calc thi_100 (fun o => L o - prime_power_lift_condition_reindex g L o ≠ 0)
          ≤ thi_100 (fun o => E 0 o ≠ prime_power_lift_condition_reindex g (E 0) o) + thi_100 (fun o => E 1 o ≠ prime_power_lift_condition_reindex g (E 1) o) :=
            ResidueSums.measure_le_add_of_cover fun o h_loc_23187 h_loc_21736 h => h (by
              have e0 := not_not.1 h_loc_23187
              have e1 := not_not.1 h_loc_21736
              simp only [h_loc_21268, prime_power_lift_condition_reindex, Function.comp_apply] at e0 e1 ⊢
              rw [← e0, ← e1, sub_self])
        _ ≤ 4 * τ := by linarith
    have tangent_size_one_of_height_axioms : thi_100 (fun o => E 1 o - prime_power_lift_condition_reindex g (E 1) o ≠ 0) ≤ 4 * τ := by
      have e : thi_100 (fun o => E 1 o - prime_power_lift_condition_reindex g (E 1) o ≠ 0) = thi_100 (fun o => E 1 o ≠ prime_power_lift_condition_reindex g (E 1) o) := by
        congr 1; funext o; simp only [ne_eq, sub_eq_zero]
      rw [e]; linarith
    calc dist (sum_filtration_increments S n a L ⊞₂ sum_filtration_increments S n c (E 1))
          (sum_filtration_increments S n a (prime_power_lift_condition_reindex g L) ⊞₂ sum_filtration_increments S n c (prime_power_lift_condition_reindex g (E 1)))
        ≤ dist (sum_filtration_increments S n a L) (sum_filtration_increments S n a (prime_power_lift_condition_reindex g L)) +
            dist (sum_filtration_increments S n c (E 1)) (sum_filtration_increments S n c (prime_power_lift_condition_reindex g (E 1))) := dist_translate_scaled_sum _ _ _ _
      _ ≤ 4 * ϱ * √B + 4 * ϱ * √B :=
          add_le_add (orbit_height ha hab hL (hL.prime_power_lift_condition_reindex g) h_loc_433) (orbit_height hc hcb number_field_polynomial_4 (number_field_polynomial_4.prime_power_lift_condition_reindex g) tangent_size_one_of_height_axioms)
      _ = 8 * ϱ * √B := by ring
  have hlt_103 : 0 ≤ 8 * ϱ * √B := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  obtain ⟨J, blo_104⟩ := hE.1.1
  have hJ' : DependsOn (fun o α => E α o) ((I₀ ∪ J : Finset prime_measure_index) : Set prime_measure_index) :=
    blo_104.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have h_le_6417 : DependsOn L ((I₀ ∪ J : Finset prime_measure_index) : Set prime_measure_index) := fun x y hxy => by
    have h := congrArg (fun e : Fin 2 → ZMod (p ^ n) => e 0 + (v : ZMod (p ^ n)) * e 1) (hJ' hxy)
    simpa [h_loc_21268] using h
  have h_loc_22679 : DependsOn (E 1) ((I₀ ∪ J : Finset prime_measure_index) : Set prime_measure_index) := fun x y hxy =>
    congrFun (hJ' hxy) 1
  have h_loc_24193 : DependsOn (fin_110 I₀) ((I₀ ∪ J : Finset prime_measure_index) : Set prime_measure_index) :=
    (FiniteSetMeasure.finite_coordinate_projection_depends_on I₀).mono (Finset.coe_subset.2 Finset.subset_union_left)
  have h_loc_9472 : supported_on_variables (I₀ ∪ J) (sum_filtration_increments S n a L ⊞₂ sum_filtration_increments S n c (E 1)) :=
    (supported_box_cone_and_closed (X := W.M.F) (I₀ ∪ J)).1.box _ (((Cone.equivariant_sum_filtration_increments S ha).eqv.exists_base_coordinates_of_galois_stable_line hL).supported_on_of_depends_on h_le_6417) _
      (((Cone.equivariant_sum_filtration_increments S hc).eqv.exists_base_coordinates_of_galois_stable_line number_field_polynomial_4).supported_on_of_depends_on h_loc_22679)
  have hmem := FiniteWeights_9.residue_invariance_of_reindex (I₀ := ∅) (Finset.disjoint_empty_right _) h_loc_24193 h_loc_9472
    (nonempty_closed_convex_closed_ball _ hlt_103) (fun g _ hg _ _ => by
      rw [Metric.mem_closedBall, dist_comm]; exact hlo_102 g hg)
  rw [Metric.mem_closedBall] at hmem
  show dist _ _ ≤ _
  rw [dist_comm]
  exact hmem

end com_125
