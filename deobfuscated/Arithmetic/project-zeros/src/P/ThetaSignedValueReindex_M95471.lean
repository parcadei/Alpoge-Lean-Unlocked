module

public import P.AlgebraicIndependentOfAdjoinEqTop_M41141
public import P.DistLeOfObservableFamilyClose_M80661
import P.BoundedThetaMeasureWitness_M80052
import P.UniformizationRowSum_M01645
import P.ConeOfNonnegativeFamily_M90789
import P.UniformizationRowSum_M79874
import P.FinsetSumCharacterCongr_M94857

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.IsSaturated_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}

variable {r m k : ℕ}

theorem binomial_mul_taylor_entry {R : Type*} [CommRing R] (uniform_intermediate_valuation_condition_1 : m + k = r) (Z : Fin (r + 1) → R) (s : R) (i : Fin (m + 1)) :
    (((k + (i : ℕ)).choose k : ℕ) : R) * exists_unique_power_series_lift s Z ⟨k + (i : ℕ), by have := i.isLt; omega⟩ =
      exists_unique_power_series_lift s (fg_adjoin_and_is_transcendence_basis r k m Z) i := by
  subst uniform_intermediate_valuation_condition_1
  classical
  set relation_locus : ℕ → R := fun l => if h : l < m + k + 1 then Z ⟨l, h⟩ else 0 with h_loc_2587
  have exists_root_action_scalar : ∀ (j : ℕ) (hj : j < m + k + 1), exists_unique_power_series_lift s Z ⟨j, hj⟩ =
      ∑ l ∈ Finset.range (m + k + 1), ((l.choose j : ℕ) : R) * s ^ (l - j) * relation_locus l := by
    intro j hj
    simp only [exists_unique_power_series_lift, Matrix.mulVec, dotProduct, scalar_step_matrix]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [h_loc_2587, dif_pos l.isLt, Fin.eta]
  have grading_compatibility_of_conjugation : exists_unique_power_series_lift s (fg_adjoin_and_is_transcendence_basis (m + k) k m Z) i =
      ∑ x ∈ Finset.range (m + 1), ((x.choose (i : ℕ) : ℕ) : R) * s ^ (x - i) *
        ((((x + k).choose k : ℕ) : R) * relation_locus (x + k)) := by
    simp only [exists_unique_power_series_lift, Matrix.mulVec, dotProduct, scalar_step_matrix]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : (l : ℕ) + k ≤ m + k := by omega
    have h2 : (l : ℕ) + k < m + k + 1 := by omega
    simp only [fg_adjoin_and_is_transcendence_basis, h_loc_2587, dif_pos h1, dif_pos h2]
  have hc : ∀ x : ℕ, (k + (i : ℕ)).choose k * (k + x).choose (k + (i : ℕ)) = x.choose i * (k + x).choose k := by
    intro x
    by_cases hix : (i : ℕ) ≤ x
    · have h := Nat.choose_mul (n := k + x) (k := k + (i : ℕ)) (s := k) (by omega)
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at h
      rw [mul_comm, h, mul_comm]
    · rw [Nat.choose_eq_zero_of_lt (by omega : k + x < k + (i : ℕ)), Nat.choose_eq_zero_of_lt (by omega : x < (i : ℕ))]
      simp
  rw [exists_root_action_scalar (k + (i : ℕ)) (by omega), grading_compatibility_of_conjugation, show m + k + 1 = k + (m + 1) by ring, Finset.sum_range_add,
    Finset.sum_eq_zero (fun l hl => by
      rw [Finset.mem_range] at hl
      rw [Nat.choose_eq_zero_of_lt (by omega : l < k + (i : ℕ))]
      simp), zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Nat.add_sub_add_left, show x + k = k + x from add_comm x k]
  have hcR : (((k + (i : ℕ)).choose k : ℕ) : R) * (((k + x).choose (k + (i : ℕ)) : ℕ) : R) =
      ((x.choose (i : ℕ) : ℕ) : R) * (((k + x).choose k : ℕ) : R) := by rw [← Nat.cast_mul, ← Nat.cast_mul, hc x]
  linear_combination (s ^ (x - (i : ℕ)) * relation_locus (k + x)) * hcR

theorem theta_signed_value_reindex_2 (hpr : r < p) (uniform_intermediate_valuation_condition_1 : m + k = r) {a : SignOrderData m} (ha : sign_order_condition_1 n a)
    {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) (v : ℤ) :
    theta_signed_value S n (finite_relation_data_of_height_bound r k a) Z v = theta_signed_value S n a (fun ω => fg_adjoin_and_is_transcendence_basis r k m (Z ω)) v := by
  subst uniform_intermediate_valuation_condition_1
  classical
  have h_mem_1520 : siegel_uniformization_1 fun ω => exists_unique_power_series_lift (v : ZMod (p ^ n)) (Z ω) := PrimeMeasureTheory.witt_coefficient_submodule_membership.uniformization_int_smul int_109 _
  obtain ⟨ℒ, h_arg_13434, hmem, -, -⟩ := S.exists_additive_pairing_cone_2 (E := fun α ω => exists_unique_power_series_lift (v : ZMod (p ^ n)) (Z ω) α) h_mem_1520
  let i : Fin (m + 1) ↪ Fin (m + k + 1) :=
    ⟨fun l => ⟨k + (l : ℕ), by omega⟩, fun a b h => by simpa [Fin.ext_iff] using h⟩
  have hi : ∀ l, ((i l : Fin (m + k + 1)) : ℕ) = k + l := fun l => rfl
  have hei_109 : ∀ α : Fin (m + k + 1), (α : ℕ) < k → finite_relation_data_of_height_bound (m + k) k a α = 0 := by
    intro α hα
    funext j μ
    simp only [finite_relation_data_of_height_bound]
    rw [dif_neg (fun h => absurd h.1 (by omega))]
    rfl
  have h_loc_13721 : ∀ α : Fin (m + k + 1), (hα : k ≤ (α : ℕ)) →
      finite_relation_data_of_height_bound (m + k) k a α = a ⟨(α : ℕ) - k, by omega⟩ := by
    intro α hα
    funext j μ
    simp only [finite_relation_data_of_height_bound]
    rw [dif_pos ⟨hα, by omega⟩]
  have hu : ∀ α, com_125.sum_filtration_increments S n (finite_relation_data_of_height_bound (m + k) k a α) (fun ω => exists_unique_power_series_lift (v : ZMod (p ^ n)) (Z ω) α) ∈ ℒ := by
    intro α
    by_cases hα : k ≤ (α : ℕ)
    · rw [h_loc_13721 α hα]; exact hmem α _ (com_125.Cone.cone_of_nonnegative_family S (ha _))
    · rw [hei_109 α (by omega), com_125.Cone.sum_filtration_increments_zero_1 S (PrimeMeasureTheory.witt_coefficient_submodule_membership.uniformization_row_sum h_mem_1520 α)]; exact h_arg_13434.zero
  simp only [theta_signed_value, com_125.Cone.homogeneous_mem_span_of_degree_gt]
  rw [h_arg_13434.sum_character_equiv i hu ?_]
  · refine finset_sum_character_congr_1 fun l _ => ?_
    have mat_106 : finite_relation_data_of_height_bound (m + k) k a (i l) = a l := by
      rw [h_loc_13721 (i l) (by rw [hi]; omega)]
      exact congrArg a (Fin.ext (by simp only [hi]; omega))
    have hcop : Nat.Coprime ((k + (l : ℕ)).choose k) (p ^ n) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd]
      intro hd
      have h1 : p ∣ (k + (l : ℕ)).factorial := by
        rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)]
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
      have := ((Fact.out : p.Prime).dvd_factorial).1 h1
      have := l.isLt
      omega
    have polynomial_criterion_of_level_bounds : (fun ω => exists_unique_power_series_lift (v : ZMod (p ^ n)) (fg_adjoin_and_is_transcendence_basis (m + k) k m (Z ω)) l) =
        fun ω => (ZMod.unitOfCoprime _ hcop : ZMod (p ^ n)) * exists_unique_power_series_lift (v : ZMod (p ^ n)) (Z ω) (i l) := by
      funext ω
      rw [ZMod.coe_unitOfCoprime, ← binomial_mul_taylor_entry rfl (Z ω) _ l]
      rfl
    simp only [Function.comp_apply]
    rw [mat_106, polynomial_criterion_of_level_bounds, com_125.Cone.filtration_increments_scale_invariant S (ha l) _ (PrimeMeasureTheory.witt_coefficient_submodule_membership.uniformization_row_sum h_mem_1520 (i l))]
  · intro α hα
    have := α.isLt
    have hlt : (α : ℕ) < k := by
      by_contra has_independent_restrictions
      exact hα ⟨⟨(α : ℕ) - k, by omega⟩, Fin.ext (by rw [hi]; show k + ((α : ℕ) - k) = α; omega)⟩
    show com_125.sum_filtration_increments S n (finite_relation_data_of_height_bound (m + k) k a α) (fun ω => exists_unique_power_series_lift (v : ZMod (p ^ n)) (Z ω) α) = 0
    rw [hei_109 α hlt]
    exact com_125.Cone.sum_filtration_increments_zero_1 S (PrimeMeasureTheory.witt_coefficient_submodule_membership.uniformization_row_sum h_mem_1520 α)

private theorem bounded_scaled_residual_profile {ϖ : ℝ≥0} {f : ℝ → ℕ} (hf : SupportedCountingFunction p n ϖ f) (c : ℕ) :
    com_125.nonnegative_function_family_bound n (ϖ • (c • algebraic_independent_of_adjoin_eq_top f)) := by
  refine ⟨fun j => ?_, ⟨ϖ * c, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · show Measurable fun μ => ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0))
    exact (measurable_from_nat (f := fun q => ϖ • (c • (if j < q then (1 : ℝ≥0) else 0)))).comp hf.measurable
  · show ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0)) ≤ ϖ * c
    split_ifs <;> simp
  · show ϖ • (c • (if j + 1 < f μ then (1 : ℝ≥0) else 0)) ≤ ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0))
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega : j < f μ) h2
    · simp
    · exact le_rfl
  · funext μ
    show ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0)) = 0
    rw [if_neg (by have := hf.le μ; omega), _root_.smul_zero, _root_.smul_zero]

theorem exists_congruent_factor_of_uniform (hW : com_125.pri_102) (hpr : r < p) (hn : 1 ≤ n) {ϖ : ℝ≥0} {f : ℝ → ℕ}
    (hf : SupportedCountingFunction p n ϖ f) (uniform_intermediate_valuation_condition_1 : m + k = r) {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) :
    exists_congruent_factor S n ϖ m k f (fun ω => fg_adjoin_and_is_transcendence_basis r k m (Z ω)) =
      ϖ⁻¹ • real_place_factor p (projective_residue_finset p)
        (theta_triple_profile S n (finite_relation_data_of_height_bound r k (ϖ • sign_order_data_of_coefficients (m := m) (fun i => 3 * (m - i)) f))
          (finite_relation_data_of_height_bound r k (ϖ • sign_order_data_of_coefficients (m := m) (fun i => 3 * (m - i)) f))
          (ϖ • sign_order_data_of_coefficients (m := r) (fun i => if (i : ℕ) ≤ m then 4 * (r - i) else 0) f) Z) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0)) := by
  subst uniform_intermediate_valuation_condition_1
  classical
  have hrows : sign_order_condition_1 n (ϖ • sign_order_data_of_coefficients (m := m) (fun i => 3 * (m - i)) f) := fun i => bounded_scaled_residual_profile hf _
  have hinf : signed_theta_value S n (ϖ • sign_order_data_of_coefficients (m := m) (fun i => 4 * (m - i + k)) f) (fun ω => fg_adjoin_and_is_transcendence_basis (m + k) k m (Z ω)) =
      signed_theta_value S n (ϖ • sign_order_data_of_coefficients (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f) Z := by
    obtain ⟨ℒ, h_arg_13434, hmem, -, -⟩ := S.exists_additive_pairing_cone_2 (E := fun α ω => Z ω α) int_109
    let i : Fin (m + 1) ↪ Fin (m + k + 1) :=
      ⟨fun l => ⟨k + (l : ℕ), by omega⟩, fun a b h => by simpa [Fin.ext_iff] using h⟩
    have hi : ∀ l, ((i l : Fin (m + k + 1)) : ℕ) = k + l := fun l => rfl
    have hu : ∀ α, com_125.sum_filtration_increments S n ((ϖ • sign_order_data_of_coefficients (m := m + k)
        (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f) (Fin.rev α)) (fun ω => Z ω α) ∈ ℒ :=
      fun α => hmem α _ (com_125.Cone.cone_of_nonnegative_family S (bounded_scaled_residual_profile hf _))
    simp only [signed_theta_value, com_125.Cone.homogeneous_mem_span_of_degree_gt, Function.comp_apply]
    rw [h_arg_13434.sum_character_equiv i hu ?_]
    · refine finset_sum_character_congr_1 fun l _ => ?_
      simp only [Function.comp_apply]
      have hl := l.isLt
      have h_loc_12697 : ((Fin.rev (i l) : Fin (m + k + 1)) : ℕ) = m - l := by rw [Fin.val_rev, hi]; omega
      have h_loc_421 : ((Fin.rev l : Fin (m + 1)) : ℕ) = m - l := by rw [Fin.val_rev]; omega
      have height_bihomogeneous_le : (ϖ • sign_order_data_of_coefficients (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f)
          (Fin.rev (i l)) = (ϖ • sign_order_data_of_coefficients (m := m) (fun i => 4 * (m - i + k)) f) (Fin.rev l) := by
        show ϖ • ((if ((Fin.rev (i l) : Fin (m + k + 1)) : ℕ) ≤ m then 4 * (m + k - (Fin.rev (i l) : ℕ)) else 0) •
          algebraic_independent_of_adjoin_eq_top f) = ϖ • ((4 * (m - (Fin.rev l : ℕ) + k)) • algebraic_independent_of_adjoin_eq_top f)
        have e : 4 * (m + k - (m - (l : ℕ))) = 4 * (m - (m - (l : ℕ)) + k) := by omega
        rw [h_loc_12697, h_loc_421, if_pos (Nat.sub_le m l), e]
      have hcop : Nat.Coprime ((k + (l : ℕ)).choose k) (p ^ n) := by
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd]
        intro hd
        have h1 : p ∣ (k + (l : ℕ)).factorial := by
          rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)]
          exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
        have := ((Fact.out : p.Prime).dvd_factorial).1 h1
        omega
      have polynomial_criterion_of_level_bounds : (fun ω => fg_adjoin_and_is_transcendence_basis (m + k) k m (Z ω) l) =
          fun ω => (ZMod.unitOfCoprime _ hcop : ZMod (p ^ n)) * Z ω (i l) := by
        funext ω
        rw [ZMod.coe_unitOfCoprime]
        simp only [fg_adjoin_and_is_transcendence_basis]
        rw [dif_pos (by omega)]
        exact congrArg₂ (· * ·) (by rw [Nat.add_comm (l : ℕ) k])
          (congrArg (Z ω) (Fin.ext (by rw [hi]; show (l : ℕ) + k = k + l; omega)))
      rw [height_bihomogeneous_le, polynomial_criterion_of_level_bounds]
      exact com_125.Cone.filtration_increments_scale_invariant S (bounded_scaled_residual_profile hf _ :
        com_125.nonnegative_function_family_bound n ((ϖ • sign_order_data_of_coefficients (m := m) (fun i => 4 * (m - i + k)) f) (Fin.rev l))) _
        (PrimeMeasureTheory.witt_coefficient_submodule_membership.uniformization_row_sum int_109 (i l))
    · intro α hα
      have := α.isLt
      have hlt : (α : ℕ) < k := by
        by_contra has_independent_restrictions
        exact hα ⟨⟨(α : ℕ) - k, by omega⟩, Fin.ext (by rw [hi]; show k + ((α : ℕ) - k) = α; omega)⟩
      have hz : (ϖ • sign_order_data_of_coefficients (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f)
          (Fin.rev α) = 0 := by
        show ϖ • ((if ((Fin.rev α : Fin (m + k + 1)) : ℕ) ≤ m then 4 * (m + k - (Fin.rev α : ℕ)) else 0) •
          algebraic_independent_of_adjoin_eq_top f) = 0
        rw [if_neg (by rw [Fin.val_rev]; omega), zero_smul, _root_.smul_zero]
      show com_125.sum_filtration_increments S n _ (fun ω => Z ω α) = 0
      rw [hz]
      exact com_125.Cone.sum_filtration_increments_zero_1 S (PrimeMeasureTheory.witt_coefficient_submodule_membership.uniformization_row_sum int_109 α)
  have outside_exceptional_primes : theta_triple_profile S n (ϖ • sign_order_data_of_coefficients (m := m) (fun i => 3 * (m - i)) f) (ϖ • sign_order_data_of_coefficients (m := m) (fun i => 3 * (m - i)) f)
      (ϖ • sign_order_data_of_coefficients (m := m) (fun i => 4 * (m - i + k)) f) (fun ω => fg_adjoin_and_is_transcendence_basis (m + k) k m (Z ω)) =
      theta_triple_profile S n (finite_relation_data_of_height_bound (m + k) k (ϖ • sign_order_data_of_coefficients (m := m) (fun i => 3 * (m - i)) f))
        (finite_relation_data_of_height_bound (m + k) k (ϖ • sign_order_data_of_coefficients (m := m) (fun i => 3 * (m - i)) f))
        (ϖ • sign_order_data_of_coefficients (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f) Z := by
    funext w
    unfold theta_triple_profile
    split_ifs
    · exact hinf
    · exact (theta_signed_value_reindex_2 S hpr rfl hrows int_109 (-2)).symm
    · exact (theta_signed_value_reindex_2 S hpr rfl hrows int_109 (-1)).symm
  unfold exists_congruent_factor
  rw [outside_exceptional_primes]

end ExtendedRiemannHypothesis_1.IsSaturated_1
