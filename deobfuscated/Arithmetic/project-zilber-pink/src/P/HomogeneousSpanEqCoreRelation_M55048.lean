module
public import P.ScaledEntropyErrorLeInvPow_M44968
public import P.UniformizationRowSum_M01645
public import P.MapFinsetSum_M10057
public import P.SumCharacterMap_M52599

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
namespace PrimeDistribution_7

def combine_weight_profiles (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i μ => (a i μ + c i μ) / 2

theorem family_bound_smul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (t : ℝ≥0) : nonnegative_function_family_bound n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hB m μ
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hd m μ
  · simp [hz m hm']

theorem family_bound_combine {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) :
    nonnegative_function_family_bound n (combine_weight_profiles a c) := by
  obtain ⟨ham, ⟨A, hA⟩, eventually_det_norm_controls_sum, h_loc_21498⟩ := ha
  obtain ⟨commute_adjoin_of_commute_pow, ⟨C, hC⟩, hcd, hcz⟩ := hc
  refine ⟨fun m => ((ham m).add (commute_adjoin_of_commute_pow m)).div_const 2, ⟨(A + C) / 2, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold combine_weight_profiles
    gcongr
    · exact hA m μ
    · exact hC m μ
  · unfold combine_weight_profiles
    gcongr
    · exact eventually_det_norm_controls_sum m μ
    · exact hcd m μ
  · funext μ
    simp [combine_weight_profiles, h_loc_21498 m hm, hcz m hm]

section FlatUltrafilterModel
variable (w : FlatUltrafilterModel) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

private theorem homogeneous_span_eq_core_relation {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) :
    w.homogeneous_mem_span_of_degree_gt P n a E = (w.core P).exi_102 (Cone.homogeneous_mem_span_of_degree_gt (w.sys P hP) n a fun o α => E α o) := by
  unfold FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt Cone.homogeneous_mem_span_of_degree_gt FlatUltrafilterModel.con_100
  simp only [dif_pos hP]
  rw [map_finset_sum_2]

theorem prime_power_weight_bound_2 {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    (hca : ∀ m μ, c m μ ≤ a m μ) {E₀ E₁ : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun o α => ![E₀, E₁] α o)
    (β : (ZMod ((P : ℕ) ^ n))ˣ) (χ : ZMod ((P : ℕ) ^ n)) :
    w.homogeneous_mem_span_of_degree_gt P n ![a, c] ![E₀, fun o => (β : ZMod ((P : ℕ) ^ n)) * E₁ o + χ * E₀ o] = w.homogeneous_mem_span_of_degree_gt P n ![a, c] ![E₀, E₁] := by
  rw [homogeneous_span_eq_core_relation w hP, homogeneous_span_eq_core_relation w hP]
  congr 1
  have hA : ∀ α, nonnegative_function_family_bound n (![a, c] α) := by
    intro α
    fin_cases α
    · exact ha
    · exact hc
  have key := Cone.witness_update_of_weight_le (w.sys P hP) hA (α := 1) (γ := 0) (by decide) 0
    (fun m μ _ => by simpa using hca m μ) β χ hE
  convert key using 2
  funext o α
  fin_cases α <;> simp [Function.update]

theorem homogeneous_pair_swap (a c : ℕ → ℝ → ℝ≥0) (F₀ F₁ : characteristic_locus → ZMod ((P : ℕ) ^ n)) :
    w.homogeneous_mem_span_of_degree_gt P n ![a, c] ![F₀, F₁] = w.homogeneous_mem_span_of_degree_gt P n ![c, a] ![F₁, F₀] := by
  unfold FlatUltrafilterModel.homogeneous_mem_span_of_degree_gt
  rw [sum_univ_fin_two, sum_univ_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  exact binary_sum_comm _ _

theorem homogeneous_pair_symmetrization {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) {F : Fin 2 → characteristic_locus → ZMod ((P : ℕ) ^ n)}
    (hF : siegel_uniformization_1 fun o α => F α o) :
    (1 / 2 : ℝ≥0) • w.homogeneous_mem_span_of_degree_gt P n ![a, c] F ⊞₂ (1 / 2 : ℝ≥0) • w.homogeneous_mem_span_of_degree_gt P n ![c, a] F =
      w.homogeneous_mem_span_of_degree_gt P n ![combine_weight_profiles a c, combine_weight_profiles a c] F := by
  have hA : ∀ α, nonnegative_function_family_bound n (![a, c] α) := by
    intro α; fin_cases α
    · exact ha
    · exact hc
  have hB : ∀ α, nonnegative_function_family_bound n (![c, a] α) := by
    intro α; fin_cases α
    · exact hc
    · exact ha
  rw [homogeneous_span_eq_core_relation w hP, homogeneous_span_eq_core_relation w hP, homogeneous_span_eq_core_relation w hP, ← Core.map_nnreal_smul, ← Core.map_nnreal_smul, ← Core.map_pair_add,
    ← Cone.weighted_span_nnreal_smul (w.sys P hP) hA _ hF, ← Cone.weighted_span_nnreal_smul (w.sys P hP) hB _ hF]
  have e1 := Cone.weighted_construction_add (w.sys P hP) (A := (1 / 2 : ℝ≥0) • ![a, c]) (B := (1 / 2 : ℝ≥0) • ![c, a])
    (fun α => family_bound_smul (hA α) _) (fun α => family_bound_smul (hB α) _) hF
  rw [← e1]
  congr 2
  funext α i μ
  fin_cases α <;> simp [combine_weight_profiles] <;> ring

end FlatUltrafilterModel

theorem prime_power_residue_condition_reindex {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {τ : ℝ} {E : σ → characteristic_locus → ZMod m}
    {V : σ → characteristic_locus → ℤ} (h : prime_power_residue_condition_1 τ E V) (hV : ∀ α, Loc (V α)) (g : residue_coordinate_space) :
    prime_power_residue_condition_1 τ (fun α => prime_power_lift_condition_reindex g (E α)) (fun α => prime_power_lift_condition_reindex g (V α)) := by
  refine ⟨?_, fun α => ?_⟩
  · exact h.1.prime_power_lift_condition_reindex g
  · have hloc : Loc fun o => E α o ≠ derivation_residue_set m (V α) o :=
      ((h.1.1.comp fun x => x α).exi_114 ((hV α).comp fun v => (v : ZMod m))).comp fun p => p.1 ≠ p.2
    have := frame_matrix_reindex_eq g hloc
    calc thi_100 (fun o => prime_power_lift_condition_reindex g (E α) o ≠ derivation_residue_set m (prime_power_lift_condition_reindex g (V α)) o) = thi_100 (prime_power_lift_condition_reindex g fun o => E α o ≠ derivation_residue_set m (V α) o) := rfl
      _ = thi_100 (fun o => E α o ≠ derivation_residue_set m (V α) o) := this
      _ ≤ τ := h.2 α

end PrimeDistribution_7
end com_125
