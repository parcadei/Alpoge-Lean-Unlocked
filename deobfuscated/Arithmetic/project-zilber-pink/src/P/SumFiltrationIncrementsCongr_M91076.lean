module
public import P.FiltrationSumTranslate_M92599
public import P.RayZeroEqCast_M16766

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : characteristic_locus → ZMod (p ^ n)}

def projective_direction_relation (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (v : OnePoint (ZMod p)) (L L' : characteristic_locus → ZMod (p ^ n)) : Prop :=
  ∃ g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n)), IsUnit g.det ∧ L = polynomial_expression_bound_map_of_monomials (g 0) ![E₁, E₂] ∧
    L' = polynomial_expression_bound_map_of_monomials (g 1) ![E₁, E₂] ∧ ∃ u : (ZMod p)ˣ, ∀ ω, admissible_ray_of_local_bounds p 0 (L ω) = u * admissible_ray_of_local_bounds p 0 (projective_linear_combination E₁ E₂ v ω)

omit [W.IsDense] in
theorem sum_filtration_increments_congr_1 (h : ∀ i, ∀ μ ∈ ima_100 p, a i μ = b i μ) : sum_filtration_increments S n a = sum_filtration_increments S n b := by
  have hc : ∀ m, com_125.mat_100 p (a m - a (m + 1)) = com_125.mat_100 p (b m - b (m + 1)) := by
    intro m
    funext μ
    by_cases hμ : μ ∈ ima_100 p
    · simp [com_125.mat_100, hμ, h m μ hμ, h (m + 1) μ hμ]
    · simp [com_125.mat_100, hμ]
  funext E
  simp only [sum_filtration_increments, hc]

theorem uniformized_line_comparison (hb : nonnegative_function_family_bound n b) (he : nonnegative_function_family_bound n e)
    (hint : ∀ m, ∀ μ ∈ ima_100 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : characteristic_locus → ZMod (p ^ n)} (hF : projective_direction_relation E₁ E₂ v L L') :
    projective_residue_weight S n b e E₁ E₂ v = sum_filtration_increments S n b L ⊞₂ sum_filtration_increments S n e L' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ (c : ℕ → ℝ → ℝ≥0) (F : characteristic_locus → ZMod (p ^ 0)), sum_filtration_increments S 0 c F = 0 := by
      intro c F
      simp [sum_filtration_increments, prime_power_fiber_scaling_finset_sum]
    simp only [projective_residue_weight, scaled_pair_sum, h0]
  obtain ⟨g, hg, rfl, rfl, u, hu⟩ := hF
  obtain ⟨α, β, γ, δ, hL, hL', dif_105⟩ := matrix_action_projective_decomposition g hg E₁ E₂ v
  set X := projective_linear_combination E₁ E₂ v with h_loc_21112
  set Y := projective_cases E₁ E₂ v with h_loc_21456
  have hXY : siegel_uniformization_1 (exi_114 X Y) := (uniformization_projective_transform hE v).1
  haveI : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt⟩
  obtain ⟨ω₁, hω₁⟩ := exists_joint_residue_preimage hXY 1 0
  obtain ⟨h_loc_16306, h_ne_zero_1075⟩ := exists_joint_residue_preimage hXY 0 1
  have hα : IsUnit α := by
    apply is_unit_of_residue_ne_zero
    have h := hu ω₁
    rw [hL ω₁, hω₁.1, hω₁.2] at h
    simp only [mul_one, mul_zero, add_zero] at h
    rw [h, ray_zero_eq_cast (1 : ZMod (p ^ n)), ZMod.val_one]
    simp
  obtain ⟨k, hk⟩ : ∃ k : ZMod (p ^ n), β = (p : ZMod (p ^ n)) * k := by
    apply exists_prime_mul_of_reduction_zero
    have h := hu h_loc_16306
    rw [hL h_loc_16306, h_ne_zero_1075.1, h_ne_zero_1075.2] at h
    simp only [mul_one, mul_zero, zero_add] at h
    rw [h, ray_zero_eq_cast (0 : ZMod (p ^ n)), ZMod.val_zero]
    simp
  have h_loc_5697 : ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * α = 1 := hα.val_inv_mul
  have h1 : ∀ m, ∀ μ ∈ ima_100 p, b (m + ((1 : Fin 2) : ℕ)) μ ≤ e m μ := fun m μ hμ => by
    simpa using (hint m μ hμ).2
  have s1 := filtration_sum_of_shift_le S hb he 1 h1 hα.unit k hXY
  have h_loc_2925 : (fun ω => (hα.unit : ZMod (p ^ n)) * X ω + (p : ZMod (p ^ n)) ^ ((1 : Fin 2) : ℕ) * k * Y ω) =
      polynomial_expression_bound_map_of_monomials (g 0) ![E₁, E₂] := by
    funext ω
    rw [hL ω, hk]
    simp only [IsUnit.unit_spec, Fin.val_one, pow_one]
  rw [h_loc_2925] at s1
  have h_le_6967 : siegel_uniformization_1 (exi_114 Y (polynomial_expression_bound_map_of_monomials (g 0) ![E₁, E₂])) := by
    refine siegel_uniformization_1.siegel_uniformization_of_ker_eq hXY fun ω ω' => ?_
    simp only [exi_114, Prod.mk.injEq, hL]
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨hy, by rw [hx, hy]⟩
    · rintro ⟨hy, hx⟩
      refine ⟨?_, hy⟩
      have h2 : α * X ω = α * X ω' := by
        rw [hy] at hx
        linear_combination hx
      have h3 := congrArg (fun t => ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * t) h2
      simpa [← mul_assoc, h_loc_5697] using h3
  have h_le_4667 : IsUnit (((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * (α * δ - β * γ)) :=
    (Units.isUnit _).mul dif_105
  have h0 : ∀ m, ∀ μ ∈ ima_100 p, e (m + ((0 : Fin 2) : ℕ)) μ ≤ b m μ := fun m μ hμ => by
    simpa using (hint m μ hμ).1
  have s2 := filtration_sum_of_shift_le S he hb 0 h0 h_le_4667.unit (γ * ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) h_le_6967
  have h_loc_13595 : (fun ω => (h_le_4667.unit : ZMod (p ^ n)) * Y ω + (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) *
      (γ * ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) * polynomial_expression_bound_map_of_monomials (g 0) ![E₁, E₂] ω) = polynomial_expression_bound_map_of_monomials (g 1) ![E₁, E₂] := by
    funext ω
    simp only [IsUnit.unit_spec, Fin.val_zero, pow_zero, one_mul, hL ω, hL' ω]
    linear_combination (δ * Y ω + γ * X ω) * h_loc_5697
  rw [h_loc_13595] at s2
  show sum_filtration_increments S n b X ⊞₂ sum_filtration_increments S n e Y = _
  rw [← s1, binary_sum_comm, ← s2, binary_sum_comm]

end com_125.Cone
