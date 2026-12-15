module

public import P.TendstoCenteredValueLog_M46990

@[expose] public section

open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.PrimeResidueDistribution
open MetricCone

def only {σ : Type} (α : σ) : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
@[simp] theorem only_apply {σ : Type} (α : σ) (u : Unit) : only α u = α := rfl

theorem exists_nonzero_eval_factor (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (x y : σ × Fin n) :
    sum_100 σ n κ x y = sum_100 σ n 1 x y * κ := by
  unfold sum_100
  by_cases hxy : x = y <;> simp [hxy]

theorem uniform_single_coordinate {Γ : Type} [Fintype Γ] {E : Unit → characteristic_locus → Γ} (h : siegel_uniformization_1 fun ω α => E α ω) : siegel_uniformization_1 (E ()) := by
  have h' := PrimeLocalAnalysis.joint_iff_marginals_and_independence.1 h
  exact h'.1 ()

theorem approximation_dist_le_triangle {L : Type*} [CompleteValuedLattice L] (x y : Mri_100 L) (A : ℝ≥0) :
    dist x (x.prime_weight_bound_of_uniform_estimate A) ≤ 2 * dist x y + dist y (y.prime_weight_bound_of_uniform_estimate A) := by
  have hlip : dist (x.prime_weight_bound_of_uniform_estimate A) (y.prime_weight_bound_of_uniform_estimate A) ≤ dist x y := by
    simpa using (Mri_100.lipschitz_scaled_projection A).dist_le_mul x y
  have t1 := dist_triangle x y (x.prime_weight_bound_of_uniform_estimate A)
  have t2 := dist_triangle y (y.prime_weight_bound_of_uniform_estimate A) (x.prime_weight_bound_of_uniform_estimate A)
  rw [dist_comm (y.prime_weight_bound_of_uniform_estimate A) (x.prime_weight_bound_of_uniform_estimate A)] at t2
  linarith

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  (h : IndependentSumAdditivity ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → characteristic_locus → ZMod (p ^ n)}
  (hE : siegel_uniformization_1 fun ω α => E α ω)
include h hE

theorem zeta_zero : ζ E 0 = 0 := by
  have hs := h.smul E 0 0 hE
  rw [zero_smul] at hs
  rw [hs, MetricCone.zero_smul']

theorem single_coordinate_reindex (q : σ × Fin n) (t : ℝ≥0) :
    ζ E (Pi.single q t) = ζ (E ∘ only q.1) (Pi.single ((), q.2) t) := by
  have hoff : ∀ r : σ × Fin n, r.1 ∉ Set.range (only q.1) → (Pi.single q t : σ × Fin n → ℝ≥0) r = 0 := by
    intro r hr
    apply Pi.single_eq_of_ne
    rintro rfl
    exact hr ⟨(), rfl⟩
  rw [h.sub E (only q.1) _ hE hoff]
  congr 1
  ext ⟨u, j⟩
  simp [Pi.single_apply, Prod.ext_iff]

theorem scaled_approximation_dist_bound (a : σ × Fin n → ℝ≥0) {c : ℝ} {A t : ℝ≥0} (hA : 0 < A) (ht : 0 < t)
    (hc : MetricCone.isi_100 (ζ E a) ≤ c * t) : dist (ζ E a) ((ζ E a).prime_weight_bound_of_uniform_estimate (A * t)) ≤ 2 * c ^ 2 / A * t := by
  have htail := h.tail E a (A * t) hE
  have h4 : MetricCone.isi_100 (ζ E a) ^ 4 ≤ (c * t) ^ 4 := pow_le_pow_left₀ (MetricCone.matrix_norm_nonneg _) hc 4
  have hsq : (A * t : ℝ≥0) * dist (ζ E a) ((ζ E a).prime_weight_bound_of_uniform_estimate (A * t)) ≤ 2 * (c * t) ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg ((c * t) ^ 2)]
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  push_cast at hsq
  rw [div_mul_eq_mul_div, le_div_iff₀ hA']
  nlinarith

end Ari_102.number_field_zeta_condition.PrimeResidueDistribution
