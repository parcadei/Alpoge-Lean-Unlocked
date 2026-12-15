module

public import P.WeightedIrreducibilityBounds_M30832

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.PrimePowerMeasureBounds
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ} {ζ : number_field_zeta_condition.IndependentSum W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → characteristic_locus → ZMod (p ^ n)}

def mixed_monomial_reconstruction (n : ℕ) (α : τ) (i : ℕ) : τ × Fin n → ℝ≥0 := fun q => if q.1 = α ∧ (q.2 : ℕ) + 1 = i then 1 else 0

omit [Fintype τ] in
theorem mixed_monomial_zero (α : τ) : mixed_monomial_reconstruction n α 0 = 0 := funext fun q => by simp [mixed_monomial_reconstruction]

omit [Fintype τ] in
theorem mixed_monomial_succ (α : τ) (i : Fin n) : mixed_monomial_reconstruction n α (i + 1) = Pi.single (α, i) 1 := funext fun q => by
  simp [mixed_monomial_reconstruction, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

variable (h : number_field_zeta_condition.IndependentSumAdditivity ζ κ κ₁ l) (hE : siegel_uniformization_1 fun ω α => E α ω)
include h hE

theorem zeta_zero : ζ E 0 = 0 := by simpa using h.smul E 0 0 hE

theorem zeta_finset_sum {J : Type} (s : Finset J) (a : J → τ × Fin n → ℝ≥0) :
    ζ E (∑ k ∈ s, a k) = prime_power_fiber_scaling_finset_sum s fun k => ζ E (a k) := by
  rw [prime_power_fiber_scaling_finset_sum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => exact zeta_zero h hE
  | cons k l ih => rw [List.map_cons, List.sum_cons, h.add E _ _ hE, ih, List.map_cons, List.foldr_cons]

theorem zeta_mixed_monomial_succ (α : τ) (i : Fin n) : ζ E (mixed_monomial_reconstruction n α (i + 1)) = ζ (fun _ : Unit => E α) (Pi.single ((), i) 1) := by
  refine (h.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ (mixed_monomial_reconstruction n α (i + 1)) hE
    fun q hq => ite_eq_right fun e => hq ⟨(), e.1.symm⟩).trans (congrArg _ (funext fun q => ?_))
  change mixed_monomial_reconstruction n α (i + 1) (α, q.2) = _
  simp [mixed_monomial_reconstruction, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

theorem matrix_pairing_add_right (a b c : τ × Fin n → ℝ≥0) : matrix_family_bilinear_form (ζ E a) (ζ E (b + c)) = matrix_family_bilinear_form (ζ E a) (ζ E b) + matrix_family_bilinear_form (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem mixed_monomial_pairing (α γ : τ) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    matrix_family_bilinear_form (ζ E (mixed_monomial_reconstruction n α i)) (ζ E (mixed_monomial_reconstruction n γ k)) = if α = γ then (min i k : ℕ) * κ else 0 := by
  rcases i with _ | i
  · simp [mixed_monomial_zero, zeta_zero h hE]
  rcases k with _ | k
  · simp [mixed_monomial_zero, zeta_zero h hE]
  rw [mixed_monomial_succ α ⟨i, hi⟩, mixed_monomial_succ γ ⟨k, hk⟩, h.gram E _ _ hE,
    Finset.sum_eq_single_of_mem (α, ⟨i, hi⟩) (Finset.mem_univ _) fun x _ hx => by simp [hx],
    Finset.sum_eq_single_of_mem (γ, ⟨k, hk⟩) (Finset.mem_univ _) fun x _ hx => by simp [hx]]
  simp [number_field_zeta_condition.sum_100, min_add_add_right]

end Ari_102.Pri_101.prime_power_bound_condition.PrimePowerMeasureBounds
