module

public import P.MarkedCoordinateWeight_M75602
import P.PushNeZero_M40509
import P.BasedComparisonOfEqualWeights_M57553
import P.ExtendedTensorApply_M85290

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
open FiniteNorm
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section h_arg_13792
variable (F : MonotoneTensorFunctional P)

theorem tensor_weight_sum_eq_size {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : (canonical_tensor_functional F y).weighted_tensor_size (exists_bounded_integer_kernel_generators S T) (fun v a => ws v a.1 + wt v a.2) =
      (canonical_tensor_functional F y).weighted_tensor_size S ws + (canonical_tensor_functional F y).weighted_tensor_size T wt :=
  le_antisymm ((canonical_tensor_functional F y).weighted_tensor_size_prod_le hS hT ws wt) (weighted_tensor_size_product F y hS hT ws wt)

theorem bilinear_support_weight_bound {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (h : polynomial_kernel_relation A e S T)
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (canonical_tensor_functional F y).weighted_tensor_size S ws ≤ (canonical_tensor_functional F y).weighted_tensor_size T wt := FiniteNorm.bilinear_support_weight_bound F y A e h h0 hw

theorem weighted_log_sum_estimate {M : Type} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) (y : V → P) (S : Finset V)
    (hT : ∀ m, T m ≠ 0) (hg : 0 < F.g fun v : S => y v) (m₀ : M) (wt : ∀ v, X v × M → ℝ) :
    (F.g fun v : S => y v) * Real.log (∑ m, Real.exp
      ((canonical_tensor_functional F y).weighted_tensor_size (T m) (fun v a => wt v (a, if v ∈ S then m else m₀)) / F.g fun v : S => y v)) ≤
      (canonical_tensor_functional F y).weighted_tensor_size (tensor_state_value S m₀ T) wt := FiniteNorm.weighted_log_sum_estimate F y hT hg wt

theorem tensor_functional_push {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0)
    (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (canonical_tensor_functional F y).weighted_tensor_size (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) = (canonical_tensor_functional F (y ∘ h)).weighted_tensor_size T wt :=
  le_antisymm (weighted_tensor_size_push_le F h h0 y wt) (weighted_tensor_size_push_formula F h h0 y wt)

theorem weighted_tensor_size_le_add_log {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (v : V) (q : P) (A : Finset (X v))
    (hA : ∀ x, T x ≠ 0 → x v ∈ A) : (canonical_tensor_functional F (Function.update y v q)).weighted_tensor_size T wt ≤
      (canonical_tensor_functional F y).weighted_tensor_size T wt + Real.log A.card * F.d (y v) q := by
  refine BoundedTensorFunctional.weighted_fiber_support_transfer _ h0 wt fun n τ hτ => ?_
  have h1 := (canonical_tensor_functional F y).weighted_degree_sum_le (fun _ a => a) wt T n τ hτ
  have h2 := F.move (weighted_sum_on_count_fibre (fun _ a => a) T n τ) y v q (Fintype.piFinset fun _ => A)
    fun x hx => Fintype.mem_piFinset.2 fun i => hA _ ((multiplicities_and_nonvanishing hx).2 i)
  rw [Fintype.card_piFinset_const, Nat.cast_pow, Real.log_pow] at h2
  simp only [section_value_1] at h1 ⊢
  linarith

theorem marked_tensor_size_le {M : Type} [Fintype M] [DecidableEq M] {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (y : V → P)
    (wt : ∀ v, X v → ℝ) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (canonical_tensor_functional F y).weighted_tensor_size (marked_coordinate_weight S q c T) (fun v a => wt v a.1) ≤ (canonical_tensor_functional F y).weighted_tensor_size T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) :=
  FiniteNorm.marked_tensor_size_le F h0 y wt hS hc q

end h_arg_13792

section flat
variable (F : Flat)

theorem convex_on_weighted_tensor_size {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) :
    ConvexOn ℝ Set.univ fun p : (V → double_block_equiv) × (∀ v, X v → ℝ) => (canonical_tensor_functional F.toMonotoneTensorFunctional p.1).weighted_tensor_size T p.2 := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab => BoundedTensorFunctional.weighted_fiber_support_transfer _ h0 _ fun n τ hτ => ?_⟩
  have hp := mul_le_mul_of_nonneg_left ((canonical_tensor_functional F.toMonotoneTensorFunctional p.1).weighted_degree_sum_le (fun _ a => a) p.2 T n τ hτ) ha
  have hq := mul_le_mul_of_nonneg_left ((canonical_tensor_functional F.toMonotoneTensorFunctional q.1).weighted_degree_sum_le (fun _ a => a) q.2 T n τ hτ) hb
  have h1 := (F.convex_on_evaluation (weighted_sum_on_count_fibre (fun _ a => a) T n τ)).2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  have h2 : weighted_degree_sum (a • p + b • q).2 τ = a * weighted_degree_sum p.2 τ + b * weighted_degree_sum q.2 τ := by
    simp [weighted_degree_sum, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  simp only [section_value_1, smul_eq_mul, Prod.fst_add, Prod.smul_fst] at hp hq h1 ⊢
  linarith

theorem weighted_tensor_size_eq {T : (∀ v, X v) → ℚ} (y : V → double_block_equiv) (wt : ∀ v, X v → ℝ) (c : double_block_equiv) :
    (canonical_tensor_functional F.toMonotoneTensorFunctional fun v => y v + c).weighted_tensor_size T wt = (canonical_tensor_functional F.toMonotoneTensorFunctional y).weighted_tensor_size T wt := by
  have h (n : ℕ) (R : (∀ v, Fin n → X v) → ℚ) : F.val (is_term_eval_section R fun v => y v + c) = F.val (is_term_eval_section R y) :=
    F.base_estimate_of_norm_transform (is_term_eval_section R y) c
  simp only [BoundedTensorFunctional.weighted_tensor_size, section_value_1, h]

theorem weighted_tensor_size_scale (hF : F.finsupp_integer_weight_compatibility) {T : (∀ v, X v) → ℚ} (y : V → double_block_equiv) (wt : ∀ v, X v → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (canonical_tensor_functional F.toMonotoneTensorFunctional fun v => t • y v).weighted_tensor_size T (fun v a => t * wt v a) = t * (canonical_tensor_functional F.toMonotoneTensorFunctional y).weighted_tensor_size T wt := by
  have h (n : ℕ) (τ : ∀ v, X v → ℕ) (R : (∀ v, Fin n → X v) → ℚ) :
      (F.val (is_term_eval_section R fun v => t • y v) + weighted_degree_sum (fun v a => t * wt v a) τ) / n =
        t * ((F.val (is_term_eval_section R y) + weighted_degree_sum wt τ) / n) := by
    have h1 : F.val (is_term_eval_section R fun v => t • y v) = t * F.val (is_term_eval_section R y) := hF (is_term_eval_section R y) t ht
    have h2 : weighted_degree_sum (fun v a => t * wt v a) τ = t * weighted_degree_sum wt τ := by simp only [weighted_degree_sum, mul_sum, mul_assoc]
    rw [h1, h2, ← mul_add, mul_div_assoc]
  simp only [BoundedTensorFunctional.weighted_tensor_size, section_value_1, h]
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg ht]
  congr 1
  ext r
  constructor
  · rintro ⟨n, τ, hn, hτ, rfl⟩
    exact ⟨_, ⟨n, τ, hn, hτ, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨n, τ, hn, hτ, rfl⟩, rfl⟩
    exact ⟨n, τ, hn, hτ, rfl⟩
end flat

end Ari_102.FiniteConfigurations
