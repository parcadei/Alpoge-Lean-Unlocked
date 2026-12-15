module

public import P.ExistsNonzeroWeightedFiber_M62443

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V A : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

namespace FiniteNorm

theorem le_of_linear_le_add_log {a b C : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + C * Real.log (n + 1)) : a ≤ b := by
  have h1 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
    have h2 := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    refine h2.congr fun n => ?_
    simp
  have h3 : Tendsto (fun n : ℕ => b + C * (Real.log ((n : ℝ) + 1) / n)) atTop (𝓝 (b + C * 0)) :=
    tendsto_const_nhds.add (h1.const_mul C)
  rw [mul_zero, add_zero] at h3
  refine ge_of_tendsto h3 ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine le_of_mul_le_mul_left ((h n).trans_eq ?_) hn'
  field_simp

theorem sum_eq_sum_weight_mul_card_fiber {ι : Type} [Fintype ι] [DecidableEq A] (w : A → ℝ) (a : ι → A) :
    ∑ i, w (a i) = ∑ l, w l * (#{i | a i = l} : ℕ) := by
  rw [← sum_fiberwise univ a]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl (g := fun _ => w l) fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul, mul_comm]

def has_multiplicities {n : ℕ} (a : Fin n → A) (τ : A → ℕ) : Prop := open Classical in ∀ l, #{i | a i = l} = τ l

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem abs_eq_of_prime_dvd (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ) (z : ∀ v, Fin n → X v) :
    weighted_sum_on_count_fibre (fun _ a => a) T n τ z = open Classical in if ∀ v, has_multiplicities (z v) (τ v) then exists_uniform_valuation_bound_of_is_algebraic n T z else 0 := by
  unfold weighted_sum_on_count_fibre has_multiplicities
  congr

theorem has_multiplicities.trace_dual_embedding_orthogonality {n : ℕ} {a : Fin n → A} {τ : A → ℕ} (h : has_multiplicities a τ) (w : A → ℝ) :
    ∑ i, w (a i) = ∑ l, w l * τ l := by
  classical
  rw [sum_eq_sum_weight_mul_card_fiber]
  exact sum_congr rfl fun l _ => by rw [← h l]

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem multiplicities_and_nonvanishing {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, X v → ℕ} {z : ∀ v, Fin n → X v}
    (h : weighted_sum_on_count_fibre (fun _ a => a) T n τ z ≠ 0) : (∀ v, has_multiplicities (z v) (τ v)) ∧ ∀ i, T (fun v => z v i) ≠ 0 := by
  classical
  rw [abs_eq_of_prime_dvd] at h
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
  exact ⟨h1, fun i => prod_ne_zero_iff.1 h2 i (mem_univ i)⟩

omit [DecidableEq V] in
theorem sum_weights_eq_weighted_degree {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, X v → ℕ} {z : ∀ v, Fin n → X v}
    (h : weighted_sum_on_count_fibre (fun _ a => a) T n τ z ≠ 0) (wt : ∀ v, X v → ℝ) : ∑ v, ∑ i, wt v (z v i) = weighted_degree_sum wt τ :=
  sum_congr rfl fun v _ => ((multiplicities_and_nonvanishing h).1 v).trace_dual_embedding_orthogonality (wt v)

def mat_100 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n : ℕ) (c : V → ℝ) (z : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v, ∑ i, wt v (z v i) = c v then exists_uniform_valuation_bound_of_is_algebraic n T z else 0

theorem based_comparison_of_support {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (p : ∀ v, X v → Prop)
    (g : ∀ v, X v → Y v) (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v))
    (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v)) : BasedComparisonFamily S T := by
  classical
  refine BasedComparisonFamily.fg_adjoin_and_is_transcendence_basis (fun v a => if p v a then 1 else 0) g fun x => ?_
  rw [Fintype.prod_boole]
  split_ifs with h
  · rw [one_mul, h1 x h]
  · rw [zero_mul]
    exact not_not.1 fun hx => h (h0 x hx)

end FiniteNorm
open FiniteNorm

namespace BoundedTensorFunctional
variable (φ : BoundedTensorFunctional V)

theorem weighted_fiber_support_transfer {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ) {b : ℝ}
    (h : ∀ n τ, weighted_sum_on_count_fibre (fun _ a => a) T n τ ≠ 0 → φ.val (weighted_sum_on_count_fibre (fun _ a => a) T n τ) + weighted_degree_sum wt τ ≤ n * b) :
    φ.weighted_tensor_size T wt ≤ b := by
  obtain ⟨τ, hτ, -⟩ := φ.exists_nonzero_weighted_fiber (fun _ a => a) wt h0 1
  refine csSup_le ⟨_, 1, τ, one_pos, hτ, rfl⟩ ?_
  rintro _ ⟨n, σ, hn, hσ, rfl⟩
  rw [div_le_iff₀ (Nat.cast_pos.2 hn), mul_comm]
  exact h n σ hσ

theorem weighted_tensor_size_reindex {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (p : ∀ v, X v → Prop) (g : ∀ v, X v → Y v)
    (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v)) (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v))
    (wt : ∀ v, Y v → ℝ) : φ.weighted_tensor_size S (fun v a => wt v (g v a)) ≤ φ.weighted_tensor_size T wt := by
  classical
  refine φ.exists_dependent_tuple (fun v a b => if b = g v a then (if p v a then 1 else 0) else 0) (fun x => ?_) hS ?_
  · have := tensor_graph_transform (fun v a => if p v a then (1 : ℚ) else 0) g T x
    rw [Fintype.prod_boole] at this
    push_cast
    refine Eq.trans ?_ this.symm
    split_ifs with h
    · rw [one_mul, h1 x h]
    · rw [zero_mul]
      exact not_not.1 fun hx => h (h0 x hx)
  · intro x z _ hz
    exact (sum_congr rfl fun v _ => by rw [(ite_ne_right_iff.1 (hz v)).1]).le

theorem tensor_weight_of_restriction {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (wt : ∀ v, X v → ℝ) {n : ℕ} {R : (∀ v, Z v) → ℚ} (hR : R ≠ 0)
    (p : ∀ v, Z v → Prop) (g : ∀ v, Z v → Fin n → X v)
    (h1 : ∀ z, (∀ v, p v (z v)) → R z = exists_uniform_valuation_bound_of_is_algebraic n T fun v => g v (z v)) (h0 : ∀ z, R z ≠ 0 → ∀ v, p v (z v)) {w : ℝ}
    (hw : ∀ z, R z ≠ 0 → w ≤ ∑ v, ∑ i, wt v (g v (z v) i)) : φ.val R + w ≤ n * φ.weighted_tensor_size T wt := by
  have h2 := φ.weighted_tensor_size_reindex hR p g h1 h0 fun v a => ∑ i, wt v (a i)
  have h3 := φ.weighted_tensor_size_le_add hR (wt := 0) (coordinate_absolute_weight := fun v a => ∑ i, wt v (g v a i)) (c := -w) fun z hz => by
    simpa using hw z hz
  rw [φ.tensor_size_zero hR] at h3
  rw [φ.weighted_tensor_size_pow hT] at h2
  linarith

theorem weighted_tensor_size_shift {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (wt : ∀ v, X v → ℝ) {n : ℕ} {c : V → ℝ} (h : mat_100 T wt n c ≠ 0) :
    φ.val (mat_100 T wt n c) + ∑ v, c v ≤ n * φ.weighted_tensor_size T wt :=
  φ.tensor_weight_of_restriction hT wt h (fun v a => ∑ i, wt v (a i) = c v) (fun _ a => a) (fun _ hz => ite_eq_left hz)
    (fun _ hz => (ite_ne_right_iff.1 hz).1)
    fun _ hz => (sum_congr rfl fun v _ => (ite_ne_right_iff.1 hz).1 v).ge

end BoundedTensorFunctional
end Ari_102.FiniteConfigurations
