module

public import P.TraceDualEmbeddingOrthogonality_M31701

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteNorm
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] (F : MonotoneTensorFunctional P)

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] in
private theorem kernel_generators_ne_zero {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    exists_bounded_integer_kernel_generators S T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v, z v), mul_ne_zero hx hz⟩

theorem weighted_tensor_size_product {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0)
    (hT : T ≠ 0) (ws : ∀ v, X v → ℝ) (wt : ∀ v, Y v → ℝ) :
    (canonical_tensor_functional F y).weighted_tensor_size S ws + (canonical_tensor_functional F y).weighted_tensor_size T wt ≤
      (canonical_tensor_functional F y).weighted_tensor_size (exists_bounded_integer_kernel_generators S T) (fun v a => ws v a.1 + wt v a.2) := by
  refine le_of_linear_le_add_log (C := (canonical_tensor_functional F y).G * ((∑ v, (Fintype.card (X v) : ℝ)) +
    ∑ v, (Fintype.card (Y v) : ℝ))) fun n => ?_
  obtain ⟨σ, hσ, hs⟩ := (canonical_tensor_functional F y).exists_nonzero_weighted_fiber (fun _ a => a) ws hS n
  obtain ⟨τ, hτ, ht⟩ := (canonical_tensor_functional F y).exists_nonzero_weighted_fiber (fun _ a => a) wt hT n
  have key := (canonical_tensor_functional F y).tensor_weight_of_restriction (kernel_generators_ne_zero hS hT) (fun v a => ws v a.1 + wt v a.2)
    (kernel_generators_ne_zero hσ hτ) (fun v a => has_multiplicities a.1 (σ v) ∧ has_multiplicities a.2 (τ v)) (fun v a i => (a.1 i, a.2 i))
    (fun z hz => by
      simp [exists_bounded_integer_kernel_generators, abs_eq_of_prime_dvd, hz, exists_uniform_valuation_bound_of_is_algebraic, prod_mul_distrib])
    (fun z hz v => ⟨(multiplicities_and_nonvanishing (mul_ne_zero_iff.1 hz).1).1 v,
      (multiplicities_and_nonvanishing (mul_ne_zero_iff.1 hz).2).1 v⟩) (w := weighted_degree_sum ws σ + weighted_degree_sum wt τ) fun z hz => by
      rw [← sum_weights_eq_weighted_degree (mul_ne_zero_iff.1 hz).1 ws, ← sum_weights_eq_weighted_degree (mul_ne_zero_iff.1 hz).2 wt,
        ← sum_add_distrib]
      simp only [← sum_add_distrib, le_refl]
  simp only [section_value_1, F.mul _ _ y hσ hτ] at key hs ht
  linarith

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem fiber_sum_scaling (c : ℚ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ) :
    weighted_sum_on_count_fibre (fun _ a => a) (c • T) n τ = c ^ n • weighted_sum_on_count_fibre (fun _ a => a) T n τ := by
  ext
  simp [weighted_sum_on_count_fibre, exists_uniform_valuation_bound_of_is_algebraic, prod_mul_distrib]

theorem weighted_tensor_size_smul_lower_bound {c : ℚ} (hc : c ≠ 0) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (y : V → P)
    (wt : ∀ v, X v → ℝ) : (canonical_tensor_functional F y).weighted_tensor_size T wt ≤ (canonical_tensor_functional F y).weighted_tensor_size (c • T) wt := by
  refine (canonical_tensor_functional F y).weighted_fiber_support_transfer hT wt fun n τ hp => ?_
  have h := (canonical_tensor_functional F y).weighted_degree_sum_le (fun _ a => a) wt (c • T) n τ
    (by rw [fiber_sum_scaling]; exact smul_ne_zero (pow_ne_zero _ hc) hp)
  simp only [section_value_1, fiber_sum_scaling, F.smul (pow_ne_zero _ hc)] at h ⊢
  exact h

theorem exists_common_integer_denominator_2 {ι : Type} [Fintype ι] (A : ι → Polynomial ℚ) :
    ∃ (q : ℚ) (B : ι → Polynomial ℤ),
      q ≠ 0 ∧ ∀ i, (B i).map (Int.castRingHom ℚ) = Polynomial.C q * A i := by
  classical
  choose b hb hB using fun i => IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (A i)
  refine ⟨∏ i, (b i : ℚ), fun i => Polynomial.C (∏ j ∈ univ.erase i, b j) *
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i),
    prod_ne_zero_iff.2 fun i _ => by exact_mod_cast nonZeroDivisors.ne_zero (hb i), fun i => ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C, ← prod_erase_mul _ _ (mem_univ i)]
  erw [hB i]
  simp [Algebra.smul_def, mul_assoc]

theorem bilinear_support_weight_bound {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P)
    (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (h : polynomial_kernel_relation A e S T) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) →
      ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (canonical_tensor_functional F y).weighted_tensor_size S ws ≤ (canonical_tensor_functional F y).weighted_tensor_size T wt := by
  obtain ⟨q, B, hq, hB⟩ := exists_common_integer_denominator_2 fun k : Σ v, X v × Y v => A k.1 k.2.1 k.2.2
  have hq' := pow_ne_zero (Fintype.card V) hq
  refine (weighted_tensor_size_smul_lower_bound F hq' h0 y ws).trans <| (canonical_tensor_functional F y).bilinear_transfer_weight_bound (A := fun v a b => B ⟨v, a, b⟩)
    (e := e) ?_ (smul_ne_zero hq' h0) fun x z hz hA => hw x z hz fun v wed_100 => hA v ?_
  · simp only [weighted_integer_polynomial_family_condition, polynomial_kernel_relation] at h ⊢
    intro x i hi
    simp only [hB, prod_mul_distrib, prod_const, card_univ, ← Polynomial.C_pow, mul_assoc,
      ← mul_sum, Polynomial.coeff_C_mul, h x i hi, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  · exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simp [hB, wed_100])

section push
variable {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ}

omit [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq V'] [Fintype V] [Fintype V'] in
private theorem push_ne_zero_1 (h0 : T ≠ 0) : push h T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun _ v => x v, hx⟩

theorem weighted_tensor_size_push_formula (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (canonical_tensor_functional F (y ∘ h)).weighted_tensor_size T wt ≤
      (canonical_tensor_functional F y).weighted_tensor_size (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) := by
  refine (canonical_tensor_functional F (y ∘ h)).weighted_fiber_support_transfer h0 wt fun n τ hp => ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hp
  have key := (canonical_tensor_functional F y).tensor_weight_of_restriction (push_ne_zero_1 h h0)
    (fun v' a => ∑ v with h v = v', wt v (a v)) (R := push h (weighted_sum_on_count_fibre (fun _ a => a) T n τ))
    (Function.ne_iff.2 ⟨fun _ v => x v, hx⟩)
    (fun v' a => ∀ v, h v = v' → has_multiplicities (a v) (τ v)) (fun _ a i v => a v i)
    (fun z hz => by simp [push, abs_eq_of_prime_dvd, fun v => hz (h v) v rfl]; rfl)
    (fun z hz v' v wed_100 => by subst wed_100; exact (multiplicities_and_nonvanishing (z := fun v => z (h v) v) hz).1 v)
    (w := weighted_degree_sum wt τ) fun z hz => by
      rw [← sum_weights_eq_weighted_degree (z := fun v => z (h v) v) hz wt,
        ← sum_fiberwise univ h fun v => ∑ i, wt v (z (h v) v i)]
      refine (sum_congr rfl fun v' _ => ?_).le
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2]
  simp only [section_value_1, F.push'] at key ⊢
  exact key

theorem weighted_tensor_size_push_le (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (canonical_tensor_functional F y).weighted_tensor_size (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) ≤
      (canonical_tensor_functional F (y ∘ h)).weighted_tensor_size T wt := by
  refine (canonical_tensor_functional F y).weighted_fiber_support_transfer (push_ne_zero_1 h h0) _ fun n τ hp => ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hp
  have h1 : ∀ x, (∀ v', has_multiplicities (x v') (τ v')) → weighted_sum_on_count_fibre (fun _ a => a) (push h T) n τ x =
      push h (mat_100 T wt n fun v => ∑ a, wt v (a v) * τ (h v) a) fun v' v i => x v' i v := by
    intro x hx
    simp [abs_eq_of_prime_dvd, hx, push, mat_100, fun v => (hx (h v)).trace_dual_embedding_orthogonality fun a => wt v (a v)]
    rfl
  have hc := (canonical_tensor_functional F (y ∘ h)).weighted_tensor_size_shift h0 wt
    (Function.ne_iff.2 ⟨_, (h1 x fun v' => (multiplicities_and_nonvanishing hx).1 v') ▸ hx⟩)
  have hres := F.exists_residue_specialization (based_comparison_of_support (fun v' a => has_multiplicities a (τ v')) (fun _ a v i => a i v) h1
    fun x hx => (multiplicities_and_nonvanishing hx).1) y
  have e : weighted_degree_sum (fun v' a => ∑ v with h v = v', wt v (a v)) τ =
      ∑ v, ∑ a, wt v (a v) * τ (h v) a := by
    rw [weighted_degree_sum, ← sum_fiberwise univ h]
    refine sum_congr rfl fun v' _ => ?_
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun v wed_100 => by rw [(mem_filter.1 wed_100).2]
  simp only [section_value_1, F.push'] at hc hres ⊢
  linarith

end push
end Ari_102.FiniteConfigurations.FiniteNorm
