module

public import P.TraceDualEmbeddingOrthogonality_M31701

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteNorm
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  (F : MonotoneTensorFunctional P)

theorem weighted_tensor_size_product {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : (canonical_tensor_functional F y).weighted_tensor_size S ws + (canonical_tensor_functional F y).weighted_tensor_size T wt ≤
      (canonical_tensor_functional F y).weighted_tensor_size (exists_bounded_integer_kernel_generators S T) (fun v a => ws v a.1 + wt v a.2) := by
  refine le_of_linear_le_add_log
    (C := F.g y * ∑ v, (Fintype.card (X v) : ℝ) + F.g y * ∑ v, (Fintype.card (Y v) : ℝ)) fun n => ?_
  obtain ⟨σ, hσ, h1⟩ := (canonical_tensor_functional F y).exists_nonzero_weighted_fiber (fun _ a => a) ws hS n
  obtain ⟨τ, hτ, h2⟩ := (canonical_tensor_functional F y).exists_nonzero_weighted_fiber (fun _ a => a) wt hT n
  have h3 := (canonical_tensor_functional F y).tensor_weight_of_restriction (siegel_product_ne_zero hS hT) (fun v a => ws v a.1 + wt v a.2) (siegel_product_ne_zero hσ hτ)
    (fun v a => has_multiplicities a.1 (σ v) ∧ has_multiplicities a.2 (τ v)) (fun _ a i => (a.1 i, a.2 i))
    (fun z hz => by
      simp only [exists_bounded_integer_kernel_generators, abs_eq_of_prime_dvd, exists_uniform_valuation_bound_of_is_algebraic]
      rw [ite_eq_left fun v => (hz v).1, ite_eq_left fun v => (hz v).2, prod_mul_distrib])
    (fun z hz v => ⟨(multiplicities_and_nonvanishing (left_ne_zero_of_mul hz)).1 v, (multiplicities_and_nonvanishing (right_ne_zero_of_mul hz)).1 v⟩)
    (w := weighted_degree_sum ws σ + weighted_degree_sum wt τ) fun z hz => by
      rw [← sum_weights_eq_weighted_degree (left_ne_zero_of_mul hz), ← sum_weights_eq_weighted_degree (right_ne_zero_of_mul hz)]
      simp only [sum_add_distrib, le_refl]
  rw [section_value_1, F.mul _ _ y hσ hτ] at h3
  simp only [section_value_1, canonical_tensor_functional_value] at h1 h2
  linarith

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem fiber_sum_scaling (c : ℚ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ) :
    weighted_sum_on_count_fibre (fun _ a => a) (c • T) n τ = c ^ n • weighted_sum_on_count_fibre (fun _ a => a) T n τ := by
  funext z
  simp only [abs_eq_of_prime_dvd, exists_uniform_valuation_bound_of_is_algebraic, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, card_fin, mul_ite, mul_zero]

theorem weighted_tensor_size_smul_lower_bound {c : ℚ} (hc : c ≠ 0) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) :
    (canonical_tensor_functional F y).weighted_tensor_size T wt ≤ (canonical_tensor_functional F y).weighted_tensor_size (c • T) wt := by
  refine (canonical_tensor_functional F y).weighted_fiber_support_transfer hT wt fun n τ h => ?_
  have h1 := (canonical_tensor_functional F y).weighted_degree_sum_le (fun _ a => a) wt (c • T) n τ
    (by rw [fiber_sum_scaling]; exact smul_ne_zero (pow_ne_zero n hc) h)
  rwa [fiber_sum_scaling, section_value_1, F.smul (pow_ne_zero n hc)] at h1

theorem exists_common_integer_denominator_2 {ι : Type} [Fintype ι] (A : ι → Polynomial ℚ) : ∃ (q : ℚ) (B : ι → Polynomial ℤ),
    q ≠ 0 ∧ ∀ i, (B i).map (Int.castRingHom ℚ) = Polynomial.C q * A i := by
  classical
  choose b hb hb' using fun i => IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (A i)
  refine ⟨∏ i, (b i : ℚ), fun i => Polynomial.C (∏ j ∈ univ.erase i, b j) *
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i), ?_, fun i => ?_⟩
  · exact prod_ne_zero_iff.2 fun i _ => Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero (hb i))
  · have h : (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i)).map (Int.castRingHom ℚ) =
        Polynomial.C (b i : ℚ) * A i := by
      rw [Polynomial.C_mul', Int.cast_smul_eq_zsmul]
      exact hb' i
    rw [Polynomial.map_mul, h, Polynomial.map_C, ← mul_assoc, ← Polynomial.C_mul, ← prod_erase_mul _ _ (mem_univ i)]
    simp

theorem bilinear_support_weight_bound {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (h : polynomial_kernel_relation A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (canonical_tensor_functional F y).weighted_tensor_size S ws ≤ (canonical_tensor_functional F y).weighted_tensor_size T wt := by
  obtain ⟨q, B, hq, hB⟩ := exists_common_integer_denominator_2 fun p : Σ v, X v × Y v => A p.1 p.2.1 p.2.2
  have hc : q ^ Fintype.card V ≠ 0 := pow_ne_zero _ hq
  refine (weighted_tensor_size_smul_lower_bound F hc h0 y ws).trans ((canonical_tensor_functional F y).bilinear_transfer_weight_bound (A := fun v a b => B ⟨v, a, b⟩) (e := e)
    (fun x i hi => ?_) (smul_ne_zero hc h0) fun x z hz hB' => hw x z hz fun v wed_100 => hB' v ?_)
  · simp only [hB, prod_mul_distrib, prod_const, card_univ, mul_assoc, ← mul_sum, ← Polynomial.C_pow,
      Polynomial.coeff_C_mul, h x i hi, mul_ite, mul_zero, Pi.smul_apply, smul_eq_mul]
  · apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [hB, Polynomial.map_zero]
    simp [wed_100]

section push
variable {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ}

omit [DecidableEq V] in
theorem sum_fibers_comm {n : ℕ} (f : V → Fin n → ℝ) : ∑ v', ∑ i, ∑ v with h v = v', f v i = ∑ v, ∑ i, f v i := by
  rw [sum_comm, sum_comm (s := (univ : Finset V))]
  exact sum_congr rfl fun i _ => sum_fiberwise univ h fun v => f v i

theorem weighted_tensor_size_push_formula (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) : (canonical_tensor_functional F (y ∘ h)).weighted_tensor_size T wt ≤
    (canonical_tensor_functional F y).weighted_tensor_size (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) := by
  refine (canonical_tensor_functional F (y ∘ h)).weighted_fiber_support_transfer h0 wt fun n τ hτ => ?_
  rw [section_value_1, ← F.push' h, ← section_value_1]
  refine (canonical_tensor_functional F y).tensor_weight_of_restriction (push_ne_zero h0 h) _ (push_ne_zero hτ h)
    (fun v' a => ∀ v, h v = v' → has_multiplicities (a v) (τ v)) (fun _ a i v => a v i) (fun z hz => ?_) (fun z hz => ?_)
    fun z hz => ?_
  · simp only [push, abs_eq_of_prime_dvd, exists_uniform_valuation_bound_of_is_algebraic]
    rw [ite_eq_left fun v => hz (h v) v rfl]
  · rintro _ v rfl
    exact (multiplicities_and_nonvanishing hz).1 v
  · rw [← sum_weights_eq_weighted_degree hz wt, ← sum_fibers_comm h]
    refine (sum_congr rfl fun v' _ => sum_congr rfl fun i _ => sum_congr rfl fun v wed_100 => ?_).le
    rw [(mem_filter.1 wed_100).2]

theorem weighted_tensor_size_push_le (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (canonical_tensor_functional F y).weighted_tensor_size (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) ≤ (canonical_tensor_functional F (y ∘ h)).weighted_tensor_size T wt := by
  refine (canonical_tensor_functional F y).weighted_fiber_support_transfer (push_ne_zero h0 h) _ fun n τ hτ => ?_
  set c : V → ℝ := fun v => ∑ a : ∀ v, X v, wt v (a v) * τ (h v) a with hc
  have hres : BasedComparisonFamily (weighted_sum_on_count_fibre (fun _ a => a) (push h T) n τ) (push h (mat_100 T wt n c)) := by
    refine based_comparison_of_support (fun v' a => has_multiplicities a (τ v')) (fun _ a v i => a i v) (fun z hz => ?_)
      fun z hz => (multiplicities_and_nonvanishing hz).1
    simp only [push, abs_eq_of_prime_dvd, mat_100, exists_uniform_valuation_bound_of_is_algebraic]
    rw [ite_eq_left hz, ite_eq_left fun v => (hz (h v)).trace_dual_embedding_orthogonality fun a => wt v (a v)]
  have h_loc_11894 : mat_100 T wt n c ≠ 0 := fun h1 => hres.local_factor_congruence hτ (by rw [h1]; rfl)
  have h1 := (canonical_tensor_functional F (y ∘ h)).weighted_tensor_size_shift h0 wt h_loc_11894
  have h2 := F.exists_residue_specialization hres y
  have h3 : weighted_degree_sum (fun v' (a : ∀ v, X v) => ∑ v with h v = v', wt v (a v)) τ = ∑ v, c v := by
    rw [weighted_degree_sum, ← sum_fiberwise univ h c]
    refine sum_congr rfl fun v' _ => ?_
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun v wed_100 => by simp only [hc, (mem_filter.1 wed_100).2]
  rw [F.push'] at h2
  simp only [section_value_1] at h1 ⊢
  linarith

end push
end Ari_102.FiniteConfigurations.FiniteNorm
