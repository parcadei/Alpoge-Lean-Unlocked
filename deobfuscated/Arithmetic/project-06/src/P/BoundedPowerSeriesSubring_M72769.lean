module

public import P.ChainOfInjectiveReindexing_M07105
import P.ExistsBoundedConjugateCocharacter_M80834

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev bounded_power_series_subring (D OrthogonalMatrixSplitting : Type) :=
  Σ q : finite_pair_index_1 D OrthogonalMatrixSplitting ⊕ PairedRepresentationBounds D OrthogonalMatrixSplitting, Fin (q.elim (fun _ => 640) fun _ => 1279)

open Ari_102.PolynomialEliminationData.dedekind_bound_1.DirectionalValuationData in
theorem star (D OrthogonalMatrixSplitting : Type) [Fintype D] [Fintype OrthogonalMatrixSplitting] (c : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c', ∀ (𝒜 : PeriodDomainRepresentation) (X : Type) [Fintype X] (π : D → Equiv.Perm X) nR N K (B : ℕ) (Ψ : ℝ), 𝒜.AffineRelationSystem → 𝒜.k < 𝒜.km →
    commutator_eq_pairing_smul 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) →
    finite_encoding_bound 𝒜 c nR N (fun (k : D × ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting) b o => (valuation_bound_polynomial_eval π k.1 b o, cond b k.2.2 k.2.1)) K Ψ →
    c' * (K + 1) < 𝒜.z → card X * card (D × ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting) * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb →
    c' * card X * 𝒜.Γ.hom_100 c' ≤ 𝒜.nb →
    finite_encoding_bound (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X)) (fun (k : bounded_power_series_subring D OrthogonalMatrixSplitting) b => abs_sum_le_of_forall_le π k.1 b)
      (c' * (K + 1)) ((1 + δ) * (Ψ / 640) + c' * card X + c' * (𝒜.z * 𝒜.σ₁)) := by
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ (1 + ε) ^ 2 = 1 + δ :=
    ⟨√(1 + δ) - 1, sub_pos.2 (Real.lt_sqrt_of_sq_lt (by linarith)), by
      rw [add_sub_cancel, Real.sq_sqrt (by linarith)]⟩
  obtain ⟨t, ht⟩ := exists_nat_ge (1 + δ + 2 * ((1 + ε) * (1 + ε⁻¹)))
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = card (PairedRepresentationBounds D OrthogonalMatrixSplitting) * (14 * c + 1400 + 2) + (14 * c + 1400) := ⟨_, rfl⟩
  obtain ⟨c₂, hn⟩ := norm (finite_pair_index_1 D OrthogonalMatrixSplitting ⊕ PairedRepresentationBounds D OrthogonalMatrixSplitting) (Fin 5) encard_ge_of_short_vector (by rintro (_ | _) <;> simp)
    (card (finite_pair_index_1 D OrthogonalMatrixSplitting) * (c₁ + 2) + card (ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting) + card (PairedRepresentationBounds D OrthogonalMatrixSplitting × Fin 4) + 22 * c₁ + 7000) hε
  obtain ⟨c', hc'⟩ : ∃ c', c' = 2 * c₂ + 40 + (t + 4) * card (PairedRepresentationBounds D OrthogonalMatrixSplitting) + t + card (ArithmeticCompatibility D OrthogonalMatrixSplitting) + c := ⟨_, rfl⟩
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ ok hk ⟨A, ⟨ψ, hψ, hsplit⟩, hA⟩
    ⟨R, Λ, _, _, cl, n, scaled_pair_sum, V, hR, h_loc_12785, hst, h_loc_25128, hK, hΨ⟩ hz hB hnb log_height_le_of_size_bound => ?_⟩
  have hG : 4 * card (PairedRepresentationBounds D OrthogonalMatrixSplitting) ≤ (t + 4) * card (PairedRepresentationBounds D OrthogonalMatrixSplitting) := Nat.mul_le_mul_right _ (by omega)
  have h_loc_21352 : c₂ * (2 * K + 1) + 40 * (K + 1) ≤ c' * (K + 1) :=
    le_trans (by nlinarith) (Nat.mul_le_mul_right (K + 1) (by omega : 2 * c₂ + 40 ≤ c'))
  obtain ⟨V', h_arg_10271, s₁⟩ := exists_dual_tangent_expansion ok hk hψ h_loc_12785 (fun k o ω => (hK k o ω).trans (by omega)) (hR.trans hnb)
    (le_trans (by
      rw [Fintype.card_prod, mul_comm (card X)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (homogeneous_vanishing_bound_mono (by omega))) log_height_le_of_size_bound)
    (le_trans (by
      rw [Fintype.card_prod, Fintype.card_prod _ X]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (le_trans (WeightedIrreducibilityBounds.fin.mono (by omega)) pow_le_homogeneous_vanishing_bound)) log_height_le_of_size_bound) hst
  obtain ⟨n', hn'⟩ : ∃ n' : PrimitiveIdempotentData D OrthogonalMatrixSplitting → X → (R ⊕ ((PairedRepresentationBounds D OrthogonalMatrixSplitting × X) × Fin 𝒜.z) × (Bool ⊕ Unit) → F) → ℕ,
    n' = fun k o ω => n k o fun r => ω (.inl r) := ⟨_, rfl⟩
  rw [← hn'] at s₁
  have h_loc_11992 : ∀ k o, fin_orthonormal_basis 𝒜.Γ c (n' k o) := fun k o => hn' ▸ (h_loc_25128 k o).comp _
  have hK' : ∀ k o ω, n' k o ω ≤ K := fun k o ω => hn' ▸ hK ..
  have h_loc_20096 : ∀ ω, Num_100 𝒜.σ₁ (extend_pair_index scaled_pair_sum (𝒜.P.i₀ + 𝒜.k)) ω → ∑ k, ∑ o, (n' k o ω : ℝ) ^ 2 ≤ Ψ :=
    fun ω hω => hn' ▸ hΨ _ (prime_power_window_restrict_left_1 hω)
  have hμ := fun o => hc₁ ▸ conjugate_cocharacter_bound (fun u b => Sum.inr (u, b)) o h_loc_11992
  have exists_complementary_rank_minor : ∀ ω o g row, (exists_bounded_conjugate_cocharacter n' (fun u b => Sum.inr (u, b)) o ω g).2 row ≤
      8 * eval_eq_zero_of_aeval_eq_zero_of_indep (exists_bounded_conjugate_cocharacter n' (fun u b => Sum.inr (u, b)) o ω g).1 := fun ω o g row =>
    row_state_size_le_eight_mul (c := eval_eq_zero_of_aeval_eq_zero_of_indep (representation_indices (n' · · ω) o g)) (by have := representation_index_size_bounds (n := (n' · · ω)) o g; have := hK' (paired_compatibility_data g) o ω; omega)
  have s₂ := DirectionalValuationData.product_expansion_of_local_factors (𝒜 := 𝒜.next 1) hA hsplit hμ hK' (by dsimp only; omega) (fun ω hω => exists_quartic_decomposition (h_loc_20096 ω hω) hB) s₁
  have s₃ := rational_box_approximation_of_orthonormal (𝒜 := 𝒜.next 1) (fun o => (hμ o).map opt) (fun _ _ _ => rfl) s₂
  refine (hn (𝒜.next 1) X X _ _ (fun q b => abs_sum_le_of_forall_le π q b) _ (2 * K) _ (3 * B) _ _ V' h_arg_10271
    (fun q b => (abs_sum_le_of_forall_le π q b).injective)
    (fun q p o => (paired_orthonormal_basis (fun k o => (h_loc_11992 k o).mono (by omega)) hμ (fun o => (hμ o).map opt) q p o).mono (by omega))
    (s₃.mono (by omega) le_rfl) (fun q p o ω => representation_row_bound (fun _ _ => rfl) (exists_complementary_rank_minor ω) (hK' · · ω) q p o)
    (by dsimp only; omega)
    (fun ω hω => (norm_bound_le_triple_sum (fun _ _ => rfl) (exists_complementary_rank_minor ω)).trans (Nat.mul_le_mul_left 3 (exists_quartic_decomposition (h_loc_20096 ω hω) hB)))
    fun ω hω => paired_sum_squares_bound (𝒜 := 𝒜.next 1) hε (fun k o => (hK' k o ω).trans (by dsimp only; omega)) (count_active_bits_le hω)
      (h_loc_20096 ω hω)).mono (by omega) ?_ ?_ (by omega) ?_
  · have : card (PairedRepresentationBounds D OrthogonalMatrixSplitting) * 3 ≤ c' := by omega
    rw [Fintype.card_sum, Fintype.card_prod,        Fintype.card_prod, Fintype.card_prod _ X, Fintype.card_fin,
      show card (Bool ⊕ Unit) = 3 by simp]
    nlinarith [Nat.mul_le_mul_right (card           X * 𝒜.z) this]
  · nlinarith [Nat.mul_le_mul_right B (by omega : 31 ≤ c'),
      Nat.mul_le_mul_right (card X) (by omega : 4 * card (PairedRepresentationBounds D OrthogonalMatrixSplitting) ≤ c')]
  · have pos : 0 ≤ (1 + ε) * (1 + ε⁻¹) := by positivity
    have h1 : ((1 + δ) * card (PairedRepresentationBounds D OrthogonalMatrixSplitting) + c₂ : ℝ) ≤ c' := by
      have : t * card (PairedRepresentationBounds D OrthogonalMatrixSplitting) + c₂ ≤ c' := by rw [add_mul] at hc'; omega
      refine le_trans ?_ (Nat.cast_le.2 this); push_cast; gcongr; linarith
    have h2 : (2 * ((1 + ε) * (1 + ε⁻¹)) : ℝ) ≤ c' :=
      le_trans (by linarith) (Nat.cast_le.2 (by omega : t ≤ c'))
    have h3 := mul_le_mul_of_nonneg_right h1 (card X).cast_nonneg
    have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁)
    rw [← hεδ] at h3 ⊢
    dsimp only
    linarith

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
