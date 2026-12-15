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
    ∃ c', ∀ (𝒜 : PeriodDomainRepresentation) (X : Type) [Fintype X] (π : D → Equiv.Perm X) nR N K (B : ℕ) (Ψ : ℝ),
    𝒜.AffineRelationSystem → 𝒜.k < 𝒜.km →
    commutator_eq_pairing_smul 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) →
    finite_encoding_bound 𝒜 c nR N (fun (k : D × ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting) b o => (valuation_bound_polynomial_eval π k.1 b o, cond b k.2.2 k.2.1)) K Ψ →
    c' * (K + 1) < 𝒜.z → card X * card (D × ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting) * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb →
    c' * card X * 𝒜.Γ.hom_100 c' ≤ 𝒜.nb →
    finite_encoding_bound (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X))
      (fun (k : bounded_power_series_subring D OrthogonalMatrixSplitting) b => abs_sum_le_of_forall_le π k.1 b)
      (c' * (K + 1)) ((1 + δ) * (Ψ / 640) + c' * card X + c' * (𝒜.z * 𝒜.σ₁)) := by
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = card (PairedRepresentationBounds D OrthogonalMatrixSplitting) * (14 * c + 1400 + 2) + (14 * c + 1400) := ⟨_, rfl⟩
  obtain ⟨ε, hε0, h_loc_6186⟩ : ∃ ε : ℝ, 0 < ε ∧ (1 + ε) ^ 2 = 1 + δ :=
    ⟨√(1 + δ) - 1, by simpa using Real.sqrt_lt_sqrt zero_le_one (by linarith : 1 < 1 + δ),
      by simpa using Real.sq_sqrt (by linarith : 0 ≤ 1 + δ)⟩
  obtain ⟨t, ht⟩ := exists_nat_ge (1 + δ + 2 * (1 + ε) * (1 + ε⁻¹))
  obtain ⟨c₂, hc₂⟩ := norm (finite_pair_index_1 D OrthogonalMatrixSplitting ⊕ PairedRepresentationBounds D OrthogonalMatrixSplitting) (Fin 5) encard_ge_of_short_vector (by rintro (_ | _) <;> simp)
    (card (finite_pair_index_1 D OrthogonalMatrixSplitting) * (c₁ + 2) + card (ArithmeticCompatibility D OrthogonalMatrixSplitting × ArithmeticCompatibility D OrthogonalMatrixSplitting) + card (PairedRepresentationBounds D OrthogonalMatrixSplitting × Fin 4) + 22 * c₁ + 7000)
    hε0
  obtain ⟨c', hc'⟩ : ∃ c', c' = 2 * c₂ + 40 + t * card (PairedRepresentationBounds D OrthogonalMatrixSplitting) + 4 * card (PairedRepresentationBounds D OrthogonalMatrixSplitting) + t +
    card (ArithmeticCompatibility D OrthogonalMatrixSplitting) + c := ⟨_, rfl⟩
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ ok hk hX h_le_7064 hz hB hnR hnb => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, scaled_pair_sum, V, hR, hV, hS, hO, hK, hΨ⟩ := h_le_7064
  obtain ⟨A, ⟨ψ, hψ, h_loc_23242⟩, hA⟩ := hX
  have h2K : 2 * (K + 1) ≤ c' * (K + 1) := Nat.mul_le_mul_right _ (by omega)
  have h_loc_21352 : K < 𝒜.z := by omega
  have hzs : 𝒜.z ≤ 𝒜.Γ.hom_100 c' := (Nat.le_self_pow (by omega) _).trans pow_le_homogeneous_vanishing_bound
  obtain ⟨V', hV', hS'⟩ := exists_dual_tangent_expansion ok hk hψ hV (fun _ _ _ => (hK ..).trans h_loc_21352.le)
    (hR.trans hnR)
    (le_trans (by
      rw [Fintype.card_prod, mul_comm (card X)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (homogeneous_vanishing_bound_mono (by omega))) hnb)
    (le_trans (by
      rw [Fintype.card_prod _ (Fin _), Fintype.card_prod (PairedRepresentationBounds D OrthogonalMatrixSplitting) X, Fintype.card_fin]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hzs) hnb) hS
  set bit := fun u b => (.inr (u, b) : R ⊕ ((PairedRepresentationBounds D OrthogonalMatrixSplitting × X) × Fin 𝒜.z) × (Bool ⊕ Unit))
  set n' := fun k o (ω : R ⊕ ((PairedRepresentationBounds D OrthogonalMatrixSplitting × X) × Fin 𝒜.z) × (Bool ⊕ Unit) → F) =>
    n k o fun r => ω (.inl r)
  have form_nonneg_of_mem : ∀ k o, fin_orthonormal_basis 𝒜.Γ c (n' k o) := fun k o => (hO k o).comp Sum.inl
  have hμ : ∀ o, fin_orthonormal_basis 𝒜.Γ c₁ (exists_bounded_conjugate_cocharacter n' bit o) := fun o => by rw [hc₁]; exact conjugate_cocharacter_bound bit o form_nonneg_of_mem
  have ho : ∀ o, fin_orthonormal_basis 𝒜.Γ c₁ fun ω => opt (exists_bounded_conjugate_cocharacter n' bit o ω) := fun o => (hμ o).map opt
  have h_ne_zero_472 : ∀ k o ω, n' k o ω ≤ K := fun _ _ _ => hK ..
  have hr : ∀ ω o g row, (exists_bounded_conjugate_cocharacter n' bit o ω g).2 row ≤ 8 * eval_eq_zero_of_aeval_eq_zero_of_indep (exists_bounded_conjugate_cocharacter n' bit o ω g).1 := fun ω o g _ =>
    row_state_size_le_eight_mul ((Nat.div_le_self _ _).trans ((min_le_left _ _).trans ((h_ne_zero_472 _ o ω).trans h_loc_21352.le)))
  have h_le_3270 : c₂ * (2 * K + 1) ≤ c' * (K + 1) := by
    nlinarith [Nat.mul_le_mul_right (K + 1) (show 2 * c₂ ≤ c' by omega)]
  have analytic_condition_12 := rational_box_approximation_of_orthonormal (𝒜 := 𝒜.next 1) ho (by intros; rfl) (product_expansion_of_local_factors hA h_loc_23242 hμ h_ne_zero_472
    (by show 2 * K ≤ 𝒜.z; omega) (fun ω h => exists_quartic_decomposition (hΨ _ (prime_power_window_restrict_left_1 h)) hB) hS')
  refine (hc₂ (𝒜.next 1) X X _ _ (abs_sum_le_of_forall_le π · ·)
    (fun q p o ω => norm_sq_mul_pow_le_sum_of_squares π cl (n' · · ω) (exists_bounded_conjugate_cocharacter n' bit · ω) (fun o => opt (exists_bounded_conjugate_cocharacter n' bit o ω)) q p o)
    (2 * K) _ (3 * B) _ _ _ hV' (fun _ _ => Equiv.injective _)
    (fun q p o => (paired_orthonormal_basis (fun _ _ => (form_nonneg_of_mem ..).mono (by omega)) hμ ho q p o).mono (by omega))
    (analytic_condition_12.mono (by omega) le_rfl) (fun q p o ω => representation_row_bound (by intros; rfl) (hr ω) (h_ne_zero_472 · · ω) q p o)
    (h_le_3270.trans_lt hz)
    (fun ω h => (norm_bound_le_triple_sum (by intros; rfl) (hr ω)).trans
      (Nat.mul_le_mul_left 3 (exists_quartic_decomposition (hΨ _ (prime_power_window_restrict_left_1 h)) hB)))
    (fun ω h => paired_sum_squares_bound (bit := bit) hε0 (fun k o => (h_ne_zero_472 k o ω).trans h_loc_21352.le)
      (count_active_bits_le h) (hΨ _ (prime_power_window_restrict_left_1 h)))).mono (by omega) ?_ ?_ h_le_3270 ?_
  · rw [Fintype.card_sum (α := R), Fintype.card_prod _ (Bool ⊕ Unit), Fintype.card_prod _ (Fin _),
      Fintype.card_prod (PairedRepresentationBounds D OrthogonalMatrixSplitting) X, Fintype.card_fin, Fintype.card_sum, Fintype.card_bool,
      Fintype.card_unit]
    nlinarith [Nat.mul_le_mul_right (card X * 𝒜.z) (show 3 * card (PairedRepresentationBounds D OrthogonalMatrixSplitting) ≤ c' by omega)]
  · nlinarith [Nat.mul_le_mul_right B (show 31 ≤ c' by omega),
      Nat.mul_le_mul_right (card X) (show 4 * card (PairedRepresentationBounds D OrthogonalMatrixSplitting) ≤ c' by omega)]
  · have hw : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁ := by positivity
    nlinarith [congrArg (· * (Ψ / 640 + card (PairedRepresentationBounds D OrthogonalMatrixSplitting) * card X)) h_loc_6186,
      mul_le_mul_of_nonneg_right
        (show 1 + δ ≤ t by linarith [show 0 ≤ 2 * (1 + ε) * (1 + ε⁻¹) by positivity])
        (by positivity : (0 : ℝ) ≤ card (PairedRepresentationBounds D OrthogonalMatrixSplitting) * card X),
      mul_le_mul_of_nonneg_right (show 2 * (1 + ε) * (1 + ε⁻¹) ≤ t by linarith) hw,
      mul_le_mul_of_nonneg_right (show (c₂ : ℝ) + t * card (PairedRepresentationBounds D OrthogonalMatrixSplitting) ≤ c' by
        exact_mod_cast (by omega : c₂ + t * card (PairedRepresentationBounds D OrthogonalMatrixSplitting) ≤ c')) (Nat.cast_nonneg (card X)),
      mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ c' by exact_mod_cast (by omega : t ≤ c')) hw]
end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
