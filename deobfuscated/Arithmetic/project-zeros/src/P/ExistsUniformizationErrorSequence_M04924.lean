module
public import P.ObservableResidualRight_M09420
public import P.ExistsBoundedIndexSpanningFamily_M22129

@[expose] public section

open scoped BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

theorem exists_uniformization_error_sequence (n k m : ℕ) [NeZero m] (hk : k ≤ n) (a c : ℤ) (ℓ H : ℕ → characteristic_locus → ℤ) (ε : ℕ → ℝ)
    {w : ℝ} (hw : 0 ≤ w)
    (hY : ∀ j < n + 1, ∃ (Q : ℕ) (_ : NeZero Q) (Y : characteristic_locus → ZMod Q), siegel_uniformization_1 Y ∧ ℓ j = exists_uniform_adjoint_residual_bound Y ∧ (m : ℝ) / Q ≤ ε j)
    (hI : ∀ j < n + 1, Indep (ℓ j) (integer_coordinate_tail (n + 1) ℓ (j + 1)))
    (hei_109 : ∀ j < k, H j = ℓ j) (htop : k < n → H n = ℓ n)
    (hchain : ∀ j, k < j → j < n →
      thi_100 (fun ω => H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω)) ≤ w) :
    ∃ E : characteristic_locus → (Fin (n + 1) → ZMod m), siegel_uniformization_1 E ∧
      thi_100 (fun ω => ∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ derivation_residue_set m (H j) ω) ≤
        ∑ j : Fin (n + 1), ε j + n * w := by
  obtain ⟨G, h_loc_17460, h_loc_10555⟩ := independent_residue_error_bound (n + 1) m ℓ ε hY hI
  refine ⟨fun ω => exi_200 n k m a c (G ω), siegel_uniformization_spanning_family h_loc_17460, ?_⟩
  have hsub : ∀ ω, (∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ exi_200 n k m a c (G ω) j ≠ derivation_residue_set m (H j) ω) →
      (∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), G ω j ≠ derivation_residue_set m (ℓ j) ω) ∨
        (∃ j ∈ Finset.Ioo k n, H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω)) := by
    intro ω ⟨j, hjk, eva_108⟩
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2⟩ := hcon
    apply eva_108
    have hjl := j.isLt
    by_cases hjn : (j : ℕ) = n
    · have analytic_bound_of_normalizer_reduction : k < n := by omega
      have hH : H j = ℓ j := by   rw [hjn]; exact htop analytic_bound_of_normalizer_reduction
      simp only [exi_200]
      rw [if_pos (Or.inr hjn),    h1 j (Finset.mem_univ _), hH]
    · by_cases h_lt_250 : (j : ℕ) < k
      · simp only [exi_200]
        rw [if_pos (Or.inl (by omega)), h1 j (Finset.mem_univ _), hei_109 j h_lt_250]
      · have hkj : k < j := by omega
        have h_loc_24529 : (j : ℕ) < n := by omega
        simp only [exi_200]
        rw [if_neg (by omega)]
        refine residue_recurrence_of_tail          (G ω) (fun i => ℓ i ω) (fun i => H i ω) ?_ ?_ ?_ hkj h_loc_24529
        · rw [h1 (Fin.last n) (Finset.mem_univ _)]
          simp only [derivation_residue_set, Fin.val_last]
          rw [htop (by omega)]
        · intro i hi hki
          rw [h1 ⟨i, by omega⟩ (Finset.mem_univ _)]
          rfl
        · intro i hki combine_arithmetic_bounds
          exact h2 i (Finset.mem_Ioo.mpr ⟨hki, combine_arithmetic_bounds⟩)
  calc thi_100 (fun ω => ∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ exi_200 n k m a c (G ω) j ≠ derivation_residue_set m (H j) ω)
      ≤ thi_100 (fun ω => (∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), G ω j ≠ derivation_residue_set m (ℓ j) ω) ∨
          (∃ j ∈ Finset.Ioo k n, H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω))) :=
        ResidueSums.event_functional_mono hsub
    _ ≤ thi_100 (fun ω => ∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), G ω j ≠ derivation_residue_set m (ℓ j) ω) +
          thi_100 (fun ω => ∃ j ∈ Finset.Ioo k n,
            H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω)) :=
        ResidueSums.measure_le_add_of_cover fun ω h1 h2 h => h.elim h1 h2
    _ ≤ ∑ j : Fin (n + 1), ε j + ∑ j ∈ Finset.Ioo k n, w :=
        add_le_add (le_trans (measure_finset_union_le_sum _ _) (Finset.sum_le_sum fun j _ => h_loc_10555 j))
          (le_trans (measure_finset_union_le_sum _ _) (Finset.sum_le_sum fun j hj =>
            hchain j (Finset.mem_Ioo.mp hj).1 (Finset.mem_Ioo.mp hj).2))
    _ ≤ ∑ j : Fin (n + 1), ε j + n * w := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioo]
        gcongr
        exact_mod_cast (by omega : n - k - 1 ≤ n)

end com_125
