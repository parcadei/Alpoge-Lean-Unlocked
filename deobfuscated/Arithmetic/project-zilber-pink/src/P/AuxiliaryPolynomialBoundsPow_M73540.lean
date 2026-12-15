module

public import P.WeightedFiberSupportTransfer_M68316
public import P.EventuallyPosAndGe_M79016
import P.HomogeneousGradientEstimate_M96105
import P.WeightedSumOnCountFibre_M13762

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteProductBounds
open FiniteConfigurations_2
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ}
  {I : Finset indexed_three_by_three_matrix} {j : ℕ}
  (φ : BoundedTensorFunctional (real_matrix_index E))

abbrev theta_tensor_value (φ : BoundedTensorFunctional (real_matrix_index E)) (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (I : Finset indexed_three_by_three_matrix) (j : ℕ) : ℝ :=
  φ.weighted_tensor_size (tendsto_centered_value_log s I E j) (theta_error_entry s I E j)

theorem coordinate_data_bound {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) :
    ∃ u, (theta_direction_system s I E j).c u ≠ 0 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
  obtain ⟨ω⟩ := CMFieldProperties_1.nonempty_blowup_comparison hj
  exact ⟨(r, i, ω), by simpa [theta_direction_system] using hi⟩

theorem centered_value_ne_zero_1 {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) : tendsto_centered_value_log s I E j ≠ 0 := by
  obtain ⟨⟨r, i, ω⟩, hu⟩ := coordinate_data_bound (E := E) h hj
  exact Function.ne_iff.2 ⟨_, (FiniteAverages_2.centered_value_theta_pair r i ω).trans_ne hu⟩

omit [Fintype ρ] [Fintype κ] in
theorem normalized_gap_basis_ne_zero [DecidableEq ρ] [Nonempty ρ] {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {Q : configuration_space indexed_three_by_three_matrix → Prop}
    (hs : s.theta_value_entry_nonvanishing Q) :
    s.v ≠ 0 := fun h0 => by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  simpa [h0] using hi r

theorem reindex_supported_coordinates {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {σ : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} {f : ρ → ρ'} {g : κ → κ'}
    (hf : Function.Injective f)
    (hg : Function.Injective g) (wed_100 : ∀ r i, σ.v (f r) (g i) = s.v r i)
    (h0 : ∀ r i, σ.v r i ≠ 0 → r ∈ Set.range f ∧ i ∈ Set.range g) (hx : ∀ i, σ.x (g i) = s.x i)
    (hβ : ∀ i, σ.β (g i) = s.β i) (hs : s.v ≠ 0) (hj : #I ≤ j) :
    theta_tensor_value φ σ I j = theta_tensor_value φ s I j := by
  simp only [theta_tensor_value, ← theta_error_tensor_size_eq]
  refine .symm (RootedDirectionSystem.weight_comparison_of_reindex φ (.inl false)
    (fun u : ρ × κ × CMFieldProperties_1 I j => (f u.1, g u.2.1, u.2.2)) ?_ ?_ ?_ (coordinate_data_bound hs hj) ?_)
  · rintro ⟨r, i, ω⟩ hu
    by_contra hc
    obtain ⟨⟨r, rfl⟩, ⟨i, rfl⟩⟩ := h0 r i (by simpa [theta_direction_system] using hc)
    exact hu ⟨(r, i, ω), rfl⟩
  · rintro ⟨r, i, ω⟩
    simp [theta_direction_system, wed_100]
  · rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ ((_ | _) | a) <;>
      simp [theta_direction_system, theta_pair_index_map, hf.eq_iff, hg.eq_iff, hx]
  · rintro ⟨r, i, ω⟩
    simp [theta_direction_system, theta_pair_index_map, theta_error_entry, hx, hβ]

def auxiliary_polynomial_bounds_pow (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ') (v : Matrix ρ κ ℤ) (v' : Matrix ρ' κ' ℤ) :
    DerivationEmbeddingInvariance indexed_three_by_three_matrix (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks v 0 0 v', (s.pol_100 s').x, (s.pol_100 s').β⟩

theorem theta_tensor_value_zero_right {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ') (hs : s.v ≠ 0) (hj : #I ≤ j) :
    theta_tensor_value φ (auxiliary_polynomial_bounds_pow s s' s.v 0) I j = theta_tensor_value φ s I j :=
  reindex_supported_coordinates φ Sum.inl_injective Sum.inl_injective
    (fun _ _ => rfl) (by rintro (r | r) (i | i) h <;> simp_all [auxiliary_polynomial_bounds_pow])
    (fun _ => rfl) (fun _ => rfl) hs hj

theorem theta_tensor_value_zero_left (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (hs : s'.v ≠ 0) (hj : #I ≤ j) :
    theta_tensor_value φ (auxiliary_polynomial_bounds_pow s s' 0 s'.v) I j = theta_tensor_value φ s' I j :=
  reindex_supported_coordinates φ Sum.inr_injective Sum.inr_injective
    (fun _ _ => rfl) (by rintro (r | r) (i | i) h <;> simp_all [auxiliary_polynomial_bounds_pow])
    (fun _ => rfl) (fun _ => rfl) hs hj

private theorem theta_sum_value_eq (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ') :
    tendsto_centered_value_log (s.pol_100 s') I E j = tendsto_centered_value_log (auxiliary_polynomial_bounds_pow s s' s.v 0) I E j + tendsto_centered_value_log (auxiliary_polynomial_bounds_pow s s' 0 s'.v) I E j := by
  funext z
  simp only [tendsto_centered_value_log, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ?_
  have hl (v v') :
      theta_pair_index_map (auxiliary_polynomial_bounds_pow s s' v v') I E j r i ω = theta_pair_index_map (s.pol_100 s') I E j r i ω := rfl
  rw [hl, hl]
  split_ifs <;> rcases r with r | r <;> rcases i with i | i <;> simp [auxiliary_polynomial_bounds_pow, DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100]

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
theorem transcendental_power_sum_ne_zero {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (h : s.v ≠ 0 ∨ s'.v ≠ 0) :
    (s.pol_100 s').v ≠ 0 := by
  change Matrix.fromBlocks s.v 0 0 s'.v ≠ 0
  rw [← Matrix.fromBlocks_zero, Ne, Matrix.fromBlocks_inj]
  exact fun h' => h.elim (· h'.1) (· h'.2.2.2)

theorem exp_theta_sum_le {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (hs : s.v ≠ 0) (hs' : s'.v ≠ 0)
    (hj : #I ≤ j)
    (hG : 0 < φ.G) : Real.exp (theta_tensor_value φ (s.pol_100 s') I j / φ.G) ≤
      Real.exp (theta_tensor_value φ s I j / φ.G) + Real.exp (theta_tensor_value φ s' I j / φ.G) := by
  have h := φ.exp_weighted_tensor_size_sum_le
    (fun b => bif b then tendsto_centered_value_log (auxiliary_polynomial_bounds_pow s s' s.v 0) I E j else tendsto_centered_value_log (auxiliary_polynomial_bounds_pow s s' 0 s'.v) I E j)
    (theta_error_entry (s.pol_100 s') I E j) le_rfl hG
  simp only [Fintype.sum_bool, cond_true, cond_false, ← theta_sum_value_eq] at h
  rw [← theta_tensor_value_zero_right φ s' hs hj, ← theta_tensor_value_zero_left φ s hs' hj]
  exact ((h (centered_value_ne_zero_1 (transcendental_power_sum_ne_zero (.inl hs)) hj)).trans
    (sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le)).trans_eq (Fintype.sum_bool _)

theorem theta_error_value_bound {M : Type} [Fintype M] {S : Finset (real_matrix_index E)} (ho : .inl false ∈ S)
    (m₀ : M)
    {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    (transform_direction_system ho m₀ (theta_direction_system s I E j)).val φ (.inl false)
      (fun a => theta_error_entry s I E j (.inl false) a.1) =
      theta_tensor_value φ s I j + φ.g S * Real.log (Fintype.card M) := by
  rw [value_reindex_eq_add_log_card φ ho m₀ (coordinate_data_bound hs hj) (theta_error_entry s I E j (.inl false)), theta_error_tensor_size_eq]

theorem theta_double {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    theta_tensor_value φ (s.pol_100 s) I j = theta_tensor_value φ s I j + φ.g univ * Real.log 2 := by
  have h := theta_error_value_bound φ (S := univ) (mem_univ _) true hs hj
  rw [Fintype.card_bool, Nat.cast_ofNat] at h
  rw [← h, theta_tensor_value, ← theta_error_tensor_size_eq]
  refine .symm (RootedDirectionSystem.weight_comparison_of_reindex φ (.inl false)
    (fun p : (ρ × κ × CMFieldProperties_1 I j) × Bool => bif p.2 then (Sum.inl p.1.1, Sum.inl p.1.2.1, p.1.2.2)
      else (Sum.inr p.1.1, Sum.inr p.1.2.1, p.1.2.2)) ?_ ?_ ?_
    ((coordinate_data_bound hs hj).elim fun u hu => ⟨(u, true), hu⟩) ?_)
  · rintro ⟨r | r, i | i, ω⟩ hu
    on_goal 4 => exact absurd ⟨((r, i, ω), false), rfl⟩ hu
    on_goal 1 => exact absurd ⟨((r, i, ω), true), rfl⟩ hu
    all_goals simp [theta_direction_system, DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100]
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ <;> rfl
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ ⟨⟨r', i', ω'⟩, _ | _⟩ ((_ | _) | a) <;>
      simp [theta_direction_system, transform_direction_system, theta_pair_index_map, DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100]
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ <;> rfl

private def block_indicator : real_matrix_index E → matrix_family_index (ρ ⊕ ρ') (κ ⊕ κ') I j → ℕ
  | .inl false, (.inl (.inr _), _) => 1
  | .inl true, (.inr (.inl _), _) => 1
  | _, _ => 0

theorem theta_sum_le_balanced (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (u : Matrix ρ κ' ℤ) (s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ')
    (hs : (s.pol_100 s').v ≠ 0) (hj : #I ≤ j) :
    theta_tensor_value φ (s.pol_100 s') I j ≤ theta_tensor_value φ (s.bal_100 u s') I j := by
  refine weighted_tensor_size_mono_1 φ block_indicator 1 (fun x hx => ?_) (fun x => ?_) (centered_value_ne_zero_1 hs hj) _
  · obtain ⟨r, i, ω, rfl, h⟩ := FiniteAverages_2.exists_theta_index_of_nonzero_value hx
    rcases r with r | r <;> rcases i with i | i <;>
      simp_all [Fintype.sum_sum_type, block_indicator, theta_pair_index_map, DerivationEmbeddingInvariance.bal_100]
  by_cases hx : ∃ r i ω, x = theta_pair_index_map (s.pol_100 s') I E j r i ω
  · obtain ⟨r, i, ω, rfl⟩ := hx
    rw [FiniteAverages_2.centered_value_theta_pair, show theta_pair_index_map (s.pol_100 s') I E j r i ω =
      theta_pair_index_map (s.bal_100 u s') I E j r i ω from rfl, FiniteAverages_2.centered_value_theta_pair]
    rcases r with r | r <;> rcases i with i | i <;>
      simp [Fintype.sum_sum_type, block_indicator, theta_pair_index_map, DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100]
  rw [show tendsto_centered_value_log (s.bal_100 u s') I E j x = 0 from ?_, show tendsto_centered_value_log (s.pol_100 s') I E j x = 0 from ?_,
    ite_self]
    <;> by_contra h
    <;> obtain ⟨r, i, ω, e, -⟩ := FiniteAverages_2.exists_theta_index_of_nonzero_value h
    <;> exact hx ⟨r, i, ω, e⟩

end Ari_102.FiniteConfigurations.FiniteProductBounds
