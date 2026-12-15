module

public import P.AuxiliaryPolynomialBoundsPow_M73540
public import P.LeUnimodularLiftBound_M75012
import P.HomogeneousGradientEstimate_M96105
import P.WeightedSumOnCountFibre_M13762

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteProductBounds
open FiniteConfigurations_2
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset indexed_three_by_three_matrix} {j : ℕ}
  (φ : BoundedTensorFunctional (real_matrix_index E))

open Classical in
private def block_coefficient_matrix (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ) :
    real_matrix_index E → matrix_family_index ρ' κ' I j → matrix_family_index ρ κ I j × κ' → ℤ
  | .inl false, a, ((.inl i, l), m) => if a = (.inl m, l) then q i m else 0
  | .inl true, (.inr r', l'), ((.inr r, l), _) => if l' = l then p r' r else 0
  | .inr _, a, ((_, l), m) => if a = (.inl m, l) then 1 else 0
  | _, _, _ => 0

omit [Fintype ρ] [Fintype κ] [Fintype κ'] in
open Classical in
private theorem theta_matrix_transfer {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i') (m₀ : κ') (r : ρ) (i : κ) (ω : CMFieldProperties_1 I j) (m : κ')
    (x : real_matrix_index E → matrix_family_index ρ' κ' I j) :
    ∏ v, block_coefficient_matrix p q v (x v) (theta_pair_index_map s I E j r i ω v, if v ∈ exists_valuation_adapted_coordinates E then m else m₀) =
      ∑ r', if x = theta_pair_index_map s' I E j r' m ω then p r' r * q i m else 0 := by
  have ho : block_coefficient_matrix p q (E := E) (.inl false) (x (.inl false)) ((.inl i, ω.scaled_pair_sum ⊥), m) =
      if x (.inl false) = (.inl m, ω.scaled_pair_sum ⊥) then q i m else 0 := rfl
  rcases eq_or_ne (q i m) 0 with h0 | h0
  · rw [prod_eq_zero (mem_univ (.inl false)) (by simp [theta_pair_index_map, exists_valuation_adapted_coordinates, ho, h0])]
    simp [h0]
  by_cases hx : ∃ r', x = theta_pair_index_map s' I E j r' m ω
  · obtain ⟨r', rfl⟩ := hx
    refine Eq.trans ?_ (sum_eq_single r' (fun _ _ h => ite_eq_right fun e => h (FiniteAverages_2.theta_pair_index_injective e).1.symm)
      (by simp)).symm
    simp [Fintype.prod_sum_type, theta_pair_index_map, exists_valuation_adapted_coordinates, block_coefficient_matrix, hq i m h0]
  · refine Eq.trans ?_ (sum_eq_zero fun r' _ => ite_eq_right fun e => hx ⟨r', e⟩).symm
    by_contra eva_108
    have h := fun v => prod_ne_zero_iff.1 eva_108 v (mem_univ v)
    obtain ⟨r', hr'⟩ : ∃ r', x (.inl true) = (.inr r', ω.scaled_pair_sum ⊥) := by
      have ht := h (.inl true)
      rcases hx' : x (.inl true) with ⟨a | r', l⟩ <;> simp [hx', theta_pair_index_map, block_coefficient_matrix] at ht
      exact ⟨r', by rw [ht.1]⟩
    refine hx ⟨r', funext ?_⟩
    rintro ((_ | _) | a)
    · exact (by simpa [theta_pair_index_map, exists_valuation_adapted_coordinates, ho] using h (.inl false) : _ ∧ _).1
    · exact hr'
    · simpa [theta_pair_index_map, exists_valuation_adapted_coordinates, block_coefficient_matrix, hq i m h0] using h (.inr a)

theorem theta_comparison_of_matrix {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (wed_100 : s'.v = p * s.v * q) (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) (hs : s.v ≠ 0)
    (hs' : s'.v ≠ 0) (hj : #I ≤ j) :
    theta_tensor_value φ s' I j ≤ theta_tensor_value φ s I j + φ.g (exists_valuation_adapted_coordinates E) * Real.log (Fintype.card κ') := by
  classical
  obtain ⟨⟨-, m₀, -⟩, -⟩ := coordinate_data_bound (E := E) hs' hj
  rw [← theta_error_value_bound φ left_false_membership m₀ hs hj, theta_tensor_value, ← theta_error_tensor_size_eq]
  refine valuation_comparison_of_linear_combination (N := transform_direction_system left_false_membership m₀ (theta_direction_system s I E j)) (N' := theta_direction_system s' I E j) φ _ (block_coefficient_matrix p q)
    (fun u' u => if u'.2 = (u.2, u.1.2.2) then p u'.1 u.1.1 * q u.1.2.1 u.2 else 0)
    ?_ ?_ (coordinate_data_bound hs' hj) ?_
  · rintro ⟨⟨r, i, ω⟩, m⟩ x
    refine (theta_matrix_transfer p q (fun i i' h => (hq i i' h).1) m₀ r i ω m x).trans ?_
    refine Eq.trans (sum_congr rfl fun r' _ => ?_) (Fintype.sum_prod_type _).symm
    rw [sum_eq_single (m, ω) (fun _ _ h => by simp [h]) (by simp)]
    simp [theta_direction_system]
  · rintro ⟨r', m, ω⟩
    have h : s'.v r' m = ∑ r, ∑ i, p r' r * q i m * s.v r i := by
      simp only [wed_100, Matrix.mul_apply, sum_mul, mul_right_comm _ (s.v _ _)]
      exact sum_comm
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    simp [theta_direction_system, transform_direction_system, Fintype.sum_prod_type, h, ite_and]
  · rintro ⟨r', m', ω'⟩ ⟨⟨r, i, ω⟩, m⟩ h
    obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
    obtain ⟨h3, h4⟩ := hq _ _ (right_ne_zero_of_mul h2)
    exact sub_le_sub h4 (congrArg (configuration_statistic · I j) h3).le

private theorem image_card_eq_of_matching_fibers {A B : Type} [Fintype A] [DecidableEq B] (e : A ≃ A) {f g : A → B}
    (h : ∀ a b, f (e a) = f (e b) ↔ g a = g b) : #(univ.image f) = #(univ.image g) := by
  refine card_bij (fun b hb => g (e.symm (mem_image.1 hb).choose)) (fun _ _ => mem_image_of_mem _ (mem_univ _))
    (fun b hb b' hb' hg => ?_) fun c hc => ?_
  · rw [← (mem_image.1 hb).choose_spec.2, ← (mem_image.1 hb').choose_spec.2]
    simpa using (h _ _).2 hg
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hc
    have hm : f (e a) ∈ univ.image f := mem_image_of_mem _ (mem_univ _)
    exact ⟨_, hm, (h _ _).1 (by rw [e.apply_symm_apply, (mem_image.1 hm).choose_spec.2])⟩

theorem configuration_statistic_move {g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)} (hg : Renaming g I) (x : configuration_space indexed_three_by_three_matrix) :
    configuration_statistic (x.move g) I j = configuration_statistic x I j := by
  obtain ⟨e, he⟩ := scaled_pair_sum_move_iff hg j
  simp only [configuration_statistic, relation_term_bound, configuration_space.move, image_card_eq_of_matching_fibers e (he _)]

theorem theta_move_sum_eq (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ') {g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)} (hg : Renaming g I)
    (hs : s.v ≠ 0 ∨ s'.v ≠ 0) (hj : #I ≤ j) :
    theta_tensor_value φ ((s.transform_theta_relations (configuration_space.move g)).pol_100 s') I j = theta_tensor_value φ (s.pol_100 s') I j := by
  have := CMFieldProperties_1.nonempty_blowup_comparison hj
  obtain ⟨e, he⟩ := scaled_pair_sum_move_iff hg j
  have eva_108 : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (theta_direction_system s' I E j).c u ≠ 0 :=
    hs.imp (fun h => (Function.ne_iff.1 h).imp fun _ => Function.ne_iff.1) fun h => coordinate_data_bound h hj
  rw [theta_tensor_value, theta_tensor_value, theta_error_of_filtration_sum φ s s' hj eva_108, theta_error_of_filtration_sum φ (s.transform_theta_relations _) s' hj eva_108]
  simp only [DerivationEmbeddingInvariance.transform_theta_relations, configuration_statistic_move hg]
  refine (BlockMatrixModel.relation_row_invariant_under_equivalence _ e ?_ _).symm
  rintro (_ | q) a b
  · exact e.injective.eq_iff
  · exact he ..

section invariant_of_normalized_gap_basis
variable [DecidableEq κ] (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (i : κ) (a : ℤ) (c : ℝ)

open Classical in
private theorem configuration_value_rescale (z : real_matrix_index E → matrix_family_index ρ κ I j) :
    tendsto_centered_value_log (s.invariant_of_normalized_gap_basis i a c) I E j z = (if (z (.inl false)).1 = .inl i then (a : ℚ) else 1) * tendsto_centered_value_log s I E j z := by
  simp only [tendsto_centered_value_log, mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i' _ => sum_congr rfl fun ω _ => ?_
  by_cases h : z = theta_pair_index_map s I E j r i' ω
  · rw [ite_eq_left (by exact h), ite_eq_left h, h]
    by_cases hi : i' = i <;> simp [DerivationEmbeddingInvariance.invariant_of_normalized_gap_basis, theta_pair_index_map, hi]
  · rw [ite_eq_right (by exact h), ite_eq_right h, mul_zero]

private theorem configuration_weight_scale_left (n : ℕ) (τ : real_matrix_index E → κ ⊕ ρ → ℕ) :
    rational_configuration_weight_1 (s.invariant_of_normalized_gap_basis i a c) I E j n τ = (a : ℚ) ^ left_exponent_1 τ i • rational_configuration_weight_1 s I E j n τ := by
  funext z
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hz : ∀ v, lie_102 (fun a : matrix_family_index ρ κ I j => a.1) (z v) = τ v
  · rw [rational_configuration_weight_1, rational_configuration_weight_1, weighted_sum_on_count_fibre_eq _ _ hz, weighted_sum_on_count_fibre_eq _ _ hz, left_exponent_1, ← hz]
    simp only [exists_uniform_valuation_bound_of_is_algebraic, configuration_value_rescale, prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one, lie_102]
    congr
  · rw [rational_configuration_weight_1, rational_configuration_weight_1, weighted_sum_eq_zero_of_count_ne _ _ hz, weighted_sum_eq_zero_of_count_ne _ _ hz, mul_zero]

private theorem weighted_degree_sum_eq (τ : real_matrix_index E → κ ⊕ ρ → ℕ) :
    weighted_degree_sum (Λ := fun _ => κ ⊕ ρ) (statistic_error_matrix (s.invariant_of_normalized_gap_basis i a c) I E j) τ =
      weighted_degree_sum (Λ := fun _ => κ ⊕ ρ) (statistic_error_matrix s I E j) τ + c * left_exponent_1 τ i := by
  have h (i' : κ) : (s.invariant_of_normalized_gap_basis i a c).β i' = s.β i' + if i' = i then c else 0 := by
    by_cases hi : i' = i <;> simp [DerivationEmbeddingInvariance.invariant_of_normalized_gap_basis, hi]
  have hx : (s.invariant_of_normalized_gap_basis i a c).x = s.x := rfl
  simp [weighted_degree_sum, Fintype.sum_sum_type, statistic_error_matrix, h, hx, add_sub_right_comm, add_mul, sum_add_distrib]

theorem theta_coordinate_normalization (ha : a ≠ 0)
    (h : ∀ {X : real_matrix_index E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      φ.val ((a : ℚ) • T) = φ.val T - 1) (hs : s.v ≠ 0) (hs' : (s.invariant_of_normalized_gap_basis i a 1).v ≠ 0) (hj : #I ≤ j) :
    theta_tensor_value φ (s.invariant_of_normalized_gap_basis i a 1) I j = theta_tensor_value φ s I j := by
  have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have eva_108 (n τ) : rational_configuration_weight_1 (s.invariant_of_normalized_gap_basis i a 1) I E j n τ ≠ 0 ↔ rational_configuration_weight_1 s I E j n τ ≠ 0 := by
    rw [configuration_weight_scale_left, smul_ne_zero_iff, and_iff_right (pow_ne_zero _ ha')]
  have com_102 (n τ) (hτ : rational_configuration_weight_1 s I E j n τ ≠ 0) :
      φ.val (rational_configuration_weight_1 (s.invariant_of_normalized_gap_basis i a 1) I E j n τ) + weighted_degree_sum (Λ := fun _ => κ ⊕ ρ) (statistic_error_matrix (s.invariant_of_normalized_gap_basis i a 1) I E j) τ =
        φ.val (rational_configuration_weight_1 s I E j n τ) + weighted_degree_sum (Λ := fun _ => κ ⊕ ρ) (statistic_error_matrix s I E j) τ := by
    rw [configuration_weight_scale_left, weighted_degree_sum_eq, valuation_pow_smul φ ha' h hτ]
    ring
  rw [theta_tensor_value, theta_tensor_value, theta_error_entry_apply, theta_error_entry_apply]
  exact le_antisymm
    (weighted_fiber_support_transfer φ _ _ _ _ (centered_value_ne_zero_1 hs' hj) fun n τ hτ =>
      ⟨(eva_108 n τ).1 hτ, (com_102 n τ ((eva_108 n τ).1 hτ)).le⟩)
    (weighted_fiber_support_transfer φ _ _ _ _ (centered_value_ne_zero_1 hs hj) fun n τ hτ => ⟨(eva_108 n τ).2 hτ, (com_102 n τ hτ).ge⟩)

end invariant_of_normalized_gap_basis
end Ari_102.FiniteConfigurations.FiniteProductBounds
