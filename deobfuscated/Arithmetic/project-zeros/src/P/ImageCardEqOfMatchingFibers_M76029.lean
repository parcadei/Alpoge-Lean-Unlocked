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
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ}
  {I : Finset indexed_three_by_three_matrix} {j : ℕ} (φ : BoundedTensorFunctional (real_matrix_index E))

open Classical in
private def block_coefficient_matrix (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ) :
    real_matrix_index E → matrix_family_index ρ' κ' I j → matrix_family_index ρ κ I j × κ' → ℤ
  | .inl false, a, ((.inl i, l), m) => if a = (.inl m, l) then q i m else 0
  | .inl true, (.inr r', l'), ((.inr r, l), _) => if l' = l then p r' r else 0
  | .inr _, a, ((_, l), m) => if a = (.inl m, l) then 1 else 0
  | _, _, _ => 0

omit [Fintype ρ] [Fintype κ] [Fintype κ'] in
open Classical in
private theorem theta_matrix_transfer {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (p : Matrix ρ' ρ ℤ)
    (q : Matrix κ κ' ℤ) (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i') (m₀ : κ') (r : ρ) (i : κ)
    (ω : CMFieldProperties_1 I j) (m : κ') (x : real_matrix_index E → matrix_family_index ρ' κ' I j) :
    ∏ v, block_coefficient_matrix p q v (x v) (theta_pair_index_map s I E j r i ω v, if v ∈ exists_valuation_adapted_coordinates E then m else m₀) =
      ∑ r', if x = theta_pair_index_map s' I E j r' m ω then p r' r * q i m else 0 := by
  by_cases hqm : q i m = 0
  · rw [prod_eq_zero (mem_univ (.inl false : real_matrix_index E))]
    · simp [hqm]
    · simp [block_coefficient_matrix, theta_pair_index_map, exists_valuation_adapted_coordinates, hqm]
  have hx := hq i m hqm
  by_cases hx' : ∃ r', x = theta_pair_index_map s' I E j r' m ω
  · obtain ⟨r', rfl⟩ := hx'
    rw [sum_eq_single r' ?_ (by simp), if_pos rfl, Fintype.prod_sum_type, Fintype.prod_bool]
    · simp [block_coefficient_matrix, theta_pair_index_map, exists_valuation_adapted_coordinates, hx, mul_comm]
    · exact fun b _ hb => if_neg fun h => hb (FiniteAverages_2.theta_pair_index_injective h).1.symm
  rw [sum_eq_zero fun r' _ => ?_]
  swap
  · exact if_neg fun h => hx' ⟨r', h⟩
  by_contra eva_108
  have wed_100 := fun v => prod_ne_zero_iff.1 eva_108 v (mem_univ v)
  have ho := wed_100 (.inl false)
  have ht := wed_100 (.inl true)
  rcases h : x (.inl true) with ⟨_ | r', l'⟩ <;> simp [block_coefficient_matrix, theta_pair_index_map, exists_valuation_adapted_coordinates, h] at ho ht
  refine hx' ⟨r', funext fun v => ?_⟩
  rcases v with (_ | _) | e
  · simpa [theta_pair_index_map] using ho.1
  · simp [theta_pair_index_map, h, ht.1]
  · simpa [block_coefficient_matrix, theta_pair_index_map, exists_valuation_adapted_coordinates, hx] using wed_100 (.inr e)

theorem theta_comparison_of_matrix {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (wed_100 : s'.v = p * s.v * q) (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i)
    (hs : s.v ≠ 0) (hs' : s'.v ≠ 0) (hj : #I ≤ j) :
    theta_tensor_value φ s' I j ≤ theta_tensor_value φ s I j + φ.g (exists_valuation_adapted_coordinates E) * Real.log (Fintype.card κ') := by
  obtain ⟨m₀, -⟩ := Function.ne_iff.1 (Function.ne_iff.1 hs').choose_spec
  letI := Classical.decEq κ'
  refine ((theta_error_tensor_size_eq φ s').symm.trans_le (valuation_comparison_of_linear_combination (N := transform_direction_system left_false_membership m₀
    (theta_direction_system s I E j)) (N' := theta_direction_system s' I E j) (w := fun a => theta_error_entry s I E j (.inl false) a.1) φ
    (.inl false) (block_coefficient_matrix p q) (fun u' u => if u'.2.1 = u.2 ∧ u'.2.2 = u.1.2.2 then
      p u'.1 u.1.1 * q u.1.2.1 u.2 else 0) ?_ ?_ (coordinate_data_bound hs' hj) ?_)).trans_eq
    ((value_reindex_eq_add_log_card φ left_false_membership m₀ (coordinate_data_bound hs hj) _).trans
      (congrArg (· + φ.g (exists_valuation_adapted_coordinates E) * Real.log (Fintype.card κ')) (theta_error_tensor_size_eq φ s)))
  · rintro ⟨⟨r, i, ω⟩, m⟩ x
    refine (theta_matrix_transfer p q (fun i i' h => (hq i i' h).1) m₀ r i ω m x).trans ?_
    show _ = ∑ u' : ρ' × κ' × CMFieldProperties_1 I j, _
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun r' _ => ?_
    rw [sum_eq_single_of_mem m (mem_univ _), sum_eq_single_of_mem ω (mem_univ _)]
    · congr 1 <;> simp
    all_goals intro b _ hb; simp [hb]
  · rintro ⟨r', m', ω'⟩
    show (s'.v r' m' : ℚ) = ∑ u : (ρ × κ × CMFieldProperties_1 I j) × κ', _
    simp [transform_direction_system, theta_direction_system, wed_100, Matrix.mul_apply, Fintype.sum_prod_type, sum_mul, ite_and]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · rintro ⟨r', m', ω'⟩ ⟨⟨r, i, ω⟩, m⟩ hk
    simp only [ne_eq, ite_eq_right_iff, not_imp] at hk
    obtain ⟨⟨rfl, rfl⟩, hk⟩ := hk
    obtain ⟨hx, hb⟩ := hq i _ (right_ne_zero_of_mul hk)
    simpa [theta_direction_system, transform_direction_system, theta_error_entry, theta_pair_index_map, hx] using hb

private theorem image_card_eq_of_matching_fibers {A B : Type} [Fintype A] [DecidableEq B] (e : A ≃ A) {f g : A → B}
    (h : ∀ a b, f (e a) = f (e b) ↔ g a = g b) : #(univ.image f) = #(univ.image g) := by
  have key (k : A → B) : #(univ.image k) = Nat.card (Quotient (Setoid.ker k)) := by
    rw [Nat.card_congr (Setoid.quotientKerEquivRange k), Nat.card_eq_card_toFinset,
      Set.toFinset_range]
  have hk : Setoid.ker (f ∘ e) = Setoid.ker g := Setoid.ext h
  have h1 : #(univ.image f) = #(univ.image (f ∘ e)) := by
    classical
    rw [← image_image, image_univ_equiv]
  rw [h1, key, key, hk]

theorem configuration_statistic_move {g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)} (hg : Renaming g I) (x : configuration_space indexed_three_by_three_matrix) :
    configuration_statistic (x.move g) I j = configuration_statistic x I j := by
  obtain ⟨e, he⟩ := scaled_pair_sum_move_iff hg j
  have key (Y : RelationTerm indexed_three_by_three_matrix) : relation_term_bound (Y.move g) I j = relation_term_bound Y I j := by
    unfold relation_term_bound
    rw [image_card_eq_of_matching_fibers e (he Y)]
  simp only [configuration_statistic, configuration_space.move, key]

theorem theta_move_sum_eq (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ') {g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)}
    (hg : Renaming g I) (hs : s.v ≠ 0 ∨ s'.v ≠ 0) (hj : #I ≤ j) :
    theta_tensor_value φ ((s.transform_theta_relations (configuration_space.move g)).pol_100 s') I j = theta_tensor_value φ (s.pol_100 s') I j := by
  have := CMFieldProperties_1.nonempty_blowup_comparison hj
  have h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (theta_direction_system s' I E j).c u ≠ 0 := hs.imp (fun h => by
    obtain ⟨r, hr⟩ := Function.ne_iff.1 h
    exact ⟨r, Function.ne_iff.1 hr⟩) fun h => coordinate_data_bound h hj
  obtain ⟨e, he⟩ := scaled_pair_sum_move_iff hg j
  unfold theta_tensor_value
  rw [theta_error_of_filtration_sum φ (s.transform_theta_relations (configuration_space.move g)) s' hj h, theta_error_of_filtration_sum φ s s' hj h]
  simp only [DerivationEmbeddingInvariance.transform_theta_relations, configuration_statistic_move hg]
  refine (BlockMatrixModel.relation_row_invariant_under_equivalence _ e (fun q a b => ?_) _).symm
  rcases q with _ | ⟨i, e'⟩
  · exact e.injective.eq_iff
  · exact he (s.x i e') a b

section invariant_of_normalized_gap_basis
variable [DecidableEq κ] (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (i : κ) (a : ℤ) (c : ℝ)

open Classical in
private theorem configuration_value_rescale (z : real_matrix_index E → matrix_family_index ρ κ I j) :
    tendsto_centered_value_log (s.invariant_of_normalized_gap_basis i a c) I E j z =
      (if (z (.inl false)).1 = .inl i then (a : ℚ) else 1) * tendsto_centered_value_log s I E j z := by
  simp only [tendsto_centered_value_log, mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i' _ => sum_congr rfl fun ω _ => ?_
  rw [show theta_pair_index_map (s.invariant_of_normalized_gap_basis i a c) I E j r i' ω = theta_pair_index_map s I E j r i' ω from rfl]
  by_cases hz : z = theta_pair_index_map s I E j r i' ω
  · subst hz
    by_cases hi : i' = i <;> simp [DerivationEmbeddingInvariance.invariant_of_normalized_gap_basis, theta_pair_index_map, hi]
  · simp [hz]

private theorem configuration_weight_scale_left (n : ℕ) (τ : real_matrix_index E → κ ⊕ ρ → ℕ) :
    rational_configuration_weight_1 (s.invariant_of_normalized_gap_basis i a c) I E j n τ = (a : ℚ) ^ left_exponent_1 τ i • rational_configuration_weight_1 s I E j n τ := by
  funext z
  simp only [rational_configuration_weight_1, weighted_sum_on_count_fibre, Pi.smul_apply, smul_eq_mul]
  split_ifs with hτ
  · simp only [exists_uniform_valuation_bound_of_is_algebraic, configuration_value_rescale, prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one]
    congr 2
    convert hτ (.inl false) (.inl i)
  · simp

private theorem weighted_degree_sum_eq (τ : real_matrix_index E → κ ⊕ ρ → ℕ) :
    weighted_degree_sum (Λ := fun _ => κ ⊕ ρ) (statistic_error_matrix (s.invariant_of_normalized_gap_basis i a c) I E j) τ =
      weighted_degree_sum (Λ := fun _ => κ ⊕ ρ) (statistic_error_matrix s I E j) τ + c * left_exponent_1 τ i := by
  have key (i' : κ) : ((if i' = i then s.β i' + c else s.β i') - configuration_statistic (s.x i') I j) *
      (τ (.inl false) (.inl i') : ℝ) = (s.β i' - configuration_statistic (s.x i') I j) * τ (.inl false) (.inl i') +
      if i' = i then c * τ (.inl false) (.inl i') else 0 := by
    split_ifs <;> ring
  simp [weighted_degree_sum, statistic_error_matrix, Fintype.sum_sum_type, DerivationEmbeddingInvariance.invariant_of_normalized_gap_basis, key, sum_add_distrib, left_exponent_1]

theorem theta_coordinate_normalization (ha : a ≠ 0)
    (h : ∀ {X : real_matrix_index E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      φ.val ((a : ℚ) • T) = φ.val T - 1) (hs : s.v ≠ 0) (hs' : (s.invariant_of_normalized_gap_basis i a 1).v ≠ 0)
    (hj : #I ≤ j) :
    theta_tensor_value φ (s.invariant_of_normalized_gap_basis i a 1) I j = theta_tensor_value φ s I j := by
  have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have eva_108 (n : ℕ) (τ : real_matrix_index E → κ ⊕ ρ → ℕ) :
      rational_configuration_weight_1 (s.invariant_of_normalized_gap_basis i a 1) I E j n τ ≠ 0 ↔ rational_configuration_weight_1 s I E j n τ ≠ 0 := by
    rw [configuration_weight_scale_left]
    exact smul_ne_zero_iff_right (pow_ne_zero _ ha')
  have key (n : ℕ) (τ : real_matrix_index E → κ ⊕ ρ → ℕ) (hp : rational_configuration_weight_1 s I E j n τ ≠ 0) :
      φ.val (rational_configuration_weight_1 (s.invariant_of_normalized_gap_basis i a 1) I E j n τ) +
        weighted_degree_sum (Λ := fun _ => κ ⊕ ρ) (statistic_error_matrix (s.invariant_of_normalized_gap_basis i a 1) I E j) τ =
      φ.val (rational_configuration_weight_1 s I E j n τ) + weighted_degree_sum (Λ := fun _ => κ ⊕ ρ) (statistic_error_matrix s I E j) τ := by
    rw [configuration_weight_scale_left, valuation_pow_smul φ ha' h hp, weighted_degree_sum_eq]
    ring
  rw [theta_tensor_value, theta_tensor_value, theta_error_entry_apply, theta_error_entry_apply]
  exact le_antisymm
    (weighted_fiber_support_transfer φ _ _ _ _ (centered_value_ne_zero_1 hs' hj) fun n τ hp =>
      ⟨(eva_108 n τ).1 hp, (key n τ ((eva_108 n τ).1 hp)).le⟩)
    (weighted_fiber_support_transfer φ _ _ _ _ (centered_value_ne_zero_1 hs hj) fun n τ hp =>
      ⟨(eva_108 n τ).2 hp, (key n τ hp).ge⟩)

end invariant_of_normalized_gap_basis
end Ari_102.FiniteConfigurations.FiniteProductBounds
