module

public import P.ExtendAlgebraicallyIndependentCoordina_M67531

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteAverages_2

section transformed_pair_mem
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ}

theorem coordinate_influence_nonneg (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ coordinate_influence T v :=
  Real.log_natCast_nonneg _

theorem influence_le_of_card_le (h0 : T ≠ 0) {v : Bool ⊕ E} {α : Type} (S : Finset α) (f : α → X v)
    (h : ∀ x, T x ≠ 0 → ∃ a ∈ S, f a = x v) {c : ℝ} (hc : #S ≤ Real.exp c) :
    coordinate_influence T v ≤ c := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine (Real.log_le_iff_le_exp (Nat.cast_pos.2 (card_pos.2 ⟨x v, ?_⟩))).2
    ((Nat.cast_le.2 (card_le_card_of_surjOn f fun a ha => ?_)).trans hc)
  · exact mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩
  · obtain ⟨-, y, hy, rfl⟩ := mem_filter.1 (mem_coe.1 ha)
    exact h y hy

end transformed_pair_mem

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ} {j n : ℕ}
  {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {τ : real_matrix_index E → κ ⊕ ρ → ℕ}

theorem card_fin_fun_eq_exp (A : Type) [Fintype A] [Nonempty A] (n : ℕ) :
    (Fintype.card (Fin n → A) : ℝ) = Real.exp (n * Real.log (Fintype.card A)) := by
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 Fintype.card_pos)]
  simp [Fintype.card_fun]

theorem nonempty_of_weight_ne_zero (hn : 0 < n) (h : rational_configuration_weight_1 s I E j n τ ≠ 0) :
    Nonempty ρ ∧ Nonempty κ ∧ Nonempty (CMFieldProperties_1 I j) := by
  obtain ⟨r, i, ω, -⟩ := exists_theta_index_pattern h
  exact ⟨⟨r ⟨0, hn⟩⟩, ⟨i ⟨0, hn⟩⟩, ⟨ω ⟨0, hn⟩⟩⟩

theorem configuration_weight_false_le (hn : 0 < n) (h : rational_configuration_weight_1 s I E j n τ ≠ 0) :
    coordinate_influence (rational_configuration_weight_1 s I E j n τ) (.inl false) ≤ n * CompatibleLieEmbedding I j + n * Real.log (Fintype.card κ) := by
  obtain ⟨-, hκ, hW⟩ := nonempty_of_weight_ne_zero hn h
  refine influence_le_of_card_le h (univ : Finset ((Fin n → CMFieldProperties_1 I j) × (Fin n → κ)))
    (fun p k => (.inl (p.2 k), (p.1 k).scaled_pair_sum ⊥)) (fun x hx => ?_) (le_of_eq ?_)
  · obtain ⟨r, i, ω, -, rfl⟩ := exists_coordinate_factor_of_nonzero hx
    exact ⟨(ω, i), mem_univ _, rfl⟩
  · rw [CompatibleLieEmbedding, card_univ, Fintype.card_prod, Nat.cast_mul, card_fin_fun_eq_exp, card_fin_fun_eq_exp,
      Real.exp_add]

private theorem configuration_weight_true_le_constant (hn : 0 < n) (h : rational_configuration_weight_1 s I E j n τ ≠ 0)
    (W : Finset (Fin n → ρ)) (hW : ∀ r, lie_102 (fun a => a) r = right_coordinate_count τ → r ∈ W) {c : ℝ}
    (hc : #W ≤ Real.exp c) :
    coordinate_influence (rational_configuration_weight_1 s I E j n τ) (.inl true) ≤ n * CompatibleLieEmbedding I j + c := by
  obtain ⟨-, -, hω⟩ := nonempty_of_weight_ne_zero hn h
  refine influence_le_of_card_le h ((univ : Finset (Fin n → CMFieldProperties_1 I j)) ×ˢ W)
    (fun p k => (.inr (p.2 k), (p.1 k).scaled_pair_sum ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, hr, rfl⟩ := exists_coordinate_factor_of_nonzero hx
    exact ⟨(ω, r), mem_product.2 ⟨mem_univ _, hW r hr.row⟩, rfl⟩
  · rw [card_product, card_univ, Nat.cast_mul, card_fin_fun_eq_exp, Real.exp_add]
    exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

theorem influence_le_add_entropy (hn : 0 < n) (h : rational_configuration_weight_1 s I E j n τ ≠ 0) :
    coordinate_influence (rational_configuration_weight_1 s I E j n τ) (.inl true) ≤
      n * CompatibleLieEmbedding I j + n * ∑ r, Real.negMulLog (right_coordinate_count τ r / n) :=
  configuration_weight_true_le_constant hn h {u | lie_102 (fun a => a) u = right_coordinate_count τ}
    (fun r hr => mem_filter.2 ⟨mem_univ r, hr⟩)
    (card_type_class_le_exp_entropy hn _ _ fun u hu => (mem_filter.1 hu).2)

theorem configuration_weight_true_le_log_card (hn : 0 < n) (h : rational_configuration_weight_1 s I E j n τ ≠ 0) :
    coordinate_influence (rational_configuration_weight_1 s I E j n τ) (.inl true) ≤ n * CompatibleLieEmbedding I j + n * Real.log (Fintype.card ρ) := by
  obtain ⟨hρ, -, -⟩ := nonempty_of_weight_ne_zero hn h
  exact configuration_weight_true_le_constant hn h univ (fun r _ => mem_univ r)
    (le_of_eq (by rw [card_univ, card_fin_fun_eq_exp]))

theorem embedding_le_influence (h : rational_configuration_weight_1 s I E j n τ ≠ 0) :
    n * CompatibleLieEmbedding I j ≤ coordinate_influence (rational_configuration_weight_1 s I E j n τ) (.inl true) := by
  classical
  obtain ⟨r, i, -, hr⟩ := exists_theta_index_pattern h
  rw [coordinate_influence, filter_congr_decidable]
  refine Eq.trans_le ?_ (log_nat_mono_1 (card_le_card_of_injOn (s := univ)
    (fun ω => eval2_pderiv_sum_smul_map s E r i ω (.inl true))
    (fun ω _ => mem_coe.2 (mem_filter.2 ⟨mem_univ _, _, hr.configuration_weight_ne_zero ω, rfl⟩))
    fun ω _ ω' _ e => (coordinate_factor_data_injective e).2))
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, CompatibleLieEmbedding]

theorem relation_term_le_log_add_sum (hn : 0 < n) (h : rational_configuration_weight_1 s I E j n τ ≠ 0) (e : E) :
    coordinate_influence (rational_configuration_weight_1 s I E j n τ) (.inr e) ≤
      n * Real.log (Fintype.card κ) + ∑ c, left_exponent_1 τ c * relation_term_bound (s.x c e) I j := by
  obtain ⟨-, hκ, hω⟩ := nonempty_of_weight_ne_zero hn h
  simp only [mul_comm (left_exponent_1 τ _ : ℝ)]
  refine influence_le_of_card_le h (({i | lie_102 (fun a => a) i = left_exponent_1 τ} : Finset (Fin n → κ)).sigma
    fun i => Fintype.piFinset fun k => univ.image (CMFieldProperties_1.scaled_pair_sum (s.x (i k) e)))
    (fun p k => (.inl (p.1 k), p.2 k)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, hr, rfl⟩ := exists_coordinate_factor_of_nonzero hx
    exact ⟨⟨i, _⟩, mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, hr.homogeneous_gradient_estimate⟩,
      Fintype.mem_piFinset.2 fun k => mem_image_of_mem _ (mem_univ (ω k))⟩, rfl⟩
  rw [card_sigma, Nat.cast_sum, Real.exp_add]
  refine (sum_le_card_nsmul _ _ (Real.exp (∑ c, relation_term_bound (s.x c e) I j * left_exponent_1 τ c))
    fun i hi => le_of_eq ?_).trans ?_
  · rw [Fintype.card_piFinset, Nat.cast_prod, ← (mem_filter.1 hi).2, ← sum_eq_sum_mul_multiplicity_1,
      Real.exp_sum]
    exact prod_congr rfl fun k _ =>
      (Real.exp_log (Nat.cast_pos.2 (univ_nonempty.image _).card_pos)).symm
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.2 (card_le_univ _)).trans (card_fin_fun_eq_exp κ n).le) (Real.exp_pos _).le

theorem coefficient_vector_sq (j : ℕ) : det_scaled_evaluations_eq_smul j ^ 2 = 2 / 2 ^ j :=
  Real.sq_sqrt (by positivity)

theorem linear_coeff_sq_le_two (j : ℕ) : det_scaled_evaluations_eq_smul j ^ 2 ≤ 2 :=
  (coefficient_vector_sq j).trans_le (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))

theorem abs_entry_list_prod_le (j : ℕ) : det_scaled_evaluations_eq_smul j ≤ 2 := by
  nlinarith [linear_coeff_sq_le_two j, coordinate_weight_pos_1 j]

theorem embedding_mul_sq_le_log_card (I : Finset indexed_three_by_three_matrix) (j : ℕ) :
    CompatibleLieEmbedding I j * det_scaled_evaluations_eq_smul j ^ 2 ≤ 2 * Real.log (Fintype.card (HomogeneousAdditionLaw I)) := by
  have := log_nat_mono_1 (Fintype.card_le_of_injective
    (Subtype.val : CMFieldProperties_1 I j → Fin (2 ^ j) → HomogeneousAdditionLaw I) Subtype.val_injective)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
  push_cast at this
  rw [coefficient_vector_sq, mul_div_left_comm, CompatibleLieEmbedding]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  exact this.trans_eq (mul_comm _ _)

end Ari_102.FiniteConfigurations.FiniteAverages_2
