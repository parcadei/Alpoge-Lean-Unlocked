module

public import P.ExtendAlgebraicallyIndependentCoordina_M67531

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteAverages_2

section transformed_pair_mem
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}

theorem coordinate_influence_nonneg (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ coordinate_influence T v := Real.log_natCast_nonneg _

theorem influence_le_of_card_le (h0 : T ≠ 0) {v : Bool ⊕ E} {α : Type} (S : Finset α) (f : α → X v)
    (h : ∀ x, T x ≠ 0 → ∃ a ∈ S, f a = x v) {c : ℝ} (hc : #S ≤ Real.exp c) : coordinate_influence T v ≤ c := by
  classical
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  rw [coordinate_influence, Real.log_le_iff_le_exp (Nat.cast_pos.2 (card_pos.2 ⟨x₀ v, by simpa using ⟨x₀, hx₀, rfl⟩⟩))]
  refine le_trans (Nat.cast_le.2 (card_le_card_of_surjOn f fun a ha => ?_)) hc
  obtain ⟨x, hx, rfl⟩ := (mem_filter.1 ha).2
  exact h x hx

theorem log_card_le_coordinate_bound {v : Bool ⊕ E} {α : Type} [Fintype α] (f : α → X v) (hf : Function.Injective f)
    (h : ∀ a, ∃ x, T x ≠ 0 ∧ x v = f a) : Real.log (Fintype.card α) ≤ coordinate_influence T v :=
  log_nat_mono_1 (card_le_card_of_injOn f (fun a _ => by simpa using h a) hf.injOn)

end transformed_pair_mem

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ} {j n : ℕ}
  {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {τ : real_matrix_index E → κ ⊕ ρ → ℕ}

theorem card_fin_fun_eq_exp (A : Type) [Fintype A] [Nonempty A] (n : ℕ) :
    (Fintype.card (Fin n → A) : ℝ) = Real.exp (n * Real.log (Fintype.card A)) := by
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 Fintype.card_pos)]
  simp

theorem nonempty_of_weight_ne_zero (hn : 0 < n) (h : rational_configuration_weight_1 s I E j n τ ≠ 0) :
    Nonempty ρ ∧ Nonempty κ ∧ Nonempty (CMFieldProperties_1 I j) :=
  let ⟨r, i, ω, _⟩ := exists_theta_index_pattern h
  ⟨⟨r ⟨0, hn⟩⟩, ⟨i ⟨0, hn⟩⟩, ⟨ω ⟨0, hn⟩⟩⟩

theorem configuration_weight_false_le (hn : 0 < n) (h : rational_configuration_weight_1 s I E j n τ ≠ 0) :
    coordinate_influence (rational_configuration_weight_1 s I E j n τ) (.inl false) ≤ n * CompatibleLieEmbedding I j + n * Real.log (Fintype.card κ) := by
  obtain ⟨-, _, _⟩ := nonempty_of_weight_ne_zero hn h
  refine influence_le_of_card_le h (univ : Finset ((Fin n → CMFieldProperties_1 I j) × (Fin n → κ)))
    (fun p k => (.inl (p.2 k), (p.1 k).scaled_pair_sum ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, -, rfl⟩ := exists_coordinate_factor_of_nonzero hx
    exact ⟨(ω, i), mem_univ _, rfl⟩
  · rw [card_univ, Fintype.card_prod, Nat.cast_mul, card_fin_fun_eq_exp, card_fin_fun_eq_exp, Real.exp_add, CompatibleLieEmbedding]

private theorem configuration_weight_true_le_constant (hn : 0 < n) (h : rational_configuration_weight_1 s I E j n τ ≠ 0) (W : Finset (Fin n → ρ))
    (hW : ∀ r, lie_102 (fun a => a) r = right_coordinate_count τ → r ∈ W) {c : ℝ} (hc : #W ≤ Real.exp c) :
    coordinate_influence (rational_configuration_weight_1 s I E j n τ) (.inl true) ≤ n * CompatibleLieEmbedding I j + c := by
  obtain ⟨-, -, _⟩ := nonempty_of_weight_ne_zero hn h
  refine influence_le_of_card_le h ((univ : Finset (Fin n → CMFieldProperties_1 I j)) ×ˢ W)
    (fun p k => (.inr (p.2 k), (p.1 k).scaled_pair_sum ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, ho, rfl⟩ := exists_coordinate_factor_of_nonzero hx
    exact ⟨(ω, r), mem_product.2 ⟨mem_univ _, hW r ho.row⟩, rfl⟩
  · rw [card_product, card_univ, Nat.cast_mul, card_fin_fun_eq_exp, Real.exp_add, CompatibleLieEmbedding]
    exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

theorem influence_le_add_entropy (hn : 0 < n) (h : rational_configuration_weight_1 s I E j n τ ≠ 0) :
    coordinate_influence (rational_configuration_weight_1 s I E j n τ) (.inl true) ≤ n * CompatibleLieEmbedding I j + n * ∑ r, Real.negMulLog (right_coordinate_count τ r / n) := by
  classical
  exact configuration_weight_true_le_constant hn h {r | lie_102 (fun a => a) r = right_coordinate_count τ} (by simp)
    (card_type_class_le_exp_entropy hn _ _ fun _ hr => (mem_filter.1 hr).2)

theorem configuration_weight_true_le_log_card (hn : 0 < n) (h : rational_configuration_weight_1 s I E j n τ ≠ 0) :
    coordinate_influence (rational_configuration_weight_1 s I E j n τ) (.inl true) ≤ n * CompatibleLieEmbedding I j + n * Real.log (Fintype.card ρ) := by
  classical
  obtain ⟨_, -, -⟩ := nonempty_of_weight_ne_zero hn h
  exact configuration_weight_true_le_constant hn h univ (by simp) (card_fin_fun_eq_exp ρ n).le

theorem embedding_le_influence (h : rational_configuration_weight_1 s I E j n τ ≠ 0) : n * CompatibleLieEmbedding I j ≤ coordinate_influence (rational_configuration_weight_1 s I E j n τ) (.inl true) := by
  obtain ⟨r, i, -, ho⟩ := exists_theta_index_pattern h
  have := log_card_le_coordinate_bound (T := rational_configuration_weight_1 s I E j n τ) (fun ω : Fin n → CMFieldProperties_1 I j => eval2_pderiv_sum_smul_map s E r i ω (.inl true))
    (fun _ _ e => (coordinate_factor_data_injective e).2) fun ω => ⟨_, ho.configuration_weight_ne_zero ω, rfl⟩
  simpa [CompatibleLieEmbedding] using this

theorem relation_term_le_log_add_sum (hn : 0 < n) (h : rational_configuration_weight_1 s I E j n τ ≠ 0) (e : E) :
    coordinate_influence (rational_configuration_weight_1 s I E j n τ) (.inr e) ≤
      n * Real.log (Fintype.card κ) + ∑ c, left_exponent_1 τ c * relation_term_bound (s.x c e) I j := by
  classical
  obtain ⟨-, _, _⟩ := nonempty_of_weight_ne_zero hn h
  let scaled_pair_sum : κ → Finset (AdmissibleSequenceBounds I j) := fun c => univ.image (CMFieldProperties_1.scaled_pair_sum (s.x c e))
  let W : Finset (Fin n → κ) := {i | lie_102 (fun a => a) i = left_exponent_1 τ}
  refine influence_le_of_card_le h (W.sigma fun i => Fintype.piFinset fun k => scaled_pair_sum (i k))
    (fun p k => (.inl (p.1 k), p.2 k)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, ho, rfl⟩ := exists_coordinate_factor_of_nonzero hx
    refine ⟨⟨i, fun k => (ω k).scaled_pair_sum (s.x (i k) e)⟩, mem_sigma.2 ⟨by simpa [W] using ho.homogeneous_gradient_estimate, ?_⟩, rfl⟩
    exact Fintype.mem_piFinset.2 fun k => mem_image_of_mem _ (mem_univ _)
  · have outside_exceptional_primes (c : κ) : (#(scaled_pair_sum c) : ℝ) = Real.exp (relation_term_bound (s.x c e) I j) :=
      (Real.exp_log (Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _)))).symm
    have h_loc_5629 : ∀ i ∈ W, (#(Fintype.piFinset fun k => scaled_pair_sum (i k)) : ℝ) =
        Real.exp (∑ c, left_exponent_1 τ c * relation_term_bound (s.x c e) I j) := fun i hi => by
      rw [Fintype.card_piFinset, Nat.cast_prod, prod_congr rfl fun k _ => outside_exceptional_primes (i k), ← Real.exp_sum,
        sum_eq_sum_mul_multiplicity_1 (fun a => a) i fun c => relation_term_bound (s.x c e) I j, (mem_filter.1 hi).2]
      simp only [mul_comm]
    rw [card_sigma, Nat.cast_sum, sum_congr rfl h_loc_5629, sum_const, nsmul_eq_mul, Real.exp_add, ← card_fin_fun_eq_exp]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ _)) (Real.exp_pos _).le

theorem coefficient_vector_sq (j : ℕ) : det_scaled_evaluations_eq_smul j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem linear_coeff_sq_le_two (j : ℕ) : det_scaled_evaluations_eq_smul j ^ 2 ≤ 2 := by
  rw [coefficient_vector_sq]
  exact div_le_self zero_le_two (one_le_pow₀ one_le_two)

theorem abs_entry_list_prod_le (j : ℕ) : det_scaled_evaluations_eq_smul j ≤ 2 := by nlinarith [linear_coeff_sq_le_two j, coordinate_weight_pos_1 j]

theorem embedding_mul_sq_le_log_card (I : Finset indexed_three_by_three_matrix) (j : ℕ) : CompatibleLieEmbedding I j * det_scaled_evaluations_eq_smul j ^ 2 ≤ 2 * Real.log (Fintype.card (HomogeneousAdditionLaw I)) := by
  have h : CompatibleLieEmbedding I j ≤ 2 ^ j * Real.log (Fintype.card (HomogeneousAdditionLaw I)) := by
    have := log_nat_mono_1 (Fintype.card_le_of_injective (fun ω : CMFieldProperties_1 I j => ω.1) Subtype.val_injective)
    rwa [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_two] at this
  rw [coefficient_vector_sq]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  field_simp

end Ari_102.FiniteConfigurations.FiniteAverages_2
