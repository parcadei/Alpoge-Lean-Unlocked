module

public import P.ValuationChartOfTranscendental_M50081
public import P.ExistsDivisibleLogCutoff_M87408

@[expose] public section

open Finset Filter Topology

namespace Ari_102

open finite_index_family_2

namespace IndexedSum

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j : ℕ}

omit [Fintype Q] in
theorem pointwise_family_comparison (B : Fin j → (Moc_101 (2 * m * h) → Fin k → Q) → ℚ)
    (z : FiniteSetWithZeroAndFinset m → Fin j → (Moc_101 (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) :
    family_comparison_of_pointwise (X := fun _ _ => _) (fun i => finite_ball_functional q (B i)) z =
      family_comparison_of_pointwise (X := fun _ _ => Fin k → Q) B (fun e i => (z (split_weight_coordinates (rescale_ultrascale e)) i).1 e) *
        exists_uniform_valuation_bound_of_is_algebraic j (exists_rational_shift_diagonal m (Fin (h * k * q) → Q)) fun v i => (z v i).2 :=
  prod_mul_distrib

theorem matching_indicator_eq_ite {A : Type} [DecidableEq A] (z : FiniteSetWithZeroAndFinset m → Fin j → Bool → A) :
    exists_uniform_valuation_bound_of_is_algebraic j (exists_rational_shift_diagonal m A) z = if ∀ e, (fun i => z (bool_finite_ball_data m e false) i e) = fun i => z (bool_finite_ball_data m e true) i e then 1
      else 0 := by
  simp only [exists_uniform_valuation_bound_of_is_algebraic, exists_rational_shift_diagonal, eval_section_eq_edge_sum, funext_iff]
  split_ifs with h
  · exact prod_eq_one fun i _ => ite_eq_left fun e => h e i
  · obtain ⟨i, hi⟩ := not_forall.1 (mt forall_comm.1 h)
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem exists_integer_weight_approximation {L : Fin 3 → (MarkedLabel → Q) → ℚ} {e b : ℝ} (hL : MatrixSplittingConditions L e b) (A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (FiniteSetWithZeroAndFinset m → Fin j → (Moc_101 (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℤ), ∀ z,
      |θ * exists_uniform_valuation_bound_of_is_algebraic j (finite_ball_functional q (exists_finite_coordinates_of_rel_prime (2 * m * h) (Fin k → Q))) z - θ₁ * ∑ τ ∈ local_derivation_defect_le (2 * m * h) k j A A',
        (family_comparison_of_pointwise (X := fun _ _ => _) (fun i => finite_ball_functional q (bal_100 L (τ i))) z : ℝ) - Z z| ≤
      1 / 2 ^ A + 3 ^ (j * k * (2 * m * h) ^ 2) * e ^ A' * b ^ (j * k * (2 * m * h) ^ 2 - A') := by
  obtain ⟨θ₁, Z, int_109⟩ := exists_dual_tangent_expansion L hL (2 * m * h) k j A A' θ
  refine ⟨θ₁, fun z => if exists_uniform_valuation_bound_of_is_algebraic j (exists_rational_shift_diagonal m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 1 then
    Z fun e i => (z (split_weight_coordinates (rescale_ultrascale e)) i).1 e else 0, fun z => ?_⟩
  have hz := int_109 fun e i => (z (split_weight_coordinates (rescale_ultrascale e)) i).1 e
  simp only [tensor_power_eq_family_comparison j (finite_ball_functional q _), pointwise_family_comparison, ← tensor_power_eq_family_comparison]
  by_cases h1 : exists_uniform_valuation_bound_of_is_algebraic j (exists_rational_shift_diagonal m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 1
  · simpa only [h1, mul_one, ite_true] using hz
  · have h0 : exists_uniform_valuation_bound_of_is_algebraic j (exists_rational_shift_diagonal m (Fin (h * k * q) → Q)) (fun v i => (z v i).2) = 0 := by
      rw [matching_indicator_eq_ite] at h1 ⊢
      exact ite_eq_right fun h => h1 (ite_eq_left h)
    refine le_trans ?_ ((abs_nonneg _).trans hz)
    simp [h0]

theorem exists_compatible_chart_sum {g A A' M : ℕ} {τ : Fin j → IntegralityAndDegreeGrowthBounds g k} (hτ : τ ∈ local_derivation_defect_le g k j A A')
    (hM : M + A + A' ≤ j * k * g ^ 2) :
    ∃ ω : Fin j → valuation_operator_compatibility g k, (∀ i, (ω i).1.1 = τ i) ∧ ∑ i, valuation_chart_of_transcendental (ω i) = M := by
  obtain ⟨-, hsum, h2, h1⟩ := mem_filter.1 hτ
  have h_le_3987 : ∑ i, ∑ s, (τ i s 0 : ℕ) + ∑ i, ∑ s, (τ i s 1 : ℕ) + ∑ i, ∑ s, (τ i s 2 : ℕ) = j * k * g ^ 2 := by
    simp only [Fin.sum_univ_three] at hsum
    simp only [← sum_add_distrib, hsum, sum_const, card_univ, card_residue_model, smul_eq_mul, Fintype.card_fin]
    ring
  obtain ⟨μ, hμ, hM'⟩ := exists_le_family_sum_eq (M := M) (fun p : Fin j × EquivariantResidueModel g => (τ p.1 p.2 0 : ℕ))
    (by rw [Fintype.sum_prod_type]; dsimp only; omega)
  refine ⟨fun i => ⟨(τ i, fun s => ⟨μ (i, s), (hμ (i, s)).trans_lt (τ i s 0).2⟩), fun s => hμ (i, s)⟩,
    fun _ => rfl, ?_⟩
  rw [← hM', Fintype.sum_prod_type]
  rfl

theorem card_local_derivation_defect_le (g k j A A' : ℕ) : (#(local_derivation_defect_le g k j A A') : ℝ) ≤ Real.exp (3 * g ^ 2 * Real.log (k + 1) * j) := by
  have : #(local_derivation_defect_le g k j A A') ≤ (k + 1) ^ (3 * g ^ 2 * j) := (card_le_univ _).trans_eq (by simp [← pow_mul])
  refine le_trans (by exact_mod_cast this : _ ≤ ((k : ℝ) + 1) ^ (3 * g ^ 2 * j)) (le_of_eq ?_)
  rw [← Real.exp_log (by positivity : (0 : ℝ) < (k + 1) ^ (3 * g ^ 2 * j)), Real.log_pow]
  congr 1
  push_cast
  ring

theorem finite_coordinates_map {g : ℕ} {A B : Type} [DecidableEq A] [DecidableEq B] {f : A → B} (hf : Function.Injective f)
    (x : Moc_101 g → A) : exists_finite_coordinates_of_rel_prime g B (fun e => f (x e)) = exists_finite_coordinates_of_rel_prime g A x := by
  simp only [exists_finite_coordinates_of_rel_prime, hf.eq_iff]

theorem exists_weight_reindexing [Nonempty Q] {ϱ n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : (Fin n → (Moc_101 (2 * m) → Fin ϱ → Q) × (Bool → Fin (ϱ * q) → Q)) →
        Fin j → (Moc_101 (2 * m * h) → Fin (k * ϱ) → Q) × (Bool → Fin (h * (k * ϱ) * q) → Q),
      ∀ x, exists_uniform_valuation_bound_of_is_algebraic n (exists_common_source_indices m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
        exists_uniform_valuation_bound_of_is_algebraic j (finite_ball_functional q (exists_finite_coordinates_of_rel_prime (2 * m * h) (Fin (k * ϱ) → Q))) fun v => r (x v) := by
  obtain ⟨r, hr⟩ := power_bound_reindex_product (Q := Fin ϱ → Q) (a := 2 * m) hn
  obtain ⟨f⟩ : Nonempty ((Fin k → Fin ϱ → Q) ↪ (Fin (k * ϱ) → Q)) :=
    Function.Embedding.nonempty_of_card_le (by simp [← pow_mul, mul_comm])
  obtain ⟨φ⟩ : Nonempty ((Fin n → Fin (ϱ * q) → Q) ↪ (Fin j → Fin (h * (k * ϱ) * q) → Q)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
    refine Nat.pow_le_pow_right Fintype.card_pos ((Nat.mul_le_mul_left _ hn).trans_eq ?_)
    ring
  refine ⟨fun w i => (fun e => f (r e (fun t => (w t).1 (rescale_ultrascale e)) i), fun b => φ (fun t => (w t).2 b) i),
    fun x => ?_⟩
  have hsrc : exists_uniform_valuation_bound_of_is_algebraic n (exists_common_source_indices m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
      exists_uniform_valuation_bound_of_is_algebraic n (exists_finite_coordinates_of_rel_prime (2 * m) (Fin ϱ → Q)) (fun e t => (x (split_weight_coordinates e) t).1 e) *
        exists_uniform_valuation_bound_of_is_algebraic n (exists_rational_shift_diagonal m (Fin (ϱ * q) → Q)) fun v t => (x v t).2 := prod_mul_distrib
  rw [hsrc, tensor_power_eq_family_comparison j, pointwise_family_comparison, hr, matching_indicator_eq_ite, matching_indicator_eq_ite]
  congr 1
  · exact prod_congr rfl fun i _ => (finite_coordinates_map f.injective _).symm
  · exact if_congr (forall_congr' fun e => φ.injective.eq_iff.symm) rfl rfl

end IndexedSum

end Ari_102
