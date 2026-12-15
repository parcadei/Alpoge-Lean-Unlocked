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
        exists_uniform_valuation_bound_of_is_algebraic j (exists_rational_shift_diagonal m (Fin (h * k * q) → Q)) fun v i => (z v i).2 := by
  simp only [family_comparison_of_pointwise, finite_ball_functional, exists_bounded_integer_kernel_generators, push, exists_uniform_valuation_bound_of_is_algebraic, prod_mul_distrib]

theorem matching_indicator_eq_ite {A : Type} [DecidableEq A] (z : FiniteSetWithZeroAndFinset m → Fin j → Bool → A) :
    exists_uniform_valuation_bound_of_is_algebraic j (exists_rational_shift_diagonal m A) z =
      if ∀ e, (fun i => z (bool_finite_ball_data m e false) i e) = fun i => z (bool_finite_ball_data m e true) i e then 1
      else 0 := by
  simp only [exists_uniform_valuation_bound_of_is_algebraic, exists_rational_shift_diagonal, eval_section_eq_edge_sum, funext_iff, forall_comm (α := Bool)]
  convert Fintype.prod_boole
  infer_instance

theorem exists_integer_weight_approximation {L : Fin 3 → (MarkedLabel → Q) → ℚ} {e b : ℝ} (hL : MatrixSplittingConditions L e b) (A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ)
      (Z : (FiniteSetWithZeroAndFinset m → Fin j → (Moc_101 (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℤ),
      ∀ z,
      |θ * exists_uniform_valuation_bound_of_is_algebraic j (finite_ball_functional q (exists_finite_coordinates_of_rel_prime (2 * m * h) (Fin k → Q))) z - θ₁ * ∑ τ ∈ local_derivation_defect_le (2 * m * h) k j A A',
        (family_comparison_of_pointwise (X := fun _ _ => _) (fun i => finite_ball_functional q (bal_100 L (τ i))) z : ℝ) - Z z| ≤
      1 / 2 ^ A + 3 ^ (j * k * (2 * m * h) ^ 2) * e ^ A' * b ^ (j * k * (2 * m * h) ^ 2 - A') := by
  obtain ⟨θ₁, Z, int_109⟩ := finite_index_family_2.exists_dual_tangent_expansion _ hL (2 * m * h) k j A A' θ
  refine ⟨θ₁, fun z => if exists_uniform_valuation_bound_of_is_algebraic j (exists_rational_shift_diagonal m _) (fun v i => (z v i).2) = 1 then
    Z fun e i => (z (split_weight_coordinates (rescale_ultrascale e)) i).1 e else 0, fun z => ?_⟩
  have := (sum_nonneg fun _ _ => abs_nonneg _).trans hL.small
  have := hL.one_le
  simp only [tensor_power_eq_family_comparison j (finite_ball_functional _ _), pointwise_family_comparison, matching_indicator_eq_ite]
  split_ifs <;> simp_all [← sum_mul, tensor_power_eq_family_comparison]
  positivity

theorem exists_compatible_chart_sum {g A A' M : ℕ} {τ : Fin j → IntegralityAndDegreeGrowthBounds g k} (hτ : τ ∈ local_derivation_defect_le g k j A A')
    (hM : M + A + A' ≤ j * k * g ^ 2) :
    ∃ ω : Fin j → valuation_operator_compatibility g k, (∀ i, (ω i).1.1 = τ i) ∧ ∑ i, valuation_chart_of_transcendental (ω i) = M := by
  simp only [local_derivation_defect_le, mem_filter, mem_univ, true_and, Fin.sum_univ_three] at hτ
  obtain ⟨hk, h2, h1⟩ := hτ
  have e : ∑ i, ∑ s, ((τ i s 0 : ℕ) + τ i s 1 + τ i s 2) = j * k * g ^ 2 := by
    simp [hk]; ring
  simp only [sum_add_distrib] at e
  obtain ⟨μ, hμ, hM'⟩ := exists_le_family_sum_eq (fun p : Fin j × EquivariantResidueModel g => (τ p.1 p.2 0 : ℕ)) (M := M)
    (by simp only [Fintype.sum_prod_type]; omega)
  refine ⟨fun i => ⟨(τ i, fun s => ⟨μ (i, s), by have := hμ (i, s); have := (τ i s 0).2; omega⟩),
    fun s => hμ (i, s)⟩, fun _ => rfl, ?_⟩
  simpa [valuation_chart_of_transcendental, Fintype.sum_prod_type] using hM'

theorem card_local_derivation_defect_le (g k j A A' : ℕ) :
    (#(local_derivation_defect_le g k j A A') : ℝ) ≤ Real.exp (3 * g ^ 2 * Real.log (k + 1) * j) := by
  calc (#(local_derivation_defect_le g k j A A') : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (3 * g ^ 2 * j) := by
        exact_mod_cast (card_le_univ _).trans (by simp [← pow_mul])
    _ = _ := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; push_cast; ring_nf

theorem finite_coordinates_map {g : ℕ} {A B : Type} [DecidableEq A] [DecidableEq B] {f : A → B}
    (hf : Function.Injective f)
    (x : Moc_101 g → A) : exists_finite_coordinates_of_rel_prime g B (fun e => f (x e)) = exists_finite_coordinates_of_rel_prime g A x := by
  simp only [exists_finite_coordinates_of_rel_prime, hf.eq_iff]

theorem exists_weight_reindexing [Nonempty Q] {ϱ n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : (Fin n → (Moc_101 (2 * m) → Fin ϱ → Q) × (Bool → Fin (ϱ * q) → Q)) →
        Fin j → (Moc_101 (2 * m * h) → Fin (k * ϱ) → Q) × (Bool → Fin (h * (k * ϱ) * q) → Q),
      ∀ x, exists_uniform_valuation_bound_of_is_algebraic n (exists_common_source_indices m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
        exists_uniform_valuation_bound_of_is_algebraic j (finite_ball_functional q (exists_finite_coordinates_of_rel_prime (2 * m * h) (Fin (k * ϱ) → Q))) fun v => r (x v) := by
  obtain ⟨r₀, hr⟩ := power_bound_reindex_product (Q := Fin ϱ → Q) (a := 2 * m) (k := k) hn
  obtain ⟨f⟩ : Nonempty ((Fin k → Fin ϱ → Q) ↪ (Fin (k * ϱ) → Q)) :=
    Function.Embedding.nonempty_of_card_le (by simp [← pow_mul, mul_comm])
  obtain ⟨φ⟩ : Nonempty (Fin n × Fin (ϱ * q) ↪ Fin j × Fin (h * (k * ϱ) * q)) :=
    Function.Embedding.nonempty_of_card_le (by simp; nlinarith [Nat.zero_le (ϱ * q)])
  refine ⟨fun y i => (fun e => f (r₀ e (fun a => (y a).1 (rescale_ultrascale e)) i),
    fun b t =>
      Function.extend φ (fun p => (y p.1).2 b p.2) (fun _ => Classical.arbitrary Q) (i, t)),
    fun x => ?_⟩
  simp only [tensor_power_eq_family_comparison j (finite_ball_functional _ _), pointwise_family_comparison]
  rw [show exists_uniform_valuation_bound_of_is_algebraic n _ x =
      exists_uniform_valuation_bound_of_is_algebraic n (exists_finite_coordinates_of_rel_prime (2 * m) _) (fun e a => (x (split_weight_coordinates e) a).1 e) * exists_uniform_valuation_bound_of_is_algebraic n (exists_rational_shift_diagonal m _) fun v a => (x v a).2
    by simp only [exists_uniform_valuation_bound_of_is_algebraic, exists_common_source_indices, exists_bounded_integer_kernel_generators, push, prod_mul_distrib]]
  congr 1
  · simp only [exists_uniform_valuation_bound_of_is_algebraic, family_comparison_of_pointwise, finite_coordinates_map f.injective] at hr ⊢
    exact hr _
  · rw [matching_indicator_eq_ite, matching_indicator_eq_ite]
    refine if_congr ⟨fun H e => funext fun i => funext fun t => ?_,
      fun H e => funext fun a => funext fun s => ?_⟩ rfl rfl
    · by_cases hp : ∃ p, φ p = (i, t)
      · obtain ⟨p, hp⟩ := hp
        simp only [← hp, φ.injective.extend_apply]
        exact congrFun (congrFun (H e) p.1) p.2
      · simp [Function.extend_apply' _ _ _ hp]
    · have := congrFun (congrFun (H e) (φ (a, s)).1) (φ (a, s)).2
      simpa [φ.injective.extend_apply] using this

end IndexedSum

end Ari_102
