module

public import P.ScaledFiltrationEquivariantLe_M07581
public import P.FinitePolynomialSystemEstimate_M29879

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.UltrafilterConeEstimates
open UltrafilterScale EquivariantCone FiniteMeasures L2

variable {R : UltrafilterScale} {W : EquivariantCone R} {w : ℕ → Fin R.n → ℝ≥0}

theorem weight_subsequence_estimate (hw : ∀ i, weight_vector_condition (w (i + 1)) (w i)) {σ : Type} [Fintype σ] [DecidableEq σ] {𝔭 : PadicComplexValuation}
    {s : σ → ℕ → ℝ} {a : σ × Fin R.n → ℝ≥0} {𝔖 r z} (hl : W.admissible_sequence_family 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = w (r - k)) (k : ℕ) (hk : k < r) :
    weighted_witt_matrix_condition W 𝔭 s a (e 0) (e (k + 1)) (𝔭.encard_ge_of_short_vector ^ (k + 1)) ∧ weighted_witt_matrix_condition W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.encard_ge_of_short_vector ^ (k + 1)) := by
  have step : ∀ k < r, weighted_witt_matrix_condition W 𝔭 s a (e k) (e (k + 1)) 𝔭.encard_ge_of_short_vector ∧ weighted_witt_matrix_condition W 𝔭 s a (e k) (e (k + 1)) (-𝔭.encard_ge_of_short_vector) := by
    intro k hk
    refine siegel_step_weight_comparison hs (he _ _ k.lt_succ_self hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).1
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).2
    · rw [ha k hk.le, ha _ hk, show r - k = r - (k + 1) + 1 by omega]
      exact hw _
  induction k with
  | zero => simpa only [zero_add, pow_one] using step 0 hk
  | succ k ih =>
    obtain ⟨p, p'⟩ := ih (by omega)
    obtain ⟨q, q'⟩ := step (k + 1) hk
    have h₁ := he 0 (k + 1) (by omega) (by omega)
    have h₂ := he (k + 1) (k + 1 + 1) (by omega) (by omega)
    have h₃ := he 0 (k + 1 + 1) (by omega) (by omega)
    rw [pow_succ _ (k + 1), ← neg_mul]
    exact ⟨p.weighted_matrix_condition_mul h₁ h₂ h₃ p' q q', p'.weighted_matrix_condition_mul h₁ h₂ h₃ (by rwa [neg_neg]) q q'⟩

def paired_weight_1 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := w (![r, 0] p.1) p.2

private def scaled_filtration_equivariant_le {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def block_coordinate_weight_1 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) {m : ℕ} (l : Fin m)
    (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then w (r - q.2) p.2 else 0

private def block_coordinate_weight {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => paired_weight_1 w r (α, p.2)) 0

private def large_degree_power_bounds (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem approximation_mem {𝔭 : PadicComplexValuation} {𝔖 r z} (hl : W.admissible_sequence_family 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, large_degree_power_bounds z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1

private theorem weight_sequence_estimate (hw : ∀ i, weight_vector_condition (w (i + 1)) (w i)) {𝔭 : PadicComplexValuation} {𝔖 r z} (hr : 0 < r)
    (hl : W.admissible_sequence_family 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    weighted_witt_matrix_condition W 𝔭 (large_degree_power_bounds z r m) (block_coordinate_weight w r m + block_coordinate_weight_1 w r l) (.inl 0) (.inl 1) (𝔭.encard_ge_of_short_vector ^ r) := by
  have h := weight_subsequence_estimate hw (a := block_coordinate_weight w r m + block_coordinate_weight_1 w r l) hl (approximation_mem hl m) (scaled_filtration_equivariant_le r l) ?_ ?_ ?_
    (r - 1) (by omega)
  · rw [Nat.sub_add_cancel hr] at h
    simpa only [scaled_filtration_equivariant_le, ite_true, hr.ne', ite_false, lt_irrefl, dite_false] using h.1
  · intro k k' hk hk'
    unfold scaled_filtration_equivariant_le
    split_ifs <;> first | omega | simp [hk.ne]
  · intro k hk
    unfold scaled_filtration_equivariant_le
    split_ifs with h₀ h₁
    · rw [h₀]
      rfl
    · rfl
    · rw [show k = r by omega]
      rfl
  · intro k hk
    funext j
    unfold scaled_filtration_equivariant_le
    split_ifs with h₀ h₁
    · simp [block_coordinate_weight, block_coordinate_weight_1, paired_weight_1, h₀]
    · simp [block_coordinate_weight, block_coordinate_weight_1]
    · simp [block_coordinate_weight, block_coordinate_weight_1, paired_weight_1, show k = r by omega]

private theorem paired_weight_orthogonality {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → prime_residue_family} (h : Inv_100 R Z) (l l' : Fin m) :
    matrix_family_bilinear_form (W.K Z (block_coordinate_weight_1 w r l)) (W.K Z (block_coordinate_weight_1 w r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.bilinear_form_eq_sum_min h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ eva_108 => by simp [block_coordinate_weight_1, eva_108]) (by simp)]
  split_ifs with hl <;> simp [block_coordinate_weight_1, hl]

private theorem block_weight_eq_paired_weight {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → prime_residue_family} (h : Inv_100 R Z) :
    W.K Z (block_coordinate_weight w r m) = W.K (Z ∘ .inl) (paired_weight_1 w r) :=
  W.restrict_weights_to_embedding Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [block_coordinate_weight])

theorem prime_residue_chain_bound (hw : ∀ i, weight_vector_condition (w (i + 1)) (w i)) {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) {𝔖} (hc : W.valuation_sequence_condition_1 𝔭 𝔖) {r z}
    (hr : 0 < r) (hl : W.admissible_sequence_family 𝔭 𝔖 r z) {Z Y : prime_residue_family} (h : R.prime_residue_bounds ![Z, Y] ![z 0, z r]) :
    R.prime_residue_bounds ![Z + (𝔭.encard_ge_of_short_vector ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (paired_weight_1 w r)) = W.ν 𝔭 (W.K ![Z + (𝔭.encard_ge_of_short_vector ^ r) • Y, Y] (paired_weight_1 w r)) := by
  have weighted_product_bound_2 : ∀ m : ℕ, ∃ V : Fin m × Fin r → prime_residue_family, R.prime_residue_bounds (Sum.elim ![Z, Y] V) (large_degree_power_bounds z r m) := fun m => by
    obtain ⟨V, -, -, hV⟩ := exists_residue_family_realization h.1 (w := fun q : Fin m × Fin r => z q.2) fun q => (hl.1 _ q.2.2.le).2
    exact ⟨V, hV (fun α _ x => x α) _ h⟩
  have paired_bounds_of_iterate_le : ∀ {m : ℕ} (V : Fin m × Fin r → prime_residue_family),
      finite_polynomial_system_estimate (.inl 0) (.inl 1) (𝔭.encard_ge_of_short_vector ^ r) (Sum.elim ![Z, Y] V) ∘ .inl = ![Z + (𝔭.encard_ge_of_short_vector ^ r) • Y, Y] := fun V => by
    funext α
    fin_cases α <;> rfl
  constructor
  · obtain ⟨V, hV⟩ := weighted_product_bound_2 1
    exact paired_bounds_of_iterate_le V ▸ (weight_sequence_estimate hw hr hl 0 _ hV).1.comp Function.Embedding.inl
  refine dist_le_zero.1 (W.exists_invariant_siegel_families h_prime_4 _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := weighted_product_bound_2 (m + 1)
  have hV' := (weight_sequence_estimate hw hr hl 0 _ hV).1
  have hF := Inv_100.invariant_siegel_family_of_specialization hV
  have hF' := Inv_100.invariant_siegel_family_of_specialization hV'
  refine ⟨_, inferInstance, _, _, block_coordinate_weight w r (m + 1), block_coordinate_weight w r (m + 1), fun l => block_coordinate_weight_1 w r l.succ,
    fun l => block_coordinate_weight_1 w r l.succ, hF, hF', hc _ _ hV (approximation_mem hl _), hc _ _ hV' (approximation_mem hl _),
    block_weight_eq_paired_weight hF, by rw [block_weight_eq_paired_weight hF', paired_bounds_of_iterate_le], fun l => W.kernel_congr_on_support hF hF' _ ?_, fun l => ?_, fun l l' eva_108 => ?_,
    fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [finite_polynomial_system_estimate]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [MetricConeWithPairing.norm_sq_eq_step_sum, paired_weight_orthogonality hF, ite_eq_left rfl]
  · exact (paired_weight_orthogonality hF _ _).trans (ite_eq_right fun e => eva_108 (Fin.succ_injective _ e))
  · rw [(weight_sequence_estimate hw hr hl l.succ _ hV).2, dist_self]

theorem residue_family_of_local {Z Y : prime_residue_family} (int_109 : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z i ω, Y i ω)) ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map (Y i)))) :
    R.joint_vs_product_residue_error Z fun _ : Unit => Y := by
  refine hi.mono (fun _ => measure_weight_nonneg_1 _ _) fun i => ?_
  have := weight_distance_map_le (IntegralFieldRealization.map fun ω => (Z i ω, Y i ω)) ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete ((measurable_of_loc (int_109 i)).prodMk (measurable_of_loc (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurable_of_loc (hY i))] at this

theorem prime_residue_bounds_pair {X Y : prime_residue_family} {x y} (hX : R.locus_weight_bound X x) (hY : R.locus_weight_bound Y y)
    (h : R.joint_vs_product_residue_error Y fun _ : Unit => X) : R.prime_residue_bounds ![X, Y] ![x, y] := by
  have := (prime_residue_bounds.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

end Ari_102.number_field_zeta_condition.UltrafilterConeEstimates
