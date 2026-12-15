module

public import P.InvariantSiegelFamily_M63356

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.FiniteMeasures
open UltrafilterScale Function

variable {R : UltrafilterScale} {σ : Type}

theorem short_vector_count_nonneg (𝔭 : PadicComplexValuation) (i : ℕ) : 0 ≤ 𝔭.encard_ge_of_short_vector i := by
  cases 𝔭 <;> simp [PadicComplexValuation.encard_ge_of_short_vector]

theorem filtered_lift_smul {Y : prime_residue_family} {N N' : ℕ → ℝ} (h : R.rooted_direction_relation Y N) (u : prime_measure_index_1)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.rooted_direction_relation (u • Y) N' := by
  refine admissible_error_sequence.mono' h (Eventually.of_forall fun _ => measureReal_nonneg)
    (hu.mono fun i hi => measureReal_mono fun ω hω => ?_)
  rw [Set.mem_ofPred_eq, smul_residue_family_apply, Int.cast_mul, abs_mul] at hω
  exact lt_of_mul_lt_mul_left (hi.trans_lt hω) (abs_nonneg _)

def finite_polynomial_system_estimate [DecidableEq σ] (α γ : σ) (u : prime_measure_index_1) (Z : σ → prime_residue_family) : σ → prime_residue_family := update Z α (Z α + u • Z γ)

section valuation_tower_compatibility_4
variable [DecidableEq σ] {α β γ : σ}

theorem shear_cancel_neg (eva_108 : α ≠ γ) (u : prime_measure_index_1) (Z : σ → prime_residue_family) : finite_polynomial_system_estimate α γ u (finite_polynomial_system_estimate α γ (-u) Z) = Z := by
  simp [finite_polynomial_system_estimate, eva_108.symm]

theorem shear_commutator (hαβ : α ≠ β) (h_arg_3275 : β ≠ γ) (hαγ : α ≠ γ) (u v : prime_measure_index_1) (Z : σ → prime_residue_family) :
    finite_polynomial_system_estimate α β (-u) (finite_polynomial_system_estimate β γ (-v) (finite_polynomial_system_estimate α β u (finite_polynomial_system_estimate β γ v Z))) = finite_polynomial_system_estimate α γ (u * v) Z := by
  funext δ
  by_cases hα : δ = α
  · simp only [hα, finite_polynomial_system_estimate, update_self, update_of_ne hαβ, update_of_ne hαβ.symm, update_of_ne h_arg_3275.symm,
      update_of_ne hαγ.symm]
    module
  · by_cases hβ : δ = β
    · simp only [hβ, finite_polynomial_system_estimate, update_self, update_of_ne hαβ.symm, update_of_ne h_arg_3275.symm, update_of_ne hαγ.symm]
      module
    · simp only [finite_polynomial_system_estimate, update_of_ne hα, update_of_ne hβ]

variable [Fintype σ]

theorem prime_residue_bounds_update {Z : σ → prime_residue_family} {s} (h : R.prime_residue_bounds Z s) (eva_108 : α ≠ γ) {u : prime_measure_index_1}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (s γ i) ≤ Real.exp (s α i)) :
    R.prime_residue_bounds (finite_polynomial_system_estimate α γ u Z) s := by
  refine (filtered_model_exponential_bound h α (fun i x => u i * x γ) (fun i x y hxy => congrArg (u i * ·) (hxy γ eva_108.symm)) ⟨1, ?_⟩).1
  refine filtered_lift_smul (h.specialization_add_smul γ).rank_preserving_evaluation_bound u ?_
  filter_upwards [hu, FinitePrimeMeasures.eventually_index_pos] with i hi blo_104
  rw [le_div_iff₀ blo_104]
  linarith

variable (W : EquivariantCone R) (𝔭 : PadicComplexValuation) (s : σ → ℕ → ℝ) (a : σ × Fin R.n → ℝ≥0)

def weighted_witt_matrix_condition (α γ : σ) (u : prime_measure_index_1) : Prop := ∀ Z : σ → prime_residue_family, R.prime_residue_bounds Z s →
  R.prime_residue_bounds (finite_polynomial_system_estimate α γ u Z) s ∧ W.ν 𝔭 (W.K (finite_polynomial_system_estimate α γ u Z) a) = W.ν 𝔭 (W.K Z a)

variable {W 𝔭 s a}

theorem weighted_witt_matrix_condition.weighted_matrix_condition_mul (hαβ : α ≠ β) (h_arg_3275 : β ≠ γ) (hαγ : α ≠ γ) {u v : prime_measure_index_1} (hu : weighted_witt_matrix_condition W 𝔭 s a α β u)
    (hu' : weighted_witt_matrix_condition W 𝔭 s a α β (-u)) (wed_100 : weighted_witt_matrix_condition W 𝔭 s a β γ v) (hv' : weighted_witt_matrix_condition W 𝔭 s a β γ (-v)) :
    weighted_witt_matrix_condition W 𝔭 s a α γ (u * v) := fun Z h => by
  obtain ⟨c₁, e₁⟩ := wed_100 Z h
  obtain ⟨c₂, e₂⟩ := hu _ c₁
  obtain ⟨c₃, e₃⟩ := hv' _ c₂
  obtain ⟨c₄, e₄⟩ := hu' _ c₃
  rw [← shear_commutator hαβ h_arg_3275 hαγ]
  exact ⟨c₄, e₄.trans (e₃.trans (e₂.trans e₁))⟩

theorem siegel_step_weight_comparison {𝔖} (hs : ∀ δ, s δ ∈ 𝔖) (eva_108 : α ≠ γ) (hE : W.SiegelGeneratorStep 𝔭 𝔖 (s α) (s γ))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.encard_ge_of_short_vector i * Real.exp (s γ i) ≤ Real.exp (s α i))
    (ha : weight_vector_condition (fun j => a (α, j)) fun j => a (γ, j)) :
    weighted_witt_matrix_condition W 𝔭 s a α γ 𝔭.encard_ge_of_short_vector ∧ weighted_witt_matrix_condition W 𝔭 s a α γ (-𝔭.encard_ge_of_short_vector) := by
  have habs : ∀ i, |(𝔭.encard_ge_of_short_vector i : ℝ)| = 𝔭.encard_ge_of_short_vector i := fun i => abs_of_nonneg (by exact_mod_cast short_vector_count_nonneg 𝔭 i)
  have step : ∀ Z, R.prime_residue_bounds Z s → W.ν 𝔭 (W.K (finite_polynomial_system_estimate α γ 𝔭.encard_ge_of_short_vector Z) a) = W.ν 𝔭 (W.K Z a) :=
    fun Z h => hE Z s α γ a eva_108 h rfl rfl (fun δ _ _ => hs δ) ha
  refine ⟨fun Z h => ⟨prime_residue_bounds_update h eva_108 (by simpa only [habs] using hu), step Z h⟩, fun Z h => ?_⟩
  have h' : R.prime_residue_bounds (finite_polynomial_system_estimate α γ (-𝔭.encard_ge_of_short_vector) Z) s :=
    prime_residue_bounds_update h eva_108 (by simpa only [Pi.neg_apply, Int.cast_neg, abs_neg, habs] using hu)
  exact ⟨h', by rw [← step _ h', shear_cancel_neg eva_108]⟩

theorem weight_subsequence_estimate {𝔖 r z} (hl : W.admissible_sequence_family 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = wt R.n (r - k)) (k : ℕ) (hk : k < r) :
    weighted_witt_matrix_condition W 𝔭 s a (e 0) (e (k + 1)) (𝔭.encard_ge_of_short_vector ^ (k + 1)) ∧ weighted_witt_matrix_condition W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.encard_ge_of_short_vector ^ (k + 1)) := by
  have step : ∀ k < r, weighted_witt_matrix_condition W 𝔭 s a (e k) (e (k + 1)) 𝔭.encard_ge_of_short_vector ∧ weighted_witt_matrix_condition W 𝔭 s a (e k) (e (k + 1)) (-𝔭.encard_ge_of_short_vector) := by
    intro k hk
    refine siegel_step_weight_comparison hs (he _ _ k.lt_succ_self hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).1
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).2
    · rw [ha k hk.le, ha _ hk, show r - k = r - (k + 1) + 1 by omega]
      exact weight_vector_succ _ _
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
end valuation_tower_compatibility_4

theorem eventually_pow_mul_exp_le {W : EquivariantCone R} {𝔭 : PadicComplexValuation} {𝔖 r z} (hl : W.admissible_sequence_family 𝔭 𝔖 r z) (k : ℕ) (hk : k ≤ r) :
    ∀ᶠ i in (R.U : Filter ℕ), (𝔭.encard_ge_of_short_vector i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih (by omega), (hl.2 k hk).2, index_tendsto_at_top.eventually_ge_atTop 1] with i h₁ h₂ blo_104
    have h0 : (0 : ℝ) ≤ 𝔭.encard_ge_of_short_vector i := by exact_mod_cast short_vector_count_nonneg 𝔭 i
    have h₃ : 𝔭.encard_ge_of_short_vector i * Real.exp (z (k + 1) i) ≤ Real.exp (z k i) := by
      refine le_trans ?_ h₂
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) blo_104
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans h₁

end Ari_102.number_field_zeta_condition.FiniteMeasures
