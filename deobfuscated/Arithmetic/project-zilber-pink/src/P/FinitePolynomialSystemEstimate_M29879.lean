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
  unfold UltrafilterScale.rooted_direction_relation at h ⊢
  refine h.mono' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hu] with i hi
  refine measureReal_mono fun ω hω => ?_
  simp only [Set.mem_setOf_eq, smul_residue_family_apply, Int.cast_mul, abs_mul] at hω ⊢
  nlinarith [abs_nonneg (u i : ℝ)]
def finite_polynomial_system_estimate [DecidableEq σ] (α γ : σ) (u : prime_measure_index_1) (Z : σ → prime_residue_family) : σ → prime_residue_family :=
  update Z α (Z α + u • Z γ)

section valuation_tower_compatibility_4
variable [DecidableEq σ] {α β γ : σ}

theorem shear_cancel_neg (eva_108 : α ≠ γ) (u : prime_measure_index_1) (Z : σ → prime_residue_family) :
    finite_polynomial_system_estimate α γ u (finite_polynomial_system_estimate α γ (-u) Z) = Z := by
  simp [finite_polynomial_system_estimate, eva_108.symm]
theorem shear_commutator (hαβ : α ≠ β) (h_arg_3275 : β ≠ γ) (hαγ : α ≠ γ) (u v : prime_measure_index_1)
    (Z : σ → prime_residue_family) :
    finite_polynomial_system_estimate α β (-u) (finite_polynomial_system_estimate β γ (-v) (finite_polynomial_system_estimate α β u (finite_polynomial_system_estimate β γ v Z))) = finite_polynomial_system_estimate α γ (u * v) Z := by
  funext δ i ω
  simp only [finite_polynomial_system_estimate, update_apply, hαβ, h_arg_3275, hαγ, hαβ.symm, h_arg_3275.symm, hαγ.symm, if_false]
  split_ifs <;> subst_vars <;> simp <;> ring
variable [Fintype σ]

theorem prime_residue_bounds_update {Z : σ → prime_residue_family} {s} (h : R.prime_residue_bounds Z s) (eva_108 : α ≠ γ) {u : prime_measure_index_1}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (s γ i) ≤ Real.exp (s α i)) :
    R.prime_residue_bounds (finite_polynomial_system_estimate α γ u Z) s := by
  refine (filtered_model_exponential_bound h α (fun i v => u i * v γ) (fun i x y e => by
    simp only [e γ eva_108.symm]) ⟨1, filtered_lift_smul (h.specialization_add_smul γ).rank_preserving_evaluation_bound u ?_⟩).1
  filter_upwards [hu, R.index_tendsto_at_top.eventually_gt_atTop 0] with i hi hj
  rw [one_mul, le_div_iff₀ hj]
  linarith
variable (W : EquivariantCone R) (𝔭 : PadicComplexValuation) (s : σ → ℕ → ℝ) (a : σ × Fin R.n → ℝ≥0)

def weighted_witt_matrix_condition (α γ : σ) (u : prime_measure_index_1) : Prop := ∀ Z : σ → prime_residue_family, R.prime_residue_bounds Z s →
  R.prime_residue_bounds (finite_polynomial_system_estimate α γ u Z) s ∧ W.ν 𝔭 (W.K (finite_polynomial_system_estimate α γ u Z) a) = W.ν 𝔭 (W.K Z a)

variable {W 𝔭 s a}

theorem weighted_witt_matrix_condition.weighted_matrix_condition_mul (hαβ : α ≠ β) (h_arg_3275 : β ≠ γ) (hαγ : α ≠ γ) {u v : prime_measure_index_1}
    (hu : weighted_witt_matrix_condition W 𝔭 s a α β u) (hu' : weighted_witt_matrix_condition W 𝔭 s a α β (-u)) (wed_100 : weighted_witt_matrix_condition W 𝔭 s a β γ v)
    (hv' : weighted_witt_matrix_condition W 𝔭 s a β γ (-v)) :
    weighted_witt_matrix_condition W 𝔭 s a α γ (u * v) := by
  intro Z int_109
  obtain ⟨h1, e1⟩ := wed_100 Z int_109
  obtain ⟨h2, e2⟩ := hu _ h1
  obtain ⟨h3, spe_100⟩ := hv' _ h2
  obtain ⟨h4, finite_prime_condition_of_max_valuation_diff⟩ := hu' _ h3
  rw [← shear_commutator hαβ h_arg_3275 hαγ u v Z]
  exact ⟨h4, finite_prime_condition_of_max_valuation_diff.trans (spe_100.trans (e2.trans e1))⟩
theorem siegel_step_weight_comparison {𝔖} (hs : ∀ δ, s δ ∈ 𝔖) (eva_108 : α ≠ γ) (hE : W.SiegelGeneratorStep 𝔭 𝔖 (s α) (s γ))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.encard_ge_of_short_vector i * Real.exp (s γ i) ≤ Real.exp (s α i))
    (ha : weight_vector_condition (fun j => a (α, j)) fun j => a (γ, j)) :
    weighted_witt_matrix_condition W 𝔭 s a α γ 𝔭.encard_ge_of_short_vector ∧ weighted_witt_matrix_condition W 𝔭 s a α γ (-𝔭.encard_ge_of_short_vector) := by
  have hc : ∀ {Z : σ → prime_residue_family}, R.prime_residue_bounds Z s → ∀ u : prime_measure_index_1, (u = 𝔭.encard_ge_of_short_vector ∨ u = -𝔭.encard_ge_of_short_vector) →
      R.prime_residue_bounds (finite_polynomial_system_estimate α γ u Z) s := fun int_109 u hu' => prime_residue_bounds_update int_109 eva_108 (by
    filter_upwards [hu] with i hi
    rcases hu' with rfl | rfl <;> simpa [abs_of_nonneg, short_vector_count_nonneg] using hi)
  have key : ∀ Z, R.prime_residue_bounds Z s → W.ν 𝔭 (W.K (finite_polynomial_system_estimate α γ 𝔭.encard_ge_of_short_vector Z) a) = W.ν 𝔭 (W.K Z a) :=
    fun Z int_109 => hE Z s α γ a eva_108 int_109 rfl rfl (fun δ _ _ => hs δ) ha
  refine ⟨fun Z int_109 => ⟨hc int_109 _ (.inl rfl), key Z int_109⟩, fun Z int_109 => ⟨hc int_109 _ (.inr rfl), ?_⟩⟩
  have := key _ (hc int_109 _ (.inr rfl))
  rwa [shear_cancel_neg eva_108, eq_comm] at this
theorem weight_subsequence_estimate {𝔖 r z} (hl : W.admissible_sequence_family 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = wt R.n (r - k)) (k : ℕ) (hk : k < r) :
    weighted_witt_matrix_condition W 𝔭 s a (e 0) (e (k + 1)) (𝔭.encard_ge_of_short_vector ^ (k + 1)) ∧
      weighted_witt_matrix_condition W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.encard_ge_of_short_vector ^ (k + 1)) := by
  have st : ∀ k < r, weighted_witt_matrix_condition W 𝔭 s a (e k) (e (k + 1)) 𝔭.encard_ge_of_short_vector ∧
      weighted_witt_matrix_condition W 𝔭 s a (e k) (e (k + 1)) (-𝔭.encard_ge_of_short_vector) := fun k hk => by
    refine siegel_step_weight_comparison hs (he _ _ (by omega) hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz (k + 1) hk]; exact ((hl.2 k hk).1)
    · rw [hz k hk.le, hz (k + 1) hk]; exact ((hl.2 k hk).2)
    · rw [ha k hk.le, ha (k + 1) hk, show r - k = r - (k + 1) + 1 by omega]
      exact weight_vector_succ _ _
  induction k with
  | zero => simpa using st 0 hk
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := st (k + 1) hk
    have d1 := he 0 (k + 1) (by omega) (by omega)
    have d2 := he (k + 1) (k + 2) (by omega) hk
    have d3 := he 0 (k + 2) (by omega) hk
    rw [pow_succ, ← neg_mul]
    exact ⟨h1.weighted_matrix_condition_mul d1 d2 d3 h2 h3 h4, h2.weighted_matrix_condition_mul d1 d2 d3 (by rwa [neg_neg]) h3 h4⟩
end valuation_tower_compatibility_4

theorem eventually_pow_mul_exp_le {W : EquivariantCone R} {𝔭 : PadicComplexValuation} {𝔖 r z} (hl : W.admissible_sequence_family 𝔭 𝔖 r z) (k : ℕ)
    (hk : k ≤ r) :
    ∀ᶠ i in (R.U : Filter ℕ), (𝔭.encard_ge_of_short_vector i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih (by omega), (hl.2 k hk).2, R.index_tendsto_at_top.eventually_ge_atTop 1]
      with i h1 h2 h3
    have hm : (0 : ℝ) ≤ 𝔭.encard_ge_of_short_vector i := by exact_mod_cast short_vector_count_nonneg 𝔭 i
    rw [pow_succ, mul_assoc]
    refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hm k)).trans h1
    nlinarith [mul_nonneg (sub_nonneg.2 h3) (mul_nonneg hm (Real.exp_pos (z (k + 1) i)).le)]
end Ari_102.number_field_zeta_condition.FiniteMeasures
