module

public import P.WeightedSequenceRelations_M40987

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.FiniteAverages_3

variable {R : UltrafilterScale} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → prime_residue_family} {z : σ → ℕ → ℝ} {α γ : σ}

abbrev FiniteSystemHypotheses (α γ : σ) : Type := {δ // δ ≠ α ∧ δ ≠ γ}

def split (eva_108 : α ≠ γ) : Unit ⊕ Unit ⊕ FiniteSystemHypotheses α γ ≃ σ where
  toFun := Sum.elim (fun _ => α) (Sum.elim (fun _ => γ) Subtype.val)
  invFun δ := if h : δ = α then .inl () else if h' : δ = γ then .inr (.inl ()) else .inr (.inr ⟨δ, h, h'⟩)
  left_inv := by
    rintro (_ | _ | ⟨δ, h, h'⟩) <;> simp [*, eva_108.symm]
  right_inv δ := by
    by_cases h : δ = α
    · simp [h]
    · by_cases h' : δ = γ <;> simp [h, h', eva_108.symm]

omit [Fintype σ] in
theorem split_comp_symm_eq_update_update {β : Type} (eva_108 : α ≠ γ) (p q : β) (f : σ → β) :
    Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ : FiniteSystemHypotheses α γ => f δ) ∘ (split eva_108).symm.toEmbedding =
      Function.update (Function.update f γ q) α p := by
  funext δ
  obtain ⟨s, rfl⟩ := (split eva_108).surjective δ
  rw [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  rcases s with _ | _ | ⟨δ, h, h'⟩ <;> simp [split, *, eva_108.symm]

theorem sum_update_of_eq (eva_108 : α ≠ γ) (s m : σ → ℝ) (d : ℝ) (hs : s α = s γ) :
    ∑ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ =
      ∑ δ, m δ * s δ + d * (m α - m γ) := by
  have theta_addition_condition_of_plane_curve : ∀ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ =
      m δ * s δ + ((if δ = α then d * m α else 0) - if δ = γ then d * m γ else 0) := fun δ => by
    by_cases h : δ = α
    · simp only [h, Function.update_self, eva_108, hs, ite_true, ite_false]
      ring
    · by_cases h' : δ = γ
      · simp only [h', Function.update_of_ne eva_108.symm, Function.update_self, eva_108.symm, ite_true, ite_false]
        ring
      · simp only [Function.update_of_ne h, Function.update_of_ne h', h, h', ite_false]
        ring
  simp only [theta_addition_condition_of_plane_curve, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem prime_residue_log_separation (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ) {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hd : 0 < R.hom_100 fun i => Real.log (u i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.max_valuation_eq_pow_mul_max_valuation fun i => z α i + Real.log (u i)) :
    R.WeightedSequenceRelations (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : FiniteSystemHypotheses α γ => Z δ) (z α) (z γ) (fun δ => z δ) u := by
  refine ⟨?_, h1.mono fun _ h => h.1, hu.and (h1.mono fun _ h => h.2), hd, int_109.2.1 γ, h2⟩
  convert int_109.comp (split eva_108).toEmbedding using 1 <;> funext s <;> rcases s with _ | _ | _ <;> rfl

theorem valuation_condition_squeeze {w w' y : ℕ → ℝ} (hw : R.max_valuation_eq_pow_mul_max_valuation w) (hw' : R.max_valuation_eq_pow_mul_max_valuation w')
    (h : ∀ᶠ i in (R.U : Filter ℕ), w' i ≤ y i ∧ y i ≤ w i) : R.max_valuation_eq_pow_mul_max_valuation y := by
  obtain ⟨c, hc, hwc⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hw'.1, h] with i h₀ h₁ using h₀.trans h₁.1
  · filter_upwards [hwc, h] with i h₀ h₁ using h₁.2.trans h₀

theorem prime_residue_bounds_update (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ) {χ : prime_measure_index_1}
    (hχ : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(χ i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.prime_residue_bounds (Function.update Z α (Z α + χ • Z γ)) z := by
  refine (UltrafilterScale.filtered_model_exponential_bound int_109 α (fun i x => χ i * x γ) (fun i x y h => congrArg _ (h γ eva_108.symm)) ⟨1, ?_⟩).1
  refine UltrafilterScale.admissible_error_sequence.mono' (int_109.specialization_add_smul γ).rank_preserving_evaluation_bound (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hχ, FinitePrimeMeasures.eventually_index_pos] with i hi blo_104
  refine measureReal_mono fun ω hω => ?_
  by_contra small
  rw [Set.mem_ofPred_eq, not_lt] at small
  rw [Set.mem_ofPred_eq, one_mul, div_lt_iff₀ blo_104, Int.cast_mul, abs_mul] at hω
  have := mul_le_mul_of_nonneg_left small (mul_nonneg blo_104.le (abs_nonneg (χ i : ℝ)))
  linarith

end Ari_102.number_field_zeta_condition.FiniteAverages_3
