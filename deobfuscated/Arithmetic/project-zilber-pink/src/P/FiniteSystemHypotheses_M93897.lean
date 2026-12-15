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
  rcases eq_or_ne δ α with rfl | h
  · simp [split]
  rcases eq_or_ne δ γ with rfl | h' <;> simp [split, *]

theorem sum_update_of_eq (eva_108 : α ≠ γ) (s m : σ → ℝ) (d : ℝ) (hs : s α = s γ) :
    ∑ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ =
      ∑ δ, m δ * s δ + d * (m α - m γ) := by
  have key : ∀ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ =
      m δ * s δ + d * ((if δ = α then m δ else 0) - if δ = γ then m δ else 0) := by
    intro δ
    rcases eq_or_ne δ α with rfl | h
    · simp [eva_108, hs]
      ring
    rcases eq_or_ne δ γ with rfl | h'
    · simp [h]
      ring
    · simp [h, h', mul_comm]
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem prime_residue_log_separation (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ) {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hd : 0 < R.hom_100 fun i => Real.log (u i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.max_valuation_eq_pow_mul_max_valuation fun i => z α i + Real.log (u i)) :
    R.WeightedSequenceRelations (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : FiniteSystemHypotheses α γ => Z δ) (z α) (z γ) (fun δ => z δ) u := by
  refine ⟨?_, h1.mono fun i hi => hi.1, (hu.and h1).mono fun i hi => ⟨hi.1, hi.2.2⟩, hd, int_109.2.1 γ, h2⟩
  convert int_109.comp (split eva_108).toEmbedding using 1 <;> funext s <;> rcases s with ⟨⟩ | ⟨⟩ | δ <;> rfl

theorem valuation_condition_squeeze {w w' y : ℕ → ℝ} (hw : R.max_valuation_eq_pow_mul_max_valuation w) (hw' : R.max_valuation_eq_pow_mul_max_valuation w')
    (h : ∀ᶠ i in (R.U : Filter ℕ), w' i ≤ y i ∧ y i ≤ w i) : R.max_valuation_eq_pow_mul_max_valuation y := by
  obtain ⟨c, nor_101, hc⟩ := hw.2
  refine ⟨?_, c, nor_101, ?_⟩
  · filter_upwards [hw'.1, h] with i h1 h2 using h1.trans h2.1
  · filter_upwards [hc, h] with i h1 h2 using h2.2.trans h1

theorem prime_residue_bounds_update (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ) {χ : prime_measure_index_1}
    (hχ : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(χ i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.prime_residue_bounds (Function.update Z α (Z α + χ • Z γ)) z := by
  refine (UltrafilterScale.filtered_model_exponential_bound int_109 α (fun i v => χ i * v γ)
    (fun i v v' wed_100 => by simp only [wed_100 γ (Set.mem_compl_singleton_iff.2 eva_108.symm)]) ⟨1, ?_⟩).1
  refine (int_109.specialization_add_smul γ).rank_preserving_evaluation_bound.mono' (Eventually.of_forall fun i => measureReal_nonneg) ?_
  filter_upwards [hχ, UltrafilterScale.index_tendsto_at_top.eventually_gt_atTop 0] with i hi blo_104
  refine measureReal_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Int.cast_mul, abs_mul, one_mul] at hω ⊢
  by_contra hle
  have h2 : |(χ i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i) / R.J i := by
    rw [le_div_iff₀ blo_104]
    linarith
  linarith [mul_le_mul_of_nonneg_left (not_lt.1 hle) (abs_nonneg (χ i : ℝ))]

end Ari_102.number_field_zeta_condition.FiniteAverages_3
