module
public import P.SiegelUniformizationUnitShear_M54430
import P.SupportedFamilyWeightEstimate_M88768
import P.ExistsIntegralReindexing_M68406

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D)
  {n : ℕ} {T pair_indexed_matrix : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

namespace PrimeModulus_2

def option_equiv_marked_label {I : Type} [DecidableEq I] {i j : I} (hij : i ≠ j) :
    Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit) ≃ I where
  toFun
    | none => i
    | some (.inl x) => x.1
    | some (.inr _) => j
  invFun x := if h : x = i then none else if h' : x = j then some (.inr ()) else some (.inl ⟨x, h, h'⟩)
  left_inv := by
    rintro (_ | (⟨x, hx1, hx2⟩ | ⟨⟩))
    · simp
    · simp [hx1, hx2]
    · simp [Ne.symm hij]
  right_inv := by
    intro x
    by_cases h : x = i
    · subst h; simp
    · by_cases h' : x = j
      · subst h'; simp [h]
      · simp [h, h']

theorem siegel_uniformization_reindex {κ I Γ : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] [Fintype Γ] (f : κ ≃ I) {E : I → characteristic_locus → Γ}
    (hE : siegel_uniformization_1 fun ω α => E α ω) : siegel_uniformization_1 fun ω α => E (f α) ω := by
  let g : (I → Γ) ≃ (κ → Γ) :=
    { toFun := fun h α => h (f α)
      invFun := fun h k => h (f.symm k)
      left_inv := fun h => by funext k; simp
      right_inv := fun h => by funext α; simp }
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv hE g

theorem row_transvection_apply {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → characteristic_locus → ZMod m) (i j : σ) (c : ZMod m)
    (k : σ) (ω : characteristic_locus) :
    row_transvection E i j c k ω = Function.update (fun α => E α ω) i (E i ω + c * E j ω) k := by
  by_cases h : k = i
  · subst h; simp [row_transvection]
  · simp [row_transvection, Function.update_of_ne h]

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D)
  {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) {i j : I}

theorem residue_pair_measure_reindex (hij : i ≠ j) (hb : ∀ α, nonnegative_function_family_bound n (b α)) (E : I → characteristic_locus → ZMod (p ^ n))
    (hE : siegel_uniformization_1 fun ω α => E α ω) :
    residue_pair_measure_1 S n (fun α => b (option_equiv_marked_label hij α)) (fun α => E (option_equiv_marked_label hij α)) none (some (.inr ())) =
      residue_pair_measure_1 S n b E i j := by
  funext s
  unfold residue_pair_measure_1
  have hU : siegel_uniformization_1 fun ω k => row_transvection E i j (s : ZMod (p ^ n)) k ω := by
    have h := Ari_102.PrimeLocalAnalysis.PrimeResidueMeasures.siegel_uniformization_update hE hij 1 (s : ZMod (p ^ n))
    convert h using 2 with ω
    funext α
    rw [row_transvection_apply]
    by_cases h' : α = i
    · subst h'; simp
    · simp [Function.update_of_ne h']
  rw [← Cone.prime_weights_reindex S (option_equiv_marked_label hij) hb hU]
  congr 1
  funext ω α
  rw [row_transvection_apply, row_transvection_apply]
  rcases α with _ | (⟨x, hx1, hx2⟩ | ⟨⟩)
  · simp [option_equiv_marked_label]
  · simp [option_equiv_marked_label, hx1]
  · simp [option_equiv_marked_label, Ne.symm hij]

theorem marked_equiv_swap (hij : i ≠ j) (α : Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit)) :
    option_equiv_marked_label hij (Equiv.swap none (some (.inr ())) α) = Equiv.swap i j (option_equiv_marked_label hij α) := by
  rcases α with _ | (⟨x, hx1, hx2⟩ | ⟨⟩)
  · simp [option_equiv_marked_label]
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    exact (Equiv.swap_apply_of_ne_of_ne hx1 hx2).symm
  · simp [option_equiv_marked_label]

theorem profile_difference_bounds {pair_indexed_matrix : ℝ} {k : ℕ} (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (weight_difference_bound : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ pair_indexed_matrix ∧ 2 * μ / k ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ) :
    ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      (min 1 pair_indexed_matrix ≤ μ ∧ μ ≤ pair_indexed_matrix) ∧ 2 * μ / k ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ := by
  intro m μ h
  obtain ⟨h1, h2, h3⟩ := weight_difference_bound m μ h
  refine ⟨⟨?_, h1⟩, h2, h3⟩
  by_cases mul_vec_mem_kernel : b i m μ = 0
  · have hj0 : b j m μ ≠ 0 := by
      intro hj0
      apply h
      simp [mul_vec_mem_kernel, hj0]
    exact (min_le_left _ _).trans (hsupp j m μ hj0).1.le
  · exact (min_le_left _ _).trans (hsupp i m μ mul_vec_mem_kernel).1.le

end PrimeModulus_2

theorem support_lower_upper_bounds (hW : pri_102) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, nonnegative_function_family_bound n (b α)) (weight_le : ∀ α m μ, (b α m μ : ℝ) ≤ pair_indexed_matrix)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (h_loc_20540 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (weight_difference_bound : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ pair_indexed_matrix ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    (h_le_3142 : 0 < pair_indexed_matrix) (E : I → characteristic_locus → ZMod (p ^ n)) (hE : siegel_uniformization_1 fun ω α => E α ω) :
    let x := residue_pair_measure_1 S n b E i j
    (∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') ∧ (∀ s : ℤ, isi_100 (x s) ^ 2 = prime_power_weight_bound p n b) ∧
    (∀ r, (N.card : ℝ) ^ 2 * prime_power_weight_bound p n b - 2 * N.card * projective_profile_pairing p n (b i) (b j) ≤
      isi_100 (real_place_factor p N (projective_weighted_value x) r) ^ 2) ∧
    ∀ s : ℤ, dist (real_place_factor p N (projective_weighted_value x) ((s : ZMod p) : OnePoint (ZMod p))) ((N.card : ℝ≥0) • x s) ≤
      2 * pair_indexed_matrix * T := by
  have h_loc_11165 : (Fintype.card (Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit)) : ℝ) ≤ T := by
    rw [Fintype.card_congr (PrimeModulus_2.option_equiv_marked_label hij)]; exact hcard
  have h := support_interval S (σ₀ := {x : I // x ≠ i ∧ x ≠ j}) (σ₁ := Unit) (lo := min 1 pair_indexed_matrix) (hi := pair_indexed_matrix) ()
    (fun α => b (PrimeModulus_2.option_equiv_marked_label hij α)) N hW hT hn h_loc_11165 (fun α => hb _) (fun α => weight_le _) (fun α => hsupp _)
    hint h_loc_20540 hk (PrimeModulus_2.profile_difference_bounds b hsupp weight_difference_bound) (lt_min one_pos h_le_3142) (min_le_right _ _) le_rfl
    (fun α => E (PrimeModulus_2.option_equiv_marked_label hij α)) (PrimeModulus_2.siegel_uniformization_reindex _ hE)
  have hnorm : prime_power_weight_bound p n (fun α => b (PrimeModulus_2.option_equiv_marked_label hij α)) = prime_power_weight_bound p n b := by
    unfold prime_power_weight_bound
    exact Fintype.sum_equiv (PrimeModulus_2.option_equiv_marked_label hij) _ _ fun _ => rfl
  dsimp only at h ⊢
  rw [PrimeModulus_2.residue_pair_measure_reindex S b hij hb E hE, hnorm] at h
  exact h

theorem supported_transvection_estimate (hW : pri_102) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, nonnegative_function_family_bound n (b α)) (weight_le : ∀ α m μ, (b α m μ : ℝ) ≤ pair_indexed_matrix)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (h_loc_20540 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (weight_difference_bound : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ pair_indexed_matrix ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    (h_le_3142 : 0 < pair_indexed_matrix) (E : I → characteristic_locus → ZMod (p ^ n)) (hE : siegel_uniformization_1 fun ω α => E α ω) :
    dist (real_place_factor p N (projective_weighted_value (residue_pair_measure_1 S n b E i j)) OnePoint.infty)
      ((N.card : ℝ≥0) • Cone.homogeneous_mem_span_of_degree_gt S n b fun ω α => E (Equiv.swap i j α) ω) ≤ 2 * pair_indexed_matrix * T := by
  have h_loc_11165 : (Fintype.card (Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit)) : ℝ) ≤ T := by
    rw [Fintype.card_congr (PrimeModulus_2.option_equiv_marked_label hij)]; exact hcard
  have h := supported_family_weight_estimate S (σ₀ := {x : I // x ≠ i ∧ x ≠ j}) (σ₁ := Unit) (lo := min 1 pair_indexed_matrix) (hi := pair_indexed_matrix) ()
    (fun α => b (PrimeModulus_2.option_equiv_marked_label hij α)) N hW hT hn h_loc_11165 (fun α => hb _) (fun α => weight_le _) (fun α => hsupp _)
    hint h_loc_20540 hk (PrimeModulus_2.profile_difference_bounds b hsupp weight_difference_bound) (lt_min one_pos h_le_3142) (min_le_right _ _) le_rfl
    (fun α => E (PrimeModulus_2.option_equiv_marked_label hij α)) (PrimeModulus_2.siegel_uniformization_reindex _ hE)
  have hlo_119 : (Cone.homogeneous_mem_span_of_degree_gt S n (fun α => b (PrimeModulus_2.option_equiv_marked_label hij α)) fun ω α =>
      E (PrimeModulus_2.option_equiv_marked_label hij (Equiv.swap none (some (.inr ())) α)) ω) =
      Cone.homogeneous_mem_span_of_degree_gt S n b fun ω α => E (Equiv.swap i j α) ω := by
    rw [← Cone.prime_weights_reindex S (PrimeModulus_2.option_equiv_marked_label hij) hb
      (PrimeModulus_2.siegel_uniformization_reindex (Equiv.swap i j) hE)]
    congr 1
    funext ω α
    rw [PrimeModulus_2.marked_equiv_swap]
  rw [PrimeModulus_2.residue_pair_measure_reindex S b hij hb E hE, hlo_119] at h
  exact h

end com_125.Field
