module

public import P.NonproportionalOfDistinctUnitResidues_M03675

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.UltrafilterValuationData
open Function (update update_of_ne)

variable {R : UltrafilterScale} {σ : Type} [Fintype σ] {m : ℕ}

def ext {n : ℕ} (m : ℕ) (a : σ × Fin n → ℝ≥0) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim (fun β => a (β, p.2)) 0 p.1

def nonempty_limit_model_reindex {n : ℕ} (σ : Type) (y : Fin 2 → Fin n → ℝ≥0) (l : Fin m) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim 0 (fun k => if k.1 = l then y k.2 p.2 else 0) p.1

variable (W : EquivariantCone R) {V : σ ⊕ Fin m × Fin 2 → prime_residue_family}

theorem invariant_kernel_ext (h : EquivariantCone.Inv_100 R V) (a : σ × Fin R.n → ℝ≥0) : W.K V (ext m a) = W.K (V ∘ Sum.inl) a :=
  W.restrict_weights_to_embedding V Function.Embedding.inl _ h.1 h.2 (by rintro ⟨β | k, j⟩ hp <;> simp_all [ext])

theorem pairing_coordinate_blocks (h : EquivariantCone.Inv_100 R V) (y : Fin 2 → Fin R.n → ℝ≥0) (l l' : Fin m) :
    matrix_family_bilinear_form (W.K V (nonempty_limit_model_reindex σ y l)) (W.K V (nonempty_limit_model_reindex σ y l')) = if l = l' then
      ∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.bilinear_form_eq_sum_min h, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single l (fun k _ hk => by simp [nonempty_limit_model_reindex, hk])
    (by simp)]
  by_cases e : l = l' <;> simp [nonempty_limit_model_reindex, e]

theorem invariant_cone_update [DecidableEq σ] {α : σ} {Z : prime_residue_family} (h : EquivariantCone.Inv_100 R V) (h' : EquivariantCone.Inv_100 R (update V (.inl α) Z))
    (y : Fin 2 → Fin R.n → ℝ≥0) (l : Fin m) : W.K (update V (.inl α) Z) (nonempty_limit_model_reindex σ y l) = W.K V (nonempty_limit_model_reindex σ y l) :=
  W.kernel_congr_on_support h' h _ (by
    rintro (β | k) ⟨j, hj⟩
    exacts [absurd rfl hj, update_of_ne Sum.inr_ne_inl _ _])

noncomputable def scale_weight_pair (R : UltrafilterScale) (w' : ℕ → ℝ) : Fin 2 → ℕ → ℝ :=
  ![fun i => w' i + 3 * Real.log (R.J i), fun i => w' i + Real.log (R.J i)]

theorem valuation_coordinate_condition_scale_weight_pair {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hw : R.max_valuation_eq_pow_mul_max_valuation w) (hw' : R.max_valuation_eq_pow_mul_max_valuation w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) (b : Fin 2) :
    R.max_valuation_eq_pow_mul_max_valuation (scale_weight_pair R w' b) := by
  refine valuation_condition_of_sandwich hw' hw ?_
  filter_upwards [h2, eventually_log_nonneg] with i h₁ h₂
  have h₃ := Real.log_natCast_nonneg (u i)
  fin_cases b <;> simp only [scale_weight_pair, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    constructor <;> linarith

omit [Fintype σ] in
theorem distinct_coordinate_log_bound {u : ℕ → ℕ} {z : σ → ℕ → ℝ} {α γ : σ} (eva_108 : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ z α i) (l : Fin m) :
    CommonModulusApproximation_1 R u (Sum.elim z fun k : Fin m × Fin 2 => scale_weight_pair R (z γ) k.2) (.inl α) (.inr (l, 0)) (.inr (l, 1))
      (.inl γ) where
  alpha_ne_prime := Sum.inl_ne_inr
  alpha_ne_q := Sum.inl_ne_inr
  indices_ne := Sum.inl_injective.ne eva_108
  exists_coordinate_slice_degree_lt_three := by simp
  q_ne_gamma := Sum.inr_ne_inl
  pair := by
    filter_upwards [h1, eventually_log_nonneg] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) = z γ i + Real.log (R.J i) + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ z γ i + Real.log (R.J i)
    constructor <;> linarith
  top := by
    filter_upwards [h2, eventually_log_nonneg] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) + Real.log (u i) + Real.log (R.J i) ≤ z α i
    linarith
  low := Eventually.of_forall fun _ => le_rfl

end Ari_102.number_field_zeta_condition.UltrafilterValuationData
