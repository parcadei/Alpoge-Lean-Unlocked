module

public import P.ValuationSequenceOfPositiveDepth_M53224
public import P.FiniteSystemHypotheses_M93897

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.FiniteAverages_3

open EquivariantCone

variable {R : UltrafilterScale} {a b c : ℕ → ℕ} (W : ValuedEquivariantCone R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z F : σ → prime_residue_family} {z f : σ → ℕ → ℝ} {α γ : σ}

omit [DecidableEq σ] in
theorem local_integral_value_eq (int_109 : Inv_100 R Z) (hF : Inv_100 R F) (w : σ × Fin R.n → ℝ≥0) : isi_100 (W.K F w) = isi_100 (W.K Z w) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricConeWithPairing.norm_sq_eq_step_sum, MetricConeWithPairing.norm_sq_eq_step_sum, W.toEquivariantCone.bilinear_form_eq_sum_min int_109, W.toEquivariantCone.bilinear_form_eq_sum_min hF]

omit [DecidableEq σ] in
theorem locus_weight_bound_of_residue_family (hn : 0 < R.n) (hF : ∀ δ, R.locus_weight_bound (F δ) (f δ)) (hi : R.prime_residue_family_condition F) {t : σ → ℝ}
    (ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.hom_100 (f δ)) (hu : R.PeriodIsogenyData F t) (w : σ × Fin R.n → ℝ≥0) (x : W.X) :
    ∑ δ, t δ * paired_integrals_eq_diagonal R.n W.κ (fun j => w (δ, j)) - (∑ δ, t δ) * √W.toEquivariantCone.determinant_product_equations_of_fintype * dist x (W.K F w) ≤ W.D x := by
  have pro_100 : Inv_100 R F := ⟨fun δ => ⟨_, hF δ⟩, hi⟩
  refine le_trans ?_ (W.period_isogeny_pairing_sum hn hF ht hu x)
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun δ _ => ?_
  have exists_eval_growth_lipschitz := MetricConeWithPairing.bilinear_form_sub_le (W.toEquivariantCone.ζ 1 (F δ)) (W.K F w) x
  rw [W.toEquivariantCone.zeta_size_eq_mul_sqrt (hF δ), NNReal.coe_one, one_mul, MetricConeWithPairing.matrix_family_pairing_comm, W.toEquivariantCone.bilinear_form_eq_paired_integrals pro_100,
    MetricConeWithPairing.matrix_family_pairing_comm, dist_comm] at exists_eval_growth_lipschitz
  rw [mul_assoc, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith) (ht δ).1

theorem weight_bound_of_log_separation {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) (hd : 0 < 𝔭.depth R) (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) {w : σ × Fin R.n → ℝ≥0}
    (hw : weight_vector_condition (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ residue_subspace_element, R.locus_weight_bound (𝔭.gram_form_eq_quadratic_of_sum (Z α) (Z γ)) residue_subspace_element)
    {s : W.X} (hs : W.K (Function.update Z α (𝔭.gram_form_eq_quadratic_of_sum (Z α) (Z γ))) w = s) (hn : isi_100 s = isi_100 (W.K Z w))
    {C : ℝ} (hC : 0 ≤ C) (low : ∀ x, W.D (W.K Z w) + 𝔭.depth R *
      (paired_integrals_eq_diagonal R.n W.κ (fun j => w (α, j)) - paired_integrals_eq_diagonal R.n W.κ fun j => w (γ, j)) - C * dist x s ≤ W.D x) :
    W.ν 𝔭 s = W.ν 𝔭 (W.K Z w) := by
  refine W.toEquivariantCone.valuation_eq_of_entry_bound h hn (le_of_mul_le_mul_left (le_of_forall_pos_le_add fun η hη => ?_) hd)
  set N := isi_100 (W.K Z w) with hN
  have lie_103 : 0 ≤ N := dist_nonneg
  have hM : 0 < 1 + C + 𝔭.depth R * N := by positivity
  obtain ⟨x, mab_100, local_exponent_sum_sub_correction⟩ := W.valuation_bound_of_log_gap Z z α γ w 𝔭 eva_108 int_109 hz h hw hL (η / (1 + C + 𝔭.depth R * N)) (by positivity)
  set ε := η / (1 + C + 𝔭.depth R * N) with hε
  have complex_coordinates : η = ε * (1 + C + 𝔭.depth R * N) := (div_mul_cancel₀ η hM.ne').symm
  rw [hs] at mab_100
  have exists_eval_growth_lipschitz := W.toEquivariantCone.modular_entry_sub_le_dist_mul h x s (W.ν 𝔭 (W.K Z w))
  rw [W.dist_origin 𝔭 _ h, ← hN] at exists_eval_growth_lipschitz
  have h_loc_17669 := mul_le_mul_of_nonneg_left (exists_eval_growth_lipschitz.trans (mul_le_mul_of_nonneg_right mab_100 lie_103)) hd.le
  linarith [low x, mul_le_mul_of_nonneg_left mab_100 hC]

theorem vanishing_bound_eq (hn : 0 < R.n) {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) (hd : 0 < 𝔭.depth R) (int_109 : R.prime_residue_bounds Z z)
    (eva_108 : α ≠ γ) (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i)
    (log_height_le_of_size_bound : R.hom_100 (z α) = R.hom_100 (z γ)) (hdt : 𝔭.depth R ≤ R.hom_100 (z γ)) {w : σ × Fin R.n → ℝ≥0}
    (hw : weight_vector_condition (fun j => w (α, j)) fun j => w (γ, j)) {residue_subspace_element : ℕ → ℝ} (hL : R.locus_weight_bound (𝔭.gram_form_eq_quadratic_of_sum (Z α) (Z γ)) residue_subspace_element)
    (h_mem_2075 : R.hom_100 residue_subspace_element = R.hom_100 (z γ) + 𝔭.depth R) {Y : prime_residue_family} {y : ℕ → ℝ} (hY : R.locus_weight_bound Y y) (hy : R.hom_100 y = R.hom_100 (z γ))
    (hF : F = Function.update (Function.update Z γ Y) α (𝔭.gram_form_eq_quadratic_of_sum (Z α) (Z γ))) (hi : R.prime_residue_family_condition F)
    (hu : R.PeriodIsogenyData F (Function.update (Function.update (fun δ => R.hom_100 (z δ)) γ (R.hom_100 (z γ) - 𝔭.depth R)) α
      (R.hom_100 (z γ) + 𝔭.depth R)))
    (hK : W.K (Function.update Z α (𝔭.gram_form_eq_quadratic_of_sum (Z α) (Z γ))) w = W.K F w) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.gram_form_eq_quadratic_of_sum (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  set t := Function.update (Function.update (fun δ => R.hom_100 (z δ)) γ (R.hom_100 (z γ) - 𝔭.depth R)) α
    (R.hom_100 (z γ) + 𝔭.depth R) with ht
  let f := Function.update (Function.update z γ y) α residue_subspace_element
  have data : ∀ δ, R.locus_weight_bound (F δ) (f δ) ∧ 0 ≤ t δ ∧ t δ ≤ R.hom_100 (f δ) := fun δ => by
    by_cases h₁ : δ = α
    · simp only [hF, ht, f, h₁, Function.update_self]
      exact ⟨hL, by linarith, h_mem_2075.ge⟩
    · by_cases h₂ : δ = γ
      · simp only [hF, ht, f, h₂, Function.update_of_ne eva_108.symm, Function.update_self]
        exact ⟨hY, by linarith, by linarith⟩
      · simp only [hF, ht, f, Function.update_of_ne h₁, Function.update_of_ne h₂]
        exact ⟨int_109.specialization_add_smul δ, (int_109.2.1 δ).homogeneous_vanishing_bound_nonneg.1, le_rfl⟩
  have pro_100 : Inv_100 R F := ⟨fun δ => ⟨_, (data δ).1⟩, hi⟩
  have hC : 0 ≤ (∑ δ, t δ) * √W.toEquivariantCone.determinant_product_equations_of_fintype :=
    mul_nonneg (Finset.sum_nonneg fun δ _ => (data δ).2.1) (Real.sqrt_nonneg _)
  rw [hK]
  refine weight_bound_of_log_separation W h hd int_109 eva_108 hz hw ⟨_, hL⟩ hK (local_integral_value_eq W (Inv_100.invariant_siegel_family_of_specialization int_109) pro_100 w) hC fun x => ?_
  have low := locus_weight_bound_of_residue_family W hn (fun δ => (data δ).1) hi (fun δ => (data δ).2) hu w x
  rwa [ht, sum_update_of_eq eva_108 (fun δ => R.hom_100 (z δ)) _ _ log_height_le_of_size_bound, ← W.weighted_residue_bound_1 hn int_109, ← ht] at low

end Ari_102.number_field_zeta_condition.FiniteAverages_3
