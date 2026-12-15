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
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricConeWithPairing.norm_sq_eq_step_sum, MetricConeWithPairing.norm_sq_eq_step_sum, W.toEquivariantCone.bilinear_form_eq_sum_min hF,
    W.toEquivariantCone.bilinear_form_eq_sum_min int_109]

omit [DecidableEq σ] in
theorem locus_weight_bound_of_residue_family (hn : 0 < R.n) (hF : ∀ δ, R.locus_weight_bound (F δ) (f δ)) (hi : R.prime_residue_family_condition F) {t : σ → ℝ}
    (ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.hom_100 (f δ)) (hu : R.PeriodIsogenyData F t) (w : σ × Fin R.n → ℝ≥0) (x : W.X) :
    ∑ δ, t δ * paired_integrals_eq_diagonal R.n W.κ (fun j => w (δ, j)) - (∑ δ, t δ) * √W.toEquivariantCone.determinant_product_equations_of_fintype * dist x (W.K F w) ≤ W.D x := by
  have extended_function_family : Inv_100 R F := ⟨fun δ => ⟨_, hF δ⟩, hi⟩
  have term : ∀ δ, t δ * paired_integrals_eq_diagonal R.n W.κ (fun j => w (δ, j)) -
      t δ * (√W.toEquivariantCone.determinant_product_equations_of_fintype * dist x (W.K F w)) ≤ t δ * matrix_family_bilinear_form x (W.toEquivariantCone.ζ 1 (F δ)) := by
    intro δ
    have hm := W.toEquivariantCone.bilinear_form_eq_paired_integrals extended_function_family w δ
    have hl := MetricConeWithPairing.bilinear_form_sub_le (W.toEquivariantCone.ζ 1 (F δ)) (W.K F w) x
    rw [W.toEquivariantCone.zeta_size_eq_mul_sqrt (hF δ) 1, NNReal.coe_one, one_mul, MetricConeWithPairing.matrix_family_pairing_comm _ (W.K F w), hm,
      MetricConeWithPairing.matrix_family_pairing_comm, dist_comm] at hl
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (ht δ).1
  have hsum := Finset.sum_le_sum fun δ (_ : δ ∈ Finset.univ) => term δ
  rw [Finset.sum_sub_distrib] at hsum
  have e : (∑ δ, t δ) * √W.toEquivariantCone.determinant_product_equations_of_fintype * dist x (W.K F w) =
      ∑ δ, t δ * (√W.toEquivariantCone.determinant_product_equations_of_fintype * dist x (W.K F w)) := by
    rw [mul_assoc, Finset.sum_mul]
  linarith [W.period_isogeny_pairing_sum hn hF ht hu x]

theorem weight_bound_of_log_separation {𝔭 : PadicComplexValuation} (h : 𝔭.AffineRelationSystem R) (hd : 0 < 𝔭.depth R) (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) {w : σ × Fin R.n → ℝ≥0}
    (hw : weight_vector_condition (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ residue_subspace_element, R.locus_weight_bound (𝔭.gram_form_eq_quadratic_of_sum (Z α) (Z γ)) residue_subspace_element)
    {s : W.X} (hs : W.K (Function.update Z α (𝔭.gram_form_eq_quadratic_of_sum (Z α) (Z γ))) w = s) (hn : isi_100 s = isi_100 (W.K Z w))
    {C : ℝ} (hC : 0 ≤ C) (low : ∀ x, W.D (W.K Z w) + 𝔭.depth R *
      (paired_integrals_eq_diagonal R.n W.κ (fun j => w (α, j)) - paired_integrals_eq_diagonal R.n W.κ fun j => w (γ, j)) - C * dist x s ≤ W.D x) :
    W.ν 𝔭 s = W.ν 𝔭 (W.K Z w) := by
  set N := isi_100 (W.K Z w) with hN
  have lie_103 : 0 ≤ N := dist_nonneg
  have h_lt_461 : dist (W.ν 𝔭 (W.K Z w)) (W.ν 𝔭 0) = N := W.dist_origin 𝔭 _ h
  have key : ∀ η > 0, 𝔭.depth R * N ^ 2 ≤ 𝔭.depth R * W.modular_matrix_entry 𝔭 s (W.ν 𝔭 (W.K Z w)) + η := by
    intro η hη
    have hpos : 0 < 1 + C + 𝔭.depth R * N := by positivity
    set ε := η / (1 + C + 𝔭.depth R * N) with hε
    have hε0 : 0 < ε := div_pos hη hpos
    obtain ⟨x, hx, exists_square_parameter_configuration⟩ := W.valuation_bound_of_log_gap Z z α γ w 𝔭 eva_108 int_109 hz h hw hL ε hε0
    rw [hs] at hx
    have hlip := W.abs_sub_le_mul_dist 𝔭 x s (W.ν 𝔭 (W.K Z w)) (W.ν 𝔭 0) h
    rw [W.busemann_basepoint_eq_zero 𝔭 x h, W.busemann_basepoint_eq_zero 𝔭 s h, h_lt_461] at hlip
    have hlo := low x
    have c1 : C * dist x s ≤ C * ε := mul_le_mul_of_nonneg_left hx hC
    have c2 : 𝔭.depth R * (dist x s * N) ≤ 𝔭.depth R * (ε * N) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx lie_103) hd.le
    have curve_point_vanishing_of_fiber_hypotheses : 𝔭.depth R * (W.modular_matrix_entry 𝔭 x (W.ν 𝔭 (W.K Z w)) - W.modular_matrix_entry 𝔭 s (W.ν 𝔭 (W.K Z w))) ≤
        𝔭.depth R * (dist x s * N) := mul_le_mul_of_nonneg_left (by linarith) hd.le
    have he : ε * (1 + C + 𝔭.depth R * N) = η := div_mul_cancel₀ _ hpos.ne'
    nlinarith
  have hb : N ^ 2 ≤ W.modular_matrix_entry 𝔭 s (W.ν 𝔭 (W.K Z w)) :=
    le_of_mul_le_mul_left (le_of_forall_pos_le_add key) hd
  have hsq := W.dist_sq_le 𝔭 s (W.ν 𝔭 (W.K Z w)) h
  rw [h_lt_461, hn] at hsq
  exact (dist_le_zero.mp (by nlinarith [dist_nonneg (x := W.ν 𝔭 (W.K Z w)) (y := W.ν 𝔭 s)])).symm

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
  set d := 𝔭.depth R
  set f := Function.update (Function.update z γ y) α residue_subspace_element with hf
  set t := Function.update (Function.update (fun δ => R.hom_100 (z δ)) γ (R.hom_100 (z γ) - d)) α (R.hom_100 (z γ) + d)
    with htd
  have hFs : ∀ δ, R.locus_weight_bound (F δ) (f δ) := by
    intro δ
    rw [hF, hf]
    by_cases ha : δ = α
    · subst ha
      simpa only [Function.update_self] using hL
    by_cases hg : δ = γ
    · subst hg
      simpa only [Function.update_of_ne ha, Function.update_self] using hY
    simpa only [Function.update_of_ne ha, Function.update_of_ne hg] using int_109.specialization_add_smul δ
  have ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.hom_100 (f δ) := by
    intro δ
    have h0 := (int_109.2.1 γ).homogeneous_vanishing_bound_nonneg.1
    by_cases ha : δ = α
    · subst ha
      simp only [htd, hf, Function.update_self, h_mem_2075]
      constructor <;> linarith
    by_cases hg : δ = γ
    · subst hg
      simp only [htd, hf, Function.update_of_ne ha, Function.update_self, hy]
      constructor <;> linarith
    simp only [htd, hf, Function.update_of_ne ha, Function.update_of_ne hg]
    exact ⟨(int_109.2.1 δ).homogeneous_vanishing_bound_nonneg.1, le_rfl⟩
  have extended_function_family : Inv_100 R F := ⟨fun δ => ⟨_, hFs δ⟩, hi⟩
  refine weight_bound_of_log_separation W h hd int_109 eva_108 hz hw ⟨residue_subspace_element, hL⟩ rfl ?_ (C := (∑ δ, t δ) * √W.toEquivariantCone.determinant_product_equations_of_fintype)
    (mul_nonneg (Finset.sum_nonneg fun δ _ => (ht δ).1) (Real.sqrt_nonneg _)) fun x => ?_
  · rw [hK]
    exact local_integral_value_eq W (Inv_100.invariant_siegel_family_of_specialization int_109) extended_function_family w
  · have h_loc_19040 := locus_weight_bound_of_residue_family W hn hFs hi ht hu w x
    have hsum := sum_update_of_eq eva_108 (fun δ => R.hom_100 (z δ))
      (fun δ => paired_integrals_eq_diagonal R.n W.κ (fun j => w (δ, j))) d log_height_le_of_size_bound
    rw [← htd] at hsum
    have h_le_3709 := W.weighted_residue_bound_1 hn int_109 w
    rw [hK]
    linarith

end Ari_102.number_field_zeta_condition.FiniteAverages_3
