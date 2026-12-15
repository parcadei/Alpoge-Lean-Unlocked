module

public import P.ExistsSmallBilinearError_M01155
import P.ScaledFiltrationEquivariantLe_M27372

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition

namespace EquivariantCone
variable {R : UltrafilterScale} (W : EquivariantCone R) {σ : Type} [Fintype σ] {𝔭 : PadicComplexValuation}

theorem Top.compare_local_measure_profiles {W : EquivariantCone R} (h_prime_4 : 𝔭.AffineRelationSystem R) (hd : 𝔭.depth R = 1) {w Θ : W.X} (hw : W.Top 𝔭 w)
    (hD : W.D Θ = 0) (hi : 0 ≤ matrix_family_bilinear_form w Θ) (x : W.X) : W.modular_matrix_entry 𝔭 x (W.ν 𝔭 (w ⊞ Θ)) ≤ W.D x + matrix_family_bilinear_form x Θ := by
  set p := W.ν 𝔭 (w ⊞ Θ)
  have hcol : ∀ y y', (W.modular_matrix_entry 𝔭 y p - W.D y) + (W.modular_matrix_entry 𝔭 y' p - W.D y') ≤
      W.modular_matrix_entry 𝔭 (y ⊞ y') p - W.D (y ⊞ y') := by
    intro y y'
    have := W.col (fun _ : Unit => 𝔭) (fun _ => p) y y' (fun _ => h_prime_4)
      (fun a b hab => (hab (Subsingleton.elim a b)).elim)
    simp only [Finset.univ_unique, Finset.sum_singleton, hd, one_mul] at this
    linarith
  have analytic_polynomial_condition_of_special_linear : ∀ q, W.modular_matrix_entry 𝔭 0 q = 0 := fun q => by
    simpa [MetricConeWithPairing.zero_smul'] using W.bound_smul 𝔭 0 x q h_prime_4
  have height_linear_forms_le : ∀ y, W.modular_matrix_entry 𝔭 y p - W.D y ≤ isi_100 y * isi_100 Θ := by
    intro y
    have hl := W.abs_sub_le_mul_dist 𝔭 y 0 p (W.ν 𝔭 w) h_prime_4
    rw [analytic_polynomial_condition_of_special_linear, analytic_polynomial_condition_of_special_linear, sub_zero, sub_zero] at hl
    have hlo_148 : dist p (W.ν 𝔭 w) ≤ isi_100 Θ :=
      (W.dist_map_le_1 𝔭 _ _ h_prime_4).trans (by rw [dist_comm]; exact MetricConeWithPairing.dist_add_le_norm w Θ)
    have := hw y
    nlinarith [mul_le_mul_of_nonneg_left hlo_148 (dist_nonneg : 0 ≤ dist y 0)]
  have hΘ : isi_100 Θ ^ 2 ≤ W.modular_matrix_entry 𝔭 Θ p - W.D Θ := by
    rw [hD, sub_zero, MetricConeWithPairing.norm_sq_eq_step_sum]
    refine le_trans ?_ (W.pairing_le_busemann 𝔭 Θ _ h_prime_4)
    have := MetricConeWithPairing.pairing_box_superadditive Θ w Θ
    rw [MetricConeWithPairing.matrix_family_pairing_comm Θ w] at this
    linarith
  refine PrimeWeightedMeasure.le_of_approximation (isi_100 x ^ 2 / 2) fun ς h_arg_11528 _ => ?_
  have h1 := hcol Θ (ς • x)
  simp only [W.bound_smul 𝔭 ς x p h_prime_4, W.density_shift_smul] at h1
  have h2 := height_linear_forms_le (Θ ⊞ ς • x)
  have hn2 : isi_100 (Θ ⊞ ς • x) ^ 2 = isi_100 Θ ^ 2 + ς ^ 2 * isi_100 x ^ 2 + 2 * ς * matrix_family_bilinear_form x Θ := by
    simp only [MetricConeWithPairing.norm_sq_eq_step_sum, MetricConeWithPairing.pairing_box_self, MetricConeWithPairing.bilinear_form_smul_invariant, MetricConeWithPairing.bilinear_form_smul_right,
      MetricConeWithPairing.matrix_family_pairing_comm Θ x]
    ring
  have h_loc_20344 : isi_100 (Θ ⊞ ς • x) * isi_100 Θ ≤ (isi_100 (Θ ⊞ ς • x) ^ 2 + isi_100 Θ ^ 2) / 2 := by
    nlinarith [sq_nonneg (isi_100 (Θ ⊞ ς • x) - isi_100 Θ)]
  have hm : (ς : ℝ) * (W.modular_matrix_entry 𝔭 x p - W.D x) ≤ ς * (matrix_family_bilinear_form x Θ + ς * (isi_100 x ^ 2 / 2)) := by nlinarith
  have := le_of_mul_le_mul_left hm (NNReal.coe_pos.2 h_arg_11528)
  linarith

private theorem valuation_difference_formula (h_prime_4 : 𝔭.AffineRelationSystem R) {Z : σ → prime_residue_family} (h : Inv_100 R Z)
    (hc : W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K Z))) (a b)
    {s t : ℝ≥0} (hst : s ≤ t) :
    dist (W.ν 𝔭 (W.K Z (a + s • b))) (W.ν 𝔭 (W.K Z (a + t • b))) = (t - s) * isi_100 (W.K Z b) := by
  have ht : a + t • b = (a + s • b) + (t - s) • b := by
    rw [add_assoc, ← add_smul, add_tsub_cancel_of_le hst]
  have hx := W.kernel_add_eq_convolution h (a + s • b) ((t - s) • b)
  rw [W.kernel_smul h, ← ht] at hx
  have hm : ∀ c, W.K Z c ∈ Set.range (W.K Z) := fun c => ⟨c, rfl⟩
  refine le_antisymm ?_ ?_
  · refine (W.dist_map_le_1 𝔭 _ _ h_prime_4).trans ?_
    rw [hx, ← NNReal.coe_sub hst, ← MetricConeWithPairing.gauss_valuation_smul]
    exact MetricConeWithPairing.dist_add_le_norm _ _
  ·
    have analytic_polynomial_condition_of_special_linear : ∀ p, W.modular_matrix_entry 𝔭 0 p = 0 := fun p => by
      simpa [MetricConeWithPairing.zero_smul'] using W.bound_smul 𝔭 0 (W.K Z b) p h_prime_4
    have hl := W.abs_sub_le_mul_dist 𝔭 (W.K Z b) 0 (W.ν 𝔭 (W.K Z (a + t • b))) (W.ν 𝔭 (W.K Z (a + s • b))) h_prime_4
    have c1 := hc _ (hm (a + t • b)) _ (hm b)
    have c2 := hc _ (hm (a + s • b)) _ (hm b)
    simp only [EquivariantCone.smooth_transition_chain_rule, sub_eq_zero] at c1 c2
    rw [analytic_polynomial_condition_of_special_linear, analytic_polynomial_condition_of_special_linear, c1, c2, sub_zero, sub_zero] at hl
    have hip : matrix_family_bilinear_form (W.K Z (a + t • b)) (W.K Z b) - matrix_family_bilinear_form (W.K Z (a + s • b)) (W.K Z b) =
        (t - s) * isi_100 (W.K Z b) ^ 2 := by
      rw [MetricConeWithPairing.norm_sq_eq_step_sum, ht]
      simp only [W.bilinear_form_eq_sum_min h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul,
        NNReal.coe_sub hst, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => ?_
      ring
    have hd : dist (W.K Z b) 0 = isi_100 (W.K Z b) := rfl
    rw [hip, hd, dist_comm (W.ν 𝔭 _)] at hl
    rcases (dist_nonneg : 0 ≤ dist (W.K Z b) 0).eq_or_lt with h0 | h0
    · rw [hd] at h0; rw [← h0, mul_zero]; exact dist_nonneg
    · rw [sq, ← mul_assoc] at hl
      exact le_of_mul_le_mul_right (by linarith) h0

theorem kernel_invariant_orthogonality (h_prime_4 : 𝔭.AffineRelationSystem R) {Z : σ → prime_residue_family} (h : Inv_100 R Z)
    (hc : W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K Z))) (a b) :
    W.InvariantOrthogonalityConditions 𝔭 (W.K Z a) (W.K Z b) := by
  intro x
  let γ : ℝ≥0 → W.B 𝔭 := fun u => W.ν 𝔭 (W.K Z (a + u • b))
  have h0 : γ 0 = W.ν 𝔭 (W.K Z a) := by simp [γ]
  have h1 : γ 1 = W.ν 𝔭 (W.K Z a ⊞ W.K Z b) := by simp [γ, W.kernel_add_eq_convolution h]
  have hei_109 : ∀ T : ℝ≥0, matrix_family_bilinear_form x (W.K Z a) + T * matrix_family_bilinear_form x (W.K Z b) ≤ W.modular_matrix_entry 𝔭 x (γ T) := fun T => by
    refine le_trans ?_ (W.pairing_le_busemann 𝔭 x _ h_prime_4)
    rw [W.kernel_add_eq_convolution h, W.kernel_smul h, ← MetricConeWithPairing.bilinear_form_smul_right]
    exact MetricConeWithPairing.pairing_box_superadditive _ _ _
  have key : W.modular_matrix_entry 𝔭 x (γ 0) + matrix_family_bilinear_form x (W.K Z b) ≤ W.modular_matrix_entry 𝔭 x (γ 1) := by
    refine PrimeWeightedMeasure.le_of_approximation (W.modular_matrix_entry 𝔭 x (γ 0) - matrix_family_bilinear_form x (W.K Z a)) fun ε hε congruent_one_pow => ?_
    have he : (ε : ℝ) * ((ε⁻¹ : ℝ≥0) : ℝ) = 1 := by
      rw [NNReal.coe_inv]; exact mul_inv_cancel₀ (NNReal.coe_ne_zero.2 hε.ne')
    have pol_110 : (1 : ℝ≥0) ≤ ε⁻¹ := (one_le_inv₀ hε).2 congruent_one_pow
    have h_mem_957 : (ε : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨NNReal.coe_nonneg _, by exact_mod_cast congruent_one_pow⟩
    have hg : γ 1 = Had_100.exists_iterate_stable_prime_subset (γ 0) (γ ε⁻¹) ε := by
      refine Had_100.eq_segment_point_of_dist_le h_mem_957 ?_ ?_
      · show dist (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + (1 : ℝ≥0) • b))) ≤
          ε * dist (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b)))
        rw [W.valuation_difference_formula h_prime_4 h hc a b zero_le_one,
          W.valuation_difference_formula h_prime_4 h hc a b (zero_le : (0 : ℝ≥0) ≤ ε⁻¹)]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, one_mul]
        rw [← mul_assoc, he, one_mul]
      · show dist (W.ν 𝔭 (W.K Z (a + (1 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) ≤
          (1 - ε) * dist (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b)))
        rw [W.valuation_difference_formula h_prime_4 h hc a b pol_110, W.valuation_difference_formula h_prime_4 h hc a b (zero_le : (0 : ℝ≥0) ≤ ε⁻¹)]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero]
        exact le_of_eq (by linear_combination (isi_100 (W.K Z b)) * he)
    have h_le_1258 := W.busemann_function_condition 𝔭 x h_prime_4 (γ 0) (γ ε⁻¹) ε h_mem_957
    rw [← hg] at h_le_1258
    have hm := mul_le_mul_of_nonneg_left (hei_109 ε⁻¹) (NNReal.coe_nonneg ε)
    rw [mul_add, ← mul_assoc, he, one_mul] at hm
    have ha := W.pairing_le_busemann 𝔭 x (W.K Z a) h_prime_4
    linarith
  rwa [h0, h1] at key

end EquivariantCone

namespace ValuedEquivariantCone
variable {R : UltrafilterScale} {a b c : ℕ → ℕ} (W : ValuedEquivariantCone R a b c) {σ : Type} [Fintype σ] {𝔭 : PadicComplexValuation}

theorem degree_kernel_eq_of_support (hn : 0 < R.n) {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, (t α : ℝ) = R.hom_100 (z α)) {w : σ × Fin R.n → ℝ≥0}
    (hw : ∀ α j, o α < j → w (α, j) = 0 ∨ t α = 0) :
    W.D (W.K Z w) = matrix_family_bilinear_form (W.K Z w) (W.K Z (indexed_coordinate_pair_weight o t)) := by
  rw [W.weighted_residue_bound_1 hn h, W.toEquivariantCone.bilinear_form_eq_sum_min (EquivariantCone.Inv_100.invariant_siegel_family_of_specialization h)]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [paired_integrals_eq_diagonal, indexed_coordinate_pair_weight, exists_character_of_lie_compatibility, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (o α) (fun j' _ hj' => by simp [hj']) (by simp), ← ht α]
  simp only [↓reduceIte]
  rcases le_or_gt (j : ℕ) (o α) with hj | hj
  · rw [min_eq_left hj]; ring
  · rcases hw α j (Fin.lt_def.2 hj) with h0 | h0 <;> simp [h0]

theorem coordinate_weight_top (hn : 0 < R.n) (h_prime_4 : 𝔭.AffineRelationSystem R) (hd : 𝔭.depth R = 1) {Z : σ → prime_residue_family} {z}
    (h : R.prime_residue_bounds Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ (t α : ℝ) = R.hom_100 (z α)) :
    W.toEquivariantCone.Top 𝔭 (W.K Z (indexed_coordinate_pair_weight o t)) := by
  intro x
  set w := W.K Z (indexed_coordinate_pair_weight o t)
  have h_le_1648 : W.D w = matrix_family_bilinear_form w w := W.degree_kernel_eq_of_support hn h o (fun α => (ht α).2) (w := indexed_coordinate_pair_weight o t)
    fun α j hj => Or.inl (by simp [indexed_coordinate_pair_weight, exists_character_of_lie_compatibility, ne_of_gt hj])
  have h_loc_20176 : ∀ ς : ℝ≥0, W.D w + W.D (ς • x) - W.D (w ⊞ ς • x) ≤ ς * (W.D x - matrix_family_bilinear_form x w) := by
    intro ς
    have hl := W.bilinear_form_le_diagonal h o (fun α => ⟨(ht α).1, (ht α).2.le⟩) (w ⊞ ς • x)
    have hb := MetricConeWithPairing.pairing_box_superadditive w w (ς • x)
    rw [MetricConeWithPairing.bilinear_form_smul_right, MetricConeWithPairing.matrix_family_pairing_comm w x, MetricConeWithPairing.matrix_family_pairing_comm w (w ⊞ ς • x)] at hb
    rw [W.density_shift_smul, h_le_1648]
    linarith
  have hcd := W.toEquivariantCone.directional_defect_bound (fun _ : Unit => 𝔭) (fun _ => h_prime_4)
    (fun a b hab => (hab (Subsingleton.elim a b)).elim) w x _ (Filter.Eventually.of_forall h_loc_20176)
    fun _ => 1
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul, hd, one_mul, EquivariantCone.smooth_transition_chain_rule] at hcd
  rw [MetricConeWithPairing.matrix_family_pairing_comm w x] at hcd
  linarith

private theorem locality_of_admissible_error (hn : 0 < R.n) (h_prime_4 : 𝔭.AffineRelationSystem R) (hd : 0 < 𝔭.depth R) (o : Fin R.n)
    {Z Y : prime_residue_family} {z}
    (int_109 : R.locus_weight_bound Z z) {ρ : ℕ} (hρ : (ρ + 1) * 𝔭.depth R < R.hom_100 z) (hY : ∀ i, Loc (Y i))
    (hi : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z i ω, Y i ω)) ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map (Y i))))
    (hb : R.projective_point_field_condition Y) :
    dist (W.ν 𝔭 (W.toEquivariantCone.residue_family_point o ρ Z)) (W.ν 𝔭 (W.toEquivariantCone.residue_family_point o ρ (Z + (𝔭.encard_ge_of_short_vector ^ ρ) • Y))) ≤
      4 * (o : ℕ) * √W.toEquivariantCone.determinant_product_equations_of_fintype := by
  have hz : R.max_valuation_eq_pow_mul_max_valuation z := int_109.2.1 ()
  have hb' : R.rooted_direction_relation Y fun i => Real.exp (PrimeWeightedMeasure.scaled_filtration_equivariant_le R 𝔭 z ρ i) / R.J i :=
    PrimeWeightedMeasure.filtered_lift_exp_div hb (PrimeWeightedMeasure.depth_adjusted_limit h_prime_4 hz ρ) (by nlinarith)
  have hZ' : R.locus_weight_bound Z (PrimeWeightedMeasure.scaled_filtration_equivariant_le R 𝔭 z 0) := by rwa [PrimeWeightedMeasure.scaled_filtration_zero]
  exact W.toEquivariantCone.admissible_valuation_error_sequence (o := o) h_prime_4 (W.valuation_sequence_of_positive_depth hn h_prime_4 hd)
    (PrimeWeightedMeasure.truncated_geometric_transform W hn h_prime_4 hd hz hρ) hZ' hY hi hb'

private theorem locus_weight_addition_bound (hn : 0 < R.n) {u : ℕ → ℕ} (hu : (PadicComplexValuation.inf u).AffineRelationSystem R) {r : ℝ≥0}
    (hd : r * (PadicComplexValuation.inf u).depth R = 1) (o : Fin R.n) {Z Y : prime_residue_family} {z} (int_109 : R.locus_weight_bound Z z)
    (hZ' : R.locus_weight_bound (Z + Y) z) {t : ℝ≥0} (h_loc_7232 : t ≤ R.hom_100 z) (exists_log_height_bound_of_monic : 2 ≤ r * t) (hY : ∀ i, Loc (Y i))
    (hi : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z i ω, Y i ω)) ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map (Y i))))
    (hb : R.projective_point_field_condition Y) :
    dist (W.ν (.inf u) (r • W.toEquivariantCone.residue_family_point o t (Z + Y))) (W.ν (.inf u) (r • W.toEquivariantCone.residue_family_point o t Z)) ≤
      (4 * (o : ℕ) + 6) * √W.toEquivariantCone.determinant_product_equations_of_fintype := by
  have has_matrix_derivative_at_ratio : 0 < (PadicComplexValuation.inf u).depth R := by
    by_contra hc
    nlinarith [NNReal.coe_nonneg r]
  have par_101 : 2 ≤ ⌊r * t⌋₊ := Nat.le_floor (by exact_mod_cast exists_log_height_bound_of_monic)
  set ρ := ⌊r * t⌋₊ - 2 with hρ
  have h_le_5234 : (ρ : ℝ) + 2 = ⌊r * t⌋₊ := by rw [hρ, Nat.cast_sub par_101]; push_cast; ring
  have hle : ((⌊r * t⌋₊ : ℝ≥0) : ℝ) ≤ r * t := by
    exact_mod_cast Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ r * t)
  have hlt : (r * t : ℝ) < ⌊r * t⌋₊ + 1 := by exact_mod_cast Nat.lt_floor_add_one (r * t)
  push_cast at hle
  have h_le_8100 : ∀ X, R.locus_weight_bound X z → dist (W.ν (.inf u) (r • W.toEquivariantCone.residue_family_point o t X))
      (W.ν (.inf u) (W.toEquivariantCone.residue_family_point o ρ X)) ≤ 3 * √W.toEquivariantCone.determinant_product_equations_of_fintype := by
    intro X hX
    have e1 := W.toEquivariantCone.residue_point_mul (o := o) hX (r * t) 1
    have e2 := W.toEquivariantCone.residue_point_mul (o := o) hX ρ 1
    rw [mul_one] at e1 e2
    refine (W.dist_map_le_1 _ _ _ hu).trans ?_
    rw [← W.toEquivariantCone.residue_point_mul hX r t, e1, e2, MetricConeWithPairing.dist_nnreal_smul]
    have hn1 := W.toEquivariantCone.residue_point_norm_le (o := o) hX 1
    rw [NNReal.coe_one, one_mul] at hn1
    have habs : |((r * t : ℝ≥0) : ℝ) - ((ρ : ℝ≥0) : ℝ)| ≤ 3 := by
      rw [abs_le]; push_cast; constructor <;> linarith
    exact mul_le_mul habs hn1 (dist_nonneg) (by norm_num)
  have hmid := W.locality_of_admissible_error hn hu has_matrix_derivative_at_ratio o int_109 (ρ := ρ) ?_ hY hi hb
  · simp only [PadicComplexValuation.encard_ge_of_short_vector, one_pow, one_smul] at hmid
    calc _ ≤ dist (W.ν (.inf u) (r • W.toEquivariantCone.residue_family_point o t (Z + Y)))
            (W.ν (.inf u) (W.toEquivariantCone.residue_family_point o ρ (Z + Y)))
          + dist (W.ν (.inf u) (W.toEquivariantCone.residue_family_point o ρ (Z + Y))) (W.ν (.inf u) (W.toEquivariantCone.residue_family_point o ρ Z))
          + dist (W.ν (.inf u) (W.toEquivariantCone.residue_family_point o ρ Z)) (W.ν (.inf u) (r • W.toEquivariantCone.residue_family_point o t Z)) :=
          dist_triangle4 _ _ _ _
      _ ≤ 3 * √W.toEquivariantCone.determinant_product_equations_of_fintype + 4 * (o : ℕ) * √W.toEquivariantCone.determinant_product_equations_of_fintype + 3 * √W.toEquivariantCone.determinant_product_equations_of_fintype := by
          refine add_le_add (add_le_add (h_le_8100 _ hZ') ?_) ?_
          · rw [dist_comm]; exact hmid
          · rw [dist_comm]; exact h_le_8100 _ int_109
      _ = _ := by ring
  · have e : (r : ℝ) * t * (PadicComplexValuation.inf u).depth R = t := by rw [mul_right_comm, hd, one_mul]
    have := mul_le_mul_of_nonneg_right (show (ρ : ℝ) + 1      ≤ r * t - 1 by linarith) has_matrix_derivative_at_ratio.le
    nlinarith

theorem residue_estimate_of_depth_one (hn : 0 < R.n) (hs : W.toEquivariantCone.RationalUltrascale) {u : ℕ → ℕ} (hu : (PadicComplexValuation.inf u).AffineRelationSystem R)
    (hd : (PadicComplexValuation.inf u).depth R = 1) (o : Fin R.n) {Z Y : prime_residue_family} {z} (int_109 : R.locus_weight_bound Z z)
    {t : ℝ≥0} (ht : 0 < t)
    (h_loc_7232 : t ≤ R.hom_100 z) (hY : ∀ i, Loc (Y i))
    (hi : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z i ω, Y i ω)) ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map (Y i))))
    (hb : R.projective_point_field_condition Y) :
    W.ν (.inf u) (W.toEquivariantCone.residue_family_point o t (Z + Y)) = W.ν (.inf u) (W.toEquivariantCone.residue_family_point o t Z) := by
  have hZ' : R.locus_weight_bound (Z + Y) z :=
    PrimeWeightedMeasure.product_realization_bound_1 int_109 (lt_of_lt_of_le (NNReal.coe_pos.2 ht) h_loc_7232) hY hi hb
  set A := W.toEquivariantCone.residue_family_point o t (Z + Y)
  set B := W.toEquivariantCone.residue_family_point o t Z
  have hAB : isi_100 A ^ 2 = isi_100 B ^ 2 := by
    rw [W.toEquivariantCone.residue_point_norm_sq hZ' t, W.toEquivariantCone.residue_point_norm_sq int_109 t]
  have analytic_polynomial_condition_of_special_linear : ∀ 𝔮 p, 𝔮.AffineRelationSystem R → W.modular_matrix_entry 𝔮 0 p = 0 := fun 𝔮 p h_loc_21654 => by
    simpa [MetricConeWithPairing.zero_smul'] using W.bound_smul 𝔮 0 B p h_loc_21654
  have key : dist (W.ν (.inf u) A) (W.ν (.inf u) B) ^ 2 ≤ 0 := by
    refine PrimeWeightedMeasure.le_of_approximation (isi_100 B * ((4 * (o : ℕ) + 6) * √W.toEquivariantCone.determinant_product_equations_of_fintype) * t)
      fun ε hε congruent_one_pow => ?_
    have h_loc_7013 : 0 < t * ε := mul_pos ht hε
    set r : ℝ≥0 := 2 / (t * ε) with hr
    have hr0 : 0 < r := div_pos two_pos h_loc_7013
    have h_loc_5812 : (r : ℝ) * (t * ε) = 2 := by
      rw [hr, NNReal.coe_div]; push_cast; field_simp
    obtain ⟨v, wed_100, h_loc_15804⟩ := PrimeWeightedMeasure.derivative_power_expansion (R := R) (s := 1 / (r : ℝ)) (by positivity)
    have hrd : (r : ℝ) * (PadicComplexValuation.inf v).depth R = 1 := by rw [h_loc_15804]; field_simp
    have exists_log_height_bound_of_monic : 2 ≤ r * t := by
      have : (2 : ℝ) ≤ r * t := by nlinarith [NNReal.coe_nonneg t, NNReal.coe_nonneg ε]
      exact_mod_cast this
    have aev_102 := W.locus_weight_addition_bound hn wed_100 hrd o int_109 hZ' h_loc_7232 exists_log_height_bound_of_monic hY hi hb
    have hS : ∀ x w, W.modular_matrix_entry (.inf u) x (W.ν (.inf u) w) =
        (1 / (r : ℝ)) * W.modular_matrix_entry (.inf v) x (W.ν (.inf v) (r • w)) := by
      intro x w
      have := hs u v 1 r x w hu wed_100 (by rw [hd, h_loc_15804, NNReal.coe_one]; field_simp)
      rwa [hd, one_mul, one_smul, h_loc_15804] at this
    have hlip := W.abs_sub_le_mul_dist (.inf v) B 0 (W.ν (.inf v) (r • B)) (W.ν (.inf v) (r • A)) wed_100
    rw [analytic_polynomial_condition_of_special_linear _ _ wed_100, analytic_polynomial_condition_of_special_linear _ _ wed_100, sub_zero, sub_zero, dist_comm (W.ν _ (r • B))] at hlip
    have hq : (1 / (r : ℝ)) * (W.modular_matrix_entry (.inf v) B (W.ν (.inf v) (r • B)) -
        W.modular_matrix_entry (.inf v) B (W.ν (.inf v) (r • A))) ≤
        (1 / (r : ℝ)) * (isi_100 B * ((4 * (o : ℕ) + 6) * √W.toEquivariantCone.determinant_product_equations_of_fintype)) :=
      mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left aev_102 dist_nonneg))
        (by positivity)
    have hsq := W.dist_sq_le (.inf u) B (W.ν (.inf u) A) hu
    rw [W.dist_origin _ _ hu, hS B A] at hsq
    have h_loc_20404 := W.pairing_le_busemann (.inf u) B B hu
    rw [hS B B, ← MetricConeWithPairing.norm_sq_eq_step_sum] at h_loc_20404
    have h_loc_7370 : 2 * (1 / (r : ℝ)) = t * ε := by
      field_simp; linarith [h_loc_5812]
    nlinarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := W.ν (.inf u) A) (y := W.ν (.inf u) B)])

theorem valuation_depth_bound {u : ℕ → ℕ} (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (hd : 0 < (PadicComplexValuation.fin u).depth R) {o : Fin R.n}
    (ho : (o : ℕ) = 0) {Z Y : prime_residue_family} {z} (int_109 : R.locus_weight_bound Z z) (hz : 2 * (PadicComplexValuation.fin u).depth R < R.hom_100 z)
    (hY : ∀ i, Loc (Y i))
    (hi : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z i ω, Y i ω)) ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map (Y i))))
    (hb : R.projective_point_field_condition Y) :
    W.ν (.fin u) (W.toEquivariantCone.residue_family_point o 1 (Z + algebraic_relation_of_cofinite_specializations u • Y)) = W.ν (.fin u) (W.toEquivariantCone.residue_family_point o 1 Z) := by
  have hdist := W.locality_of_admissible_error (Fin.pos o) hu hd o int_109 (ρ := 1) (by push_cast; linarith) hY hi hb
  rw [ho, Nat.cast_zero, mul_zero, zero_mul] at hdist
  simp only [Nat.cast_one, pow_one, PadicComplexValuation.encard_ge_of_short_vector] at hdist
  exact (dist_le_zero.1 hdist).symm

end ValuedEquivariantCone
end Ari_102.number_field_zeta_condition
