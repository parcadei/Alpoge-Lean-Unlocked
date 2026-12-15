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
  have upper : ∀ y, W.modular_matrix_entry 𝔭 y (W.ν 𝔭 (w ⊞ Θ)) - W.D y ≤ isi_100 y * isi_100 Θ := fun y => by
    have mab_100 : dist (W.ν 𝔭 (w ⊞ Θ)) (W.ν 𝔭 w) ≤ isi_100 Θ := by
      rw [dist_comm]
      exact (W.dist_map_le_1 𝔭 _ _ h_prime_4).trans (MetricConeWithPairing.dist_add_le_norm w Θ)
    linarith [W.two_point_difference_le_dist_product h_prime_4 y (W.ν 𝔭 (w ⊞ Θ)) (W.ν 𝔭 w), hw y,
      mul_le_mul_of_nonneg_left mab_100 (dist_nonneg : 0 ≤ isi_100 y)]
  have lower : isi_100 Θ ^ 2 ≤ W.modular_matrix_entry 𝔭 Θ (W.ν 𝔭 (w ⊞ Θ)) := by
    linarith [MetricConeWithPairing.norm_sq_eq_step_sum Θ, MetricConeWithPairing.pairing_box_superadditive Θ w Θ, W.pairing_le_busemann 𝔭 Θ (w ⊞ Θ) h_prime_4, MetricConeWithPairing.matrix_family_pairing_comm w Θ]
  refine PrimeWeightedMeasure.le_of_approximation (isi_100 x ^ 2 / 2) fun ς pos _ => ?_
  have col := W.col (fun _ : Unit => 𝔭) (fun _ => W.ν 𝔭 (w ⊞ Θ)) Θ (ς • x) (fun _ => h_prime_4) Subsingleton.pairwise
  simp only [Fintype.sum_unique, hd, one_mul, hD, W.density_shift_smul, W.bound_smul 𝔭 ς x _ h_prime_4] at col
  have box : isi_100 (Θ ⊞ ς • x) ^ 2 = isi_100 Θ ^ 2 + ς ^ 2 * isi_100 x ^ 2 + 2 * (ς * matrix_family_bilinear_form x Θ) := by
    rw [MetricConeWithPairing.norm_sq_eq_step_sum, MetricConeWithPairing.pairing_box_self, ← MetricConeWithPairing.norm_sq_eq_step_sum, ← MetricConeWithPairing.norm_sq_eq_step_sum, MetricConeWithPairing.gauss_valuation_smul, MetricConeWithPairing.bilinear_form_smul_right,
      mul_pow, MetricConeWithPairing.matrix_family_pairing_comm]
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 pos)
  linarith [upper (Θ ⊞ ς • x), sq_nonneg (isi_100 (Θ ⊞ ς • x) - isi_100 Θ)]

private theorem valuation_difference_formula (h_prime_4 : 𝔭.AffineRelationSystem R) {Z : σ → prime_residue_family} (h : Inv_100 R Z) (hc : W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K Z))) (a b)
    {s t : ℝ≥0} (hst : s ≤ t) :
    dist (W.ν 𝔭 (W.K Z (a + s • b))) (W.ν 𝔭 (W.K Z (a + t • b))) = (t - s) * isi_100 (W.K Z b) := by
  have nonneg : 0 ≤ ((t : ℝ) - s) * isi_100 (W.K Z b) := mul_nonneg (sub_nonneg.2 hst) dist_nonneg
  rw [W.local_action_preserves_distance h_prime_4 hc ⟨_, rfl⟩ ⟨_, rfl⟩, ← sq_eq_sq₀ dist_nonneg nonneg, mul_pow, MetricConeWithPairing.norm_sq_eq_step_sum, W.pairing_eq_sum_min h, W.bilinear_form_eq_sum_min h]
  simp only [Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem kernel_invariant_orthogonality (h_prime_4 : 𝔭.AffineRelationSystem R) {Z : σ → prime_residue_family} (h : Inv_100 R Z) (hc : W.matrix_family_prime_weight_condition 𝔭 (Set.range (W.K Z))) (a b) :
    W.InvariantOrthogonalityConditions 𝔭 (W.K Z a) (W.K Z b) := by
  intro x
  refine PrimeWeightedMeasure.le_of_approximation (W.modular_matrix_entry 𝔭 x (W.ν 𝔭 (W.K Z a)) - matrix_family_bilinear_form x (W.K Z a)) fun ε pos le => ?_
  have mem : (ε : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨ε.coe_nonneg, le⟩
  have ne : (ε : ℝ) ≠ 0 := (NNReal.coe_pos.2 pos).ne'
  have exists_int_of_linear_tests := W.valuation_difference_formula h_prime_4 h hc a b (zero_le (a := ε⁻¹))
  have first := W.valuation_difference_formula h_prime_4 h hc a b zero_le_one
  have second := W.valuation_difference_formula h_prime_4 h hc a b ((one_le_inv₀ pos).2 le)
  have exists_iterate_stable_prime_subset := Had_100.eq_segment_point_of_dist_le mem (first.trans (by rw [exists_int_of_linear_tests]; push_cast; field_simp; ring)).le
    (second.trans (by rw [exists_int_of_linear_tests]; push_cast; field_simp; ring)).le
  have finite_valuation_condition_2 := W.busemann_function_condition 𝔭 x h_prime_4 (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) ε mem
  rw [← exists_iterate_stable_prime_subset, zero_smul, add_zero, one_smul, W.kernel_add_eq_convolution h a b] at finite_valuation_condition_2
  have nonproportional_of_distinct_unit_residues : matrix_family_bilinear_form x (W.K Z a) + (ε : ℝ)⁻¹ * matrix_family_bilinear_form x (W.K Z b) ≤ W.modular_matrix_entry 𝔭 x (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) := by
    refine le_trans ?_ (W.pairing_le_busemann 𝔭 x _ h_prime_4)
    rw [W.kernel_add_eq_convolution h, W.kernel_smul h, ← NNReal.coe_inv, ← MetricConeWithPairing.bilinear_form_smul_right]
    exact MetricConeWithPairing.pairing_box_superadditive _ _ _
  have h_mem_2207 := mul_le_mul_of_nonneg_left nonproportional_of_distinct_unit_residues ε.coe_nonneg
  rw [mul_add, mul_inv_cancel_left₀ ne] at h_mem_2207
  linarith

end EquivariantCone

namespace ValuedEquivariantCone
variable {R : UltrafilterScale} {a b c : ℕ → ℕ} (W : ValuedEquivariantCone R a b c) {σ : Type} [Fintype σ] {𝔭 : PadicComplexValuation}

theorem degree_kernel_eq_of_support (hn : 0 < R.n) {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, (t α : ℝ) = R.hom_100 (z α)) {w : σ × Fin R.n → ℝ≥0} (hw : ∀ α j, o α < j → w (α, j) = 0 ∨ t α = 0) :
    W.D (W.K Z w) = matrix_family_bilinear_form (W.K Z w) (W.K Z (indexed_coordinate_pair_weight o t)) := by
  rw [W.weighted_residue_bound_1 hn h, W.toEquivariantCone.bilinear_form_eq_sum_min (.invariant_siegel_family_of_specialization h)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [paired_integrals_eq_diagonal, Finset.sum_mul, ← ht]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (o α) (fun j' _ hj' => by simp [indexed_coordinate_pair_weight, exists_character_of_lie_compatibility, hj']) (by simp)]
  simp only [indexed_coordinate_pair_weight, exists_character_of_lie_compatibility, ite_true]
  rcases le_or_gt j (o α) with hj | hj
  · rw [min_eq_left (Fin.le_def.1 hj)]
    ring
  · rcases hw α j hj with e | e <;> simp [e]

theorem coordinate_weight_top (hn : 0 < R.n) (h_prime_4 : 𝔭.AffineRelationSystem R) (hd : 𝔭.depth R = 1) {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ (t α : ℝ) = R.hom_100 (z α)) :
    W.toEquivariantCone.Top 𝔭 (W.K Z (indexed_coordinate_pair_weight o t)) := by
  intro x
  have height := W.degree_kernel_eq_of_support hn h o (fun α => (ht α).2) (w := indexed_coordinate_pair_weight o t) fun α j hj => by simp [indexed_coordinate_pair_weight, exists_character_of_lie_compatibility, hj.ne']
  set w := W.K Z (indexed_coordinate_pair_weight o t) with hw
  have local_derivation_defect : ∀ ς : ℝ≥0, W.D w + W.D (ς • x) - W.D (w ⊞ ς • x) ≤ ς * (W.D x - matrix_family_bilinear_form x w) := fun ς => by
    have low := W.bilinear_form_le_diagonal h o (fun α => ⟨(ht α).1, (ht α).2.le⟩) (w ⊞ ς • x)
    have add := MetricConeWithPairing.pairing_box_superadditive w w (ς • x)
    rw [MetricConeWithPairing.bilinear_form_smul_right, MetricConeWithPairing.matrix_family_pairing_comm w x, MetricConeWithPairing.matrix_family_pairing_comm w (w ⊞ ς • x)] at add
    rw [W.density_shift_smul, height]
    linarith
  have bound := W.toEquivariantCone.directional_defect_bound (fun _ : Unit => 𝔭) (fun _ => h_prime_4) Subsingleton.pairwise w x _
    (Eventually.of_forall local_derivation_defect) fun _ => 1
  rw [Fintype.sum_unique, one_smul, hd, one_mul, EquivariantCone.smooth_transition_chain_rule, MetricConeWithPairing.matrix_family_pairing_comm w x] at bound
  linarith

private theorem locality_of_admissible_error (hn : 0 < R.n) (h_prime_4 : 𝔭.AffineRelationSystem R) (hd : 0 < 𝔭.depth R) (o : Fin R.n) {Z Y : prime_residue_family} {z}
    (int_109 : R.locus_weight_bound Z z) {ρ : ℕ} (hρ : (ρ + 1) * 𝔭.depth R < R.hom_100 z) (hY : ∀ i, Loc (Y i))
    (hi : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z i ω, Y i ω)) ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map (Y i))))
    (hb : R.projective_point_field_condition Y) :
    dist (W.ν 𝔭 (W.toEquivariantCone.residue_family_point o ρ Z)) (W.ν 𝔭 (W.toEquivariantCone.residue_family_point o ρ (Z + (𝔭.encard_ge_of_short_vector ^ ρ) • Y))) ≤
      4 * (o : ℕ) * √W.toEquivariantCone.determinant_product_equations_of_fintype :=
  W.toEquivariantCone.admissible_valuation_error_sequence h_prime_4 (W.valuation_sequence_of_positive_depth hn h_prime_4 hd) (PrimeWeightedMeasure.truncated_geometric_transform W hn h_prime_4 hd (int_109.2.1 ()) hρ) (PrimeWeightedMeasure.scaled_filtration_zero.symm ▸ int_109) hY hi
    (PrimeWeightedMeasure.filtered_lift_exp_div hb (PrimeWeightedMeasure.depth_adjusted_limit h_prime_4 (int_109.2.1 ()) ρ) (by linarith))

private theorem locus_weight_addition_bound (hn : 0 < R.n) {u : ℕ → ℕ} (hu : (PadicComplexValuation.inf u).AffineRelationSystem R) {r : ℝ≥0}
    (hd : r * (PadicComplexValuation.inf u).depth R = 1) (o : Fin R.n) {Z Y : prime_residue_family} {z} (int_109 : R.locus_weight_bound Z z)
    (hZ' : R.locus_weight_bound (Z + Y) z) {t : ℝ≥0} (h_loc_7232 : t ≤ R.hom_100 z) (exists_log_height_bound_of_monic : 2 ≤ r * t) (hY : ∀ i, Loc (Y i))
    (hi : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z i ω, Y i ω)) ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map (Y i))))
    (hb : R.projective_point_field_condition Y) :
    dist (W.ν (.inf u) (r • W.toEquivariantCone.residue_family_point o t (Z + Y))) (W.ν (.inf u) (r • W.toEquivariantCone.residue_family_point o t Z)) ≤
      (4 * (o : ℕ) + 6) * √W.toEquivariantCone.determinant_product_equations_of_fintype := by
  have pos := hu.2.2 u rfl
  obtain ⟨ρ, hρ⟩ := Nat.exists_eq_add_of_le' (Nat.le_floor (n := 2) (a := (r * t : ℝ)) (by exact_mod_cast exists_log_height_bound_of_monic))
  have low : (ρ : ℝ) + 2 ≤ r * t := by exact_mod_cast hρ ▸ Nat.floor_le (by positivity : (0 : ℝ) ≤ r * t)
  have up : (r : ℝ) * t < ρ + 3 := by
    have := Nat.lt_floor_add_one (r * t : ℝ)
    rw [hρ] at this
    push_cast at this
    linarith
  have depth : (ρ + 1) * (PadicComplexValuation.inf u).depth R < R.hom_100 z := by
    calc (ρ + 1) * (PadicComplexValuation.inf u).depth R < r * t * (PadicComplexValuation.inf u).depth R := by gcongr; linarith
      _ = t := by rw [mul_right_comm, hd, one_mul]
      _ ≤ R.hom_100 z := h_loc_7232
  have step := W.locality_of_admissible_error hn hu pos o int_109 depth hY hi hb
  rw [PadicComplexValuation.encard_ge_of_short_vector, one_pow, one_smul] at step
  have mab_100 : ∀ {X}, R.locus_weight_bound X z → dist (W.ν (.inf u) (r • W.toEquivariantCone.residue_family_point o t X))
      (W.ν (.inf u) (W.toEquivariantCone.residue_family_point o ρ X)) ≤ 3 * √W.toEquivariantCone.determinant_product_equations_of_fintype := fun {X} hX => by
    refine (W.dist_map_le_1 _ _ _ hu).trans ?_
    rw [← W.toEquivariantCone.residue_point_mul hX, ← mul_one (r * t), ← mul_one (ρ : ℝ≥0), W.toEquivariantCone.residue_point_mul hX,
      W.toEquivariantCone.residue_point_mul hX ρ, MetricConeWithPairing.dist_nnreal_smul]
    refine mul_le_mul (abs_le.2 ⟨?_, ?_⟩) (by simpa using W.toEquivariantCone.residue_point_norm_le hX 1) dist_nonneg (by norm_num) <;>
      push_cast <;> linarith
  have sum := dist_triangle4_right (W.ν (.inf u) (r • W.toEquivariantCone.residue_family_point o t (Z + Y)))
    (W.ν (.inf u) (r • W.toEquivariantCone.residue_family_point o t Z)) (W.ν (.inf u) (W.toEquivariantCone.residue_family_point o ρ (Z + Y)))
    (W.ν (.inf u) (W.toEquivariantCone.residue_family_point o ρ Z))
  rw [dist_comm] at step
  linarith [mab_100 int_109, mab_100 hZ']

theorem residue_estimate_of_depth_one (hn : 0 < R.n) (hs : W.toEquivariantCone.RationalUltrascale) {u : ℕ → ℕ} (hu : (PadicComplexValuation.inf u).AffineRelationSystem R)
    (hd : (PadicComplexValuation.inf u).depth R = 1) (o : Fin R.n) {Z Y : prime_residue_family} {z} (int_109 : R.locus_weight_bound Z z) {t : ℝ≥0} (ht : 0 < t)
    (h_loc_7232 : t ≤ R.hom_100 z) (hY : ∀ i, Loc (Y i))
    (hi : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z i ω, Y i ω)) ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map (Y i))))
    (hb : R.projective_point_field_condition Y) :
    W.ν (.inf u) (W.toEquivariantCone.residue_family_point o t (Z + Y)) = W.ν (.inf u) (W.toEquivariantCone.residue_family_point o t Z) := by
  have ht' : (0 : ℝ) < t := ht
  have hZ' := PrimeWeightedMeasure.product_realization_bound_1 int_109 (ht'.trans_le h_loc_7232) hY hi hb
  have norm : isi_100 (W.toEquivariantCone.residue_family_point o t (Z + Y)) = isi_100 (W.toEquivariantCone.residue_family_point o t Z) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, W.toEquivariantCone.residue_point_norm_sq hZ', W.toEquivariantCone.residue_point_norm_sq int_109]
  refine W.toEquivariantCone.valuation_eq_of_entry_bound hu norm ?_
  rw [← norm]
  set x := W.toEquivariantCone.residue_family_point o t (Z + Y) with hx
  set C := (4 * (o : ℕ) + 6) * √W.toEquivariantCone.determinant_product_equations_of_fintype with hC
  refine PrimeWeightedMeasure.le_of_approximation (t / 2 * (isi_100 x * C)) fun ε pos le => ?_
  have pos' : (0 : ℝ) < ε := pos
  obtain ⟨v, wed_100, exists_monic_division_degree_bound⟩ := PrimeWeightedMeasure.derivative_power_expansion (R := R) (s := ε * t / 2) (by positivity)
  set r : ℝ≥0 := 2 / (ε * t) with hr
  have inv : r * (PadicComplexValuation.inf v).depth R = 1 := by
    rw [exists_monic_division_degree_bound, hr]
    push_cast
    field_simp
  have fil_101 : 2 ≤ r * t := by
    rw [hr, div_mul_eq_mul_div, mul_div_mul_right _ _ ht.ne', le_div_iff₀ pos]
    exact mul_le_of_le_one_right zero_le_two le
  have mab_100 := W.locus_weight_addition_bound hn wed_100 inv o int_109 hZ' h_loc_7232 fil_101 hY hi hb
  have exists_eval_growth_lipschitz := W.toEquivariantCone.two_point_difference_le_dist_product wed_100 x (W.ν _ (r • x)) (W.ν _ (r • W.toEquivariantCone.residue_family_point o t Z))
  rw [W.toEquivariantCone.pairing_radial_map_smul wed_100] at exists_eval_growth_lipschitz
  have low : r * isi_100 x ^ 2 - isi_100 x * C ≤ W.modular_matrix_entry _ x (W.ν (.inf v) (r • W.toEquivariantCone.residue_family_point o t Z)) := by
    linarith [mul_le_mul_of_nonneg_left mab_100 (dist_nonneg : 0 ≤ isi_100 x)]
  have scale := hs v u r 1 x (W.toEquivariantCone.residue_family_point o t Z) wed_100 hu (by rw [inv, hd, mul_one, NNReal.coe_one])
  have relation_of_vanishing_specialization := mul_le_mul_of_nonneg_left low (wed_100.2.2 v rfl).le
  rw [scale, hd, one_mul, one_smul, mul_sub, ← mul_assoc, mul_comm _ (r : ℝ), inv, exists_monic_division_degree_bound] at relation_of_vanishing_specialization
  linarith

theorem valuation_depth_bound {u : ℕ → ℕ} (hu : (PadicComplexValuation.fin u).AffineRelationSystem R) (hd : 0 < (PadicComplexValuation.fin u).depth R) {o : Fin R.n} (ho : (o : ℕ) = 0)
    {Z Y : prime_residue_family} {z} (int_109 : R.locus_weight_bound Z z) (hz : 2 * (PadicComplexValuation.fin u).depth R < R.hom_100 z) (hY : ∀ i, Loc (Y i))
    (hi : R.admissible_error_sequence fun i => valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (Z i ω, Y i ω)) ((IntegralFieldRealization.map (Z i)).prod (IntegralFieldRealization.map (Y i))))
    (hb : R.projective_point_field_condition Y) :
    W.ν (.fin u) (W.toEquivariantCone.residue_family_point o 1 (Z + algebraic_relation_of_cofinite_specializations u • Y)) = W.ν (.fin u) (W.toEquivariantCone.residue_family_point o 1 Z) := by
  have step := W.locality_of_admissible_error o.pos hu hd o int_109 (ρ := 1) (by push_cast; linarith) hY hi hb
  rw [ho, PadicComplexValuation.encard_ge_of_short_vector, pow_one, Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul] at step
  exact (dist_le_zero.1 step).symm

end ValuedEquivariantCone
end Ari_102.number_field_zeta_condition
