module

public import P.PrimeIdealExtensionStep_M48617
import P.EventuallyNormSubFderivLeSecondVariabl_M36795
import P.IntegrableCharacterSum_M63145

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility
open MetricCone FiniteWeights_9
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {n : ℕ} {η l : ℝ}

theorem interpolate_apply_1 (x y : ReductionCompatible W n) {α : ℝ} (hα : 0 ≤ α) (E : characteristic_locus → ZMod (p ^ n)) :
    cone_interpolate α (x E) (y E) = exists_iterate_close_to_constant x y α.toNNReal E := by
  rw [cone_interpolate, exists_iterate_close_to_constant, NNReal.sub_def, NNReal.coe_one, Real.coe_toNNReal _ hα]

theorem first_iterate_eq_joint_value (x y : ReductionCompatible W n) : exists_iterate_close_to_constant x y 1 = y := funext fun E => by simp [exists_iterate_close_to_constant]

theorem geodesic_functional_estimate {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    ∃ E' : characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 (exi_114 E E') := by
  obtain ⟨E', hle_121, hind⟩ := exists_independent_subset_rank_bound (ZMod (p ^ n)) hE.1
  exact ⟨E', uniform_pair_iff.2 ⟨hE, hle_121, hind.symm⟩⟩

variable [W.IsDense] {D : CommonMeasureFamily W}

theorem zero_filtration_integrable (D : CommonMeasureFamily W) (hp : 3 ≤ p) : filtration_integrability_condition (0 : W.M.F) := by
  simpa using D.integrable_character_sum hp
    (uniformization_row_sum (Fact.out : p.Prime).two_le (σ := Empty) Function.Embedding.ofIsEmpty) 0 (·.elim)

theorem squared_norm_gluing_identity {x y : ReductionCompatible W n} (hx : EquivariantFiltrationAssignment x) (hy : Eqv y) {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : ℤ) :
    isi_100 (x (homogeneous_gluing_base_change E₁ E₂ s) ⊞₂ y E₂) ^ 2 = isi_100 (x E₁) ^ 2 + isi_100 (y E₂) ^ 2 := by
  obtain ⟨hL, h₂, hind⟩ := uniform_pair_iff.1 (uniformization_shear_3 hE s)
  have key := (polar_cone_of_indep hind (hx.preserved_under_nonneg_shift _ hL) (fun q _ => (bilinear_form_zero_left q).le)
    (by simpa using hx.preserved_under_nonneg_shift _ hL) (hx.eqv.exists_base_coordinates_of_galois_stable_line hL) (box_cone_and_is_closed_of_bounded_parameters _).1.zero (hy.exists_base_coordinates_of_galois_stable_line h₂)
    (box_cone_and_is_closed_of_bounded_parameters _).1.zero).1
  have e := norm_eq_of_equivalent_events hx.eqv hL (uniform_pair_iff.1 hE).1
  simp only [box_zero_eq_top, isi_100] at key e ⊢; rw [key, e]

variable (T : SubobjectIntervalQuotient D n η l) {j : ℕ}

theorem filtration_integrable_of_uniformization (hp : 3 ≤ p) (hj : j ≤ n) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    filtration_integrability_condition (T.G j E) := by
  obtain ⟨E', hle_121⟩ := geodesic_functional_estimate hE
  rcases hj.lt_or_eq with h | rfl
  · simpa [exists_iterate_close_to_constant] using (T.integrable_character_sum j h 0 zero_le_one E E' hle_121).1
  · cases j with
    | zero => rw [T.residue_sum_zero_index]; exact zero_filtration_integrable D hp
    | succ m => simpa [first_iterate_eq_joint_value] using (T.integrable_character_sum m m.lt_succ_self 1 le_rfl E E' hle_121).1

variable (hj : j < n)
include hj

omit [W.IsDense] in
theorem interpolation_sq_bound (h : HomogeneousEliminationData p η l) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {E : characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 E) : filtration_integrability_condition (cone_interpolate α (T.G j E) (T.G (j + 1) E)) ∧
      isi_100 (cone_interpolate α (T.G j E) (T.G (j + 1) E)) ^ 2 ≤ (j + 1) * det_scaled_evaluations_eq_smul η ∧
      dist (cone_interpolate α (T.G j E) (T.G (j + 1) E)) (T.G (j + 1) E) ^ 2 = (1 - α) ^ 2 * det_scaled_evaluations_eq_smul η := by
  have ha := Real.toNNReal_le_one.2 hα.2
  have m := T.bilinear_form_iterates j hj _ ha _ ha E hE
  have m1 := T.bilinear_form_iterates j hj _ ha 1 le_rfl E hE
  have o := T.bilinear_form_iterates j hj 1 le_rfl 1 le_rfl E hE
  rw [first_iterate_eq_joint_value] at m1 o
  rw [interpolate_apply_1 _ _ hα.1, dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, m, m1, o, Real.coe_toNNReal _ hα.1]
  refine ⟨(T.integrable_character_sum j hj _ ha E _ (geodesic_functional_estimate hE).choose_spec).1, ?_, by push_cast; ring⟩
  have wei_121 : 0 ≤ det_scaled_evaluations_eq_smul η := by linarith [h.abs_entry_list_prod_le.1, h.eta_pos]
  nlinarith [mul_nonneg (mul_nonneg hα.1 (sub_nonneg.2 hα.2)) wei_121, mul_nonneg (sub_nonneg.2 hα.2) wei_121]

variable {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
include hE

omit [W.IsDense] in
theorem reduction_comparison_of_cases (hp : 7 ≤ p) {r : ReductionCompatible W n} (hr : r = T.f j ∨ r = T.G (j + 1)) :
    let x := fun v : Fin 3 => l.toNNReal • r (homogeneous_gluing_base_change E₁ E₂ (polynomial_bound_by_sixth_power v)) ⊞₂ l.toNNReal • T.G j E₂
    let u := int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) x 6
    mem_polar_cone_1 u ∧ mat_100 W (nonnegative_scale_1 η l) u = T.q j (homogeneous_gluing_base_change E₁ E₂ 6) ⊞₂ nonnegative_scale_3 η l • T.G j E₂ ∧
    ∀ {Δ : Type} (Z : characteristic_locus → Δ) (y : Fin 3 → W.M.F), Indep (exi_114 E₁ E₂) Z → (∀ v, bou_100 Z (y v)) →
      int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) y 6 := by
  intro x u
  have log_height_ratio_le : prime_ideal_extension_step p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [prime_ideal_extension_step]
  have update_index_pair : reduction_relation r (T.G j) := by
    rcases hr with rfl | rfl; exacts [T.add_prime_mul_boxplus_up j hj, T.uniformization_compatibility j hj]
  have h_loc_1690 := (update_index_pair.smul l.toNNReal).scaled_pair_sum_step hE
  have hu : u = real_place_factor p (projective_residues p) (scaled_pair_sum (ReductionCompatible.mul l.toNNReal r) (ReductionCompatible.mul l.toNNReal (T.G j)) E₁ E₂)
      (6 : ZMod p) := by rw [← log_height_ratio_le, ← marked_residues_eq_projective_residues]; exact periodic_family_of_injective_residues (fun i => h_loc_1690 _) 6
  obtain ⟨split, preserved_under_nonneg_shift, h_loc_11894⟩ := T.lift_comparison j hj r hr E₁ E₂ hE
  have h_loc_11133 := (show reduction_relation (T.q j) (ReductionCompatible.mul (RationalSymplecticTransport η l) (T.G j)) from T.uniform_trace_compat j hj).scaled_pair_sum_step hE 6
  rw [log_height_ratio_le] at h_loc_11133
  refine ⟨hu ▸ preserved_under_nonneg_shift, by rw [hu]; exact h_loc_11894.trans h_loc_11133, fun {Δ} Z y int_109 hy => ?_⟩
  have inj := fin_three_cast_injective_1 (small_residue_injective (p := p) hp)
  let w := Function.extend (fun i => prime_ideal_extension_step p (polynomial_bound_by_sixth_power i : ℤ)) y 0
  have fix : ∀ t ∈ projective_residues p, bou_100 Z (w t) := fun t _ => by
    classical
    simp only [w, Function.extend_def]
    split_ifs
    exacts [hy _, (box_cone_and_is_closed_of_bounded_parameters Z).1.zero]
  rw [periodic_family_of_injective_residues (w := fun t => scaled_pair_sum (ReductionCompatible.mul l.toNNReal r) (ReductionCompatible.mul l.toNNReal (T.G j)) E₁ E₂ t ⊞₂ w t)
      (fun i => congrArg₂ (· ⊞₂ ·) (h_loc_1690 _) (inj.extend_apply y 0 i)),
    periodic_family_of_injective_residues (w := w) (fun i => inj.extend_apply y 0 i), marked_residues_eq_projective_residues, log_height_ratio_le, split Z w _ _ int_109 fix, hu]

variable {k : ℕ} {c : Fin k → ℤ} (hk : 3 ≤ k) (hc : Function.Injective fun i => (c i : ZMod p))
include hk hc

theorem homogeneous_elimination_estimate_2 (h : HomogeneousEliminationData p η l) {α : ℝ} (hα : 2 * Real.exp (det_scaled_evaluations_eq_smul η) / k ≤ α) (hα₁ : α ≤ 1) (s : ℤ) :
    let x := fun v : Fin k =>
      scale_tolerance η l • (cone_interpolate α (T.G j (homogeneous_gluing_base_change E₁ E₂ (c v))) (T.G (j + 1) (homogeneous_gluing_base_change E₁ E₂ (c v))) ⊞₂ T.G j E₂)
    (∀ v, (k * isi_100 (x v)) ^ 2 - isi_100 (int_109 p c x s) ^ 2 ≤ 2 * k * lo η l * (specialize_at_vanishing_parameter η l - lo η l)) ∧
    dist (((k : ℝ≥0) * scale_tolerance η l)⁻¹ • int_109 p c x s)
      (cone_interpolate (α - 1 / k) (T.G j (homogeneous_gluing_base_change E₁ E₂ s)) (T.G (j + 1) (homogeneous_gluing_base_change E₁ E₂ s)) ⊞₂
        cone_interpolate (1 / k) (T.G j E₂) (T.G (j + 1) E₂)) ≤ η * √(2 * det_scaled_evaluations_eq_smul η) / k := by
  intro x
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_loc_18274 : 1 / (k : ℝ) ≤ α :=
    (div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (det_scaled_evaluations_eq_smul η), h.abs_entry_list_prod_le.1, h.eta_pos])
      kpos.le).trans hα
  have α0 : 0 ≤ α := (one_div_pos.2 kpos).le.trans h_loc_18274
  have h_loc_23929 := Real.coe_toNNReal _ α0
  have ha := Real.toNNReal_le_one.2 hα₁
  have card := card_one_point_triple hc
  obtain ⟨n1, -, d1⟩ := T.estimate_of_card_lower_bound j hj _ ha (filtration_data_of_injective_cast p c) E₁ E₂ (prime_ideal_extension_step p s) hE
    (by rw [card, h_loc_23929]; exact (div_le_iff₀' kpos).1 hα)
  have sh : reduction_relation (exists_iterate_close_to_constant (T.G j) (T.G (j + 1)) α.toNNReal) (T.G j) := T.sum_eq_of_add_prime_smul j hj _ ha
  have definable_exists_coordinates : ∀ i, scale_tolerance η l • scaled_pair_sum (exists_iterate_close_to_constant (T.G j) (T.G (j + 1)) α.toNNReal) (T.G j) E₁ E₂ (prime_ideal_extension_step p (c i)) =
      x i := fun i => by rw [sh.scaled_pair_sum_step hE, ← interpolate_apply_1 _ _ α0]
  have m1 := (T.equivariant_intermediate_filtration j hj _ ha).1
  have h_loc_19959 := T.equivariant_filtration_of_le j hj.le
  rw [periodic_family_of_injective_residues
    (w := fun t => scale_tolerance η l • scaled_pair_sum (exists_iterate_close_to_constant (T.G j) (T.G (j + 1)) α.toNNReal) (T.G j) E₁ E₂ t) definable_exists_coordinates]
  rw [card] at n1 d1
  refine ⟨fun v => ?_, ?_⟩
  · dsimp only at n1; simp only [scale_tolerance] at *
    rw [n1, ← definable_exists_coordinates v, gauss_valuation_smul, gauss_valuation_smul, mul_pow, mul_pow, mul_pow, sh.scaled_pair_sum_step hE, sh.scaled_pair_sum_step hE,
      squared_norm_gluing_identity m1 h_loc_19959.eqv hE, squared_norm_gluing_identity m1 h_loc_19959.eqv hE, h_loc_23929]
    have b : 0 ≤ lo η l ∧ lo η l ≤ specialize_at_vanishing_parameter η l := by
      unfold lo specialize_at_vanishing_parameter; constructor <;> nlinarith [h.exists_square_decomposition_of_quartic, h.eta_pos, h.eta_lt_quarter]
    have : 0 ≤ lo η l * (specialize_at_vanishing_parameter η l - lo η l) := mul_nonneg b.1 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hα₁ (mul_nonneg kpos.le this)]
  · have sub : α.toNNReal - (k : ℝ≥0)⁻¹ = (α - 1 / k).toNNReal := by
      rw [NNReal.sub_def, NNReal.coe_inv, NNReal.coe_natCast, h_loc_23929, one_div]
    have inv : (k : ℝ≥0)⁻¹ = (1 / (k : ℝ)).toNNReal := by
      rw [one_div, ← NNReal.coe_natCast, ← NNReal.coe_inv, Real.toNNReal_coe]
    have hsub : α.toNNReal - (k : ℝ≥0)⁻¹ ≤ 1 := tsub_le_self.trans ha
    have dot_product_singleton_words := T.equivariant_intermediate_filtration j hj (k : ℝ≥0)⁻¹
      (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ k by omega)))
    have monomial_product_adds_weights := reduction_relation.trans (fun L L' => T.sum_eq_of_add_prime_smul j hj _ hsub L L')
      (T.equivariant_intermediate_filtration j hj _ hsub).1.eqv h_loc_19959 dot_product_singleton_words.1.eqv dot_product_singleton_words.2.2
    rwa [monomial_product_adds_weights.scaled_pair_sum_step hE, sub, inv, ← interpolate_apply_1 _ _ (sub_nonneg.2 h_loc_18274),
      ← interpolate_apply_1 _ _ (by positivity)] at d1

omit [W.IsDense] in
theorem dist_interpolate_le_2 (s : ℤ) :
    dist (int_109 p c (fun v => T.q j (homogeneous_gluing_base_change E₁ E₂ (c v)) ⊞₂ nonnegative_scale_3 η l • T.G j E₂) s)
      ((k : ℝ≥0) • (T.q j (homogeneous_gluing_base_change E₁ E₂ s) ⊞₂ nonnegative_scale_3 η l • T.G j E₂)) ≤ 7 * l * √(det_scaled_evaluations_eq_smul η) := by
  have sh : reduction_relation (T.q j) (ReductionCompatible.mul (RationalSymplecticTransport η l) (T.G j)) := T.uniform_trace_compat j hj
  have card := card_one_point_triple hc
  have key := T.projective_set_estimate j hj (filtration_data_of_injective_cast p c) E₁ E₂ (prime_ideal_extension_step p s) hE (by rw [card]; exact hk)
  dsimp only at key
  rw [card, sh.scaled_pair_sum_step hE] at key
  rwa [periodic_family_of_injective_residues (w := scaled_pair_sum (T.q j) (ReductionCompatible.mul (RationalSymplecticTransport η l) (T.G j)) E₁ E₂)
    (z := fun v => T.q j (homogeneous_gluing_base_change E₁ E₂ (c v)) ⊞₂ nonnegative_scale_3 η l • T.G j E₂) (fun i => sh.scaled_pair_sum_step hE (c i)) s]

end Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility
