module

public import P.AdjointSubEqSmulImaginaryUnit_M90368
public import P.FiniteFiberMapEqModification_M81457

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N T : Finset (OnePoint K)} {z z' : OnePoint K → BoundedLieFiltration M} {n n' : ℝ} {w w' : scalar_extension_condition_1 p M}

structure FiniteFiltrationConfiguration (N : Finset (OnePoint K)) (z : OnePoint K → BoundedLieFiltration M) (n : ℝ) : Prop where
  adj_100 : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → Mri_100.compatible_ring_filtrations (z a) (z b)
  norm : ∀ a ∈ N, isi_100 (z a) = n
omit [Infinite K] in
theorem FiniteFiltrationConfiguration.mono (h : FiniteFiltrationConfiguration N z n) (hT : T ⊆ N) : FiniteFiltrationConfiguration T z n :=
  ⟨fun a ha b hb => h.adj_100 a (hT ha) b (hT hb), fun a ha => h.norm a (hT ha)⟩

theorem FiniteFiltrationConfiguration.weighted_pair_congr (h : FiniteFiltrationConfiguration N z n) (h2 : 2 ≤ N.card) : isi_100 (linear_relation_space p N z) ≤ (N.card - 2) * n := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card from h2)
  have sub : ({a, b} : Finset (OnePoint K)) ⊆ N := by simp [Finset.insert_subset_iff, ha, hb]
  set u : OnePoint K → BoundedLieFiltration M := fun v => if v ∈ ({a, b} : Finset (OnePoint K)) then z v else 0 with hu
  have zero : finite_point_modification p N u a = 0 := by
    rw [finite_point_modification_stable p u a sub fun v _ wed_100 => ite_eq_right wed_100, finite_modification_pair p u a hab]
    simpa [hu, Mri_100.compatible_ring_filtrations] using h.adj_100 a ha b hb hab
  have exists_eval_growth_lipschitz := dist_finite_modification_le p N z u a
  rw [zero, ← Finset.sum_sdiff sub] at exists_eval_growth_lipschitz
  have h₁ : ∑ v ∈ N \ {a, b}, dist (z v) (u v) = (N.card - 2) * n := by
    rw [Finset.sum_congr rfl (g := fun _ => n) fun v wed_100 => ?_, Finset.sum_const, Finset.card_sdiff_of_subset sub,
      Finset.card_pair hab, nsmul_eq_mul, Nat.cast_sub h2, Nat.cast_ofNat]
    rw [Finset.mem_sdiff] at wed_100
    rw [hu]
    exact (congrArg (dist (z v)) (ite_eq_right wed_100.2)).trans (h.norm v wed_100.1)
  have h₂ : ∑ v ∈ ({a, b} : Finset (OnePoint K)), dist (z v) (u v) = 0 :=
    Finset.sum_eq_zero fun v wed_100 => dist_eq_zero.2 (ite_eq_left wed_100).symm
  rw [finite_modification_invariant p N z a]
  change dist _ _ ≤ _
  linarith

theorem pair_estimate_le_coefficient_bound {a b : OnePoint K} (hab : a ≠ b) {x y : BoundedLieFiltration M} (h : Mri_100.compatible_ring_filtrations x y) {ξ : scalar_extension_condition_1 p M}
    (hξ : ξ.transcendental_parameter_condition) : TranscendentalParameter.estimate_of_single_depth_weight a x ξ + TranscendentalParameter.estimate_of_single_depth_weight b y ξ ≤ ξ.coefficient_bound_of_algebraic_independence := by
  have h₁ := marked_fiber_dichotomy_of_val_le_two p hab x y hξ
  have h₀ : TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) (0 : BoundedLieFiltration M) = 0 := by
    simpa using TranscendentalParameter.filtration_transform_smul (Λ := ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) (0 : BoundedLieFiltration M) 0
  rw [show x ⊞₂ y = 0 from h, h₀, bilinear_form_zero_right] at h₁
  linarith

theorem depth_weight_le_mul_norm (s : OnePoint K) (x : BoundedLieFiltration M) (ξ : scalar_extension_condition_1 p M) : TranscendentalParameter.estimate_of_single_depth_weight s x ξ ≤ isi_100 x * isi_100 ξ :=
  (TranscendentalParameter.depth_weight_le_pairing ξ s x).trans ((le_abs_self _).trans (TranscendentalParameter.integrality_invariant_under_modification_1 ξ s ▸ abs_bilinear_form_le_1 _ _))

theorem coefficient_bound_smul (a : ℝ≥0) (ξ : scalar_extension_condition_1 p M) : TranscendentalParameter.coefficient_bound_of_algebraic_independence (a • ξ) = a * ξ.coefficient_bound_of_algebraic_independence := by
  rw [TranscendentalParameter.coefficient_bound_of_algebraic_independence, TranscendentalParameter.differential_operator_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, TranscendentalParameter.coefficient_bound_of_algebraic_independence]

structure FiberDegreeCompatibility (N : Finset (OnePoint K)) (z : OnePoint K → BoundedLieFiltration M) (n : ℝ) (w : scalar_extension_condition_1 p M) : Prop where
  fin : w.transcendental_parameter_condition
  norm : isi_100 w = n
  con : ∀ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight v (z v) w = n ^ 2
  dg : w.coefficient_bound_of_algebraic_independence = 2 * n ^ 2
theorem FiberDegreeCompatibility.mono (h : FiberDegreeCompatibility N z n w) (hT : T ⊆ N) : FiberDegreeCompatibility T z n w :=
  ⟨h.fin, h.norm, fun v wed_100 => h.con v (hT wed_100), h.dg⟩
theorem FiberDegreeCompatibility.finrank_adjoin_le_card_of_galois_labels (h : FiberDegreeCompatibility N z n w) : TranscendentalParameter.PolynomialGrowthFiltration N z w = (N.card - 2) * n ^ 2 := by
  rw [TranscendentalParameter.PolynomialGrowthFiltration, Finset.sum_congr rfl h.con, Finset.sum_const, nsmul_eq_mul, h.dg]
  ring
theorem FiberDegreeCompatibility.exi_113 (h : FiberDegreeCompatibility N z n w) {v} (wed_100 : v ∈ N) (hn : isi_100 (z v) = n) : w.exi_113 v = z v := by
  have h₁ := TranscendentalParameter.depth_weight_le_pairing w v (z v)
  have h₂ := dist_sq_eq_symm_integral (z v) (w.exi_113 v)
  rw [h.con v wed_100] at h₁
  rw [TranscendentalParameter.integrality_invariant_under_modification_1, hn, h.norm] at h₂
  exact (dist_le_zero.1 (by nlinarith [dist_nonneg (x := z v) (y := w.exi_113 v)])).symm

private theorem FiniteFiltrationConfiguration.local_weight_eq_mul_of_rank_eq (h : FiniteFiltrationConfiguration N z n) (h3 : 3 ≤ N.card) (hS : isi_100 (linear_relation_space p N z) = (N.card - 2) * n)
    {v} (wed_100 : v ∈ N) : TranscendentalParameter.estimate_of_single_depth_weight v (z v) (linear_relation_space p N z) = n * isi_100 (linear_relation_space p N z) := by
  classical
  have H := transcendental_submodule_condition p N z
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < (N.erase v).card by
    rw [Finset.card_erase_of_mem wed_100]; omega)
  have haN := Finset.mem_of_mem_erase ha
  have h_le_3292 := Finset.mem_of_mem_erase hb
  have sub : ({a, b} : Finset (OnePoint K)) ⊆ N := by simp [Finset.insert_subset_iff, haN, h_le_3292]
  have le : ∀ u ∈ N \ {a, b}, TranscendentalParameter.estimate_of_single_depth_weight u (z u) (linear_relation_space p N z) ≤ n * isi_100 (linear_relation_space p N z) := fun u hu =>
    h.norm u (Finset.mem_sdiff.1 hu).1 ▸ depth_weight_le_mul_norm u (z u) _
  have pair := pair_estimate_le_coefficient_bound hab (h.adj_100 a haN b h_le_3292 hab) H.fin
  have eq := H.eq
  rw [TranscendentalParameter.PolynomialGrowthFiltration, ← Finset.sum_sdiff sub, Finset.sum_pair hab] at eq
  have card : ((N \ {a, b}).card : ℝ) = N.card - 2 := by
    rw [Finset.card_sdiff_of_subset sub, Finset.card_pair hab, Nat.cast_sub (by omega), Nat.cast_ofNat]
  refine (Finset.sum_eq_sum_iff_of_le le).1 (le_antisymm (Finset.sum_le_sum le) ?_) v ?_
  · rw [Finset.sum_const, nsmul_eq_mul, card, ← mul_assoc, ← hS]
    nlinarith
  · simp [wed_100, (Finset.ne_of_mem_erase ha).symm, (Finset.ne_of_mem_erase hb).symm]

theorem FiniteFiltrationConfiguration.exists_extension_of_box_condition (h : FiniteFiltrationConfiguration N z n) (h3 : 3 ≤ N.card) (hS : (N.card - 2) * n ≤ isi_100 (linear_relation_space p N z)) :
    ∃ w : scalar_extension_condition_1 p M, FiberDegreeCompatibility N z n w := by
  have H := transcendental_submodule_condition p N z
  have logarithmic_error_bound_1 := le_antisymm (h.weighted_pair_congr (p := p) (by omega)) hS
  have pos : (0 : ℝ) < N.card - 2 := by
    have : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
    linarith
  have con := fun v wed_100 => h.local_weight_eq_mul_of_rank_eq h3 logarithmic_error_bound_1 (v := v) wed_100
  have dg : (linear_relation_space p N z).coefficient_bound_of_algebraic_independence = 2 * n * isi_100 (linear_relation_space p N z) := by
    have eq := H.eq
    rw [TranscendentalParameter.PolynomialGrowthFiltration, Finset.sum_congr rfl con, Finset.sum_const, nsmul_eq_mul, logarithmic_error_bound_1] at eq
    rw [logarithmic_error_bound_1]
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = ((N.card : ℝ) - 2)⁻¹ := ⟨⟨_, inv_nonneg.2 pos.le⟩, rfl⟩
  refine ⟨c • linear_relation_space p N z, H.fin.smul c, ?_, fun v wed_100 => ?_, ?_⟩
  · rw [gauss_valuation_smul, logarithmic_error_bound_1, hc]; field_simp
  · rw [TranscendentalParameter.single_depth_weight_smul, con v wed_100, logarithmic_error_bound_1, hc]; field_simp
  · rw [coefficient_bound_smul, dg, logarithmic_error_bound_1, hc]; field_simp

theorem scaled_square_le_relation_norm_sq {ξ : scalar_extension_condition_1 p M} (hξ : ξ.transcendental_parameter_condition) (c : ℝ≥0) {r : ℝ} (h₁ : isi_100 ξ ^ 2 ≤ r)
    (h₂ : c * r ≤ TranscendentalParameter.PolynomialGrowthFiltration N z ξ) : c ^ 2 * r ≤ isi_100 (linear_relation_space p N z) ^ 2 := by
  have h := (transcendental_submodule_condition p N z).growth_sub_sq_le_sub_dist_sq (hξ.smul c)
  rw [TranscendentalParameter.polynomial_growth_smul, gauss_valuation_smul] at h
  nlinarith [mul_le_mul_of_nonneg_left h₂ c.2, mul_le_mul_of_nonneg_left h₁ (sq_nonneg (c : ℝ)),
    sq_nonneg (dist (c • ξ) (linear_relation_space p N z))]

theorem FiberDegreeCompatibility.linear_relation_space_eq_scaled_form (hw : FiberDegreeCompatibility N z n w) (h : FiniteFiltrationConfiguration N z n) (h2 : 2 ≤ N.card) :
    linear_relation_space p N z = ((N.card - 2 : ℕ) : ℝ≥0) • w := by
  have hc : (((N.card - 2 : ℕ) : ℝ≥0) : ℝ) = N.card - 2 := by rw [NNReal.coe_natCast, Nat.cast_sub h2, Nat.cast_ofNat]
  refine ((transcendental_submodule_condition p N z).eq_of_le_of_coatom (hw.fin.smul _) ?_).symm
  rw [TranscendentalParameter.polynomial_growth_smul, gauss_valuation_smul, hc, hw.finrank_adjoin_le_card_of_galois_labels, hw.norm]
  nlinarith [h.weighted_pair_congr (p := p) h2, matrix_norm_nonneg (linear_relation_space p N z)]

theorem FiberDegreeCompatibility.difference_eq_sum_self_pairings (hw : FiberDegreeCompatibility N z n w) {v} (wed_100 : v ∈ N) (hn : isi_100 (z v) = n) (h0 : 0 < n) {θ : ℝ≥0}
    (hθ : θ ≤ 1) (η : scalar_extension_condition_1 p M) : (1 - θ) * matrix_family_bilinear_form w η ≤ TranscendentalParameter.estimate_of_single_depth_weight v (z v) η - TranscendentalParameter.estimate_of_single_depth_weight v (θ • z v) η := by
  have h_loc_10794 : (θ : ℝ) ≤ 1 := hθ
  have hd : dist (θ • z v) (z v) = (1 - θ) * n := by
    have := measure_lower_bound θ 1 (z v)
    rwa [one_smul, NNReal.coe_one, abs_sub_comm, abs_of_nonneg (by linarith), ← isi_100, hn] at this
  have h₁ := depth_weight_le_mul_norm v (θ • z v) w
  rw [gauss_valuation_smul, hn, hw.norm] at h₁
  have h₂ := TranscendentalParameter.recursive_weight_estimate w η v (θ • z v) (z v) (by rw [hd, hw.norm, hw.con v wed_100]; linarith)
  rw [hd, hw.norm] at h₂
  exact le_of_mul_le_mul_left (by linarith) h0

theorem FiberDegreeCompatibility.scaled_filtration_pairing_bound_1 (hw : FiberDegreeCompatibility N z n w) (h : FiniteFiltrationConfiguration N z n) (h2 : 2 ≤ N.card) (h0 : 0 < n) {θ : ℝ≥0}
    (hθ : θ ≤ 1) {η : scalar_extension_condition_1 p M} (hη : η.transcendental_parameter_condition) :
    TranscendentalParameter.PolynomialGrowthFiltration N (fun v => θ • z v) η ≤ (N.card * θ - 2) * matrix_family_bilinear_form w η := by
  have h₁ := (transcendental_submodule_condition p N z).le η hη
  rw [hw.linear_relation_space_eq_scaled_form h h2, matrix_family_bilinear_form_smul_right, NNReal.coe_natCast, Nat.cast_sub h2, Nat.cast_ofNat, matrix_family_pairing_comm] at h₁
  have h₂ := Finset.sum_le_sum fun v wed_100 => hw.difference_eq_sum_self_pairings wed_100 (h.norm v wed_100) h0 hθ η
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib] at h₂
  rw [TranscendentalParameter.PolynomialGrowthFiltration] at h₁ ⊢
  linarith

theorem FiniteFiltrationConfiguration.relation_norm_zero_at_critical_scale (h : FiniteFiltrationConfiguration N z n) (h3 : 3 ≤ N.card) (hS : (N.card - 2) * n ≤ isi_100 (linear_relation_space p N z))
    {θ : ℝ≥0} (hθ : (N.card : ℝ) * θ = 2) : isi_100 (linear_relation_space p N fun v => θ • z v) = 0 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  rcases (h.norm a ha ▸ matrix_norm_nonneg (z a) : 0 ≤ n).eq_or_lt with h0 | h0
  · refine le_antisymm ?_ (matrix_norm_nonneg _)
    rw [finite_modification_invariant p N _ a]
    refine (finite_modification_le_sum p N _ a).trans (Finset.sum_eq_zero fun v wed_100 => ?_).le
    rw [gauss_valuation_smul, h.norm v wed_100, ← h0, mul_zero]
  obtain ⟨w, hw⟩ := h.exists_extension_of_box_condition h3 hS
  have h_le_5931 : θ ≤ 1 := by
    have : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
    have : (θ : ℝ) ≤ 1 := by nlinarith [θ.2]
    exact_mod_cast this
  have H := transcendental_submodule_condition p N fun v => θ • z v
  have h₁ := hw.scaled_filtration_pairing_bound_1 h (by omega) h0 h_le_5931 H.fin
  rw [H.eq, hθ, sub_self, zero_mul] at h₁
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _))

theorem FiberDegreeCompatibility.fiber_pairing_bound_1 (hw : FiberDegreeCompatibility N z n w) (h : FiniteFiltrationConfiguration N z n) (h3 : 3 ≤ N.card) {y : BoundedLieFiltration M}
    (hy : 0 ≤ ∑ v ∈ N, matrix_family_bilinear_form (z v) y) : 0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ y) w := by
  have h₁ := (transcendental_submodule_condition p N z).le (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ y) (by rw [TranscendentalParameter.transcendental_parameter_condition, TranscendentalParameter.specialization_relation_vanishes]; exact ENNReal.zero_ne_top)
  rw [TranscendentalParameter.pairing_eq_sum_local_pairings, hw.linear_relation_space_eq_scaled_form h (by omega), matrix_family_bilinear_form_smul_right] at h₁
  have pos : (0 : ℝ) < ((N.card - 2 : ℕ) : ℝ≥0) := by
    rw [NNReal.coe_natCast]; exact Nat.cast_pos.2 (by omega)
  exact nonneg_of_mul_nonneg_right (hy.trans h₁) pos

private theorem FiberDegreeCompatibility.growth_filtration_sum_lower_bound (hw : FiberDegreeCompatibility N z n w) (h : FiniteFiltrationConfiguration N z n) (h3 : 3 ≤ N.card)
    (h0 : ∀ a ∈ N, ∀ b ∈ N, matrix_family_bilinear_form (z a) (z' b) = 0) :
    (N.card - 2) * n ^ 2 ≤ TranscendentalParameter.PolynomialGrowthFiltration N (fun v => z v ⊞₂ z' v) w := by
  rw [← hw.finrank_adjoin_le_card_of_galois_labels, TranscendentalParameter.PolynomialGrowthFiltration, TranscendentalParameter.PolynomialGrowthFiltration]
  refine sub_le_sub_right (Finset.sum_le_sum fun v wed_100 => ?_) _
  have h₁ := hw.fiber_pairing_bound_1 h h3 (y := z' v) (Finset.sum_eq_zero fun a ha => h0 a ha v wed_100).ge
  linarith [TranscendentalParameter.estimate_add_limit_le_translate w v (z v) (z' v)]

theorem FiberDegreeCompatibility.joint_relation_norm_lower_bound (hw : FiberDegreeCompatibility N z n w) (hw' : FiberDegreeCompatibility N z' n' w') (h : FiniteFiltrationConfiguration N z n) (h' : FiniteFiltrationConfiguration N z' n')
    (h3 : 3 ≤ N.card) (h0 : ∀ a ∈ N, ∀ b ∈ N, matrix_family_bilinear_form (z a) (z' b) = 0) :
    ((N.card : ℝ) - 2) ^ 2 * (n ^ 2 + n' ^ 2) ≤ isi_100 (linear_relation_space p N fun v => z v ⊞₂ z' v) ^ 2 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  have hc : (((N.card - 2 : ℕ) : ℝ≥0) : ℝ) = N.card - 2 := by
    rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [← hc]
  refine scaled_square_le_relation_norm_sq (hw.fin.box hw'.fin) _ ?_ ?_
  · have h₁ := TranscendentalParameter.bilinear_form_le_specialization w w' a
    rw [hw.exi_113 ha (h.norm a ha), hw'.exi_113 ha (h'.norm a ha), h0 a ha a ha] at h₁
    rw [norm_add_sq_1, hw.norm, hw'.norm]
    linarith
  · have h₁ := hw.growth_filtration_sum_lower_bound h h3 h0
    have h₂ := hw'.growth_filtration_sum_lower_bound h' h3 fun a ha b hb => (matrix_family_pairing_comm _ _).trans (h0 b hb a ha)
    simp only [binary_sum_comm (z' _)] at h₂
    rw [hc]
    linarith [TranscendentalParameter.growth_superadditive_of_sum N (fun v => z v ⊞₂ z' v) hw.fin hw'.fin]

end Ari_102.PrimeLocalAnalysis
