module

public import P.AdjointSubEqSmulImaginaryUnit_M90368
public import P.FiniteFiberMapEqModification_M81457

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N T : Finset (OnePoint K)} {z z' : OnePoint K → BoundedLieFiltration M} {n n' : ℝ} {w w' : scalar_extension_condition_1 p M}

structure FiniteFiltrationConfiguration (N : Finset (OnePoint K)) (z : OnePoint K → BoundedLieFiltration M) (n : ℝ) : Prop where
  adj_100 : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → Mri_100.compatible_ring_filtrations (z a) (z b)
  norm : ∀ a ∈ N, isi_100 (z a) = n
omit [Infinite K] in
theorem FiniteFiltrationConfiguration.mono (h : FiniteFiltrationConfiguration N z n) (hT : T ⊆ N) : FiniteFiltrationConfiguration T z n :=
  ⟨fun a ha b hb hab => h.adj_100 a (hT ha) b (hT hb) hab, fun a ha => h.norm a (hT ha)⟩

omit [Infinite K] in
private theorem filtration_level_nonneg_1 (h : FiniteFiltrationConfiguration N z n) (hN : N.Nonempty) : 0 ≤ n := by
  obtain ⟨a, ha⟩ := hN
  exact h.norm a ha ▸ matrix_norm_nonneg _

private theorem centered_weight_growth_filtration (ξ : scalar_extension_condition_1 p M) : TranscendentalParameter.PolynomialGrowthFiltration N z ξ = ∑ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight v (z v) ξ - ξ.coefficient_bound_of_algebraic_independence := rfl

theorem pair_estimate_le_coefficient_bound {a b : OnePoint K} (hab : a ≠ b) {x y : BoundedLieFiltration M} (h : Mri_100.compatible_ring_filtrations x y)
    {ξ : scalar_extension_condition_1 p M} (hξ : ξ.transcendental_parameter_condition) : TranscendentalParameter.estimate_of_single_depth_weight a x ξ + TranscendentalParameter.estimate_of_single_depth_weight b y ξ ≤ ξ.coefficient_bound_of_algebraic_independence := by
  have key := marked_fiber_dichotomy_of_val_le_two p hab x y hξ
  have h0 : TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) (0 : BoundedLieFiltration M) = 0 := by
    rw [← gauge_eq_zero_iff, ← TranscendentalParameter.integrality_invariant_under_modification_1 _ OnePoint.infty, TranscendentalParameter.recover_lattice_coordinate, prime_local_map_zero]
  rw [show x ⊞₂ y = 0 from h, h0, bilinear_form_zero_right] at key
  linarith

theorem depth_weight_le_mul_norm (s : OnePoint K) (x : BoundedLieFiltration M) (ξ : scalar_extension_condition_1 p M) : TranscendentalParameter.estimate_of_single_depth_weight s x ξ ≤ isi_100 x * isi_100 ξ :=
  (TranscendentalParameter.depth_weight_le_pairing ξ s x).trans <| (le_abs_self _).trans <|
    (abs_bilinear_form_le_1 x (ξ.exi_113 s)).trans_eq (by rw [TranscendentalParameter.integrality_invariant_under_modification_1])

theorem coefficient_bound_smul (a : ℝ≥0) (ξ : scalar_extension_condition_1 p M) : TranscendentalParameter.coefficient_bound_of_algebraic_independence (a • ξ) = a * ξ.coefficient_bound_of_algebraic_independence := by
  unfold TranscendentalParameter.coefficient_bound_of_algebraic_independence
  rw [TranscendentalParameter.differential_operator_smul, ENNReal.toReal_mul, ENNReal.coe_toReal]

private theorem FiniteFiltrationConfiguration.adjoint_translation_comparison (h : FiniteFiltrationConfiguration N z n) {v} (wed_100 : v ∈ N) (ξ : scalar_extension_condition_1 p M) :
    TranscendentalParameter.estimate_of_single_depth_weight v (z v) ξ ≤ n * isi_100 ξ := h.norm v wed_100 ▸ depth_weight_le_mul_norm v (z v) ξ

open Classical in
private theorem FiniteFiltrationConfiguration.bound_of_disjoint_prime_supports (h : FiniteFiltrationConfiguration N z n) {a b} (ha : a ∈ N) (hb : b ∈ N) (hab : a ≠ b) :
    isi_100 (linear_relation_space p N z) ^ 2 + ∑ v ∈ (N.erase a).erase b, (n * isi_100 (linear_relation_space p N z) -
      TranscendentalParameter.estimate_of_single_depth_weight v (z v) (linear_relation_space p N z)) ≤ (N.card - 2) * n * isi_100 (linear_relation_space p N z) ∧
    ∀ v ∈ (N.erase a).erase b, 0 ≤ n * isi_100 (linear_relation_space p N z) - TranscendentalParameter.estimate_of_single_depth_weight v (z v) (linear_relation_space p N z) := by
  have H := transcendental_submodule_condition p N z
  have hb' : b ∈ N.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have h1 := Finset.add_sum_erase N (fun v => TranscendentalParameter.estimate_of_single_depth_weight v (z v) (linear_relation_space p N z)) ha
  have h2 := Finset.add_sum_erase (N.erase a) (fun v => TranscendentalParameter.estimate_of_single_depth_weight v (z v) (linear_relation_space p N z)) hb'
  have h3 := pair_estimate_le_coefficient_bound hab (h.adj_100 a ha b hb hab) H.fin
  have heq := H.eq
  refine ⟨?_, fun v wed_100 => sub_nonneg.2 (h.adjoint_translation_comparison (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_erase wed_100)) _)⟩
  rw [centered_weight_growth_filtration] at heq
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hb',
    Finset.card_erase_of_mem ha]
  push_cast [Nat.sub_sub, Nat.cast_sub (Finset.one_lt_card.2 ⟨a, ha, b, hb, hab⟩)]
  linarith

theorem FiniteFiltrationConfiguration.weighted_pair_congr (h : FiniteFiltrationConfiguration N z n) (h2 : 2 ≤ N.card) :
    isi_100 (linear_relation_space p N z) ≤ (N.card - 2) * n := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
  have hn := filtration_level_nonneg_1 h ⟨a, ha⟩
  have := h.bound_of_disjoint_prime_supports ha hb hab
  have := Finset.sum_nonneg this.2
  have hk : (2 : ℝ) ≤ N.card := by exact_mod_cast h2
  by_contra! hc
  nlinarith [mul_lt_mul_of_pos_right hc (lt_of_le_of_lt (mul_nonneg (by linarith) hn) hc)]

structure FiberDegreeCompatibility (N : Finset (OnePoint K)) (z : OnePoint K → BoundedLieFiltration M) (n : ℝ) (w : scalar_extension_condition_1 p M) :
    Prop where
  fin : w.transcendental_parameter_condition
  norm : isi_100 w = n
  con : ∀ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight v (z v) w = n ^ 2
  dg : w.coefficient_bound_of_algebraic_independence = 2 * n ^ 2
theorem FiberDegreeCompatibility.mono (h : FiberDegreeCompatibility N z n w) (hT : T ⊆ N) : FiberDegreeCompatibility T z n w :=
  ⟨h.fin, h.norm, fun v wed_100 => h.con v (hT wed_100), h.dg⟩

theorem FiberDegreeCompatibility.finrank_adjoin_le_card_of_galois_labels (h : FiberDegreeCompatibility N z n w) : TranscendentalParameter.PolynomialGrowthFiltration N z w = (N.card - 2) * n ^ 2 := by
  rw [centered_weight_growth_filtration, Finset.sum_congr rfl h.con, Finset.sum_const, nsmul_eq_mul, h.dg]
  ring

theorem FiberDegreeCompatibility.exi_113 (h : FiberDegreeCompatibility N z n w) {v} (wed_100 : v ∈ N) (hn : isi_100 (z v) = n) :
    w.exi_113 v = z v := by
  have h1 : n ^ 2 ≤ matrix_family_bilinear_form (z v) (w.exi_113 v) := h.con v wed_100 ▸ TranscendentalParameter.depth_weight_le_pairing w v (z v)
  have hd := dist_sq_eq_symm_integral (w.exi_113 v) (z v)
  rw [TranscendentalParameter.integrality_invariant_under_modification_1, h.norm, hn, matrix_family_pairing_comm] at hd
  exact dist_le_zero.1 (by nlinarith)

private theorem coe_nnreal_nat_sub_two {k : ℕ} (h2 : 2 ≤ k) : (((k - 2 : ℕ) : ℝ≥0) : ℝ) = k - 2 := by
  rw [NNReal.coe_natCast, Nat.cast_sub h2]
  norm_num

private theorem FiniteFiltrationConfiguration.local_weight_eq_mul_of_rank_eq (h : FiniteFiltrationConfiguration N z n) (h3 : 3 ≤ N.card)
    (hS : isi_100 (linear_relation_space p N z) = (N.card - 2) * n) {v} (wed_100 : v ∈ N) :
    TranscendentalParameter.estimate_of_single_depth_weight v (z v) (linear_relation_space p N z) = n * isi_100 (linear_relation_space p N z) := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Finset.one_lt_card.1 (by rw [Finset.card_erase_of_mem wed_100]; omega : 1 < (N.erase v).card)
  have h_loc_17048 : v ∈ (N.erase a).erase b := Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hb).symm,
    Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase ha).symm, wed_100⟩⟩
  obtain ⟨h1, h2⟩ := h.bound_of_disjoint_prime_supports (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab
  have e : isi_100 (linear_relation_space p N z) ^ 2 = (N.card - 2) * n * isi_100 (linear_relation_space p N z) := by rw [hS]; ring
  have := (Finset.sum_eq_zero_iff_of_nonneg h2).1 (by linarith [Finset.sum_nonneg h2]) v h_loc_17048
  linarith

theorem FiniteFiltrationConfiguration.exists_extension_of_box_condition (h : FiniteFiltrationConfiguration N z n) (h3 : 3 ≤ N.card)
    (hS : (N.card - 2) * n ≤ isi_100 (linear_relation_space p N z)) : ∃ w : scalar_extension_condition_1 p M, FiberDegreeCompatibility N z n w := by
  have H := transcendental_submodule_condition p N z
  have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
  have hnorm := le_antisymm (h.weighted_pair_congr (by omega)) hS
  have con_105 : (linear_relation_space p N z).coefficient_bound_of_algebraic_independence = 2 * (n * isi_100 (linear_relation_space p N z)) := by
    have heq := H.eq
    rw [centered_weight_growth_filtration, Finset.sum_congr rfl fun v wed_100 => h.local_weight_eq_mul_of_rank_eq h3 hnorm wed_100, Finset.sum_const,
      nsmul_eq_mul, hnorm] at heq
    rw [hnorm]
    nlinarith
  have hc : (N.card : ℝ) - 2 ≠ 0 := by linarith
  refine ⟨((N.card - 2 : ℕ) : ℝ≥0)⁻¹ • linear_relation_space p N z, H.fin.smul _, ?_, fun v wed_100 => ?_, ?_⟩
  on_goal 1 => rw [gauss_valuation_smul]
  on_goal 2 => rw [TranscendentalParameter.single_depth_weight_smul, h.local_weight_eq_mul_of_rank_eq h3 hnorm wed_100]
  on_goal 3 => rw [coefficient_bound_smul, con_105]
  all_goals rw [hnorm, NNReal.coe_inv, coe_nnreal_nat_sub_two (by omega)]; field_simp

theorem scaled_square_le_relation_norm_sq {ξ : scalar_extension_condition_1 p M} (hξ : ξ.transcendental_parameter_condition) (c : ℝ≥0) {r : ℝ} (h₁ : isi_100 ξ ^ 2 ≤ r)
    (h₂ : c * r ≤ TranscendentalParameter.PolynomialGrowthFiltration N z ξ) : c ^ 2 * r ≤ isi_100 (linear_relation_space p N z) ^ 2 := by
  have H := (transcendental_submodule_condition p N z).growth_sub_sq_le_sub_dist_sq (hξ.smul c)
  rw [TranscendentalParameter.polynomial_growth_smul, gauss_valuation_smul] at H
  nlinarith [sq_nonneg (dist (c • ξ) (linear_relation_space p N z)), mul_le_mul_of_nonneg_left h₂ c.2,
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg (c : ℝ))]

theorem FiberDegreeCompatibility.linear_relation_space_eq_scaled_form (hw : FiberDegreeCompatibility N z n w) (h : FiniteFiltrationConfiguration N z n) (h2 : 2 ≤ N.card) :
    linear_relation_space p N z = ((N.card - 2 : ℕ) : ℝ≥0) • w := by
  refine ((transcendental_submodule_condition p N z).eq_of_le_of_coatom (hw.fin.smul _) ?_).symm
  rw [TranscendentalParameter.polynomial_growth_smul, gauss_valuation_smul, hw.finrank_adjoin_le_card_of_galois_labels, hw.norm, coe_nnreal_nat_sub_two h2]
  nlinarith [pow_le_pow_left₀ (matrix_norm_nonneg _) (h.weighted_pair_congr h2) 2]

theorem FiberDegreeCompatibility.difference_eq_sum_self_pairings (hw : FiberDegreeCompatibility N z n w) {v} (wed_100 : v ∈ N) (hn : isi_100 (z v) = n) (h0 : 0 < n)
    {θ : ℝ≥0} (hθ : θ ≤ 1) (η : scalar_extension_condition_1 p M) :
    (1 - θ) * matrix_family_bilinear_form w η ≤ TranscendentalParameter.estimate_of_single_depth_weight v (z v) η - TranscendentalParameter.estimate_of_single_depth_weight v (θ • z v) η := by
  have h_loc_10794 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have hdist : dist (θ • z v) (z v) = (1 - θ) * n := by
    have hd := dist_sq_eq_symm_integral (θ • z v) (z v)
    rw [gauss_valuation_smul, hn, bilinear_form_smul_left, pairing_self_eq_norm_sq, hn] at hd
    exact (pow_left_inj₀ dist_nonneg (by nlinarith [θ.2]) two_ne_zero).1 (by rw [hd]; ring)
  have h_loc_18716 : TranscendentalParameter.estimate_of_single_depth_weight v (θ • z v) w ≤ θ * n ^ 2 := (TranscendentalParameter.depth_weight_le_pairing w v _).trans_eq <| by
    rw [hw.exi_113 wed_100 hn, bilinear_form_smul_left, pairing_self_eq_norm_sq, hn]
  have h_mem_2089 := TranscendentalParameter.recursive_weight_estimate (ξ := w) (η := η) (s := v) (z := θ • z v) (z' := z v) (by
    rw [hdist, hw.norm, hw.con v wed_100]
    nlinarith)
  rw [hdist, hw.norm] at h_mem_2089
  exact le_of_mul_le_mul_left (by linarith) h0

theorem FiberDegreeCompatibility.scaled_filtration_pairing_bound_1 (hw : FiberDegreeCompatibility N z n w) (h : FiniteFiltrationConfiguration N z n) (h2 : 2 ≤ N.card)
    (h0 : 0 < n) {θ : ℝ≥0} (hθ : θ ≤ 1) {η : scalar_extension_condition_1 p M} (hη : η.transcendental_parameter_condition) :
    TranscendentalParameter.PolynomialGrowthFiltration N (fun v => θ • z v) η ≤ (N.card * θ - 2) * matrix_family_bilinear_form w η := by
  have hle := (transcendental_submodule_condition p N z).le η hη
  rw [hw.linear_relation_space_eq_scaled_form h h2, matrix_family_bilinear_form_smul_right, coe_nnreal_nat_sub_two h2, matrix_family_pairing_comm] at hle
  have hsum := Finset.sum_le_sum fun v (wed_100 : v ∈ N) => hw.difference_eq_sum_self_pairings wed_100 (h.norm v wed_100) h0 hθ η
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  rw [centered_weight_growth_filtration] at hle ⊢
  nlinarith

theorem FiniteFiltrationConfiguration.relation_norm_zero_at_critical_scale (h : FiniteFiltrationConfiguration N z n) (h3 : 3 ≤ N.card)
    (hS : (N.card - 2) * n ≤ isi_100 (linear_relation_space p N z)) {θ : ℝ≥0} (hθ : (N.card : ℝ) * θ = 2) :
    isi_100 (linear_relation_space p N fun v => θ • z v) = 0 := by
  have H := transcendental_submodule_condition p N fun v => θ • z v
  have exists_weighted_homogeneous_monic_relation : TranscendentalParameter.PolynomialGrowthFiltration N (fun v => θ • z v) (linear_relation_space p N fun v => θ • z v) ≤ 0 := by
    rcases (filtration_level_nonneg_1 h (Finset.card_pos.1 (by omega))).lt_or_eq with hpos | house_zero_2
    · obtain ⟨w, hw⟩ := h.exists_extension_of_box_condition h3 hS
      have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
      have := hw.scaled_filtration_pairing_bound_1 h (by omega) hpos (θ := θ)
        (by rw [← NNReal.coe_le_coe]; push_cast; nlinarith [θ.2]) H.fin
      rwa [hθ, sub_self, zero_mul] at this
    · rw [centered_weight_growth_filtration, sub_nonpos]
      exact (Finset.sum_nonpos fun v wed_100 => by
        simpa [gauss_valuation_smul, h.norm v wed_100, ← house_zero_2] using
          depth_weight_le_mul_norm v (θ • z v) (linear_relation_space p N fun v => θ • z v)).trans
        ENNReal.toReal_nonneg
  rw [H.eq] at exists_weighted_homogeneous_monic_relation
  nlinarith [matrix_norm_nonneg (linear_relation_space p N fun v => θ • z v)]

theorem FiberDegreeCompatibility.fiber_pairing_bound_1 (hw : FiberDegreeCompatibility N z n w) (h : FiniteFiltrationConfiguration N z n) (h3 : 3 ≤ N.card)
    {y : BoundedLieFiltration M} (hy : 0 ≤ ∑ v ∈ N, matrix_family_bilinear_form (z v) y) : 0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ y) w := by
  have hle := (transcendental_submodule_condition p N z).le (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) y) (by simp [TranscendentalParameter.transcendental_parameter_condition, TranscendentalParameter.specialization_relation_vanishes])
  rw [TranscendentalParameter.pairing_eq_sum_local_pairings, hw.linear_relation_space_eq_scaled_form h (by omega), matrix_family_bilinear_form_smul_right, coe_nnreal_nat_sub_two (by omega)] at hle
  have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
  nlinarith

private theorem FiberDegreeCompatibility.growth_filtration_sum_lower_bound (hw : FiberDegreeCompatibility N z n w) (h : FiniteFiltrationConfiguration N z n) (h3 : 3 ≤ N.card)
    (h0 : ∀ a ∈ N, ∀ b ∈ N, matrix_family_bilinear_form (z a) (z' b) = 0) :
    (N.card - 2) * n ^ 2 ≤ TranscendentalParameter.PolynomialGrowthFiltration N (fun v => z v ⊞₂ z' v) w := by
  have hsum : ∑ v ∈ N, n ^ 2 ≤ ∑ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight v (z v ⊞₂ z' v) w :=
    Finset.sum_le_sum fun v wed_100 => by
      linarith [hw.con v wed_100, TranscendentalParameter.estimate_add_limit_le_translate (ξ := w) (s := v) (z := z v) (z' := z' v),
        hw.fiber_pairing_bound_1 h h3 (Finset.sum_eq_zero fun a ha => h0 a ha v wed_100).ge]
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  rw [centered_weight_growth_filtration, hw.dg]
  linarith

theorem FiberDegreeCompatibility.joint_relation_norm_lower_bound (hw : FiberDegreeCompatibility N z n w) (hw' : FiberDegreeCompatibility N z' n' w') (h : FiniteFiltrationConfiguration N z n)
    (h' : FiniteFiltrationConfiguration N z' n') (h3 : 3 ≤ N.card) (h0 : ∀ a ∈ N, ∀ b ∈ N, matrix_family_bilinear_form (z a) (z' b) = 0) :
    ((N.card : ℝ) - 2) ^ 2 * (n ^ 2 + n' ^ 2) ≤ isi_100 (linear_relation_space p N fun v => z v ⊞₂ z' v) ^ 2 := by
  obtain ⟨a, ha⟩ : N.Nonempty := Finset.card_pos.1 (by omega)
  have hd := hw.growth_filtration_sum_lower_bound h h3 h0
  have hd' := hw'.growth_filtration_sum_lower_bound (z' := z) h' h3 fun a ha b hb =>
    (matrix_family_pairing_comm _ _).trans (h0 b hb a ha)
  simp only [binary_sum_comm (z' _)] at hd'
  have hsup := TranscendentalParameter.growth_superadditive_of_sum N (fun v => z v ⊞₂ z' v) hw.fin hw'.fin
  have hip : matrix_family_bilinear_form w w' ≤ 0 := by
    have := TranscendentalParameter.bilinear_form_le_specialization w w' a
    rwa [hw.exi_113 ha (h.norm a ha), hw'.exi_113 ha (h'.norm a ha), h0 a ha a ha] at this
  have hnorm : isi_100 (w ⊞₂ w') ^ 2 ≤ n ^ 2 + n' ^ 2 := by
    rw [norm_add_sq_1, hw.norm, hw'.norm]
    linarith
  have key := scaled_square_le_relation_norm_sq (hw.fin.box hw'.fin) ((N.card - 2 : ℕ) : ℝ≥0) hnorm
    (by rw [coe_nnreal_nat_sub_two (by omega)]; linarith)
  rwa [coe_nnreal_nat_sub_two (by omega)] at key

end Ari_102.PrimeLocalAnalysis
