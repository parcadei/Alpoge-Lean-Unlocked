import P.LocalComponentLifting_M78262
import P.MatrixBoundsOfEntrywiseApprox_M14974
import P.ExistsRightInverseMinorBound_M22128

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open w_arith.Pri_100 (Ari_100 hom_200 weight_pairing_of_twisted_conjugacy eval_append_rename_right finsum_over_fiber_eq_base_add_ite)

section Order
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

private theorem observable_close_smul {δ : ℝ} {x y : (characteristic_locus → Γ) → W.M.F} (h : observable_family_close δ x y) (c : ℝ≥0) :
    observable_family_close (c * δ) (fun E => c • x E) fun E => c • y E := fun E E' hE => by
  rw [← smul_metric_cone_box, ← smul_metric_cone_box, MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left (h E E' hE) c.2

private theorem observable_close_mono {δ δ' : ℝ} {x y : (characteristic_locus → Γ) → W.M.F} (h : observable_family_close δ x y) (hδ : δ ≤ δ') :
    observable_family_close δ' x y :=
  fun E E' hE => (h E E' hE).trans hδ

omit [AddCommGroup Γ] in
private theorem equivariant_filtration_smul {x : (characteristic_locus → Γ) → W.M.F} (hx : EquivariantFiltrationAssignment x) (c : ℝ≥0) : EquivariantFiltrationAssignment fun E => c • x E :=
  ⟨ModularMeasures.frame_smul_equiv hx.eqv c, fun E hE => (hx.preserved_under_nonneg_shift E hE).smul c⟩

variable [NeZero p] [W.IsDense]

private theorem observable_close_of_le_of_close (hT : admissible_pair_prime_residue_condition_1) {b : ℝ} {x y z : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x)
    (hy : EquivariantFiltrationAssignment y)
    (hz : Eqv z) (h : Le x y) (h' : observable_family_close b y z) : observable_family_close (2 * b) x z :=
  comparison_iff_forall_uniformizations.2 fun E' hle_121 => by
    simpa using hT hx hy (hz.exists_base_coordinates_of_galois_stable_line hle_121) (valuation_le_iff_inv_mul_mem_comap.1 h) (comparison_iff_forall_uniformizations.1 h' E' hle_121)

private theorem observable_close_of_close_of_le (hT : admissible_pair_prime_residue_condition_1) {b : ℝ} {x y z : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x)
    (hy : EquivariantFiltrationAssignment y)
    (hz : Eqv z) (h : observable_family_close b x y) (h' : Le y z) : observable_family_close (2 * b) x z :=
  comparison_iff_forall_uniformizations.2 fun E' hle_121 => by
    simpa using hT hx hy (hz.exists_base_coordinates_of_galois_stable_line hle_121) h (comparison_iff_forall_uniformizations.1 (valuation_le_iff_inv_mul_mem_comap.1 h') E' hle_121)

omit [NeZero p] in
private theorem observable_norm_le_sqrt_log_card {x : (characteristic_locus → Γ) → W.M.F} {R : ℝ≥0} (hR : 0 < R) (hx : EquivariantFiltrationAssignment x)
    (h : Le x fun E => R • witt_lift_matrix_condition W E) {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) :
    isi_100 (x E) ≤ R * √(Real.log (Fintype.card Γ)) := by
  have h' : Le (fun E => R⁻¹ • x E) (witt_lift_matrix_condition W) := by
    simpa [smul_smul, inv_mul_cancel₀ hR.ne'] using h.smul R⁻¹
  have key := ModularMeasures.integral_le_sqrt_log_card (equivariant_filtration_smul hx R⁻¹) h' hE
  rw [gauss_valuation_smul] at key
  have hR' : (0 : ℝ) < R := hR
  calc isi_100 (x E) = R * (((R⁻¹ : ℝ≥0) : ℝ) * isi_100 (x E)) := by push_cast; field_simp
    _ ≤ _ := by gcongr
end Order

section RationalUltrascale
variable [Ari_100] {n a : ℕ} {s : Sc}

private theorem ari_101 (h : BoundedAdjointLattice n a s) :
    (10 : ℝ) ^ 6 ≤ hom_200 s ∧ (2 : ℝ) ^ n ≤ s.J ∧ hom_200 s ^ 2 ≤ s.lam ∧ 1 ≤ s.lam ∧ s.lam ^ 530 ≤ s.J ∧
      hom_200 s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam := by
  obtain ⟨hT, dependent_of_height_axioms, hbe, -⟩ := h.ok
  have ht : (10 : ℝ) ^ 6 ≤ hom_200 s := (w_arith.Pri_100.le_threshold_of_le_million le_rfl).trans hT
  have mem_base_of_mem_dvr_localizations : 1 ≤ hom_200 s := le_trans (by norm_num) ht
  have hE : hom_200 s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam :=
    (pow_le_pow_right₀ mem_base_of_mem_dvr_localizations h.exponent).trans dependent_of_height_axioms
  have level_ne_one : 1 ≤ s.lam := (one_le_pow₀ mem_base_of_mem_dvr_localizations).trans hE
  have h_le_2706 : s.lam ^ 530 ≤ s.J := (pow_le_pow_right₀ level_ne_one Ari_100.exponent_lower_bound).trans hbe
  have hl : s.lam ≤ s.lam ^ 530 := le_self_pow₀ level_ne_one (by norm_num)
  refine ⟨ht, ?_, (pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by nlinarith)).trans hE, level_ne_one, h_le_2706, hE⟩
  calc (2 : ℝ) ^ n ≤ hom_200 s ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
    _ ≤ hom_200 s ^ ((12 * a + 12) * (n + 1) + 9) := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by nlinarith)
    _ ≤ s.J := hE.trans (hl.trans h_le_2706)

private theorem encoding_size_of_large_modulus (h : BoundedAdjointLattice n a s) {q : ℕ} [NeZero q] {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X)
    (hq : s.hom_100 n 10 1 ≤ q) : EncodingSizeBounds s n 10 (exists_uniform_adjoint_residual_bound X) := by
  obtain ⟨-, h_le_5821, -, level_ne_one, h_le_2706, -⟩ := ari_101 h
  have blo_104 : 1 ≤ s.J := level_ne_one.trans ((le_self_pow₀ level_ne_one (by norm_num)).trans h_le_2706)
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  have : NeZero ((p.1 : ℕ) ^ n) := ⟨(pow_pos p.1.2.pos n).ne'⟩
  have hbase : s.J ^ (10 * n + 60) ≤ (q : ℝ) := by
    have h1 : (s.hom_100 n 10 1 : ℝ) ≤ q := by exact_mod_cast hq
    refine le_trans ?_ h1
    simp only [Sc.hom_100, Sc.exists_valuation_adapted_coordinates, pow_one]
    push_cast
    have := Nat.le_ceil (s.J ^ ((n + 4) * 10 + 20))
    rw [show (n + 4) * 10 + 20 = 10 * n + 60 by ring] at this ⊢
    linarith
  have hp : ((p.1 : ℕ) : ℝ) ≤ 2 * s.J ^ 10 := p.2.2
  have hpn : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 5 ≤ q := by
    push_cast
    calc ((p.1 : ℕ) : ℝ) ^ n * s.J ^ 5 ≤ (2 * s.J ^ 10) ^ n * s.J ^ 5 := by gcongr
      _ = 2 ^ n * s.J ^ (10 * n + 5) := by ring
      _ ≤ s.J * s.J ^ (10 * n + 5) := by gcongr
      _ = s.J ^ (10 * n + 6) := by ring
      _ ≤ s.J ^ (10 * n + 60) := pow_le_pow_right₀ blo_104 (by omega)
      _ ≤ q := hbase
  have hm : (p.1 : ℕ) ^ n ≤ q := by
    have : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ q :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ blo_104)).trans hpn
    exact_mod_cast this
  obtain ⟨E, hE, -, hτ⟩ := ResidueSums.exists_subquotient_order_hom hm hX (ResidueSums.indep_const_of_loc hX.1)
  refine ⟨E, hE, ?_⟩
  have hrs : derivation_residue_set ((p.1 : ℕ) ^ n) (exists_uniform_adjoint_residual_bound X) = fun ω => ((X ω).val : ZMod ((p.1 : ℕ) ^ n)) :=
    funext fun ω => by simp [derivation_residue_set, exists_uniform_adjoint_residual_bound]
  rw [hrs]
  refine hτ.trans ?_
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have h_le_6234 : (0 : ℝ) < s.J ^ 5 := by positivity
  rw [div_le_iff₀ tan_101, inv_pow]
  have key : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ q / s.J ^ 5 := by rw [le_div_iff₀ h_le_6234]; exact hpn
  have : q / s.J ^ 5 ≤ 2 * (s.J ^ 5)⁻¹ * q := by
    rw [div_eq_inv_mul]
    nlinarith [inv_pos.2 h_le_6234]
  linarith
end RationalUltrascale

section RankLevelSizeBounds

private theorem sqrt_le_of_le_sq {x c : ℝ} (hc : 0 ≤ c) (h : x ≤ c ^ 2) : √x ≤ c :=
  (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hc).le

private theorem sqr_100 {P Θ ε ρ t l J σ e d : ℝ} (ht : 10 ^ 6 ≤ t) (hρ : 1 ≤ ρ)
    (hΘ : 202 * ρ ≤ Θ)
    (hε : 0 < ε) (abv_100 : t ^ 6 ≤ ε ^ 3 * l) (h_le_6533 : 0 ≤ σ) (hσ1 : σ ≤ 1) (h_loc_1065 : σ ^ 2 = t * ε)
    (hP : 1 ≤ P)
    (hl : 40 * ρ * P * t ^ 2 ≤ l) (blo_104 : l ^ 530 ≤ J) (he : e = P * ε * l) (hd : d = P * σ * l) :
    30 ≤ e ∧ 3 * (6 * P * l * t ^ 2) ≤ l ^ 2 ∧ 3 * (3 * P * l ^ 255) ≤ J ∧
    ρ * (6 * (6 * P * l * t ^ 2) + 4 * l * t ^ 2) ≤ l ^ 2 ∧
    ρ * (6 * (3 * P * l ^ 255) + 2 * l ^ 255) ≤ J ∧
    ρ * (6 * (6 * P * l * t ^ 2) + 4 * l * t ^ 2) + l * t ^ 2 + 2 ≤ 6 * (P * Θ) * l * t ^ 2 ∧
    ρ * (6 * (3 * P * l ^ 255) + 2 * l ^ 255) + l ^ 138 ≤ 3 * (P * Θ) * l ^ 255 ∧
    9 * P * ε + 9 * P * ε + (2 * (9 * P * ε) + l⁻¹ ^ 1) +
        (2 * (9 * P * ε) + l⁻¹ ^ 1 + 3 * l⁻¹ ^ 1) ≤
      9 * (P * Θ) * ε ∧
    2 * (9 * P * ε) + l⁻¹ ^ 1 + 2 * l⁻¹ ^ 1 ≤ 9 * (P * Θ) * ε ∧
    2 * (ρ * (6 * d + 2 * √(20 * l * t * (19 * e)))) + 2 * ρ * (12 * e) + 1 + 1 ≤ P * Θ * σ * l ∧
    2 * (ρ * (6 * d + 2 * √(20 * l * t * (19 * e)) + 2 * (12 * e)) + 1 +
      2 * √(6 * ρ * l * t * (ρ * (7 * e) + 2 * ρ * (12 * e) + 5))) ≤ P * Θ * σ * l ∧
    ρ * (7 * e) + 2 * ρ * (12 * e) + 5 ≤ 2 * (P * Θ * ε * l) ∧
    ρ * (7 * e) + 2 * ρ * (12 * e) + 4 ≤ P * Θ * ε * l := by
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := le_trans (by norm_num) ht
  have height_pair_one : 1 ≤ t ^ 2 := one_le_pow₀ mem_base_of_mem_dvr_localizations
  have hP0 : 0 ≤ P := by linarith
  have h_lt_505 : 0 ≤ ρ := by linarith
  have h_le_3767 : 0 ≤ Θ := by linarith
  have h_loc_7013 : t * ε ≤ 1 := by rw [← h_loc_1065]; nlinarith
  have congruent_one_pow : ε ≤ 1 := by nlinarith
  have h_le_8027 : ε ≤ σ := (pow_le_pow_iff_left₀ hε.le h_le_6533 two_ne_zero).1 (by rw [h_loc_1065]; nlinarith)
  have h_loc_11712 : P * t ^ 2 ≤ ρ * P * t ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hρ (by positivity : 0 ≤ P * t ^ 2)]
  have h_loc_654 : ρ * P ≤ ρ * P * t ^ 2 := le_mul_of_one_le_right (by positivity) height_pair_one
  have hA : 1 ≤ ρ * P := one_le_mul_of_one_le_of_one_le hρ hP
  have level_ne_one : 1 ≤ l := by linarith
  have hlo_200 : 0 ≤ l := by linarith
  have h_le_1798 : ε ^ 3 ≤ ε := by
    have : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h_le_70 : t ^ 6 ≤ ε * l := abv_100.trans (mul_le_mul_of_nonneg_right h_le_1798 hlo_200)
  have h_le_409 : 10 ^ 6 ≤ t ^ 6 := le_trans ht (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))
  have h_le_5393 : ε * l ≤ P * (ε * l) := le_mul_of_one_le_left (by linarith) hP
  subst he hd
  have h_le_4211 : 30 ≤ P * ε * l := by linarith
  have hed : P * ε * l ≤ P * σ * l := by gcongr
  have h_le_8221 : 30 ≤ P * σ * l := h_le_4211.trans hed
  have h_le_8658 : l * t * (P * ε * l) ≤ (P * σ * l) ^ 2 := by
    have h_loc_18133 : P ≤ P ^ 2 := by nlinarith
    have : l * t * (P * ε * l) = P * (σ ^ 2 * l ^ 2) := by rw [h_loc_1065]; ring
    rw [this]
    linarith [mul_le_mul_of_nonneg_right h_loc_18133 (by positivity : 0 ≤ σ ^ 2 * l ^ 2)]
  have hlt : 30 * (l * t) ≤ (P * σ * l) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left h_le_4211 (by positivity : 0 ≤ l * t)]
  have hs1 : √(20 * l * t * (19 * (P * ε * l))) ≤ 20 * (P * σ * l) :=
    sqrt_le_of_le_sq (by positivity) (by linarith [sq_nonneg (P * σ * l)])
  have det_eq_weight_two_minor : √(6 * ρ * l * t * (ρ * (7 * (P * ε * l)) + 2 * ρ * (12 * (P * ε * l)) + 5)) ≤
      14 * (ρ * (P * σ * l)) := by
    refine sqrt_le_of_le_sq (by positivity) ?_
    have e1 : 6 * ρ * l * t * (ρ * (7 * (P * ε * l)) + 2 * ρ * (12 * (P * ε * l)) + 5) =
        186 * (ρ ^ 2 * (l * t * (P * ε * l))) + ρ * (30 * (l * t)) := by ring
    rw [e1]
    have f1 := mul_le_mul_of_nonneg_left h_le_8658 (sq_nonneg ρ)
    have f2 := mul_le_mul_of_nonneg_left hlt h_lt_505
    have map_ring_bifiltration_exp_mul_exp : ρ * (P * σ * l) ^ 2 ≤ ρ ^ 2 * (P * σ * l) ^ 2 := by
      have : ρ ≤ ρ ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    linarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg (P * σ * l))]
  have h_loc_11599 : P * σ * l ≤ ρ * (P * σ * l) := le_mul_of_one_le_left (by positivity) hρ
  have h_loc_4956 : ρ * (P * ε * l) ≤ ρ * (P * σ * l) := mul_le_mul_of_nonneg_left hed h_lt_505
  have h_le_3023 : 30 ≤ ρ * (P * ε * l) := h_le_4211.trans (le_mul_of_one_le_left (by positivity) hρ)
  have h_loc_4668 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * σ * l)
  have h_loc_6977 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * ε * l)
  have h_loc_22884 := mul_le_mul_of_nonneg_left hs1 h_lt_505
  have hinv : l⁻¹ ^ 1 ≤ P * ε := by
    rw [pow_one, inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hPε : 0 ≤ P * ε := by positivity
  have h_le_4579 : P * ε ≤ ρ * (P * ε) := le_mul_of_one_le_left hPε hρ
  have hX := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ ρ * (l * t ^ 2))
  have hY := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ ρ * l ^ 255)
  have h_loc_12698 : 1 ≤ l * t ^ 2 := one_le_mul_of_one_le_of_one_le level_ne_one height_pair_one
  have h_le_6509 : 1 ≤ l ^ 255 := one_le_pow₀ level_ne_one
  have h_le_3889 : l ^ 138 ≤ l ^ 255 := pow_le_pow_right₀ level_ne_one (by norm_num)
  have h_le_4079 : l * l ^ 255 ≤ J := by
    calc l * l ^ 255 = l ^ 256 := by ring
      _ ≤ l ^ 530 := pow_le_pow_right₀ level_ne_one (by norm_num)
      _ ≤ J := blo_104
  have h_le_4990 : 0 ≤ ρ * P * t ^ 2 := by positivity
  have h_le_4418 : P ≤ P * t ^ 2 := le_mul_of_one_le_right hP0 height_pair_one
  have h_le_5742 : 18 * P * t ^ 2 ≤ l := by linarith
  have h_le_6587 : 20 * (ρ * P) ≤ l := by linarith
  have h_loc_102 : 9 * P ≤ l := by linarith
  have h_loc_6202 := mul_le_mul_of_nonneg_right h_le_5742 hlo_200
  have hlo_139 := mul_le_mul_of_nonneg_right hl hlo_200
  have h_loc_13293 := mul_le_mul_of_nonneg_right h_le_6587 (by positivity : 0 ≤ l ^ 255)
  have h_loc_7023 := mul_le_mul_of_nonneg_right h_loc_102 (by positivity : 0 ≤ l ^ 255)
  have h_le_5470 := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ l * t ^ 2)
  have h_le_7119 := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ l ^ 255)
  have h_loc_17688 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * (l * t ^ 2))
  have h_loc_3940 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * l ^ 255)
  have h_loc_15992 := mul_le_mul_of_nonneg_right hΘ hPε
  refine ⟨h_le_4211, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by
      linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩
end RankLevelSizeBounds

private theorem abs_residue_representative_le {q : ℕ} [NeZero q] (X : characteristic_locus → ZMod q)
    (ω : characteristic_locus) : |(exists_uniform_adjoint_residual_bound X ω : ℝ)| ≤ q := by
  simp only [exists_uniform_adjoint_residual_bound]
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (ZMod.val_lt _).le

theorem residue_comparison_of_approximation (h_arg_5223 : residue_configuration_condition_1) (h_arg_8180 : finite_residue_condition)
    (h_arg_1070 : residue_sum_bound)
    (hlo_143 : finite_residue_set_condition) (h_arg_7748 : dense_residue_comparison) (h_arg_12049 : residue_distance_comparison)
    (h_arg_11421 : scaled_measure_domination)
    (h_arg_1458 : prime_reduction_compatibility) (h_arg_6705 : admissible_pair_prime_residue_condition_1) (h_arg_7419 : prime_modular_condition_2)
    (h_arg_8420 : exists_residue_approximation_2) (h_arg_9610 : observable_closeness_of_local_subgroup_bounds) (h_arg_1521 : modular_reduction_condition_8) :
        degree_height_successor_step := by
  intro _ A d C n a s _ _ _ 𝒮 T hA hadm k j hkj hjn h1 h0
  obtain ⟨y, h_loc_18099, h_mem_436, hyL⟩ := h1
  obtain ⟨y', h_arg_3383, h_arg_7591, h_arg_12617⟩ := h0
  have finite_residue_type := h_arg_5223 hadm
  obtain ⟨h_le_5827, h_arg_14708, abv_100, hsq, -, -, h_loc_11453, exh_100⟩ := h_arg_8180 hadm
  obtain ⟨ht, -, h_arg_4699, level_ne_one, h_le_2706, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := ari_101 hadm
  have mem_base_of_mem_dvr_localizations : 1 ≤ hom_200 s := le_trans (by norm_num) ht
  have exc_101 : 0 ≤ hom_200 s := by linarith
  have h_loc_4250 : (1 : ℝ) ≤ eventual_branched_fiber_bound n a s := by exact_mod_cast h_le_5827
  have hε : 0 < exi_112 n a s := pow_pos (inv_pos.2 (by linarith)) _
  have h_le_5806 : 1 ≤ local_exponent_sum_sub_correction a s := by linarith
  have h_le_6533 := Real.sqrt_nonneg (hom_200 s * exi_112 n a s)
  have hσ1 : √(hom_200 s * exi_112 n a s) ≤ 1 := by nlinarith [one_le_pow₀ (n := n + 1) h_le_5806]
  have h_loc_1065 : √(hom_200 s * exi_112 n a s) ^ 2 = hom_200 s * exi_112 n a s := Real.sq_sqrt (by positivity)
  have h_ne_zero_180 : (s.height_one_prime_weight : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hn : (n : ℝ) ≤ hom_200 s := (w_arith.Pri_100.le_family_threshold (n : ℝ)).trans hadm.ok.1
  have h_loc_15676 : 40 * (eventual_branched_fiber_bound n a s : ℝ) * local_exponent_sum_sub_correction a s ^ k * hom_200 s ^ 2 ≤ s.lam := by
    have h_loc_1999 : (eventual_branched_fiber_bound n a s : ℝ) = 8 * n * hom_200 s ^ (2 * a) := Real.coe_toNNReal _ (by positivity)
    have hk : local_exponent_sum_sub_correction a s ^ k ≤ hom_200 s ^ ((2 * a + 2) * n) := by
      rw [local_exponent_sum_sub_correction, ← pow_mul]
      exact pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (Nat.mul_le_mul_left _ (by omega))
    have h_loc_10455 : (320 : ℝ) ≤ hom_200 s ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 3)
    rw [h_loc_1999]
    calc 40 * (8 * n * hom_200 s ^ (2 * a)) * local_exponent_sum_sub_correction a s ^ k * hom_200 s ^ 2
        ≤ 40 * (8 * hom_200 s * hom_200 s ^ (2 * a)) * hom_200 s ^ ((2 * a + 2) * n) * hom_200 s ^ 2 := by gcongr
      _ = 320 * hom_200 s ^ (2 * a + (2 * a + 2) * n + 3) := by ring
      _ ≤ hom_200 s ^ 3 * hom_200 s ^ (2 * a + (2 * a + 2) * n + 3) := by gcongr
      _ = hom_200 s ^ (2 * a + (2 * a + 2) * n + 6) := by ring
      _ ≤ hom_200 s ^ ((12 * a + 12) * (n + 1) + 9) := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by nlinarith)
      _ ≤ s.lam := parabolic_lie_automorphism_exp_of_nilpotent_ad
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube, triple_mul_le_cube, continuity_condition_9, h_ne_zero_678, h_le_1824, h_le_14, h_arg_4181, h_loc_20936, h_ne_zero_1115⟩ :=
    sqr_100 (e := local_exponent_sum_sub_correction a s ^ k * exi_112 n a s * s.lam)
        (d := local_exponent_sum_sub_correction a s ^ k * √(hom_200 s * exi_112 n a s) * s.lam) ht h_loc_4250
      h_arg_14708 hε abv_100 h_le_6533 hσ1 h_loc_1065 (one_le_pow₀ h_le_5806) h_loc_15676 h_le_2706 rfl rfl
  rw [← show s.inu_100 1 = s.lam⁻¹ ^ 1 from rfl] at h_ne_zero_678 h_le_1824
  set θ := nonnegative_scale_1 (scale_value n a s) s.height_one_prime_weight with h_arg_9025
  have h7 : ∀ p : TupleClosureAxioms 10 s.J, 7 ≤ (p.1 : ℕ) := fun p => (finite_residue_type p).1.place_mul_norm_pow_le_one
  choose y₄ h_arg_14350 using fun p => h_arg_7748 (W := (𝒮 p).W) θ (h7 p) (h_loc_18099 p) (h_arg_3383 p)
  have hθ : (θ : ℝ) ≤ 2 * s.lam := by
    have hη : 0 ≤ scale_value n a s := add_nonneg (by unfold weight_pairing_of_twisted_conjugacy; positivity) (by positivity)
    rw [h_arg_9025, nonnegative_scale_1, Real.coe_toNNReal', h_ne_zero_180]
    exact max_le (by nlinarith) (by linarith)
  have h_loc_11372 : ∀ {i i' : ℕ}, i ≤ i' → s.hom_100 n 10 i ≤ s.hom_100 n 10 i' := fun h => by
    have hb : 1 ≤ s.exists_valuation_adapted_coordinates n 10 := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by
      have : (1 : ℝ) ≤ s.J := level_ne_one.trans ((le_self_pow₀ level_ne_one (by norm_num)).trans h_le_2706)
      positivity)).ne'
    exact Nat.add_le_add_right (Nat.pow_le_pow_right hb h) 2
  have h_loc_11694 := s.two_le_homogeneous_vanishing_bound n 10 1
  have h_loc_23503 := s.two_le_homogeneous_vanishing_bound n 10 (2 * n + 50 - k)
  have : NeZero (s.hom_100 n 10 1) := ⟨by omega⟩
  have : NeZero (s.hom_100 n 10 (2 * n + 50 - k)) := ⟨by omega⟩
  obtain ⟨B, -, -⟩ := exists_box_of_factorial_bound_ne h_loc_23503 h_loc_11694 (prime_level := 0) (prime_exponent := 1) fun h =>
      Nat.zero_ne_one (congrArg Prod.snd h)
  have hX : siegel_uniformization_1 B.X := ProjectiveKobayashiChain.residue_generator_uniformization h_loc_23503 B.prime_level
  have hY : siegel_uniformization_1 B.Y := ProjectiveKobayashiChain.residue_generator_uniformization h_loc_11694 B.prime_exponent
  have h_le_6370 : siegel_uniformization_1 B.box_residue := hX.prime_power_lift_condition_reindex _
  have h1K : s.hom_100 n 10 1 ≤ s.hom_100 n 10 (2 * n + 50 - k) := h_loc_11372 (by omega)
  obtain ⟨u1, h_arg_3726, h_arg_10500⟩ := hyL (exists_uniform_adjoint_residual_bound B.X) (encoding_size_of_large_modulus hadm hX h1K) (abs_residue_representative_le B.X)
  obtain ⟨u0, h_mem_1626, h_arg_2049⟩ := h_arg_12617 (exists_uniform_adjoint_residual_bound B.Y) (encoding_size_of_large_modulus hadm hY le_rfl)
    fun ω => (abs_residue_representative_le B.Y ω).trans (by exact_mod_cast h_loc_11372 (by omega))
  obtain ⟨u, b, hu, h_loc_13964, h_le_6898⟩ := h_arg_1070 (𝒮 := 𝒮) (k := 2 * n + 50 - k) (j := j) B (θ := θ)
      (y := y) (y₄ := y₄)
    (y' := y') hA hadm (by omega) (by omega) hjn hθ h_arg_3726 h_mem_1626 power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power n1
        (fun p => ⟨h_loc_18099 p, h_arg_3383 p⟩) h_arg_14350 h_arg_10500 h_arg_2049
  have hJ1 : (1 : ℝ) ≤ s.J := level_ne_one.trans ((le_self_pow₀ level_ne_one (by norm_num)).trans h_le_2706)
  have hj1 : j + 1 ≤ n := hjn
  have hK' : 2 * n + 49 - k + 1 = 2 * n + 50 - k := by omega
  have hpn : ∀ p : TupleClosureAxioms 10 s.J, ((p.1 : ℕ) : ℝ) ^ n ≤ 2 * (s.hom_100 n 10 (2 * n + 49 - k) : ℝ) := fun p =>
    (finite_residue_type p).2.2.2.trans (by
      have : (s.hom_100 n 10 1 : ℝ) ≤ s.hom_100 n 10 (2 * n + 49 - k) := by exact_mod_cast h_loc_11372 (by omega)
      linarith only [this, (by positivity : (0 : ℝ) ≤ s.hom_100 n 10 1)])
  have hsize : ∀ p : TupleClosureAxioms 10 s.J, 2 * ((p.1 : ℕ) : ℝ) ^ (j + 1) ≤
      2 * (s.hom_100 n 10 (2 * n + 49 - k) : ℝ) ∧
      2 * (s.hom_100 n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 5 ≤ (s.hom_100 n 10 (2 * n + 50 - k) : ℕ) ∧
      Real.log (s.hom_100 n 10 (2 * n + 50 - k) : ℕ) ≤ s.J := fun p => by
    have hp1 : (1 : ℝ) ≤ (p.1 : ℕ) := by exact_mod_cast (p.1.2.one_lt).le
    refine ⟨?_, ?_, ?_⟩
    · have := (finite_residue_type p).2.2.2
      have h2 : ((p.1 : ℕ) : ℝ) ^ (j + 1) ≤ ((p.1 : ℕ) : ℝ) ^ n := pow_le_pow_right₀ hp1 hj1
      have h3 : (s.hom_100 n 10 1 : ℝ) ≤ s.hom_100 n 10 (2 * n + 49 - k) := by
        exact_mod_cast h_loc_11372 (by omega)
      linarith only [this, h2, h3]
    · have := h_loc_11453 (2 * n + 49 - k)
      rw [hK'] at this
      calc 2 * (s.hom_100 n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 5 ≤
            2 * (s.hom_100 n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 45 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ1 (by norm_num)) (by positivity)
        _ ≤ _ := this
    · have hle : (s.hom_100 n 10 (2 * n + 50 - k) : ℝ) ≤ (size n s 0 : ℕ) := by
        exact_mod_cast h_loc_11372 (by omega)
      have hpos : (0 : ℝ) < s.hom_100 n 10 (2 * n + 50 - k) := by
        exact_mod_cast (by omega : 0 < s.hom_100 n 10 (2 * n + 50 - k))
      have hlo_200 : 0 ≤ Real.log (size n s 0 : ℕ) := Real.log_nonneg (by
        exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (s.two_le_homogeneous_vanishing_bound n 10 (3 * n + 51 - 0)))
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
      have h_le_4776 : s.lam ≤ s.J := (le_self_pow₀ level_ne_one (by norm_num)).trans h_le_2706
      calc Real.log (s.hom_100 n 10 (2 * n + 50 - k) : ℕ) ≤ Real.log (size n s 0 : ℕ) :=
            Real.log_le_log hpos hle
        _ ≤ 400 * n * Real.log (size n s 0 : ℕ) :=
            le_mul_of_one_le_left hlo_200 (by linarith only [hn1])
        _ ≤ s.J := by linarith only [exh_100, h_arg_4699, h_le_4776]
  have h_loc_18015 : ∀ p, Moc_100 B.box_residue id (b p) (j + 1) (2 * (s.hom_100 n 10 (2 * n + 49 - k) : ℝ)) s.J :=
      fun p =>
    ⟨h_le_6370.1, h_le_6370, h_loc_13964 p, hsize p⟩
  have h_loc_2717 : ∀ p, Moc_100 B.box_residue id (eventual_branched_fiber_bound n a s • b p) (j + 1)
      (2 * (s.hom_100 n 10 (2 * n + 49 - k) : ℝ)) s.J := fun p =>
    ⟨h_le_6370.1, h_le_6370, ModularMeasures.bounded_and_zero_smul (h_loc_13964 p) _, hsize p⟩
  have h_loc_17415 := fun p (hp : ∀ E : characteristic_locus → ZMod ((p.1 : ℕ) ^ n), siegel_uniformization_1 E →
      thi_100 (fun ω => E ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound B.box_residue) ω) ≤ s.J⁻¹ ^ 4 / 2 →
      dist (b p) ((y₄ p).up n E) ≤ 12 * (local_exponent_sum_sub_correction a s ^ k * exi_112 n a s * s.lam)) =>
    h_arg_7419 (eventual_branched_fiber_bound n a s) (finite_residue_type p).1 hj1 (h_loc_18015 p) (h_arg_14350 p).1 (hpn p) hp
  choose Y h_le_4947 using fun p => h_arg_8420 (W := (𝒮 p).W) s.height_one_prime_weight (h_loc_2717 p)
  have h_loc_22551 : hol_101 (2 * (9 * local_exponent_sum_sub_correction a s ^ k * exi_112 n a s) + s.inu_100 1) fun p =>
      dist (A.map_105 p.1 (eventual_branched_fiber_bound n a s • u)) ((𝒮 p).exi_102 (eventual_branched_fiber_bound n a s • b p)) ≤
        eventual_branched_fiber_bound n a s * (7 * (local_exponent_sum_sub_correction a s ^ k * exi_112 n a s * s.lam)) ∧
      EquivariantAnalyticProjection B.box_residue id (eventual_branched_fiber_bound n a s • b p) (j + 1) (2 * (s.hom_100 n 10 (2 * n + 49 - k) : ℝ)) s.J
        (2 * eventual_branched_fiber_bound n a s * (12 * (local_exponent_sum_sub_correction a s ^ k * exi_112 n a s * s.lam))) :=
    h_le_6898.mono le_rfl fun p hp => ⟨by
      rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, EquivariantResidueModel.map_nnreal_smul, MetricCone.dist_smul_smul]
      exact mul_le_mul_of_nonneg_left hp.1 (eventual_branched_fiber_bound n a s).2, (h_loc_17415 p hp.2.2).1⟩
  obtain ⟨h_arg_14348, h_arg_10374⟩ := hlo_143 (𝒮 := 𝒮) (k := 2 * n + 49 - k) (j := j + 1)
      (Q := s.hom_100 n 10 (2 * n + 50 - k))
    (Z := B.box_residue) (x := id) (v := eventual_branched_fiber_bound n a s • u) (b := fun p => eventual_branched_fiber_bound n a s • b p) (Y := Y) hA hadm
        (by omega) (by omega)
    hj1 (h_loc_11372 (by omega)) (hu.smul hA _) eight_mul_sq_le_add_three_cube mixed_sum_le_cube h_loc_2717 h_le_4947 h_loc_22551
  refine ⟨Y, fun p => (h_le_4947 p).1, ?_, fun V hV h_le_2148 => ?_⟩
  swap
  · rw [show 2 * n + 50 - (k + 1) = 2 * n + 49 - k by omega] at h_le_2148
    obtain ⟨w, hw, h_le_1649⟩ := h_arg_10374 V hV h_le_2148
    rw [pow_succ (local_exponent_sum_sub_correction a s) k]
    exact ⟨w, hw.mono triple_mul_le_cube continuity_condition_9, h_le_1649.mono h_le_1824 h_ne_zero_1115⟩
  rw [pow_succ (local_exponent_sum_sub_correction a s) k, Nat.add_sub_add_right]
  refine (((h_mem_436.eve_100 h_arg_7591).eve_100 h_le_6898).eve_100 h_arg_14348).mono h_ne_zero_678 fun p ⟨⟨⟨H1, H0⟩, Hc⟩, Hp⟩ =>
      ⟨?_, ?_, fun E hE => (Hp E hE).trans h_loc_20936⟩
  ·
    obtain ⟨rational_to_complex_linear, h_loc_433, h_arg_5189⟩ := h_arg_11421 (L := T.low p) (finite_residue_type p).1 (finite_residue_type p).2.2.1
        (finite_residue_type p).2.1 h_le_5827 rfl hjn
    have h_loc_16287 := (h_arg_12049 (h7 p) h_loc_433 (h_loc_18099 p) (h_arg_3383 p) (h_arg_14350 p) exc_101 Hc.2.1).1 H1.1 H0.1
    have r := equivariant_filtration_smul h_loc_433.equivariant_filtration_assignment_of_approx.1 s.height_one_prime_weight
    have differential_height_reduction := observable_close_of_le_of_close h_arg_6705 r.eqv (equivariant_filtration_smul h_loc_433.equivariant_filtration_assignment_of_approx.2.2 _)
      (ModularMeasures.frame_smul_equiv (h_arg_14350 p).1 _) h_arg_5189 (observable_close_smul h_loc_16287 (eventual_branched_fiber_bound n a s))
    have lm := h_arg_9610 (finite_residue_type p).1 hj1 (h_loc_2717 p) (h_le_4947 p) r (h_loc_433.le.1.smul s.height_one_prime_weight)
      ((h_loc_17415 p Hc.2.2).2.1 _ _ r.eqv (h_loc_433.le.1.smul s.height_one_prime_weight) differential_height_reduction)
    exact observable_close_mono lm (by rw [h_ne_zero_180]; exact h_le_14)
  ·
    obtain ⟨exponents, h_mem_2319, h_arg_3263, h_arg_5775⟩ := h_arg_1458 (L := T.high p) (i := j - k) (j := j) (finite_residue_type p).1
        (finite_residue_type p).2.2.1 h_le_5827
      (Nat.sub_le j k) hjn
    have h_loc_6947 := H1.2.1
    rw [show j + 1 - k = j - k + 1 by omega] at h_loc_6947
    have analytic_polynomial_criterion_of_reduction := (h_arg_12049 (h7 p) h_mem_2319 (h_loc_18099 p) (h_arg_3383 p) (h_arg_14350 p) exc_101 Hc.2.1).2 h_loc_6947 H0.2.1
    have hR : (0 : ℝ≥0) < nonnegative_scale_3 (scale_value n a s) s.height_one_prime_weight :=
      lt_of_lt_of_le (by rw [← NNReal.coe_pos, h_ne_zero_180]; linarith) (finite_residue_type p).1.le.2.1
    have hcard : √(Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ (j + 1))))) ≤ hom_200 s := by
      refine sqrt_le_of_le_sq exc_101 ?_
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have hp0 : 0 ≤ Real.log ((p.1 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (p.1.2.one_lt).le)
      have h_loc_24529 : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj1
      exact (mul_le_mul_of_nonneg_right h_loc_24529 hp0).trans (finite_residue_type p).1.exists_uniform_residue_bound.1
    have h_loc_6445 : ∀ E : characteristic_locus → ZMod ((p.1 : ℕ) ^ (j + 1)), siegel_uniformization_1 E →
        isi_100 (eventual_branched_fiber_bound n a s • exponents E) ≤ 2 * eventual_branched_fiber_bound n a s * s.height_one_prime_weight * hom_200 s := fun E hE => by
      rw [gauss_valuation_smul, h_ne_zero_180]
      have h1 := observable_norm_le_sqrt_log_card hR h_mem_2319.equivariant_filtration_assignment_of_approx.2.2 h_mem_2319.le.2.2 hE
      have h2 : (nonnegative_scale_3 (scale_value n a s) s.height_one_prime_weight : ℝ) ≤ 2 * s.lam := by
        rw [← h_ne_zero_180]; exact_mod_cast (finite_residue_type p).1.le.2.2
      have h3 : isi_100 (exponents E) ≤ 2 * s.lam * hom_200 s :=
        h1.trans (mul_le_mul h2 hcard (Real.sqrt_nonneg _) (by linarith))
      calc (eventual_branched_fiber_bound n a s : ℝ) * isi_100 (exponents E) ≤ eventual_branched_fiber_bound n a s * (2 * s.lam * hom_200 s) :=
            mul_le_mul_of_nonneg_left h3 (eventual_branched_fiber_bound n a s).2
        _ = _ := by ring
    have h_loc_19965 := h_arg_1521 (finite_residue_type p).1 hj1 (h_loc_2717 p) (h_le_4947 p) (equivariant_filtration_smul h_mem_2319.equivariant_filtration_assignment_of_approx.2.2 _) h_le_5827 h_loc_6445 h_arg_3263
      ((h_loc_17415 p Hc.2.2).2.2 exponents _ analytic_polynomial_criterion_of_reduction) Hp
    have hz : EquivariantFiltrationAssignment (compare_local_measure_profiles (T.high p) (j - k) (j + 1)) := by
      rcases Nat.eq_zero_or_pos (j - k) with h | h
      · rw [h]
        exact ((T.high p).good (j + 1)).equivariant_filtration_assignment_of_approx
      · obtain ⟨i, hi⟩ : ∃ i, j - k = i + 1 := ⟨j - k - 1, by omega⟩
        rw [hi]
        exact (h_arg_1458 (L := T.high p) (i := i) (j := j) (finite_residue_type p).1 (finite_residue_type p).2.2.1 h_le_5827
            (by omega) hjn).choose_spec.1.equivariant_filtration_assignment_of_approx.1
    have valuation_sum_mul_le_1 := observable_close_of_close_of_le h_arg_6705 (h_le_4947 p).1 h_arg_3263 (ModularMeasures.frame_smul_equiv hz.eqv _) h_loc_19965 h_arg_5775
    exact observable_close_mono valuation_sum_mul_le_1 (by rw [h_ne_zero_180]; exact h_arg_4181)

end w_arith.E.PrimePowerResidues
