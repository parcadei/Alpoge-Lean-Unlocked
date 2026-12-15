module
public import P.TendstoOfFlatValuationTransfer_M15198
public import P.BoxApproximationBound_M48670

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
open MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ} (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀)

theorem supported_rational_lift_mono {s : Sc} {𝒮 : Inv_100 A n C₀ s} {j : ℕ} {B : modular_scale_family s n C₀ j} {G : A.M.F} {ε ε' D : ℝ}
    (h : SupportedRationalLift d 𝒮 B G ε D) (hε : ε ≤ ε') : SupportedRationalLift d 𝒮 B G ε' D :=
  ⟨h.rat, h.lift.mono hε hε, h.off⟩

theorem shadow_approximation_mono_1 {s : Sc} (hs : CountingScaleBounds s) {𝒮 : Inv_100 A n C₀ s} {j : ℕ} {B : modular_scale_family s n C₀ j}
    {y : A.M.F} {R R' D D' ε ε' : ℝ} (h : RationalShadowApproximation d 𝒮 B y R D ε) (hR : R ≤ R') (hD : D ≤ D')
    (hε : ε ≤ ε') :
    RationalShadowApproximation d 𝒮 B y R' D' ε' := by
  have hl : ε * s.lam ≤ ε' * s.lam := mul_le_mul_of_nonneg_right hε hs.eventually_lambda_pos.le
  exact ⟨h.rat.mono hR hD, h.dist_map_le, h.shadow.mono hε fun _ ⟨yo, sh, range, mab_100⟩ =>
    ⟨yo, sh.mono hl, range.mono hR, mab_100.trans hl⟩⟩

theorem equivariant_residue_property {s : Sc} {p : Nat.Primes} (S : EquivariantResidueModel (p := p) (A.res p) n s.lam s.weight_pairing_of_twisted_conjugacy) {q q' : ℕ}
    [NeZero q] [NeZero q'] (hq : 2 ≤ q) (hq' : 2 ≤ q') (B : Box q q') {j : ℕ} (hj : j ≤ n)
    {y G : (A.res p).M.F}
    {yo : (characteristic_locus → ZMod q) → S.W.M.F} (eqv : Eqv yo) {δ ε e : ℝ} (mab_100 : dist y (S.exi_102 (yo B.X)) ≤ δ)
    (lift : ∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.Y) → dist G (S.exi_102 (S.T.G j E)) ≤ ε)
    (move : dist (B.g p • (y ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • G)) (y ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • G) ≤ e) :
    EquivariantAnalyticProjection S.T s j (e + 2 * δ + 2 * (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam * ε)) q' yo := by
  intro X Y E hXY hE
  have h_loc_23199 := B.eventually_norm_sub_fderiv_le_second_variable hq hq'
  obtain ⟨k, hk⟩ := conj' h_loc_23199.1 hXY.1 fun c => (h_loc_23199.2 c).trans (hXY.2 c).symm
  obtain rfl : prime_power_lift_condition_reindex k B.X = X := funext fun ω => congrArg Prod.fst (congrFun hk ω)
  obtain rfl : prime_power_lift_condition_reindex k B.Y = Y := funext fun ω => congrArg Prod.snd (congrFun hk ω)
  obtain ⟨E₁, rfl⟩ : ∃ E₁, prime_power_lift_condition_reindex k E₁ = E := ⟨_, reindex_inv_cancel k E⟩
  obtain ⟨E₂, rfl⟩ : ∃ E₂, prime_power_lift_condition_reindex (B.g p) E₂ = E₁ := ⟨_, reindex_inv_cancel _ E₁⟩
  have uXY := uniform_pair_iff.1 h_loc_23199
  have h_loc_1805 : prime_power_residue_family_condition s (prime_power_lift_condition_reindex (B.g p) E₂) (exists_uniform_adjoint_residual_bound B.Y) := by
    have h := hE.prime_power_lift_condition_reindex (locality_preserved (uXY.2.1.prime_power_lift_condition_reindex k).1) k⁻¹
    rwa [show prime_power_lift_condition_reindex k⁻¹ (exists_uniform_adjoint_residual_bound (prime_power_lift_condition_reindex k B.Y)) = exists_uniform_adjoint_residual_bound (prime_power_lift_condition_reindex k⁻¹ (prime_power_lift_condition_reindex k B.Y)) from rfl, reindex_inv_reindex_1,
      reindex_inv_reindex_1] at h
  have h_loc_2218 : prime_power_residue_family_condition s E₂ (exists_uniform_adjoint_residual_bound B.Y) := by
    have h := h_loc_1805.prime_power_lift_condition_reindex (locality_preserved uXY.2.1.1) (B.g p)⁻¹
    have hY : prime_power_lift_condition_reindex (B.g p)⁻¹ B.Y = B.Y :=
      (congrArg (prime_power_lift_condition_reindex (B.g p)⁻¹) (B.directional_valuation p)).symm.trans (reindex_inv_reindex_1 _ _)
    rwa [show prime_power_lift_condition_reindex (B.g p)⁻¹ (exists_uniform_adjoint_residual_bound B.Y) = exists_uniform_adjoint_residual_bound (prime_power_lift_condition_reindex (B.g p)⁻¹ B.Y) from rfl, hY, reindex_inv_reindex_1] at h
  have h_loc_2430 := (S.T.equivariant_filtration_of_le j hj).eqv
  set c := nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam
  set g := B.g p
  set a := S.exi_102 (yo B.X)
  set b := S.exi_102 (S.T.G j E₂)
  have hb : S.exi_102 (S.T.G j (prime_power_lift_condition_reindex g E₂)) = g • b := by rw [← h_loc_2430 g E₂ h_loc_2218.1, S.relation_map_smul]
  have hshift : valuation_of_directional_difference (prime_power_lift_condition_reindex k B.X) (fun ω => (p : ℤ) * exists_uniform_adjoint_residual_bound (prime_power_lift_condition_reindex k B.Y) ω) = prime_power_lift_condition_reindex k (prime_power_lift_condition_reindex g B.X) := by
    rw [B.coordinate_variable]; rfl
  calc _ = dist (g • (a ⊞₂ c • b)) (a ⊞₂ c • (g • b)) := by
        rw [hshift, ← eqv k _ (uXY.1.prime_power_lift_condition_reindex g), ← eqv g _ uXY.1, ← eqv k _ uXY.1, ← h_loc_2430 k _ h_loc_1805.1,
          ← smul_comm k c, ← smul_box_add, ← smul_box_add, _root_.dist_smul, ← S.dist_embedding_eq, S.map_pair_add, S.map_pair_add,
          S.map_nnreal_smul, S.relation_map_smul, hb, ← smul_comm g c, ← smul_box_add]
    _ ≤ _ := by
      set z := y ⊞₂ c • G
      have side : ∀ w, dist G w ≤ ε → dist z (a ⊞₂ c • w) ≤ δ + c * ε := fun w hw => by
        refine (dist_translate_scaled_sum y (c • G) a (c • w)).trans ?_
        rw [MetricCone.dist_smul_smul]
        exact add_le_add mab_100 (mul_le_mul_of_nonneg_left hw c.2)
      have one := side b (lift E₂ h_loc_2218)
      have two := side (g • b) (hb ▸ lift _ h_loc_1805)
      rw [dist_comm, ← _root_.dist_smul g] at one
      linarith [dist_triangle4 (g • (a ⊞₂ c • b)) (g • z) z (a ⊞₂ c • (g • b))]

include h₀
theorem eve_101 : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : modular_scale_family s n C₀ j) (G y : A.M.F) (R D D' ε ε' ς e : ℝ), SupportedRationalLift d 𝒮 B G ε' D' →
    RationalShadowApproximation d 𝒮 B y R D ε → TranslatedFrame B y G ς e →
    hol_101 (ε + ε' + ς) fun p => ∃ yo, HomogeneousMonomialCircuit (𝒮 p).T j (ε * s.lam) yo ∧
      EquivariantAnalyticProjection (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.hom_100 n C₀ (ex n j)) yo ∧
      dist (A.map_105 p.1 y) ((𝒮 p).exi_102 (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [eventually_counting_scale_bounds, adjoint_residual_estimate_1 n h₀] with s hs exists_uniform_witt_lifts 𝒮 j hj B G y R D D' ε ε' ς e eventually_exists_prime_measure_data st mv
  refine (st.shadow.eve_100 eventually_exists_prime_measure_data.lift).eve_100 mv |>.mono le_rfl
    fun p ⟨⟨⟨yo, sh, _, mab_100⟩, lift⟩, move⟩ => ?_
  obtain ⟨E₀, h_loc_16118⟩ := exists_uniform_witt_lifts (ex n j) B.prime_exponent (one_le_exponent_1 n j) p
  have := (lift E₀ h_loc_16118).trans' dist_nonneg
  refine ⟨yo, sh, (equivariant_residue_property (𝒮 p) (s.two_le_homogeneous_vanishing_bound _ _ _) (s.two_le_homogeneous_vanishing_bound _ _ _) B hj.le sh.eqv mab_100 lift
    move).mono (by nlinarith [hs.twisted_pairing_le]), mab_100⟩

include hA
theorem iterate (b : ℕ) (hb : 0 < b) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data,
    ∀ (𝒮 : Inv_100 A n C₀ s) (j : ℕ), j < n → ∀ (B : modular_scale_family s n C₀ j) (G : A.M.F),
    SupportedRationalLift d 𝒮 B G (s.eval_append_rename_right a) (s.lam ^ c) → ∃ y, RationalShadowApproximation d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') (s.eval_append_rename_right b) ∧
      TranslatedFrame B y G (s.eval_append_rename_right b) (3 * (s.eval_append_rename_right b * s.lam) + 1) := by
  obtain ⟨a₁, exists_square_parameter_configuration⟩ := exists_successor_arithmetic_bound hA h₀ (3 * b + 4)
  obtain ⟨a₂, bounded_field_representation_one⟩ := tendsto_of_flat_valuation_transfer hA h₀ (3 * b + 4)
  refine ⟨max a₁ a₂, fun c => ?_⟩
  obtain ⟨C₁, hC₁⟩ := exists_square_parameter_configuration c
  obtain ⟨C₂, hC₂⟩ := bounded_field_representation_one c
  refine ⟨C₁ + C₂ + 2, ?_⟩
  filter_upwards [hC₁, hC₂, eventually_counting_scale_bounds, aeval_bind_of_aeval_eq 12 (2 * b + 3), eventually_mul_pow_le_scale 1 (C₁ + C₂ + 2)]
    with s hst hon hs hl blo_104 𝒮 j hj B G hG
  have hlo_200 := hs.eventually_lambda_pos
  have ht := hs.prime_measure_estimate_pos
  have e₁ := hs.scale_function_pos (3 * b + 4)
  have e₂ := hs.scale_function_pos (2 * b)
  obtain ⟨P, hP, hPl, h_loc_11712, hPe⟩ : ∃ P : ℝ, 1 ≤ P ∧ 12 * P * s.t ≤ s.lam ∧
      s.t ^ 2 = P * s.eval_append_rename_right (2 * b) ∧ 4 * P * s.eval_append_rename_right (3 * b + 4) ≤ s.eval_append_rename_right b := by
    have h := hs.pow_mul_shift (2 * b + 2) (b + 2)
    rw [show b + 2 + (2 * b + 2) = 3 * b + 4 by ring] at h
    have h' : s.t ^ (2 * b) * s.eval_append_rename_right (2 * b) = 1 := by simpa [Sc.eval_append_rename_right] using hs.pow_mul_shift (2 * b) 0
    have h₃ : s.t ^ (2 * b + 3) = s.t ^ (2 * b + 2) * s.t := by ring
    refine ⟨s.t ^ (2 * b + 2), one_le_pow₀ (by linarith [hs.t]), by linarith,
      by linear_combination (-s.t ^ 2) * h', by
        nlinarith [hs.hundred_mul_le_of_lt (show b < b + 2 by omega), hs.scale_function_pos (b + 2)]⟩
  obtain ⟨M, h_le_995, h_le_4603⟩ : ∃ M : ℕ, 2 * P < M ∧ (M : ℝ) ≤ 3 * P := ⟨⌊2 * P⌋₊ + 1, by
    push_cast; exact Nat.lt_floor_add_one _, by
      have := Nat.floor_le (by positivity : 0 ≤ 2 * P); push_cast; linarith⟩
  have absolute_value_extension_estimate : ∀ i ≤ M, s.lam ^ 2 + i * (4 * s.lam * s.t) ≤ s.lam ^ 3 ∧
      s.lam ^ C₂ + i * s.lam ^ C₁ ≤ s.lam ^ (C₁ + C₂ + 2) ∧
      ((i : ℝ) + 1) * s.eval_append_rename_right (3 * b + 4) ≤ s.eval_append_rename_right b := by
    intro i hi
    have hi : (i : ℝ) ≤ 3 * P := (Nat.cast_le.2 hi).trans h_le_4603
    have intermediate_valuation_condition_holds_2 : (i : ℝ) ≤ s.lam := by nlinarith [hs.t]
    have hD : (i : ℝ) * s.lam ^ C₁ ≤ s.lam ^ (C₁ + 1) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_right intermediate_valuation_condition_holds_2 (by positivity)
    have := hs.abs_add_pow_le (a := C₂) (b := C₁ + 1) (m := C₁ + C₂ + 2) (by omega) (by omega)
    refine ⟨?_, by linarith, by nlinarith⟩
    nlinarith [mul_le_mul_of_nonneg_right hi (by positivity : (0 : ℝ) ≤ 4 * s.lam * s.t),
      mul_le_mul_of_nonneg_right (show 2 ≤ s.lam by linarith [hs.exi_138]) (sq_nonneg s.lam)]
  obtain ⟨i, hi, y, hy, good⟩ := prime_power_window_iteration (M := M) (N₀ := (s.t * s.lam) ^ 2)
    (St := fun i y => RationalShadowApproximation d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * s.t))
      (s.lam ^ C₂ + i * s.lam ^ C₁) ((i + 1) * s.eval_append_rename_right (3 * b + 4))) (N := fun y : A.M.F => isi_100 y ^ 2)
    (Num_100 := fun y => TranslatedFrame B y G (s.eval_append_rename_right b) (3 * (s.eval_append_rename_right b * s.lam) + 1))
    (κ := s.eval_append_rename_right (2 * b) * s.lam ^ 2 / 2)
    (by positivity) (fun y => sq_nonneg _) (by nlinarith [mul_pos e₂ (pow_pos hlo_200 2)])
    (by
      obtain ⟨y, hy, hn⟩ := hon 𝒮 j hj B G (supported_rational_lift_mono hG (hs.weighted_valuation_bound (le_max_right a₁ a₂)))
      exact ⟨y, shadow_approximation_mono_1 hs hy (by simp) (by simp) (by simp),
        pow_le_pow_left₀ (matrix_norm_nonneg _) hn 2⟩)
    (by
      intro i hi y hy hN
      obtain ⟨hR, hD, hE⟩ := absolute_value_extension_estimate i hi.le
      obtain ⟨y', Ψ, -, hy', hn', h_cont_63⟩ := hst 𝒮 j hj B G y _ _ _
        (supported_rational_lift_mono hG (hs.weighted_valuation_bound (le_max_left _ _))) hy hR (by linarith)
        (by linarith [hs.scaled_evaluation_le_one hb]) (by nlinarith [matrix_norm_nonneg y, mul_pos ht hlo_200])
      by_cases small : Ψ ≤ (s.eval_append_rename_right b * s.lam) ^ 2
      · refine .inl (h_cont_63.mono (hs.weighted_valuation_bound (by omega)) fun p hp => hp.trans ?_)
        linarith [(Real.sqrt_le_sqrt small).trans_eq (Real.sqrt_sq (mul_pos (hs.scale_function_pos b) hlo_200).le)]
      refine .inr ⟨y', shadow_approximation_mono_1 hs hy' (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith), ?_⟩
      have := mul_le_mul_of_nonneg_right (hs.hundred_mul_le_of_lt (show 2 * b < 3 * b + 4 by omega))
        (sq_nonneg s.lam)
      have antilinear_part_eq : (s.eval_append_rename_right b * s.lam) ^ 2 = s.eval_append_rename_right (2 * b) * s.lam ^ 2 := by unfold Sc.eval_append_rename_right; ring
      nlinarith)
  obtain ⟨hR, hD, hE⟩ := absolute_value_extension_estimate i hi.le
  exact ⟨y, shadow_approximation_mono_1 hs hy hR hD hE, good⟩

theorem exists_rescaled_parameter_bounds {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, residue_measure_condition_2 d n C₀ j a c → LieFactorIsomorphism d n C₀ j a' C' := by
  obtain ⟨a₀, exists_strip_exp_power⟩ := iterate hA h₀ (a' + 1) (Nat.succ_pos a')
  refine ⟨max a₀ (a' + 1), fun c => ?_⟩
  refine (exists_strip_exp_power c).imp fun C' hC' hS => ?_
  filter_upwards [eventually_exists_prime_measure_data h₀ hS, hC', eve_101 (d := d) h₀, eventually_counting_scale_bounds, aeval_bind_of_aeval_eq 10 a']
    with s h_arg_8607 exists_strip_exp_power hper hs hl 𝒮
  obtain ⟨B, G, hG⟩ := h_arg_8607 𝒮
  obtain ⟨y, hy, h_cont_63⟩ := exists_strip_exp_power 𝒮 j hj B G (supported_rational_lift_mono hG (hs.weighted_valuation_bound (le_max_left _ _)))
  have hlo_200 := hs.eventually_lambda_pos
  have h_loc_18083 : 100 * (s.eval_append_rename_right (a' + 1) * s.lam) ≤ s.eval_append_rename_right a' * s.lam := by
    have := mul_le_mul_of_nonneg_right (hs.hundred_mul_succ_le a') hlo_200.le
    linarith
  have hlo_156 : 10 ≤ s.eval_append_rename_right a' * s.lam := by
    have h1 : s.eval_append_rename_right a' * s.t ^ a' = 1 := by simpa [mul_comm, Sc.eval_append_rename_right] using hs.pow_mul_shift a' 0
    nlinarith [hs.scale_function_pos a']
  have hxl : s.eval_append_rename_right (a' + 1) * s.lam ≤ s.eval_append_rename_right a' * s.lam := by nlinarith [hs.scale_function_pos (a' + 1)]
  refine ⟨B.prime_level, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ hG hy h_cont_63).mono ?_
    fun p ⟨yo, sh, eve_101, mab_100⟩ => ⟨yo, sh.mono hxl, eve_101.mono ?_, mab_100.trans hxl⟩⟩
  · linarith [hs.hundred_mul_succ_le a', hs.weighted_valuation_bound (le_max_right a₀ (a' + 1)), hs.scale_function_pos (a' + 1)]
  · nlinarith [mul_le_mul_of_nonneg_right (hs.weighted_valuation_bound (le_max_right a₀ (a' + 1))) hlo_200.le]

end Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
