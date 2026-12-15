module

public import P.UltrascaleModularBounds_M00699
public import P.EventuallyScaleStepBound_M67811
public import P.ExistsUniformFamilyConstants_M97561
public import P.ExistsUniformRootCertificateExponent_M95884
public import P.HeightLeRadiusAddError_M43701
public import P.ResidueConditionMono_M52460
public import P.ProfileComparisonNonneg_M16642

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem sqrt_scale_error_bound {G M n δ δ₁ ce η e₀ L ScaleDominates : ℝ} (hne_106 : 0 ≤ G) (h_loc_3028 : G ≤ M * n) (hM : 1 ≤ M) (hn : 1 ≤ n)
    (h_le_2509 : ScaleDominates = Real.sqrt n) (hδ : 0 ≤ δ) (h_le_1655 : 0 ≤ δ₁) (hδ₁ : δ₁ ≤ 1) (h_ne_zero_336 : 0 ≤ ce) (hce : ce ≤ η)
    (hη : η ≤ 1) (he0 : 0 ≤ e₀) (hL : 0 ≤ L) (hb : e₀ + L ≤ η) :
    ((Real.sqrt G + ((δ₁ + ce) * Real.sqrt M + e₀ + L)) ^ 2 - G + 20 * (δ + ce) * M * ScaleDominates) / M ≤
      30 * n * (δ + δ₁ + η) := by
  subst h_le_2509
  have hr : 1 ≤ Real.sqrt M := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM
  have hp : 1 ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn
  have hM' : M = Real.sqrt M ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hn' : n = Real.sqrt n ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hG' : G = Real.sqrt G ^ 2 := (Real.sq_sqrt hne_106).symm
  have hg0 : 0 ≤ Real.sqrt G := Real.sqrt_nonneg _
  have hg : Real.sqrt G ≤ Real.sqrt M * Real.sqrt n := by
    rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt h_loc_3028
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < M)]
  generalize Real.sqrt G = g at hg0 hg hG' ⊢
  generalize Real.sqrt M = r at hr hM' hg ⊢
  generalize Real.sqrt n = p at hp hn' hg ⊢
  subst hM' hn' hG'
  have hu0 : 0 ≤ δ₁ + ce := by linarith
  have hu2 : δ₁ + ce ≤ 2 := by linarith
  have analytic_polynomial_condition_of_special_linear : 0 ≤ e₀ + L := by linarith
  have h_loc_3705 : 1 ≤ r ^ 2 * p ^ 2 := by nlinarith [mul_le_mul hr hp zero_le_one (by linarith : (0 : ℝ) ≤ r)]
  have hpp : p ≤ p ^ 2 := by nlinarith
  have h_loc_5812 : r ≤ r ^ 2 := by nlinarith
  have rea_104 : r ^ 2 ≤ r ^ 2 * p ^ 2 := by nlinarith
  have hrp : r * p ≤ r ^ 2 * p ^ 2 := by nlinarith [mul_le_mul h_loc_5812 hpp (by linarith) (by nlinarith)]
  have h_lt_920 : r ^ 2 * p ≤ r ^ 2 * p ^ 2 := mul_le_mul_of_nonneg_left hpp (by positivity)
  have h1 : g * ((δ₁ + ce) * r + e₀ + L) ≤ r * p * ((δ₁ + ce) * r + e₀ + L) :=
    mul_le_mul_of_nonneg_right hg (by positivity)
  have h2 : ((δ₁ + ce) * r + e₀ + L) ^ 2 ≤ 2 * ((δ₁ + ce) * r) ^ 2 + 2 * (e₀ + L) ^ 2 := by
    nlinarith [sq_nonneg ((δ₁ + ce) * r - (e₀ + L))]
  have h4 : ((δ₁ + ce) * r) ^ 2 ≤ 2 * (δ₁ + ce) * r ^ 2 := by
    have := mul_le_mul_of_nonneg_left hu2 (by positivity : (0 : ℝ) ≤ (δ₁ + ce) * r ^ 2)
    nlinarith
  have h5 : (e₀ + L) ^ 2 ≤ e₀ + L := by nlinarith
  have shifted_commutator_sandwich_eq_zero : (δ₁ + ce) * (r ^ 2 * p) ≤ (δ₁ + ce) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left h_lt_920 hu0
  have mul_106 : (e₀ + L) * (r * p) ≤ (e₀ + L) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left hrp analytic_polynomial_condition_of_special_linear
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (δ₁ + ce) * r ^ 2 ≤ (δ₁ + ce) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left rea_104 hu0
  have scaled_product_le_scaled_sq : (e₀ + L) * 1 ≤ (e₀ + L) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left h_loc_3705 analytic_polynomial_condition_of_special_linear
  have connected_invariant_open_comparison : (δ + ce) * (r ^ 2 * p) ≤ (δ + ce) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left h_lt_920 (by linarith)
  have card_orthogonal_set_le : (r ^ 2 * p ^ 2) * (6 * (δ₁ + ce) + 4 * (e₀ + L) + 20 * δ + 20 * ce) ≤
      (r ^ 2 * p ^ 2) * (30 * (δ + δ₁ + η)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [h1, h2, h4, h5, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, card_orthogonal_set_le]

set_option maxHeartbeats 800000 in
theorem exists_uniform_ultrascale_constants (hH : galois_field_measure_condition) : ∃ h_arg_3977 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ, ∀ {B x h_arg_11094 Θ : ℝ} {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → RootEnumerationCertificate} {m e e₃ e'' : ℕ} {U R D o δ δ₁ Λ e₀ : ℝ} (v : Inv_100 w (Box fun _ : σ => 2 ^ e)),
    1 ≤ x → ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η (Fintype.card σ) →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n → (e : ℝ) * Real.log 2 ≤ h_arg_11094 →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 → (∀ α, (P α).AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η)) →
    cartier_image_condition v R D o → prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η P) v (3 * sc.n * Real.log sc.Y) U δ →
    (∀ ζ : ∀ α, ResidueCellEstimate w sc (2 ^ e₃) (root_window_weight h η P α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
      Le combine_residue_families_1 v (Inv_100.wei_100 fun α => (ζ α).toInv_100) (δ₁ * Real.sqrt (Fintype.card σ))) →
    0 ≤ Λ → Λ ≤ Θ → 0 ≤ e₀ → e₀ ≤ sc.T ^ (-(1 / 2 : ℝ)) → dist_le_of_observable_family_close v (sc.T ^ (1 / 1000 : ℝ)) Λ e₀ →
    e₃ + sc.n ≤ e → e'' + sc.n ≤ e₃ → 5 * sc.n ≤ e'' →
    Nonempty (RationalBoxApproximation w sc h η P (fun _ : σ => 2 ^ e'') (D + h) (Θ ^ 3) (o + sc.T ^ (-(9 / 10 : ℝ)))
      (Real.sqrt (30 * sc.n * (δ + δ₁ + η)))) := by
  obtain ⟨h_arg_12463, C₁, hsup⟩ := eventually_scale_step_bound hH
  obtain ⟨h_arg_14243, C₂, -, -, h_loc_3952⟩ := exists_finite_family_exponent_1 hH
  obtain ⟨block_matrix_complexity_bound, product_index_transfer⟩ := CutOutInWeight_1.exists_uniform_root_certificate_exponent
  obtain ⟨h_arg_10857, h_gt_5⟩ := ultrascale_modular_bounds (max block_matrix_complexity_bound 8)
  refine ⟨max h_arg_12463 (max h_arg_14243 h_arg_10857), max (max block_matrix_complexity_bound 8) (max C₁ C₂), 1, le_rfl, fun ce hce => ?_⟩
  obtain ⟨c₁, hs1⟩ := hsup ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, det_eq_weight_two_minor⟩ := h_loc_3952 ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, h_le_7763⟩ := h_gt_5 ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max (max c₁ c₂) (max c₃ 10), ?_⟩
  intro B x h_arg_11094 Θ w sc h η σ _ _ _ P m e e₃ e'' U R D o δ δ₁ Λ e₀ v hx hS dedekind_valuation double_le_scaled_pow hlo_118 h_loc_5105 hD0 h_loc_17854 h_le_1001 h_le_8337
    hmn h_loc_17068 prime_bound_le hδ1 h_le_1655 h_le_3342 hP log_height_rat_cast_le_1 h_loc_18341 height_linear_forms_le h_le_3902 h_arg_2442 h_loc_21431 h_le_3553 orbit_height h_loc_4200 he'' h_loc_16627
  have hS1 : ScaleStepHypotheses ce c₁ C₁ B x h_arg_11094 Θ sc h η (Fintype.card σ) := hS.mono hx (by simp) (by simp) le_rfl
  have hS2 : ScaleStepHypotheses ce c₂ C₂ B x h_arg_11094 Θ sc h η (Fintype.card σ) := hS.mono hx (by simp) (by simp) le_rfl
  have root_relations : ScaleStepHypotheses ce c₃ (max block_matrix_complexity_bound 8) B x h_arg_11094 Θ sc h η (Fintype.card σ) := hS.mono hx (by simp) (le_max_left _ _) le_rfl
  obtain ⟨h_loc_22471, h_le_574, h_loc_10516, h_le_3126, h_le_6472, -, h_loc_2028, hlo_101, theta_pow_le_scale_1, h_loc_2794⟩ := h_le_7763 hx root_relations
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_7234 : (100 : ℝ) ≤ Θ := hS.step.ge
  have h_le_3767 : 0 < Θ := by linarith
  have h_le_881 : h_arg_11094 ≤ Θ := hS.theta_lower_bound
  have hlt_103 : 0 < η := hS.inv_sq_pos
  have h_le_3447 : η ≤ 1 / 10000 := hS.step.error_le_inv_two_pow
  have h_le_2539 : Θ⁻¹ ≤ η := (inv_le_comm₀ hlt_103 h_le_3767).mp hS.step.eta
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_parameter
  have hσ1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have h_loc_18126 : (Fintype.card σ : ℝ) ≤ Θ := hS.step.names
  have h_le_2736 : Real.log (h * sc.T) ≤ Θ := hS.step.hT
  have h_loc_3903 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log adj_101 h_loc_10516
  have h_le_5037 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_le_4032 : (10 : ℝ) ≤ ((max (max c₁ c₂) (max c₃ 10) : ℕ) : ℝ) := by
    exact_mod_cast (by simp : 10 ≤ max (max c₁ c₂) (max c₃ 10))
  have h_le_6467 : 10 * Real.log sc.T ≤ sc.n := by
    linarith [hS.mul_log_height_le_dim, mul_le_mul_of_nonneg_right h_le_4032 h_le_5037,
      mul_le_mul_of_nonneg_left h_loc_3903 (by positivity : (0 : ℝ) ≤ ((max (max c₁ c₂) (max c₃ 10) : ℕ) : ℝ))]
  have h_loc_3706 : 1 ≤ Real.log sc.Y := by
    have hY : Real.exp 1 ≤ sc.Y := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log sc.Y := Real.log_le_log (Real.exp_pos 1) hY
  have h_loc_1916 : (sc.n : ℝ) ≤ Θ := by
    linarith [hS.step.log_growth_bound_1, mul_le_mul_of_nonneg_left h_loc_3706 (by positivity : (0 : ℝ) ≤ sc.n)]
  have h_le_7647 : Real.log sc.T ≤ Θ := by linarith
  set t : ℝ := sc.T ^ (1 / 10 ^ 5 : ℝ) with ht
  have exc_101 : 0 < t := Real.rpow_pos_of_pos adj_101 _
  have hrp : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 10 ^ 5) = t ^ k := by
    intro k; rw [ht, ← Real.rpow_natCast (sc.T ^ (1 / 10 ^ 5 : ℝ)) k, ← Real.rpow_mul adj_101.le]; congr 1; ring
  have h_le_8218 : Θ ≤ t :=
    (le_self_pow₀ (by linarith) (lt_of_lt_of_le (by norm_num) (le_max_right block_matrix_complexity_bound 8)).ne').trans theta_pow_le_scale_1
  have h_loc_7220 : 100 ≤ t := by linarith
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → t ^ a ≤ t ^ b := fun a b hab => pow_le_pow_right₀ mem_base_of_mem_dvr_localizations hab
  have hA : sc.T ^ (1 / 1000 : ℝ) = t ^ 100 := by rw [← hrp]; norm_num
  have h_loc_2946 : sc.T ^ (1 / 2 : ℝ) = t ^ 50000 := by rw [← hrp]; norm_num
  have h_loc_10696 : sc.T = t ^ 100000 := by rw [← hrp]; norm_num
  have height_pair_one : 100 * t ≤ t ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h_loc_7220 exc_101.le
  have height_affine_pair_le : 10000 * t ≤ t ^ 3 := by
    rw [pow_succ]; linarith [mul_le_mul_of_nonneg_right height_pair_one exc_101.le, mul_le_mul_of_nonneg_left h_loc_7220 exc_101.le]
  have h_loc_15372 : 100 * t ^ 100 ≤ t ^ 101 := by rw [pow_succ]; linarith [mul_le_mul_of_nonneg_left h_loc_7220 (pow_nonneg exc_101.le 100)]
  have h_loc_6043 := hmono 101 100000 (by norm_num)
  have h_loc_14677 := hmono 2 100 (by norm_num)
  have h_loc_15249 := hmono 3 100 (by norm_num)
  have h_le_7137 : t ≤ t ^ 100 := by simpa using hmono 1 100 (by norm_num)
  have htT : t ^ 100 ≤ sc.T := by rw [h_loc_10696]; exact hmono 100 100000 (by norm_num)
  have h_le_6410 : Θ ≤ sc.T := by linarith
  rw [hA] at dedekind_valuation double_le_scaled_pow
  have h_le_1242 : sc.T ^ 4 ≤ (2 : ℝ) ^ sc.n := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have := Real.log_two_gt_d9
    push_cast
    linarith [mul_le_mul_of_nonneg_left this.le (by positivity : (0 : ℝ) ≤ sc.n)]
  have hpow2 : ∀ a b : ℕ, a + sc.n ≤ b → (2 : ℝ) ^ a * sc.T ^ 4 ≤ (2 : ℝ) ^ b := fun a b hab =>
    calc (2 : ℝ) ^ a * sc.T ^ 4 ≤ 2 ^ a * 2 ^ sc.n := mul_le_mul_of_nonneg_left h_le_1242 (by positivity)
      _ = 2 ^ (a + sc.n) := (pow_add _ _ _).symm
      _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab
  have h_loc_15537 : sc.e ≤ (sc.T ^ block_matrix_complexity_bound)⁻¹ :=
    h_le_574.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (le_max_left _ _)))
  have hUT : U + 30 * Real.log sc.T ≤ sc.T / 4 := by linarith
  have hme_110 : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hA]; linarith
  have hlo_125 : finite_ball_condition w sc h η m 0 (matrix_sequence_bound_1.integer_scale η) (3 * sc.n * Real.log sc.Y) (U + 30 * Real.log sc.T)
      (5 * sc.n * Real.log 2) := (hs1 (w := w) hx hS1 hmn hUT).1
  have h_loc_23734 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hA]; linarith
  have h_le_3119 : 1 ≤ Real.sqrt sc.n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
  have h_le_7944 : Real.sqrt sc.n ≤ sc.n := by
    linarith only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ sc.n),
      mul_le_mul_of_nonneg_left h_le_3119 (Real.sqrt_nonneg (sc.n : ℝ))]
  have h_le_6100 : Real.sqrt sc.n ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hA]; linarith
  have h_lt_1245 : ∀ α, profile_comparison sc.n (root_window_weight h η P α) (root_window_weight h η P α) ≤ sc.n := fun α =>
    (det_eq_weight_two_minor (w := w) hx hS2 hmn hP α).trans (by exact_mod_cast hmn)
  have h_le_7111 : ∀ α, profile_comparison sc.n (root_window_weight h η P α) (root_window_weight h η P α) ≤ Real.sqrt sc.n ^ 2 := fun α => by
    rw [Real.sq_sqrt (by positivity)]; exact h_lt_1245 α
  have h_mem_2319 : ∀ α : σ, Real.log ((2 ^ e : ℕ) : ℝ) + 30 * Real.log sc.T ≤ U := fun _ => by
    push_cast; rw [Real.log_pow]; linarith
  have h_loc_15970 : ∀ α : σ, ((2 ^ e'' : ℕ) : ℝ) * sc.T ^ 4 ≤ ((2 ^ e₃ : ℕ) : ℝ) := fun _ => by
    push_cast; exact hpow2 _ _ he''
  have h_loc_19725 : ∀ α : σ, ((2 ^ e₃ : ℕ) : ℝ) * sc.T ^ 4 ≤ ((2 ^ e : ℕ) : ℝ) := fun _ => by
    push_cast; exact hpow2 _ _ h_loc_4200
  have bounded_integral_weighted_coeff : ∀ α : σ, 5 * sc.n * Real.log 2 ≤ Real.log ((2 ^ e'' : ℕ) : ℝ) := fun _ => by
    push_cast; rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_16627) (Real.log_nonneg (by norm_num))
  have h_le_6659 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have exists_compatible_local_transform : 12 * Θ ≤ (⌈12 * Θ / Real.log 2⌉₊ : ℝ) * Real.log 2 := by
    have := Nat.le_ceil (12 * Θ / Real.log 2); rwa [div_le_iff₀ h_le_6659] at this
  have hku : (⌈12 * Θ / Real.log 2⌉₊ : ℝ) * Real.log 2 ≤ 12 * Θ + 1 := by
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 12 * Θ / Real.log 2)) h_le_6659
    rw [add_mul, div_mul_cancel₀ _ h_le_6659.ne'] at this
    linarith [Real.log_two_lt_d9]
  have h_loc_1783 : ∀ α : σ, ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ ⌈12 * Θ / Real.log 2⌉₊ : ℕ) : ℝ) := fun _ => by
    push_cast
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hQ : ∀ α : σ, 3 * sc.n * Real.log sc.Y ≤ Real.log ((2 ^ ⌈12 * Θ / Real.log 2⌉₊ : ℕ) : ℝ) ∧
      Real.log ((2 ^ ⌈12 * Θ / Real.log 2⌉₊ : ℕ) : ℝ) ≤ U - 10 * Real.log sc.T := fun _ => by
    push_cast; rw [Real.log_pow]
    exact ⟨by linarith [hS.step.log_growth_bound_1], by linarith⟩
  have hnorm : ∀ X, siegel_uniformization_1 X → isi_100 (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    rw [← siegel_value_eq_of_uniformization v X hX, h_loc_2946]
    have h1 := ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.NonnegativeAverage.height_le_radius_add_error hlo_118 h_le_1001 log_height_rat_cast_le_1
    have h2 : sc.T ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num)
    have h3 := hmono 2 50000 (by norm_num)
    linarith
  have mul_map_div_of_fixed : Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) = (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; push_cast; rw [Real.log_pow]
  have h_le_1136 : 0 ≤ (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) := by positivity
  have h_loc_3477 : (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) ≤ Θ * Θ :=
    mul_le_mul h_loc_18126 (h_loc_17068.trans h_le_881) (by positivity) h_le_3767.le
  obtain ⟨s, h_arg_579⟩ : ∃ s : ℝ, s = Real.sqrt (1 + Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ))) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [h_arg_579]; exact Real.sqrt_nonneg _
  have det_eq_weight_two_minor : s ^ 2 = 1 + Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) := by
    rw [h_arg_579, Real.sq_sqrt (by rw [mul_map_div_of_fixed]; linarith)]
  have hs1 : 1 ≤ s := by
    rw [h_arg_579]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by rw [mul_map_div_of_fixed]; linarith)
  have h_loc_25162 : s ≤ 2 * Θ := by
    have hsq : s ^ 2 ≤ (2 * Θ) ^ 2 := by rw [det_eq_weight_two_minor, mul_map_div_of_fixed]; linarith [mul_le_mul_of_nonneg_left h_loc_7234 h_le_3767.le]
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hs0, Real.sqrt_sq (by positivity)] at this
  have h_loc_23778 : s ≤ sc.T := by linarith
  have h_loc_9103 : Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) ≤ s ^ 2 := by rw [det_eq_weight_two_minor]; linarith
  have h_le_7263 : Real.log (s / sc.T⁻¹) ≤ 2 * Real.log sc.T := by
    rw [div_inv_eq_mul]
    calc Real.log (s * sc.T) ≤ Real.log (sc.T * sc.T) :=
          Real.log_le_log (mul_pos (by linarith) adj_101) (mul_le_mul_of_nonneg_right h_loc_23778 adj_101.le)
      _ = 2 * Real.log sc.T := by rw [Real.log_mul adj_101.ne' adj_101.ne']; ring
  have h_le_2378 : 0 ≤ Real.log (s / sc.T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hs1 pol_110)
  have h_le_3862 : R + 20 * s * (1 + Real.log (s / sc.T⁻¹)) + 2 ≤ Θ ^ 3 := by
    have h_le_6587 : s * (1 + Real.log (s / sc.T⁻¹)) ≤ (2 * Θ) * (1 + 2 * Θ) :=
      mul_le_mul h_loc_25162 (by linarith) (by linarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_left h_loc_7234 (sq_nonneg Θ), mul_le_mul_of_nonneg_left h_loc_7234 h_le_3767.le]
  have h_le_6460 : Θ ^ 3 ≤ sc.T := (pow_le_pow_left₀ h_le_3767.le h_le_8218 3).trans (h_loc_15249.trans htT)
  have hX : R + 20 * s * (1 + Real.log (s / sc.T⁻¹)) + 2 ≤ sc.T := h_le_3862.trans h_le_6460
  have h0 : 0 < h := lt_of_lt_of_le (by positivity) h_loc_2794
  have h_mem_2232 : D ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    have h5 : (100 : ℝ) ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ (by norm_num) h_loc_7220 5
    have abv_100 : 10 ^ 9 * t ≤ t ^ 6 := by rw [pow_succ]; linarith [mul_le_mul_of_nonneg_right h5 exc_101.le]
    have h7 := hmono 6 100 (by norm_num)
    have h_le_4020 : 10 ^ 9 * Θ ≤ sc.T ^ 2 := by rw [sq]; linarith [mul_le_mul_of_nonneg_left pol_110 adj_101.le]
    rw [le_div_iff₀ (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left h_le_4020 h0.le]
  set u : ℝ := sc.T⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 adj_101
  have h_loc_23 : sc.T * u = 1 := mul_inv_cancel₀ adj_101.ne'
  have h_le_7587 : u ≤ 1 / 100 := by rw [hu, one_div]; exact inv_anti₀ (by norm_num) h_loc_22210
  have h_mem_1527 : (Fintype.card σ : ℝ) ≤ sc.T := by linarith
  have h_loc_1993 : (sc.T ^ 4)⁻¹ = u ^ 4 := (inv_pow sc.T 4).symm
  have h_loc_6179 : sc.T * u ^ 4 = u ^ 3 := by rw [show sc.T * u ^ 4 = (sc.T * u) * u ^ 3 by ring, h_loc_23, one_mul]
  have h_loc_4433 : sc.T * u ^ 3 = u ^ 2 := by rw [show sc.T * u ^ 3 = (sc.T * u) * u ^ 2 by ring, h_loc_23, one_mul]
  have h_le_4907 : 0 < (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ := mul_pos (by linarith) (by positivity)
  have hτ : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ u ^ 3 := by
    rw [h_loc_1993, ← h_loc_6179]; exact mul_le_mul_of_nonneg_right h_mem_1527 (by positivity)
  have hτ1 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by linarith [pow_le_one₀ hu0.le (by linarith : u ≤ 1) (n := 3)]
  have h_loc_20735 : ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) ^ (3 / 4 : ℝ) ≤ Real.sqrt ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge h_le_4907 hτ1 (by norm_num)
  have h_loc_5618 : Real.sqrt ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) ≤ u / 6 := by
    have : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ (u / 6) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left h_le_7587 (sq_nonneg u)]
    have := Real.sqrt_le_sqrt this
    rwa [Real.sqrt_sq (by positivity)] at this
  have h_le_7875 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by rw [hA]; linarith
  have h_mem_1138 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ * sc.T ^ (1 / 1000 : ℝ) ≤ u ^ 2 := by
    calc _ ≤ u ^ 3 * sc.T := mul_le_mul hτ h_le_7875 (Real.rpow_pos_of_pos adj_101 _).le (pow_nonneg hu0.le 3)
      _ = u ^ 2 := by rw [mul_comm]; exact h_loc_4433
  have h_le_4227 : 4 * Θ ^ 4 ≤ sc.T := by
    have h4 := pow_le_pow_left₀ h_le_3767.le h_le_8218 4
    have h5 := hmono 5 100 (by norm_num)
    linarith [mul_le_mul_of_nonneg_left h_loc_7220 (pow_nonneg exc_101.le 4)]
  have hκ : int_to_lex_product ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ (2 * Θ ^ 2)⁻¹ := by
    unfold int_to_lex_product
    rw [show (2 * Θ ^ 2)⁻¹ = Real.sqrt (((2 * Θ ^ 2)⁻¹) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have hsq : ((2 * Θ ^ 2)⁻¹) ^ 2 = (4 * Θ ^ 4)⁻¹ := by rw [inv_pow]; ring
    have h_lt_332 : u ≤ (4 * Θ ^ 4)⁻¹ := inv_anti₀ (by positivity) h_le_4227
    rw [hsq]
    linarith [mul_le_mul_of_nonneg_left h_le_7587 hu0.le]
  have h_lt_325 : 0 ≤ Λ * int_to_lex_product ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) :=
    mul_nonneg h_le_3902 (by unfold int_to_lex_product; exact Real.sqrt_nonneg _)
  have hL : Λ * int_to_lex_product ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ (2 * Θ)⁻¹ := by
    calc _ ≤ Θ * (2 * Θ ^ 2)⁻¹ :=
          mul_le_mul h_arg_2442 hκ (by unfold int_to_lex_product; exact Real.sqrt_nonneg _) h_le_3767.le
      _ = (2 * Θ)⁻¹ := by field_simp <;> ring
  have h_loc_21617 : e₀ ≤ (2 * Θ)⁻¹ := by
    have h1 : sc.T ^ (-(1 / 2 : ℝ)) = (t ^ 50000)⁻¹ := by rw [Real.rpow_neg adj_101.le, h_loc_2946]
    have h2 : 2 * Θ ≤ t ^ 50000 := by linarith [hmono 2 50000 (by norm_num)]
    rw [h1] at h_le_3553
    exact h_le_3553.trans (inv_anti₀ (by positivity) h2)
  have h_loc_21944 : e₀ + Λ * int_to_lex_product ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ η := by
    have : (2 * Θ)⁻¹ + (2 * Θ)⁻¹ = Θ⁻¹ := by field_simp <;> ring
    linarith
  have h_ne_zero_336 : 0 ≤ prime_power_residue_family_condition.rational_ultrascale_residue_scale sc := by unfold prime_power_residue_family_condition.rational_ultrascale_residue_scale prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have hce : prime_power_residue_family_condition.rational_ultrascale_residue_scale sc ≤ η := by
    have h_loc_18377 : prime_power_residue_family_condition.rational_ultrascale_residue_scale sc ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
      unfold prime_power_residue_family_condition.rational_ultrascale_residue_scale prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have : prime_power_residue_family_condition.neg_mul_error_bound sc 9 ≤ Θ ^ (max block_matrix_complexity_bound 8) * prime_power_residue_family_condition.neg_mul_error_bound sc 9 :=
      le_mul_of_one_le_left (by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity) (one_le_pow₀ (by linarith))
    linarith
  have hne_106 : 0 ≤ ∑ α, profile_comparison sc.n (root_window_weight h η P α) (root_window_weight h η P α) :=
    Finset.sum_nonneg (fun α _ => profile_comparison_nonneg _ _ _)
  have h_loc_3028 : ∑ α, profile_comparison sc.n (root_window_weight h η P α) (root_window_weight h η P α) ≤ (Fintype.card σ : ℝ) * sc.n := by
    calc _ ≤ ∑ _α : σ, (sc.n : ℝ) := Finset.sum_le_sum (fun α _ => h_lt_1245 α)
      _ = _ := by simp
  obtain ⟨st, -, -⟩ := product_index_transfer (q := fun _ : σ => 2 ^ e) (q₂ := fun _ : σ => 2 ^ e₃) (q'' := fun _ : σ => 2 ^ e'')
    (Q := fun _ : σ => 2 ^ ⌈12 * Θ / Real.log 2⌉₊) (S := sc.T ^ (1 / 1000 : ℝ)) (BasePointFreeForms := h * sc.T ^ 2)
    (S₁ := sc.T) (hle_112 := sc.T⁻¹) (ScaleDominates := Real.sqrt sc.n) (s := s) (δ' := δ₁) (Λ := Λ) (e₀ := e₀)
    v h_loc_22471 h_loc_15537 hlo_125 hP h_loc_23734 h_le_3119 h_le_6100 h_le_7111 hme_110 h_mem_2319 h_loc_15970 h_loc_19725 bounded_integral_weighted_coeff h_loc_1783 hQ log_height_rat_cast_le_1 h_loc_18341 hnorm height_linear_forms_le orbit_height h_loc_2028
    hs1 h_loc_23778 h_loc_9103 hX h_mem_2232
  have h_le_6265 : Real.log (h * sc.T ^ 2) ≤ 2 * sc.T := by
    rw [show h * sc.T ^ 2 = (h * sc.T) * sc.T by ring, Real.log_mul (mul_pos h0 adj_101).ne' adj_101.ne']
    linarith
  have h_loc_20097 : 4 * sc.T ^ 7 ≤ h := by
    have h1 : sc.T ^ 8 ≤ sc.T ^ (max block_matrix_complexity_bound 8) := pow_le_pow_right₀ pol_110 (le_max_right _ _)
    linarith [mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ sc.T) (pow_pos adj_101 7).le]
  have h_loc_23468 : D + 2 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ D + h := by
    linarith [mul_le_mul_of_nonneg_left h_le_6265 (by positivity : (0 : ℝ) ≤ 2 * sc.T ^ 6)]
  have h_finite_66 : o + 5 * sc.T⁻¹ ≤ o + sc.T ^ (-(9 / 10 : ℝ)) := by
    have hlo_156 : (5 : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 10)
      rw [hA] at this; linarith
    have h_loc_102 : sc.T ^ (-(9 / 10 : ℝ)) = sc.T ^ (1 / 10 : ℝ) * sc.T⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add adj_101]; norm_num
    rw [h_loc_102]
    linarith [mul_le_mul_of_nonneg_right hlo_156 (inv_nonneg.2 adj_101.le)]
  have h_loc_5110 : Real.sqrt (ultrascale_error_term sc (∑ α, profile_comparison sc.n (root_window_weight h η P α) (root_window_weight h η P α)) (Fintype.card σ)
      (Real.sqrt sc.n) δ δ₁ e₀ Λ (sc.T ^ (1 / 1000 : ℝ)) / Fintype.card σ) ≤
        Real.sqrt (30 * sc.n * (δ + δ₁ + η)) := by
    apply Real.sqrt_le_sqrt
    unfold ultrascale_error_term
    exact sqrt_scale_error_bound hne_106 h_loc_3028 hσ1 hn1 rfl prime_bound_le h_le_1655 h_le_3342 h_ne_zero_336 hce (by linarith) h_loc_21431 h_lt_325 h_loc_21944
  obtain ⟨s', -⟩ := RationalBoxApproximation.mono h_loc_23468 h_le_3862 h_finite_66 h_loc_5110 st
  exact ⟨s'⟩

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1
