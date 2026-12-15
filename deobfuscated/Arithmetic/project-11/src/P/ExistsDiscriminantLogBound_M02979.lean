import P.IsUnitIntCastOfNotDvd_M56624
import P.PlaceQuadraticEstimate_M75062
import P.ResidueFinsetCardBound_M91861

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds_1.FiniteWeights_6

open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExplicitBounds_1.meromorphic_valuation_condition_2

def finite_weight_condition : Prop :=
  ∀ {A : DenseRationalPlaceSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → residue_measure} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : ConfigurationTranslations Z α γ y ρ k N H π') {d : SubspaceDegree A} {n : ℕ}
        (S : PrimeCutoffData d n) (b C : ℕ) (J t : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ),
    PrimeWindowBounds S b J t → PrimeSumParameters_2 n b C S.combined_degree_bound_4 J t → 0 < n → α ≠ γ → (∀ δ, Loc (Z δ))
        → A.type_a_weight_parity_condition y →
        prime_cutoff_bound S Z a y e p m →
    ∑ x, (a x : ℝ) ≤ t ^ 3 → weight_vector_condition (fun j => a (α, j)) (fun j => a (γ, j)) →
    0 < k ∧ (k : ℝ) ≤ t ^ 9 → (H : ℝ) ≤ t ^ 10 → (ρ : ℝ) ≤ t ^ (b + 16) →
    d.D y ≤ J ^ (5 / 4 : ℝ) → F.BoundedAdjointLattice s → ht s ≤ J ^ (3 / 2 : ℝ) →
    F.prime_cutoff_weight S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.finsum_eq_finsum_fibers s) ≤ J ^ 2 ∧
        ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      prime_cutoff_bound S (residue_pair_transform Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.finsum_eq_finsum_fibers s) (e + 1 + S.lam *
          √(n / k))
          (p - π') (m + J ^ 5)

private lemma rpow_div_eq_rpow_inv_pow {J : ℝ} (blo_104 : 0 ≤ J) (j : ℕ) :
    J ^ ((j : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul blo_104]
  ring_nf

private lemma lifting_degree_decomposition {k D c P L u : ℝ} (hu : 20 ≤ u) (matrix_comparison_of_local_data : 0 ≤ k) (hk : k ≤ u)
    (hD : D ≤ u ^ 25) (hc : c ≤ u) (hP0 : 0 ≤ P) (hP : P ≤ u ^ 2) (h_lt_325 : 0 ≤ L)
    (hL : L ≤ 2 * u * u ^ 2) : k * D + c * P ^ 2 * L ≤ u ^ 30 := by
  have h1 : k * D ≤ u ^ 26 := calc
    k * D ≤ k * u ^ 25 := by gcongr
    _ ≤ u * u ^ 25 := by gcongr
    _ = u ^ 26 := by ring
  have h2 : c * P ^ 2 * L ≤ 2 * u ^ 8 := calc
    c * P ^ 2 * L ≤ u * (u ^ 2) ^ 2 * (2 * u * u ^ 2) := by gcongr
    _ = 2 * u ^ 8 := by ring
  have h3 : 3 * u ^ 29 ≤ u ^ 30 := by rw [pow_succ' u 29]; gcongr; linarith
  have h4 : u ^ 26 ≤ u ^ 29 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : u ^ 8 ≤ u ^ 29 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

private lemma fiber_weight_sum {T P h u : ℝ} (hu : 20 ≤ u) (hT : T ≤ u ^ 30) (hP0 : 0 ≤ P)
    (hP : P ≤ u ^ 2) (hh : h ≤ u ^ 30) : T + P ^ 2 * h ≤ u ^ 40 := by
  have h1 : P ^ 2 * h ≤ u ^ 34 := calc
    P ^ 2 * h ≤ P ^ 2 * u ^ 30 := by gcongr
    _ ≤ (u ^ 2) ^ 2 * u ^ 30 := by gcongr
    _ = u ^ 34 := by ring
  have h2 : 2 * u ^ 39 ≤ u ^ 40 := by rw [pow_succ' u 39]; gcongr; linarith
  have h3 : u ^ 30 ≤ u ^ 39 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4 : u ^ 34 ≤ u ^ 39 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

private lemma auxiliary_power_bound {k P T η u : ℝ} (hu : 20 ≤ u) (hk : k ≤ u) (hP0 : 0 ≤ P)
    (hP : P ≤ u ^ 2) (hT : T ≤ u ^ 30) (hη : η = (u ^ 40)⁻¹) :
    4 * P * T / η + 2 * (k + 1) * (2 * u ^ 30) ≤ u ^ 100 := by
  have hu0 : 0 ≤ u := by linarith
  have h1 : 4 * P * T / η ≤ 4 * u ^ 72 := by
    rw [hη, div_inv_eq_mul]
    calc 4 * P * T * u ^ 40 ≤ 4 * P * u ^ 30 * u ^ 40 := by gcongr
      _ ≤ 4 * u ^ 2 * u ^ 30 * u ^ 40 := by gcongr
      _ = 4 * u ^ 72 := by ring
  have h2 : 2 * (k + 1) * (2 * u ^ 30) ≤ 8 * u ^ 31 := calc
    2 * (k + 1) * (2 * u ^ 30) ≤ (4 * u) * (2 * u ^ 30) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 8 * u ^ 31 := by ring
  have h3 : 12 * u ^ 99 ≤ u ^ 100 := by rw [pow_succ' u 99]; gcongr; linarith
  have h4 : u ^ 72 ≤ u ^ 99 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : u ^ 31 ≤ u ^ 99 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

private lemma exists_discriminant_log_bound {k e r μ lam n : ℝ} (hk : 1 ≤ k) (hr : r ≤ 1) (homogeneous_pred : 0 ≤ lam)
    (hμ : 2 * μ ≤ lam ^ 2 * n) : (k * e + √r) / k + √(2 * μ / k) ≤ e + 1 + lam * √(n / k) := by
  have matrix_comparison_of_local_data : 0 < k := by linarith
  have h1 : (k * e + √r) / k ≤ e + 1 := by
    rw [div_le_iff₀ matrix_comparison_of_local_data]
    nlinarith [Real.sqrt_le_one.mpr hr]
  have h2 : √(2 * μ / k) ≤ lam * √(n / k) := calc
    √(2 * μ / k) ≤ √(lam ^ 2 * (n / k)) := by rw [← mul_div_assoc]; gcongr
    _ = lam * √(n / k) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq homogeneous_pred]
  linarith

theorem finite_weight_estimate_1 : finite_weight_condition := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S b C J t a e p m s hN hB hn hαγ hL hy hR ha hI hk hH hρ
    hD hs polynomial_criterion_of_level_bounds
  obtain ⟨matrix_comparison_of_local_data, prime_condition_of_integral_matrix⟩ := hk
  have h_loc_16021 : (0 : ℝ) ≤ J := by linarith [hB.twenty_le_index]
  have h_loc_14708 : (20 : ℝ) ≤ t := by linarith [hB.parameter_bounds_1.2.1, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := by linarith
  set u : ℝ := J ^ (1 / 20 : ℝ)
  have hu0 : 0 ≤ u := Real.rpow_nonneg h_loc_16021 _
  have ten_101 (j : ℕ) : J ^ ((j : ℝ) / 20) = u ^ j := rpow_div_eq_rpow_inv_pow h_loc_16021 j
  have h_loc_3793 : J = u ^ 20 := by rw [← ten_101]; norm_num
  have h_loc_15676 : (t ^ (b + 30)) ^ 10 ≤ (u ^ 2) ^ 10 := by
    rw [← pow_mul, ← pow_mul, mul_comm, ← h_loc_3793]; exact hB.scale_pow_le_3
  have denominator_mul_height_le_prod : t ^ (b + 30) ≤ u ^ 2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h_loc_15676
  have htu : t ^ 25 ≤ u := by
    refine (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num : (20 : ℕ) ≠ 0)).mp ?_
    calc (t ^ 25) ^ 20 ≤ (t ^ (b + 30)) ^ 10 := by
          rw [← pow_mul, ←
              pow_mul]; exact pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by linarith [hB.twenty_le_base])
      _ ≤ (u ^ 2) ^ 10 := h_loc_15676
      _ = u ^ 20 := by ring
  have h_loc_16547 (j : ℕ) (hj : j ≤ 25) : t ^ j ≤ u := (pow_le_pow_right₀ mem_base_of_mem_dvr_localizations hj).trans htu
  have h_loc_20539 : (20 : ℝ) ≤ u := by linarith [h_loc_16547 1 le_add_self, pow_one t]
  have blo_104 : u ≤ J := by rw [h_loc_3793]; exact le_self_pow₀ (by linarith) (by norm_num)
  have hku : (k : ℝ) ≤ u := prime_condition_of_integral_matrix.trans (h_loc_16547 9 (by norm_num))
  have h_loc_19585 : (H : ℝ) ≤ u := hH.trans (h_loc_16547 10 (by norm_num))
  have h_loc_15566 : (k : ℝ) * ρ ≤ u ^ 2 := calc
    (k : ℝ) * ρ ≤ t ^ 9 * t ^ (b + 16) := by gcongr
    _ ≤ t ^ (b + 30) := by rw [← pow_add]; exact pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by omega)
    _ ≤ u ^ 2 := denominator_mul_height_le_prod
  have h32 : J ^ (3 / 2 : ℝ) = u ^ 30 := by rw [← ten_101]; norm_num
  have hts' : ht s ≤ u ^ 30 := h32 ▸ polynomial_criterion_of_level_bounds
  have h_le_3987 : F.prime_cutoff_weight S ≤ u ^ 30 := by
    refine lifting_degree_decomposition h_loc_20539 (by positivity) hku ?_ (hN.combined_degree_bound_4.trans (h_loc_16547 2 (by norm_num)))
      (by positivity) h_loc_15566 (by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * ρ))) ?_
    · exact hD.trans (by rw [← ten_101]; norm_num)
    · exact (Real.log_le_self (by positivity)).trans (by gcongr)
  refine ⟨h32 ▸ h_le_3987, ?_, ?_, ?_⟩
  ·
    rw [show J ^ 2 = u ^ 40 by rw [h_loc_3793]; ring]
    exact (configuration_translation_filtration_and_bound F S s hy hs).2.2.2.trans (fiber_weight_sum h_loc_20539 h_le_3987 (by positivity) h_loc_15566 hts')
  · rw [show J ^ (1 / 10 : ℝ) = u ^ 2 by rw [← ten_101]; norm_num]
    exact_mod_cast h_loc_15566
  have h_le_2342 : u ^ 200 ≤ S.scale_power_ceiling :=
      by rw [show u ^ 200 = J ^ 10 by rw [h_loc_3793]; ring]; exact hN.scale_power_ceiling
  have h_le_4897 : 20 * u ≤ u ^ 200 := calc
    20 * u ≤ u * u := by gcongr
    _ = u ^ 2 := (sq u).symm
    _ ≤ u ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hp : 2 * k + 8 ≤ S.scale_power_ceiling ∧ 2 * H < S.scale_power_ceiling := by
    constructor
    · exact_mod_cast (show ((2 * k + 8 : ℕ) : ℝ) ≤ S.scale_power_ceiling by push_cast; linarith)
    · exact_mod_cast (show ((2 * H : ℕ) : ℝ) < S.scale_power_ceiling by push_cast; linarith)
  have hT : ht s + Real.log (H + 1) ≤ 2 * u ^ 30 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H + 1 by positivity)
    have : u ≤ u ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, h_loc_3793, inv_pow, ← pow_mul]
  refine finite_residue_criterion S _ _ _ _ _ _ _ _ _
    (finite_residue_index_condition F S s a e p m _ hn hαγ hL hy hR hI matrix_comparison_of_local_data hp hs hT).1 ?_ le_rfl ?_
  ·
    refine exists_discriminant_log_bound (Nat.one_le_cast.mpr matrix_comparison_of_local_data) ?_ S.lam.coe_nonneg ?_
    · rw [hη, ← div_eq_mul_inv, div_le_one (by positivity)]
      have : 4 * u ^ 2 ≤ u ^ 3 := by rw [pow_succ' u 2]; gcongr; linarith
      have : u ^ 3 ≤ u ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    · have hcb := (hN.prime_sum_term k _ (hku.trans blo_104) (by positivity)
        (ha.trans ((h_loc_16547 3 (by norm_num)).trans blo_104))).2
      have h_loc_18941 := (finite_index_criterion_12 n S.κ _ _ S.parameter_nonneg_4 hI).2
      obtain ⟨-, hκκ', -, hκ'⟩ := hN.int_to_lex_product
      have form_nonneg_of_mem : (0 : ℝ) ≤ n := n.cast_nonneg
      have : (n : ℝ) * (S.lam : ℝ) ^ 2 / (2 * t ^ 2) ≤ n * (S.lam : ℝ) ^ 2 / 800 := by
        gcongr; nlinarith
      have : (n : ℝ) * S.κ ≤ n * (2 / 5 * (S.lam : ℝ) ^ 2) := by gcongr; linarith
      linarith [mul_nonneg form_nonneg_of_mem (sq_nonneg (S.lam : ℝ))]
  ·
    rw [show J ^ 5 = u ^ 100 by rw [h_loc_3793]; ring]
    linarith [auxiliary_power_bound h_loc_20539 hku (by positivity) h_loc_15566 h_le_3987 hη]

end ExplicitBounds_1.FiniteWeights_6
