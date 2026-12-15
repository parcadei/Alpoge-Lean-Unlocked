import P.WeightedResidueSubobject_M74154

open scoped NNReal
namespace w_arith.AllDegreesForm_1
open Ari_102 Ari_102.number_field_zeta_condition w_arith.E
open w_arith.E.PrimeSums (weight_pairing_of_twisted_conjugacy scale_index_1)

private theorem flat_model_scale_ge_twenty {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : PrimeSums.FlatUltrafilterModel d n) :
    (20 : ℝ) ≤ W.t := by
  linarith [W.contains_special_linear_2.two_le_order.2.1, Nat.cast_nonneg (α := ℝ) n]

private theorem parameter_pow_le_cutoff {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : PrimeSums.FlatUltrafilterModel d n) {i : ℕ}
    (hi : i ≤ 500) : W.t ^ i ≤ W.J := by
  have hb := W.contains_special_linear_2.twenty_le_exponent
  exact (pow_le_pow_right₀ (by linarith [flat_model_scale_ge_twenty W]) (by omega)).trans W.contains_special_linear_2.parameter_pow_le

private theorem prime_exceptional_set_estimate {n : ℕ} {t J : ℝ} (ht : 0 < t) (blo_104 : 0 < J)
    (htJ : t ^ 3 ≤ J) {𝔖 : Finset ℝ} (hc : 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3)
    (B : ℝ → Fin n → Finset Nat.Primes)
    (hB : ∀ z ∈ 𝔖, ∀ j, ((B z j).card : ℝ) ≤ 2 * t⁻¹ ^ 3 * scale_lift_block_sum_laws.finite_place_sum_bound J + 2 * J ^ 4) :
    ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤
      (scale_lift_block_sum_laws.finite_place_sum_bound J : ℝ) / 50 + J ^ 5 := by
  set bound : ℝ := 2 * t⁻¹ ^ 3 * scale_lift_block_sum_laws.finite_place_sum_bound J + 2 * J ^ 4 with hbound
  have hsum : (𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card ≤
      ∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
  have h_lt_1332 : ((∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card : ℕ) : ℝ) ≤ 𝔖.card * n * bound := by
    push_cast
    calc ∑ z ∈ 𝔖, ∑ j : Fin n, ((B z j).card : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, bound :=
          Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => hB z hz j
      _ = 𝔖.card * n * bound := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have h_loc_3363 : t ^ 3 * t⁻¹ ^ 3 = 1 := by field_simp
  have hinv : (n : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ 1 / 100 := by
    calc (n : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ (t ^ 3 / 100) * t⁻¹ ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (t ^ 3 * t⁻¹ ^ 3) / 100 := by ring
      _ = 1 / 100 := by rw [h_loc_3363]
  have hprimes := mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg (α := ℝ) (scale_lift_block_sum_laws.finite_place_sum_bound J))
  have differential_compatibility_5 : (n : ℝ) * 𝔖.card * (2 * J ^ 4) ≤ J / 100 * (2 * J ^ 4) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h_le_6234 : 0 ≤ J ^ 5 := by positivity
  calc ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤ 𝔖.card * n * bound :=
        le_trans (by exact_mod_cast hsum) h_lt_1332
    _ = 2 * ((n : ℝ) * 𝔖.card * t⁻¹ ^ 3 * scale_lift_block_sum_laws.finite_place_sum_bound J) + (n : ℝ) * 𝔖.card * (2 * J ^ 4) := by
        rw [hbound]; ring
    _ ≤ (scale_lift_block_sum_laws.finite_place_sum_bound J : ℝ) / 50 + J ^ 5 := by linarith

private theorem prime_residue_constant_bound {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : PrimeSums.FlatUltrafilterModel d n) :
    0 ≤ W.prime_residue_constant_1 ∧ W.prime_residue_constant_1 ≤ ((scale_index_1 W.b W.t : ℕ) : ℝ) ^ 2 * W.J / W.t ^ 17 := by
  have hB := W.contains_special_linear_2
  have hb := hB.twenty_le_exponent
  have h_loc_14708 := flat_model_scale_ge_twenty W
  have exc_101 : 0 ≤ W.t := by linarith
  have mem_base_of_mem_dvr_localizations : 1 ≤ W.t := by linarith
  have hc₀ : 0 ≤ W.c₀ := W.hA.nonneg
  have h_ne_zero_72 : W.prime_residue_constant_1 = 2 * W.t ^ 2 *
      (W.t ^ W.b * W.t ^ W.C + 2 * W.c₀ * (W.t ^ W.b * W.t ^ W.b * W.t ^ 10)) := by
    unfold PrimeSums.FlatUltrafilterModel.prime_residue_constant_1
    ring
  rw [h_ne_zero_72]
  refine ⟨by positivity, ?_⟩
  have h_le_3313 : 4 * W.t ^ 19 ≤ W.t ^ W.b := by
    calc 4 * W.t ^ 19 ≤ W.t * W.t ^ 19 := by nlinarith [pow_nonneg exc_101 19]
      _ = W.t ^ 20 := by ring
      _ ≤ W.t ^ W.b := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by omega)
  have h_le_2158 : 8 * W.t ^ 31 ≤ W.J := by
    calc 8 * W.t ^ 31 ≤ W.t * W.t ^ 31 := by nlinarith [pow_nonneg exc_101 31]
      _ = W.t ^ 32 := by ring
      _ ≤ W.J := parameter_pow_le_cutoff W (by norm_num)
  exact PrimeSums.FlatUltrafilterModel.quadratic_error_le_scaled_square W.t (W.t ^ W.b) (W.t ^ W.C) W.J W.c₀ _ mem_base_of_mem_dvr_localizations h_le_3313
    (pow_nonneg exc_101 _) hB.pow_le_index h_le_2158 hc₀ hB.two_le_order.2.2 PrimeSums.pow_le_majorant

theorem flat_model_finite_set_bound (h_loc_17340 : prime_residue_hypothesis) (h_loc_11844 : PrimeSums.analytic_bound_condition_1) (h_loc_3918 : PrimeSums.lattice_bound_condition)
    (int_109 : PrimeSums.ultrafilter_prime_residue_condition) (hK : PrimeSums.ultrafilter_modular_prime_condition)
    {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : PrimeSums.FlatUltrafilterModel d n) (𝔖 : Finset ℝ)
    (h𝔖 : ∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) (hc : 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3) :
    ∃ S : ThresholdIndexedPath d n, FiniteScaleParameters S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ' ∧
      S.W ⊆ prime_window_2 W.J ∧ S.κ' = Pri_101.finite_spectrum_bound (weight_pairing_of_twisted_conjugacy W.t) W.Λ ∧ S.lam = (scale_index_1 W.b W.t : ℝ≥0) := by
  have hB := W.contains_special_linear_2
  have hb := hB.twenty_le_exponent
  have h_loc_14708 := flat_model_scale_ge_twenty W
  have exc_101 : 0 ≤ W.t := by linarith
  have h_lt_269 : 0 < W.t := by linarith
  have h_loc_7132 : 0 < W.J := by linarith [hB.scale_power_mul_succ_le]
  have hJ1 : 1 ≤ W.J := by linarith [hB.scale_power_mul_succ_le]
  have h_loc_16295 : (361 : ℝ) ^ 2 ≤ W.J := by
    have h4 : (20 : ℝ) ^ 4 ≤ W.t ^ 4 := pow_le_pow_left₀ (by norm_num) h_loc_14708 4
    have := parameter_pow_le_cutoff W (i := 4) (by norm_num)
    norm_num at h4 ⊢
    linarith
  have h_le_8777 : W.t ^ 2 ≤ 2 * W.J := by linarith [parameter_pow_le_cutoff W (i := 2) (by norm_num)]
  have h_le_3999 : W.t ^ 3 ≤ W.J := parameter_pow_le_cutoff W (by norm_num)
  have hlift : ∀ (z : ℝ) (j : Fin n), ∃ (y : A.M.F) (B : Finset Nat.Primes),
      W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J →
      A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y W.prime_power_level ∧
        d.D y ≤ (1 + W.residue_constant_3) * ((j : ℕ) + 1) * PrimeSums.exists_integral_lift_of_integer W.t W.Λ * z + W.prime_residue_constant_1 ∧
        (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * scale_lift_block_sum_laws.finite_place_sum_bound W.J + 2 * W.J ^ 4 ∧
        ∀ P ∈ prime_window_2 W.J, P ∉ B → ∃ E,
          modular_observable_condition ((P : ℕ) ^ n) (fun _ : Unit => PrimeLocalAnalysis.sized_of_auxiliary_bounds z 0) E (W.J⁻¹ ^ 4) ∧
            dist (A.map_105 P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.residue_constant := by
    intro z j
    by_cases hz : W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J
    · obtain ⟨y, B, h⟩ := h_loc_11844 W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := h_loc_11844 W j (W.t ^ 2) le_rfl h_le_8777
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B h_mem_824 using hlift
  set reduction_of_canonical_height_hypotheses : Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin n => B z j
  have h_loc_9509 : (reduction_of_canonical_height_hypotheses.card : ℝ) ≤ (scale_lift_block_sum_laws.finite_place_sum_bound W.J : ℝ) / 50 + W.J ^ 5 :=
    prime_exceptional_set_estimate h_lt_269 h_loc_7132 h_le_3999 hc B fun z hz j => by
      obtain ⟨-, -, -, hcard, -⟩ := h_mem_824 z j (h𝔖 z hz)
      exact hcard
  obtain ⟨hcard, h_mem_156⟩ := h_loc_17340 W.J h_loc_16295 reduction_of_canonical_height_hypotheses h_loc_9509
  have hsub : prime_window_2 W.J \ reduction_of_canonical_height_hypotheses ⊆ prime_window_2 W.J := Finset.sdiff_subset
  have hKW := hK W
  refine ⟨{
    c₀ := W.c₀
    hA := W.hA
    W := prime_window_2 W.J \ reduction_of_canonical_height_hypotheses
    pmin := ⌈W.J ^ 10⌉₊
    residue_polynomial_1 := 11 * W.t
    hP := fun P hP => by
      obtain ⟨-, -, hceil, exh_100⟩ := h_mem_156 P (hsub hP)
      exact ⟨hceil, exh_100.trans (by linarith [hB.derivation_bound_of_gauss_valuation])⟩
    lam := (scale_index_1 W.b W.t : ℝ≥0)
    κ := PrimeSums.exists_integral_lift_of_integer W.t W.Λ
    κ₁ := PrimeSums.frequency_weight_1 W.t W.Λ
    κ' := Pri_101.finite_spectrum_bound (weight_pairing_of_twisted_conjugacy W.t) W.Λ
    parameter_nonneg_4 := le_trans (by positivity) hKW.1
    residue_coordinate_1 := W.prime_residue_constant_2
    ζ := W.ζ
    ζ' := W.ζ'
    moment_bounds_of_normalization := fun P hP => (int_109 W P (hsub hP)).1
    unit := fun P hP => by
      obtain ⟨-, -, -, hunit⟩ := int_109 W P (hsub hP)
      exact hunit
    exact := fun P hP => (int_109 W P (hsub hP)).2.1
    mab_100 := fun P hP => by
      obtain ⟨-, -, h_loc_19040, -⟩ := int_109 W P (hsub hP)
      exact h_loc_19040
    residue_map := W.ultrafilter_residue_scale
    valuation_det_le_of_span := fun P hP => (h_loc_3918 W).1 P (hsub hP)
    sizes := 𝔖
    nonneg_of_sq_le := fun z hz => le_trans (pow_nonneg exc_101 2) (h𝔖 z hz).1
    residue_parameter_eq := W.prime_power_level
    hL := W.residue_constant_3
    galois_integral_label := W.prime_residue_constant_1
    eL := W.residue_constant
    weight_eq_inv_fourth := W.J⁻¹ ^ 4
    lift := y
    prime_finset_condition_3 := by
      intro z hz j
      obtain ⟨hfin, outside_exceptional_primes, exists_weighted_homogeneous_monic_relation, -, h_loc_19040⟩ := h_mem_824 z j (h𝔖 z hz)
      refine ⟨hfin, outside_exceptional_primes, exists_weighted_homogeneous_monic_relation,
        fun P hP => h_loc_19040 P (hsub hP) fun h_loc_24806 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, h_loc_24806⟩⟩
    ThetaAdditionLaw := ⌊W.J ^ (1 / 4 : ℝ)⌋₊
    auxiliary_matrix_minor := W.J ^ 3
    η := W.J⁻¹ ^ 2
    one_le := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    inv_sq_pos := pow_pos (inv_pos.2 h_loc_7132) 2 }, ?_, rfl, rfl, rfl, rfl, hsub, rfl, rfl⟩
  refine
    { card := hcard
      exists_group_factorization := fun P hP => by
        obtain ⟨hlo, hhi, -, -⟩ := h_mem_156 P (hsub hP)
        exact ⟨hlo, hhi⟩
      pmin := Nat.le_ceil _
      residue_polynomial_1 := rfl
      c₀ := hB.two_le_order.2.2
      lam := NNReal.coe_natCast _
      exists_integral_lift_of_integer := ?_
      residue_coordinate_1 := ?_
      residue_map := ?_
      residue_parameter_eq := Nat.floor_le (pow_nonneg exc_101 _)
      hL := rfl
      galois_integral_label := ?_
      eL := ?_
      weight_eq_inv_fourth := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      ThetaAdditionLaw := rfl
      auxiliary_matrix_minor := rfl
      η := rfl }
  all_goals simp only [NNReal.coe_natCast]
  · exact hKW
  · unfold PrimeSums.FlatUltrafilterModel.prime_residue_constant_2 weight_pairing_of_twisted_conjugacy
    refine ⟨by positivity, le_of_eq ?_⟩
    ring
  · exact (h_loc_3918 W).2
  · exact prime_residue_constant_bound W
  · unfold PrimeSums.FlatUltrafilterModel.residue_constant
    have h_le_8493 : 5 ≤ W.b := by omega
    refine PrimeSums.FlatUltrafilterModel.power_error_le_scaled_length W.t _ (W.b - 5) h_loc_14708 (by omega) ?_
    rw [← pow_add, Nat.sub_add_cancel h_le_8493]
    exact PrimeSums.pow_le_majorant

end w_arith.AllDegreesForm_1
