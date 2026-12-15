module

public import P.ScaleRadiusOfBoundedFiltration_M41166
public import P.WeightedSumOnCountFibre_M95182
public import P.MatrixActionMemOfMapsLe_M07785
public import P.MeasureBoundOfDegreeDefect_M33033
public import P.LogCeilingProductLe_M69180

@[expose] public section

noncomputable section
namespace com_125.EquivariantRadialContraction
open Ari_102 Ari_102.DenseRationalPlaceSystem MetricCone

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)

theorem scale_radius_of_bounded_filtration {y : A.M.F} {R N : ℕ} (hN : 0 < N) (h : weighted_atlas_transform.is_bounded_integral_filtration y R) : scale_radius_condition_1 y (N : ℝ)⁻¹ R := by
  obtain ⟨h1, h2, h3⟩ := h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun a => ?_, h2, fun a ha => ?_⟩
  · have e : a / (N : ℝ)⁻¹ = a * N := by rw [div_inv_eq_mul]
    rw [e]
    have c1 : a * N ≤ (⌈a * N⌉ : ℝ) := Int.le_ceil _
    have c2 : ⌈a * (N : ℝ)⌉ ≤ ⌈a⌉ * (N : ℤ) := Int.ceil_le.mpr (by
      push_cast; exact mul_le_mul_of_nonneg_right (Int.le_ceil a) hN'.le)
    have h_loc_22604 : (⌈a * (N : ℝ)⌉ : ℝ) ≤ (⌈a⌉ : ℝ) * N := by exact_mod_cast c2
    have hab : a ≤ (N : ℝ)⁻¹ * ⌈a * N⌉ := by
      calc a = (N : ℝ)⁻¹ * (a * N) := by field_simp
        _ ≤ (N : ℝ)⁻¹ * ⌈a * N⌉ := mul_le_mul_of_nonneg_left c1 (inv_nonneg.mpr hN'.le)
    have hb : (N : ℝ)⁻¹ * ⌈a * N⌉ ≤ (⌈a⌉ : ℝ) := by
      calc (N : ℝ)⁻¹ * ⌈a * N⌉ ≤ (N : ℝ)⁻¹ * ((⌈a⌉ : ℝ) * N) :=
            mul_le_mul_of_nonneg_left h_loc_22604 (inv_nonneg.mpr hN'.le)
        _ = ⌈a⌉ := by field_simp
    have hc : ⌈(N : ℝ)⁻¹ * ⌈a * N⌉⌉ = ⌈a⌉ :=
      le_antisymm (Int.ceil_le.mpr hb) (Int.ceil_mono hab)
    rw [h1 a, h1 ((N : ℝ)⁻¹ * ⌈a * N⌉), hc]
  · rw [h1 a]
    have hlt : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.mpr (by exact_mod_cast ha)
    have hle : ((R : ℝ) + 1) ≤ (⌈a⌉ : ℝ) := by
      have : (R : ℤ) + 1 ≤ ⌈a⌉ := hlt
      exact_mod_cast this
    apply le_antisymm _ bot_le
    calc y.step (⌈a⌉ : ℝ) ≤ y.step ((R : ℝ) + 1) := y.anti hle
      _ = ⊥ := h3

theorem trace_span_smul_eq {B : ℕ} [NeZero B] {I : Fin B → Finset prime_measure_index}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) (ν : LocalDivisorSpaces A) (c : Nat.Primes → Fin B) {a : ℝ}
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (size_le : ∀ i, coprime_power_twist_height_bound.size ν c i ≤ a) {C : ℝ} (hC : 18 * 96 + 33 ≤ C)
    {y : A.M.F} {R : ℕ} (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (h_loc_2841 : ∀ N : ℕ, 0 < N → scale_radius_condition_1 y (N : ℝ)⁻¹ R)
    (h_mem_2130 : isi_100 y.exists_maximal_ideal_of_valuation ≤ R) :
    -d.local_divisor_weight ν y ≤ 5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * isi_100 y.exists_maximal_ideal_of_valuation +
      C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.pos B
  obtain ⟨h_loc_2926, h_arg_12689, h_le_1699, h_le_7586, h_le_1006⟩ := fractional_power_bounds hB1
  have ha0 : 0 ≤ a := le_trans (coprime_power_twist_height_bound.log_bound_add_nonneg ν c ⟨0, NeZero.pos B⟩) (size_le _)
  have form_nonneg_of_mem : 0 ≤ isi_100 y.exists_maximal_ideal_of_valuation := dist_nonneg
  have hlo_118 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h_loc_5194 : Real.log 2 ≤ Real.log (2 + R * B * a) :=
    Real.log_le_log (by norm_num) (by have h0 : 0 ≤ (R : ℝ) * B * a := (by positivity); linarith)
  have exc_100 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hℓ : (1 / 2 : ℝ) ≤ Real.log (2 + R * B * a) := le_trans exc_100 h_loc_5194
  have h_loc_18716 : -d.local_divisor_weight ν y ≤ B * a * isi_100 y.exists_maximal_ideal_of_valuation := by
    have := coprime_power_twist_height_bound.neg_local_divisor_weight_le d ν c size_le Finset.univ exists_map_of_commuting_action
    rwa [coprime_power_twist_height_bound.filtered_generator_evaluation] at this
  have pol_110 : 0 ≤ 5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * isi_100 y.exists_maximal_ideal_of_valuation := by positivity
  have analytic_geometry : (0 : ℝ) ≤ C := by linarith
  by_cases h_mem_2233 : a ≤ 1 ∨ R = 0
  · have h1 : (B : ℝ) * a * isi_100 y.exists_maximal_ideal_of_valuation ≤ B * R := by
      rcases h_mem_2233 with h | h
      · have : a * isi_100 y.exists_maximal_ideal_of_valuation ≤ 1 * R := mul_le_mul h h_mem_2130 form_nonneg_of_mem (by norm_num)
        have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg B : (0 : ℝ) ≤ B)
        linarith
      · have : isi_100 y.exists_maximal_ideal_of_valuation ≤ 0 := by rw [h] at h_mem_2130; simpa using h_mem_2130
        have : isi_100 y.exists_maximal_ideal_of_valuation = 0 := le_antisymm this form_nonneg_of_mem
        rw [this, h]; simp
    have h2 : (B : ℝ) * R ≤ (B : ℝ) ^ (3 / 2 : ℝ) * R := mul_le_mul_of_nonneg_right h_le_1006 hlo_118
    have h3 : (B : ℝ) ^ (3 / 2 : ℝ) * R ≤ C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
      have hp : 0 ≤ (B : ℝ) ^ (3 / 2 : ℝ) * R := by positivity
      have : (1 : ℝ) ≤ C * Real.log (2 + R * B * a) := by
        have := mul_le_mul (show (1761 : ℝ) ≤ C by linarith) hℓ (by norm_num) analytic_geometry
        linarith
      have := mul_le_mul_of_nonneg_left this hp
      linarith
    linarith
  · push_neg at h_mem_2233
    obtain ⟨harnack_imaginary_part, h_ne_zero_1222⟩ := h_mem_2233
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h_ne_zero_1222
    have ha : 0 < a := by linarith
    set β := (B : ℝ) ^ (3 / 4 : ℝ) with h_arg_7427
    set N := ⌈2 * (B : ℝ) * a ^ 2⌉₊ with h_loc_22791
    have h_le_6489 : 2 * (B : ℝ) * a ^ 2 ≤ N := Nat.le_ceil _
    have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    set δ := (N : ℝ)⁻¹ with h_arg_13908
    have hδ : 0 < δ := inv_pos.mpr hN'
    have h_loc_5041 : ((R * N : ℕ) : ℝ) * δ = R := by rw [h_arg_13908]; push_cast; field_simp
    have hr1 : (1 : ℝ) ≤ ((R * N : ℕ) : ℝ) := by
      have : 1 ≤ R * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero h_ne_zero_1222 hN.ne')
      exact_mod_cast this
    have hr : δ ≤ ((R * N : ℕ) : ℝ) * δ := le_mul_of_one_le_left hδ.le hr1
    set ϱ := isi_100 y.exists_maximal_ideal_of_valuation + 1 / a with h_arg_6095
    have h_loc_1054 : 0 < ϱ := by positivity
    have h_le_7934 : 1 ≤ a * ϱ := by
      rw [h_arg_6095, mul_add, mul_one_div_cancel ha.ne']
      have := mul_nonneg ha.le form_nonneg_of_mem
      linarith
    set Λ := 2 * β * a / ϱ with h_arg_9361
    have hΛ : 0 < Λ := by positivity
    set ε := 96 * (((R * N : ℕ) : ℝ) * δ) * Real.log (2 * (((R * N : ℕ) : ℝ) * δ) / δ) / 2 +
      3 / 2 * Λ * (((R * N : ℕ) : ℝ) * δ) * δ with h_arg_3884
    have h_loc_10641 : 0 ≤ Real.log (2 * (((R * N : ℕ) : ℝ) * δ) / δ) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hδ]; linarith
    have hε : 0 < ε := by
      have : 0 < 3 / 2 * Λ * (((R * N : ℕ) : ℝ) * δ) * δ := by positivity
      have : 0 ≤ 96 * (((R * N : ℕ) : ℝ) * δ) * Real.log (2 * (((R * N : ℕ) : ℝ) * δ) / δ) / 2 := by
        positivity
      linarith
    have hz : y ∈ coprime_power_twist_height_bound.FiniteSetWithZeroAndFinset A δ (((R * N : ℕ) : ℝ) * δ) := ⟨exists_map_of_commuting_action, by rw [h_loc_5041]; exact h_loc_2841 N hN⟩
    obtain ⟨t, ht, noe_100⟩ := coprime_power_twist_height_bound.exists_lipschitz_remainder d ν c hI fixed size_le (measure_bound_of_degree_defect d le_rfl) hδ hΛ hε hr
      le_rfl hz
    have h_loc_12897 : β ^ 2 = (B : ℝ) * √(B : ℝ) := by rw [h_loc_2926, h_arg_12689]
    have hch := quadratic_error_le_linear h_le_1699 h_loc_12897 (Nat.cast_nonneg B) ha h_loc_1054 hε.le rfl ht
    have h_le_8173 : isi_100 y.exists_maximal_ideal_of_valuation ^ 2 ≤ ϱ ^ 2 := by
      have : isi_100 y.exists_maximal_ideal_of_valuation ≤ ϱ := by
        have h0 : 0 < 1 / a := (by positivity)
        rw [h_arg_6095]; linarith
      exact pow_le_pow_left₀ form_nonneg_of_mem this 2
    have h_le_4448 : Λ / 2 * isi_100 y.exists_maximal_ideal_of_valuation ^ 2 ≤ Λ / 2 * ϱ ^ 2 := mul_le_mul_of_nonneg_left h_le_8173 (by positivity)
    have congruent_one_pow : ε ≤ 192 * R * Real.log (2 + R * B * a) + 3 / 2 * R := by
      have e1 : 2 * (R : ℝ) / δ = 2 * R * N := by
        rw [h_arg_13908, div_inv_eq_mul]
      have hm := log_ceiling_product_le hR1 hB1 harnack_imaginary_part.le
      have h_le_102 : Λ * δ ≤ 1 := by
        rw [h_arg_9361, h_arg_13908, div_mul_eq_mul_div, div_le_one (by positivity)]
        have h1 : 2 * β * a ≤ 2 * B * a := by
          have := mul_le_mul_of_nonneg_right h_le_7586 ha.le
          linarith
        have h2 : 2 * (B : ℝ) * a ≤ 2 * B * a ^ 2 * ϱ := by
          have : 2 * (B : ℝ) * a * 1 ≤ 2 * B * a * (a * ϱ) := mul_le_mul_of_nonneg_left h_le_7934 (by positivity)
          linarith
        have h3 : 2 * (B : ℝ) * a ^ 2 * ϱ ≤ N * ϱ := mul_le_mul_of_nonneg_right h_le_6489 h_loc_1054.le
        calc 2 * β * a * (N : ℝ)⁻¹ ≤ (N * ϱ) * (N : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hN'.le)
          _ = ϱ := by field_simp
      rw [h_arg_3884, h_loc_5041, e1]
      have : 3 / 2 * Λ * R * δ ≤ 3 / 2 * R := by
        have := mul_le_mul_of_nonneg_left h_le_102 (by positivity : (0 : ℝ) ≤ 3 / 2 * R)
        linarith
      have : 96 * (R : ℝ) * Real.log (2 * R * N) / 2 ≤ 192 * R * Real.log (2 + R * B * a) := by
        have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 48 * R)
        linarith
      linarith
    have hsum : -d.local_divisor_weight ν y ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by linarith
    have h_loc_5433 : 3 * β * a * ϱ = 3 * β * a * isi_100 y.exists_maximal_ideal_of_valuation + 3 * β := by
      rw [h_arg_6095]; field_simp
    have h_mem_1689 : 3 * β ≤ 3 * β ^ 2 * R := by
      have e1 : β * 1 ≤ β * β := mul_le_mul_of_nonneg_left h_le_1699 (by linarith)
      have e2 : β ^ 2 * 1 ≤ β ^ 2 * R := mul_le_mul_of_nonneg_left hR1 (sq_nonneg _)
      have spe_100 : β ^ 2 = β * β := sq β
      linarith [e1, e2, spe_100]
    have h_ne_zero_1056 : 0 ≤ β ^ 2 := sq_nonneg β
    have h_loc_102 : 9 * β ^ 2 * ε ≤ 9 * β ^ 2 * (192 * R * Real.log (2 + R * B * a) + 3 / 2 * R) :=
      mul_le_mul_of_nonneg_left congruent_one_pow (by positivity)
    have hfin : -d.local_divisor_weight ν y ≤ 3 * β * a * isi_100 y.exists_maximal_ideal_of_valuation + 1761 * β ^ 2 * R * Real.log (2 + R * B * a) := by
      have : 33 / 2 * β ^ 2 * R ≤ 33 * β ^ 2 * R * Real.log (2 + R * B * a) := by
        have hp : 0 ≤ β ^ 2 * R := by positivity
        have := mul_le_mul_of_nonneg_left hℓ hp
        linarith
      linarith
    rw [h_loc_2926] at hfin
    have hp : 0 ≤ (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
      have : 0 ≤ Real.log (2 + R * B * a) := by linarith
      positivity
    have h5 : 3 * β * a * isi_100 y.exists_maximal_ideal_of_valuation ≤ 5 * β * a * isi_100 y.exists_maximal_ideal_of_valuation := by
      have : 0 ≤ β * a * isi_100 y.exists_maximal_ideal_of_valuation := by positivity
      linarith
    have abv_100 : 1761 * ((B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)) ≤
        C * ((B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)) := mul_le_mul_of_nonneg_right (by linarith) hp
    linarith

theorem prime_bound_of_measure_bound {C : ℝ} (hC : 18 * 96 + 33 ≤ C) : d.local_divisor_weight_lower_bound_1 C := by
  intro B I g ν c a hI hfix hsize y R exists_map_of_commuting_action hy
  haveI : NeZero B := ⟨by rintro rfl; exact (c ⟨2, Nat.prime_two⟩).elim0⟩
  have h_loc_19603 : ∀ ℓ ∈ (coprime_power_twist_height_bound.move ν g⁻¹).supp, ∀ h ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I (c ℓ))),
      h • (coprime_power_twist_height_bound.move ν g⁻¹).n ℓ = (coprime_power_twist_height_bound.move ν g⁻¹).n ℓ := by
    intro ℓ hℓ h hh
    show h • (g⁻¹ • ν.n ℓ) = g⁻¹ • ν.n ℓ
    have := hfix ℓ hℓ h hh
    calc h • (g⁻¹ • ν.n ℓ) = g⁻¹ • ((g * h * g⁻¹) • ν.n ℓ) := by
          rw [smul_smul, smul_smul]; congr 1; group
      _ = g⁻¹ • ν.n ℓ := by rw [this]
  have hsize' : ∀ i, coprime_power_twist_height_bound.size (coprime_power_twist_height_bound.move ν g⁻¹) c i ≤ a := fun i => by
    rw [coprime_power_twist_height_bound.size_invariant_under_permutation]; exact hsize i
  have key := trace_span_smul_eq d hI (coprime_power_twist_height_bound.move ν g⁻¹) c h_loc_19603 hsize' hC
    (y := A.toNormalizedMeasureAction.aeval_preserves_congruence g⁻¹ y) (exists_map_of_commuting_action.aeval_preserves_congruence g⁻¹)
    (fun N hN => coprime_power_twist_height_bound.scale_radius_preserved g⁻¹ (scale_radius_of_bounded_filtration hN hy))
    (by rw [coprime_power_twist_height_bound.norm_action_invariant]; exact PrimeMatrixConstructions.size_le_of_bounded_filtration hy)
  rw [coprime_power_twist_height_bound.local_divisor_weight_invariant d ν g⁻¹ exists_map_of_commuting_action, coprime_power_twist_height_bound.norm_action_invariant] at key
  exact key

end com_125.EquivariantRadialContraction
