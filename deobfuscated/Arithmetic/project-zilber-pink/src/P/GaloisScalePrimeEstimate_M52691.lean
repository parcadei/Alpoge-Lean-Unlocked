module
public import P.ProfileBoundOfMeasurableBounded_M78193
public import P.GaloisProfileBaseChangeBound_M70160
public import P.GaloisMeasureCondition_M50202
public import P.BoundedMultiplierOfCellBounds_M46026
public import P.EvalWeightedHomogeneousScale_M55214
public import P.DistLeOfRareResidueError_M62434
public import P.UniformizationOfEncodingBounds_M73993

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem FlatUltrafilterModel.BaseChangeCompatibility.galois_scale_prime_estimate {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) (hS : 40000 ≤ S)
    {g : ℝ → ℝ≥0} (hgm : Measurable g) (h_le_4488 : ∀ μ, (g μ : ℝ) ≤ 1 / 4)
    (hP : ∀ P ∈ ω.S, 13 * Real.log ((P : ℕ) : ℝ) ≤ S) {β : L ≃ₐ[ℚ] L} {Q q : ℕ} [NeZero Q] [NeZero q]
    (h_arg_8612 : w.EncodingSizeBounds ω S 13 (fun _ : Unit => Q)) (h_loc_3705 : w.EncodingSizeBounds ω S 1 (fun _ : Unit => Q))
    (hq : w.EncodingSizeBounds ω S 1 (fun _ : Unit => q)) (h_le_6437 : ∀ P ∈ ω.S, 8 * ((P : ℕ) : ℝ) ^ 1 * S ^ 40 ≤ Q)
    (hlo_172 : (q : ℝ) * S ^ 20 ≤ Q) {K : ℝ} (hK0 : 0 ≤ K) (hKG : 12800 * K + 4 * S ^ 30 ≤ G)
    (h : w.BaseChangeCompatibility ω S 13 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence g) β (fun _ => Q) (800 * K) (10 / S)) :
    w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ => min (16 * g μ) 1) β (fun _ => q)
      (12800 * K + 4 * S ^ 30) (181 / S) := by
  have hS1 : 1 ≤ S := by linarith
  have h_loc_23704 : 0 ≤ S ^ 30 := pow_nonneg (by linarith) 30
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / S := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hus : u ≤ 1 / 40000 := by rw [hu]; exact one_div_le_one_div_of_le (by norm_num) hS
  have h_loc_20071 : 1 / S = u := hu.symm
  have h2u : 2 / S = 2 * u := by rw [hu]; ring
  have hlo_156 : 10 / S = 10 * u := by rw [hu]; ring
  have h_loc_15705 : 181 / S = 181 * u := by rw [hu]; ring
  have hst : ∀ m, 1 ≤ m → m ≤ 13 → ∀ (M : ℝ) (f : ℝ → ℝ≥0), Measurable f → 0 ≤ M →
      (∀ μ, (f μ : ℝ) ≤ M) → M ≤ S → prime_family_estimate ω S m (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence f) :=
    fun m h1 h13 M f hf hM hfM submodule_integrality => profile_bound_of_measurable_bounded hf hM hfM submodule_integrality h1 hS1 (fun P hP' => by
      have h0 : (0 : ℝ) ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
      have hm : (m : ℝ) ≤ 13 := by exact_mod_cast h13
      nlinarith [hP P hP', mul_le_mul_of_nonneg_right hm h0])
  have hg1 : ∀ μ, (g μ : ℝ) ≤ 1 := fun μ => (h_le_4488 μ).trans (by norm_num)
  have h_loc_24504 := hst 1 le_rfl (by norm_num) 1 g hgm zero_le_one hg1 (by linarith)
  have h1 : w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence g) β (fun _ => Q) (800 * K) (10 / S + 1 / S) := by
    intro X hX
    exact (h X hX).eventually_plane_integral_estimate hreg (by norm_num)
      (uniformization_of_encoding_bounds w hS1 hreg.2.1 (hst 13 (by norm_num) le_rfl 1 g hgm zero_le_one hg1 (by linarith)) h_arg_8612 hX) h_loc_24504
  have eval2_smul_of_is_homogeneous : (16 : ℝ≥0) • (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence g) =
      fun _ _ => profile_sequence (fun μ => 16 * g μ) := by
    funext P α m μ
    simp only [Pi.smul_apply, smul_eq_mul, profile_sequence]
    split_ifs <;> simp
  have h_measurable_21 : Measurable fun μ => 16 * g μ := hgm.const_mul 16
  have h_loc_18184 : ∀ μ, ((16 * g μ : ℝ≥0) : ℝ) ≤ 4 := fun μ => by push_cast; linarith [h_le_4488 μ]
  have h_loc_1543 := hst 1 le_rfl (by norm_num) 4 (fun μ => 16 * g μ) h_measurable_21 (by norm_num) h_loc_18184 (by linarith)
  have h2 := FlatUltrafilterModel.BaseChangeCompatibility.smul hreg h_loc_24504 (c := 16) (by push_cast; linarith) (by rw [eval2_smul_of_is_homogeneous]; exact h_loc_1543) h_loc_3705
    (by linarith) (by linarith) (by push_cast; linarith) h1
  rw [eval2_smul_of_is_homogeneous] at h2
  have h3 := FlatUltrafilterModel.BaseChangeCompatibility.bounded_multiplier_of_cell_bounds hreg h_loc_1543 (by simp; linarith) h_loc_3705 (fun _ => h_le_6437) (θ := 1)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) h2
  have h_loc_14297 : (fun (_ : Nat.Primes) (_ : Unit) (i : ℕ) (μ : ℝ) =>
      min (profile_sequence (fun μ => 16 * g μ) i μ) (1 : ℝ≥0)) = fun _ _ => profile_sequence fun μ => min (16 * g μ) 1 := by
    funext P α i μ
    simp only [profile_sequence]
    split_ifs <;> simp
  rw [h_loc_14297] at h3
  have h_loc_6669 : Measurable fun μ => min (16 * g μ) (1 : ℝ≥0) := h_measurable_21.min measurable_const
  have h_mem_1589 : ∀ μ, ((min (16 * g μ) 1 : ℝ≥0) : ℝ) ≤ 1 := fun μ => by
    exact_mod_cast (min_le_right (16 * g μ) (1 : ℝ≥0))
  have h4 := FlatUltrafilterModel.BaseChangeCompatibility.exi_100 hreg (hst 1 le_rfl (by norm_num) 1 _ h_loc_6669 zero_le_one h_mem_1589 (by linarith))
    (by simp; linarith) h_loc_3705 hq (fun _ => hlo_172) (by push_cast; linarith) (by push_cast; linarith) h3
  intro X hX
  exact (h4 X hX).mono (by push_cast; linarith) (by push_cast; linarith)


private theorem log_modulus_le_1 {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S iterated_ratio_closure : ℝ} {m Q : ℕ} (extension_size_le : w.extension_set_of_finset ≤ iterated_ratio_closure)
    (h_loc_3728 : 100 * iterated_ratio_closure ≤ Real.sqrt S) (hS0 : 0 ≤ S) (hQ : com_125.EncodingSizeBounds ω S m (fun _ : Unit => Q))
    (h_loc_2990 : Real.log Q ≤ 100 * iterated_ratio_closure) : w.EncodingSizeBounds ω S m (fun _ : Unit => Q) := by
  intro α
  refine ⟨?_, (hQ α).2⟩
  have hd : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.radial_contraction.finite_conjugates_of_integral_tuple
  have h_le_7788 : (100 : ℝ) ≤ w.extension_set_of_finset := w.radial_contraction.hundred
  have h_lt_325 : 0 ≤ iterated_ratio_closure := by linarith
  have hle_124 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  have hsq := Real.sq_sqrt hS0
  have h_ne_zero_1142 := Real.sqrt_nonneg S
  calc (Fintype.card w.D : ℝ) * Real.log (Q : ℝ) ≤ iterated_ratio_closure * (100 * iterated_ratio_closure) :=
        mul_le_mul (hd.trans extension_size_le) h_loc_2990 hle_124 h_lt_325
    _ ≤ S := by nlinarith [mul_le_mul h_loc_3728 h_loc_3728 (by positivity) h_ne_zero_1142]

theorem galois_field_of_measure_condition (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (h : galois_measure_condition L) : galois_profile_base_change_bound L := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c * c + 4 * c + 40, fun w ω β S G iterated_ratio_closure l Y q _inst hreg extension_size_le hL2 special_linear h_loc_23519 hW hT h_loc_3728 h_loc_7240 _ _ h_lt_43 h_loc_2689 hq h_loc_433 => ?_⟩
  have h_loc_2220 : 100 ≤ S := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hsq := Real.sq_sqrt hS0
  have h_ne_zero_1142 := Real.sqrt_nonneg S
  have exists_log_height_bound_of_monic : 200 ≤ Real.sqrt S := by linarith
  have h_le_3531 : 200 * Real.sqrt S ≤ S := by nlinarith
  have integral_polynomial_data_1 : 40000 ≤ S := by linarith
  have h_lt_325 : 0 ≤ iterated_ratio_closure := by linarith
  have h_loc_17299 : 100 * iterated_ratio_closure ≤ S := by linarith
  have h_loc_25097 : S ≤ l := (le_self_pow₀ hS1 (by omega)).trans h_loc_7240
  have hlo_200 : 0 < l := by linarith
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [ω.sum_fiber_eq_sum_sigma]; norm_num)
  have hζ : (S ^ (c * c + 4 * c + 40))⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  have h_lt_117 : ∀ P : Nat.Primes, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P => by exact_mod_cast P.2.pos
  have h_mem_2143 : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ≤ 2 * Y := fun P hP => by
    have h1 := (hT.1 P hP).2
    have h_mem_1528 : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hζ h_mem_1528]
  have h_loc_2902 : (1 : ℝ) ≤ Y := by
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast ω.seven_le_mem P₀ hP₀
    linarith [h_mem_2143 P₀ hP₀]
  have h_le_110 : ∀ P ∈ ω.S, Real.log ((P : ℕ) : ℝ) ≤ iterated_ratio_closure := fun P hP =>
    (Real.log_le_iff_le_exp (h_lt_117 P)).mpr (hW P hP).2
  have h_loc_3706 : Real.log Y ≤ iterated_ratio_closure := by
    have h_loc_12612 : (Y : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (hT.1 P₀ hP₀).1.le
    exact (Real.log_le_log (by linarith) h_loc_12612).trans (h_le_110 P₀ hP₀)
  have hinv : (S ^ (c * c + 4 * c + 40))⁻¹ ≤ (S ^ c)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) c) (pow_le_pow_right₀ hS1 (by nlinarith))
  have hT' : w.parameter_size_condition ω Y (S ^ c)⁻¹ := FlatUltrafilterModel.parameter_size_condition.mono w hinv hT
  obtain ⟨k, h_le_5630, h_cont_126, exists_compatible_local_transform⟩ := exists_scale_index c h_loc_2220 h_loc_7240
  obtain ⟨Q, h_ne_zero_368, h_loc_15316, h_le_6437, hlo_172, h_loc_2990⟩ :=
    prime_parameter_log_bound (ω := ω) (q := q) integral_polynomial_data_1 hL2 special_linear h_loc_17299 h_loc_2902 h_loc_3706 h_mem_2143 h_loc_433
  have : NeZero Q := ⟨h_ne_zero_368⟩
  have h_le_5902 : ∀ m ≤ 13, w.EncodingSizeBounds ω S m (fun _ : Unit => Q) := fun m hm =>
    log_modulus_le_1 extension_size_le h_loc_3728 (by linarith) (h_loc_15316 m hm) h_loc_2990
  have h_le_5085 : 8 * l ≤ l ^ 2 := by nlinarith
  have h_lt_1024 : (8 * l) ^ c ≤ (Y : ℝ) := by
    calc (8 * l) ^ c ≤ (l ^ 2) ^ c := pow_le_pow_left₀ (by linarith) h_le_5085 c
      _ = l ^ (2 * c) := by rw [pow_mul]
      _ ≤ l ^ (c * c + 4 * c + 40) := pow_le_pow_right₀ (by linarith) (by nlinarith)
      _ ≤ Y := h_loc_2689
  have h_loc_18329 : (8 * l) ^ 3 ≤ G := by
    have : (8 * l) ^ 3 ≤ l ^ 4 := by
      nlinarith [mul_le_mul_of_nonneg_left (show (512 : ℝ) ≤ l by linarith) (pow_nonneg hlo_200.le 3)]
    linarith
  have hsr := hc w ω β S G iterated_ratio_closure (100 * iterated_ratio_closure) (8 * l) Y 13 4 1 k Q hreg extension_size_le hT' hL2 special_linear h_loc_23519 h_loc_3706
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) h_cont_126 exists_compatible_local_transform h_lt_1024 h_loc_18329
    (h_le_5902 13 le_rfl) (by linarith) h_loc_2990 h_loc_3728
  obtain ⟨hgm, h_le_4488, h_arg_10799⟩ := truncated_scale_le_quarter h_le_5630 hlo_200
  have h_loc_22908 : exists_uniform_auxiliary_parameters (scale_factor k (8 * l)) (1 / (2 * ((4 : ℕ) : ℝ))) 1 =
      profile_sequence fun μ => (max (max (scale_factor k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal := by
    rw [show (1 / (2 * ((4 : ℕ) : ℝ))) = 1 / 8 by norm_num]
    exact auxiliary_profile_one _ (by norm_num)
  obtain ⟨hKG, h_finite_71⟩ := polynomial_error_le_both_bounds c integral_polynomial_data_1 hL2 h_loc_17299 h_loc_7240 h_lt_43
  have h13 : w.BaseChangeCompatibility ω S 13 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ =>
      (max (max (scale_factor k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal) β (fun _ => Q)
      (800 * (l * iterated_ratio_closure ^ (c + 1))) (10 / S) := by
    intro X hX
    have hx := hsr X hX
    rw [h_loc_22908] at hx
    exact hx.mono (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
  have h_lt_844 : ∀ P ∈ ω.S, 13 * Real.log ((P : ℕ) : ℝ) ≤ S := fun P hP => by linarith [h_le_110 P hP]
  have h4 := FlatUltrafilterModel.BaseChangeCompatibility.galois_scale_prime_estimate hreg integral_polynomial_data_1 hgm h_le_4488 h_lt_844 (h_le_5902 13 le_rfl) (h_le_5902 1 (by norm_num)) hq h_le_6437
    hlo_172 (mul_nonneg hlo_200.le (pow_nonneg h_lt_325 _)) hKG h13
  refine ⟨fun μ => min (16 * (max (max (scale_factor k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal) 1,
    (hgm.const_mul 16).min measurable_const, fun μ => min_le_right _ _, fun μ hμ => ?_, ?_⟩
  · apply min_eq_right
    have := h_arg_10799 μ hμ
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_ofNat]
    linarith
  · intro X hX
    exact (h4 X hX).mono h_finite_71 (by rw [div_le_div_iff_of_pos_right (by linarith)]; norm_num)

end com_125.Field.Quantitative_1
