module
public import P.UniformBoundOfNormalizedScaling_M93748
public import P.FiberSeriesCompatibility_M96601
public import P.LocalPolynomialEstimate_M48850
public import P.FamilySizeLeIterate_M46406

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {Γ : ℕ → ℕ} {hT : FramePoleHypotheses} {s : WeightedBasisData} {d b : ℕ} {ψ φ : Type}

theorem LocalPolynomialData.PlaceAssignment.local_height_family_bound [Finite ψ] [Finite φ] (hΓ : polynomial_system_local_height_estimate Γ) (hs : s.SeparatedBasisData)
    (hb : s.UniformBasisBound b) (hd : d ≤ b) {V : LocalHeightFamily hT s d Unit} (hV : V.UniformBasisBound b) {m : ℕ} (hm : 0 < m)
    (hmb : m ≤ b) (hψ : Nat.card ψ ≤ b) (hφ : Nat.card φ ≤ b) {c : PivotPairData s ψ φ} (hc : c.UniformBasisBound b)
    (hp : c.power = s.weighted_basis_size) (hl : ∀ i, c.lines i = LocalPolynomialData.support_index_locus (c.index_sets i))
    (F : (V.C ()).PlaceAssignment c (V.lam ()) ((m : ℝ)⁻¹ * V.J ())) :
    V.J () < ((jump_1^[7] Γ)^[100] b : ℕ) * (V.X ()).size := by
  set H := jump_1^[7] Γ with h_arg_11003
  have hG : Num_100 Γ := hΓ.1
  have hH : Num_100 H := hG.prime_power_window_iterate_jump_1 7
  set b' := H^[5] b with h_arg_5420
  have h1b : 1 ≤ b := by omega
  obtain ⟨t, ht⟩ := hV.fiber_series_compatibility hG hs hb hd c hp (δ := (m : ℝ)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hm)) (fun _ : Unit => F)
  obtain ⟨h_loc_16015, h_loc_21243, hbase, h_loc_7251, h_arg_14749⟩ := ht ()
  have blo_104 := V.one_le_log_norm_discr_sum ()
  have hB : 0 ≤ (m : ℝ)⁻¹ * V.J () := by positivity
  have h_loc_13168 : (m : ℝ)⁻¹ * V.J () ≤ V.J () :=
    mul_le_of_le_one_left (by linarith) (inv_le_one_of_one_le₀ (by exact_mod_cast hm))
  obtain ⟨hU, hq⟩ := F.auxiliary_index_card_le hB h_loc_13168
  obtain ⟨h_mem_1036, h_arg_14679, h_loc_2456⟩ := h_loc_21243.auxiliary_index_card_le hG hb hd hV hc (hU.trans h1b) (hq.trans h1b)
  have abv_100 : jump_1^[6] Γ b ≤ H b := hG.iterate_jump_le_add 6 1 b
  have height_linear_forms_le : ∀ {x}, x ≤ H b → x ≤ b' := fun hx => hH.up (i := 1) (j := 5) (by rwa [Function.iterate_one]) (by norm_num)
  have h_ne_zero_1195 : b ≤ b' := hH.hei_100 (b := b) 5 le_rfl
  have hg : s.σ.g ≤ b := hb.model.prime_matrix_condition_of_siegel_geometry
  have hb' : 32 * (8 * s.σ.g - 8) * m ≤ b' :=
    hH.mat_101 (hH.mat_101 (hH.exists_uniform_auxiliary_threshold (i := 1) (by norm_num))
      (hH.functional_sub_le_of_replacement (hH.mat_101 (hH.exists_uniform_auxiliary_threshold (i := 0) (by norm_num)) (hH.hei_100 2 hg)))) (hH.hei_100 4 hmb)
  have h_loc_7593 : jump_1^[3] Γ b' ≤ H^[6] b := hG.le_iterate_jump_succ (l := 7) (by norm_num) le_rfl
  have hA : H b * jump_1^[3] Γ b' ≤ H^[100] b :=
    hH.up (hH.mat_101 (i := 6) (hH.up (i := 1) (by rw [Function.iterate_one]) (by norm_num)) h_loc_7593) (by norm_num)
  have h_le_4628 : jump_1^[3] Γ b' ≤ H^[100] b := hH.up h_loc_7593 (by norm_num)
  have hSB : s.weighted_basis_size_1 ≤ (H b : ℕ) :=
    (WeightedBasisData.UniformBasisBound.family_size_le_iterate hG (i := 0) (b := b) hb).trans
      (Nat.cast_le.mpr (hG.le_jump_iterate_of_le (k := 1) (hG.le_jump_of_le_iterate (n := 40) (by norm_num) le_rfl) (by norm_num)))
  simp only [← h_arg_11003] at h_mem_1036 h_arg_14679 h_loc_2456
  clear_value b' H
  by_contra hlt
  have h_loc_15676 : ((H^[100] b : ℕ) : ℝ) * (V.X ()).size ≤ V.J () := not_lt.mp hlt
  have hsize := (V.X ()).one_le_prod_max_abs_1
  have hpos : (0 : ℝ) < (jump_1^[3] Γ b' : ℕ) := by exact_mod_cast ((hG.prime_power_window_iterate_jump_1 3).weight_lt_of_boundary_bound b').trans_le' (Nat.zero_le _)
  have h_le_1577 : ((H b : ℕ) : ℝ) * (jump_1^[3] Γ b' : ℕ) ≤ (H^[100] b : ℕ) := by exact_mod_cast hA
  have h_loc_2300 : ((jump_1^[3] Γ b' : ℕ) : ℝ) ≤ (H^[100] b : ℕ) := by exact_mod_cast h_le_4628
  have hD : (V.X ()).size ≤ V.J () / (jump_1^[3] Γ b' : ℕ) := by
    rw [le_div_iff₀ hpos]
    calc (V.X ()).size * (jump_1^[3] Γ b' : ℕ) ≤ (H^[100] b : ℕ) * (V.X ()).size := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right h_loc_2300 (by linarith)
      _ ≤ V.J () := h_loc_15676
  have h_loc_24104 : ((H b : ℕ) : ℝ) ≤ V.J () / (jump_1^[3] Γ b' : ℕ) := by
    rw [le_div_iff₀ hpos]
    exact h_le_1577.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) hsize).trans h_loc_15676)
  have h_loc_13705 := WeightedBranchData.uniform_bound_of_normalized_scaling hΓ hT (by omega) (by rw [(V.X ()).finrank_eq]; exact hd.trans h_ne_zero_1195) blo_104
    (hb.mono h_ne_zero_1195) (hψ.trans h_ne_zero_1195) (hφ.trans h_ne_zero_1195) (hc.mono h_ne_zero_1195) h_loc_16015
    ⟨hbase.mono (height_linear_forms_le abv_100), h_mem_1036.mono (height_linear_forms_le le_rfl), fun p => (h_loc_7251 p).mono (height_linear_forms_le abv_100),
      fun _ _ _ => weighted_size_le _, fun _ _ _ => weighted_size_le _⟩
    (by rintro (p | f) z hz
        · exact height_linear_forms_le (abv_100.trans' (h_arg_14749 p z hz))
        · exact height_linear_forms_le (h_arg_14679 f z hz))
    (fun f => height_linear_forms_le (h_loc_2456 f))
    (fun v => .inr (F.place_witness_eq v)) (fun w => F.index_map_eq_1 w.maximalIdeal)
    ((V.X ()).number_field_log_bound_le_size.trans hD)
    (fun w z hz => by
      have := h_loc_21243.finite_place_generator_le_one F hl (V.reduced ()) w.maximalIdeal z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => (h_loc_21243.infinite_place_generator_bound F hl (V.reduced ()) v z hz).trans
      (hSB.trans (h_loc_24104.trans (by linarith [Real.add_one_le_exp (V.J () / (jump_1^[3] Γ b' : ℕ))]))))
  rw [h_loc_21243.place_sum_eq_log_difference F] at h_loc_13705
  have hK : (0 : ℝ) < (8 * s.σ.g - 8 : ℕ) := by
    have := s.σ.two_le
    exact_mod_cast (by omega : 0 < 8 * s.σ.g - 8)
  have h_loc_23758 : 32 * ((8 * s.σ.g - 8 : ℕ) : ℝ) * m ≤ (b' : ℕ) := by exact_mod_cast hb'
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by
    rw [← (V.X ()).finrank_eq]
    exact_mod_cast Module.finrank_pos
  have h_loc_4271 := F.local_exponent_sum_sub_correction
  have hL : 0 ≤ Real.log F.q - 2 * Real.log F.U := h_loc_4271.trans' (div_nonneg hB (by positivity))
  have h_loc_13515 : V.J () / (b' : ℕ) ≤ (m : ℝ)⁻¹ * V.J () / (32 * (8 * s.σ.g - 8 : ℕ)) := by
    calc V.J () / (b' : ℕ) ≤ V.J () / (32 * ((8 * s.σ.g - 8 : ℕ) : ℝ) * m) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) h_loc_23758
      _ = (m : ℝ)⁻¹ * V.J () / (32 * (8 * s.σ.g - 8 : ℕ)) := by field_simp
  exact lt_irrefl _ ((h_loc_4271.trans (le_mul_of_one_le_left hL exists_normalized_moment_derivative)).trans_lt (h_loc_13705.trans_le h_loc_13515))

end w_arith.scalar_extension_condition_1
