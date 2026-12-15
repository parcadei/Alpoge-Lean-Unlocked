import P.FiberDegreeBounds_M00430

noncomputable section

namespace w_arith.AbelianHeights_1.WeierstrassModelHeights

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace group_height_conjecture_holds

theorem valuation_ring_comparison {R : Type} [CommRing R] (P : Ideal R) (hP : P.IsPrime) {k : ℕ} (hk : k ≠ 0)
    (h : ((2 ^ k * (16 * 2 ^ k - 1) : ℕ) : R) ∈ P) :
    ((2 * (16 * 2 ^ k - 1) : ℕ) : R) ∈ P := by
  have hd : 2 ^ k * (16 * 2 ^ k - 1) ∣ (2 * (16 * 2 ^ k - 1)) ^ k := by
    rw [mul_pow]
    exact mul_dvd_mul_left _ (dvd_pow_self _ hk)
  obtain ⟨c, hc⟩ := hd
  apply hP.mem_of_pow_mem k
  rw [← Nat.cast_pow, hc, Nat.cast_mul]
  exact P.mul_mem_right _ h

theorem logarithmic_differential_relation {K F : Type} [Field K] [Field F] [Algebra K F] {g : ℕ}
    (O : ValuationSubring F) (c x : Fin g → F)
    (h : ∀ i, ∃ a ∈ O, ∃ u : Fˣ, c i • KaehlerDifferential.D K F (x i) =
      a • (u : F)⁻¹ • KaehlerDifferential.D K F u) :
    InLogLattice_1 O 1
      ((∏ i, c i) • exteriorPower.ιMulti F g fun i => KaehlerDifferential.D K F (x i)) := by
  choose a ha u hu using h
  refine ⟨1, fun _ => ∏ i, a i, fun _ => u, fun _ => prod_mem fun i _ => ha i, ?_⟩
  rw [one_smul, Fin.sum_univ_one, ← AlternatingMap.map_smul_univ,
    ← AlternatingMap.map_smul_univ]
  congr 1
  funext i
  exact hu i

end group_height_conjecture_holds

theorem weierstrass_reduction_condition_holds_3 : weierstrass_reduction_condition_5 := by
  intro C h_arg_12538 h_mem_862 h_arg_1374 h_loc_13026 formHeight_1 hLog h_loc_14932 h_loc_13394 hPow K hK g a C' hg ha
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ, a' = max a 0 := ⟨_, rfl⟩
  have idempotent_1 : a ≤ a' := ha' ▸ le_max_left _ _
  have ha0 : 0 ≤ a' := ha' ▸ le_max_right _ _
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  obtain ⟨δ, h_arg_13908⟩ : ∃ δ : ℝ, δ = g / 2 - a' := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    have : a' < g / 2 := ha' ▸ max_lt ha (by positivity)
    linarith
  obtain ⟨ε, h_arg_3884⟩ : ∃ ε : ℝ, ε = δ / g := ⟨_, rfl⟩
  have hε : 0 < ε := h_arg_3884 ▸ div_pos hδ hg'
  have h_lt_626 : (g : ℝ) * ε = δ := by rw [h_arg_3884]; field_simp
  obtain ⟨hypersurface_complexity_bound_1, h_mem_1968, h_arg_7335⟩ := h_loc_13026 ε hε
  obtain ⟨d, h_arg_3825⟩ : ∃ d : ℝ, d = finrank ℚ K := ⟨_, rfl⟩
  have hd : 0 < d := by rw [h_arg_3825]; exact_mod_cast Module.finrank_pos
  obtain ⟨D, h_arg_1973⟩ : ∃ D : ℝ, D = Real.log |(discr K : ℝ)| := ⟨_, rfl⟩
  have hD : 0 ≤ D := by rw [h_arg_1973, ← Int.cast_abs]; exact Real.log_intCast_nonneg _
  obtain ⟨B, h_arg_4920⟩ :
      ∃ B : ℝ, B = a' * (Real.log 32 + D / d) + C' + g / 2 * Real.log (2 * hypersurface_complexity_bound_1) :=
    ⟨_, rfl⟩
  have exc_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (max (B / (δ / 2 * Real.log 2)) 1)
  have val_151 : (1 : ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hk
  have matrix_comparison_of_local_data : k ≠ 0 := by rintro rfl; norm_num at val_151
  obtain ⟨T, h_arg_14208⟩ : ∃ T : ℝ, T = k * Real.log 2 := ⟨_, rfl⟩
  have h_loc_22556 : B < δ / 2 * T := by
    have h2 : 0 < δ / 2 * Real.log 2 := by positivity
    have := (div_lt_iff₀ h2).1 (lt_of_le_of_lt (le_max_left _ _) hk)
    rw [h_arg_14208]; linarith
  set t : ℕ := 2 ^ k with h_arg_10601
  have ht : 0 < t := by positivity
  obtain ⟨A, x, y, hdim, hgen, hlo_168⟩ := hPow K t g ht
  obtain ⟨S, hS, h_mem_2436⟩ := h_loc_13394 K (2 * (16 * t - 1)) (by omega)
  have h_loc_15525 : ∀ w ∉ S, A.local_reduction_condition_2 w := fun w hw =>
    hlo_168 w fun hm => hS w hw (group_height_conjecture_holds.valuation_ring_comparison w.asIdeal w.isPrime matrix_comparison_of_local_data hm)
  obtain ⟨-, m0, -, -⟩ := h_mem_862 K A
  obtain ⟨m, h_le_8669, parabolic_automorphism_and_mul_inv, h_arg_11367⟩ := formHeight_1 K A.coordinate_field_of_two_families A.dim t x y
    (fun j => (m0.coord j : A.coordinate_field_of_two_families)) hgen m0.isTranscendenceBasis.1
  obtain ⟨V, h_arg_13208⟩ : ∃ V : ℝ, V = (2 * (hypersurface_complexity_bound_1 * (t : ℝ) ^ (ε - 1))) ^ A.dim := ⟨_, rfl⟩
  have h_le_6537 : (0 : ℝ) < t := by exact_mod_cast ht
  have hbase : 0 < 2 * (hypersurface_complexity_bound_1 * (t : ℝ) ^ (ε - 1)) :=
    mul_pos two_pos (mul_pos h_mem_1968 (Real.rpow_pos_of_pos h_le_6537 _))
  have hV : 0 < V := h_arg_13208 ▸ pow_pos hbase _
  have h_loc_21031 : (2 * ENNReal.ofReal (hypersurface_complexity_bound_1 * (t : ℝ) ^ (ε - 1))) ^ A.dim = ENNReal.ofReal V := by
    rw [h_arg_13208, ENNReal.ofReal_pow hbase.le, ENNReal.ofReal_mul (p := 2) (by norm_num),
      ENNReal.ofReal_ofNat]
  have h_loc_1904 : ∀ s, m.archimedean_contribution s ≤ ENNReal.ofReal V := by
    intro s
    rw [← h_loc_21031]
    refine (h_arg_11367 s).2.trans ?_
    gcongr
    exact h_arg_7335 t ht
  have hreg : m.Regular_1 := fun s =>
    ⟨(h_arg_11367 s).1, lt_of_le_of_lt (h_loc_1904 s) ENNReal.ofReal_lt_top⟩
  have exh_100 : ∀ O : ValuationSubring A.coordinate_field_of_two_families,
      InLogLattice_1 O 1 (m.base_change_volume_form K A.coordinate_field_of_two_families) := by
    intro O
    simp only [AffineFunctionFieldModel.base_change_volume_form, Algebra.algebraMap_self_apply, h_le_8669, parabolic_automorphism_and_mul_inv]
    exact group_height_conjecture_holds.logarithmic_differential_relation O _ _ fun i =>
      hLog K A.coordinate_field_of_two_families O t (x i) (y i) (hgen.1 i)
  have hab := h_loc_14932 K A.coordinate_field_of_two_families A.dim m V hV h_loc_1904 exh_100
  obtain ⟨h, hh, h_loc_89⟩ := h_arg_1374 K A m hreg
  rw [hh] at hab
  have hab' : d * (-Real.log V / 2) ≤ d * h := by rw [h_arg_3825]; exact_mod_cast hab
  have hei_109 : -Real.log V / 2 ≤ h := le_of_mul_le_mul_left hab' hd
  have eva_108 : (absolute_value_extension_estimate m).Nonempty := ⟨_, h_arg_12538 0 K A S h_loc_15525 m hreg⟩
  have hst : h ≤ function_field_height m := le_csInf eva_108 fun H hH => h_loc_89 H hH
  refine ⟨A, S, m, hdim, h_loc_15525, hreg, ?_⟩
  rw [← h_arg_3825, ← h_arg_1973]
  rw [← h_arg_3825] at h_mem_2436
  set Adj_101 := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ) with h_mem_2392
  have h_le_8255 : 0 ≤ Adj_101 := Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _
  have h_loc_12580 : Real.log t = T := by
    rw [h_arg_14208, h_arg_10601, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hn : Real.log ((2 * (16 * t - 1) : ℕ) : ℝ) ≤ Real.log 32 + T := by
    have hnle : ((2 * (16 * t - 1) : ℕ) : ℝ) ≤ 32 * (t : ℝ) := by
      have : 2 * (16 * t - 1) ≤ 32 * t := by omega
      exact_mod_cast this
    have hnpos : (0 : ℝ) < ((2 * (16 * t - 1) : ℕ) : ℝ) := by
      have : 0 < 2 * (16 * t - 1) := by omega
      exact_mod_cast this
    calc _ ≤ Real.log (32 * (t : ℝ)) := Real.log_le_log hnpos hnle
      _ = Real.log 32 + T := by rw [Real.log_mul (by norm_num) h_le_6537.ne', h_loc_12580]
  have h_le_4389 : Real.log V = g * (Real.log (2 * hypersurface_complexity_bound_1) + (ε - 1) * T) := by
    rw [h_arg_13208, Real.log_pow, hdim, Real.log_mul two_ne_zero (ne_of_gt (mul_pos h_mem_1968
      (Real.rpow_pos_of_pos h_le_6537 _))), Real.log_mul h_mem_1968.ne' (Real.rpow_pos_of_pos h_le_6537 _).ne',
      Real.log_rpow h_le_6537, h_loc_12580, Real.log_mul two_ne_zero h_mem_1968.ne']
    ring
  have key : -Real.log V / 2 = a' * T + δ / 2 * T - g / 2 * Real.log (2 * hypersurface_complexity_bound_1) := by
    rw [h_le_4389]
    linear_combination (-T) * h_arg_13908 + (-T / 2) * h_lt_626
  have h_loc_24386 : 0 ≤ (Adj_101 + D) / d := div_nonneg (by linarith) hd.le
  have hS1 : Adj_101 / d ≤ Real.log 32 + T := by
    rw [div_le_iff₀ hd]
    have := mul_le_mul_of_nonneg_left hn hd.le
    linarith
  have hX : (Adj_101 + D) / d ≤ Real.log 32 + T + D / d := by rw [add_div]; linarith
  have h1 : a * ((Adj_101 + D) / d) ≤ a' * ((Adj_101 + D) / d) := mul_le_mul_of_nonneg_right idempotent_1 h_loc_24386
  have h2 : a' * ((Adj_101 + D) / d) ≤ a' * (Real.log 32 + T + D / d) :=
    mul_le_mul_of_nonneg_left hX ha0
  have h3 : a' * (Real.log 32 + T + D / d) + C' = a' * T + B - g / 2 * Real.log (2 * hypersurface_complexity_bound_1) := by
    rw [h_arg_4920]; ring
  linarith

end w_arith.AbelianHeights_1.WeierstrassModelHeights
