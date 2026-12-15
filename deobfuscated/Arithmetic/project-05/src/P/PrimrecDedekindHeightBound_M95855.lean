module
public import P.FactorCoeffAbsLe_M15746
public import P.FgAdjoinAndIsTranscendenceBasis_M49596
public import P.DedekindHeightEstimate_M64121

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement_1

private lemma exists_bounded_integer_polynomial_lift {P : ℚ[X]} {e H : ℕ} (h : degree_and_integral_coeff_bounds P e H) :
    ∃ q : ℤ[X], q.map (Int.castRingHom ℚ) = P ∧ q.natDegree ≤ e ∧ ∀ i, |q.coeff i| ≤ (H : ℤ) := by
  have hl : P ∈ lifts (Int.castRingHom ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩
  obtain ⟨q, hq⟩ := (mem_lifts P).mp hl
  refine ⟨q, hq, ?_, fun i => ?_⟩
  · rw [← natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int q, hq]
    exact h.1
  · obtain ⟨z, hz, h_loc_22856⟩ := h.2 i
    have h_mem_1918 : (q.coeff i : ℚ) = P.coeff i := by
      rw [← hq, coeff_map]
      rfl
    have : q.coeff i = z := by exact_mod_cast h_mem_1918.trans h_loc_22856.symm
    rw [this]
    exact hz

def dedekind_degree_height_bound (e H : ℕ) : ℕ :=
  e * H * H + 2 ^ (e * e) * (e * e + 1) * ((e + 1) * H * ((e + 1) * H + 1) ^ e)

theorem dedekind_field_bound_mono {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    dedekind_degree_height_bound e H ≤ dedekind_degree_height_bound e' H' := by
  unfold dedekind_degree_height_bound
  have h1 : 1 ≤ (e' + 1) * H' + 1 := Nat.le_add_left _ _
  gcongr

theorem primrec_dedekind_height_bound_1 : Primrec₂ dedekind_degree_height_bound := by
  have ten_101 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hmul := Primrec.nat_mul
  have log_height_add_le_of_finrank_le := Primrec.nat_add
  have he : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have hH : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have hee : Primrec fun p : ℕ × ℕ => p.1 * p.1 := hmul.comp he he
  have h_loc_25040 : Primrec fun p : ℕ × ℕ => (p.1 + 1) * p.2 :=
    hmul.comp (log_height_add_le_of_finrank_le.comp he (Primrec.const 1)) hH
  have hc : Primrec fun p : ℕ × ℕ => (p.1 + 1) * p.2 * ((p.1 + 1) * p.2 + 1) ^ p.1 :=
    hmul.comp h_loc_25040 (ten_101.comp (log_height_add_le_of_finrank_le.comp h_loc_25040 (Primrec.const 1)) he)
  have hm : Primrec fun p : ℕ × ℕ => 2 ^ (p.1 * p.1) * (p.1 * p.1 + 1) :=
    hmul.comp (ten_101.comp (Primrec.const 2) hee) (log_height_add_le_of_finrank_le.comp hee (Primrec.const 1))
  exact log_height_add_le_of_finrank_le.comp (hmul.comp (hmul.comp he hH) hH) (hmul.comp hm hc)

theorem exists_scaled_polynomial_of_height_bounds {p g : ℚ[X]} {e H : ℕ} (hp1 : 1 ≤ p.natDegree) (hg : g.Separable)
    (automorphy_function_size : ∀ z : ℂ, aeval z (derivative p) = 0 → aeval (aeval z p) g = 0) (hps : degree_and_integral_coeff_bounds p e H)
    (hgs : degree_and_integral_coeff_bounds g e H) :
    ∃ (κ : ℕ) (G : ℚ[X]), 0 < κ ∧ (Polynomial.C (κ : ℚ) * g).comp p = derivative p * G ∧ G.Separable ∧
      (∃ N : ℕ, (Polynomial.C (κ : ℚ) * g).comp p ∣ G ^ N) ∧
      degree_and_integral_coeff_bounds (Polynomial.C (κ : ℚ) * g) e (dedekind_degree_height_bound e H) ∧
      degree_and_integral_coeff_bounds G (e * e) (dedekind_degree_height_bound e H) := by
  obtain ⟨G₀, hG₀, hsep, N, hdvd⟩ := dedekind_height_estimate_2 p g hp1 hg automorphy_function_size
  have hp' : derivative p ≠ 0 := by
    intro h
    have := congrArg natDegree (eq_C_of_derivative_eq_zero h)
    rw [natDegree_C] at this
    omega
  have hF0 : g.comp p ≠ 0 := by
    rw [hG₀]
    exact mul_ne_zero hp' hsep.ne_zero
  obtain ⟨f, hf, hfd, hfH⟩ := exists_bounded_integer_polynomial_lift (hgs.comp hps)
  obtain ⟨d, hd, -, h_le_6266⟩ := exists_bounded_integer_polynomial_lift hps.derivative_coeff_bound
  have has_matrix_derivative_at_ratio : d ≠ 0 := by
    rintro rfl
    exact hp' (by rw [← hd, Polynomial.map_zero])
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    exact hF0 (by rw [← hf, Polynomial.map_zero])
  set κ := d.content.natAbs with hκ
  have h_loc_20864 : (κ : ℤ) = d.content := Int.natAbs_of_nonneg (Int.nonneg_of_normalize_eq_self normalize_content)
  have h_loc_8506 : 0 < κ := Int.natAbs_pos.mpr (content_eq_zero_iff.not.mpr has_matrix_derivative_at_ratio)
  have h_loc_11424 : (κ : ℚ) ≠ 0 := by exact_mod_cast h_loc_8506.ne'
  have hdm : d.map (Int.castRingHom ℚ) = C (κ : ℚ) * d.primPart.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [eq_C_content_mul_primPart d, ← h_loc_20864]
    simp [Polynomial.map_mul]
  obtain ⟨A, hA⟩ : d.primPart ∣ f := by
    rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (isPrimitive_primPart d), hf]
    refine ⟨C (κ : ℚ) * G₀, ?_⟩
    rw [hG₀, ← hd, hdm]
    ring
  set G := A.map (Int.castRingHom ℚ) with hG
  have h_loc_11510 : derivative p * G = C (κ : ℚ) * g.comp p := by
    rw [← hd, hdm, ← hf, hA, Polynomial.map_mul]
    ring
  have h_loc_18911 : G = C (κ : ℚ) * G₀ := by
    apply mul_left_cancel₀ hp'
    rw [h_loc_11510, hG₀]
    ring
  have h_le_1871 : κ ≤ e * H := by
    have eva_108 : d.coeff d.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr has_matrix_derivative_at_ratio
    have h1 := Int.natAbs_le_of_dvd_ne_zero (content_dvd_coeff d.natDegree) eva_108
    have h2 : ((d.coeff d.natDegree).natAbs : ℤ) ≤ ((e * H : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      exact h_le_6266 _
    have h3 : (d.coeff d.natDegree).natAbs ≤ e * H := by exact_mod_cast h2
    exact h1.trans h3
  refine ⟨κ, G, h_loc_8506, ?_, ?_, ⟨N + 1, ?_⟩, ?_, ?_⟩
  · rw [mul_comp, C_comp, h_loc_11510]
  · rw [h_loc_18911]
    exact Separable.unit_mul (isUnit_C.mpr (Ne.isUnit h_loc_11424)) hsep
  · rw [mul_comp, C_comp, pow_succ']
    refine mul_dvd_mul (by rw [h_loc_18911]; exact dvd_mul_right _ _) (hdvd.trans (pow_dvd_pow_of_dvd ?_ N))
    rw [h_loc_18911]
    exact dvd_mul_left _ _
  · have hC := hgs.bound_const_mul (κ : ℤ)
    simp only [Int.cast_natCast, Int.natAbs_natCast] at hC
    refine hC.mono le_rfl ?_
    unfold dedekind_degree_height_bound
    exact (Nat.mul_le_mul_right H h_le_1871).trans (Nat.le_add_right _ _)
  · refine ⟨natDegree_map_le.trans ((natDegree_le_of_dvd (Dvd.intro_left _ hA.symm) eq_zero_of_rat_mul_integral).trans hfd),
      fun i => ⟨A.coeff i, ?_, by rw [hG, coeff_map]; rfl⟩⟩
    refine (factor_coeff_abs_le eq_zero_of_rat_mul_integral (by rw [hA, mul_comm]) hfd hfH i).trans ?_
    unfold dedekind_degree_height_bound
    exact_mod_cast Nat.le_add_left _ _

end Corollaries_1
