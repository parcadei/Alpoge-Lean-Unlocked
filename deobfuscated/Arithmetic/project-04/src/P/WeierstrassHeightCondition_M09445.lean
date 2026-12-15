module
public import P.CurveOfInvariants_M50496
public import P.HeightAlgebraMap_M65979

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.WeierstrassPlaces

open AbcStatement_1 Real Module NumberField
open scoped Classical

private lemma log_norm_le_of_cube {z w : ℂ} (hzw : w * 108 ^ 3 = z ^ 3) :
    Real.log (1 + ‖z‖) ≤ 5 + Real.log (max 1 ‖w‖) / 3 := by
  have hn : ‖w‖ * 108 ^ 3 = ‖z‖ ^ 3 := by
    have := congrArg norm hzw
    simpa [norm_mul, norm_pow] using this
  have h_loc_8439 := norm_nonneg z
  set m := max 1 (‖z‖ / 108) with hm
  have h1 : 1 + ‖z‖ ≤ 109 * m := by
    have ha : 1 ≤ m := le_max_left _ _
    have hb : ‖z‖ / 108 ≤ m := le_max_right _ _
    rcases le_total ‖z‖ 108 with h | h
    · linarith
    · linarith
  have h3 : m ^ 3 = max 1 ‖w‖ := by
    rcases le_total ‖z‖ 108 with h | h
    · have hm' : m = 1 := max_eq_left (by rw [div_le_one (by norm_num)]; exact h)
      have hw : ‖w‖ ≤ 1 := by
        have : ‖z‖ ^ 3 ≤ 108 ^ 3 := pow_le_pow_left₀ h_loc_8439 h 3
        nlinarith
      rw [hm', max_eq_left hw]
      norm_num
    · have hm' : m = ‖z‖ / 108 := max_eq_right (by rw [one_le_div (by norm_num)]; exact h)
      have hw : 1 ≤ ‖w‖ := by
        have : (108 : ℝ) ^ 3 ≤ ‖z‖ ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
        nlinarith
      rw [hm', max_eq_right hw, div_pow, ← hn]
      field_simp
  have h_lt_203 : 0 < m := lt_of_lt_of_le one_pos (le_max_left _ _)
  have exh_100 : Real.log (1 + ‖z‖) ≤ Real.log 109 + Real.log m := by
    rw [← Real.log_mul (by norm_num) h_lt_203.ne']
    exact Real.log_le_log (by positivity) h1
  have hlm : Real.log m = Real.log (max 1 ‖w‖) / 3 := by
    rw [← h3, Real.log_pow]
    push_cast
    ring
  have h_loc_18415 : Real.log 109 ≤ 5 := by
    have h_le_3346 : Real.log 109 ≤ Real.log (2 ^ 7) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h_le_3346
    have := Real.log_two_lt_d9
    push_cast at h_le_3346
    linarith
  linarith

private lemma sum_abs_coeff_rename_1 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (Q : MvPolynomial σ ℤ) :
    ∑ m ∈ (MvPolynomial.rename f Q).support, |((MvPolynomial.rename f Q).coeff m : ℝ)| =
      ∑ m ∈ Q.support, |(Q.coeff m : ℝ)| := by
  rw [MvPolynomial.support_rename_of_injective hf, Finset.sum_image]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_rename_mapDomain f hf]
  · intro x _ y _ hxy
    exact Finsupp.mapDomain_injective hf hxy

private lemma total_degree_le_rename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (Q : MvPolynomial σ ℤ) : Q.totalDegree ≤ (MvPolynomial.rename f Q).totalDegree := by
  apply Finset.sup_le
  intro m hm
  have hmem : Finsupp.mapDomain f m ∈ (MvPolynomial.rename f Q).support := by
    rw [MvPolynomial.support_rename_of_injective hf]
    exact Finset.mem_image_of_mem _ hm
  have := MvPolynomial.le_totalDegree hmem
  rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at this


private lemma log_height_eq_degree_mul_height {F : Type} [Field F] [NumberField F] (x : F) :
    Height.logHeight₁ x = finrank ℚ F * ht x := by
  have : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  rw [ht]
  field_simp

private lemma period_matrix_height_estimate (h_arg_3459 : log_norm_le_degree_height) (h_loc_15349 : log_height_polynomial_eval_le)
    (h_arg_12601 : tuple_height_bound) (uniform_number_field_tuple_estimate : bounded_number_field_period_data) (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ Algebraic_1) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (hp : 3 ≤ p) (h_loc_19729 : period_pair_residue_matrix_condition L j Λ A)
    (ι : Type) (P : MvPolynomial ι ℤ) (val : ι → ℂ) (γ : L)
    (com_102 : ∀ i, val i = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
      val i = Λ.weierstrassP (torsion_period_value Λ h a) ∨
        val i = Λ.derivWeierstrassP (torsion_period_value Λ h a))
    (hγ : ((γ : Algebraic_1) : ℂ) = MvPolynomial.aeval val P) (h_ne_zero_669 : γ ≠ 0) :
    -Real.log ‖((γ : Algebraic_1) : ℂ)‖ ≤
      finrank ℚ L * Real.log (∑ m ∈ P.support, |(P.coeff m : ℝ)|) +
        P.totalDegree * (finrank ℚ L * (45 + 6 * Real.log (2 * p) + 2 * ht j / 3)) := by
  obtain ⟨M, _, c, β, h_loc_23854, hc, hβ, hinf, hfin⟩ := uniform_number_field_tuple_estimate p L j Λ A hp h_loc_19729
  choose b h_lt_186 h_loc_18735 using fun i => hβ (val i) (com_102 i)
  obtain ⟨s, Q, rfl⟩ := MvPolynomial.exists_finset_rename P
  let _ : Algebra L M := (IntermediateField.inclusion h_loc_23854).toRingHom.toAlgebra
  let φ : M →+* ℂ := (algebraicClosure ℚ ℂ).val.toRingHom.comp M.val.toRingHom
  have hφ : Function.Injective φ := fun x y hxy => Subtype.ext (Subtype.ext hxy)
  let α : s → M := fun i => b i
  have hγ' : MvPolynomial.aeval α Q = algebraMap L M γ := by
    apply hφ
    rw [show φ (algebraMap L M γ) = ((γ : Algebraic_1) : ℂ) from rfl, hγ, MvPolynomial.aeval_rename,
      MvPolynomial.map_aeval, MvPolynomial.aeval_def,
      RingHom.ext_int (φ.comp (algebraMap ℤ M)) (algebraMap ℤ ℂ)]
    exact congrArg (fun f => MvPolynomial.eval₂Hom (algebraMap ℤ ℂ) f Q) (funext fun i => h_loc_18735 i)
  have hc3 : c ^ 3 = algebraMap L M j := by
    apply hφ
    rw [map_pow, show φ (algebraMap L M j) = ((j : Algebraic_1) : ℂ) from rfl,
      show φ c = ((c : Algebraic_1) : ℂ) from rfl, hc]
    have hj := h_loc_19729.2.1
    field_simp
    linear_combination -hj
  have h_loc_23842 : (0 : ℝ) < finrank ℚ M := Nat.cast_pos.mpr Module.finrank_pos
  have hd : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.mpr Module.finrank_pos
  have h_mem_1800 : Height.logHeight₁ c = finrank ℚ M * ht j / 3 := by
    have := Height.logHeight₁_pow c 3
    rw [hc3, log_height_eq_degree_mul_height, height_algebra_map] at this
    push_cast at this
    linarith
  have hE := h_loc_15349 M s α Q
  have hPl := h_arg_12601 M s α c (2 * p) (10 ^ 16) (by omega) (by norm_num)
    (fun v i => by have := hinf (b i) (h_lt_186 i) v; push_cast; exact this)
    (fun v i => hfin (b i) (h_lt_186 i) v)
  rw [hγ', log_height_eq_degree_mul_height, height_algebra_map] at hE
  push_cast at hPl
  have h_lt_382 : Real.log (10 ^ 16 : ℝ) ≤ 45 := by
    have h1 : Real.log (10 ^ 16 : ℝ) ≤ 64 * Real.log 2 := by
      calc Real.log (10 ^ 16 : ℝ) ≤ Real.log (2 ^ 64) := Real.log_le_log (by norm_num) (by norm_num)
        _ = 64 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have h_loc_19600 : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h2p : 0 ≤ Real.log (2 * p) := Real.log_nonneg (by norm_cast; omega)
  set K := 45 + 6 * Real.log (2 * p) + 2 * ht j / 3 with hK
  have hK0 : 0 ≤ K := by positivity
  have hα : Height.logHeight (fun i : Option s => i.elim 1 α) ≤ finrank ℚ M * K := by
    rw [h_mem_1800] at hPl
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : (finrank ℚ M : ℝ) * K = finrank ℚ M * 45 + finrank ℚ M * (6 * Real.log (2 * p)) +
        2 * (finrank ℚ M * ht j / 3) := by
      rw [hK]
      ring
    calc _ ≤ finrank ℚ M * (Real.log (10 ^ 16) + 6 * Real.log (2 * p)) +
          2 * (finrank ℚ M * ht j / 3) := hPl
      _ = finrank ℚ M * Real.log (10 ^ 16) + finrank ℚ M * (6 * Real.log (2 * p)) +
          2 * (finrank ℚ M * ht j / 3) := by ring
      _ ≤ finrank ℚ M * 45 + finrank ℚ M * (6 * Real.log (2 * p)) +
          2 * (finrank ℚ M * ht j / 3) := by
            gcongr
      _ = _ := parabolic_lie_automorphism_exp_of_nilpotent_ad.symm
  have h_loc_21260 : (0 : ℝ) ≤ Q.totalDegree := Nat.cast_nonneg _
  have hle_121 : (finrank ℚ M : ℝ) * ht γ ≤ finrank ℚ M *
      (Real.log (∑ m ∈ Q.support, |(Q.coeff m : ℝ)|) + Q.totalDegree * K) := by
    nlinarith [mul_le_mul_of_nonneg_left hα h_loc_21260]
  have h_loc_1159 := le_of_mul_le_mul_left hle_121 h_loc_23842
  have h_loc_1431 : ((γ : Algebraic_1) : ℂ) ≠ 0 := fun h0 => h_ne_zero_669 (Subtype.ext (Subtype.ext h0))
  have hinv := h_arg_3459 L γ⁻¹
  rw [← log_height_eq_degree_mul_height, Height.logHeight₁_inv, log_height_eq_degree_mul_height] at hinv
  have hcoe : (((γ⁻¹ : L) : Algebraic_1) : ℂ) = (((γ : L) : Algebraic_1) : ℂ)⁻¹ := by
    push_cast
    rfl
  rw [hcoe, norm_inv] at hinv
  have hei_109 : -Real.log ‖((γ : Algebraic_1) : ℂ)‖ ≤ finrank ℚ L * ht γ := by
    rw [← Real.log_inv]
    exact (Real.log_le_log (inv_pos.mpr (norm_pos_iff.mpr h_loc_1431)) (le_max_right _ _)).trans hinv
  rw [sum_abs_coeff_rename_1 Subtype.val_injective]
  have exists_weighted_homogeneous_monic_relation : (Q.totalDegree : ℝ) ≤ (MvPolynomial.rename Subtype.val Q).totalDegree := by
    exact_mod_cast total_degree_le_rename Subtype.val_injective Q
  nlinarith [mul_le_mul_of_nonneg_left h_loc_1159 hd.le, mul_le_mul_of_nonneg_right exists_weighted_homogeneous_monic_relation
    (mul_nonneg hd.le hK0)]

theorem weierstrass_height_condition_27 : weierstrass_height_condition_14 := by
  intro h_arg_3459 h_loc_15349 h_arg_12601 uniform_number_field_tuple_estimate polynomial_support_condition_holds_4 p _ L _ j Λ A l hp h_loc_10644 h_loc_19729 hl
  have hd : (1 : ℝ) ≤ finrank ℚ L := Nat.one_le_cast.mpr Module.finrank_pos
  have h_loc_19600 : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_le_7154 : 0 ≤ Real.log p := Real.log_nonneg (by norm_cast; omega)
  have h_diff_78 : 0 ≤ (finrank ℚ L : ℝ) * ht j := mul_nonneg (by linarith) h_loc_19600
  have factorial_smul_divided_power : 0 ≤ (finrank ℚ L : ℝ) * Real.log p := mul_nonneg (by linarith) h_le_7154
  rw [eval_weighted_homogeneous_scale] at hl
  have hG : Real.log (1 + ‖Λ.g₂‖) ≤ 5 + finrank ℚ L * ht j / 3 := by
    have h1 := log_norm_le_of_cube h_loc_19729.2.1
    have h2 := h_arg_3459 L j
    linarith
  obtain ⟨hs1, det_eq_weight_two_minor⟩ := polynomial_support_condition_holds_4 Λ h_loc_10644 h_loc_19729.1
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · have hpos : 0 < 1 + ‖Λ.g₂‖ := by positivity
    have h_le_6587 : Real.log 20 ≤ 4 := by
      have h1 : Real.log 20 ≤ 5 * Real.log 2 := by
        calc Real.log 20 ≤ Real.log (2 ^ 5) := Real.log_le_log (by norm_num) (by norm_num)
          _ = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    calc ‖Λ.ω₁‖⁻¹ ≤ 20 * (1 + ‖Λ.g₂‖) ^ (1 / 4 : ℝ) := det_eq_weight_two_minor
      _ = Real.exp (Real.log 20 + Real.log (1 + ‖Λ.g₂‖) / 4) := by
        rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos hpos]
        ring_nf
      _ ≤ Real.exp (l / 100) := Real.exp_le_exp.mpr (by nlinarith)
  · intro ι P val γ com_102 hγ h_ne_zero_669
    have h := period_matrix_height_estimate h_arg_3459 h_loc_15349 h_arg_12601 uniform_number_field_tuple_estimate p L j Λ A hp h_loc_19729 ι P val γ com_102 hγ h_ne_zero_669
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    have h_loc_5194 : Real.log (2 * p) = Real.log 2 + Real.log p := Real.log_mul (by norm_num) hp0
    have h2 := Real.log_two_lt_d9
    have hK : finrank ℚ L * (45 + 6 * Real.log (2 * p) + 2 * ht j / 3) ≤ l / 10 := by
      rw [h_loc_5194, hl]
      nlinarith
    have exists_weighted_homogeneous_monic_relation : (0 : ℝ) ≤ P.totalDegree := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hK exists_weighted_homogeneous_monic_relation]

end Corollaries_1.zilber_pink_conjecture_1.WeierstrassPlaces
