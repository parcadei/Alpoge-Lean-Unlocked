import P.Bounded_M85888

noncomputable section
namespace w_arith.F
open NumberField Module w_arith.translated_modular_norm

section
variable {F : Type} [Field F] [NumberField F]

lemma number_field_log_bound_nonneg_1 : 0 ≤ number_field_log_bound F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold number_field_log_bound
  linarith

lemma height_le_of_infinite_places (x : 𝓞 F) (s : ℝ) (hs : 0 ≤ s)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp s) : lie_hom_of_commutator x ≤ s := by
  have h1 : house (x : F) ≤ Real.exp s := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos s).le).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (x : F)) φ = φ (x : F) := by simp
    rw [e1]
    have h2 := h (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at h2
  unfold lie_hom_of_commutator
  rw [Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hs) h1

lemma log_abs_norm_nonneg_3 (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    0 ≤ Real.log (Ideal.absNorm I : ℝ) := by
  apply Real.log_nonneg
  have : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this

end

theorem number_field_ideal_condition_holds : integral_fraction_bounds_of_ideal_norm := by
  unfold integral_fraction_bounds_of_ideal_norm exists_integral_fraction_with_height_bounds
  intro h_arg_7087 h_loc_6525 h_loc_4318 F _ _ X B hB hX
  have h_loc_9470 : (0 : ℝ) < (finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  have h_ne_zero_1276 : (finrank ℚ F : ℝ) ≠ 0 := h_loc_9470.ne'
  obtain ⟨a', c', h_arg_13827, height_ratio_le⟩ := IsFractionRing.div_surjective (A := 𝓞 F) X
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero h_arg_13827
  have h_loc_16767 : (a' : F) / (c' : F) = X := height_ratio_le
  have h_loc_1039 : (c' : F) ≠ 0 := by exact_mod_cast hc0
  have h_loc_2332 : (a' : F) = X * c' := by rw [← h_loc_16767]; field_simp
  have hle : Ideal.span {c'} ≤ Ideal.span {a', c'} := Ideal.span_mono (by simp)
  obtain ⟨J, blo_104⟩ := (Ideal.dvd_iff_le).2 hle
  have h_ne_150 : Ideal.span {c'} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_loc_4412 : J ≠ ⊥ := by
    rintro rfl; rw [Ideal.mul_bot] at blo_104; exact h_ne_150 blo_104
  have h_loc_14352 : Ideal.span {a', c'} ≠ ⊥ := by
    intro h; rw [h, Ideal.bot_mul] at blo_104; exact h_ne_150 blo_104
  have h_exists_108 : ∀ y ∈ J, ∃ z : 𝓞 F, (z : F) = X * y := by
    intro y hy
    have hmem : a' * y ∈ Ideal.span {c'} := by
      rw [blo_104]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨z, ?_⟩
    have hz' : (z : F) * c' = a' * y := by exact_mod_cast hz
    apply mul_right_cancel₀ h_loc_1039
    rw [hz', h_loc_2332]; ring
  have h_loc_13546 : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => h_loc_4412 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have h_loc_18845 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {a', c'}) ≠ 0 := fun h => h_loc_14352 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Real.log (Ideal.absNorm J : ℝ) = L := ⟨_, rfl⟩
  have h_lt_325 : 0 ≤ L := hL ▸ log_abs_norm_nonneg_3 J h_loc_4412
  have h_loc_6165 : Real.exp L = (Ideal.absNorm J : ℝ) := by rw [← hL, Real.exp_log h_loc_13546]
  have hnorm : log_residue_norm c' = Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + L := by
    have h1 : (Ideal.absNorm (Ideal.span {c'}) : ℝ) =
        (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) * (Ideal.absNorm J : ℝ) := by
      rw [blo_104, map_mul, Nat.cast_mul]
    rw [Ideal.absNorm_span_singleton] at h1
    unfold log_residue_norm
    rw [← hL, ← Real.log_mul h_loc_18845.ne' h_loc_13546.ne', ← h1]
    simp [Nat.cast_natAbs, Int.cast_abs]
  obtain ⟨S, hS⟩ : ∃ S : ℝ,
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X)) = S := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hSB : S ≤ (finrank ℚ F : ℝ) * B := by
    rw [← hS]
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * B := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
          exact max_le (Real.one_le_exp hB) (hX w)
      _ = (finrank ℚ F : ℝ) * B := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have dimension_eq := h_loc_6525 F a' c' hc0
  rw [h_loc_16767, hS, hnorm] at dimension_eq
  have h_loc_19600 : (finrank ℚ F : ℝ) * AbcStatement_1.ht X = L + S := by linarith
  have h_loc_13903 : L / (finrank ℚ F : ℝ) ≤ AbcStatement_1.ht X := by
    rw [div_le_iff₀ h_loc_9470, mul_comm]; linarith
  have hme_113 : (finrank ℚ F : ℝ) * (L / (finrank ℚ F : ℝ)) = L := by field_simp
  obtain ⟨c, h_loc_7048, h_arg_7146, h_loc_8932⟩ := h_arg_7087 F J h_loc_4412 (fun _ => Real.exp (L / (finrank ℚ F : ℝ)))
    (fun _ => Real.exp_pos _) (by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, hme_113, h_loc_6165])
  obtain ⟨a, ha⟩ := h_exists_108 c h_loc_7048
  have hcF : (c : F) ≠ 0 := by exact_mod_cast h_arg_7146
  have aev_102 : 0 ≤ number_field_log_bound F + L / (finrank ℚ F : ℝ) := by
    have := number_field_log_bound_nonneg_1 (F := F); have := div_nonneg h_lt_325 h_loc_9470.le; linarith
  have h_le_576 : lie_hom_of_commutator c ≤ number_field_log_bound F + L / (finrank ℚ F : ℝ) := by
    refine height_le_of_infinite_places c _ aev_102 fun w => ?_
    rw [Real.exp_add]; exact h_loc_8932 w
  have h_le_725 : lie_hom_of_commutator a ≤ B + (number_field_log_bound F + L / (finrank ℚ F : ℝ)) := by
    refine height_le_of_infinite_places a _ (by linarith) fun w => ?_
    rw [ha, map_mul, Real.exp_add, Real.exp_add]
    exact mul_le_mul (hX w) (h_loc_8932 w) (w.1.nonneg _) (Real.exp_pos _).le
  have hac : (a : F) / c = X := by rw [ha, mul_div_assoc, div_self hcF, mul_one]
  have dimension_eq_1 := h_loc_6525 F a c h_arg_7146
  rw [hac, hS] at dimension_eq_1
  have h_loc_24802 := log_abs_norm_nonneg_3 (Ideal.span {a, c}) (by
    intro h; rw [Ideal.span_eq_bot] at h; exact h_arg_7146 (h c (by simp)))
  have hneg : lie_hom_of_commutator (-a) = lie_hom_of_commutator a := (h_loc_4318 F a a).2.2.1
  have hsub : lie_hom_of_commutator (c + -a) ≤ max (lie_hom_of_commutator c) (lie_hom_of_commutator (-a)) + 1 := (h_loc_4318 F c (-a)).2.1
  have h_le_2560 : log_residue_norm c ≤ (finrank ℚ F : ℝ) * lie_hom_of_commutator c := ((h_loc_4318 F c c).2.2.2.2.2.1 h_arg_7146).2
  have h_loc_22126 := mul_le_mul_of_nonneg_left h_le_576 h_loc_9470.le
  rw [mul_add, hme_113] at h_loc_22126
  refine ⟨a, c, h_arg_7146, ha, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg]
    rw [hneg] at hsub
    have : max (lie_hom_of_commutator c) (lie_hom_of_commutator a) ≤ AbcStatement_1.ht X + number_field_log_bound F + B := max_le (by linarith) (by linarith)
    linarith
  · rw [mul_sub]; linarith
  · linarith
