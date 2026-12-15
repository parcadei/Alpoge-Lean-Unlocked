module
public import P.BoundedProjectiveMap_M62262

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField IsDedekindDomain Module AbcStatement_1 w_arith.V.EffectiveForm_1 ProjectiveLineMap

variable {F : Type} [Field F] [NumberField F] {d : ℕ}

private theorem projective_map_bound_mono {g g' : ℕ} {f : ProjectiveLineMap F d} (h : bounded_projective_map g f)
    (hg : g ≤ g') : bounded_projective_map g' f :=
  ⟨h.1.trans hg, fun e => (h.2 e).mono hg⟩

private theorem height_eq_pair_height (x : Fin 2 → F) : ht (hypersurface_of_finite_trdeg x) = pair_height x := by
  have hx : ![x 0, x 1] = x := by
    ext i
    fin_cases i <;> rfl
  rw [ht, pair_height, hypersurface_of_finite_trdeg, Height.logHeight₁_div_eq_logHeight, hx]

private theorem ideal_relation_smul_iff {v : HeightOneSpectrum (𝓞 F)} {β c : F} (hc : c ≠ 0)
    (x : Fin 2 → F) : ideal_relation_condition v β (c • x) ↔ ideal_relation_condition v β x := by
  simp only [ideal_relation_condition, Pi.smul_apply, smul_eq_mul]
  rw [show c * x 0 - β * (c * x 1) = c * (x 0 - β * x 1) by ring, map_mul, map_mul]
  exact mul_lt_mul_iff_right₀ ((Valuation.pos_iff _).2 hc)

private theorem local_condition_smul_iff {v : HeightOneSpectrum (𝓞 F)} {β c : F} (hc : c ≠ 0)
    (x : Fin 2 → F) : is_maximal_valuation_ratio_error v β (c • x) ↔ is_maximal_valuation_ratio_error v β x := by
  simp only [is_maximal_valuation_ratio_error, ideal_relation_smul_iff hc, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem polynomial_eval_valuation_criterion {P : Polynomial F} {a : F}
    {U : Finset (HeightOneSpectrum (𝓞 F))}
    (hU : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F a ≤ 1 → v.valuation F (P.eval a) < 1 →
      (∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)) → v ∈ U) :
    polynomial_value_height P a ≤ finite_prime_weight U := by
  rw [polynomial_value_height, finite_prime_weight]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  set A : Set (HeightOneSpectrum (𝓞 F)) := {v | v.valuation F a ≤ 1 ∧
    v.valuation F (P.eval a) < 1 ∧
    ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)}
  have hA : A ⊆ U := fun v wed_100 => hU v wed_100.1 wed_100.2.1 wed_100.2.2
  have hfin : A.Finite := U.finite_toSet.subset hA
  change ∑ᶠ v ∈ A, Real.log (Ideal.absNorm v.asIdeal) ≤ _
  rw [← finsum_mem_coe_finset, ← Set.union_sdiff_cancel hA,
    finsum_mem_union Set.disjoint_sdiff_right hfin (U.finite_toSet.sdiff)]
  exact le_add_of_nonneg_right (finsum_nonneg fun v => finsum_nonneg fun _ =>
    Real.log_natCast_nonneg _)

private theorem square_le_binary_log_bound {k : ℕ} (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2]
    nlinarith

private theorem linear_lt_two_pow_sub {C E N : ℕ} (hN : 3 * C + 2 * E + 4 ≤ N) :
    E * (N + 1) < 2 ^ (N - C) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + C := ⟨N - C, by omega⟩
  rw [Nat.add_sub_cancel]
  have hk : 2 * (C + E + 2) ≤ k := by omega
  have := square_le_binary_log_bound (show 4 ≤ k by omega)
  nlinarith

private theorem packing_bound_le_pow_two {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    8 * g + 12 + 3 * G g + 2 * (G (G (8 * g + 12)) + 2 * G (8 * g + 12) + G g + g + 1 +
      (2 * (G (8 * g + 12) + 1) * G (8 * g + 12) + 1)) + 4 ≤ G' g := by
  have hG := hL.1
  have h₂ := hG.thousand_le_majorant g
  have h₄ : 8 * g + 12 ≤ G^[4] g :=
    hG.lev_100 (hG.mat_101 (le_trans (by norm_num) h₂) (hG.le_iterate_of_growth 2 g))
      (hG.up (le_trans (by norm_num) h₂) (by norm_num))
  have h₅ := hG.apply_le_iterate_succ h₄
  have h₆ := hG.apply_le_iterate_succ h₅
  set M := G^[6] g with hM
  have h_le_8841 : g ≤ M := hG.le_iterate_of_growth 6 g
  have h_loc_15807 : G g ≤ M := hG.up (hG.apply_le_iterate_succ (i := 0) le_rfl) (by norm_num)
  have h_le_324 : 8 * g + 12 ≤ M := hG.up h₄ (by norm_num)
  have h_le_5110 : G (8 * g + 12) ≤ M := hG.up h₅ (by norm_num)
  have h_loc_15676 : 1000 ≤ M := hG.up h₂ (by norm_num)
  have h₇ : M ^ 3 ≤ G^[7] g := hG.pow_le_span_bounded_monomials le_rfl (le_trans (by norm_num) h_loc_15676)
  refine hL.le (i := 7) (le_trans ?_ h₇) (by norm_num)
  have height_bound_prod := Nat.mul_le_mul (Nat.add_le_add_right h_le_5110 1) h_le_5110
  nlinarith [Nat.mul_le_mul_right (M * M) h_loc_15676, Nat.mul_le_mul_right M h_loc_15676]

theorem number_field_map_condition_1 : dedekind_extension_condition_49 := by
  intro G G' hL h_loc_1282 h_loc_5202 h_loc_3168 special_linear h_loc_10963 hLP h_loc_12228 g F _ _ hF h_arg_13975 d f α β hd hf hβ hα0 hfin h_loc_6740
    n hn
  classical
  obtain ⟨i, hi, s, hs, h_mem_822⟩ := h_loc_3168 F d f β hd h_loc_6740
  obtain ⟨P, Q, hsP, h_loc_9611, hPQ, hcop⟩ := special_linear F d f β i s (Finset.card_pos.1 (by omega)) h_mem_822
  have hd₁ : 1 ≤ d := by omega
  have hig : i ≤ 8 * g + 12 := by have := hf.1; omega
  have hf₁ : bounded_projective_map (8 * g + 12) f := projective_map_bound_mono hf (by omega)
  have hβ₁ : ht β ≤ ((8 * g + 12 : ℕ) : ℝ) := hβ.trans (by exact_mod_cast (by omega))
  obtain ⟨hPb, S₁, hS₁, h_loc_13319⟩ := hLP (8 * g + 12) F d f β i P hd₁ hf₁ hβ₁ hig h_loc_9611
  obtain ⟨S₂, hS₂, h_arg_508⟩ := h_loc_12228 (8 * g + 12) F d f β i P Q hd₁ hf₁ hβ₁ hig h_loc_9611.1 hPQ hcop
  obtain ⟨E, hE⟩ : ∃ E, E = G (G (8 * g + 12)) + 2 * G (8 * g + 12) + G g + g + 1 +
      (2 * (G (8 * g + 12) + 1) * G (8 * g + 12) + 1) := ⟨_, rfl⟩
  have h_le_2507 := packing_bound_le_pow_two hL g
  rw [← hE] at h_le_2507
  obtain ⟨N, rfl⟩ : ∃ N, n = N + i := ⟨n - i, by omega⟩
  have h_loc_10562 : 3 * G g + 2 * E + 4 ≤ N := by omega
  have hlt : (E : ℝ) * (N + 1) < 2 ^ (N - G g) := by exact_mod_cast linear_lt_two_pow_sub h_loc_10562
  obtain ⟨hsum, h_le_7551⟩ := h_loc_10963 g F d f α hF hd hf hα0 hfin N
  obtain ⟨T, hT, h_lt_1271⟩ := h_loc_5202 F (f.theta_bound_of_reduced_periods α) β N
  obtain ⟨x, hx⟩ : ∃ x, f.theta_bound_of_reduced_periods α N = x := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, hypersurface_of_finite_trdeg x = a := ⟨_, rfl⟩
  have hxa : pair_height x = ht a := by rw [← ha, height_eq_pair_height]
  have hh : (2 : ℝ) ^ (N - G g) ≤ ht a := hxa ▸ hx ▸ h_le_7551 (by omega)
  have h_loc_16118 : (E : ℝ) = G (G (8 * g + 12)) + 2 * G (8 * g + 12) + G g + g + 1 +
      (2 * (G (8 * g + 12) + 1) * G (8 * g + 12) + 1) := by exact_mod_cast hE
  have hN₀ : (0 : ℝ) ≤ N := N.cast_nonneg
  have h_loc_13119 : (E : ℝ) < ht a := by nlinarith [(Nat.cast_nonneg (α := ℝ) E)]
  have hx₁ : x 1 ≠ 0 := by
    intro h0
    have : ht a = 0 := by simp [← ha, hypersurface_of_finite_trdeg, h0, ht]
    have := (Nat.cast_nonneg (α := ℝ) E)
    linarith
  have hPa : P.eval a ≠ 0 := by
    intro h0
    have scaled_root_bound := h_loc_1282 F F P P.natDegree (G (8 * g + 12)) a h_loc_9611.1.ne_zero le_rfl hPb.2
      (by rwa [Polynomial.coe_aeval_eq_eval])
    have exists_weighted_homogeneous_monic_relation : (P.natDegree : ℝ) ≤ G (8 * g + 12) := by exact_mod_cast hPb.1
    have hG₀ := Nat.cast_nonneg (α := ℝ) (G (8 * g + 12))
    nlinarith [Nat.cast_nonneg (α := ℝ) (G (G (8 * g + 12))), Nat.cast_nonneg (α := ℝ) (G g),
      Nat.cast_nonneg (α := ℝ) g]
  have h_loc_18314 : 2 * ht a - G (G (8 * g + 12)) ≤ polynomial_value_height P a := by
    have hg₂ : g ≤ G (8 * g + 12) := le_trans (by omega) (hL.1.weight_lt_of_boundary_bound (8 * g + 12)).le
    have h₁ := (h_arg_13975 (G (8 * g + 12)) P hg₂ hPb h_loc_9611.2.1 a hPa).2
    have exists_weighted_homogeneous_monic_relation : (8 : ℝ) ≤ P.natDegree := by exact_mod_cast hs.trans hsP
    nlinarith [ht_nonneg_of_number_field a]
  obtain ⟨v, ⟨hva, coordinate_pair_polynomial_1, h_arg_12177⟩, wed_100⟩ : ∃ v : HeightOneSpectrum (𝓞 F),
      (v.valuation F a ≤ 1 ∧ v.valuation F (P.eval a) < 1 ∧
        ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)) ∧
      v ∉ S₁ ∪ S₂ ∪ T := by
    by_contra! hno
    have hU := polynomial_eval_valuation_criterion (U := S₁ ∪ S₂ ∪ T) fun v h₁ h₂ h₃ =>
      hno v ⟨h₁, h₂, h₃⟩
    have hw₁ := ideal_bound_union_le (S₁ ∪ S₂) T
    have hw₂ := ideal_bound_union_le S₁ S₂
    have h_loc_23168 : ht β + 1 ≤ g + 1 := by linarith
    have h_loc_5238 := mul_le_mul_of_nonneg_left h_loc_23168 hN₀
    have h_loc_24907 : (N : ℝ) * (G g + g + 1) ≤ N * E := by
      refine mul_le_mul_of_nonneg_left ?_ hN₀
      nlinarith [Nat.cast_nonneg (α := ℝ) (G (G (8 * g + 12))),
        Nat.cast_nonneg (α := ℝ) (G (8 * g + 12))]
    rw [hx, hxa] at hsum
    nlinarith [Nat.cast_nonneg (α := ℝ) (G (8 * g + 12))]
  simp only [Finset.mem_union, not_or] at wed_100
  obtain ⟨⟨hv₁, hv₂⟩, h_loc_17048⟩ := wed_100
  have hxs (s : ℕ) : f.theta_bound_of_reduced_periods α (N + s) = x 1 ^ d ^ s • f.apply^[s] ![a, 1] := by
    have hsx : x 1 • ![a, 1] = x := by
      ext e
      fin_cases e <;> simp [← ha, hypersurface_of_finite_trdeg, mul_div_cancel₀ _ hx₁]
    rw [← iterate_apply_smul, hsx, ← hx, theta_bound_of_reduced_periods, theta_bound_of_reduced_periods, add_comm, Function.iterate_add_apply]
  have hc (s : ℕ) : x 1 ^ d ^ s ≠ 0 := pow_ne_zero _ hx₁
  have h_loc_14297 : is_maximal_valuation_ratio_error v β (f.theta_bound_of_reduced_periods α (N + i)) := by
    rw [hxs, local_condition_smul_iff (hc i)]
    exact h_arg_508 v hv₂ a hva coordinate_pair_polynomial_1 h_arg_12177
  refine ⟨v, ⟨h_loc_14297.1, fun m hm eva_108 => ?_⟩, h_loc_14297⟩
  rcases lt_or_ge m N with hmN | hmN
  · exact h_lt_1271 v h_loc_17048 m hmN eva_108
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hmN
    rw [hxs, ideal_relation_smul_iff (hc s)]
    exact (h_loc_13319 v hv₁ a hva coordinate_pair_polynomial_1).2 s (by omega)

end Corollaries_1.NumberFieldPolynomials_4
