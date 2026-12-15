module
public import P.BoundedProjectiveMap_M62262
import P.HeightMulLe_M99787
import P.FieldArithmeticAssertion_M71202
import P.EvalSmulOfHomogeneousTernary_M67440

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField IsDedekindDomain AbcStatement_1 w_arith.V.EffectiveForm_1 ProjectiveLineMap

private theorem sq_le_two_pow {k : ℕ} (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; nlinarith

private theorem linear_mul_lt_two_pow {k C E : ℕ} (hk : 2 * (C + E + 2) ≤ k) :
    E * (k + C + 1) < 2 ^ k := by
  refine lt_of_lt_of_le ?_ (sq_le_two_pow (by omega))
  nlinarith [Nat.mul_le_mul (show 2 * E ≤ k by omega) (show 2 * (k + C + 1) ≤ 3 * k by omega)]

private theorem packing_bound_le_pow_two {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    10 + G g + 2 * (G g + (G (G (g + 10)) + G (g + 10) + G g + g + 1 +
      (2 * (G (g + 10) + 1) * G (g + 10) + 1)) + 2) ≤ G' g := by
  have hG := h.1
  have hlo_156 : 10 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_majorant g)
  have h1 : g + 10 ≤ G^[3] g := hG.lev_100 (hG.le_iterate_of_growth 2 g) hlo_156
  have h2 : G (g + 10) ≤ G^[4] g := hG.apply_le_iterate_succ h1
  have h3 : G (G (g + 10)) ≤ G^[5] g := hG.apply_le_iterate_succ h2
  have h4 : G (g + 10) ≤ G^[5] g := hG.up h2 (by norm_num)
  have h5 : G g ≤ G^[5] g := hG.up (hG.apply_le_iterate_succ (hG.le_iterate_of_growth 0 g)) (by norm_num)
  have abv_100 : g ≤ G^[5] g := hG.le_iterate_of_growth 5 g
  have h7 : 1 ≤ G^[5] g := hG.up (le_trans (by norm_num) (hG.thousand_le_majorant g)) (by norm_num)
  have h_loc_9582 : 37 ≤ G^[6] g := hG.up (le_trans (by norm_num) (hG.thousand_le_majorant g)) (by norm_num)
  have h_loc_102 : 37 * (G^[5] g * G^[5] g) ≤ G^[7] g := hG.mat_101 h_loc_9582 (hG.mat_101 le_rfl le_rfl)
  refine h.le (i := 7) (le_trans ?_ h_loc_102) (by norm_num)
  nlinarith [Nat.mul_le_mul h4 h4]

section Field

variable {F : Type} [Field F] [NumberField F]

private theorem pair_height_eq_zero_of_snd_eq_zero {x : Fin 2 → F} (hx : x 1 = 0) : pair_height x = 0 := by
  have hx' : x = ![x 0, 0] := by
    ext j
    fin_cases j <;> simp [hx]
  rw [pair_height, hx', Height.logHeight_cons_cons_zero, Height.logHeight_eq_zero_of_subsingleton,
    zero_div]

private theorem polynomial_complexity_le_prime_weight {P : Polynomial F} {a : F}
    (U : Finset (HeightOneSpectrum (𝓞 F)))
    (hU : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F a ≤ 1 →
      v.valuation F (P.eval a) < 1 → v ∈ U) :
    polynomial_complexity P a ≤ finite_prime_weight U := by
  classical
  have hfin : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F a ≤ 1 ∧ v.valuation F (P.eval a) < 1}.Finite :=
    U.finite_toSet.subset fun v wed_100 => hU v wed_100.1 wed_100.2
  rw [polynomial_complexity, finite_prime_weight]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  change ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
    v.valuation F a ≤ 1 ∧ v.valuation F (P.eval a) < 1}, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun v wed_100 => ?_)
    fun v _ _ => Real.log_natCast_nonneg _
  rw [Set.Finite.mem_toFinset] at wed_100
  exact hU v wed_100.1 wed_100.2

private theorem ideal_relation_smul_iff {v : HeightOneSpectrum (𝓞 F)} {β c : F} (hc : c ≠ 0)
    (x : Fin 2 → F) : ideal_relation_condition v β (c • x) ↔ ideal_relation_condition v β x := by
  have wed_100 : 0 < v.valuation F c := (Valuation.pos_iff _).2 hc
  simp only [ideal_relation_condition, Pi.smul_apply, smul_eq_mul]
  rw [show c * x 0 - β * (c * x 1) = c * (x 0 - β * x 1) by ring, Valuation.map_mul,
    Valuation.map_mul]
  exact mul_lt_mul_iff_right₀ wed_100

omit [NumberField F] in
private theorem pair_eq_smul_affine {x : Fin 2 → F} (hx : x 1 ≠ 0) : x = x 1 • ![hypersurface_of_finite_trdeg x, 1] := by
  ext j
  fin_cases j
  · simp only [hypersurface_of_finite_trdeg, Pi.smul_apply, smul_eq_mul]
    rw [eq_comm, mul_comm]
    exact div_mul_cancel₀ (x 0) hx
  · simp

end Field

theorem number_field_bound_19 : dedekind_class_condition := by
  intro G G' hL hRoot h_arg_5730 h_arg_11005 h_arg_1974 h_loc_21587 g F _ _ hF h_loc_14932 d f α β hd hf hβ hα0 hα
    h_le_8549 n hn
  classical
  have hG := hL.1
  obtain ⟨i, hi, P, exists_weighted_homogeneous_monic_relation, hP⟩ := h_arg_11005 F d f β hd h_le_8549
  have hf' : bounded_projective_map (g + 10) f := ⟨hf.1.trans (by omega), fun e => (hf.2 e).mono (by omega)⟩
  have hβ' : ht β ≤ ((g + 10 : ℕ) : ℝ) := hβ.trans (by exact_mod_cast (by omega : g ≤ g + 10))
  obtain ⟨hPb, S, hS, h_loc_24510⟩ := h_loc_21587 (g + 10) F d f β i P (by omega) hf' hβ' (by omega) hP
  obtain ⟨E, hE⟩ : ∃ E, E = G (G (g + 10)) + G (g + 10) + G g + g + 1 +
      (2 * (G (g + 10) + 1) * G (g + 10) + 1) := ⟨_, rfl⟩
  have hbound := packing_bound_le_pow_two hL g
  rw [← hE] at hbound
  obtain ⟨N, rfl⟩ : ∃ N, n = N + i := ⟨n - i, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, N = k + G g := ⟨N - G g, by omega⟩
  have hk : 2 * (G g + E + 2) ≤ k := by omega
  obtain ⟨hsum, h_le_7551⟩ := h_arg_1974 g F d f α hF hd hf hα0 hα (k + G g)
  set x := f.theta_bound_of_reduced_periods α (k + G g) with hx
  have hxk : (2 : ℝ) ^ k ≤ pair_height x := by simpa using h_le_7551 (by omega)
  have h_loc_15676 : ((E * (k + G g + 1) : ℕ) : ℝ) < pair_height x :=
    lt_of_lt_of_le (by exact_mod_cast linear_mul_lt_two_pow hk) hxk
  have h_loc_13491 : (G g + g + 1) * (k + G g) + (G (g + 10) + G (G (g + 10)) +
      (2 * (G (g + 10) + 1) * G (g + 10) + 1)) ≤ E * (k + G g + 1) := by
    rw [mul_add_one E (k + G g)]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have h_loc_3926 : ((G g + g + 1 : ℕ) : ℝ) * ((k + G g : ℕ) : ℝ) + (G (g + 10) + G (G (g + 10)) +
      (2 * ((G (g + 10) : ℝ) + 1) * G (g + 10) + 1)) ≤ ((E * (k + G g + 1) : ℕ) : ℝ) := by
    exact_mod_cast h_loc_13491
  have hpos : 0 ≤ ((G g + g + 1 : ℕ) : ℝ) * ((k + G g : ℕ) : ℝ) := by positivity
  have hx1 : x 1 ≠ 0 := fun h => by
    rw [pair_height_eq_zero_of_snd_eq_zero h] at h_loc_15676
    have : (0 : ℝ) ≤ G (g + 10) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ G (G (g + 10)) := Nat.cast_nonneg _
    nlinarith
  set a := hypersurface_of_finite_trdeg x
  have h_loc_20700 : ht a = pair_height x := field_arithmetic_assertion F x hx1
  have hPa : P.eval a ≠ 0 := fun h => by
    have hle := hRoot F F P (G (g + 10)) (G (g + 10)) a hP.1.ne_zero hPb.1 hPb.2
      (by simpa [Polynomial.aeval_def] using h)
    have : (0 : ℝ) ≤ G (G (g + 10)) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ G (g + 10) := Nat.cast_nonneg _
    linarith
  have hg2 : g ≤ G (g + 10) := (by omega : g ≤ g + 10).trans (hG.weight_lt_of_boundary_bound (g + 10)).le
  have scaled_root_bound := (h_loc_14932 (G (g + 10)) P hg2 hPb hP.2.1 a hPa).1
  have h_le_2070 : (2 : ℝ) ≤ P.natDegree - 3 := by
    have : (5 : ℝ) ≤ P.natDegree := by exact_mod_cast exists_weighted_homogeneous_monic_relation
    linarith
  have h_loc_21052 : 2 * pair_height x - G (G (g + 10)) ≤ polynomial_complexity P a := by
    have := mul_le_mul_of_nonneg_right h_le_2070 ((ht_nonneg_of_number_field a).trans_eq h_loc_20700)
    rw [h_loc_20700] at scaled_root_bound
    linarith
  obtain ⟨T, hT, h_lt_1271⟩ := h_arg_5730 F (f.theta_bound_of_reduced_periods α) β (k + G g)
  obtain ⟨v, hva, coordinate_pair_polynomial_1, h_arg_7253⟩ : ∃ v : HeightOneSpectrum (𝓞 F), v.valuation F a ≤ 1 ∧
      v.valuation F (P.eval a) < 1 ∧ v ∉ S ∪ T := by
    by_contra! hno
    have h1 := (polynomial_complexity_le_prime_weight (S ∪ T) hno).trans (ideal_bound_union_le S T)
    have h_le_5552 : ((k + G g : ℕ) : ℝ) * (ht β + 1) ≤ ((k + G g : ℕ) : ℝ) * (g + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have : 0 ≤ 2 * ((G (g + 10) : ℝ) + 1) * G (g + 10) + 1 := by positivity
    push_cast at h_loc_15676 h_loc_3926 hT h_le_5552 hsum
    linarith
  rw [Finset.mem_union, not_or] at h_arg_7253
  have hx' : x = x 1 • ![a, 1] := pair_eq_smul_affine hx1
  have hshift : ∀ s, f.theta_bound_of_reduced_periods α (k + G g + s) = x 1 ^ d ^ s • f.apply^[s] ![a, 1] := fun s => by
    rw [← iterate_apply_smul, ← hx']
    simp only [hx, theta_bound_of_reduced_periods]
    rw [Nat.add_comm _ s, Function.iterate_add_apply]
  obtain ⟨h_loc_14297, h_arg_578⟩ := h_loc_24510 v h_arg_7253.1 a hva coordinate_pair_polynomial_1
  refine ⟨v, by rw [hshift, ideal_relation_smul_iff (pow_ne_zero _ hx1)]; exact h_loc_14297, fun m hm eva_108 => ?_⟩
  rcases lt_or_ge m (k + G g) with hmN | hmN
  · exact h_lt_1271 v h_arg_7253.2 m hmN eva_108
  · obtain ⟨s, rfl⟩ : ∃ s, m = k + G g + s := ⟨m - (k + G g), by omega⟩
    rw [hshift, ideal_relation_smul_iff (pow_ne_zero _ hx1)]
    exact h_arg_578 s (by omega)

end Corollaries_1.NumberFieldPolynomials_4
