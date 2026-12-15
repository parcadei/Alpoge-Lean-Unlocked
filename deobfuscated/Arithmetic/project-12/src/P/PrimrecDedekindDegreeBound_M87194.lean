module
public import P.FgAdjoinAndIsTranscendenceBasis_M49596

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement_1

def degree_height_cutoff (e H : ℕ) : ℕ := (2 * ((e + 1) ^ 2 * (H + 1)) ^ 2) ^ e

theorem dedekind_degree_height_bound_mono {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    degree_height_cutoff e H ≤ degree_height_cutoff e' H' := by
  unfold degree_height_cutoff
  calc (2 * ((e + 1) ^ 2 * (H + 1)) ^ 2) ^ e ≤ (2 * ((e' + 1) ^ 2 * (H' + 1)) ^ 2) ^ e := by gcongr
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) he

theorem primrec_dedekind_degree_bound : Primrec₂ degree_height_cutoff := by
  have ten_101 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h2 : Primrec fun _ : ℕ × ℕ => 2 := Primrec.const 2
  exact ten_101.comp (Primrec.nat_mul.comp h2 (ten_101.comp (Primrec.nat_mul.comp
    (ten_101.comp (Primrec.succ.comp Primrec.fst) h2) (Primrec.succ.comp Primrec.snd)) h2)) Primrec.fst

private lemma aeval_derivative_resultant (p : ℚ[X]) (w : ℂ) :
    aeval w (resultant ((derivative p).map C) (C X - p.map C) (derivative p).natDegree p.natDegree) =
      ((derivative p).map (algebraMap ℚ ℂ)).leadingCoeff ^ p.natDegree *
        (((derivative p).map (algebraMap ℚ ℂ)).roots.map fun z => w - aeval z p).prod := by
  have h1 : ((derivative p).map C).map (aeval w).toRingHom = (derivative p).map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext_rat _ _
  have h2 : (C X - p.map C).map (aeval w).toRingHom = C w - p.map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_sub, map_C, Polynomial.map_map]
    congr 1
    · simp
    · congr 1
      exact RingHom.ext_rat _ _
  have exists_weighted_homogeneous_monic_relation : (C w - p.map (algebraMap ℚ ℂ)).natDegree ≤ p.natDegree :=
    (natDegree_sub_le _ _).trans (by simp)
  have key := resultant_map_map ((derivative p).map C) (C X - p.map C)
    (derivative p).natDegree p.natDegree (aeval w).toRingHom
  have hr := resultant_eq_prod_eval ((derivative p).map (algebraMap ℚ ℂ)) _ _ exists_weighted_homogeneous_monic_relation (IsAlgClosed.splits _)
  rw [natDegree_map] at hr
  rw [h1, h2, hr] at key
  rw [show aeval w _ = (aeval w).toRingHom _ from rfl, ← key]
  congr 2
  refine Multiset.map_congr rfl fun z _ => ?_
  simp [eval_map_algebraMap]

private lemma exists_boundary_eval_norm_le {q : ℤ[X]} {n H : ℕ} (hn : q.natDegree ≤ n) (hH : ∀ i, |q.coeff i| ≤ (H : ℤ))
    (z : ℂ) : ‖(q.map (Int.castRingHom ℂ)).eval z‖ ≤ (n + 1) * H * max 1 ‖z‖ ^ n := by
  rw [eval_eq_sum_range' (natDegree_map_le.trans_lt (Nat.lt_succ_of_le hn)) z]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range (n + 1), ‖(q.map (Int.castRingHom ℂ)).coeff i * z ^ i‖
      ≤ ∑ i ∈ Finset.range (n + 1), (H : ℝ) * max 1 ‖z‖ ^ n := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_mul, norm_pow, coeff_map, eq_intCast, Complex.norm_intCast]
        gcongr
        · exact_mod_cast hH i
        · calc ‖z‖ ^ i ≤ max 1 ‖z‖ ^ i := by gcongr; exact le_max_right _ _
            _ ≤ max 1 ‖z‖ ^ n :=
              pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    _ = _ := by simp; ring_nf

theorem critical_values_characterization {p : ℚ[X]} {e H : ℕ} (hp1 : 1 ≤ p.natDegree) (hp : degree_and_integral_coeff_bounds p e H) :
    ∃ χ : ℚ[X], χ ≠ 0 ∧ degree_and_integral_coeff_bounds χ e (degree_height_cutoff e H) ∧
      (∀ w : ℂ, aeval w χ = 0 → ∃ z : ℂ, aeval z (derivative p) = 0 ∧ w = aeval z p) ∧
      ∀ z : ℂ, aeval z (derivative p) = 0 → aeval (aeval z p) χ = 0 := by
  classical
  obtain ⟨hpe, hpc⟩ := hp
  obtain ⟨q, hq⟩ := (mem_lifts (f := Int.castRingHom ℚ) p).1 ((lifts_iff_coeff_lifts (f := Int.castRingHom ℚ) p).2 fun i => by
    obtain ⟨z, -, hz⟩ := hpc i
    exact ⟨z, by simpa using hz⟩)
  have h_mem_18 : ∀ i, |q.coeff i| ≤ (H : ℤ) := fun i => by
    obtain ⟨z, hz, bounded_integral_weighted_coeff⟩ := hpc i
    rw [← hq, coeff_map, eq_intCast, Int.cast_inj] at bounded_integral_weighted_coeff
    rwa [bounded_integral_weighted_coeff] at hz
  set n := p.natDegree with hn
  have module_condition_of_extension : q.natDegree = n := by
    rw [hn, ← hq, natDegree_map_eq_of_injective (RingHom.injective_int _)]
  set Q : ℂ[X] := q.map (Int.castRingHom ℂ) with hQ
  have hpQ : p.map (algebraMap ℚ ℂ) = Q := by
    rw [← hq, Polynomial.map_map]
    congr 1
  set P' : ℂ[X] := (derivative p).map (algebraMap ℚ ℂ) with hP'
  have hP'Q : P' = derivative Q := by rw [hP', ← hpQ, derivative_map]
  have h_ne_zero_691 : derivative p ≠ 0 := fun h => by have := derivative_eq_zero.1 h; omega
  have h_ne_zero_1206 : P' ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 h_ne_zero_691
  have hlc : P'.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h_ne_zero_1206
  have hpz : ∀ z : ℂ, aeval z p = Q.eval z := fun z => by rw [← eval_map_algebraMap, hpQ]
  set s := P'.roots.map fun z => aeval z p with hs
  set h_loc_23725 : ℂ[X] := C (P'.leadingCoeff ^ n) * (s.map fun a => X - C a).prod with h_loc_10935
  set h_loc_23612 : ℤ[X] := resultant ((derivative q).map C) (C X - q.map C) (derivative p).natDegree n
  set χ : ℚ[X] := resultant ((derivative p).map C) (C X - p.map C) (derivative p).natDegree n with hχ
  have h_mem_1515 : h_loc_23612.map (Int.castRingHom ℚ) = χ := by
    have hφ : (mapRingHom (Int.castRingHom ℚ)).comp (C : ℤ →+* ℤ[X]) =
        (C : ℚ →+* ℚ[X]).comp (Int.castRingHom ℚ) := RingHom.ext_int _ _
    rw [← coe_mapRingHom, ← resultant_map_map, Polynomial.map_map, Polynomial.map_sub,
      Polynomial.map_map, hφ, ← Polynomial.map_map, ← Polynomial.map_map, map_C, coe_mapRingHom, map_X,
      ← derivative_map, hq]
  have is_unit_of_matrix_base_change : χ.map (algebraMap ℚ ℂ) = h_loc_23725 := by
    refine Polynomial.funext fun w => ?_
    rw [eval_map_algebraMap, hχ, aeval_derivative_resultant, h_loc_10935, eval_mul, eval_C, eval_multiset_prod, hs,
      Multiset.map_map, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun z _ => by simp
  have h_loc_10650 : h_loc_23612.map (Int.castRingHom ℂ) = h_loc_23725 := by
    rw [← is_unit_of_matrix_base_change, ← h_mem_1515, Polynomial.map_map]
    congr 1
  have h_ne_zero_256 : h_loc_23725 ≠ 0 := mul_ne_zero (by simpa using pow_ne_zero _ hlc)
    (Multiset.prod_ne_zero fun h => by
      obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 h
      exact X_sub_C_ne_zero a ha)
  have h_le_4882 : χ ≠ 0 := fun h => h_ne_zero_256 (by rw [← is_unit_of_matrix_base_change, h, Polynomial.map_zero])
  have hcard : Multiset.card s ≤ n - 1 := by
    rw [hs, Multiset.card_map]
    exact (card_roots' _).trans (by rw [hP', natDegree_map]; exact natDegree_derivative_le p)
  have exists_weighted_homogeneous_monic_relation : χ.natDegree ≤ n - 1 := by
    rw [← natDegree_map (algebraMap ℚ ℂ), is_unit_of_matrix_base_change, h_loc_10935]
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; exact hcard)
  have hle_101 : (1 : ℝ) ≤ H := by
    obtain ⟨z, hz, bounded_integral_weighted_coeff⟩ := hpc n
    have : p.coeff n ≠ 0 := leadingCoeff_ne_zero.2 (fun h => by rw [hn, h, natDegree_zero] at hp1; omega)
    have h_loc_8439 : z ≠ 0 := fun h => this (by rw [← bounded_integral_weighted_coeff, h, Int.cast_zero])
    exact_mod_cast (Int.one_le_abs h_loc_8439).trans hz
  set m : ℝ := (P'.roots.map fun z => max 1 ‖z‖).prod with hm
  have hM : h_loc_23725.mahlerMeasure ≤ ((n + 1) * H) ^ Multiset.card s * (n * (n * H)) ^ n := by
    have com_102 : h_loc_23725.mahlerMeasure = ‖P'.leadingCoeff‖ ^ n * (P'.roots.map fun z => max 1 ‖aeval z p‖).prod := by
      rw [h_loc_10935, mahlerMeasure_mul, mahlerMeasure_const, prod_mahlerMeasure_eq_mahlerMeasure_prod,
        Multiset.map_map, hs, Multiset.map_map, norm_pow]
      simp [Function.comp_def, mahlerMeasure_X_sub_C]
    have scaled_root_bound : (P'.roots.map fun z => max 1 ‖aeval z p‖).prod ≤ ((n + 1) * H) ^ Multiset.card s * m ^ n := by
      calc _ ≤ (P'.roots.map fun z => ((n + 1) * H : ℝ) * max 1 ‖z‖ ^ n).prod := by
            refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity) fun z _ => max_le ?_ ?_
            · exact one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_pow₀ (le_max_left _ _))
            · rw [hpz]; exact_mod_cast exists_boundary_eval_norm_le module_condition_of_extension.le h_mem_18 z
        _ = _ := by rw [Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.map_const',
              Multiset.prod_replicate, hs, Multiset.card_map]
    have h_le_3861 : P'.mahlerMeasure ≤ n * (n * H) := by
      refine (mahlerMeasure_le_sum_norm_coeff P').trans ?_
      rw [sum_over_range' P' (fun _ => norm_zero) n
        (by rw [hP', natDegree_map]; exact (natDegree_derivative_le p).trans_lt (by omega))]
      refine (Finset.sum_le_sum (g := fun _ => (n : ℝ) * H) fun i hi => ?_).trans
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      rw [hP'Q, coeff_derivative, hQ, coeff_map, eq_intCast, norm_mul, Complex.norm_intCast]
      have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hi
      calc |(q.coeff (i + 1) : ℝ)| * ‖(i : ℂ) + 1‖ ≤ H * n := by
            gcongr
            · exact_mod_cast h_mem_18 (i + 1)
            · exact (norm_add_le _ _).trans (by simpa using hi)
        _ = n * H := mul_comm _ _
    calc h_loc_23725.mahlerMeasure ≤ ‖P'.leadingCoeff‖ ^ n * (((n + 1) * H) ^ Multiset.card s * m ^ n) := by
          rw [com_102]; gcongr
      _ = ((n + 1) * H) ^ Multiset.card s * P'.mahlerMeasure ^ n := by
          rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, mul_pow, ← hm]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mahlerMeasure_nonneg _) h_le_3861 n) (by positivity)
  refine ⟨χ, h_le_4882, ⟨exists_weighted_homogeneous_monic_relation.trans (by omega), fun i => ⟨h_loc_23612.coeff i, ?_, by rw [← h_mem_1515, coeff_map, eq_intCast]⟩⟩, ?_, ?_⟩
  ·
    have hc : |(h_loc_23612.coeff i : ℝ)| ≤ 2 ^ e * (((n + 1) * H) ^ Multiset.card s * (n * (n * H)) ^ n) := by
      rw [← Complex.norm_intCast, ← eq_intCast (Int.castRingHom ℂ), ← coeff_map, h_loc_10650]
      refine (norm_coeff_le_choose_mul_mahlerMeasure i h_loc_23725).trans (mul_le_mul ?_ hM
        (mahlerMeasure_nonneg _) (by positivity))
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos
        ((natDegree_C_mul_le _ _).trans (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega)))
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ((e : ℝ) + 1) ^ 2 * (H + 1) := ⟨_, rfl⟩
    have eva_108 : (n : ℝ) ≤ e := by exact_mod_cast hpe
    have he0 : (0 : ℝ) ≤ e := by positivity
    have form_nonneg_of_mem : (0 : ℝ) ≤ n := by positivity
    have hE : (n : ℝ) + 1 ≤ (e + 1) ^ 2 := by nlinarith
    have hle_121 : (n : ℝ) * n ≤ (e + 1) ^ 2 := by nlinarith
    have h_le_6454 : 1 ≤ Y := hY ▸ one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith)
    have hK : ((n : ℝ) + 1) * H ≤ Y := hY ▸ mul_le_mul hE (by linarith) (by positivity) (by positivity)
    have hK' : (n : ℝ) * (n * H) ≤ Y := by
      rw [← mul_assoc, hY]; exact mul_le_mul hle_121 (by linarith) (by positivity) (by positivity)
    have hb : 2 ^ e * (((n + 1) * H) ^ Multiset.card s * (n * (n * H)) ^ n) ≤ (2 * Y ^ 2 : ℝ) ^ e := by
      calc _ ≤ (2 : ℝ) ^ e * (Y ^ e * Y ^ e) := by
            gcongr
            · exact (pow_le_pow_left₀ (by positivity) hK _).trans (pow_le_pow_right₀ h_le_6454 (by omega))
            · exact (pow_le_pow_left₀ (by positivity) hK' _).trans (pow_le_pow_right₀ h_le_6454 hpe)
        _ = _ := by ring
    have : |(h_loc_23612.coeff i : ℝ)| ≤ (degree_height_cutoff e H : ℝ) := by
      unfold degree_height_cutoff; push_cast; exact hc.trans (hY ▸ hb)
    exact_mod_cast this
  · intro w hw
    rw [hχ, aeval_derivative_resultant, mul_eq_zero, or_iff_right (pow_ne_zero _ hlc), Multiset.prod_eq_zero_iff] at hw
    obtain ⟨z, hz, hwz⟩ := Multiset.mem_map.1 hw
    refine ⟨z, ?_, sub_eq_zero.1 hwz⟩
    rw [← eval_map_algebraMap]
    exact (mem_roots h_ne_zero_1206).1 hz
  · intro z hz
    rw [hχ, aeval_derivative_resultant]
    refine mul_eq_zero_of_right _ (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨z, ?_, sub_self _⟩))
    rw [mem_roots h_ne_zero_1206, IsRoot, eval_map_algebraMap]
    exact hz

end Corollaries_1
