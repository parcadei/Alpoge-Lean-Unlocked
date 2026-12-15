module
public import P.FractionalLinearDifference_M62941

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open ComplexConjugate Corollaries_1.IntegralPolynomialModules w_arith.V.EffectiveForm_1

private def centered_complex_map (O z : ℂ) : ℂ := O + (conj (z - O))⁻¹

private lemma centered_map_involutive (O z : ℂ) : centered_complex_map O (centered_complex_map O z) = z := by
  simp [centered_complex_map]

private lemma centered_map_injective (O : ℂ) : Function.Injective (centered_complex_map O) :=
  Function.LeftInverse.injective (centered_map_involutive O)

private lemma dist_centered_map {O z w : ℂ} (hz : z ≠ O) (hw : w ≠ O) :
    dist (centered_complex_map O z) (centered_complex_map O w) = dist z w / (dist z O * dist w O) := by
  have hz' : conj (z - O) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hz)
  have hw' : conj (w - O) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hw)
  simp only [Complex.dist_eq]
  rw [centered_complex_map, centered_complex_map, add_sub_add_left_eq_sub, inv_sub_inv hz' hw', ← map_sub, ← map_mul,
    norm_div, Complex.norm_conj, Complex.norm_conj, norm_mul, sub_sub_sub_cancel_right,
    norm_sub_rev w z]

private lemma dist_centered_map_center (O z : ℂ) :
    dist (centered_complex_map O z) O = (dist z O)⁻¹ := by
  rw [Complex.dist_eq, Complex.dist_eq, centered_complex_map, add_sub_cancel_left, norm_inv,
    Complex.norm_conj]

private lemma centered_circle_line_equation {O c z : ℂ} (hz : z ≠ O) :
    z ∈ Metric.sphere c ‖O - c‖ ↔ centered_complex_map O z ∈ complex_region_1 (2 * (c - O).re)
      (2 * (c - O).im) (1 + 2 * ((c - O).re * O.re + (c - O).im * O.im)) := by
  have hn : (z.re - O.re) ^ 2 + (z.im - O.im) ^ 2 ≠ 0 := by
    have := Complex.normSq_pos.mpr (sub_ne_zero.mpr hz)
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at this
    nlinarith
  rw [Metric.mem_sphere, Complex.dist_eq, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm]
  simp only [complex_region_1, Set.mem_ofPred_eq, centered_complex_map, Complex.add_re, Complex.add_im,
    Complex.inv_re, Complex.inv_im, Complex.normSq_conj, Complex.conj_re, Complex.conj_im]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  constructor
  · intro h
    field_simp
    linear_combination -h
  · intro h
    field_simp at h
    linear_combination -h

private lemma distance_condition_centered_map {a b c : ℕ} {O z w : ℂ} (hzw : distance_condition a z w)
    (hz : distance_condition b z O) (hw : distance_condition c w O) (h_mem_1253 : z ≠ O) (h_loc_8144 : w ≠ O) :
    distance_condition (a * (b * c)) (centered_complex_map O z) (centered_complex_map O w) := by
  obtain ⟨t, ht, hzw⟩ := hzw
  obtain ⟨s, hs, hz⟩ := hz
  obtain ⟨s', hs', hw⟩ := hw
  refine ⟨t / (s * s'), ht.hol_100 (hs.mul hs'), ?_⟩
  rw [dist_centered_map h_mem_1253 h_loc_8144, hzw, hz, hw]
  push_cast
  rfl

private lemma distance_condition_of_common_center {a b c : ℕ} {O z w : ℂ}
    (hzw : distance_condition a (centered_complex_map O z) (centered_complex_map O w)) (hz : distance_condition b z O)
    (hw : distance_condition c w O) (h_mem_1253 : z ≠ O) (h_loc_8144 : w ≠ O) : distance_condition (a * b * c) z w := by
  obtain ⟨t, ht, hzw⟩ := hzw
  obtain ⟨s, hs, hz⟩ := hz
  obtain ⟨s', hs', hw⟩ := hw
  refine ⟨t * s * s', (ht.mul hs).mul hs', ?_⟩
  have hz₀ : dist z O ≠ 0 := dist_ne_zero.mpr h_mem_1253
  have hw₀ : dist w O ≠ 0 := dist_ne_zero.mpr h_loc_8144
  rw [dist_centered_map h_mem_1253 h_loc_8144] at hzw
  push_cast
  rw [← hzw, ← hz, ← hw]
  field_simp

private lemma distance_condition_centered_map_center {a : ℕ} {O z : ℂ} (h : distance_condition a z O) :
    distance_condition a (centered_complex_map O z) O := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t⁻¹, ht.exi_104, by rw [dist_centered_map_center, h, Rat.cast_inv]⟩

theorem complex_rational_field_condition : field_degree_condition_4 := by
  intro G G' hGG' hT hL g S hS c r hr u w hu hw h_loc_23872 hwu z ⟨h_mem_158, bounded_integral_weighted_coeff⟩ i
  have hG := hGG'.1
  set O := u 2
  have h_loc_13705 : O ∈ S := (hu.2.1 2).1
  have h_loc_24491 : O ∈ Metric.sphere c r := (hu.2.1 2).2
  obtain rfl : r = ‖O - c‖ := by rw [Metric.mem_sphere, Complex.dist_eq] at h_loc_24491; exact h_loc_24491.symm
  have h_le_7478 : g ≤ G' g := hGG'.le (hG.le_iterate_of_growth 0 g) (by norm_num)
  by_cases h_mem_1253 : z = O
  · rw [h_mem_1253]
    exact (hu.2.2 2 i).mono h_le_7478
  have wed_100 : c - O ≠ 0 := fun h => by
    rw [sub_eq_zero] at h
    rw [h, sub_self, norm_zero] at hr
    exact lt_irrefl 0 hr
  have hab : 2 * (c - O).re ≠ 0 ∨ 2 * (c - O).im ≠ 0 := by
    by_contra h
    push Not at h
    exact wed_100 (Complex.ext (by simpa using h.1) (by simpa using h.2))
  have hS' : complex_set_condition_1 (centered_complex_map O '' (S \ {O})) := by
    rintro _ ⟨z, ⟨h_mem_158, h_mem_1253⟩, rfl⟩ _ ⟨w, ⟨h_loc_23872, h_loc_8144⟩, rfl⟩
    obtain ⟨q, hq⟩ := hS z h_mem_158 w h_loc_23872
    obtain ⟨q₁, hq₁⟩ := hS z h_mem_158 O h_loc_13705
    obtain ⟨q₂, hq₂⟩ := hS w h_loc_23872 O h_loc_13705
    refine ⟨q / (q₁ * q₂), ?_⟩
    rw [← Complex.dist_eq, dist_centered_map h_mem_1253 h_loc_8144, Complex.dist_eq, Complex.dist_eq,
      Complex.dist_eq, hq, hq₁, hq₂]
    push_cast
    rfl
  have eva_108 (j : Fin 2) : u j.castSucc ≠ O := fun h => Fin.castSucc_ne_last j (hu.1 h)
  have h_loc_8144 (j : Fin 5) : w j ≠ O := fun h => (h_loc_23872 j).2 (h ▸ h_loc_24491)
  set k := g * (g * g)
  set u' : Fin 2 → ℂ := fun j => centered_complex_map O (u j.castSucc)
  have hbase : bounded_polynomial_configuration k (centered_complex_map O '' (S \ {O}) ∩ complex_region_1 (2 * (c - O).re)
      (2 * (c - O).im) (1 + 2 * ((c - O).re * O.re + (c - O).im * O.im))) u' := by
    refine ⟨(centered_map_injective O).comp (hu.1.comp (Fin.castSucc_injective 2)), fun j =>
      ⟨⟨_, ⟨(hu.2.1 _).1, eva_108 j⟩, rfl⟩,
        (centered_circle_line_equation (eva_108 j)).1 (hu.2.1 _).2⟩, fun j j' => ?_⟩
    exact distance_condition_centered_map (hu.2.2 _ _) (hu.2.2 _ 2) (hu.2.2 _ 2) (eva_108 j) (eva_108 j')
  have hb := hL k _ hS' _ _ _ hab u' (centered_complex_map O ∘ w) hbase
    ((centered_map_injective O).comp hw)
    (fun j => ⟨⟨w j, ⟨(h_loc_23872 j).1, h_loc_8144 j⟩, rfl⟩,
      fun h => (h_loc_23872 j).2 ((centered_circle_line_equation (h_loc_8144 j)).2 h)⟩)
    (by
      rintro _ ⟨j, rfl⟩ j'
      exact distance_condition_centered_map (hwu _ ⟨j, rfl⟩ _) (hwu _ ⟨j, rfl⟩ 2) (hu.2.2 _ 2) (h_loc_8144 j)
        (eva_108 j'))
  have hzb := hb (centered_complex_map O z)
    ⟨⟨z, ⟨h_mem_158, h_mem_1253⟩, rfl⟩, (centered_circle_line_equation h_mem_1253).1 bounded_integral_weighted_coeff⟩
  set m := G k + k + g
  have h_exists_50 (j : Fin 2) : distance_condition m O (u' j) :=
    (distance_condition_centered_map_center (hu.2.2 _ 2)).symm.mono (by omega)
  obtain ⟨q, hq⟩ := hS z h_mem_158 O h_loc_13705
  have h_mem_659 : distance_condition (G m) z O := by
    have := hT m (u' 0) (u' 1) (centered_complex_map O z) O ((hbase.1.ne (by decide)))
      ((hbase.2.2 0 1).mono (by omega)) ((hzb 0).mono (by omega)) ((hzb 1).mono (by omega))
      (h_exists_50 0) (h_exists_50 1)
      ⟨q⁻¹, by rw [dist_centered_map_center, Complex.dist_eq, hq, Rat.cast_inv]⟩
    simpa only [centered_map_involutive] using distance_condition_centered_map_center this
  have hk : k ≤ G^[2] g := hG.mat_101 (hG.le_iterate_of_growth 1 g)
    (hG.mat_101 (hG.le_iterate_of_growth 0 g) (hG.le_iterate_of_growth 0 g))
  have h_loc_1268 : G k ≤ G^[3] g := hG.apply_le_iterate_succ hk
  have hm : m ≤ G^[5] g :=
    hG.lev_100 (hG.lev_100 h_loc_1268 (hG.up hk (by norm_num))) (hG.le_iterate_of_growth 4 g)
  have h_measurable_43 : G m ≤ G^[6] g := hG.apply_le_iterate_succ hm
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact h_mem_659.mono (hGG'.le h_measurable_43 (by norm_num))
  · refine (distance_condition_of_common_center (hzb j) h_mem_659 (hu.2.2 _ 2) h_mem_1253 (eva_108 j)).mono
      (hGG'.le (i := 8) ?_ (by norm_num))
    exact hG.mat_101 (hG.mat_101 (hG.up h_loc_1268 (by norm_num)) h_measurable_43) (hG.le_iterate_of_growth 7 g)

end Corollaries_1.NumberFieldPolynomials_4
