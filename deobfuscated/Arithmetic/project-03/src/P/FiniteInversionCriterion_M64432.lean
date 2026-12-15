module
public import P.AlmostCollinearOrCospherical_M23286

@[expose] public section

noncomputable section

namespace Corollaries_1.ArithmeticHeights_1

private def complex_displacement (O z : ℂ) : ℂ := (z - O)⁻¹

private lemma centered_value_self (O : ℂ) : complex_displacement O O = 0 := by
  simp [complex_displacement]

private lemma complex_coordinate_injective (O : ℂ) : Function.Injective (complex_displacement O) := by
  intro z w h
  simpa [complex_displacement] using h

private lemma norm_inversion_sub {O z w : ℂ} (hz : z ≠ O) (hw : w ≠ O) :
    ‖complex_displacement O z - complex_displacement O w‖ = ‖z - w‖ / (‖z - O‖ * ‖w - O‖) := by
  rw [complex_displacement, complex_displacement, inv_sub_inv (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hw),
    norm_div, norm_mul, sub_sub_sub_cancel_right, norm_sub_rev w z]

private lemma complex_set_affine_image {O : ℂ} {S : Set ℂ}
    (hS : complex_set_condition_1 S) (hO : O ∈ S) :
    complex_set_condition_1 (complex_displacement O '' S) := by
  rintro _ ⟨z, h_mem_158, rfl⟩ _ ⟨w, h_loc_23872, rfl⟩
  obtain ⟨q, hq⟩ := hS z h_mem_158 w h_loc_23872
  obtain ⟨q₁, hq₁⟩ := hS z h_mem_158 O hO
  obtain ⟨q₂, hq₂⟩ := hS w h_loc_23872 O hO
  rcases eq_or_ne z O with rfl | h_mem_1253
  · refine ⟨q₂⁻¹, ?_⟩
    rw [centered_value_self, zero_sub, norm_neg, complex_displacement, norm_inv, hq₂, Rat.cast_inv]
  rcases eq_or_ne w O with rfl | h_loc_8144
  · refine ⟨q₁⁻¹, ?_⟩
    rw [centered_value_self, sub_zero, complex_displacement, norm_inv, hq₁, Rat.cast_inv]
  refine ⟨q / (q₁ * q₂), ?_⟩
  rw [norm_inversion_sub h_mem_1253 h_loc_8144, hq, hq₁, hq₂, Rat.cast_div, Rat.cast_mul]

private lemma norm_sub_eq_iff_re_div_eq_half {w d : ℂ} (hw : w ≠ 0) :
    ‖w - d‖ = ‖d‖ ↔ (d * w⁻¹).re = 1 / 2 := by
  have hn : w.re * w.re + w.im * w.im ≠ 0 := by
    have h := Complex.normSq_eq_zero.not.mpr hw
    rwa [Complex.normSq_apply] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.mul_re, Complex.inv_re, Complex.inv_im,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    show d.re * (w.re / (w.re * w.re + w.im * w.im)) - d.im * (-w.im / (w.re * w.re + w.im * w.im))
      = (d.re * w.re + d.im * w.im) / (w.re * w.re + w.im * w.im) by ring, div_eq_iff hn]
  constructor <;> intro h <;> linarith

private lemma collinear_of_re_mul_eq {d : ℂ} {A : Set ℂ} (hd : d ≠ 0)
    (hA : ∀ u ∈ A, (d * u).re = 1 / 2) : Collinear ℝ A := by
  have hn : d.re * d.re + d.im * d.im ≠ 0 := by
    have h := Complex.normSq_eq_zero.not.mpr hd
    rwa [Complex.normSq_apply] at h
  have hn' : d.re ^ 2 + d.im ^ 2 ≠ 0 := by rwa [sq, sq]
  refine (collinear_iff_exists_forall_eq_smul_vadd A).2
    ⟨⟨d.re / (2 * (d.re * d.re + d.im * d.im)), -d.im / (2 * (d.re * d.re + d.im * d.im))⟩,
      ⟨d.im, d.re⟩, fun u hu => ⟨(d.re * u.im + d.im * u.re) / (d.re * d.re + d.im * d.im), ?_⟩⟩
  have h := hA u hu
  rw [Complex.mul_re] at h
  rw [vadd_eq_add, Complex.real_smul]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    linear_combination (2 * d.re) * h
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    linear_combination (-(2 * d.im)) * h

private lemma re_mul_eq_of_collinear {d u₁ finite_index_system_data : ℂ} {A : Set ℂ} (hA : Collinear ℝ A)
    (h₁ : u₁ ∈ A) (h₂ : finite_index_system_data ∈ A) (eva_108 : u₁ ≠ finite_index_system_data) (hu₁ : (d * u₁).re = 1 / 2)
    (hu₂ : (d * finite_index_system_data).re = 1 / 2) : ∀ u ∈ A, (d * u).re = 1 / 2 := by
  intro u hu
  obtain ⟨r, rfl⟩ :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.1 (hA.mem_affineSpan_of_mem_of_ne h₁ h₂ hu eva_108)
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul, mul_add,
    mul_left_comm, Complex.add_re, Complex.re_ofReal_mul, mul_sub, Complex.sub_re, hu₁, hu₂]
  ring

theorem finite_inversion_criterion : finite_index_condition_9 := by
  intro B hL S T hS hTS hB ⟨c, ρ, hc⟩
  obtain ⟨O, h_loc_22810⟩ := Set.nonempty_of_encard_ne_zero (pos_of_gt hB).ne'
  have h_loc_13705 := hTS h_loc_22810
  have hρ : ρ = ‖O - c‖ := by rw [← hc O h_loc_22810, dist_eq_norm]
  have hd : c - O ≠ 0 := by
    intro h
    have hsub : T ⊆ {O} := fun z hz => by
      have h' := hc z hz
      rw [hρ, sub_eq_zero.mp h, sub_self, norm_zero, dist_eq_zero] at h'
      exact h'
    have h' := hB.trans_le ((Set.encard_le_encard hsub).trans_eq (Set.encard_singleton O))
    exact absurd (Nat.cast_lt.mp (h'.trans_eq Nat.cast_one.symm)) (by omega)
  have h_loc_16330 : ∀ z ∈ T, z ≠ O → ((c - O) * complex_displacement O z).re = 1 / 2 := fun z hz h_mem_1253 => by
    refine (norm_sub_eq_iff_re_div_eq_half (sub_ne_zero.mpr h_mem_1253)).1 ?_
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hc z hz, hρ, norm_sub_rev]
  have hcard : ((B + 6 : ℕ) : ℕ∞) < (complex_displacement O '' (T \ {O})).encard := by
    rw [(complex_coordinate_injective O).encard_image]
    refine lt_of_not_ge fun h => hB.not_ge ?_
    rw [← Set.encard_sdiff_singleton_add_one h_loc_22810]
    calc (T \ {O}).encard + 1 ≤ ((B + 6 : ℕ) : ℕ∞) + 1 := by gcongr
      _ = ((B + 7 : ℕ) : ℕ∞) := by push_cast; ring
  obtain ⟨T'', h_arg_12506, h_arg_11777, hT''⟩ := hL _ _ (complex_set_affine_image hS h_loc_13705)
    (Set.image_mono fun z hz => hTS hz.1) (lt_of_le_of_lt (by gcongr; omega) hcard)
    (collinear_of_re_mul_eq hd (by rintro _ ⟨z, ⟨h_loc_16434, h_mem_1253⟩, rfl⟩; exact h_loc_16330 z h_loc_16434 h_mem_1253))
  have h_loc_14297 : 1 < (complex_displacement O '' (T \ {O}) ∩ T'').encard := by
    refine lt_of_not_ge fun h => hcard.not_ge ?_
    calc (complex_displacement O '' (T \ {O})).encard
        ≤ (complex_displacement O '' (T \ {O}) ∩ T'' ∪ (complex_displacement O '' S \ T'')).encard := by
          refine Set.encard_le_encard fun u hu => ?_
          by_cases h_loc_1774 : u ∈ T''
          · exact Or.inl ⟨hu, h_loc_1774⟩
          · exact Or.inr ⟨Set.image_mono (fun z hz => hTS hz.1) hu, h_loc_1774⟩
      _ ≤ 1 + 4 := (Set.encard_union_le _ _).trans (add_le_add h h_arg_11777)
      _ ≤ ((B + 6 : ℕ) : ℕ∞) := by norm_cast; omega
  obtain ⟨u₁, finite_index_system_data, ⟨⟨z₁, ⟨h_arg_14154, h_arg_4954⟩, rfl⟩, hu₁⟩, ⟨⟨z₂, ⟨h_arg_9772, h_arg_4349⟩, rfl⟩, hu₂⟩, eva_108⟩ :=
    Set.one_lt_encard_iff.1 h_loc_14297
  have h_loc_17868 := re_mul_eq_of_collinear hT'' hu₁ hu₂ eva_108 (h_loc_16330 z₁ h_arg_14154 h_arg_4954) (h_loc_16330 z₂ h_arg_9772 h_arg_4349)
  have house_zero_2 : (0 : ℂ) ∉ T'' := fun h => by simpa using h_loc_17868 0 h
  refine ⟨{z ∈ S | dist z c = ρ}, fun z hz => hz.1, ?_, ⟨c, ρ, fun z hz => hz.2⟩⟩
  have hsub : insert 0 (complex_displacement O '' (S \ {z ∈ S | dist z c = ρ})) ⊆
      complex_displacement O '' S \ T'' := by
    rintro _ (rfl | ⟨z, ⟨h_mem_158, hz⟩, rfl⟩)
    · exact ⟨⟨O, h_loc_13705, centered_value_self O⟩, house_zero_2⟩
    refine ⟨⟨z, h_mem_158, rfl⟩, fun h => hz ⟨h_mem_158, ?_⟩⟩
    have h_mem_1253 : z ≠ O := by
      rintro rfl
      exact house_zero_2 (centered_value_self z ▸ h)
    have h' := (norm_sub_eq_iff_re_div_eq_half (sub_ne_zero.mpr h_mem_1253)).2 (h_loc_17868 _ h)
    rw [sub_sub_sub_cancel_right] at h'
    rw [dist_eq_norm, h', hρ, norm_sub_rev]
  have hnot : (0 : ℂ) ∉ complex_displacement O '' (S \ {z ∈ S | dist z c = ρ}) := by
    rintro ⟨z, ⟨h_mem_158, hz⟩, h⟩
    rw [← centered_value_self O] at h
    exact hz ⟨h_mem_158, complex_coordinate_injective O h ▸ hc O h_loc_22810⟩
  have h := (Set.encard_le_encard hsub).trans h_arg_11777
  rw [Set.encard_insert_of_notMem hnot, (complex_coordinate_injective O).encard_image] at h
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 (h.trans_eq (by norm_num))

end Corollaries_1.ArithmeticHeights_1
