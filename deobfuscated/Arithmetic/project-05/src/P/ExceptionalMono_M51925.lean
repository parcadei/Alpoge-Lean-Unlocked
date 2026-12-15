module

public import P.WeightedHeightInequalityWithError_M16860
public import P.HeightInvariantUnderFieldAut_M52888
public import P.HeightMulLe_M99787

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open AbcStatement_1 w_arith.V.EffectiveForm_1

private theorem exceptional_mono_1 {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R}
    (h : Exceptional_1 e t) (he : e ≤ e') : Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, hz⟩

open scoped Classical in
theorem number_field_finite_family_condition : number_field_finiteness_condition := by
  intro G G' hL height_bound_prod h_loc_18314 g F _ _ τ p hF hp hp0 hph z hsq
  have hG := hL.1
  have hB : G (g + 4) ≤ G^[5] g := hG.apply_le_iterate_succ (hG.add_le_iterate_succ_of_le_iterate_2 4 g)
  have hgB : g + 4 ≤ G (g + 4) := (Nat.le_add_right _ 2).trans (hG.add_two_le_majorant_1 _)
  have h_lt_382 : 16 ≤ G^[5] g :=
    hG.up ((by norm_num : 16 ≤ 1000).trans (hG.thousand_le_majorant g)) (by norm_num)
  have h_le_4222 : 16 * G (g + 4) ≤ G' g := hL.le (hG.mat_101 h_lt_382 hB) (by norm_num)
  have h_loc_23712 : (g : ℝ) ≤ ((g + 4 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right g 4
  have h_loc_19237 := height_invariant_under_field_aut F τ
  have hτ : Function.Injective fun i => τ (p i) := τ.injective.comp hp
  by_cases hz : ∃ i, z = p i
  ·
    obtain ⟨i, rfl⟩ := hz
    right
    have : (g : ℝ) ≤ G' g := by exact_mod_cast (by omega : g ≤ 16 * G (g + 4)).trans h_le_4222
    exact (hph i).trans this
  push Not at hz
  have h_lt_49 : z ∉ Finset.univ.image p := by simpa [eq_comm] using hz
  have h_loc_11307 : τ z ∉ Finset.univ.image fun i => τ (p i) := by
    simpa [τ.injective.eq_iff, eq_comm] using hz
  have hcard : (Finset.univ.image p).card = 4 := by
    rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  have h_le_3059 : (Finset.univ.image fun i => τ (p i)).card = 4 := by
    rw [Finset.card_image_of_injective _ hτ, Finset.card_univ, Fintype.card_fin]
  have h_loc_17436 := height_bound_prod (g + 4) F (Finset.univ.image p) (Finset.univ.image fun i => τ (p i))
    (hF.mono (Nat.le_add_right g 4)) (Finset.univ_nonempty.image _)
    (Finset.univ_nonempty.image _) (by simpa using hp0)
    (by simpa using hp0) (by omega) (by omega)
    (by simpa using fun i => (hph i).trans h_loc_23712)
    (by simpa [h_loc_19237] using fun i => (hph i).trans h_loc_23712) z h_lt_49 (τ z) h_loc_11307
  rcases h_loc_17436 with hex | h_loc_17436
  · exact Or.inl (exceptional_mono_1 hex (by omega))
  right
  have h_le_7424 := h_loc_18314 (g + 4) F 4 p (fun i => τ (p i)) (by norm_num) (by omega) hp hτ
    (fun i => (hph i).trans h_loc_23712) (fun i => by rw [h_loc_19237]; exact (hph i).trans h_loc_23712) z (τ z) hz
    (fun i h => hz i (τ.injective h)) (fun i => by simpa only [map_sub] using hsq i)
  simp only [← map_sub, h_loc_19237] at h_le_7424
  rw [hcard, h_le_3059, h_loc_19237] at h_loc_17436
  have hdiff : ∑ i, AbcStatement_1.ht (z - p i) ≤ ∑ i : Fin 4, (ht z + g + Real.log 2) :=
    Finset.sum_le_sum fun i _ => (Corollaries_1.height_sub_le_1 z (p i)).trans (by linarith [hph i])
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hdiff
  set ε : ℝ := 1 / (((g + 4 : ℕ) : ℝ) + 1) with hε
  have h_le_8804 : ε ≤ 1 / 5 := by
    rw [hε]
    gcongr
    push_cast
    linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hh := Corollaries_1.ht_nonneg_of_number_field z
  have h_loc_7603 : ε * ht z ≤ 1 / 5 * ht z := mul_le_mul_of_nonneg_right h_le_8804 hh
  have h_loc_22355 : (g : ℝ) + 4 ≤ G (g + 4) := by exact_mod_cast hgB
  have hfin : (16 * G (g + 4) : ℝ) ≤ G' g := by exact_mod_cast h_le_4222
  have exh_100 := Real.log_two_lt_d9
  push_cast at h_loc_17436 h_le_7424 hfin
  linarith

end Corollaries_1.NumberFieldPolynomials_4
