module
public import P.AffinePointParameter_M57350

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Module WeierstrassCurve Matrix
open scoped MatrixGroups

private def pair_determinant_1 {R : Type} [CommRing R] (x y : Fin 2 → R) : R := x 0 * y 1 - x 1 * y 0

private lemma pair_determinant_scaled_action {R : Type} [CommRing R] (t : R) (G : Matrix (Fin 2) (Fin 2) R)
    (x y : Fin 2 → R) :
    pair_determinant_1 (![x 0, t * x 1] ᵥ* G) (![y 0, t * y 1] ᵥ* G) = G.det * t * pair_determinant_1 x y := by
  simp [pair_determinant_1, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

private lemma pair_det_add_left {R : Type} [CommRing R] (x y z : Fin 2 → R) :
    pair_determinant_1 (x + y) z = pair_determinant_1 x z + pair_determinant_1 y z := by
  simp [pair_determinant_1]
  ring

private lemma pair_det_add_right {R : Type} [CommRing R] (x y z : Fin 2 → R) :
    pair_determinant_1 x (y + z) = pair_determinant_1 x y + pair_determinant_1 x z := by
  simp [pair_determinant_1]
  ring

private lemma pair_det_smul_left {R : Type} [CommRing R] (r : R) (x y : Fin 2 → R) :
    pair_determinant_1 (r • x) y = r * pair_determinant_1 x y := by
  simp [pair_determinant_1]
  ring

private lemma pair_det_smul_right {R : Type} [CommRing R] (r : R) (x y : Fin 2 → R) :
    pair_determinant_1 x (r • y) = r * pair_determinant_1 x y := by
  simp [pair_determinant_1]
  ring

private lemma pair_det_self {R : Type} [CommRing R] (x : Fin 2 → R) : pair_determinant_1 x x = 0 := by
  simp [pair_determinant_1]
  ring

private lemma exists_pair_det_ne_zero {p : ℕ} [Fact p.Prime] (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    ∃ b : Fin 2 → ZMod p, pair_determinant_1 u b ≠ 0 := by
  by_cases h1 : u 1 = 0
  · have h0 : u 0 ≠ 0 := by
      intro h0
      apply hu
      funext i
      fin_cases i <;> simp [h0, h1]
    exact ⟨![0, 1], by simpa [pair_determinant_1] using h0⟩
  · exact ⟨![1, 0], by simpa [pair_determinant_1] using h1⟩

private lemma pair_det_map {p : ℕ} [Fact p.Prime] (L : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (hL : ∀ x, ∃ r : ZMod p, L x = r • x) (a : Fin 2 → ZMod p) (c : ZMod p) (ha : L a = c • a)
    (b : Fin 2 → ZMod p) (hb : pair_determinant_1 a b ≠ 0) :
    pair_determinant_1 (L a) (L b) = c ^ 2 * pair_determinant_1 a b := by
  obtain ⟨l, hl⟩ := hL b
  obtain ⟨m, hm⟩ := hL (a + b)
  have hsum : c • a + l • b = m • a + m • b := by rw [← ha, ← hl, ← map_add, hm, smul_add]
  have h1 := congrArg (fun x => pair_determinant_1 x b) hsum
  have h2 := congrArg (fun x => pair_determinant_1 a x) hsum
  simp only [pair_det_add_left, pair_det_add_right, pair_det_smul_left, pair_det_smul_right,
    pair_det_self] at h1 h2
  have commute_adjoin_of_commute_pow : c = m := mul_right_cancel₀ hb (by linear_combination h1)
  have hlm : l = m := mul_right_cancel₀ hb (by linear_combination h2)
  rw [ha, hl, pair_det_smul_left, pair_det_smul_right, hlm, ← commute_adjoin_of_commute_pow]
  ring

private lemma exists_torsion_bound_parameters (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ n s k, torsion_bound_condition_1 p n s k := by
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h_loc_24669 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have h_loc_9582 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  obtain ⟨s, k, hsk⟩ : ∃ s k : ℕ, p % 3 = 2 ∧ s = 1 ∧ k = 2 ∨ p % 3 = 1 ∧ s = 17 ∧ k = 10 := by
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h
    · exact ⟨17, 10, Or.inr ⟨h, rfl, rfl⟩⟩
    · exact ⟨1, 2, Or.inl ⟨h, rfl, rfl⟩⟩
  unfold torsion_bound_condition_1
  rcases h_loc_9582 with h | h | h | h
  · exact ⟨7, s, k, by simp, by omega, hsk⟩
  · exact ⟨13, s, k, by simp, by omega, hsk⟩
  · exact ⟨19, s, k, by simp, by omega, hsk⟩
  · exact ⟨1, s, k, by simp, by omega, hsk⟩

private lemma primitive_root_of_character_image {F : Type} [Field F] (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure F →+* ℂ) (ζ : AlgebraicClosure F)
    (hζ : ι ζ = ZMod.stdAddChar (1 : ZMod p)) : IsPrimitiveRoot ζ p := by
  refine IsPrimitiveRoot.of_map_of_injective (f := ι) ?_ ι.injective
  rw [hζ]
  have ten_101 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p)) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine ⟨?_, fun l hl => ?_⟩
  · rw [ten_101, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [ten_101, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma nonempty_closure_complex_embedding (F : Type) [Field F] [NumberField F] :
    Nonempty (AlgebraicClosure F →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  exact ⟨(IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure F) (M := ℂ)).toRingHom⟩

private lemma prime_smul_residue_vector_1 {p : ℕ} (z : Fin 2 → ZMod p) : p • z = 0 := by
  funext i
  simp [nsmul_eq_mul]

private lemma zsmul_eq_map_residue_smul {p : ℕ} {M : Type} [AddCommGroup M]
    (φ : (Fin 2 → ZMod p) →+ M) (n : ℤ) (z : Fin 2 → ZMod p) :
    n • φ z = φ ((n : ZMod p) • z) := by
  rw [← map_zsmul, Int.cast_smul_eq_zsmul]

theorem dedekind_curve_criterion : dedekind_curve_hypothesis := by
  classical
  intro h_arg_4567 hTS h_le_3977 h_le_5382 h_arg_6658 F _ _ W p K w v D T hΔ hp h_le_7115 hK hwp h_ne_zero_828 h_loc_14291 hT h_mem_929
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, s₀, k, hType⟩ := exists_torsion_bound_parameters p hp (by omega)
  obtain ⟨κ, hκ⟩ := hTS n hType.1
  obtain ⟨ρ, hρ⟩ := h_le_3977 p (by omega)
  obtain ⟨ι⟩ := nonempty_closure_complex_embedding F
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hinj := (ι.comp (algebraMap F (AlgebraicClosure F))).injective
    have h1728 : (1728 : F) * W.Δ = 0 := by
      apply hinj
      simp only [RingHom.comp_apply, map_zero]
      rw [W.c_relation, map_sub, map_sub, map_pow, map_pow, map_pow, map_pow, h, sub_self]
    exact hΔ ((mul_eq_zero.1 h1728).resolve_left (by norm_num))
  obtain ⟨τ, μ, -, orbit_height, -⟩ := h_le_5382 _ _ hc
  obtain ⟨e, f, ζ, he, -, hζ, hact⟩ := h_arg_4567 F W p n s₀ k κ ρ ι τ μ hΔ h_le_7115 hType hκ hρ orbit_height
  have hprim : IsPrimitiveRoot ζ p := primitive_root_of_character_image p ι ζ hζ
  have h_loc_13670 : ∀ x, p • e x = 0 := fun x => by rw [← map_nsmul, prime_smul_residue_vector_1, map_zero]
  obtain ⟨image_mem_target, h_loc_10277⟩ := he.2 T (by rw [← hT]; exact addOrderOf_nsmul_eq_zero T)
  have h_ne_zero_1285 : image_mem_target ≠ 0 := by
    rintro rfl
    rw [map_zero] at h_loc_10277
    have h1 : addOrderOf T = 1 := by rw [← h_loc_10277, addOrderOf_zero]
    rw [hT] at h1
    exact hp.one_lt.ne' h1
  obtain ⟨b, hb⟩ := exists_pair_det_ne_zero image_mem_target h_ne_zero_1285
  have hsub : {y | ∃ σ, absolute_value_preserving K v σ ∧ σ ζ = y} ⊆
      (((Polynomial.nthRootsFinset 6 (1 : ZMod p)).image fun t : ZMod p => ζ ^ t.val :
        Finset (AlgebraicClosure F)) : Set (AlgebraicClosure F)) := by
    rintro y ⟨σ, hσ, rfl⟩
    obtain ⟨c, h_loc_6340, h_le_3098⟩ := h_mem_929 σ hσ
    obtain ⟨t, g, h_loc_11317, h_loc_19962, -⟩ := hact σ
    let L : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
      { toFun := fun x => ![x 0, t * x 1] ᵥ* g.1
        map_zero' := by
          simp only [Pi.zero_apply, mul_zero]
          rw [show (![0, 0] : Fin 2 → ZMod p) = 0 by funext i; fin_cases i <;> rfl]
          exact Matrix.zero_vecMul _
        map_add' := fun x y => by
          rw [← Matrix.add_vecMul]
          congr 1
          funext i
          fin_cases i <;> simp [mul_add] }
    have h_loc_16413 : ∀ x, galois_action_on_points W σ (e x) = e (L x) := h_loc_19962
    have hL : ∀ x, ∃ r : ZMod p, L x = r • x := by
      intro x
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (h_loc_14291 σ hσ.1 (e x) (h_loc_13670 x))
      refine ⟨(m : ZMod p), he.1 ?_⟩
      rw [← h_loc_16413, ← hm, zsmul_eq_map_residue_smul]
    have h_le_3234 : L image_mem_target = (c : ZMod p) • image_mem_target := by
      apply he.1
      rw [← h_loc_16413, h_loc_10277, h_loc_6340, ← h_loc_10277, zsmul_eq_map_residue_smul]
    have dif_105 := pair_determinant_scaled_action t g.1 image_mem_target b
    rw [Matrix.SpecialLinearGroup.det_coe, one_mul] at dif_105
    have hdet' : pair_determinant_1 (L image_mem_target) (L b) = t * pair_determinant_1 image_mem_target b := dif_105
    rw [pair_det_map L hL image_mem_target (c : ZMod p) h_le_3234 b hb] at hdet'
    have ht : t = (c : ZMod p) ^ 2 := (mul_right_cancel₀ hb hdet').symm
    rw [Finset.coe_image]
    refine ⟨t, ?_, h_loc_11317.symm⟩
    rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (by norm_num), ht, ← pow_mul]
    exact h_le_3098
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have abv_100 : (Polynomial.nthRootsFinset 6 (1 : ZMod p)).card ≤ 6 :=
    by
      unfold Polynomial.nthRootsFinset
      convert (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 6 (1 : ZMod p))
  have h2 := h1.trans (Finset.card_image_le.trans abv_100)
  have h3 := h_arg_6658 F K w v D p ζ hp hK hwp h_ne_zero_828 hprim
  calc p - 1 ≤ finrank F K * finrank ℚ F * {y | ∃ σ, absolute_value_preserving K v σ ∧ σ ζ = y}.ncard := h3
    _ ≤ finrank F K * finrank ℚ F * 6 := Nat.mul_le_mul_left _ h2
    _ = 6 * finrank F K * finrank ℚ F := by ring

end Corollaries_1
