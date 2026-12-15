module
public import P.IdealClassCondition_M74317

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Dual.valuation_realizes_local_ring.ideal_class_condition_7

open NumberField IsDedekindDomain
open scoped NNReal

variable {L K L' K' : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field L'] [NumberField L']
  [Field K'] [Algebra L' K'] [Algebra K K'] [Algebra L L']

theorem valuation_bound_on_adjoin {w' : HeightOneSpectrum (𝓞 L')} {O : Subalgebra (𝓞 L) K}
    {v : Valuation K' ℝ≥0} (hO : ∀ x : K, v (algebraMap K K' x) ≤ 1 ↔ x ∈ O)
    (hL : ∀ c : L', v (algebraMap L' K' c) ≤ 1 ↔ w'.valuation L' c ≤ 1) {a : K'}
    (ha : a ∈ Algebra.adjoin (𝓞 L') (algebraMap K K' '' O)) : v a ≤ 1 := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact (hO y).2 hy
  | algebraMap r => exact (hL r).2 (w'.valuation_le_one (K := L') r)
  | add x y _ _ hx hy => exact v.map_add_le hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_le_one' hx hy

theorem valuation_map_lt_one {w' : HeightOneSpectrum (𝓞 L')} {v : Valuation K' ℝ≥0}
    (hL : ∀ c : L', v (algebraMap L' K' c) ≤ 1 ↔ w'.valuation L' c ≤ 1) {c : L'}
    (hc : w'.valuation L' c < 1) : v (algebraMap L' K' c) < 1 := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  have h1 : 1 < w'.valuation L' c⁻¹ :=
    ((w'.valuation L').one_lt_val_iff (inv_ne_zero hc0)).2 (by rwa [inv_inv])
  have h2 : 1 < v (algebraMap L' K' c⁻¹) := lt_of_not_ge fun h => (not_le.2 h1) ((hL _).1 h)
  have h3 := (v.one_lt_val_iff ((map_ne_zero _).2 (inv_ne_zero hc0))).1 h2
  simpa [map_inv₀] using h3

theorem exists_prime_valuation_center {v : Valuation K' ℝ≥0} (A : Subalgebra (𝓞 L') K') (hA : ∀ a ∈ A, v a ≤ 1) :
    ∃ P : Ideal A, P.IsPrime ∧ ∀ a : A, a ∈ P ↔ v (a : K') < 1 := by
  refine ⟨{ carrier := {a | v (a : K') < 1}, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }, ⟨?_, ?_⟩,
    fun a => Iff.rfl⟩
  · intro a b ha hb
    exact lt_of_le_of_lt (v.map_add _ _) (max_lt ha hb)
  · show v ((0 : A) : K') < 1
    simp
  · intro c a ha
    show v ((c * a : A) : K') < 1
    rw [Subalgebra.coe_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (hA _ c.2)) ha
  · rw [Ideal.ne_top_iff_one]
    show ¬ v ((1 : A) : K') < 1
    simp
  · intro a b hab
    by_contra hc
    push_neg at hc
    have h : v ((a * b : A) : K') < 1 := hab
    rw [Subalgebra.coe_mul, map_mul] at h
    exact absurd h (not_lt.2 (one_le_mul_of_one_le_of_one_le (not_lt.1 hc.1) (not_lt.1 hc.2)))

theorem exists_adjoin_denominator {O : Subalgebra (𝓞 L) K} (com_102 : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O)
    (hgen : Subfield.closure (Set.range (algebraMap L' K') ∪ Set.range (algebraMap K K')) = ⊤) (x : K') :
    ∃ y ∈ Algebra.adjoin (𝓞 L') (algebraMap K K' '' O), ∃ t ∈ Algebra.adjoin (𝓞 L') (algebraMap K K' '' O),
      t ≠ 0 ∧ x * t = y := by
  set A := Algebra.adjoin (𝓞 L') (algebraMap K K' '' O)
  have nonvanishing_on_closed_ball_of_frequently : Subfield.closure (Set.range (algebraMap L' K') ∪ Set.range (algebraMap K K')) ≤
      Subfield.closure (A : Set K') := by
    rw [Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨z, rfl⟩)
    · obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L') c
      rw [map_div₀]
      exact Subfield.div_mem _ (Subfield.subset_closure (A.algebraMap_mem a))
        (Subfield.subset_closure (A.algebraMap_mem b))
    · rcases com_102 z with hz | hz
      · exact Subfield.subset_closure (Algebra.subset_adjoin ⟨z, hz, rfl⟩)
      · have h := Subfield.inv_mem _ (Subfield.subset_closure (s := (A : Set K'))
          (Algebra.subset_adjoin ⟨z⁻¹, hz, rfl⟩))
        rwa [map_inv₀, inv_inv] at h
  have hx : x ∈ Subfield.closure (A : Set K') := nonvanishing_on_closed_ball_of_frequently (by rw [hgen]; exact Subfield.mem_top x)
  obtain ⟨y, hy, t, ht, rfl⟩ := Subfield.mem_closure_iff.1 hx
  have hsub : Subring.closure (A : Set K') ≤ A.toSubring := Subring.closure_le.2 fun a ha => ha
  by_cases exc_101 : t = 0
  · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by simp [exc_101]⟩
  · exact ⟨y, hsub hy, t, hsub ht, exc_101, div_mul_cancel₀ y exc_101⟩

theorem integral_over_int_imp_integral_over_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {y : S}
    (h : IsIntegral ℤ y) : f.IsIntegralElem y := by
  obtain ⟨p, projection_intertwines_matrix, hp⟩ := h
  refine ⟨p.map (Int.castRingHom R), projection_intertwines_matrix.map _, ?_⟩
  rw [Polynomial.eval₂_map, RingHom.ext_int (f.comp (Int.castRingHom R)) (algebraMap ℤ S)]
  exact hp

theorem valuation_extension_of_commuting_square {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')} {O : Subalgebra (𝓞 L) K}
    {v : Valuation K' ℝ≥0} (h_loc_24491 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1)
    (hsq : (algebraMap K K').comp (algebraMap L K) = (algebraMap L' K').comp (algebraMap L L'))
    (h_loc_11385 : IsAbovePlace_1 w w') (hO : ∀ x : K, v (algebraMap K K' x) ≤ 1 ↔ x ∈ O)
    (P : Ideal (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O)))
    (hP : ∀ a, a ∈ P ↔ v (a : K') < 1) (P' : Ideal (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O)))
    [hP' : P'.IsPrime] (hw : w'.asIdeal.map (algebraMap (𝓞 L') (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O))) ≤ P')
    (hle : P' ≤ P) : P ≤ P' := by
  let f : O →+* Algebra.adjoin (𝓞 L') (algebraMap K K' '' O) := ((algebraMap K K').comp (algebraMap O K)).codRestrict (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O))
    fun x => Algebra.subset_adjoin ⟨x, x.2, rfl⟩
  have hf : f.IsIntegral := by
    letI : Algebra O (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O)) := f.toAlgebra
    rintro ⟨a, ha⟩
    show IsIntegral O (⟨a, ha⟩ : Algebra.adjoin (𝓞 L') (algebraMap K K' '' O))
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      exact (f.isIntegralElem_map (x := ⟨y, hy⟩) : _)
    | algebraMap r =>
      exact integral_over_int_imp_integral_over_map f
        ((RingOfIntegers.isIntegral r).map (algebraMap (𝓞 L') (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O))).toIntAlgHom)
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => exact hx.mul hy
  obtain ⟨c, h_loc_8932, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  have h_mem_1318 : algebraMap L K (c : L) ∈ O := (h_loc_24491 _).2 (w.valuation_le_one (K := L) c)
  have h_mem_1898 : f ⟨_, h_mem_1318⟩ ∈ P' := by
    have h_loc_1331 : algebraMap (𝓞 L) (𝓞 L') c ∈ w'.asIdeal := by
      rw [← w'.valuation_lt_one_iff_mem (K := L')]
      exact (h_loc_11385 (c : L)).2 ((w.valuation_lt_one_iff_mem (K := L) c).2 h_loc_8932)
    have h := hw (Ideal.mem_map_of_mem (algebraMap (𝓞 L') (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O))) h_loc_1331)
    convert h using 1
    apply Subtype.ext
    exact RingHom.congr_fun hsq (c : L)
  have hvc : 0 < v (algebraMap K K' (algebraMap L K (c : L))) := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff, map_ne_zero, map_ne_zero]
    exact fun h => hc0 (RingOfIntegers.coe_eq_zero_iff.1 h)
  have h_loc_18716 : ∀ x : O, v (algebraMap K K' x) < 1 → f x ∈ P' := by
    intro x hx
    obtain ⟨k, hk⟩ := NNReal.exists_pow_lt_of_lt_one hvc hx
    have hz : (x : K) ^ k / algebraMap L K (c : L) ∈ O := by
      rw [← hO, map_div₀, map_pow, map_div₀, map_pow]
      exact div_le_one_of_le₀ hk.le (by positivity)
    have h_le_8713 : algebraMap L K (c : L) ≠ 0 := by
      rw [map_ne_zero]
      exact fun h => hc0 (RingOfIntegers.coe_eq_zero_iff.1 h)
    have hxk : x ^ k = ⟨_, h_mem_1318⟩ * ⟨_, hz⟩ := Subtype.ext (by
      simp only [SubmonoidClass.coe_pow, Subalgebra.coe_mul]
      rw [mul_div_cancel₀ _ h_le_8713])
    refine hP'.mem_of_pow_mem k ?_
    rw [← map_pow, hxk, map_mul]
    exact P'.mul_mem_right _ h_mem_1898
  have hmax : (P'.comap f).IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => hP'.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h1)), fun J x _ hx hxJ => ?_⟩
    have hv1 : v (algebraMap K K' x) = 1 :=
      le_antisymm ((hO x).2 x.2) (not_lt.1 fun hlt => hx (h_loc_18716 x hlt))
    have hx0 : (x : K) ≠ 0 := fun h => by rw [h, map_zero, map_zero] at hv1; exact zero_ne_one hv1
    have hinv : (x : K)⁻¹ ∈ O := (hO _).1 (by rw [map_inv₀, map_inv₀, hv1, inv_one])
    have bounded_field_representation_one : (⟨(x : K)⁻¹, hinv⟩ : O) * x = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
    rw [← bounded_field_representation_one]
    exact J.mul_mem_left _ hxJ
  have h_loc_1119 := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap f hf P' hmax
  have h_ne_181 : P ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one, hP]
    simp
  rw [h_loc_1119.eq_of_le h_ne_181 hle]

end w_arith.AbelianHeights_1.Dual.valuation_realizes_local_ring.ideal_class_condition_7
