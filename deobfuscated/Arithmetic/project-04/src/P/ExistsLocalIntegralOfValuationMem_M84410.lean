import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace NumberFieldPolynomials_1

open NumberField

namespace P

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

theorem finite_place_lt_one_iff_1 (w : FinitePlace L) (x : 𝓞 L) :
    w (algebraMap (𝓞 L) L x) < 1 ↔ x ∈ (FinitePlace.maximalIdeal w).asIdeal := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_lt_one_iff_mem L (v := FinitePlace.maximalIdeal w) x

theorem finite_place_algebra_map_integer_le_one_2 (w : FinitePlace L) (x : 𝓞 L) : w (algebraMap (𝓞 L) L x) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one L (v := FinitePlace.maximalIdeal w) x

omit [NumberField K] [NumberField L] in
theorem algebra_map_integers_map (σ : K →+* L) (z : 𝓞 K) :
    algebraMap (𝓞 L) L (RingOfIntegers.mapRingHom σ z) = σ (algebraMap (𝓞 K) K z) := rfl

theorem exists_local_integral_of_valuation_mem (σ : K →+* L) (w : FinitePlace L) (a : K) (ha : w (σ a) ≤ 1)
    (hP : (FinitePlace.maximalIdeal w).asIdeal.comap (RingOfIntegers.mapRingHom σ) ≠ ⊥) :
    ∃ x y : 𝓞 K, y ∉ (FinitePlace.maximalIdeal w).asIdeal.comap (RingOfIntegers.mapRingHom σ) ∧
      algebraMap (𝓞 K) K y * a = algebraMap (𝓞 K) K x := by
  classical
  set Q := (FinitePlace.maximalIdeal w).asIdeal with hQ
  set P := Q.comap (RingOfIntegers.mapRingHom σ) with h_loc_20177
  have : Q.IsPrime := (FinitePlace.maximalIdeal w).isPrime
  have : P.IsPrime := Ideal.comap_isPrime _ _
  have h_loc_261 : ∀ z : 𝓞 K, z ∈ P ↔ w (σ (algebraMap (𝓞 K) K z)) < 1 := fun z => by
    rw [Ideal.mem_comap, ← finite_place_lt_one_iff_1, algebra_map_integers_map]
  have h_loc_18346 : ∀ z : 𝓞 K, w (σ (algebraMap (𝓞 K) K z)) ≤ 1 := fun z => by
    rw [← algebra_map_integers_map]; exact finite_place_algebra_map_integer_le_one_2 w _
  have compatible_places_matrix_bound : ∀ z : 𝓞 K, z ∉ P → w (σ (algebraMap (𝓞 K) K z)) = 1 := fun z hz =>
    le_antisymm (h_loc_18346 z) (not_lt.mp fun h => hz ((h_loc_261 z).mpr h))
  let R := Localization.AtPrime P
  have : IsDomain R := IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors P)
  haveI : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) hP R
  obtain ⟨x0, frame_residual, hy0, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) a
  have h_ne_zero_1240 : algebraMap (𝓞 K) K frame_residual ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr (nonZeroDivisors.ne_zero hy0)
  have h_lt_750 : 0 < w (σ (algebraMap (𝓞 K) K frame_residual)) :=
    FinitePlace.pos_iff.mpr ((map_ne_zero σ).mpr h_ne_zero_1240)
  have key : ∀ (u v r : 𝓞 K) (s : P.primeCompl),
      algebraMap (𝓞 K) R u * IsLocalization.mk' R r s = algebraMap (𝓞 K) R v → u * r = v * s := by
    intro u v r s h
    rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul,
      IsLocalization.eq_iff_exists P.primeCompl] at h
    obtain ⟨t, ht⟩ := h
    have exc_101 : (t : 𝓞 K) ≠ 0 := fun h0 => t.2 (h0 ▸ P.zero_mem)
    exact mul_left_cancel₀ exc_101 ht
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (algebraMap (𝓞 K) R x0) (algebraMap (𝓞 K) R frame_residual)
  · obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl c
    have e := key _ _ _ _ hc
    have eK : algebraMap (𝓞 K) K x0 * algebraMap (𝓞 K) K r =
        algebraMap (𝓞 K) K frame_residual * algebraMap (𝓞 K) K s := by
      rw [← map_mul, ← map_mul, e]
    by_cases hr : r ∈ P
    · exfalso
      have e' := congrArg (fun z : K => w (σ z)) eK
      simp only [map_mul] at e'
      rw [compatible_places_matrix_bound s s.2, mul_one] at e'
      have hx : w (σ (algebraMap (𝓞 K) K x0)) ≤ w (σ (algebraMap (𝓞 K) K frame_residual)) := by
        rw [map_div₀, map_div₀, div_le_one h_lt_750] at ha; exact ha
      have hr' := (h_loc_261 r).mp hr
      have h0 : 0 ≤ w (σ (algebraMap (𝓞 K) K r)) := apply_nonneg w _
      have : w (σ (algebraMap (𝓞 K) K frame_residual)) < w (σ (algebraMap (𝓞 K) K frame_residual)) := by
        calc w (σ (algebraMap (𝓞 K) K frame_residual))
            = w (σ (algebraMap (𝓞 K) K x0)) * w (σ (algebraMap (𝓞 K) K r)) := e'.symm
          _ ≤ w (σ (algebraMap (𝓞 K) K frame_residual)) * w (σ (algebraMap (𝓞 K) K r)) :=
            mul_le_mul_of_nonneg_right hx h0
          _ < w (σ (algebraMap (𝓞 K) K frame_residual)) := mul_lt_of_lt_one_right h_lt_750 hr'
      exact lt_irrefl _ this
    · refine ⟨s, r, hr, ?_⟩
      rw [mul_div_assoc', div_eq_iff h_ne_zero_1240]
      linear_combination eK
  · obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl c
    have e := key _ _ _ _ hc
    have eK : algebraMap (𝓞 K) K frame_residual * algebraMap (𝓞 K) K r =
        algebraMap (𝓞 K) K x0 * algebraMap (𝓞 K) K s := by
      rw [← map_mul, ← map_mul, e]
    refine ⟨r, s, s.2, ?_⟩
    rw [mul_div_assoc', div_eq_iff h_ne_zero_1240]
    linear_combination -eK

theorem discr_eq_det_embeddings_sq (hL : Fintype.card (K →+* L) = Module.finrank ℚ K)
    (e' : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ (K →+* L)) :
    ((discr K : ℤ) : L) = (Matrix.of fun i j => e' j (integralBasis K i)).det ^ 2 := by
  classical
  let E := AlgebraicClosure L
  let ι : L →+* E := algebraMap L E
  let φ : (K →+* L) → (K →ₐ[ℚ] E) := fun σ => (ι.comp σ).toRatAlgHom
  have hφ : Function.Injective φ := by
    intro σ τ h
    ext x
    have := congrArg (fun f : K →ₐ[ℚ] E => f x) h
    exact ι.injective this
  have h_loc_7993 : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hφ, by rw [AlgHom.card ℚ K E, hL]⟩
  let e : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ (K →ₐ[ℚ] E) :=
    e'.trans (Equiv.ofBijective φ h_loc_7993)
  have h1 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ E (integralBasis K) e
  have h2 : Algebra.embeddingsMatrixReindex ℚ E (integralBasis K) e =
      ι.mapMatrix (Matrix.of fun i j => e' j (integralBasis K i)) := by
    ext i j
    simp [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, e, φ, ι]
  rw [h2, ← RingHom.map_det, ← map_pow, ← coe_discr, map_intCast] at h1
  apply ι.injective
  rw [map_intCast, h1]

end P

open P in
theorem exists_embedding_of_dvd_discr {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (hL : Fintype.card (K →+* L) = Module.finrank ℚ K)
    (p : ℕ) (h_loc_2611 : (p : ℤ) ∣ NumberField.discr K)
    (w : FinitePlace L) (hw : w (p : L) < 1) :
    ∃ σ σ' : K →+* L, σ ≠ σ' ∧ ∀ a : K, w (σ a) ≤ 1 → w (σ' a - σ a) < 1 := by
  classical
  set Q := (FinitePlace.maximalIdeal w).asIdeal with hQ
  have : Q.IsPrime := (FinitePlace.maximalIdeal w).isPrime
  let κ := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  have hcard : Fintype.card κ = Fintype.card (K →+* L) := by
    rw [hL, Module.finrank_eq_card_basis (integralBasis K)]
  let e' : κ ≃ (K →+* L) := Fintype.equivOfCardEq hcard
  let A : Matrix κ κ (𝓞 L) :=
    Matrix.of fun i j => RingOfIntegers.mapRingHom (e' j) (RingOfIntegers.basis K i)
  have hA : (algebraMap (𝓞 L) L).mapMatrix A = Matrix.of fun i j => e' j (integralBasis K i) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, A, integralBasis_apply]
    exact algebra_map_integers_map _ _
  have hdisc := discr_eq_det_embeddings_sq hL e'
  rw [← hA, ← RingHom.map_det] at hdisc
  obtain ⟨m, hm⟩ := h_loc_2611
  have dif_105 : A.det ∈ Q := by
    rw [← finite_place_lt_one_iff_1]
    have h1 : w (algebraMap (𝓞 L) L A.det) ^ 2 = w (p : L) * w (m : L) := by
      rw [← map_pow, ← hdisc, hm]
      push_cast
      rw [map_mul]
    have h2 : w (m : L) ≤ 1 := by
      have := finite_place_algebra_map_integer_le_one_2 w (m : 𝓞 L)
      simpa using this
    have h3 : 0 ≤ w (p : L) := apply_nonneg w _
    by_contra has_independent_restrictions
    push Not at has_independent_restrictions
    nlinarith [mul_le_mul_of_nonneg_left h2 h3, has_independent_restrictions, hw]
  let k := 𝓞 L ⧸ Q
  let ρ : 𝓞 L →+* k := Ideal.Quotient.mk Q
  let B : Matrix κ κ k := ρ.mapMatrix A
  have hB : B.det = 0 := by
    rw [← RingHom.map_det]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr dif_105
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hB
  let τ : (K →+* L) → (𝓞 K →* k) := fun σ => (ρ.comp (RingOfIntegers.mapRingHom σ)).toMonoidHom
  have hτ : ∀ σ z, τ σ z = ρ (RingOfIntegers.mapRingHom σ z) := fun _ _ => rfl
  have h_inj_87 : ¬ Function.Injective (fun j : κ => τ (e' j)) := by
    intro hinj
    have li := (linearIndependent_monoidHom (𝓞 K) k).comp _ hinj
    rw [Fintype.linearIndependent_iff] at li
    apply hc0
    funext j
    refine li c ?_ j
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.zero_apply, hτ]
    rw [← (RingOfIntegers.basis K).sum_repr x]
    simp only [map_sum, map_zsmul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := congrFun hc i
    simp only [Matrix.mulVec, dotProduct, B, A, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Pi.zero_apply] at hi
    simp only [zsmul_eq_mul]
    calc _ = (((RingOfIntegers.basis K).repr x i : ℤ) : k) *
          ∑ j, ρ (RingOfIntegers.mapRingHom (e' j) (RingOfIntegers.basis K i)) * c j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hi, mul_zero]
  rw [Function.not_injective_iff] at h_inj_87
  obtain ⟨i, j, hij, eva_108⟩ := h_inj_87
  set σ := e' i with h_arg_14565
  set σ' := e' j with h_arg_10125
  have hσ : σ ≠ σ' := e'.injective.ne eva_108
  have h_loc_10005 : ∀ z : 𝓞 K,
      ρ (RingOfIntegers.mapRingHom σ z) = ρ (RingOfIntegers.mapRingHom σ' z) :=
    fun z => DFunLike.congr_fun hij z
  refine ⟨σ, σ', hσ, fun a ha => ?_⟩
  have hpP : (p : 𝓞 K) ∈ Q.comap (RingOfIntegers.mapRingHom σ) := by
    rw [Ideal.mem_comap, ← finite_place_lt_one_iff_1]
    simpa using hw
  have hP : Q.comap (RingOfIntegers.mapRingHom σ) ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hpP
    have hp0 : p ≠ 0 := by
      rintro rfl
      exact discr_ne_zero K (by simpa using hm)
    exact hp0 (by exact_mod_cast hpP)
  obtain ⟨x, y, h_loc_22316, hxy⟩ := exists_local_integral_of_valuation_mem σ w a ha hP
  have hy1 : w (σ (algebraMap (𝓞 K) K y)) = 1 := by
    rw [← algebra_map_integers_map]
    refine le_antisymm (finite_place_algebra_map_integer_le_one_2 w _) (not_lt.mp fun h => h_loc_22316 ?_)
    rw [Ideal.mem_comap, ← finite_place_lt_one_iff_1]
    exact h
  have h_loc_9324 : w (σ' (algebraMap (𝓞 K) K y)) = 1 := by
    rw [← algebra_map_integers_map]
    refine le_antisymm (finite_place_algebra_map_integer_le_one_2 w _) (not_lt.mp fun h => h_loc_22316 ?_)
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
    change ρ _ = 0
    rw [h_loc_10005, Ideal.Quotient.eq_zero_iff_mem, ← finite_place_lt_one_iff_1]
    exact h
  set N := RingOfIntegers.mapRingHom σ' x * RingOfIntegers.mapRingHom σ y -
    RingOfIntegers.mapRingHom σ x * RingOfIntegers.mapRingHom σ' y with hN
  have h_loc_1709 : N ∈ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change ρ N = 0
    rw [hN, map_sub, map_mul, map_mul, ← h_loc_10005 x, ← h_loc_10005 y, sub_self]
  have h_le_1960 := (finite_place_lt_one_iff_1 w N).mpr h_loc_1709
  have h_loc_4797 : algebraMap (𝓞 L) L N = σ' (algebraMap (𝓞 K) K x) * σ (algebraMap (𝓞 K) K y) -
      σ (algebraMap (𝓞 K) K x) * σ' (algebraMap (𝓞 K) K y) := by
    rw [hN, map_sub, map_mul, map_mul, algebra_map_integers_map, algebra_map_integers_map, algebra_map_integers_map, algebra_map_integers_map]
  have h1 : σ' (algebraMap (𝓞 K) K y) * σ' a = σ' (algebraMap (𝓞 K) K x) := by
    rw [← map_mul, hxy]
  have h2 : σ (algebraMap (𝓞 K) K y) * σ a = σ (algebraMap (𝓞 K) K x) := by
    rw [← map_mul, hxy]
  have h3 : (σ' a - σ a) * (σ' (algebraMap (𝓞 K) K y) * σ (algebraMap (𝓞 K) K y)) =
      algebraMap (𝓞 L) L N := by
    rw [h_loc_4797]
    linear_combination σ (algebraMap (𝓞 K) K y) * h1 - σ' (algebraMap (𝓞 K) K y) * h2
  have h4 := congrArg w h3
  rw [map_mul, map_mul, hy1, h_loc_9324, mul_one, mul_one] at h4
  rw [h4]
  exact h_le_1960

end NumberFieldPolynomials_1
