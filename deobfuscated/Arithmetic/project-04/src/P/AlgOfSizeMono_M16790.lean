import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ScaledAevalMemAdjoin_M65572
import P.ValuationCriterionOfAdjoin_M91745
import P.AlgebraicIndependentUpdateInv_M86228
import P.InvariantSiegelFamily_M53115

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone

open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition

namespace valuation_field_condition_holds_1

variable {K : Type} [Field K] [CharZero K]

def rat_equiv_bot : ℚ ≃+* (⊥ : IntermediateField ℚ K) :=
  (IntermediateField.botEquiv ℚ K).symm.toRingEquiv

theorem aeval_map_rat_equiv_bot {σ : Type} (T : σ → K) (c : MvPolynomial σ ℚ) :
    aeval T (MvPolynomial.mapEquiv σ (rat_equiv_bot (K := K)) c) = aeval T c := by
  rw [MvPolynomial.mapEquiv_apply]
  change eval₂ (algebraMap _ K) T (map _ c) = eval₂ (algebraMap ℚ K) T c
  rw [eval₂_map]
  congr 1

theorem exists_rational_polynomial_preimage {σ : Type} (c : MvPolynomial σ (⊥ : IntermediateField ℚ K)) :
    ∃ c' : MvPolynomial σ ℚ, MvPolynomial.mapEquiv σ (rat_equiv_bot (K := K)) c' = c :=
  ⟨_, RingEquiv.apply_symm_apply _ c⟩

theorem mem_rat_adjoin_of_mem_bot_adjoin {S : Set K} {x : K}
    (hx : x ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) S) : x ∈ Algebra.adjoin ℚ S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 r.2
    have h : algebraMap (⊥ : IntermediateField ℚ K) K r = algebraMap ℚ K a := ha.symm
    rw [h]
    exact Subalgebra.algebraMap_mem _ a
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem mem_adjoin_bot_of_mem_adjoin_rat {S : Set K} {x : K} (hx : x ∈ Algebra.adjoin ℚ S) :
    x ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply ℚ (⊥ : IntermediateField ℚ K) K]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem aeval_mem_of_integral_coeffs {n : ℕ} (T : Fin n → K)
    (c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K)) :
    aeval T c ∈ Algebra.adjoin ℚ (Set.range T) := by
  apply mem_rat_adjoin_of_mem_bot_adjoin
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨c, rfl⟩

theorem is_integral_of_mem_subalgebra_3 {R : Type} [CommRing R] [Algebra R K] (A : Subalgebra R K) {x : K}
    (hx : x ∈ A) : IsIntegral A x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : A))

def exists_adjoin_lift {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K] [Algebra R₂ K]
    (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) : A₁ →+* A₂ where
  toFun a := ⟨a, h a a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem is_integral_of_subalgebra_inclusion_1 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K] [Algebra R₂ K]
    (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) {x : K}
    (hx : IsIntegral A₁ x) : IsIntegral A₂ x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (exists_adjoin_lift A₁ A₂ h), hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem is_algebraic_of_subset {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K]
    [Algebra R₂ K] (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) {x : K}
    (hx : IsAlgebraic A₁ x) : IsAlgebraic A₂ x := by
  obtain ⟨p, hp0, hpx⟩ := hx
  have hf : Function.Injective (exists_adjoin_lift A₁ A₂ h) := fun a b hab => by
    have h' := congrArg Subtype.val hab
    exact Subtype.ext h'
  refine ⟨p.map (exists_adjoin_lift A₁ A₂ h), (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hpx
  exact hpx

theorem transcendence_basis_over_bot {n : ℕ} {T : Fin n → K} (hT : IsTranscendenceBasis ℚ T) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T := by
  obtain ⟨hind, halg⟩ := isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.1 hT
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨?_, ?_⟩
  · refine algebraicIndependent_iff.2 fun p hp => ?_
    obtain ⟨c, rfl⟩ := exists_rational_polynomial_preimage p
    rw [aeval_map_rat_equiv_bot] at hp
    rw [algebraicIndependent_iff.1 hind c hp, map_zero]
  · exact ⟨fun x => is_algebraic_of_subset _ _ (fun y hy => mem_adjoin_bot_of_mem_adjoin_rat hy)
      (halg.isAlgebraic x)⟩

theorem top_fg_over_bot_of_adjoin_eq_top {ι : Type} [Fintype ι] (y : ι → K)
    (hy : IntermediateField.adjoin ℚ (Set.range y) = ⊤) :
    (⊤ : IntermediateField (⊥ : IntermediateField ℚ K) K).FG := by
  classical
  refine ⟨Finset.univ.image y, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top,
    eq_top_iff, ← hy]
  exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_right

theorem abs_val_eq_one_of_valuation_eq_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {x : K}
    (h1 : v x ≤ 1) (h2 : v x⁻¹ ≤ 1) (hx : x ≠ 0) : v x = 1 := by
  refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
  have h : v (x * x⁻¹) < 1 := by
    rw [map_mul]
    calc v x * v x⁻¹ ≤ v x * 1 := mul_le_mul_right h2 _
      _ < 1 := by rwa [mul_one]
  rw [mul_inv_cancel₀ hx, map_one] at h
  exact lt_irrefl _ h

theorem two_sided_phase_product_identity {n : ℕ} (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun i _ => h _ _) _

theorem clear {n : ℕ} (T : Fin n → K) (q : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K))
    (hq : Prime q) (R : Subalgebra ℚ K)
    (hR : ∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K),
      ¬ q ∣ b ∧ x * aeval T b = aeval T a)
    (x : K) (hx : IsIntegral R x) :
    ∃ c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K), ¬ q ∣ c ∧
      IsIntegral (Algebra.adjoin ℚ (Set.range T)) (aeval T c * x) := by
  classical
  obtain ⟨p, hp, hpx⟩ := hx
  choose A has_normalized_inverse_data h_le_2249 hAB using fun k => (hR (p.coeff k : K)).1 (p.coeff k).2
  obtain ⟨N, hN⟩ : ∃ N, p.natDegree = N := ⟨_, rfl⟩
  refine ⟨∏ k ∈ Finset.range (N + 1), has_normalized_inverse_data k, ?_, ?_⟩
  · rw [hq.dvd_finsetProd_iff]
    rintro ⟨k, -, hk⟩
    exact h_le_2249 k hk
  set c := ∏ k ∈ Finset.range (N + 1), has_normalized_inverse_data k with h_arg_12545
  have hcR : aeval T c ∈ R := (hR _).2 ⟨c, 1, hq.not_dvd_one, by simp⟩
  set s : R := ⟨aeval T c, hcR⟩
  have scaled_root_bound := Polynomial.scaleRoots_eval₂_eq_zero (algebraMap R K) (s := s) hpx
  have h_monic_17 : ((p.scaleRoots s).map (algebraMap R K)).Monic :=
    ((Polynomial.monic_scaleRoots_iff s).2 hp).map _
  have hlift : (p.scaleRoots s).map (algebraMap R K) ∈
      Polynomial.lifts (algebraMap (Algebra.adjoin ℚ (Set.range T)) K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [Polynomial.coeff_map, Polynomial.coeff_scaleRoots, map_mul, map_pow, hN]
    suffices h : (p.coeff k : K) * aeval T c ^ (N - k) ∈ Algebra.adjoin ℚ (Set.range T) from
      ⟨⟨_, h⟩, rfl⟩
    rcases lt_trichotomy k N with hk | hk | hk
    · have hsplit : (p.coeff k : K) * aeval T c =
          aeval T (A k * ∏ j ∈ (Finset.range (N + 1)).erase k, has_normalized_inverse_data j) := by
        have hc : c = has_normalized_inverse_data k * ∏ j ∈ (Finset.range (N + 1)).erase k, has_normalized_inverse_data j :=
          (Finset.mul_prod_erase _ _ (Finset.mem_range.2 (by omega))).symm
        rw [hc, map_mul, ← mul_assoc, hAB k, map_mul]
      obtain ⟨e, he⟩ : ∃ e, N - k = e + 1 := ⟨N - k - 1, by omega⟩
      rw [he, pow_succ', ← mul_assoc, hsplit]
      exact mul_mem (aeval_mem_of_integral_coeffs T _) (pow_mem (aeval_mem_of_integral_coeffs T c) e)
    · rw [hk, Nat.sub_self, pow_zero, mul_one, ← hN, hp.coeff_natDegree]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  obtain ⟨Q, hQ, -, h_monic_31⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift h_monic_17
  refine ⟨Q, h_monic_31, ?_⟩
  rw [← Polynomial.eval_map, hQ, Polynomial.eval_map]
  exact scaled_root_bound


theorem top_fg_of_adjoin_eq_top (h : (⊤ : IntermediateField ℚ K).FG) :
    (⊤ : IntermediateField (⊥ : IntermediateField ℚ K) K).FG := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S, ?_⟩
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top,
    eq_top_iff, ← hS]
  exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_right

theorem map_mv_polynomial_aeval {L R σ : Type} [Field L] [CommRing R] [Algebra R K] [Algebra R L]
    [Subsingleton (R →+* L)] (ι : K →+* L) (τ : σ → K) (H : MvPolynomial σ R) :
    ι (aeval τ H) = aeval (ι ∘ τ) H := by
  rw [MvPolynomial.map_aeval, MvPolynomial.aeval_eq_eval₂Hom]
  exact MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) rfl rfl

theorem integral_of_map_integral_1 {L : Type} [Field L] [CharZero L] {n : ℕ} (ι : K →+* L)
    (τ : Fin n → K) (x : K) (hx : IsIntegral (ring (ι ∘ τ)) (ι x)) :
    IsIntegral (ring τ) x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let f : ring τ →+* L := ι.comp (algebraMap (ring τ) K)
  have hlift : p.map (algebraMap (ring (ι ∘ τ)) L) ∈ Polynomial.lifts f := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [Polynomial.coeff_map]
    have hc : ((p.coeff k : L)) ∈ (ring τ).map ι.toRatAlgHom := by
      have h1 : (p.coeff k : L) ∈ Algebra.adjoin ℚ (Set.range (ι ∘ τ)) := (p.coeff k).2
      have h2 : Set.range (ι ∘ τ) = ι.toRatAlgHom '' Set.range τ := by
        rw [Set.range_comp]; rfl
      rwa [h2, Algebra.adjoin_image] at h1
    obtain ⟨y, hy, hyx⟩ := hc
    exact ⟨⟨y, hy⟩, by simpa [f] using hyx⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift (hp.map _)
  refine ⟨q, hqm, ι.injective ?_⟩
  rw [map_zero, Polynomial.hom_eval₂]
  change Polynomial.eval₂ f (ι x) q = 0
  rw [← Polynomial.eval_map, hq, Polynomial.eval_map]
  exact hpx

theorem aeval_int_mem_valuation_subring_2 {σ : Type} (O : ValuationSubring K) (τ : σ → K) (hτ : ∀ i, τ i ∈ O)
    (H : MvPolynomial σ ℤ) : aeval τ H ∈ O := by
  rw [aeval_def]
  exact MvPolynomial.eval₂_mem (fun i _ => by simpa using intCast_mem O (H.coeff i)) hτ

theorem valuation_eq_one_iff_unit (O : ValuationSubring K) (x : K) :
    O.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  constructor
  · intro h
    have hx : x ≠ 0 := by rintro rfl; simp at h
    refine ⟨hx, (O.valuation_le_one_iff _).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]
  · rintro ⟨hx, h1, h2⟩
    exact abs_val_eq_one_of_valuation_eq_one O.valuation ((O.valuation_le_one_iff _).2 h1) ((O.valuation_le_one_iff _).2 h2) hx

theorem transfer {L : Type} [Field L] [CharZero L] (ι : K →+* L) (O : ValuationSubring K)
    (O' : ValuationSubring L) (h : ∀ x, ι x ∈ O' ↔ x ∈ O) (x : K) :
    (O'.valuation (ι x) ≤ 1 ↔ O.valuation x ≤ 1) ∧ (O'.valuation (ι x) = 1 ↔ O.valuation x = 1) ∧
    (O'.valuation (ι x) < 1 ↔ O.valuation x < 1) := by
  have h1 : O'.valuation (ι x) ≤ 1 ↔ O.valuation x ≤ 1 := by
    rw [O'.valuation_le_one_iff, O.valuation_le_one_iff, h]
  have h2 : O'.valuation (ι x) = 1 ↔ O.valuation x = 1 := by
    rw [valuation_eq_one_iff_unit, valuation_eq_one_iff_unit, ← map_inv₀, h, h, map_ne_zero]
  refine ⟨h1, h2, ?_⟩
  simp only [lt_iff_le_and_ne, ne_eq, h1, h2]

theorem valuation_int_factors_eq_one_of_mul {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

theorem alg_111 {σ K : Type} [CommRing K] {y : σ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨P, hP, hb, h0⟩ := hx
  exact ⟨P, hP, (bombieri_lang_height_conjecture_holds_1 _ Empty g g' P P).1 h hb, h0⟩

theorem system_condition_mono {n : ℕ} {z : Fin n → K} {g g' : ℕ} (h : g ≤ g') (hz : polynomial_direction_condition_1 g z) :
    polynomial_direction_condition_1 g' z := by
  obtain ⟨h1, h2, k, hk, w, hw, hg⟩ := hz
  exact ⟨h1, h2.trans h, k, hk.trans h, w, fun l => alg_111 h (hw l), hg⟩

theorem valuation_aeval_le_pow_total_degree_1 {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ} (τ : Fin n → K)
    (l : Fin n) (hτ : ∀ k, k ≠ l → τ k ∈ O) (hl : 1 ≤ O.valuation (τ l))
    (P : MvPolynomial (Fin n) ℤ) :
    O.valuation (aeval τ P) ≤ O.valuation (τ l) ^ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  apply Valuation.map_sum_le
  intro d hd
  rw [map_mul, map_prod]
  have h1 : O.valuation (algebraMap ℤ K (P.coeff d)) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff]
    simp
  have h2 : ∏ i ∈ d.support, O.valuation (τ i ^ d i) ≤
      O.valuation (τ l) ^ P.totalDegree := by
    calc ∏ i ∈ d.support, O.valuation (τ i ^ d i)
        ≤ ∏ i ∈ d.support, O.valuation (τ l) ^ d i := by
          apply Finset.prod_le_prod
          intro i _
          rw [map_pow]
          apply pow_le_pow_left'
          by_cases hi : i = l
          · rw [hi]
          · exact ((O.valuation_le_one_iff _).2 (hτ i hi)).trans hl
      _ = O.valuation (τ l) ^ ∑ i ∈ d.support, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := pow_le_pow_right₀ hl (le_totalDegree hd)
  calc _ ≤ 1 * O.valuation (τ l) ^ P.totalDegree := mul_le_mul' h1 h2
    _ = _ := one_mul _

end valuation_field_condition_holds_1

theorem valuation_field_condition_holds_1 : valuation_field_condition_24 := by
  intro h_loc_19178 hML hDL G G' h_le_8207 h_loc_2020 h_loc_12207 h_le_1259 s n P hP
  obtain ⟨hBs, definable_irreducible_chart_criterion, hms, hCs⟩ := hP
  have hG : Num_100 G := h_le_8207.1
  obtain ⟨C0, analytic_geometry⟩ := P.nonempty
  have h_mem_2468 : C0 ∈ P.log := P.sub analytic_geometry
  obtain ⟨HomogeneousPowerLift, h_loc_3019, h_arg_11542, h_arg_5043⟩ := (h_loc_12207 s n C0.Y (hCs C0 h_mem_2468).1).1
  have hns : n ≤ G s := hBs.2.1.trans (hG.weight_lt_of_boundary_bound s).le
  obtain ⟨Hc, h_le_4751, h_le_4716, -, h_arg_4125⟩ := h_le_1259 (G s) n hns
  have h_mem_1466 : Pol_100.integral_subfield_condition_1 G := h_loc_2020.1
  have global_bound_of_local_estimates : ∀ C ∈ P.log, (∀ i, Alg_102 (G s) C.Y.τ (C.t i)) ∧
      Alg_102 (G s) C.Y.τ (C.a)⁻¹ := by
    intro C hC
    obtain ⟨h_mem_1290, htF, haS⟩ := hCs C hC
    let E : FinitelyIndexedField := FinitelyIndexedField.mk (K := C.Y.K) (τ := Fin n) C.Y.τ h_mem_1290.1
    exact ⟨fun i => _root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.alg_111
      (hG.weight_lt_of_boundary_bound s).le (htF.2 i), (h_mem_1466 E s C.a C.a haS haS).2.2.2.1⟩
  have h_loc_21302 : ∀ C ∈ P.log, ∀ O : ValuationSubring C.Y.K, (∀ l, C.Y.τ l ∈ O) →
      ∀ x, Alg_102 (G s) C.Y.τ x → O.valuation (aeval C.Y.τ Hc * x) ≤ 1 := by
    intro C _ O hO x hx
    have := h_arg_4125 C.Y O x hx 1 le_rfl (fun l => (O.valuation_le_one_iff _).2 (hO l))
    rwa [one_pow] at this
  have h_ne_zero_1111 : C0.a ≠ 0 := P.ne C0 h_mem_2468
  have h_loc_9084 : ∀ C : AnalyticLocalSection P.B, ∀ {R : Type} [CommRing R] [Algebra R P.B.K] [Algebra R C.Y.K]
      [Subsingleton (R →+* C.Y.K)] (c : MvPolynomial (Fin n) R),
      C.ι (aeval P.B.τ c) = aeval C.Y.τ c := by
    intro C R _ _ _ _ c
    rw [_root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.map_mv_polynomial_aeval, C.map]
  have hint : ∀ f, P.pair_decomposition_compatible_1 1 f →
      IsIntegral (ring P.B.τ) (aeval P.B.τ (Hc * HomogeneousPowerLift) ^ (P.m + 1) * f) := by
    intro f hf
    simp only [LieWordEvaluationData.pair_decomposition_compatible_1, mul_one, pow_one] at hf
    by_contra hρ
    have h_loc_17569 : ¬ IsIntegral (ring C0.Y.τ) (C0.ι (aeval P.B.τ (Hc * HomogeneousPowerLift) ^ (P.m + 1) * f)) := by
      intro h
      apply hρ
      refine _root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.integral_of_map_integral_1 C0.ι P.B.τ _ ?_
      rwa [C0.map]
    have h_loc_17789 := _root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.transcendence_basis_over_bot
      C0.Y.basis
    obtain ⟨q, v, R, B, e, hq, h_lt_581, h_le_85, hR, hB, -, h_loc_12674, hunit⟩ :=
      h_loc_19178 C0.Y.K ⊥ (_root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.top_fg_of_adjoin_eq_top C0.Y.fg) n
        C0.Y.τ h_loc_17789 _ (fun h => h_loc_17569 (_root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.is_integral_of_subalgebra_inclusion_1
          _ _ (fun x hx =>
            _root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.mem_rat_adjoin_of_mem_bot_adjoin hx) h))
    obtain ⟨q', rfl⟩ := _root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.exists_rational_polynomial_preimage q
    have hq' : Prime q' := (MulEquiv.prime_iff (MvPolynomial.mapEquiv (Fin n)
      (_root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.rat_equiv_bot (K := C0.Y.K)))).1 hq
    set O := v.valuationSubring with h_arg_12537
    have hE := v.isEquiv_valuation_valuationSubring
    have hmem : ∀ x, x ∈ O ↔ v x ≤ 1 := fun x => v.mem_valuationSubring_iff x
    have h_loc_16840 : ∀ x ∈ R, v x ≤ 1 := fun x hx =>
      h_loc_12674 x ((hB x).2 (_root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.is_integral_of_mem_subalgebra_3 R hx))
    have h_loc_6156 : ∀ c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ C0.Y.K),
        aeval C0.Y.τ c ∈ R :=
      fun c => (hR _).2 ⟨c, 1, hq.not_dvd_one, by simp⟩
    have h_loc_16523 : ∀ c : MvPolynomial (Fin n) ℚ, v (aeval C0.Y.τ c) ≤ 1 := fun c => by
      rw [← _root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.aeval_map_rat_equiv_bot]
      exact h_loc_16840 _ (h_loc_6156 _)
    have h_loc_1910 : ∀ c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ C0.Y.K),
        ¬ MvPolynomial.mapEquiv (Fin n)
          (_root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.rat_equiv_bot (K := C0.Y.K)) q' ∣ c →
        v (aeval C0.Y.τ c) = 1 := by
      intro c hc
      have eva_108 : aeval C0.Y.τ c ≠ 0 := by
        intro h0
        apply hc
        rw [algebraicIndependent_iff.1 h_loc_17789.1 c h0]
        exact dvd_zero _
      have hinv : (aeval C0.Y.τ c)⁻¹ ∈ R :=
        (hR _).2 ⟨1, c, hc, by rw [map_one, inv_mul_cancel₀ eva_108]⟩
      exact _root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.abs_val_eq_one_of_valuation_eq_one v
        (h_loc_16840 _ (h_loc_6156 c)) (h_loc_16840 _ hinv) eva_108
    have h_loc_6928 : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q' ∣ c → v (aeval C0.Y.τ c) = 1 := by
      intro c hc
      rw [← _root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.aeval_map_rat_equiv_bot]
      exact h_loc_1910 _ (by rwa [map_dvd_iff])
    have hcont : rationals_and_tuple_mem_valuation_subring O C0.Y.τ := by
      refine ⟨fun r => (hmem _).2 ?_, fun j => (hmem _).2 ?_⟩
      · have h : (r : C0.Y.K) = aeval C0.Y.τ (MvPolynomial.C r) := by
          rw [aeval_C]
          exact (eq_ratCast (algebraMap ℚ C0.Y.K) r).symm
        rw [h]
        exact h_loc_16523 _
      · have h : C0.Y.τ j = aeval C0.Y.τ (MvPolynomial.X j : MvPolynomial (Fin n) ℚ) :=
          (aeval_X _ _).symm
        rw [h]
        exact h_loc_16523 _
    have h_lt_999 : O.valuation (aeval C0.Y.τ q') < 1 := by
      rw [_root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.aeval_map_rat_equiv_bot] at h_le_85
      exact hE.lt_one_iff_lt_one.1 h_le_85
    have h_loc_9500 : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q' ∣ c → O.valuation (aeval C0.Y.τ c) = 1 :=
      fun c hc => hE.eq_one_iff_eq_one.1 (h_loc_6928 c hc)
    have h_loc_22068 : C0.ι (aeval P.B.τ (Hc * HomogeneousPowerLift) ^ (P.m + 1) * f) ∉ O := by
      rw [hmem]
      exact not_le.2 h_lt_581
    apply h_loc_22068
    have h_loc_2650 : ∀ Y : Mie_100 n, ∀ H : MvPolynomial (Fin n) ℤ,
        aeval Y.τ H = aeval Y.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) :=
      fun Y H => (MvPolynomial.aeval_map_algebraMap ℚ _ _).symm
    have h_le_3549 : ∀ H : MvPolynomial (Fin n) ℤ, O.valuation (aeval C0.Y.τ H) ≤ 1 := fun H =>
      (O.valuation_le_one_iff _).2
        (_root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.aeval_int_mem_valuation_subring_2 O _ hcont.2 H)
    by_cases h_mem_18 : q' ∣ MvPolynomial.map (algebraMap ℤ ℚ) (Hc * HomogeneousPowerLift)
    ·
      set CommutingAdjointFamily_1 := O.comap C0.ι with h_loc_3051
      have hm0 : ∀ x, C0.ι x ∈ O ↔ x ∈ CommutingAdjointFamily_1 := fun x => ValuationSubring.mem_comap.symm
      have h_ne_zero_368 : ∀ r : ℚ, (r : P.B.K) ∈ CommutingAdjointFamily_1 := fun r => by
        rw [← hm0, map_ratCast]; exact hcont.1 r
      obtain ⟨C, hC, analytic_subfield_condition, h_arg_6367, hcomap⟩ := P.cover CommutingAdjointFamily_1 h_ne_zero_368
      have par_101 : ∀ x, C.ι x ∈ analytic_subfield_condition ↔ x ∈ CommutingAdjointFamily_1 := fun x => by
        rw [← hcomap, ValuationSubring.mem_comap]
      have separable_extension_valuation_aux := _root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.transfer C0.ι CommutingAdjointFamily_1 O hm0
      have trdeg_quotient_ker_of_independent_vars := _root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.transfer C.ι CommutingAdjointFamily_1 analytic_subfield_condition par_101
      have h_loc_1663 : rationals_and_tuple_mem_valuation_subring analytic_subfield_condition C.Y.τ := by
        refine ⟨h_arg_6367.1, fun j => ?_⟩
        rw [← congrFun C.map j, Function.comp_apply, par_101, ← hm0]
        rw [← Function.comp_apply (f := C0.ι), C0.map]
        exact hcont.2 j
      have h_lt_306 : analytic_subfield_condition.valuation (aeval C.Y.τ q') < 1 := by
        rw [← h_loc_9084 C q']
        refine (trdeg_quotient_ker_of_independent_vars _).2.2.2 ((separable_extension_valuation_aux _).2.2.1 ?_)
        rw [h_loc_9084 C0 q']
        exact h_lt_999
      have h_loc_2222 : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q' ∣ c →
          analytic_subfield_condition.valuation (aeval C.Y.τ c) = 1 := by
        intro c hc
        rw [← h_loc_9084 C c]
        refine (trdeg_quotient_ker_of_independent_vars _).2.1.2 ((separable_extension_valuation_aux _).2.1.1 ?_)
        rw [h_loc_9084 C0 c]
        exact h_loc_9500 c hc
      obtain ⟨h_loc_13223, h_loc_5194⟩ := (hDL n C.Y analytic_subfield_condition).1 q' hq' h_loc_1663 h_lt_306 h_loc_2222
      obtain ⟨u, hu⟩ := hf.1 C hC analytic_subfield_condition h_loc_13223 h_arg_6367
      have nor_101 := h_loc_21302 C hC analytic_subfield_condition h_loc_1663.2 _ (global_bound_of_local_estimates C hC).2
      have h_le_7834 : analytic_subfield_condition.valuation (aeval C.Y.τ q') * analytic_subfield_condition.valuation (derivation_height C.Y.D u) ≤ 1 := by
        rw [← map_mul]; exact (analytic_subfield_condition.valuation_le_one_iff _).2 (h_loc_5194 u)
      obtain ⟨r, hr⟩ := h_mem_18
      have hr1 : analytic_subfield_condition.valuation (aeval C.Y.τ r) ≤ 1 := by
        rw [analytic_subfield_condition.valuation_le_one_iff, aeval_def]
        exact MvPolynomial.eval₂_mem (fun i _ => by simpa using h_loc_1663.1 (r.coeff i)) h_loc_1663.2
      have hu2 : analytic_subfield_condition.valuation (aeval C.Y.τ HomogeneousPowerLift) ≤ 1 := (analytic_subfield_condition.valuation_le_one_iff _).2
        (_root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.aeval_int_mem_valuation_subring_2 analytic_subfield_condition _ h_loc_1663.2 HomogeneousPowerLift)
      have h_le_2500 : analytic_subfield_condition.valuation (aeval C.Y.τ (Hc * HomogeneousPowerLift)) ≤ analytic_subfield_condition.valuation (aeval C.Y.τ q') := by
        rw [h_loc_2650 C.Y, hr, map_mul, map_mul]
        exact mul_le_of_le_one_right' hr1
      have h_mem_1968 : C.a ≠ 0 := P.ne C hC
      have hmid : analytic_subfield_condition.valuation (aeval C.Y.τ (Hc * HomogeneousPowerLift)) * analytic_subfield_condition.valuation (C.ι f) ≤
          analytic_subfield_condition.valuation (aeval C.Y.τ Hc * (C.a)⁻¹) * analytic_subfield_condition.valuation (C.a * C.ι f) := by
        rw [← map_mul, ← map_mul]
        have he : aeval C.Y.τ Hc * (C.a)⁻¹ * (C.a * C.ι f) = aeval C.Y.τ Hc * C.ι f := by
          field_simp
        rw [he, map_mul, map_mul, map_mul]
        exact mul_le_mul' (mul_le_of_le_one_right' hu2) le_rfl
      rw [hm0, ← par_101, ← analytic_subfield_condition.valuation_le_one_iff, map_mul C.ι, map_pow C.ι, h_loc_9084 C (Hc * HomogeneousPowerLift),
        map_mul analytic_subfield_condition.valuation, map_pow analytic_subfield_condition.valuation]
      calc analytic_subfield_condition.valuation (aeval C.Y.τ (Hc * HomogeneousPowerLift)) ^ (P.m + 1) * analytic_subfield_condition.valuation (C.ι f)
          = analytic_subfield_condition.valuation (aeval C.Y.τ (Hc * HomogeneousPowerLift)) ^ P.m *
            (analytic_subfield_condition.valuation (aeval C.Y.τ (Hc * HomogeneousPowerLift)) * analytic_subfield_condition.valuation (C.ι f)) := by
            rw [pow_succ, mul_assoc]
        _ ≤ analytic_subfield_condition.valuation (aeval C.Y.τ q') ^ P.m *
            (1 * analytic_subfield_condition.valuation (derivation_height C.Y.D u) ^ P.m) :=
            mul_le_mul' (pow_le_pow_left' h_le_2500 _) (hmid.trans (mul_le_mul' nor_101 hu))
        _ = (analytic_subfield_condition.valuation (aeval C.Y.τ q') * analytic_subfield_condition.valuation (derivation_height C.Y.D u)) ^ P.m := by
            rw [one_mul, mul_pow]
        _ ≤ 1 := pow_le_one' h_le_7834 _
    ·
      have hle_101 : O.valuation (aeval C0.Y.τ (Hc * HomogeneousPowerLift)) = 1 := by
        rw [h_loc_2650]; exact h_loc_9500 _ h_mem_18
      rw [map_mul, map_mul] at hle_101
      have h_loc_11594 : O.valuation (aeval C0.Y.τ Hc) = 1 :=
        _root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.valuation_int_factors_eq_one_of_mul (h_le_3549 Hc) (h_le_3549 HomogeneousPowerLift) hle_101
      have h_loc_12835 : O.valuation (aeval C0.Y.τ HomogeneousPowerLift) = 1 :=
        _root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.valuation_int_factors_eq_one_of_mul (h_le_3549 HomogeneousPowerLift) (h_le_3549 Hc)
          (by rw [mul_comm]; exact hle_101)
      obtain ⟨height_ratio_le, -⟩ := (hDL n C0.Y O).1 q' hq' hcont h_lt_999 h_loc_9500
      have exc_101 : ∀ i, C0.t i ∈ O := by
        intro i
        have := h_loc_21302 C0 h_mem_2468 O hcont.2 _ ((global_bound_of_local_estimates C0 h_mem_2468).1 i)
        rwa [map_mul, h_loc_11594, one_mul, O.valuation_le_one_iff] at this
      have h_le_4089 : O.valuation (C0.a)⁻¹ ≤ 1 := by
        have := h_loc_21302 C0 h_mem_2468 O hcont.2 _ (global_bound_of_local_estimates C0 h_mem_2468).2
        rwa [map_mul, h_loc_11594, one_mul] at this
      obtain ⟨u, hu1, h_loc_16413⟩ := hf.2 C0 analytic_geometry O height_ratio_le ⟨hcont.1, exc_101⟩
      have has_deriv_at_radial_eval := h_arg_5043 O hcont h_loc_12835
      have h_mem_245 : ∀ x y, x ∈ O → v y = 1 → x / y ∈ O := fun x y hx hy => by
        rw [hmem, map_div₀, hy, div_one]
        exact (hmem _).1 hx
      have hlo_102 : ∀ z ∈ B, v z = 1 → ∀ j, C0.Y.D j z / z ∈ O := by
        intro z hz coordinate_height_bound_one j
        obtain ⟨c, hc, hint⟩ := _root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.clear C0.Y.τ _ hq
          R hR z ((hB z).1 hz)
        have hc1 := h_loc_1910 c hc
        have h_loc_19051 : v (aeval C0.Y.τ c * z) = 1 := by rw [map_mul, hc1, coordinate_height_bound_one, one_mul]
        have h1 : C0.Y.D j (aeval C0.Y.τ c * z) ∈ O := has_deriv_at_radial_eval _ hint j
        have h2 : C0.Y.D j (aeval C0.Y.τ c) ∈ O :=
          has_deriv_at_radial_eval _ (_root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.is_integral_of_mem_subalgebra_3 _
            (_root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.aeval_mem_of_integral_coeffs C0.Y.τ c)) j
        have h_loc_1941 : aeval C0.Y.τ c ≠ 0 := fun h => by simp [h] at hc1
        have h_loc_6599 : z ≠ 0 := fun h => by simp [h] at coordinate_height_bound_one
        have local_valuation_transfer_of_variable_family : C0.Y.D j z / z = C0.Y.D j (aeval C0.Y.τ c * z) / (aeval C0.Y.τ c * z) -
            C0.Y.D j (aeval C0.Y.τ c) / aeval C0.Y.τ c := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          field_simp
          ring
        rw [local_valuation_transfer_of_variable_family]
        exact sub_mem (h_mem_245 _ _ h1 h_loc_19051) (h_mem_245 _ _ h2 hc1)
      have hentry : ∀ j i, C0.Y.D j (u i) / u i ∈ O := by
        intro j i
        have h_lt_1125 : v (u i) = 1 := hE.eq_one_iff_eq_one.2 (hu1 i)
        obtain ⟨a, ha, b, hb, hvb, hab⟩ := hunit (u i) h_lt_1125
        have hne_101 : b ≠ 0 := fun h => by simp [h] at hvb
        have hva : v a = 1 := by rw [← hab, map_mul, h_lt_1125, hvb, one_mul]
        have hy : u i = a / b := (eq_div_iff hne_101).2 hab
        have local_valuation_transfer_of_variable_family : C0.Y.D j (u i) / u i = C0.Y.D j a / a - C0.Y.D j b / b := by
          have hane : a ≠ 0 := fun h => by simp [h] at hva
          rw [hy, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          field_simp
        rw [local_valuation_transfer_of_variable_family]
        exact sub_mem (hlo_102 a ha hva j) (hlo_102 b hb hvb j)
      have h_loc_24748 : O.valuation (derivation_height C0.Y.D u) ≤ 1 :=
        (O.valuation_le_one_iff _).2 (_root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.two_sided_phase_product_identity O _
          fun j i => hentry j i)
      rw [← O.valuation_le_one_iff, map_mul C0.ι, map_pow C0.ι, h_loc_9084 C0 (Hc * HomogeneousPowerLift),
        map_mul O.valuation, map_pow O.valuation, map_mul (aeval C0.Y.τ), map_mul O.valuation,
        h_loc_11594, h_loc_12835, one_mul, one_pow, one_mul]
      have he : C0.ι f = (C0.a)⁻¹ * (C0.a * C0.ι f) := by field_simp
      rw [he, map_mul]
      calc O.valuation (C0.a)⁻¹ * O.valuation (C0.a * C0.ι f)
          ≤ 1 * O.valuation (derivation_height C0.Y.D u) ^ P.m := mul_le_mul' h_le_4089 h_loc_16413
        _ ≤ 1 := by rw [one_mul]; exact pow_le_one' h_loc_24748 _
  have h_loc_11977 : ∀ C : AnalyticLocalSection P.B, ∀ k, C.Y.τ k = C.ι (P.B.τ k) := fun C k => (congrFun C.map k).symm
  set E := P.m * (Hc * HomogeneousPowerLift).totalDegree + HomogeneousPowerLift.totalDegree + G (G s) with h_loc_18443
  have hdc : Hc.totalDegree ≤ G^[2] s := h_le_4716.1
  have hdu : HomogeneousPowerLift.totalDegree ≤ G^[1] s := h_arg_11542.1
  have h_le_6266 : (Hc * HomogeneousPowerLift).totalDegree ≤ G^[3] s :=
    (totalDegree_mul _ _).trans (hG.lev_100 hdc (hG.up hdu (by norm_num)))
  have thr_100 : P.m ≤ G^[3] s := hms.trans (hG.le_iterate_of_growth 3 s)
  have specialize_rename_eq_aeval : E ≤ G^[6] s :=
    hG.lev_100 (hG.lev_100 (hG.mat_101 thr_100 h_le_6266) (hG.up hdu (by norm_num)))
      (hG.up (show G (G s) ≤ G^[2] s from le_rfl) (by norm_num))
  set s' := G^[6] s with hs'
  have hinf : ∀ f, P.pair_decomposition_compatible_1 1 f → ∀ l O, dominant_after_coordinate_inversion P.B.τ l O →
      aeval P.B.τ (Hc * HomogeneousPowerLift) ^ (P.m + 1) * f / P.B.τ l ^ s' ∈ O := by
    intro f hf l O hO
    simp only [LieWordEvaluationData.pair_decomposition_compatible_1, mul_one, pow_one] at hf
    have hQ : ∀ r : ℚ, (r : P.B.K) ∈ O := (hO 0).1.1
    obtain ⟨C, hC, analytic_subfield_condition, h_arg_6367, hcomap⟩ := P.cover O hQ
    have par_101 : ∀ x, C.ι x ∈ analytic_subfield_condition ↔ x ∈ O := fun x => by
      rw [← hcomap, ValuationSubring.mem_comap]
    have tr := _root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.transfer C.ι O analytic_subfield_condition par_101
    have hz2 : C.ι ∘ Function.update P.B.τ l (P.B.τ l)⁻¹ =
        Function.update C.Y.τ l (C.Y.τ l)⁻¹ := by
      funext k
      by_cases hk : k = l
      · subst hk; simp [h_loc_11977 C]
      · simp [Function.update_of_ne hk, h_loc_11977 C]
    have hAI : dominant_after_coordinate_inversion C.Y.τ l analytic_subfield_condition := by
      show ∀ h, coordinate_valuation_condition h analytic_subfield_condition (Function.update C.Y.τ l (C.Y.τ l)⁻¹) l
      rw [← hz2]
      intro h
      obtain ⟨⟨-, nor_101⟩, hlt, h_loc_23147⟩ := hO h
      refine ⟨⟨h_arg_6367.1, fun j => (par_101 _).2 (nor_101 j)⟩, (tr _).2.2.2 hlt, fun c hcb hcd => ?_⟩
      rw [← _root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.map_mv_polynomial_aeval]
      exact (tr _).2.1.2 (h_loc_23147 c hcb hcd)
    obtain ⟨h_loc_13223, h_loc_5194⟩ := (hDL n C.Y analytic_subfield_condition).2.1 l hAI
    obtain ⟨u, hu⟩ := hf.1 C hC analytic_subfield_condition h_loc_13223 h_arg_6367
    have coefficient_norm_4 : analytic_subfield_condition.valuation (derivation_height C.Y.D u) ≤ 1 := (analytic_subfield_condition.valuation_le_one_iff _).2 (h_loc_5194 u)
    obtain ⟨⟨-, h_loc_8439⟩, h_loc_6654, -⟩ := hAI 0
    have h_mem_984 : ∀ k, k ≠ l → C.Y.τ k ∈ analytic_subfield_condition := fun k hk => by
      simpa [Function.update_of_ne hk] using h_loc_8439 k
    have h_le_4907 : C.Y.τ l ≠ 0 := C.Y.basis.1.ne_zero l
    have hlt' : analytic_subfield_condition.valuation (C.Y.τ l)⁻¹ < 1 := by simpa using h_loc_6654
    set T := analytic_subfield_condition.valuation (C.Y.τ l) with hT
    have pol_110 : 1 ≤ T := le_of_lt ((Valuation.one_lt_val_iff _ h_le_4907).2 hlt')
    have noe_100 : ∀ k, analytic_subfield_condition.valuation (C.Y.τ k) ≤ T := by
      intro k
      by_cases hk : k = l
      · rw [hk]
      · exact ((analytic_subfield_condition.valuation_le_one_iff _).2 (h_mem_984 k hk)).trans pol_110
    have nor_101 := h_arg_4125 C.Y analytic_subfield_condition _ (global_bound_of_local_estimates C hC).2 T pol_110 noe_100
    have hH := _root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.valuation_aeval_le_pow_total_degree_1 analytic_subfield_condition C.Y.τ l h_mem_984 pol_110
      (Hc * HomogeneousPowerLift)
    have h_loc_5341 := _root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.valuation_aeval_le_pow_total_degree_1 analytic_subfield_condition C.Y.τ l h_mem_984 pol_110
      HomogeneousPowerLift
    have h_mem_1968 : C.a ≠ 0 := P.ne C hC
    have local_valuation_transfer_of_variable_family : C.ι (aeval P.B.τ (Hc * HomogeneousPowerLift) ^ (P.m + 1) * f) =
        aeval C.Y.τ (Hc * HomogeneousPowerLift) ^ P.m * aeval C.Y.τ HomogeneousPowerLift * (aeval C.Y.τ Hc * (C.a)⁻¹) *
          (C.a * C.ι f) := by
      rw [map_mul C.ι, map_pow C.ι, h_loc_9084 C (Hc * HomogeneousPowerLift), map_mul (aeval C.Y.τ)]
      field_simp
      ring
    have com_102 : analytic_subfield_condition.valuation (C.ι (aeval P.B.τ (Hc * HomogeneousPowerLift) ^ (P.m + 1) * f)) ≤ T ^ E := by
      rw [local_valuation_transfer_of_variable_family, map_mul, map_mul, map_mul, map_pow]
      calc _ ≤ (T ^ (Hc * HomogeneousPowerLift).totalDegree) ^ P.m * T ^ HomogeneousPowerLift.totalDegree * T ^ G (G s) * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (pow_le_pow_left' hH _) h_loc_5341) nor_101)
              (hu.trans (pow_le_one' coefficient_norm_4 _))
        _ = T ^ E := by
            rw [mul_one, ← pow_mul, ← pow_add, ← pow_add, h_loc_18443, Nat.mul_comm P.m]
    rw [← par_101, map_div₀, map_pow, ← h_loc_11977 C l, ← analytic_subfield_condition.valuation_le_one_iff, map_div₀, map_pow]
    have hpos : 0 < T ^ s' := lt_of_lt_of_le zero_lt_one (one_le_pow₀ pol_110)
    exact (div_le_one₀ hpos).2 (com_102.trans (pow_le_pow_right₀ pol_110 specialize_rename_eq_aeval))
  have h_loc_5615 : polynomial_direction_condition_1 s' P.B.τ :=
    _root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.system_condition_mono (hG.le_iterate_of_growth 6 s) hBs
  obtain ⟨N, e, he, hlo_136⟩ := (h_loc_12207 s' n P.B h_loc_5615).2.1
  have h_le_5055 : G s' = G^[7] s := (Function.iterate_succ_apply' G 6 s).symm
  have hc0 : aeval P.B.τ (Hc * HomogeneousPowerLift) ≠ 0 := by
    rw [← MvPolynomial.aeval_map_algebraMap ℚ]
    intro h0
    apply mul_ne_zero h_le_4751 h_loc_3019
    have := (injective_iff_map_eq_zero _).1 P.B.basis.1 _ h0
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using this)
  have h_loc_24104 : Bounded_1 (G (G s) + G s) (Hc * HomogeneousPowerLift) :=
    (bombieri_lang_height_conjecture_holds_1 (Fin n) Empty _ _ Hc HomogeneousPowerLift).2.2.2.2.2.2.1 h_le_4716 h_arg_11542
  have hHp := (bombieri_lang_height_conjecture_holds_1 (Fin n) Empty (G (G s) + G s) 0 (Hc * HomogeneousPowerLift) (Hc * HomogeneousPowerLift)).2.2.2.2.2.2.2.1
    h_loc_24104 (P.m + 1)
  have log_height_le_of_size_bound : (P.m + 1) * (G (G s) + G s) ≤ G s' := by
    rw [h_le_5055]
    have h1 : P.m + 1 ≤ G^[1] s := by
      have := hG.weight_lt_of_boundary_bound s; simp only [Function.iterate_one]; omega
    refine hG.up (i := 4) (hG.mat_101 (hG.up (i := 1) h1 (by norm_num))
      (hG.lev_100 (show G (G s) ≤ G^[2] s from le_rfl)
        (hG.up (i := 1) (show G s ≤ G^[1] s from le_rfl) (by norm_num)))) (by norm_num)
  have weight_le : Bounded_1 (G s') ((Hc * HomogeneousPowerLift) ^ (P.m + 1)) :=
    (bombieri_lang_height_conjecture_holds_1 (Fin n) Empty _ _ ((Hc * HomogeneousPowerLift) ^ (P.m + 1)) ((Hc * HomogeneousPowerLift) ^ (P.m + 1))).1 log_height_le_of_size_bound hHp
  obtain ⟨ist_101, -⟩ := P.one
  let inverse_matrix_relations : FinitelyIndexedField := FinitelyIndexedField.mk (K := P.B.K) (τ := Fin n) P.B.τ hBs.1
  have h_mem_2368 : ∀ k, Alg_102 (G s') P.B.τ (P.B.τ k) := fun k =>
    _root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.alg_111
      (hG.1 (hG.le_iterate_of_growth 6 s))
      ((h_mem_1466 inverse_matrix_relations s (P.y ist_101) (P.y ist_101) (definable_irreducible_chart_criterion.2 ist_101) (definable_irreducible_chart_criterion.2 ist_101)).2.2.2.2.1 k)
  have h_loc_22492 : Pol_100.is_adapted_family G := h_loc_2020.2.1
  set c := aeval P.B.τ (Hc * HomogeneousPowerLift) ^ (P.m + 1) with h_arg_12545
  have hc' : c ≠ 0 := pow_ne_zero _ hc0
  refine ⟨N, fun i => e i * c⁻¹, ⟨he.1.trans ?_, fun i => ?_⟩, ?_⟩
  · rw [h_le_5055]; exact h_le_8207.le (i := 7) le_rfl (by norm_num)
  · let w : Option (Fin n) → P.B.K := fun o => o.elim (e i) P.B.τ
    have hw : ∀ o, Alg_102 (G s') inverse_matrix_relations.y (w o) := by
      intro o; cases o with
      | none => exact he.2 i
      | some k => exact h_mem_2368 k
    have hq : Quo_100 (G s') w (e i * c⁻¹) := by
      refine ⟨MvPolynomial.X none, rename some ((Hc * HomogeneousPowerLift) ^ (P.m + 1)), ?_,
        (bombieri_lang_height_conjecture_holds_1 (Fin n) (Option (Fin n)) (G s') 0 ((Hc * HomogeneousPowerLift) ^ (P.m + 1))
          ((Hc * HomogeneousPowerLift) ^ (P.m + 1))).2.2.2.2.2.2.2.2.2.1 weight_le some, ?_, ?_⟩
      · have h1 := (bombieri_lang_height_conjecture_holds_1 (Option (Fin n)) Empty 0 0 0 0).2.2.1 none
        exact (bombieri_lang_height_conjecture_holds_1 _ Empty 1 _ (MvPolynomial.X none) (MvPolynomial.X none)).1
          (by have := hG.weight_lt_of_boundary_bound s'; omega) h1
      · rw [aeval_rename]; simpa [w, Function.comp_def, h_arg_12545] using hc'
      · rw [aeval_rename, MvPolynomial.aeval_X]
        have : aeval (w ∘ some) ((Hc * HomogeneousPowerLift) ^ (P.m + 1)) = c := by
          simp [w, Function.comp_def, h_arg_12545]
        rw [this]; simp [w]; field_simp
    have := (h_loc_22492 inverse_matrix_relations (G s') (Option (Fin n))).1 w (e i * c⁻¹) hw hq
    refine _root_.w_arith.PolynomialLinearAlgebra_1.Cone.valuation_field_condition_holds_1.alg_111 ?_ this
    rw [h_le_5055]
    exact h_le_8207.le (i := 8) (show G (G^[7] s) ≤ G^[8] s from
      (Function.iterate_succ_apply' G 7 s).symm.le) (by norm_num)
  · intro f hf
    have hx := hlo_136 (c * f) (hint f hf) (hinf f hf)
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hx
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).2 ⟨a, ?_⟩
    have : f = (c * f) * c⁻¹ := by field_simp
    rw [this, ← ha, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc]

end w_arith.PolynomialLinearAlgebra_1.Cone
