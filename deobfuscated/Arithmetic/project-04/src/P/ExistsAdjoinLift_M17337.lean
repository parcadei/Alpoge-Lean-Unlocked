import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ScaledAevalMemAdjoin_M65572
import P.ValuationCriterionOfAdjoin_M91745
import P.AlgebraicIndependentUpdateInv_M86228
import P.InvariantSiegelFamily_M40294

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1

namespace valuation_bound_of_integrality_1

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

end valuation_bound_of_integrality_1

theorem valuation_bound_of_integrality_1 : extension_condition_of_finite_place_and_integral := by
  intro h_loc_19178 hPL G h_loc_21316 g d X map_product_le_add_degree_1
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_le_936⟩ := h_loc_21316 g d X map_product_le_add_degree_1
  refine ⟨H, h_ne_zero_173, h_loc_24104, fun m f hf => ?_⟩
  by_contra hρ
  have h_loc_17789 := _root_.w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition.valuation_bound_of_integrality_1.transcendence_basis_over_bot X.basis
  obtain ⟨q, v, R, B, e, hq, h_lt_581, h_le_85, hR, hB, -, h_loc_12674, hunit⟩ :=
    h_loc_19178 X.K ⊥ (_root_.w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition.valuation_bound_of_integrality_1.top_fg_over_bot_of_adjoin_eq_top X.y X.top) X.n X.τ h_loc_17789 _
      (fun h => hρ (_root_.w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition.valuation_bound_of_integrality_1.is_integral_of_subalgebra_inclusion_1 _ _
        (fun x hx =>
          _root_.w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition.valuation_bound_of_integrality_1.mem_rat_adjoin_of_mem_bot_adjoin hx) h))
  obtain ⟨q', rfl⟩ := _root_.w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition.valuation_bound_of_integrality_1.exists_rational_polynomial_preimage q
  have hq' : Prime q' := (MulEquiv.prime_iff (MvPolynomial.mapEquiv (Fin X.n)
    (_root_.w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition.valuation_bound_of_integrality_1.rat_equiv_bot (K := X.K)))).1 hq
  set O := v.valuationSubring with h_arg_12537
  have hE := v.isEquiv_valuation_valuationSubring
  have hmem : ∀ x, x ∈ O ↔ v x ≤ 1 := fun x => v.mem_valuationSubring_iff x
  have h_loc_16840 : ∀ x ∈ R, v x ≤ 1 := fun x hx =>
    h_loc_12674 x ((hB x).2 (_root_.w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition.valuation_bound_of_integrality_1.is_integral_of_mem_subalgebra_3 R hx))
  have h_loc_6156 : ∀ c : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K), aeval X.τ c ∈ R :=
    fun c => (hR _).2 ⟨c, 1, hq.not_dvd_one, by simp⟩
  have h_loc_16523 : ∀ c : MvPolynomial (Fin X.n) ℚ, v (aeval X.τ c) ≤ 1 := fun c => by
    rw [← _root_.w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition.valuation_bound_of_integrality_1.aeval_map_rat_equiv_bot]
    exact h_loc_16840 _ (h_loc_6156 _)
  have h_loc_1910 : ∀ c : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K),
      ¬ MvPolynomial.mapEquiv (Fin X.n)
        (_root_.w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition.valuation_bound_of_integrality_1.rat_equiv_bot (K := X.K)) q' ∣ c →
      v (aeval X.τ c) = 1 := by
    intro c hc
    have eva_108 : aeval X.τ c ≠ 0 := by
      intro h0
      apply hc
      rw [algebraicIndependent_iff.1 h_loc_17789.1 c h0]
      exact dvd_zero _
    have hinv : (aeval X.τ c)⁻¹ ∈ R := (hR _).2 ⟨1, c, hc, by rw [map_one, inv_mul_cancel₀ eva_108]⟩
    exact _root_.w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition.valuation_bound_of_integrality_1.abs_val_eq_one_of_valuation_eq_one v
      (h_loc_16840 _ (h_loc_6156 c)) (h_loc_16840 _ hinv) eva_108
  have h_loc_6928 : ∀ c : MvPolynomial (Fin X.n) ℚ, ¬ q' ∣ c → v (aeval X.τ c) = 1 := by
    intro c hc
    rw [← _root_.w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition.valuation_bound_of_integrality_1.aeval_map_rat_equiv_bot]
    exact h_loc_1910 _ (by rwa [map_dvd_iff])
  have hcont : rationals_and_tuple_mem_valuation_subring O X.τ := by
    refine ⟨fun r => (hmem _).2 ?_, fun j => (hmem _).2 ?_⟩
    · have h : (r : X.K) = aeval X.τ (MvPolynomial.C r) := by
        rw [aeval_C]
        exact (eq_ratCast (algebraMap ℚ X.K) r).symm
      rw [h]
      exact h_loc_16523 _
    · have h : X.τ j = aeval X.τ (MvPolynomial.X j : MvPolynomial (Fin X.n) ℚ) :=
        (aeval_X _ _).symm
      rw [h]
      exact h_loc_16523 _
  have h_lt_999 : O.valuation (aeval X.τ q') < 1 := by
    rw [_root_.w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition.valuation_bound_of_integrality_1.aeval_map_rat_equiv_bot] at h_le_85
    exact hE.lt_one_iff_lt_one.1 h_le_85
  obtain ⟨height_ratio_le, exh_100⟩ := (hPL d X O).1 q' hq' hcont h_lt_999
    (fun c hc => hE.eq_one_iff_eq_one.1 (h_loc_6928 c hc))
  obtain ⟨u, hu, h_loc_16413⟩ := hf O height_ratio_le
  have hfv : v f ≤ v (derivation_height X.D u) ^ m := by
    rw [← map_pow]
    refine hE.le_iff_le.2 ?_
    rw [map_pow]
    exact h_loc_16413
  have h_loc_2650 : aeval X.τ H = aeval X.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) :=
    (MvPolynomial.aeval_map_algebraMap ℚ _ _).symm
  refine absurd h_lt_581 (not_lt.2 ?_)
  by_cases h_mem_18 : q' ∣ MvPolynomial.map (algebraMap ℤ ℚ) H
  · obtain ⟨r, hr⟩ := h_mem_18
    have h_le_2500 : v (aeval X.τ H) ≤ v (aeval X.τ q') := by
      rw [h_loc_2650, hr, map_mul, map_mul]
      exact mul_le_of_le_one_right' (h_loc_16523 r)
    have hL : v (aeval X.τ q' * derivation_height X.D u) ≤ 1 := (hmem _).1 (exh_100 u)
    calc v (aeval X.τ H ^ m * f) = v (aeval X.τ H) ^ m * v f := by rw [map_mul, map_pow]
      _ ≤ v (aeval X.τ q') ^ m * v (derivation_height X.D u) ^ m :=
          mul_le_mul' (pow_le_pow_left' h_le_2500 m) hfv
      _ = v (aeval X.τ q' * derivation_height X.D u) ^ m := by rw [map_mul,   mul_pow]
      _ ≤ 1 := pow_le_one' hL m
  · have hle_101 : v (aeval X.τ H) = 1 := by
      rw [h_loc_2650]
      exact h_loc_6928 _ h_mem_18
    obtain ⟨hlo_168, has_deriv_at_radial_eval⟩ := h_le_936 O hcont (hE.eq_one_iff_eq_one.1 hle_101)
    have h_mem_245 : ∀ x y, x ∈ O → v y = 1 → x / y ∈ O := fun x y hx hy => by
      rw [hmem, map_div₀, hy, div_one]
      exact (hmem _).1 hx
    have hlo_102 : ∀ z ∈ B, v z = 1 → ∀ j, X.D j z / z ∈ O := by
      intro z hz coordinate_height_bound_one j
      obtain ⟨c, hc, hint⟩ :=
        _root_.w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition.valuation_bound_of_integrality_1.clear X.τ _ hq R hR z ((hB z).1 hz)
      have hc1 := h_loc_1910 c hc
      have h_loc_19051 : v (aeval X.τ c * z) = 1 := by rw [map_mul, hc1, coordinate_height_bound_one, one_mul]
      have h1 : X.D j (aeval X.τ c * z) ∈ O := has_deriv_at_radial_eval _ hint j
      have h2 : X.D j (aeval X.τ c) ∈ O :=
        has_deriv_at_radial_eval _ (_root_.w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition.valuation_bound_of_integrality_1.is_integral_of_mem_subalgebra_3 _
          (_root_.w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition.valuation_bound_of_integrality_1.aeval_mem_of_integral_coeffs X.τ c)) j
      have h_loc_1941 : aeval X.τ c ≠ 0 := fun h => by simp [h] at hc1
      have h_loc_6599 : z ≠ 0 := fun h => by simp [h] at coordinate_height_bound_one
      have local_valuation_transfer_of_variable_family : X.D j z / z =
          X.D j (aeval X.τ c * z) / (aeval X.τ c * z) - X.D j (aeval X.τ c) / aeval X.τ c := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        field_simp
        ring
      rw [local_valuation_transfer_of_variable_family]
      exact sub_mem (h_mem_245 _ _ h1 h_loc_19051) (h_mem_245 _ _ h2 hc1)
    have hentry : ∀ j i, X.D j (u i) / u i ∈ O := by
      intro j i
      have hu1 : v (u i) = 1 := hE.eq_one_iff_eq_one.2 (hu hlo_168 i)
      obtain ⟨a, ha, b, hb, hvb, hab⟩ := hunit (u i) hu1
      have hne_101 : b ≠ 0 := fun h => by simp [h] at hvb
      have hva : v a = 1 := by rw [← hab, map_mul, hu1, hvb, one_mul]
      have hane : a ≠ 0 := fun h => by simp [h] at hva
      have hy : u i = a / b := (eq_div_iff hne_101).2 hab
      have local_valuation_transfer_of_variable_family : X.D j (u i) / u i = X.D j a / a - X.D j b / b := by
        rw [hy, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        field_simp
      rw [local_valuation_transfer_of_variable_family]
      exact sub_mem (hlo_102 a ha hva j) (hlo_102 b hb hvb j)
    have h_loc_24748 : v (derivation_height X.D u) ≤ 1 :=
      (hmem _).1 (_root_.w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition.valuation_bound_of_integrality_1.two_sided_phase_product_identity O _
        fun j i => hentry j i)
    calc v (aeval X.τ H ^ m * f) = v f := by rw [map_mul, map_pow, hle_101, one_pow, one_mul]
      _ ≤ v (derivation_height X.D u) ^ m := hfv
      _ ≤ 1 := pow_le_one' h_loc_24748 m

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
