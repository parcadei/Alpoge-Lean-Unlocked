import P.SubspaceDegree_M87475

noncomputable section

namespace w_arith.Brody_1

open MvPolynomial NumberField Module Height V V.EffectiveForm_1 HeightTransfer_1 Hyperbolic_1 PolynomialLinearAlgebra_1.Cone PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition


namespace number_field_subextension_bound_1

open Polynomial in
theorem root_valuation_of_coeff_bounds {K F : Type} [Field K] [CharZero K] [Field F] [Algebra F K]
    (R : Subalgebra ℚ K) (A : Subalgebra F K) (a σ : K) (p : R[X]) (hp : p.Monic)
    (ha : p.eval₂ (algebraMap R K) a = 0)
    (hσ : σ ∈ A) (hc : ∀ k, σ * (p.coeff k : K) ∈ A) : IsIntegral A (σ * a) := by
  have exists_weighted_homogeneous_monic_relation : (p.map (algebraMap R K)).natDegree = p.natDegree :=
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective R K) p
  have hlift : (p.map (algebraMap R K)).scaleRoots σ ∈ lifts (algebraMap A K) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    rw [coeff_scaleRoots, Polynomial.coeff_map, exists_weighted_homogeneous_monic_relation]
    rcases lt_or_ge k p.natDegree with hk | hk
    · obtain ⟨j, hj⟩ : ∃ j, p.natDegree - k = j + 1 := ⟨p.natDegree - k - 1, by omega⟩
      rw [hj, pow_succ]
      refine ⟨⟨_, A.mul_mem (hc k) (A.pow_mem hσ j)⟩, ?_⟩
      change σ * (p.coeff k : K) * σ ^ j = (p.coeff k : K) * (σ ^ j * σ)
      ring
    · rw [Nat.sub_eq_zero_of_le hk, pow_zero, mul_one]
      rcases eq_or_lt_of_le hk with h | h
      · rw [← h]
        have h1 : p.coeff p.natDegree = 1 := hp
        rw [h1, map_one]
        exact ⟨1, map_one _⟩
      · rw [coeff_eq_zero_of_natDegree_lt h, map_zero]
        exact ⟨0, map_zero _⟩
  have h_monic_17 : ((p.map (algebraMap R K)).scaleRoots σ).Monic :=
    (monic_scaleRoots_iff σ).mpr (hp.map _)
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic hlift h_monic_17
  refine ⟨q, hqm, ?_⟩
  rw [← Polynomial.eval_map, hq]
  have h2 := scaleRoots_eval₂_mul (p := p.map (algebraMap R K)) (RingHom.id K) a σ
  simp only [RingHom.id_apply] at h2
  rw [Polynomial.eval, h2, ← Polynomial.eval, Polynomial.eval_map, ha, mul_zero]

theorem is_integral_generated_ring {K : Type} [Field K] [CharZero K] {n : ℕ} (τ : Fin n → K) (y : K)
    (h : IsIntegral (Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ)) y) :
    IsIntegral (ring τ) y := by
  have hle : ∀ z ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ), z ∈ ring τ := by
    intro z hz
    have hz' : z ∈ (Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ)).restrictScalars ℚ :=
      hz
    rw [Algebra.Subalgebra.restrictScalars_adjoin] at hz'
    refine SetLike.le_def.mp (sup_le ?_ le_rfl) hz'
    rintro _ ⟨w, rfl⟩
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp w.2
    change (w : K) ∈ ring τ
    rw [← hr]
    exact Subalgebra.algebraMap_mem _ r
  let φ : Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ) →+* ring τ :=
    { toFun := fun z => ⟨z, hle z z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  simpa using IsIntegral.map_of_comp_eq φ (RingHom.id K) rfl h

theorem two_sided_phase_product_identity {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (h : ∀ a b, A a b ∈ O) : A.det ∈ O := by
  have hA : A = O.subtype.mapMatrix (Matrix.of fun a b => (⟨A a b, h a b⟩ : O)) := by
    ext a b; rfl
  rw [hA, ← RingHom.map_det]
  exact (Matrix.det (Matrix.of fun a b => (⟨A a b, h a b⟩ : O))).2

theorem valuation_aeval_le_pow_total_degree_1 {K : Type} [Field K] {σ : Type} [Fintype σ] (O : ValuationSubring K)
    (y : σ → K) (P : MvPolynomial σ ℤ) (N : ℕ) (hP : P.totalDegree ≤ N) (B : O.ValueGroup)
    (hB : 1 ≤ B) (hy : ∀ i, O.valuation (y i) ≤ B) : O.valuation (aeval y P) ≤ B ^ N := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Valuation.map_sum_le _ fun d hd => ?_
  rw [map_mul]
  have h1 : O.valuation (algebraMap ℤ K (P.coeff d)) ≤ 1 := by
    rw [O.valuation_le_one_iff]
    simp
  have h2 : O.valuation (∏ i, y i ^ d i) ≤ B ^ N := by
    rw [map_prod]
    calc ∏ i, O.valuation (y i ^ d i) ≤ ∏ i, B ^ d i :=
          Finset.prod_le_prod fun i _ => by rw [map_pow]; exact pow_le_pow_left' (hy i) _
      _ = B ^ ∑ i, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ B ^ N := by
          refine pow_le_pow_right' hB ?_
          have := MvPolynomial.le_totalDegree hd
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
          omega
  calc _ ≤ 1 * B ^ N := mul_le_mul' h1 h2
    _ = B ^ N := one_mul _

theorem eval_homogeneous_mul_2 {K : Type} [Field K] {N e : ℕ} (P : MvPolynomial (Fin N) ℤ)
    (hP : P.IsHomogeneous e) (c : K) (y : Fin N → K) :
    aeval (fun i => c * y i) P = c ^ e * aeval y P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have exists_weighted_homogeneous_monic_relation := hP (MvPolynomial.mem_support_iff.mp hd)
  have : ∑ i, d i = e := by
    rw [← exists_weighted_homogeneous_monic_relation, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp
  rw [this]
  ring

theorem rational_eval_of_projective_valuation {K : Type} [Field K] [CharZero K] {n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : aeval τ H ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  apply hH
  apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
  rw [map_zero]
  exact hτ (h.trans (map_zero _).symm)

theorem aeval_mem_of_integral_coeffs {F K : Type} [Field F] [Field K] [Algebra F K] {n : ℕ} (y : Fin n → K)
    (p : MvPolynomial (Fin n) F) : aeval y p ∈ Algebra.adjoin F (Set.range y) := by
  rw [← MvPolynomial.aeval_range]
  exact ⟨p, rfl⟩

abbrev residue_lie_word_functional {M : ℕ} (X : EquivariantResidueModel M) : Mie_100 X.n where
  K := X.K
  τ := X.x ∘ X.T
  D := X.D
  basis := X.basis
  dual := fun i j => X.dual i j
  fg := by
    classical
    exact ⟨Finset.univ.image X.x, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact X.top⟩

theorem residue_value_eq {M : ℕ} (X : EquivariantResidueModel M) (u : Fin X.n → X.K) :
    X.hilbert_growth_and_card_bound u = PolynomialLinearAlgebra_1.derivation_height (⇑(residue_lie_word_functional X).D) u := by
  unfold EquivariantResidueModel.hilbert_growth_and_card_bound PolynomialLinearAlgebra_1.derivation_height
  rw [← Matrix.det_transpose]
  rfl

theorem exists_balanced_affine_rescaling {M : ℕ} (X : EquivariantResidueModel M) (O : ValuationSubring X.K) :
    ∃ b, X.x b ≠ 0 ∧ ∀ i, X.x i / X.x b ∈ O := by
  obtain ⟨b, hb⟩ := Finite.exists_max (fun k => O.valuation (X.x k))
  have hb1 : 1 ≤ O.valuation (X.x b) := by simpa [X.one] using hb 0
  have analytic_polynomial_condition_of_special_linear : X.x b ≠ 0 := by
    intro h
    rw [h, map_zero] at hb1
    exact absurd hb1 (not_le.mpr zero_lt_one)
  refine ⟨b, analytic_polynomial_condition_of_special_linear, fun i => (O.valuation_le_one_iff _).mp ?_⟩
  rw [map_div₀]
  exact div_le_one_of_le₀ (hb i) zero_le

theorem valuation_mul_filtration_le {K : Type} [Field K] (O : ValuationSubring K) (c f filtration_height_data V : K) (m i : ℕ)
    (hxb : filtration_height_data ≠ 0) (hV : V ≠ 0) (hF : f / (filtration_height_data ^ i * V ^ m) ∈ O) (W : O.ValueGroup)
    (h1 : O.valuation (c * filtration_height_data) ≤ W) (h2 : O.valuation (c * V) ≤ W) :
    O.valuation (c ^ (m + i) * f) ≤ W ^ (m + i) := by
  have : c ^ (m + i) * f = f / (filtration_height_data ^ i * V ^ m) * ((c * filtration_height_data) ^ i * (c * V) ^ m) := by
    field_simp
    ring
  rw [this, map_mul, map_mul, map_pow, map_pow]
  calc _ ≤ 1 * (W ^ i * W ^ m) :=
        mul_le_mul' ((O.valuation_le_one_iff _).mpr hF)
          (mul_le_mul' (pow_le_pow_left' h1 i) (pow_le_pow_left' h2 m))
    _ = W ^ (m + i) := by rw [one_mul, ← pow_add, add_comm]

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) (hg : g ≤ g') :
    Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem alg_111 {K : Type} [CommRing K] {n : ℕ} {y : Fin n → K} {x : K} {g g' : ℕ}
    (h : Alg_102 g y x) (hg : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, effective_form_bound_mono hb hg, hz⟩

theorem combine_iterate_bounds {G G' : ℕ → ℕ} (h : Lift G G') (g e : ℕ) (he : e ≤ g) :
    G (g + 1) * (e + 2) ≤ G' g := by
  obtain ⟨⟨hmono, hG⟩, exists_strip_exp_power⟩ := h
  have has_independent_restrictions : ∀ b, b + 2 ≤ G b := fun b =>
    le_trans (Nat.le_self_pow (by omega) _) (hG b)
  have hsq : ∀ b, b * b ≤ G b := fun b => by
    have := hG b
    calc b * b ≤ (b + 2) ^ 2 := by nlinarith
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := this
  have h_loc_11490 : ∀ k b, b ≤ G^[k] b := by
    intro k
    induction k with
    | zero => intro b; rfl
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans ((Nat.le_add_right _ 2).trans (has_independent_restrictions _))
  have h_monic_17 : ∀ k a b, a ≤ b → G^[k] a ≤ G^[k] b := fun k => (hmono.iterate k)
  set y := G (G g)
  have h1 : G (g + 1) ≤ y := hmono ((Nat.le_add_right _ 1).trans (by have := has_independent_restrictions g; omega))
  have h2 : e + 2 ≤ y := by
    have := has_independent_restrictions g
    have := has_independent_restrictions (G g)
    have := hmono (show g ≤ G g by omega)
    omega
  have h3 : y * y ≤ G^[3] g := by
    have := hsq y
    simpa [Function.iterate_succ_apply', y] using this
  have h4 : G^[3] g ≤ G^[99] g := by
    have := h_loc_11490 96 (G^[3] g)
    rwa [← Function.iterate_add_apply] at this
  calc G (g + 1) * (e + 2) ≤ y * y := Nat.mul_le_mul h1 h2
    _ ≤ G' g := h3.trans (h4.trans (exists_strip_exp_power g))

section finite

variable {M : ℕ} (X : EquivariantResidueModel M) (q : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K))
  (v : Valuation X.K (WithZero (Multiplicative ℤ))) (R block_fractional_action : Subalgebra ℚ X.K)
  (hq : Prime q) (hind : AlgebraicIndependent (⊥ : IntermediateField ℚ X.K) (X.x ∘ X.T))
  (hR : ∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K),
    ¬ q ∣ b ∧ x * aeval (X.x ∘ X.T) b = aeval (X.x ∘ X.T) a)
  (hB : ∀ x, x ∈ block_fractional_action ↔ IsIntegral R x) (h_loc_12674 : ∀ b ∈ block_fractional_action, v b ≤ 1)
include hq hind hR hB h_loc_12674

theorem pow_mul_aeval_mem_graded (p : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K)) :
    aeval (X.x ∘ X.T) p ∈ v.valuationSubring ∧
      (¬ q ∣ p → (aeval (X.x ∘ X.T) p)⁻¹ ∈ v.valuationSubring) := by
  have h_loc_13832 : ∀ x ∈ R, v x ≤ 1 := fun x hx =>
    h_loc_12674 x ((hB x).mpr (isIntegral_algebraMap (x := (⟨x, hx⟩ : R))))
  refine ⟨(v.mem_valuationSubring_iff _).mpr (h_loc_13832 _ ((hR _).mpr ⟨p, 1, hq.not_dvd_one, by simp⟩)),
    fun hp => (v.mem_valuationSubring_iff _).mpr (h_loc_13832 _ ((hR _).mpr ⟨1, p, hp, ?_⟩))⟩
  have hp0 : p ≠ 0 := by rintro rfl; exact hp (dvd_zero q)
  have : aeval (X.x ∘ X.T) p ≠ 0 := fun h => hp0 (hind (h.trans (map_zero _).symm))
  simp [this]

theorem has_deriv_at_weighted_integral (j : Fin X.n)
    (hD : ∀ y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ v.valuationSubring)
    (a : X.K) (ha : a ∈ block_fractional_action) : X.D j a ∈ v.valuationSubring := by
  classical
  obtain ⟨p, projection_intertwines_matrix, hpa⟩ := (hB a).mp ha
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ k, ∃ α β : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K),
      ¬ q ∣ β ∧ (p.coeff k : X.K) * aeval (X.x ∘ X.T) β = aeval (X.x ∘ X.T) α :=
    fun k => (hR _).mp (p.coeff k).2
  choose α β hβ hαβ using co_mul_vec_eq_map_of_real_mul_vec
  set S := ∏ k ∈ Finset.range (p.natDegree + 1), β k with h_loc_17124
  have hS : ¬ q ∣ S := by
    rw [hq.dvd_finsetProd_iff]
    rintro ⟨k, -, hk⟩
    exact hβ k hk
  set A := Algebra.adjoin (⊥ : IntermediateField ℚ X.K) (Set.range (X.x ∘ X.T))
  have h_loc_12459 : aeval (X.x ∘ X.T) S ∈ A := aeval_mem_of_integral_coeffs _ _
  have hc : ∀ k, aeval (X.x ∘ X.T) S * (p.coeff k : X.K) ∈ A := by
    intro k
    by_cases hk : k ∈ Finset.range (p.natDegree + 1)
    · have : aeval (X.x ∘ X.T) S * (p.coeff k : X.K) = aeval (X.x ∘ X.T) (α k) *
          aeval (X.x ∘ X.T) (∏ l ∈ (Finset.range (p.natDegree + 1)).erase k, β l) := by
        rw [← hαβ k, h_loc_17124, ← Finset.mul_prod_erase _ _ hk, map_mul]
        ring
      rw [this]
      exact A.mul_mem (aeval_mem_of_integral_coeffs _ _)
        (aeval_mem_of_integral_coeffs _ _)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hk; omega)]
      simp
  have hint : IsIntegral (ring (X.x ∘ X.T)) (aeval (X.x ∘ X.T) S * a) :=
    is_integral_generated_ring _ _ (root_valuation_of_coeff_bounds R A a _ p projection_intertwines_matrix hpa h_loc_12459 hc)
  have h_loc_3408 : IsIntegral (ring (X.x ∘ X.T)) (aeval (X.x ∘ X.T) S) :=
    is_integral_generated_ring _ _ (isIntegral_algebraMap (x := (⟨_, h_loc_12459⟩ : A)))
  have h1 := hD _ hint
  have h2 := hD _ h_loc_3408
  obtain ⟨-, h_mem_537⟩ := pow_mul_aeval_mem_graded X q v R block_fractional_action hq hind hR hB h_loc_12674 S
  have h_mem_537 := h_mem_537 hS
  have h_mem_745 : a ∈ v.valuationSubring := (v.mem_valuationSubring_iff _).mpr (h_loc_12674 a ha)
  have hS0 : S ≠ 0 := by rintro h; exact hS (h ▸ dvd_zero q)
  have h_le_6533 : aeval (X.x ∘ X.T) S ≠ 0 := fun h => hS0 (hind (h.trans (map_zero _).symm))
  have : X.D j a = (aeval (X.x ∘ X.T) S)⁻¹ * (X.D j (aeval (X.x ∘ X.T) S * a) -
      a * X.D j (aeval (X.x ∘ X.T) S)) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [this]
  exact mul_mem h_mem_537 (sub_mem h1 (mul_mem h_mem_745 h2))

theorem deriv_unit_mem_valuation_subring (j : Fin X.n)
    (hD : ∀ y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ v.valuationSubring)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ block_fractional_action, ∃ b ∈ block_fractional_action, v b = 1 ∧ x * b = a)
    (w : X.K) (hw : v w = 1) : X.D j w ∈ v.valuationSubring := by
  obtain ⟨a, ha, b, hb, hvb, hwb⟩ := hunit w hw
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at hvb
    exact zero_ne_one hvb
  have h_le_7192 : b⁻¹ ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, hvb, inv_one]
  have h_loc_8144 : w ∈ v.valuationSubring := (v.mem_valuationSubring_iff _).mpr hw.le
  have h1 := has_deriv_at_weighted_integral X q v R block_fractional_action hq hind hR hB h_loc_12674 j hD a ha
  have h2 := has_deriv_at_weighted_integral X q v R block_fractional_action hq hind hR hB h_loc_12674 j hD b hb
  have : X.D j w = b⁻¹ * (X.D j a - w * X.D j b) := by
    rw [← hwb, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [this]
  exact mul_mem h_le_7192 (sub_mem h1 (mul_mem h_loc_8144 h2))

theorem valuation_deriv_unit_family
    (hD : ∀ j y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ v.valuationSubring)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ block_fractional_action, ∃ b ∈ block_fractional_action, v b = 1 ∧ x * b = a)
    (u : Fin X.n → X.K) (hu : ∀ l, v.valuationSubring.valuation (u l) = 1) :
    PolynomialLinearAlgebra_1.derivation_height (⇑X.D) u ∈ v.valuationSubring := by
  apply two_sided_phase_product_identity
  intro a l
  simp only [Matrix.of_apply]
  have hvu : v (u l) = 1 := by
    have := (v.isEquiv_valuation_valuationSubring.eq_iff (r := u l) (s := 1)).mpr
      (by rw [hu, map_one])
    rwa [map_one] at this
  rw [div_eq_mul_inv]
  refine mul_mem (deriv_unit_mem_valuation_subring X q v R block_fractional_action hq hind hR hB h_loc_12674 a (hD a) hunit (u l) hvu) ?_
  rw [Valuation.mem_valuationSubring_iff, map_inv₀, hvu, inv_one]

end finite

section core

variable {M r : ℕ} (X : EquivariantResidueModel M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (eventually_eq_of_equal_invariants : Fin r) (E : ℕ)
  (HomogeneousPowerLift Hc : MvPolynomial (Fin X.n) ℤ)

abbrev den : X.K :=
  aeval (X.x ∘ X.T) HomogeneousPowerLift * aeval (X.x ∘ X.T) Hc ^ (E + 1) * aeval X.x (B eventually_eq_of_equal_invariants)

theorem homogeneous_eval_normalize_1 (hE : (B eventually_eq_of_equal_invariants).IsHomogeneous E) (b : Fin (M + 1)) (hb : X.x b ≠ 0) :
    aeval X.x (B eventually_eq_of_equal_invariants) = X.x b ^ E * aeval (fun i => X.x i / X.x b) (B eventually_eq_of_equal_invariants) := by
  conv_lhs => rw [show X.x = fun i => X.x b * (X.x i / X.x b) from funext fun i => by field_simp]
  exact eval_homogeneous_mul_2 _ hE _ _

theorem exists_quartic_duplication_matrix (hE : (B eventually_eq_of_equal_invariants).IsHomogeneous E) (O : ValuationSubring X.K) (height_ratio_le : IsDivisorial_1 X.n O)
    (W : O.ValueGroup) (h_loc_19585 : O.valuation (aeval (X.x ∘ X.T) HomogeneousPowerLift) ≤ W)
    (hAx : ∀ k, O.valuation (aeval (X.x ∘ X.T) Hc * X.x k) ≤ W)
    (h_le_1258 : ∀ b u, X.x b ≠ 0 → (∀ k, X.x k / X.x b ∈ O) → X.hilbert_growth_and_card_bound u ≠ 0 →
      ((∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1) →
        ∀ l, O.valuation (u l) = 1) → O.valuation (den X B eventually_eq_of_equal_invariants E HomogeneousPowerLift Hc * X.hilbert_growth_and_card_bound u) ≤ W ^ (E + 2))
    (m i : ℕ) (f : X.K) (hf : X.Wei_100 B m i f) :
    O.valuation (den X B eventually_eq_of_equal_invariants E HomogeneousPowerLift Hc ^ (m + i) * f) ≤ (W ^ (E + 2)) ^ (m + i) := by
  obtain ⟨b, analytic_polynomial_condition_of_special_linear, hbO⟩ := exists_balanced_affine_rescaling X O
  obtain ⟨u, hu0, hF, h_loc_2874⟩ := hf O b height_ratio_le analytic_polynomial_condition_of_special_linear hbO
  refine valuation_mul_filtration_le O _ f (X.x b) (X.hilbert_growth_and_card_bound u) m i analytic_polynomial_condition_of_special_linear hu0 hF _ ?_ (h_le_1258 b u analytic_polynomial_condition_of_special_linear hbO hu0 h_loc_2874)
  have hβ : O.valuation (aeval (fun i => X.x i / X.x b) (B eventually_eq_of_equal_invariants)) ≤ 1 := by
    have := valuation_aeval_le_pow_total_degree_1 O (fun i => X.x i / X.x b) (B eventually_eq_of_equal_invariants) _ le_rfl 1 le_rfl
      (fun i => (O.valuation_le_one_iff _).mpr (hbO i))
    rwa [one_pow] at this
  have : den X B eventually_eq_of_equal_invariants E HomogeneousPowerLift Hc * X.x b = aeval (X.x ∘ X.T) HomogeneousPowerLift *
      (aeval (X.x ∘ X.T) Hc * X.x b) ^ (E + 1) * aeval (fun i => X.x i / X.x b) (B eventually_eq_of_equal_invariants) := by
    rw [den, homogeneous_eval_normalize_1 X B eventually_eq_of_equal_invariants E hE b analytic_polynomial_condition_of_special_linear]
    ring
  rw [this, map_mul, map_mul, map_pow]
  calc _ ≤ W * W ^ (E + 1) * 1 := mul_le_mul' (mul_le_mul' h_loc_19585 (pow_le_pow_left' (hAx b) _)) hβ
    _ = W ^ (E + 2) := by rw [mul_one, ← pow_succ']

theorem homogeneous_chart_evaluation (hE : (B eventually_eq_of_equal_invariants).IsHomogeneous E) (b : Fin (M + 1)) (hb : X.x b ≠ 0) :
    den X B eventually_eq_of_equal_invariants E HomogeneousPowerLift Hc = aeval (X.x ∘ X.T) HomogeneousPowerLift * aeval (X.x ∘ X.T) Hc *
      (aeval (X.x ∘ X.T) Hc * X.x b) ^ E * aeval (fun i => X.x i / X.x b) (B eventually_eq_of_equal_invariants) := by
  rw [den, homogeneous_eval_normalize_1 X B eventually_eq_of_equal_invariants E hE b hb]
  ring

end core

end number_field_subextension_bound_1

theorem number_field_subextension_bound_1 : number_field_extension_property_28 := by
  intro pole divisor G G' hlift h_arg_8183 bound clear g M r B e X hlo_122 hX hB
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ := hB
  have hM : M ≤ g := by have := hlo_122.1; omega
  have hind : AlgebraicIndependent ℚ (X.x ∘ X.T) := X.basis.1
  have hn : X.n ≤ M + 1 := by
    have hT : Function.Injective X.T := Function.Injective.of_comp hind.injective
    simpa using Fintype.card_le_of_injective X.T hT
  have h_loc_24668 : polynomial_direction_condition_1 (g + 1) (number_field_subextension_bound_1.residue_lie_word_functional X).τ :=
    ⟨hind, by omega, M + 1, by omega, X.x,
      fun l => number_field_subextension_bound_1.alg_111 (hX l) (by omega), X.top⟩
  obtain ⟨HomogeneousPowerLift, h_loc_3019, h_arg_11542, h_loc_19585⟩ := (bound (g + 1) X.n (number_field_subextension_bound_1.residue_lie_word_functional X) h_loc_24668).1
  obtain ⟨Hc, h_le_4751, h_le_4716, -, h_loc_1738⟩ := clear (g + 1) X.n (by omega)
  have h_ne_zero_772 : B eventually_eq_of_equal_invariants ≠ 0 := by
    rintro h
    rw [h, map_zero] at hj0
    exact hj0 rfl
  have hE := (hlo_122.2.1 eventually_eq_of_equal_invariants).1
  have h_le_943 : e eventually_eq_of_equal_invariants ≤ g := by
    rw [← hE.totalDegree h_ne_zero_772]
    exact (hlo_122.2.1 eventually_eq_of_equal_invariants).2.1
  set E := e eventually_eq_of_equal_invariants with h_loc_18443
  have h_ne_zero_861 : aeval (X.x ∘ X.T) Hc ≠ 0 := number_field_subextension_bound_1.rational_eval_of_projective_valuation hind h_le_4751
  refine ⟨number_field_subextension_bound_1.den X B eventually_eq_of_equal_invariants E HomogeneousPowerLift Hc, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (number_field_subextension_bound_1.rational_eval_of_projective_valuation hind h_loc_3019) (pow_ne_zero _ h_ne_zero_861)) hj0
  intro m i f hf
  refine ⟨?_, ?_⟩
  · by_contra hni
    have hle_123 : IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) (X.x ∘ X.T) := by
      refine ⟨hind.extendScalars _, fun s hs hsub => X.basis.2 s ?_ hsub⟩
      exact hs.restrictScalars (algebraMap ℚ (⊥ : IntermediateField ℚ X.K)).injective
    have hfg : (⊤ : IntermediateField (⊥ : IntermediateField ℚ X.K) X.K).FG := by
      apply IntermediateField.FG.of_restrictScalars (K := ℚ)
      rw [IntermediateField.restrictScalars_top]
      exact (number_field_subextension_bound_1.residue_lie_word_functional X).fg
    obtain ⟨q, v, R, block_fractional_action, -, hq, h_lt_581, h_le_85, hR, hB1, -, h_loc_12674, hunit⟩ :=
      pole X.K ⊥ hfg X.n (X.x ∘ X.T) hle_123 _ (fun h => hni (number_field_subextension_bound_1.is_integral_generated_ring _ _ h))
    have heq := v.isEquiv_valuation_valuationSubring
    set ι := algebraMap ℚ (⊥ : IntermediateField ℚ X.K) with h_arg_7691
    have h_loc_21911 : Function.Surjective ι := fun w =>
      ⟨IntermediateField.botEquiv ℚ X.K w, by
        rw [h_arg_7691, ← IntermediateField.botEquiv_symm, AlgEquiv.symm_apply_apply]⟩
    have hψ : Function.Bijective (MvPolynomial.map (σ := Fin X.n) ι) :=
      ⟨MvPolynomial.map_injective _ ι.injective, MvPolynomial.map_surjective _ h_loc_21911⟩
    set h_loc_5319 := RingEquiv.ofBijective _ hψ
    obtain ⟨q', rfl⟩ := hψ.2 q
    have hq' : Prime q' := (MulEquiv.prime_iff h_loc_5319).mp hq
    have h_loc_9456 : ∀ p : MvPolynomial (Fin X.n) ℚ,
        aeval (X.x ∘ X.T) (MvPolynomial.map ι p) = aeval (X.x ∘ X.T) p := fun p =>
      MvPolynomial.aeval_map_algebraMap _ _ _
    have hnd : ∀ c, ¬ q' ∣ c → ¬ MvPolynomial.map ι q' ∣ MvPolynomial.map ι c := by
      intro c hc h
      apply hc
      have := map_dvd h_loc_5319.symm h
      rwa [show MvPolynomial.map ι q' = h_loc_5319 q' from rfl, show MvPolynomial.map ι c = h_loc_5319 c from rfl,
        RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at this
    have projection_intertwines_matrix := fun p => number_field_subextension_bound_1.pow_mul_aeval_mem_graded X _ v R block_fractional_action hq hle_123.1 hR hB1 h_loc_12674 p
    set O := v.valuationSubring
    have h_loc_25075 : ∀ k, (X.x ∘ X.T) k ∈ O := fun k => by simpa using (projection_intertwines_matrix (MvPolynomial.X k)).1
    have hcont : rationals_and_tuple_mem_valuation_subring O (X.x ∘ X.T) := ⟨fun r' => by
      simpa using (projection_intertwines_matrix (MvPolynomial.C (ι r'))).1, h_loc_25075⟩
    have h_loc_9500 : ∀ c, ¬ q' ∣ c → O.valuation (aeval (X.x ∘ X.T) c) = 1 := by
      intro c hc
      obtain ⟨h1, h2⟩ := projection_intertwines_matrix (MvPolynomial.map ι c)
      have h2 := h2 (hnd c hc)
      rw [h_loc_9456] at h1 h2
      rw [← O.valuation_le_one_iff] at h1 h2
      rw [map_inv₀] at h2
      have hc0 : c ≠ 0 := by rintro rfl; exact hc (dvd_zero _)
      have hx0 : aeval (X.x ∘ X.T) c ≠ 0 := fun h => hc0 (hind (h.trans (map_zero _).symm))
      exact le_antisymm h1 ((inv_le_one₀ ((Valuation.pos_iff _).mpr hx0)).mp h2)
    have h_lt_1206 : O.valuation (aeval (X.x ∘ X.T) q') < 1 := by
      rw [← h_loc_9456]
      have := (heq.lt_iff_lt (x := aeval (X.x ∘ X.T) (MvPolynomial.map ι q')) (y := 1)).mp
        (by rwa [map_one])
      rwa [map_one] at this
    obtain ⟨h_loc_13384, h_arg_2177⟩ := (divisor X.n (number_field_subextension_bound_1.residue_lie_word_functional X) O).1 q' hq' hcont h_lt_1206 h_loc_9500
    have h_loc_24479 := (divisor X.n (number_field_subextension_bound_1.residue_lie_word_functional X) O).2.2
    have h_le_3549 : ∀ k, O.valuation ((X.x ∘ X.T) k) ≤ 1 := fun k =>
      (O.valuation_le_one_iff _).mpr (h_loc_25075 k)
    have h_loc_12835 : O.valuation (aeval (X.x ∘ X.T) HomogeneousPowerLift) ≤ 1 := by
      simpa using number_field_subextension_bound_1.valuation_aeval_le_pow_total_degree_1 O _ HomogeneousPowerLift _ le_rfl 1 le_rfl h_le_3549
    have hA1 : O.valuation (aeval (X.x ∘ X.T) Hc) ≤ 1 := by
      simpa using number_field_subextension_bound_1.valuation_aeval_le_pow_total_degree_1 O _ Hc _ le_rfl 1 le_rfl h_le_3549
    have hAx : ∀ k, O.valuation (aeval (X.x ∘ X.T) Hc * X.x k) ≤ 1 := fun k => by
      simpa using h_loc_1738 (number_field_subextension_bound_1.residue_lie_word_functional X) O (X.x k)
        (number_field_subextension_bound_1.alg_111 (hX k) (by omega)) 1 le_rfl h_le_3549
    have key := number_field_subextension_bound_1.exists_quartic_duplication_matrix X B eventually_eq_of_equal_invariants E HomogeneousPowerLift Hc hE O h_loc_13384 1 h_loc_12835 hAx ?_ m i f hf
    · rw [one_pow, one_pow, O.valuation_le_one_iff] at key
      exact absurd ((v.mem_valuationSubring_iff _).mp key) (not_le.mpr h_lt_581)
    intro b u analytic_polynomial_condition_of_special_linear hbO hu0 h_loc_2874
    rw [one_pow, number_field_subextension_bound_1.residue_value_eq]
    have hβ : O.valuation (aeval (fun i => X.x i / X.x b) (B eventually_eq_of_equal_invariants)) ≤ 1 := by
      simpa using number_field_subextension_bound_1.valuation_aeval_le_pow_total_degree_1 O (fun i => X.x i / X.x b) (B eventually_eq_of_equal_invariants) _ le_rfl 1 le_rfl
        (fun i => (O.valuation_le_one_iff _).mpr (hbO i))
    have hden := number_field_subextension_bound_1.homogeneous_chart_evaluation X B eventually_eq_of_equal_invariants E HomogeneousPowerLift Hc hE b analytic_polynomial_condition_of_special_linear
    rw [hden]
    set A := aeval (X.x ∘ X.T) Hc
    set β := aeval (fun i => X.x i / X.x b) (B eventually_eq_of_equal_invariants)
    set V := PolynomialLinearAlgebra_1.derivation_height (⇑(number_field_subextension_bound_1.residue_lie_word_functional X).D) u
    by_cases hdvd : q' ∣ MvPolynomial.map (algebraMap ℤ ℚ) HomogeneousPowerLift
    · obtain ⟨r', hr'⟩ := hdvd
      have h_loc_24517 : aeval (X.x ∘ X.T) HomogeneousPowerLift = aeval (X.x ∘ X.T) q' * aeval (X.x ∘ X.T) r' := by
        rw [← MvPolynomial.aeval_map_algebraMap ℚ, hr', map_mul]
      have h_mem_238 : O.valuation (aeval (X.x ∘ X.T) r') ≤ 1 := by
        rw [O.valuation_le_one_iff, ← h_loc_9456]
        exact (projection_intertwines_matrix _).1
      have hqv : O.valuation (aeval (X.x ∘ X.T) q' * V) ≤ 1 :=
        (O.valuation_le_one_iff _).mpr (h_arg_2177 u)
      have : aeval (X.x ∘ X.T) HomogeneousPowerLift * A * (A * X.x b) ^ E * β * V =
          aeval (X.x ∘ X.T) q' * V * aeval (X.x ∘ X.T) r' * A * (A * X.x b) ^ E * β := by
        rw [h_loc_24517]
        ring
      rw [this, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow]
      calc _ ≤ 1 * 1 * 1 * 1 ^ E * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hqv h_mem_238) hA1)
              (pow_le_pow_left' (hAx b) _)) hβ
        _ = 1 := by simp
    · have hu1 : O.valuation (aeval (X.x ∘ X.T) HomogeneousPowerLift) = 1 := by
        rw [← MvPolynomial.aeval_map_algebraMap ℚ]
        exact h_loc_9500 _ hdvd
      have hD : ∀ j y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ O := fun j y hy =>
        h_loc_19585 O hcont hu1 y hy j
      have hreg := number_field_subextension_bound_1.valuation_deriv_unit_family X _ v R block_fractional_action hq hle_123.1 hR hB1 h_loc_12674 hD hunit
      by_cases hc : ∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1
      · have wed_100 : O.valuation V ≤ 1 := (O.valuation_le_one_iff _).mpr (hreg u (h_loc_2874 hc))
        rw [map_mul, map_mul, map_mul, map_mul, map_pow]
        calc _ ≤ 1 * 1 * 1 ^ E * 1 * 1 :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' h_loc_12835 hA1)
                (pow_le_pow_left' (hAx b) _)) hβ) wed_100
          _ = 1 := by simp
      · push Not at hc
        have h_lt_1211 : O.valuation β < 1 := lt_of_le_of_ne hβ (hc eventually_eq_of_equal_invariants)
        have uniformizer_ne_zero_1 : (A * X.x b) ^ E * β ≠ 0 := by
          have : (A * X.x b) ^ E * β = A ^ E * aeval X.x (B eventually_eq_of_equal_invariants) := by
            rw [number_field_subextension_bound_1.homogeneous_eval_normalize_1 X B eventually_eq_of_equal_invariants E hE b analytic_polynomial_condition_of_special_linear]
            ring
          rw [this]
          exact mul_ne_zero (pow_ne_zero _ h_ne_zero_861) hj0
        have h_lt_814 : O.valuation ((A * X.x b) ^ E * β) < 1 := by
          rw [map_mul, map_pow]
          calc _ ≤ 1 ^ E * O.valuation β := mul_le_mul' (pow_le_pow_left' (hAx b) _) le_rfl
            _ < 1 := by rw [one_pow, one_mul]; exact h_lt_1211
        obtain ⟨u₀, h_mem_1062, hle⟩ := h_loc_24479 _ uniformizer_ne_zero_1 h_loc_13384 h_lt_814
        have h2 : O.valuation ((A * X.x b) ^ E * β * V) ≤ 1 := by
          refine (hle u).trans ?_
          rw [pow_one]
          exact (O.valuation_le_one_iff _).mpr (hreg u₀ h_mem_1062)
        have : aeval (X.x ∘ X.T) HomogeneousPowerLift * A * (A * X.x b) ^ E * β * V =
            aeval (X.x ∘ X.T) HomogeneousPowerLift * A * ((A * X.x b) ^ E * β * V) := by ring
        rw [this, map_mul, map_mul]
        calc _ ≤ 1 * 1 * 1 := mul_le_mul' (mul_le_mul' h_loc_12835 hA1) h2
          _ = 1 := by simp
  · intro l O hO
    obtain ⟨⟨-, hz⟩, h_le_1280, -⟩ := hO 0
    have h_le_4907 : (X.x ∘ X.T) l ≠ 0 := by
      intro h
      exact (hind.transcendental l).ne_zero h
    have h_loc_16258 : 1 < O.valuation ((X.x ∘ X.T) l) := by
      rw [Function.update_self, map_inv₀] at h_le_1280
      exact (inv_lt_one₀ ((Valuation.pos_iff _).mpr h_le_4907)).mp h_le_1280
    have h_loc_11977 : ∀ k, O.valuation ((X.x ∘ X.T) k) ≤ O.valuation ((X.x ∘ X.T) l) := by
      intro k
      by_cases hk : k = l
      · rw [hk]
      have := hz k
      rw [Function.update_of_ne hk] at this
      exact ((O.valuation_le_one_iff _).mpr this).trans h_loc_16258.le
    obtain ⟨h_loc_13384, h_arg_6811⟩ := (divisor X.n (number_field_subextension_bound_1.residue_lie_word_functional X) O).2.1 l hO
    set coordinate_scale_bound := O.valuation ((X.x ∘ X.T) l) with h_arg_655
    set N := G (g + 1) with h_loc_22791
    have h_le_7981 : 1 ≤ coordinate_scale_bound := h_loc_16258.le
    have h_le_2167 : O.valuation (aeval (X.x ∘ X.T) HomogeneousPowerLift) ≤ coordinate_scale_bound ^ N :=
      number_field_subextension_bound_1.valuation_aeval_le_pow_total_degree_1 O _ HomogeneousPowerLift N h_arg_11542.1 coordinate_scale_bound h_le_7981 h_loc_11977
    have hAB : O.valuation (aeval (X.x ∘ X.T) Hc) ≤ coordinate_scale_bound ^ N :=
      number_field_subextension_bound_1.valuation_aeval_le_pow_total_degree_1 O _ Hc N h_le_4716.1 coordinate_scale_bound h_le_7981 h_loc_11977
    have hAx : ∀ k, O.valuation (aeval (X.x ∘ X.T) Hc * X.x k) ≤ coordinate_scale_bound ^ N := fun k =>
      h_loc_1738 (number_field_subextension_bound_1.residue_lie_word_functional X) O (X.x k) (number_field_subextension_bound_1.alg_111 (hX k) (by omega))
        coordinate_scale_bound h_le_7981 h_loc_11977
    have key := number_field_subextension_bound_1.exists_quartic_duplication_matrix X B eventually_eq_of_equal_invariants E HomogeneousPowerLift Hc hE O h_loc_13384 (coordinate_scale_bound ^ N) h_le_2167 hAx ?_ m i f hf
    · rw [← O.valuation_le_one_iff, map_div₀, map_pow]
      refine div_le_one_of_le₀ (key.trans ?_) zero_le
      rw [← pow_mul, ← pow_mul, ← mul_assoc]
      refine pow_le_pow_right' h_le_7981 ?_
      have := number_field_subextension_bound_1.combine_iterate_bounds hlift g E h_le_943
      rw [← h_loc_22791] at this
      exact Nat.mul_le_mul_right _ this
    · intro b u analytic_polynomial_condition_of_special_linear hbO hu0 _
      have hvol : O.valuation (X.hilbert_growth_and_card_bound u) ≤ 1 := by
        rw [number_field_subextension_bound_1.residue_value_eq, O.valuation_le_one_iff]
        exact h_arg_6811 u
      have hβ : O.valuation (aeval (fun i => X.x i / X.x b) (B eventually_eq_of_equal_invariants)) ≤ 1 := by
        have := number_field_subextension_bound_1.valuation_aeval_le_pow_total_degree_1 O (fun i => X.x i / X.x b) (B eventually_eq_of_equal_invariants) _ le_rfl 1 le_rfl
          (fun i => (O.valuation_le_one_iff _).mpr (hbO i))
        rwa [one_pow] at this
      rw [number_field_subextension_bound_1.homogeneous_chart_evaluation X B eventually_eq_of_equal_invariants E HomogeneousPowerLift Hc hE b analytic_polynomial_condition_of_special_linear, map_mul, map_mul, map_mul, map_mul,
        map_pow]
      calc _ ≤ coordinate_scale_bound ^ N * coordinate_scale_bound ^ N * (coordinate_scale_bound ^ N) ^ E * 1 * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' h_le_2167 hAB)
              (pow_le_pow_left' (hAx b) _)) hβ) hvol
        _ = (coordinate_scale_bound ^ N) ^ (E + 2) := by rw [mul_one, mul_one, pow_add, mul_comm, sq]

end w_arith.Brody_1
