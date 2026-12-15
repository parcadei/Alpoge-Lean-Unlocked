import P.Closed_M25736

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Scheme

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 SmoothCurve_1 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace abs_bound_of_valuation

open w_arith.IntermediateFieldIndependence_2

section Ord

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

omit [IsCurveFunctionField k F] in
theorem valuation_eq_exp_neg_order (P : Place_1 k F) : P.valuation_pow_degree_le_of_total_degree_le 0 = 0 := by
  have h : P.valuation_index 0 = 0 := by
    unfold Place_1.valuation_index
    apply Nat.sSup_of_not_bddAbove
    rintro ⟨b, hb⟩
    have hm : b + 1 ∈ {n : ℕ | ∃ h : (0 : F) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} :=
      ⟨P.R.zero_mem, Ideal.zero_mem _⟩
    have := hb hm
    omega
  simp [Place_1.valuation_pow_degree_le_of_total_degree_le, h, P.R.zero_mem]

theorem neighborhood_condition_prod (hL : Bou_101) (P : Place_1 k F) : P.valuation_pow_degree_le_of_total_degree_le 1 = 0 := by
  simpa using hL.field_algebra_condition k F P 1 one_ne_zero

theorem valuation_exponent_inv_3 (hL : Bou_101) (P : Place_1 k F) {a : F} (ha : a ≠ 0) :
    P.valuation_pow_degree_le_of_total_degree_le a⁻¹ = -P.valuation_pow_degree_le_of_total_degree_le a := by
  have h := hL.intermediate_field_polynomial_condition_holds_6 k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, neighborhood_condition_prod hL] at h
  omega

theorem valuation_exponent_pow (hL : Bou_101) (P : Place_1 k F) {a : F} (ha : a ≠ 0) (n : ℕ) :
    P.valuation_pow_degree_le_of_total_degree_le (a ^ n) = n * P.valuation_pow_degree_le_of_total_degree_le a := by
  induction n with
  | zero => simp [neighborhood_condition_prod hL]
  | succ n ih =>
    rw [pow_succ, hL.intermediate_field_polynomial_condition_holds_6 k F P _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem valuation_base_change_of_order_one (hL : Bou_101) (P : Place_1 k F) (a : F) : a ∈ P.R ↔ P.finrank_le_sum_local_contributions 0 a :=
  hL.field_algebra_condition_4 k F P a

theorem place_bound_const_mul (hL : Bou_101) (P : Place_1 k F) {m n : ℤ} {a b : F} (ha : P.finrank_le_sum_local_contributions m a)
    (hb : P.finrank_le_sum_local_contributions n b) : P.finrank_le_sum_local_contributions (m + n) (a * b) := by
  rcases ha with ha | ha
  · left; simp [ha]
  rcases hb with hb | hb
  · left; simp [hb]
  by_cases ha0 : a = 0
  · left; simp [ha0]
  by_cases analytic_polynomial_condition_of_special_linear : b = 0
  · left; simp [analytic_polynomial_condition_of_special_linear]
  right
  rw [hL.intermediate_field_polynomial_condition_holds_6 k F P a b ha0 analytic_polynomial_condition_of_special_linear]
  omega

theorem local_contribution_add (hL : Bou_101) (P : Place_1 k F) {n : ℤ} {a b : F} (ha : P.finrank_le_sum_local_contributions n a)
    (hb : P.finrank_le_sum_local_contributions n b) : P.finrank_le_sum_local_contributions n (a + b) :=
  hL.to_add_valuation_1 k F P n a b ha hb

omit [IsCurveFunctionField k F] in
theorem place_order_antitone (P : Place_1 k F) {m n : ℤ} {a : F} (ha : P.finrank_le_sum_local_contributions m a) (h : n ≤ m) : P.finrank_le_sum_local_contributions n a := by
  rcases ha with ha | ha
  · exact Or.inl ha
  · exact Or.inr (le_trans h ha)

theorem constant_regular_at_place (hL : Bou_101) (P : Place_1 k F) (c : k) : P.finrank_le_sum_local_contributions 0 (algebraMap k F c) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · right; rw [hL.field_algebra_condition k F P c hc]

theorem local_bound_const_mul (hL : Bou_101) (P : Place_1 k F) {n : ℤ} (c : k) {a : F}
    (ha : P.finrank_le_sum_local_contributions n a) : P.finrank_le_sum_local_contributions n (algebraMap k F c * a) := by
  simpa using place_bound_const_mul hL P (constant_regular_at_place hL P c) ha

theorem local_bound_neg (hL : Bou_101) (P : Place_1 k F) {n : ℤ} {a : F} (ha : P.finrank_le_sum_local_contributions n a) :
    P.finrank_le_sum_local_contributions n (-a) := by
  have h := local_bound_const_mul hL P (-1) ha
  simpa using h

theorem local_bound_sub (hL : Bou_101) (P : Place_1 k F) {n : ℤ} {a b : F} (ha : P.finrank_le_sum_local_contributions n a)
    (hb : P.finrank_le_sum_local_contributions n b) : P.finrank_le_sum_local_contributions n (a - b) := by
  rw [sub_eq_add_neg]
  exact local_contribution_add hL P ha (local_bound_neg hL P hb)

theorem local_bound_sum (hL : Bou_101) (P : Place_1 k F) {n : ℤ} {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.finrank_le_sum_local_contributions n (f i)) : P.finrank_le_sum_local_contributions n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (P.finrank_le_sum_local_contributions n) (fun _ _ ha hb => local_contribution_add hL P ha hb) (Or.inl rfl) h

theorem one_add_ne_zero_and_order_zero (hL : Bou_101) (P : Place_1 k F) {t : F} (ht : P.finrank_le_sum_local_contributions 1 t) :
    1 + t ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (1 + t) = 0 := by
  have h1 : P.finrank_le_sum_local_contributions 0 (1 : F) := by simpa using constant_regular_at_place hL P (1 : k)
  have eva_108 : 1 + t ≠ 0 := by
    intro h0
    have ht' : t = -1 := by linear_combination h0
    rcases ht with ht | ht
    · rw [ht] at ht'; exact one_ne_zero (neg_eq_zero.mp ht'.symm)
    · rw [ht', show (-1 : F) = algebraMap k F (-1) by simp,
        hL.field_algebra_condition k F P (-1) (by simp)] at ht
      omega
  refine ⟨eva_108, ?_⟩
  have h0 : P.finrank_le_sum_local_contributions 0 (1 + t) := local_contribution_add hL P h1 (place_order_antitone P ht (by norm_num))
  rcases h0 with h0 | h0
  · exact absurd h0 eva_108
  by_contra hc
  have h2 : P.finrank_le_sum_local_contributions 1 (1 + t) := Or.inr (by omega)
  have h3 : P.finrank_le_sum_local_contributions 1 ((1 + t) - t) := local_bound_sub hL P h2 ht
  simp only [add_sub_cancel_right] at h3
  rcases h3 with h3 | h3
  · exact one_ne_zero h3
  · rw [neighborhood_condition_prod hL] at h3; omega

theorem inv_mem_of_residue_ne_zero (hL : Bou_101) (P : Place_1 k F) {a : F} (ha : a ≠ 0) (h : P.valuation_pow_degree_le_of_total_degree_le a = 0) :
    a⁻¹ ∈ P.R := by
  rw [valuation_base_change_of_order_one hL]
  right
  rw [valuation_exponent_inv_3 hL P ha, h]
  simp

theorem uniformizer_ne_constant_1 (hL : Bou_101) (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (c : k) :
    z ≠ algebraMap k F c := by
  rintro rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, valuation_eq_exp_neg_order] at hz; omega
  · rw [hL.field_algebra_condition k F P c hc] at hz; omega

theorem derivation_mem_local_ring (hL : Bou_101) (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1)
    (E : Derivation k F F) (hE : E z = 1) : ∀ f ∈ P.R, E f ∈ P.R := by
  have h := (hL.field_finset_condition k F P z (E.restrictScalars ℤ) 0 hz (by intro c; simp)).1
  intro f hf
  have := h.mpr (by simp [hE]) f hf
  simpa using this

theorem derivation_maps_square_into_maximal_ideal (hL : Bou_101) (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1)
    (E : Derivation k F F) (hE : E z = 1) {g : F} (hg : P.finrank_le_sum_local_contributions 2 g) : P.finrank_le_sum_local_contributions 1 (E g) := by
  by_cases hg0 : g = 0
  · left; simp [hg0]
  have h_loc_8439 : z ≠ 0 := by rintro rfl; rw [valuation_eq_exp_neg_order] at hz; omega
  set h := g / z ^ 2 with hh
  have hgh : g = z ^ 2 * h := by rw [hh]; field_simp
  have log_height_linear_family : h ∈ P.R := by
    rw [valuation_base_change_of_order_one hL]
    right
    rcases hg with hg | hg
    · exact absurd hg hg0
    rw [hh, div_eq_mul_inv, hL.intermediate_field_polynomial_condition_holds_6 k F P _ _ hg0 (inv_ne_zero (pow_ne_zero _ h_loc_8439)),
      valuation_exponent_inv_3 hL P (pow_ne_zero _ h_loc_8439), valuation_exponent_pow hL P h_loc_8439, hz]
    push_cast
    omega
  have h_loc_13119 : E h ∈ P.R := derivation_mem_local_ring hL P hz E hE h log_height_linear_family
  have h_loc_5672 : P.finrank_le_sum_local_contributions 1 z := Or.inr (le_of_eq hz.symm)
  have complex_function_pairing : E g = z * (algebraMap k F 2 * h + z * E h) := by
    rw [hgh, E.leibniz, E.leibniz_pow, hE]
    simp only [smul_eq_mul, map_ofNat]
    ring
  rw [complex_function_pairing]
  have h1 : P.finrank_le_sum_local_contributions 0 (algebraMap k F 2 * h + z * E h) := by
    refine local_contribution_add hL P (local_bound_const_mul hL P 2 ((valuation_base_change_of_order_one hL P h).mp log_height_linear_family)) ?_
    simpa using place_bound_const_mul hL P (place_order_antitone P h_loc_5672 (by norm_num)) ((valuation_base_change_of_order_one hL P _).mp h_loc_13119)
  simpa using place_bound_const_mul hL P h_loc_5672 h1

end Ord

section Lift

variable {F K₀ K : Type} [Field F] [NumberField F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F base_field] [Algebra K₀ K] [Algebra base_field K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F base_field K]

theorem base_field_is_algebraic_1 : Algebra.IsAlgebraic F base_field := by
  constructor
  intro x
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).tower_top F

theorem mem_span_of_valuation_tests (hS : Ari_101) (h_mem_1663 : SmoothCurve_1.IsFunctionField_1 F K₀)
    (hadj : IntermediateField.adjoin base_field (Set.range (algebraMap K₀ K)) = ⊤) (y : K) :
    y ∈ Submodule.span base_field (Set.range (algebraMap K₀ K)) := by
  have : Algebra.IsAlgebraic F base_field := base_field_is_algebraic_1
  have hP := (hS.algebra_condition F K₀ base_field K h_mem_1663 inferInstance hadj).1
  refine hP.out.inductionOn y ?_ ?_ ?_
  · intro m
    have : (IsScalarTower.toAlgHom F base_field K).toLinearMap m = m • (algebraMap K₀ K 1) := by
      simp [Algebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · intro s n hn
    rw [Algebra.smul_def]
    induction hn using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      exact Submodule.subset_span ⟨s * t, by simp⟩
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul a b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb
  · intro a b ha hb
    exact Submodule.add_mem _ ha hb

theorem coprime_curve_degree_criterion (W : ValuationSubring K₀) (hW : ∀ c : F, algebraMap F K₀ c ∈ W)
    (eva_108 : W ≠ ⊤) : ∃ P : Place_1 base_field K, P.R.comap (algebraMap K₀ K) = W := by
  have : Algebra.IsAlgebraic F base_field := base_field_is_algebraic_1
  set A := LocalSubring.map (algebraMap K₀ K) W.toLocalSubring with hA
  obtain ⟨B, hB⟩ := LocalSubring.exists_le_valuationSubring A
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  have h_mem_2342 : ∀ a ∈ W, algebraMap K₀ K a ∈ A.toSubring := by
    intro a ha
    rw [hA, LocalSubring.map_toSubring]
    exact Subring.mem_map.mpr ⟨a, ha, rfl⟩
  have h_loc_2541 : ∀ a ∈ W, algebraMap K₀ K a ∈ B := fun a ha => hle (h_mem_2342 a ha)
  have hcomap : B.comap (algebraMap K₀ K) = W := by
    ext a
    rw [ValuationSubring.mem_comap]
    refine ⟨fun ha => ?_, fun ha => h_loc_2541 a ha⟩
    by_contra h_loc_11090
    have ha0 : a ≠ 0 := by rintro rfl; exact h_loc_11090 W.zero_mem
    have hinv : a⁻¹ ∈ W := (W.mem_or_inv_mem a).resolve_left h_loc_11090
    have hu : IsUnit (Subring.inclusion hle ⟨_, h_mem_2342 _ hinv⟩) := by
      refine IsUnit.of_mul_eq_one ⟨algebraMap K₀ K a, ha⟩ ?_
      apply Subtype.ext
      simp [Subring.inclusion, map_inv₀, ha0]
    have := hloc
    obtain ⟨v, wed_100⟩ := (isUnit_of_map_unit (Subring.inclusion hle) _ hu).exists_right_inv
    have hv1 := congrArg Subtype.val wed_100
    simp only [Subring.coe_mul, Subring.coe_one, map_inv₀] at hv1
    have hv' : (v : K) = algebraMap K₀ K a :=
      ((inv_mul_eq_one₀ (by simpa using ha0)).mp hv1).symm
    have h_lt_65 : (v : K) ∈ Subring.map (algebraMap K₀ K) W.toLocalSubring.toSubring := by
      have h2 := v.2
      simp only [hA, LocalSubring.map_toSubring] at h2
      exact h2
    obtain ⟨x, hx, hxv⟩ := Subring.mem_map.mp h_lt_65
    rw [hv'] at hxv
    have hxa : x = a := (algebraMap K₀ K).injective hxv
    subst hxa
    exact h_loc_11090 hx
  have hF : ∀ c : F, algebraMap F K c ∈ B := fun c => by
    rw [IsScalarTower.algebraMap_apply F K₀ K]; exact h_loc_2541 _ (hW c)
  have hQ : ∀ c : base_field, algebraMap base_field K c ∈ B := by
    intro c
    obtain ⟨p, projection_intertwines_matrix, hp⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := F) c).isIntegral
    let g : F →+* B := (algebraMap F K).codRestrict B hF
    have hint : IsIntegral B (algebraMap base_field K c) := by
      refine ⟨p.map g, projection_intertwines_matrix.map g, ?_⟩
      rw [Polynomial.eval₂_map]
      have hg : (algebraMap B K).comp g = (algebraMap base_field K).comp (algebraMap F base_field) := by
        ext x
        simp [g, ← IsScalarTower.algebraMap_apply]
      rw [hg, ← Polynomial.hom_eval₂, hp, map_zero]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hy]
    exact y.2
  refine ⟨{ R := B, coefficient_map_eq := hQ, ne_top := fun h => eva_108 ?_ }, hcomap⟩
  rw [← hcomap, h]
  ext
  simp [ValuationSubring.mem_comap]

end Lift

section h_arg_12841

variable {F K₀ K : Type} [Field F] [NumberField F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F base_field] [Algebra K₀ K] [Algebra base_field K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F base_field K]

theorem etale_eval_mem_minimal_prime [Algebra.IsPushout F K₀ base_field K] (P : Place_1 base_field K)
    (hW : P.R.comap (algebraMap K₀ K) ≠ ⊤) (y : K)
    (hy : ∀ Q : Place_1 base_field K,
      Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) → y ∈ Q.R)
    (L : IntermediateField F base_field) [FiniteDimensional F L] {n : ℕ}
    (b : Module.Basis (Fin n) F L) (k' : Fin n → K₀)
    (hrep : y = ∑ i, algebraMap base_field K (b i : base_field) * algebraMap K₀ K (k' i)) :
    ∀ i, algebraMap K₀ K (k' i) ∈ P.R := by
  classical
  have : Algebra.IsAlgebraic F base_field := base_field_is_algebraic_1
  have : IsAlgClosure F base_field := IsAlgClosure.mk inferInstance inferInstance
  have : Normal F base_field := IsAlgClosure.normal F base_field
  have : Algebra.IsSeparable F L := Algebra.IsSeparable.of_integral F L
  let ψ : (L →ₐ[F] base_field) → (K →ₐ[F] K) := fun τ =>
    Algebra.pushoutDesc K (IsScalarTower.toAlgHom F K₀ K)
      ((IsScalarTower.toAlgHom F base_field K).comp (τ.liftNormal base_field)) (fun _ _ => mul_comm _ _)
  have h_loc_21136 : ∀ τ a, ψ τ (algebraMap K₀ K a) = algebraMap K₀ K a := fun τ a => by
    simp [ψ, Algebra.pushoutDesc_left]
  have h_loc_5539 : ∀ τ (c : base_field),
      ψ τ (algebraMap base_field K c) = algebraMap base_field K (τ.liftNormal base_field c) := by
    intro τ c
    simp [ψ, Algebra.pushoutDesc_right]
  have h_loc_4689 : ∀ τ (c : L), ψ τ (algebraMap base_field K (c : base_field)) = algebraMap base_field K (τ c) := by
    intro τ c
    rw [h_loc_5539]
    congr 1
    have := τ.liftNormal_commutes base_field c
    simpa using this
  have hmem : ∀ τ, ψ τ y ∈ P.R := by
    intro τ
    have hcomp : ((ψ τ : K →+* K)).comp (algebraMap K₀ K) = algebraMap K₀ K := by
      ext a; exact h_loc_21136 τ a
    let Q : Place_1 base_field K :=
      { R := P.R.comap (ψ τ : K →+* K)
        coefficient_map_eq := fun c => by
          rw [ValuationSubring.mem_comap]
          have := h_loc_5539 τ c
          simp only [RingHom.coe_coe] at this ⊢
          rw [this]
          exact P.coefficient_map_eq _
        ne_top := fun h => hW (by
          have h2 := congrArg (fun V => ValuationSubring.comap V (algebraMap K₀ K)) h
          simp only [ValuationSubring.comap_comap, hcomp] at h2
          rw [h2]
          ext
          simp [ValuationSubring.mem_comap]) }
    have hQ : Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) := by
      simp only [Q, ValuationSubring.comap_comap, hcomp]
    exact hy Q hQ
  have hψ : ∀ τ, ψ τ y = ∑ i, algebraMap base_field K (τ (b i)) * algebraMap K₀ K (k' i) := by
    intro τ
    rw [hrep, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, h_loc_4689, h_loc_21136]
  have hcard : Fintype.card (L →ₐ[F] base_field) = n := by
    rw [AlgHom.card F L base_field, Module.finrank_eq_card_basis b, Fintype.card_fin]
  let e : Fin n ≃ (L →ₐ[F] base_field) := (Fintype.equivFinOfCardEq hcard).symm
  let M := Algebra.embeddingsMatrixReindex F base_field (⇑b) e
  have dif_105 : IsUnit M.det := by
    have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two F base_field (⇑b) e
    have hd := Algebra.discr_not_zero_of_basis F b
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0, zero_pow two_ne_zero] at h
    exact hd ((map_eq_zero_iff _ (algebraMap F base_field).injective).mp h)
  let f := algebraMap base_field K
  let v : Fin n → K := fun i => algebraMap K₀ K (k' i)
  have wed_100 : Matrix.vecMul v (M.map f) = fun j => ψ (e j) y := by
    funext j
    rw [hψ]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, M, v, f,
      Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Algebra.embeddingsMatrix_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hinv : M.map f * (M⁻¹).map f = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv M dif_105,
      Matrix.map_one f (map_zero f) (map_one f)]
  have polynomial_span_condition_holds : v = Matrix.vecMul (Matrix.vecMul v (M.map f)) ((M⁻¹).map f) := by
    rw [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]
  intro i
  change v i ∈ P.R
  rw [polynomial_span_condition_holds, wed_100]
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
  exact sum_mem fun j _ => mul_mem (hmem (e j)) (P.coefficient_map_eq _)

theorem differential_cover_transform [Algebra.IsPushout F K₀ base_field K] (P : Place_1 base_field K)
    (hW : P.R.comap (algebraMap K₀ K) ≠ ⊤) (y : K)
    (hs : y ∈ Submodule.span base_field (Set.range (algebraMap K₀ K)))
    (hy : ∀ Q : Place_1 base_field K,
      Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) → y ∈ Q.R) :
    ∃ (n : ℕ) (β : Fin n → base_field) (k' : Fin n → K₀), (∀ i, algebraMap K₀ K (k' i) ∈ P.R) ∧
      y = ∑ i, algebraMap base_field K (β i) * algebraMap K₀ K (k' i) := by
  classical
  have : Algebra.IsAlgebraic F base_field := base_field_is_algebraic_1
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
  let L := IntermediateField.adjoin F (c.frange : Set base_field)
  have : FiniteDimensional F L := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have extension_size_le : ∀ j, c j ∈ L := by
    intro j
    by_cases h0 : c j = 0
    · rw [h0]; exact L.zero_mem
    · exact IntermediateField.subset_adjoin F _ (Finsupp.mem_frange.mpr ⟨h0, j, rfl⟩)
  let b := Module.finBasis F L
  let r : K₀ → Fin (Module.finrank F L) → F := fun j => b.repr ⟨c j, extension_size_le j⟩
  let k' : Fin (Module.finrank F L) → K₀ :=
    fun i => ∑ j ∈ c.support, algebraMap F K₀ (r j i) * j
  have hcj : ∀ j, c j = ∑ i, r j i • (b i : base_field) := by
    intro j
    have := congrArg (fun x : L => (x : base_field)) (b.sum_repr ⟨c j, extension_size_le j⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at this
    exact this.symm
  have hrep : y = ∑ i, algebraMap base_field K (b i : base_field) * algebraMap K₀ K (k' i) := by
    rw [← hc, Finsupp.sum]
    simp only [k', map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, hcj j, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F base_field K,
      IsScalarTower.algebraMap_apply F K₀ K]
    ring
  exact ⟨_, fun i => (b i : base_field), k', etale_eval_mem_minimal_prime P hW y hy L b k' hrep, hrep⟩

variable [IsCurveFunctionField base_field K]

theorem exists_place_with_distinct_restriction (hL : Bou_101) (X : Frame base_field K)
    (hx : X.x ∈ Set.range (algebraMap K₀ K)) (P : Place_1 base_field K) :
    ∃ Q : Place_1 base_field K, Q.R.comap (algebraMap K₀ K) ≠ P.R.comap (algebraMap K₀ K) := by
  obtain ⟨x₀, hx₀⟩ := hx
  have hnc : ∀ c : base_field, X.x ≠ algebraMap base_field K c := by
    intro c hc
    have := X.hD
    rw [hc, X.D.map_algebraMap] at this
    exact zero_ne_one this
  obtain ⟨g₀, h_arg_8637, h_arg_4142⟩ : ∃ g₀ : K₀, algebraMap K₀ K g₀ ∈ P.R ∧
      ∀ c : base_field, algebraMap K₀ K g₀ ≠ algebraMap base_field K c := by
    by_cases hxP : X.x ∈ P.R
    · exact ⟨x₀, by rw [hx₀]; exact hxP, by rw [hx₀]; exact hnc⟩
    · refine ⟨x₀⁻¹, ?_, ?_⟩
      · rw [map_inv₀, hx₀]; exact (P.R.mem_or_inv_mem X.x).resolve_left hxP
      · intro c hc
        rw [map_inv₀, hx₀] at hc
        apply hnc c⁻¹
        rw [map_inv₀, ← hc, inv_inv]
  have hno : ¬ ∀ Q : Place_1 base_field K, Q.finrank_le_sum_local_contributions 0 (algebraMap K₀ K g₀) := by
    intro h
    obtain ⟨c, hc⟩ := hL.field_algebra_condition_20 base_field K _ h
    exact h_arg_4142 c hc
  push Not at hno
  obtain ⟨Q, hQ⟩ := hno
  refine ⟨Q, fun h => hQ ?_⟩
  rw [← valuation_base_change_of_order_one hL]
  have hg : g₀ ∈ P.R.comap (algebraMap K₀ K) := h_arg_8637
  rw [← h] at hg
  exact hg

theorem exists_commuting_lattice_unit [Algebra.IsPushout F K₀ base_field K] (hL : Bou_101)
    (hlo_136 : ∀ y : K, y ∈ Submodule.span base_field (Set.range (algebraMap K₀ K)))
    (X : Frame base_field K) (hx : X.x ∈ Set.range (algebraMap K₀ K)) (P : Place_1 base_field K)
    (hW : P.R.comap (algebraMap K₀ K) ≠ ⊤) {z : K} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1)
    (E : Derivation base_field K K) (hE : E z = 1) :
    ∃ z₁ : K₀, algebraMap K₀ K z₁ ∈ P.R ∧ E (algebraMap K₀ K z₁) ≠ 0 ∧
      P.valuation_pow_degree_le_of_total_degree_le (E (algebraMap K₀ K z₁)) = 0 := by
  classical
  obtain ⟨Q₀, h_monic_37⟩ := exists_place_with_distinct_restriction hL X hx P
  have hQP : Q₀ ∉ ({P} : Finset (Place_1 base_field K)) := by
    rw [Finset.mem_singleton]; rintro rfl; exact h_monic_37 rfl
  obtain ⟨y, h_loc_22316, h_loc_22216⟩ := hL.finite_field_condition_14 base_field K {P} Q₀ (fun _ => z) (fun _ => 2) hQP
  have hyz : P.finrank_le_sum_local_contributions 2 (y - z) := h_loc_22316 P (Finset.mem_singleton_self P)
  have h_mem_1236 : z ∈ P.R := by rw [valuation_base_change_of_order_one hL]; right; rw [hz]; norm_num
  have hy : ∀ Q : Place_1 base_field K,
      Q.R.comap (algebraMap K₀ K) = P.R.comap (algebraMap K₀ K) → y ∈ Q.R := by
    intro Q hQ
    by_cases h_loc_22153 : Q = P
    · rw [h_loc_22153]
      have h_loc_7969 : y = z + (y - z) := by ring
      rw [h_loc_7969]
      exact add_mem h_mem_1236 ((valuation_base_change_of_order_one hL _ _).mpr (place_order_antitone P hyz (by norm_num)))
    · rw [valuation_base_change_of_order_one hL]
      refine h_loc_22216 Q (by simpa using h_loc_22153) ?_
      rintro rfl
      exact h_monic_37 hQ
  obtain ⟨n, β, k', hk', hrep⟩ := differential_cover_transform (F := F) P hW y (hlo_136 y) hy
  have h_loc_14112 : E y = 1 + E (y - z) := by rw [map_sub, hE]; ring
  obtain ⟨eva_108, h_loc_11950⟩ := one_add_ne_zero_and_order_zero hL P (derivation_maps_square_into_maximal_ideal hL P hz E hE hyz)
  rw [← h_loc_14112] at eva_108 h_loc_11950
  by_contra hcon
  push Not at hcon
  have szp_100 : ∀ i, P.finrank_le_sum_local_contributions 1 (E (algebraMap K₀ K (k' i))) := by
    intro i
    have h0 : P.finrank_le_sum_local_contributions 0 (E (algebraMap K₀ K (k' i))) :=
      (valuation_base_change_of_order_one hL _ _).mp (derivation_mem_local_ring hL P hz E hE _ (hk' i))
    rcases h0 with h0 | h0
    · exact Or.inl h0
    · by_cases h_loc_8439 : E (algebraMap K₀ K (k' i)) = 0
      · exact Or.inl h_loc_8439
      · right
        have := hcon (k' i) (hk' i) h_loc_8439
        omega
  have has_independent_restrictions : P.finrank_le_sum_local_contributions 1 (E y) := by
    rw [hrep, map_sum]
    refine local_bound_sum hL P _ _ fun i _ => ?_
    rw [E.leibniz, E.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    exact local_bound_const_mul hL P _ (szp_100 i)
  rcases has_independent_restrictions with h | h
  · exact eva_108 h
  · omega

theorem prime_specialization_of_uniformizer (hL : Bou_101) (hS : Ari_101) (h_mem_1663 : SmoothCurve_1.IsFunctionField_1 F K₀)
    (X : Frame base_field K) (d : Derivation F K₀ K₀)
    (hadj : IntermediateField.adjoin base_field (Set.range (algebraMap K₀ K)) = ⊤)
    (hx : X.x ∈ Set.range (algebraMap K₀ K))
    (hD : ∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a)) (w : ℕ) (φ : K₀) :
    EquivariantDomainMap d w φ ↔ algebraMap K₀ K φ ∈ X.R w 0 := by
  classical
  have : Algebra.IsAlgebraic F base_field := base_field_is_algebraic_1
  have hP := (hS.algebra_condition F K₀ base_field K h_mem_1663 inferInstance hadj).1
  have hlo_136 := mem_span_of_valuation_tests hS h_mem_1663 hadj
  have h_iff_54 : algebraMap K₀ K φ ∈ X.R w 0 ↔ ∀ P : Place_1 base_field K, ∀ z : K, P.valuation_pow_degree_le_of_total_degree_le z = 1 →
      P.finrank_le_sum_local_contributions ((w : ℤ) * P.valuation_pow_degree_le_of_total_degree_le (X.D z)) (algebraMap K₀ K φ) := by
    rw [Frame.R, hL.algebraic_extension_condition_1 base_field K]
    constructor
    · intro h P z hz
      have := h P
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, hL.field_extension_condition_11 base_field K X P z hz] at this
      simpa using this
    · intro h P
      obtain ⟨z, hz⟩ := hL.algebraic_extension_condition_3 base_field K P
      have := h P z hz
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, hL.field_extension_condition_11 base_field K X P z hz]
      simpa using this
  rw [h_iff_54]
  have h_loc_4299 : ∀ (P : Place_1 base_field K) (z : K), P.valuation_pow_degree_le_of_total_degree_le z = 1 → ∃ E : Derivation base_field K K,
      E z = 1 ∧ (∀ f, X.D f = X.D z * E f) ∧ X.D z ≠ 0 := by
    intro P z hz
    obtain ⟨E, hE⟩ := hL.continuous_polynomial_eq base_field K z (uniformizer_ne_constant_1 hL P hz)
    have h1 := hL.field_algebra_condition_10 base_field K E X.D z hE
    have hDE : ∀ f, X.D f = X.D z * E f := fun f => by
      have := DFunLike.congr_fun h1 f
      simpa using this
    refine ⟨E, hE, hDE, fun h0 => ?_⟩
    have h2 := X.hD
    rw [hDE, h0, zero_mul] at h2
    exact zero_ne_one h2
  constructor
  · intro hreg P z hz
    obtain ⟨E, hE, hDE, hDz⟩ := h_loc_4299 P z hz
    obtain ⟨z₁, hz₁, c, hc, hφ⟩ := hreg (P.R.comap (algebraMap K₀ K)) (fun a => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply F base_field K]
      exact P.coefficient_map_eq _)
    rw [ValuationSubring.mem_comap] at hz₁ hc
    have complex_function_pairing : algebraMap K₀ K φ =
        X.D z ^ w * (algebraMap K₀ K c * E (algebraMap K₀ K z₁) ^ w) := by
      rw [hφ, map_mul, map_pow, ← hD, hDE]; ring
    rw [complex_function_pairing]
    have h2 : P.finrank_le_sum_local_contributions 0 (algebraMap K₀ K c * E (algebraMap K₀ K z₁) ^ w) :=
      (valuation_base_change_of_order_one hL _ _).mp (mul_mem hc (P.R.pow_mem (derivation_mem_local_ring hL P hz E hE _ hz₁) _))
    have h1 : P.finrank_le_sum_local_contributions ((w : ℤ) * P.valuation_pow_degree_le_of_total_degree_le (X.D z)) (X.D z ^ w) := Or.inr (by rw [valuation_exponent_pow hL P hDz])
    simpa using place_bound_const_mul hL P h1 h2
  · intro h W hW
    by_cases h_loc_11380 : W = ⊤
    · obtain ⟨x₀, hx₀⟩ := hx
      have exists_normalized_moment_derivative : d x₀ = 1 := by
        apply (algebraMap K₀ K).injective
        rw [← hD, hx₀, X.hD, map_one]
      refine ⟨x₀, by rw [h_loc_11380]; exact ValuationSubring.mem_top _, φ,
        by rw [h_loc_11380]; exact ValuationSubring.mem_top _, by rw [exists_normalized_moment_derivative]; simp⟩
    obtain ⟨P, h_loc_19122⟩ := coprime_curve_degree_criterion (K := K) W hW h_loc_11380
    obtain ⟨z, hz⟩ := hL.algebraic_extension_condition_3 base_field K P
    obtain ⟨E, hE, hDE, hDz⟩ := h_loc_4299 P z hz
    obtain ⟨z₁, hz₁, h_loc_1940, h_loc_17007⟩ :=
      exists_commuting_lattice_unit (F := F) hL hlo_136 X hx P (by rw [h_loc_19122]; exact h_loc_11380) hz E hE
    have h_lt_573 : algebraMap K₀ K (d z₁) = X.D z * E (algebraMap K₀ K z₁) := by rw [← hD, hDE]
    have h_ne_zero_917 : d z₁ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h_lt_573
      exact mul_ne_zero hDz h_loc_1940 h_lt_573.symm
    refine ⟨z₁, by rw [← h_loc_19122]; exact hz₁, φ / d z₁ ^ w, ?_,
      (div_mul_cancel₀ φ (pow_ne_zero w h_ne_zero_917)).symm⟩
    have h1 : algebraMap K₀ K φ / X.D z ^ w ∈ P.R := by
      rw [valuation_base_change_of_order_one hL]
      by_cases h_le_170 : algebraMap K₀ K φ = 0
      · left; rw [h_le_170, zero_div]
      rcases h P z hz with h0 | h0
      · exact absurd h0 h_le_170
      right
      rw [div_eq_mul_inv, hL.intermediate_field_polynomial_condition_holds_6 base_field K P _ _ h_le_170 (inv_ne_zero (pow_ne_zero _ hDz)),
        valuation_exponent_inv_3 hL P (pow_ne_zero _ hDz), valuation_exponent_pow hL P hDz]
      linarith
    have h2 : (E (algebraMap K₀ K z₁))⁻¹ ^ w ∈ P.R := P.R.pow_mem (inv_mem_of_residue_ne_zero hL P h_loc_1940 h_loc_17007) _
    have h3 : algebraMap K₀ K (φ / d z₁ ^ w) =
        (algebraMap K₀ K φ / X.D z ^ w) * (E (algebraMap K₀ K z₁))⁻¹ ^ w := by
      rw [map_div₀, map_pow, h_lt_573, mul_pow, inv_pow, div_mul_eq_div_div, div_eq_mul_inv _ (_ ^ w)]
    rw [← h_loc_19122, ValuationSubring.mem_comap, h3]
    exact mul_mem h1 h2

end h_arg_12841

end abs_bound_of_valuation

theorem abs_bound_of_valuation : closed_nonarchimedean_bound := by
  intro hL hS F K₀ _ _ _ _ h_mem_1663 K _ _ _ _ _ _ _ _ X d hadj hx hD w φ
  exact abs_bound_of_valuation.prime_specialization_of_uniformizer hL hS h_mem_1663 X d hadj hx hD w φ

end w_arith.ValuedFieldExtensions_5.Scheme
