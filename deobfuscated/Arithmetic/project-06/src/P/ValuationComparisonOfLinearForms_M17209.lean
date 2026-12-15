module

public import P.EffectiveFormBoundMono_M32653

@[expose] public section

noncomputable section

namespace w_arith.V.SchemeSetting_1.DedekindValuations

open w_arith.V.SchemeSetting_1 MvPolynomial NumberField Module w_arith.V.EffectiveForm_1 AbcStatement_1

theorem is_algebraic_adjoin_of_alg_of_size {K : Type} [Field K] [CharZero K] {n g : ℕ}
    {t : Fin n → K} {x : K} (ht : AlgebraicIndependent ℚ t) (hx : Alg_102 g t x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range t)) x := by
  by_contra hnot
  obtain ⟨H, hH, -, com_102⟩ := hx
  have hind : AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim x t :=
    AlgebraicIndependent.option_iff.2 ⟨ht, hnot⟩
  apply hH
  apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
  apply algebraicIndependent_iff_injective_aeval.1 hind
  rw [MvPolynomial.aeval_map_algebraMap, map_zero, map_zero, com_102]

theorem has_trdeg_of_algebraic_generators {k K : Type} [Field k] [NumberField k] [Field K]
    [CharZero K] [Algebra k K] {n g : ℕ} {ι : Type} (t : Fin n → K) (w : ι → K)
    (ht : AlgebraicIndependent ℚ t) (hw : ∀ o, Alg_102 g t (w o)) (hgen : gen w = ⊤) :
    HasTrdeg_1 k K n := by
  set L := IntermediateField.adjoin ℚ (Set.range t)
  have h_le_1649 : ∀ o, IsIntegral L (w o) := fun o =>
    (IntermediateField.isAlgebraic_adjoin_iff.2 (is_algebraic_adjoin_of_alg_of_size ht (hw o))).isIntegral
  have hle : IntermediateField.adjoin ℚ (Set.range w) ≤
      (IntermediateField.adjoin L (Set.range w)).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin L _)
  have halg : Algebra.IsAlgebraic L (IntermediateField.adjoin L (Set.range w)) :=
    IntermediateField.isAlgebraic_adjoin fun _ ⟨o, ho⟩ => ho ▸ h_le_1649 o
  have hL : Algebra.IsAlgebraic L K := by
    refine ⟨fun z => ?_⟩
    have hz : z ∈ IntermediateField.adjoin L (Set.range w) := by
      have : z ∈ gen w := hgen ▸ IntermediateField.mem_top
      exact hle this
    exact (IntermediateField.isAlgebraic_iff
      (x := (⟨z, hz⟩ : IntermediateField.adjoin L (Set.range w)))).1 (halg.isAlgebraic _)
  have log_height_rat_cast_le_1 : IsTranscendenceBasis ℚ t :=
    ht.isTranscendenceBasis_iff_isAlgebraic.2 (IntermediateField.isAlgebraic_adjoin_iff_top.1 hL)
  exact ⟨t, (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).1 log_height_rat_cast_le_1⟩

theorem algebra_map_mem_of_rat_mem {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (O : ValuationSubring K) (hO : ∀ q : ℚ, (q : K) ∈ O) (a : k) :
    algebraMap k K a ∈ O := by
  set x := algebraMap k K a
  have hx : IsIntegral ℚ x := (Algebra.IsIntegral.isIntegral a).map (algebraMap k K).toRatAlgHom
  let φ : ℚ →+* O := (algebraMap ℚ K).codRestrict O fun q => by
    rw [eq_ratCast]
    exact hO q
  have hφ : (algebraMap O K).comp φ = algebraMap ℚ K := by
    ext q
    rfl
  have h_loc_13692 : IsIntegral O x := by
    refine ⟨(minpoly ℚ x).map φ, (minpoly.monic hx).map φ, ?_⟩
    rw [Polynomial.eval₂_map, hφ, ← Polynomial.aeval_def, minpoly.aeval]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h_loc_13692
  rw [← hy]
  exact y.2

theorem valuation_eq_one_or_add_one_eq_one {K : Type} [Field K] (O : ValuationSubring K) {u : K}
    (hu : u ∈ O) : O.valuation u = 1 ∨ O.valuation (1 + u) = 1 := by
  rcases (O.valuation_le_one_iff u).mpr hu |>.lt_or_eq with h | h
  · right
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  · exact Or.inl h

theorem divisorial_bound_of_etale_chart {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hS : differential_expansion_in_chart) (hR : bombieri_lang_conclusion) (hF : bombieri_lang_hypothesis_1)
    {n m : ℕ} (hn : HasTrdeg_1 k K n) (y : Fin 0 → K) (A : EtaleCoordinateChart y n) (t : Fin n → K)
    (f : Fin (n + 1) → K) (hf : BigDivisorial_1 k m t f) (O : ValuationSubring K)
    (hk : ∀ a : k, algebraMap k K a ∈ O) (hA : ∀ i, A.x i ∈ O) (i : Fin (n + 1)) :
    ∃ h ∈ O, (f i • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD_1 k n t : PluriForm_1 k K n m)) =
      h • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD_1 k n fun l => A.x (.inl l)) := by
  set B : Subalgebra k K := Algebra.adjoin k (Set.range A.x) with hB
  obtain ⟨eval2_smul_of_is_homogeneous, hdiff⟩ := hS k K n y A hn
  have h_loc_21923 : ∀ z ∈ B, z ∈ O := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact hA j
    | algebraMap a => exact hk a
    | add a b _ _ ha hb => exact O.add_mem _ _ ha hb
    | mul a b _ _ ha hb => exact O.mul_mem _ _ ha hb
  let ι : B →+* O :=
    { toFun := fun z => ⟨z, h_loc_21923 z z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let q : PrimeSpectrum B := ⟨(IsLocalRing.maximalIdeal O).comap ι, inferInstance⟩
  have hloc : ∀ z ∈ localization_at_prime_1 B q, z ∈ O := by
    rintro z ⟨s, hs, log_height_le_of_size_bound⟩
    have hunit : IsUnit (ι s) := by
      by_contra h_loc_6260
      exact hs ((IsLocalRing.mem_maximalIdeal _).2 h_loc_6260)
    obtain ⟨v, wed_100⟩ := hunit.exists_left_inv
    have hv' : (v : K) * (s : K) = 1 := by
      have := congrArg (fun r : O => (r : K)) wed_100
      simpa [ι] using this
    have hz : z = (v : K) * ((s : K) * z) := by
      rw [← mul_assoc, hv', one_mul]
    rw [hz]
    exact O.mul_mem _ _ v.2 (h_loc_21923 _ log_height_le_of_size_bound)
  have h_mem_1174 : ∀ l, A.x (.inl l) ∈ localization_at_prime_1 B q := by
    intro l
    refine ⟨1, ?_, ?_⟩
    · exact q.2.ne_top' ∘ fun h => (Ideal.eq_top_iff_one _).2 h
    · rw [OneMemClass.coe_one, one_mul]
      exact Algebra.subset_adjoin (Set.mem_range_self _)
  have hreg := hR k K n m B eval2_smul_of_is_homogeneous hn _ (hf.2 i) q
  obtain ⟨h, hh, he⟩ := hF k K n m B q (fun l => A.x (.inl l)) h_mem_1174 (hdiff q) q le_rfl _ hreg
  exact ⟨h, hloc h hh, he⟩

def jacobian_det {K : Type} [Field K] [CharZero K] {n : ℕ} (aev_100 : Basis (Fin n) K (Derivation ℚ K K))
    (z : Fin n → K) : K :=
  (Matrix.of fun i j => aev_100 j (z i)).det

theorem smul_tensor_eq_compare {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hE : bombieri_lang_conjecture_15) {n m : ℕ} (aev_100 : Basis (Fin n) K (Derivation ℚ K K))
    {t u : Fin n → K} {a h : K}
    (he : (a • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD_1 k n t : PluriForm_1 k K n m)) =
      h • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD_1 k n u)) :
    a * jacobian_det aev_100 t ^ m = h * jacobian_det aev_100 u ^ m := by
  obtain ⟨ev, -, exi_115⟩ := hE k K n m aev_100
  have ht := exi_115 fun _ => t
  have hu := exi_115 fun _ => u
  have h1 := congrArg ev he
  rw [map_smul, map_smul, ht, hu] at h1
  simpa [jacobian_det, smul_eq_mul, Finset.prod_const] using h1

theorem smul_tensor_eq_criterion {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hE : bombieri_lang_conjecture_15) {n m : ℕ} (hm : 0 < m)
    (aev_100 : Basis (Fin n) K (Derivation ℚ K K)) {u : Fin n → K} {h : K}
    (he : (h • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD_1 k n u : PluriForm_1 k K n m)) ≠ 0) :
    jacobian_det aev_100 u ≠ 0 := by
  intro h0
  obtain ⟨ev, hinj, exi_115⟩ := hE k K n m aev_100
  have hu := exi_115 fun _ => u
  apply he
  apply hinj
  rw [map_zero, map_smul, hu]
  simp only [jacobian_det] at h0
  simp [Finset.prod_const, h0, hm.ne']

theorem jacobian_eq_log_deriv_first (P : Pair) (z : Fin P.n → P.K) :
    P.der_117 z = jacobian_det P.aev_100 z / ∏ i, z i := by
  have h := Matrix.det_mul_column (fun i => (z i)⁻¹) (Matrix.of fun i j => P.aev_100 j (z i))
  simp only [Matrix.of_apply] at h
  rw [Pair.der_117, jacobian_det, div_eq_inv_mul, ← Finset.prod_inv_distrib, ← h]
  congr 1
  ext i j
  simp [div_eq_inv_mul]

theorem jacobian_det_add_indicator {K : Type} [Field K] [CharZero K] {n : ℕ}
    (aev_100 : Basis (Fin n) K (Derivation ℚ K K)) (u : Fin n → K) (c : Fin n → Bool) :
    jacobian_det aev_100 (fun i => if c i then 1 + u i else u i) = jacobian_det aev_100 u := by
  unfold jacobian_det
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  split_ifs <;> simp

def constant_field {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) :
    IntermediateField ℚ K where
  carrier := {z | D z = 0}
  mul_mem' {a b} (ha : D a = 0) (hb : D b = 0) := show D (a * b) = 0 by
    rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' {a b} (ha : D a = 0) (hb : D b = 0) := show D (a + b) = 0 by
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' q := D.map_algebraMap q
  inv_mem' a (ha : D a = 0) := show D a⁻¹ = 0 by rw [Derivation.leibniz_inv, ha, smul_zero]

def derivation_over_intermediate_field {K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K)
    (D : Derivation ℚ K K) (hD : ∀ a ∈ L, D a = 0) : Derivation L K K where
  toFun := D
  map_add' := D.map_add
  map_smul' a z := by
    simp only [RingHom.id_apply, Algebra.smul_def]
    rw [Derivation.leibniz, show D (algebraMap L K a) = 0 from hD _ a.2, smul_zero, add_zero,
      smul_eq_mul]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem derivation_zero_of_transcendence_basis {K : Type} [Field K] [CharZero K]
    {n : ℕ} {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) (D : Derivation ℚ K K)
    (hD : ∀ i, D (t i) = 0) : D = 0 := by
  set L := IntermediateField.adjoin ℚ (Set.range t)
  have hL : ∀ a ∈ L, D a = 0 := fun a ha =>
    (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hD i) : L ≤ constant_field D) ha
  have : Algebra.IsAlgebraic L K := ht.isAlgebraic_field
  ext z
  have hsep : (minpoly L z).Separable := Algebra.IsSeparable.isSeparable L z
  have hz := (derivation_over_intermediate_field L D hL).map_aeval (minpoly L z) z
  rw [minpoly.aeval, map_zero] at hz
  have eva_108 := hsep.aeval_derivative_ne_zero (minpoly.aeval L z)
  have height_bound_prod : Polynomial.aeval z (Polynomial.derivative (minpoly L z)) * D z = 0 := by
    rw [hz]; rfl
  simpa [eva_108] using height_bound_prod

theorem transcendence_basis_of_bounded_algebraicity {K : Type} [Field K] [CharZero K] {n g : ℕ}
    {ι : Type} (t : Fin n → K) (w : ι → K) (ht : AlgebraicIndependent ℚ t)
    (hw : ∀ o, Alg_102 g t (w o)) (hgen : gen w = ⊤) : IsTranscendenceBasis ℚ t := by
  set L := IntermediateField.adjoin ℚ (Set.range t)
  have h_le_1649 : ∀ o, IsIntegral L (w o) := fun o =>
    (IntermediateField.isAlgebraic_adjoin_iff.2 (is_algebraic_adjoin_of_alg_of_size ht (hw o))).isIntegral
  have hle : IntermediateField.adjoin ℚ (Set.range w) ≤
      (IntermediateField.adjoin L (Set.range w)).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin L _)
  have halg : Algebra.IsAlgebraic L (IntermediateField.adjoin L (Set.range w)) :=
    IntermediateField.isAlgebraic_adjoin fun _ ⟨o, ho⟩ => ho ▸ h_le_1649 o
  have hL : Algebra.IsAlgebraic L K := by
    refine ⟨fun z => ?_⟩
    have hz : z ∈ IntermediateField.adjoin L (Set.range w) := by
      have : z ∈ gen w := hgen ▸ IntermediateField.mem_top
      exact hle this
    exact (IntermediateField.isAlgebraic_iff
      (x := (⟨z, hz⟩ : IntermediateField.adjoin L (Set.range w)))).1 (halg.isAlgebraic _)
  exact ht.isTranscendenceBasis_iff_isAlgebraic.2 (IntermediateField.isAlgebraic_adjoin_iff_top.1 hL)

theorem jacobian_det_ne_zero_of_transcendence_basis {K : Type} [Field K] [CharZero K] {n : ℕ}
    (aev_100 : Basis (Fin n) K (Derivation ℚ K K)) (t : Fin n → K) (ht : IsTranscendenceBasis ℚ t) :
    jacobian_det aev_100 t ≠ 0 := by
  intro h
  obtain ⟨v, wed_100, h_loc_24619⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  apply wed_100
  have hD : ∑ j, v j • aev_100 j = 0 := by
    apply derivation_zero_of_transcendence_basis ht
    intro i
    have := congrFun h_loc_24619 i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    have hsum : (∑ j, v j • aev_100 j : Derivation ℚ K K) (t i) = ∑ j, v j • aev_100 j (t i) := by
      rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
      simp
    rw [hsum, ← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  exact funext fun j => Fintype.linearIndependent_iff.1 aev_100.linearIndependent v hD j

def field_triple_1 {K : Type} [Field K] (z : K) : Fin 3 → K := ![z, 1 + z, 1 + z⁻¹]

theorem deriv_field_triple {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (z : K)
    (c : Fin 3) : D (field_triple_1 z c) = ![1, 1, -(z⁻¹ ^ 2)] c * D z := by
  fin_cases c
  · simp [field_triple_1]
  · simp [field_triple_1]
  · simp [field_triple_1, Derivation.leibniz_inv, smul_eq_mul]

theorem exists_transform_valuation_eq_one {K : Type} [Field K] (O : ValuationSubring K) (z : K) :
    ∃ c, O.valuation (field_triple_1 z c) = 1 := by
  rcases lt_trichotomy (O.valuation z) 1 with h | h | h
  · refine ⟨1, ?_⟩
    change O.valuation (1 + z) = 1
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  · exact ⟨0, h⟩
  · refine ⟨2, ?_⟩
    change O.valuation (1 + z⁻¹) = 1
    have wed_100 : O.valuation z⁻¹ < 1 := by
      rw [map_inv₀]
      exact (inv_lt_one₀ (zero_lt_one.trans h)).2 h
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]

theorem jacobian_det_transform_ne_zero {K : Type} [Field K] [CharZero K] {n : ℕ}
    (aev_100 : Basis (Fin n) K (Derivation ℚ K K)) (t : Fin n → K) (ht : ∀ l, t l ≠ 0)
    (c : Fin n → Fin 3) (hj : jacobian_det aev_100 t ≠ 0) :
    jacobian_det aev_100 (fun l => field_triple_1 (t l) (c l)) ≠ 0 := by
  have h : jacobian_det aev_100 (fun l => field_triple_1 (t l) (c l)) =
      (∏ l, (![1, 1, -((t l)⁻¹ ^ 2)] : Fin 3 → K) (c l)) * jacobian_det aev_100 t := by
    unfold jacobian_det
    rw [← Matrix.det_mul_column]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    exact deriv_field_triple (aev_100 j) (t i) (c i)
  rw [h]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun l _ => ?_) hj
  have hl := ht l
  generalize c l = d
  fin_cases d <;> simp [hl]

def valuation_comparison_of_linear_forms {K : Type} [Field K] [CharZero K] {a n J : ℕ} {y : Fin a → K}
    (A : Fin J → EtaleCoordinateChart y n) (t : Fin n → K) : (Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3) → K
  | .inl p => if p.2.2 then 1 + (A p.1).x (.inl p.2.1) else (A p.1).x (.inl p.2.1)
  | .inr p => field_triple_1 (t p.1) p.2

theorem linear_independent_of_local_matrix {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hE : bombieri_lang_conjecture_15) (hS : differential_expansion_in_chart) (hR : bombieri_lang_conclusion)
    (hF : bombieri_lang_hypothesis_1) {n m J : ℕ} (hn : HasTrdeg_1 k K n)
    (aev_100 : Basis (Fin n) K (Derivation ℚ K K)) (t : Fin n → K) (denominator_mul_height_le_prod : IsTranscendenceBasis ℚ t)
    (f : Fin (n + 1) → K) (hf : BigDivisorial_1 k m t f) (y : Fin 0 → K)
    (A : Fin J → EtaleCoordinateChart y n) (hA : etale_chart_family_condition A) (O : ValuationSubring K)
    (hO : ∀ q : ℚ, (q : K) ∈ O) :
    ∃ I : Fin n → (Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3), jacobian_det aev_100 (valuation_comparison_of_linear_forms A t ∘ I) ≠ 0 ∧
      (∀ l, O.valuation (valuation_comparison_of_linear_forms A t (I l)) = 1) ∧
      ∀ i, f i * jacobian_det aev_100 t ^ m / (jacobian_det aev_100 (valuation_comparison_of_linear_forms A t ∘ I) / ∏ l, valuation_comparison_of_linear_forms A t (I l)) ^ m ∈ O := by
  classical
  have hk := algebra_map_mem_of_rat_mem (k := k) O hO
  have hgy : ∀ c ∈ gen y, c ∈ O := by
    intro c hc
    have hy : gen y = ⊥ := by
      rw [gen, Set.range_eq_empty, IntermediateField.adjoin_empty]
    rw [hy, IntermediateField.mem_bot] at hc
    obtain ⟨q, rfl⟩ := hc
    simpa [eq_ratCast] using hO q
  obtain ⟨j, hj⟩ := hA O hgy
  have h_loc_968 := hf.1.1
  have h_loc_6798 : jacobian_det aev_100 t ≠ 0 := jacobian_det_ne_zero_of_transcendence_basis aev_100 t denominator_mul_height_le_prod
  have eva_108 : ∀ z : K, O.valuation z = 1 → z ≠ 0 := fun z hz h => by
    rw [h, map_zero] at hz; exact zero_ne_one hz
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have hc : ∀ l, ∃ c, O.valuation (field_triple_1 (t l) c) = 1 := fun l =>
      exists_transform_valuation_eq_one O (t l)
    choose c hc using hc
    refine ⟨fun l => .inr (l, c l), ?_, fun l => hc l, fun i => ?_⟩
    · exact jacobian_det_transform_ne_zero aev_100 t (fun l => denominator_mul_height_le_prod.1.ne_zero l) c h_loc_6798
    · simp only [pow_zero, div_one, mul_one]
      obtain ⟨h, h_mem_71, he⟩ := divisorial_bound_of_etale_chart hS hR hF hn y (A j) t f hf O hk hj i
      have hW : (PiTensorProduct.tprod K fun _ : Fin 0 => wedgeD_1 k n t : PluriForm_1 k K n 0) =
          PiTensorProduct.tprod K fun _ : Fin 0 => wedgeD_1 k n fun l => (A j).x (.inl l) :=
        congrArg _ (Subsingleton.elim _ _)
      rw [← hW] at he
      have h_ne_zero_699 : (PiTensorProduct.tprod K fun _ : Fin 0 => wedgeD_1 k n t : PluriForm_1 k K n 0) ≠ 0 :=
        fun h0 => h_loc_968 (by simp only [h0, smul_zero])
      have hfi : f i = h := by
        rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at he
        exact sub_eq_zero.1 (he.resolve_right h_ne_zero_699)
      rw [hfi]; exact h_mem_71
  · set u : Fin n → K := fun l => (A j).x (.inl l) with hu
    set c : Fin n → Bool := fun l => decide (O.valuation (u l) ≠ 1) with hc
    have hcu : ∀ l, O.valuation (if c l then 1 + u l else u l) = 1 := by
      intro l
      by_cases h1 : O.valuation (u l) = 1
      · simp [hc, h1]
      · simpa [hc, h1] using (valuation_eq_one_or_add_one_eq_one O (hj (.inl l))).resolve_left h1
    have hframe : valuation_comparison_of_linear_forms A t ∘ (fun l => .inl (j, l, c l)) = fun l => if c l then 1 + u l else u l := by
      funext l; simp [valuation_comparison_of_linear_forms, hu]
    obtain ⟨h0, -, he0⟩ := divisorial_bound_of_etale_chart hS hR hF hn y (A j) t f hf O hk hj 0
    have h_loc_21321 : jacobian_det aev_100 u ≠ 0 := smul_tensor_eq_criterion hE hm aev_100 (by rw [← he0]; exact h_loc_968)
    refine ⟨fun l => .inl (j, l, c l), ?_, fun l => ?_, fun i => ?_⟩
    · rw [hframe, jacobian_det_add_indicator]; exact h_loc_21321
    · have := congrFun hframe l
      simp only [Function.comp_apply] at this
      rw [this]; exact hcu l
    · obtain ⟨h, h_mem_71, he⟩ := divisorial_bound_of_etale_chart hS hR hF hn y (A j) t f hf O hk hj i
      have key : f i * jacobian_det aev_100 t ^ m = h * jacobian_det aev_100 u ^ m := smul_tensor_eq_compare hE aev_100 he
      have hz : ∀ l, valuation_comparison_of_linear_forms A t (.inl (j, l, c l)) = if c l then 1 + u l else u l := fun l =>
        congrFun hframe l
      have height_bound_prod : ∏ l, valuation_comparison_of_linear_forms A t (.inl (j, l, c l)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun l _ => by rw [hz]; exact eva_108 _ (hcu l)
      have heq : f i * jacobian_det aev_100 t ^ m / (jacobian_det aev_100 (valuation_comparison_of_linear_forms A t ∘ fun l => .inl (j, l, c l)) /
          ∏ l, valuation_comparison_of_linear_forms A t (.inl (j, l, c l))) ^ m = h * (∏ l, valuation_comparison_of_linear_forms A t (.inl (j, l, c l))) ^ m := by
        rw [hframe, jacobian_det_add_indicator, key, div_pow, div_div_eq_mul_div, mul_right_comm,
          mul_div_cancel_right₀ _ (pow_ne_zero _ h_loc_21321)]
      rw [heq]
      refine mul_mem h_mem_71 (pow_mem (prod_mem fun l _ => ?_) _)
      rw [hz]
      split_ifs
      · exact add_mem (one_mem _) (hj (.inl l))
      · exact hj (.inl l)

theorem algebraic_independent_divisorial_tail {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] {n m : ℕ} {t : Fin n → K} {f : Fin (n + 1) → K} (hf : BigDivisorial_1 k m t f)
    {c : K} (hc : c ≠ 0) : AlgebraicIndependent ℚ fun i : Fin n => f i.succ * c / (f 0 * c) := by
  obtain ⟨⟨h_loc_968, gg, hgi, hgr⟩, -⟩ := hf
  have h_ne_zero_699 : (PiTensorProduct.tprod K fun _ : Fin m => wedgeD_1 k n t : PluriForm_1 k K n m) ≠ 0 :=
    fun h0 => h_loc_968 (by simp only [h0, smul_zero])
  have eq_zero_of_rat_mul_integral : f 0 ≠ 0 := fun h0 => h_loc_968 (by simp only [h0, zero_smul])
  have pairing_sub_left : ∀ i, f i.succ = gg i * f 0 := by
    intro i
    have h := hgr i
    simp only [smul_smul] at h
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h
    exact sub_eq_zero.1 (h.resolve_right h_ne_zero_699)
  have h_loc_24996 : (fun i : Fin n => f i.succ * c / (f 0 * c)) = gg := by
    funext i; rw [pairing_sub_left]; field_simp
  rw [h_loc_24996]
  exact hgi.restrictScalars (algebraMap ℚ k).injective

theorem exceptional_congr {e : ℕ} {σ F : Type} [CommRing F] {t t' : σ → F}
    (h : ∀ l, t l = t' l) (hE : Exceptional_1 e t) : Exceptional_1 e t' := by
  obtain ⟨H, h0, hb, wed_100⟩ := hE
  exact ⟨H, h0, hb, funext h ▸ wed_100⟩

theorem ne_zero_of_valuation_eq_one {K : Type} [Field K] (O : ValuationSubring K) {z : K}
    (h : O.valuation z = 1) : z ≠ 0 := fun h0 => by
  rw [h0, map_zero] at h; exact zero_ne_one h

def chart_parameter_vector {K : Type} [Field K] [CharZero K] {a n J : ℕ} {y : Fin a → K}
    (A : Fin J → EtaleCoordinateChart y n) (t : Fin n → K) :
    Fin (Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3))) → K :=
  fun j => valuation_comparison_of_linear_forms A t ((Fintype.equivFin _).symm j)

theorem derivation_basis_tensor {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hE : bombieri_lang_conjecture_15) (hS : differential_expansion_in_chart) (hR : bombieri_lang_conclusion)
    (hF : bombieri_lang_hypothesis_1) {n m J : ℕ} (hn : HasTrdeg_1 k K n)
    (aev_100 : Basis (Fin n) K (Derivation ℚ K K)) (t : Fin n → K) (denominator_mul_height_le_prod : IsTranscendenceBasis ℚ t)
    (f : Fin (n + 1) → K) (hf : BigDivisorial_1 k m t f) (y : Fin 0 → K)
    (A : Fin J → EtaleCoordinateChart y n) (hA : etale_chart_family_condition A) (O : ValuationSubring K)
    (hO : ∀ q : ℚ, (q : K) ∈ O) :
    ∃ I : Fin n → Fin (Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3))),
      jacobian_det aev_100 (fun l => chart_parameter_vector A t (I l)) / ∏ l, chart_parameter_vector A t (I l) ≠ 0 ∧
      (∀ l, O.valuation (chart_parameter_vector A t (I l)) = 1) ∧
      ∀ i, f i * jacobian_det aev_100 t ^ m /
        (jacobian_det aev_100 (fun l => chart_parameter_vector A t (I l)) / ∏ l, chart_parameter_vector A t (I l)) ^ m ∈ O := by
  obtain ⟨I, h_loc_6593, h_loc_17819, hIm⟩ := linear_independent_of_local_matrix hE hS hR hF hn aev_100 t denominator_mul_height_le_prod f hf y A hA O hO
  have hc : (fun l => chart_parameter_vector A t (Fintype.equivFin _ (I l))) = fun l => valuation_comparison_of_linear_forms A t (I l) := by
    funext l; simp [chart_parameter_vector]
  have eva_108 : ∀ l, valuation_comparison_of_linear_forms A t (I l) ≠ 0 := fun l => ne_zero_of_valuation_eq_one O (h_loc_17819 l)
  refine ⟨fun l => Fintype.equivFin _ (I l), ?_, fun l => ?_, fun i => ?_⟩
  · rw [hc]
    exact div_ne_zero h_loc_6593 (Finset.prod_ne_zero_iff.2 fun l _ => eva_108 l)
  · have := congrFun hc l
    rw [this]; exact h_loc_17819 l
  · rw [hc]; exact hIm i

theorem tensor_bound_of_generators {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hE : bombieri_lang_conjecture_15) (hS : differential_expansion_in_chart) (hR : bombieri_lang_conclusion)
    (hF : bombieri_lang_hypothesis_1) {ι : Type} [Fintype ι] (w : ι → K) (hw : gen w = ⊤) {n m J : ℕ}
    (hn : HasTrdeg_1 k K n) (aev_100 : Basis (Fin n) K (Derivation ℚ K K)) (t : Fin n → K)
    (denominator_mul_height_le_prod : IsTranscendenceBasis ℚ t) (f : Fin (n + 1) → K) (hf : BigDivisorial_1 k m t f)
    (y : Fin 0 → K) (A : Fin J → EtaleCoordinateChart y n) (hA : etale_chart_family_condition A) :
    NumberFieldProjectiveHeights.analytic_frame_condition (pair_of_derivation_basis w hw aev_100) m 0 (chart_parameter_vector A t : _ → K)
      (fun i => f i * jacobian_det aev_100 t ^ m) := by
  intro O b' hO _
  obtain ⟨I, h1, h2, h3⟩ := derivation_basis_tensor hE hS hR hF hn aev_100 t denominator_mul_height_le_prod f hf y A hA O hO
  refine ⟨I, ?_, fun i => ?_, fun _ l => h2 l⟩
  · rw [jacobian_eq_log_deriv_first]; exact h1
  · rw [jacobian_eq_log_deriv_first, pow_zero, one_mul]; exact h3 i

theorem mul_pow_div_div_pow {K : Type} [Field K] {m : ℕ} {a J p : K} (blo_104 : J ≠ 0) : a * J ^ m / (J / p) ^ m = a * p ^ m := by
  rw [div_pow, div_div_eq_mul_div, mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ blo_104)]

theorem card_tensor_indices_le {G : ℕ → ℕ} (hG : Num_100 G) {J n c : ℕ} (blo_104 : J ≤ c)
    (hn : 2 * n + 3 ≤ c) :
    Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3)) ≤ G (G c) := by
  have h1 := mul_le_prime_power_window hG (a := J) (b := n * 2) (c := c) blo_104 (by omega)
  have h3 := mul_le_prime_power_window hG (a := n) (b := 3) (c := c) (by omega) (by omega)
  have h4 := add_le_prime_window hG (a := J * (n * 2)) (b := n * 3) (c := G c) h1 h3
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

theorem add_two_le_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)


end w_arith.V.SchemeSetting_1.DedekindValuations
