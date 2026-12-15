module
public import P.DedekindConditionOfLocalHypotheses_M15260
public import P.HeightMulLe_M99787
public import P.LogRadicalLeOfSupportSubset_M30933
public import P.HeightAlgebraMap_M65979
public import P.ValuationAlgebraMap_M45196
public import P.ExistsSimpleRootExtension_M33373
public import P.HeightLeMobiusHeightAdd_M39508
public import P.EvalBivariateMap_M54002
public import P.DedekindNormConditionHolds_M50559

@[expose] public section

namespace IntegralModel

open NumberField IsDedekindDomain Module Polynomial AbcStatement_1 Corollaries_1 IntermediateField

private noncomputable def arithmetic_size_bound_1 (d n : ℕ) : ℝ :=
  2 * d * n ^ 4 * ((d * n ^ 3 + 1) * (n + 2) + 1)

private theorem arithmetic_size_bound_nonneg (d n : ℕ) : 0 ≤ arithmetic_size_bound_1 d n := by
  unfold arithmetic_size_bound_1
  positivity

private theorem log_abs_number_field_discr_nonneg_1 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

private theorem number_field_root_bound {F K Ω : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Field Ω] [Algebra F Ω] (φ : F →+* K) (ι : K →+* Ω) (hι : ι.comp φ = algebraMap F Ω)
    {f : F[X]} (hf : f ≠ 0) {n : ℕ} (pairing_neg_left : f.natDegree ≤ n) {x : K} (hx : aeval (ι x) f = 0) :
    ht x ≤ (n + 2) * (1 + polynomial_height f) := by
  let : Algebra F K := φ.toAlgebra
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hxf : aeval x f = 0 := by
    apply ι.injective
    rw [map_zero, aeval_def, hom_eval₂, RingHom.algebraMap_toAlgebra, hι, ← aeval_def, hx]
  have hxg : aeval x (f * C f.leadingCoeff⁻¹) = 0 := by
    rw [map_mul, hxf, zero_mul]
  have h1 := height_le_of_monic_root (monic_mul_leadingCoeff_inv hf) hxg
  have house_nonneg_1 : ∀ i, 0 ≤ ht (f.coeff i) := fun i => ht_nonneg_of_number_field _
  have hS0 : 0 ≤ polynomial_height f := Finset.sum_nonneg fun i _ => house_nonneg_1 i
  have hlead : ht f.leadingCoeff ≤ polynomial_height f :=
    Finset.single_le_sum (fun i _ => house_nonneg_1 i) (Finset.self_mem_range_succ _)
  have h2 : polynomial_height (f * C f.leadingCoeff⁻¹) ≤
      polynomial_height f + (f.natDegree + 1) * ht f.leadingCoeff := by
    unfold polynomial_height
    rw [natDegree_mul_C (inv_ne_zero hlc)]
    calc ∑ i ∈ Finset.range (f.natDegree + 1), ht ((f * C f.leadingCoeff⁻¹).coeff i)
        ≤ ∑ i ∈ Finset.range (f.natDegree + 1), (ht (f.coeff i) + ht f.leadingCoeff) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [coeff_mul_C]
          calc ht (f.coeff i * f.leadingCoeff⁻¹) ≤ ht (f.coeff i) + ht f.leadingCoeff⁻¹ :=
                height_mul_le_2 _ _
            _ = ht (f.coeff i) + ht f.leadingCoeff := by rw [height_axioms_inv]
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  have exists_weighted_homogeneous_monic_relation : (f.natDegree : ℝ) + 1 ≤ n + 1 := by
    have : (f.natDegree : ℝ) ≤ n := by exact_mod_cast pairing_neg_left
    linarith
  have hlo_200 : 0 ≤ ht f.leadingCoeff := ht_nonneg_of_number_field _
  have h3 : (f.natDegree + 1 : ℝ) * ht f.leadingCoeff ≤ (n + 1) * polynomial_height f :=
    mul_le_mul exists_weighted_homogeneous_monic_relation hlead hlo_200 (by positivity)
  have exh_100 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

private theorem number_field_adjoin_integral {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    {α : Ω} (hα : IsIntegral K α) : NumberField K⟮α⟯ := by
  have : FiniteDimensional K K⟮α⟯ := adjoin.finiteDimensional hα
  have : CharZero K⟮α⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮α⟯).injective
  have : FiniteDimensional ℚ K⟮α⟯ := Module.Finite.trans K K⟮α⟯
  exact ⟨⟩

private theorem adjoin_gen_eq_top_1 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (α : Ω) :
    adjoin K ({AdjoinSimple.gen K α} : Set K⟮α⟯) = ⊤ := by
  apply lift_injective
  rw [lift_adjoin_simple, lift_top, AdjoinSimple.coe_gen]

private theorem root_extension_bound (hD : log_discr_bound_of_primitive_element) {K Ω : Type} [Field K] [NumberField K] [Field Ω]
    [Algebra K Ω] {d n : ℕ} {S : ℝ} (hS : 0 ≤ S) {g : K[X]} (hg : g ≠ 0) (hgn : g.natDegree ≤ n)
    {α : Ω} (hα : aeval α g = 0) [NumberField K⟮α⟯] (h_loc_1026 : finrank ℚ K ≤ d * n ^ 2)
    (h_loc_19600 : ht (AdjoinSimple.gen K α) ≤ (n + 2) * (1 + S)) :
    finrank K K⟮α⟯ ≤ n ∧
      Real.log |(discr K⟮α⟯ : ℝ)| ≤ n * Real.log |(discr K : ℝ)| + arithmetic_size_bound_1 d n * (1 + S) := by
  have hint : IsIntegral K α := (show IsAlgebraic K α from ⟨g, hg, hα⟩).isIntegral
  have hm : finrank K K⟮α⟯ ≤ n := by
    rw [adjoin.finrank hint]
    exact (natDegree_le_of_dvd (minpoly.dvd K α hα) hg).trans hgn
  refine ⟨hm, ?_⟩
  have h := hD K K⟮α⟯ (AdjoinSimple.gen K α) (adjoin_gen_eq_top_1 α)
  have hD0 := log_abs_number_field_discr_nonneg_1 K
  have log_height_linear_family : 0 ≤ ht (AdjoinSimple.gen K α) := ht_nonneg_of_number_field _
  have h_loc_23855 : (finrank K K⟮α⟯ : ℝ) ≤ n := by exact_mod_cast hm
  have hdR : (finrank ℚ K : ℝ) ≤ d * n ^ 2 := by exact_mod_cast h_loc_1026
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := n.cast_nonneg
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := d.cast_nonneg
  have h1 : (1 : ℝ) ≤ 1 + S := by linarith
  have key : (d * n ^ 2 * n + 1) * ((n + 2) * (1 + S)) + 1 ≤
      ((d * n ^ 3 + 1) * ((n : ℝ) + 2) + 1) * (1 + S) := by
    have e : (d * (n : ℝ) ^ 2 * n + 1) * ((n + 2) * (1 + S)) =
        (d * n ^ 3 + 1) * ((n : ℝ) + 2) * (1 + S) := by ring
    rw [e]
    nlinarith
  calc Real.log |(discr K⟮α⟯ : ℝ)|
      ≤ finrank K K⟮α⟯ * Real.log |(discr K : ℝ)| +
          2 * finrank ℚ K * (finrank K K⟮α⟯ : ℝ) ^ 2 *
            ((finrank ℚ K * finrank K K⟮α⟯ + 1) * ht (AdjoinSimple.gen K α) + 1) := h
    _ ≤ n * Real.log |(discr K : ℝ)| +
          2 * (d * n ^ 2) * (n : ℝ) ^ 2 * ((d * n ^ 2 * n + 1) * ((n + 2) * (1 + S)) + 1) := by
        gcongr
    _ ≤ n * Real.log |(discr K : ℝ)| +
          2 * (d * n ^ 2) * (n : ℝ) ^ 2 * (((d * n ^ 3 + 1) * ((n : ℝ) + 2) + 1) * (1 + S)) := by
        gcongr
    _ = n * Real.log |(discr K : ℝ)| + arithmetic_size_bound_1 d n * (1 + S) := by
        unfold arithmetic_size_bound_1
        ring

private theorem uniform_number_field_polynomial_bound_1 (hD : log_discr_bound_of_primitive_element) (d n : ℕ) : ∃ C : ℝ,
    C = (n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * arithmetic_size_bound_1 d n + (n + 2) ∧ 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.natDegree ≤ n → 3 ≤ polynomial_extension_index (AlgebraicClosure F) n f →
      (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (p q : Fin 3 → L),
      finrank ℚ L ≤ d * n ^ 3 ∧
      Real.log |(discr L : ℝ)| ≤ C * (1 + polynomial_height f + Real.log |(discr F : ℝ)|) ∧
      (∀ i, ht (p i) + ht (q i) ≤ C * (1 + polynomial_height f)) ∧
      (∀ i j, i ≠ j → p i * q j - p j * q i ≠ 0) ∧
      (∀ i, (q i = 1 ∧ (f.map (algebraMap F L)).IsRoot (p i)) ∨
        (p i = 1 ∧ q i = 0 ∧ f.natDegree < n)) := by
  classical
  refine ⟨(n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * arithmetic_size_bound_1 d n + (n + 2), rfl,
    add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (arithmetic_size_bound_nonneg d n)))
      (by positivity), ?_⟩
  intro F _ _ hd f pairing_neg_left h_loc_18314 _
  have hf : f ≠ 0 := by
    rintro rfl
    unfold polynomial_extension_index at h_loc_18314
    rw [rootSet_zero, Set.ncard_empty, natDegree_zero] at h_loc_18314
    split_ifs at h_loc_18314 <;> omega
  have hS : 0 ≤ polynomial_height f := Finset.sum_nonneg fun i _ => ht_nonneg_of_number_field _
  obtain ⟨a, ha, P, Q, hPQ, hdist⟩ : ∃ a : Fin 3 → AlgebraicClosure F, (∀ i, aeval (a i) f = 0) ∧
      ∃ P Q : Fin 3 → AlgebraicClosure F,
        (∀ i, (Q i = 1 ∧ P i = a i) ∨ (P i = 1 ∧ Q i = 0 ∧ f.natDegree < n)) ∧
        ∀ i j, i ≠ j → P i * Q j - P j * Q i ≠ 0 := by
    have hfin : (f.rootSet (AlgebraicClosure F)).Finite := rootSet_finite f _
    have hmem : ∀ x ∈ f.rootSet (AlgebraicClosure F), aeval x f = 0 :=
      fun x hx => (mem_rootSet.1 hx).2
    unfold polynomial_extension_index at h_loc_18314
    by_cases h3 : 2 < (f.rootSet (AlgebraicClosure F)).ncard
    · obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := (Set.two_lt_ncard_iff hfin).1 h3
      refine ⟨![x, y, z], ?_, ![x, y, z], fun _ => 1, fun i => Or.inl ⟨rfl, rfl⟩, ?_⟩
      · intro i
        fin_cases i <;> simp [hmem x hx, hmem y hy, hmem z hz]
      · intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp_all [sub_eq_zero, hxy.symm, hxz.symm, hyz.symm]
    · have hlt : f.natDegree < n := by
        by_contra h
        simp only [h, ↓reduceIte, add_zero] at h_loc_18314
        omega
      have h2 : 1 < (f.rootSet (AlgebraicClosure F)).ncard := by
        simp only [hlt, ↓reduceIte] at h_loc_18314
        omega
      obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff hfin).1 h2
      refine ⟨![x, y, x], ?_, ![x, y, 1], ![1, 1, 0], ?_, ?_⟩
      · intro i
        fin_cases i <;> simp [hmem x hx, hmem y hy]
      · intro i
        fin_cases i <;> simp [hlt]
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [sub_eq_zero, hxy.symm]
  have hn : 1 ≤ n := (natDegree_pos_of_aeval_root hf (ha 0)
    (fun x hx => (algebraMap F (AlgebraicClosure F)).injective (by rw [hx, map_zero]))).trans_le pairing_neg_left
  have hint : ∀ i, IsIntegral F (a i) :=
    fun i => (show IsAlgebraic F (a i) from ⟨f, hf, ha i⟩).isIntegral
  have hdn : ∀ k : ℕ, k ≤ 2 → d * n ^ k ≤ d * n ^ 2 := fun k hk =>
    Nat.mul_le_mul_left d (Nat.pow_le_pow_right hn hk)
  set K₁ : IntermediateField F (AlgebraicClosure F) := F⟮a 0⟯
  have : NumberField K₁ := number_field_adjoin_integral (hint 0)
  set g₁ : K₁[X] := f.map (algebraMap F K₁) with hg₁
  have h_lt_664 : g₁ ≠ 0 := Polynomial.map_ne_zero hf
  have h_le_5004 : g₁.natDegree ≤ n := by rw [hg₁, natDegree_map]; exact pairing_neg_left
  have h_loc_8706 : ∀ i, aeval (a i) g₁ = 0 := fun i => by rw [hg₁, aeval_map_algebraMap]; exact ha i
  set K₂ : IntermediateField K₁ (AlgebraicClosure F) := adjoin K₁ {a 1}
  have : NumberField K₂ := number_field_adjoin_integral (IsIntegral.tower_top (A := K₁) (hint 1))
  set g₂ : K₂[X] := g₁.map (algebraMap K₁ K₂) with hg₂
  have h_loc_3969 : g₂ ≠ 0 := Polynomial.map_ne_zero h_lt_664
  have h_le_5002 : g₂.natDegree ≤ n := by rw [hg₂, natDegree_map]; exact h_le_5004
  have h_loc_14653 : ∀ i, aeval (a i) g₂ = 0 := fun i => by rw [hg₂, aeval_map_algebraMap]; exact h_loc_8706 i
  set K₃ : IntermediateField K₂ (AlgebraicClosure F) := adjoin K₂ {a 2}
  have : NumberField K₃ :=
    number_field_adjoin_integral (IsIntegral.tower_top (A := K₂) (IsIntegral.tower_top (A := K₁) (hint 2)))
  let φ₁ : F →+* K₁ := algebraMap F K₁
  let φ₂ : F →+* K₂ := (algebraMap K₁ K₂).comp φ₁
  let φ₃ : F →+* K₃ := (algebraMap K₂ K₃).comp φ₂
  have hφ₁ : (algebraMap K₁ (AlgebraicClosure F)).comp φ₁ = algebraMap F (AlgebraicClosure F) :=
    RingHom.ext fun _ => rfl
  have hφ₂ : (algebraMap K₂ (AlgebraicClosure F)).comp φ₂ = algebraMap F (AlgebraicClosure F) :=
    RingHom.ext fun _ => rfl
  have h_loc_9172 : (algebraMap K₃ (AlgebraicClosure F)).comp φ₃ = algebraMap F (AlgebraicClosure F) :=
    RingHom.ext fun _ => rfl
  have h_loc_19600 : ∀ {K : Type} [Field K] [NumberField K] (φ : F →+* K) (ι : K →+* AlgebraicClosure F),
      ι.comp φ = algebraMap F (AlgebraicClosure F) → ∀ x : K, (∃ i, ι x = a i) →
        ht x ≤ (n + 2) * (1 + polynomial_height f) := by
    rintro K _ _ φ ι hι x ⟨i, hx⟩
    exact number_field_root_bound φ ι hι hf pairing_neg_left (by rw [hx]; exact ha i)
  obtain ⟨hm₁, h_le_6526⟩ := root_extension_bound (d := d) hD hS hf pairing_neg_left (ha 0) (by rw [hd]; simpa using hdn 0 (by norm_num))
    (h_loc_19600 φ₁ _ hφ₁ _ ⟨0, AdjoinSimple.algebraMap_gen F (a 0)⟩)
  have hd₁ : finrank ℚ K₁ ≤ d * n := by
    rw [← Module.finrank_mul_finrank ℚ F K₁, hd]
    exact Nat.mul_le_mul_left d hm₁
  obtain ⟨hm₂, h_loc_679⟩ := root_extension_bound (d := d) hD hS h_lt_664 h_le_5004 (h_loc_8706 1)
    (hd₁.trans (by simpa using hdn 1 (by norm_num)))
    (h_loc_19600 φ₂ _ hφ₂ _ ⟨1, AdjoinSimple.algebraMap_gen K₁ (a 1)⟩)
  have hd₂ : finrank ℚ K₂ ≤ d * n ^ 2 := by
    have : Module.Free K₁ K₂ := Module.Free.of_divisionRing K₁ K₂
    rw [← Module.finrank_mul_finrank ℚ K₁ K₂, pow_two, ← mul_assoc]
    exact Nat.mul_le_mul hd₁ hm₂
  obtain ⟨h_loc_22255, h_le_429⟩ := root_extension_bound (d := d) hD hS h_loc_3969 h_le_5002 (h_loc_14653 2) hd₂
    (h_loc_19600 φ₃ _ h_loc_9172 _ ⟨2, AdjoinSimple.algebraMap_gen K₂ (a 2)⟩)
  have hd₃ : finrank ℚ K₃ ≤ d * n ^ 3 := by
    have : Module.Free K₂ K₃ := Module.Free.of_divisionRing K₂ K₃
    rw [← Module.finrank_mul_finrank ℚ K₂ K₃, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul hd₂ h_loc_22255
  have hmem : ∀ i, a i ∈ K₃ := by
    intro i
    fin_cases i
    · exact K₃.algebraMap_mem ⟨a 0, K₂.algebraMap_mem ⟨a 0, mem_adjoin_simple_self F (a 0)⟩⟩
    · exact K₃.algebraMap_mem ⟨a 1, mem_adjoin_simple_self K₁ (a 1)⟩
    · exact mem_adjoin_simple_self K₂ (a 2)
  have h_loc_5735 : ∀ i, P i ∈ K₃ := fun i => by
    rcases hPQ i with ⟨-, h⟩ | ⟨h, -, -⟩ <;> rw [h]
    · exact hmem i
    · exact K₃.one_mem
  have h_loc_25165 : ∀ i, Q i ∈ K₃ := fun i => by
    rcases hPQ i with ⟨h, -⟩ | ⟨-, h, -⟩ <;> rw [h]
    · exact K₃.one_mem
    · exact K₃.zero_mem
  have hE := arithmetic_size_bound_nonneg d n
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := n.cast_nonneg
  have hC : (n : ℝ) + 2 ≤ (n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * arithmetic_size_bound_1 d n + (n + 2) := by
    have : 0 ≤ ((n : ℝ) ^ 2 + n + 1) * arithmetic_size_bound_1 d n := mul_nonneg (by positivity) hE
    nlinarith [pow_nonneg form_nonneg_of_mem 3]
  refine ⟨K₃, inferInstance, inferInstance, φ₃.toAlgebra, fun i => ⟨P i, h_loc_5735 i⟩,
    fun i => ⟨Q i, h_loc_25165 i⟩, hd₃, ?_, ?_, ?_, ?_⟩
  · have h0 := log_abs_number_field_discr_nonneg_1 F
    have e₂ := h_loc_679.trans (add_le_add (mul_le_mul_of_nonneg_left h_le_6526 form_nonneg_of_mem) le_rfl)
    have e₃ := h_le_429.trans (add_le_add (mul_le_mul_of_nonneg_left e₂ form_nonneg_of_mem) le_rfl)
    refine e₃.trans (le_of_sub_nonneg ?_)
    have key : ((n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * arithmetic_size_bound_1 d n + (n + 2)) *
          (1 + polynomial_height f + Real.log |(discr F : ℝ)|) -
        (n * (n * (n * Real.log |(discr F : ℝ)| + arithmetic_size_bound_1 d n * (1 + polynomial_height f)) +
          arithmetic_size_bound_1 d n * (1 + polynomial_height f)) + arithmetic_size_bound_1 d n * (1 + polynomial_height f)) =
        (n : ℝ) ^ 3 * (1 + polynomial_height f) +
          ((n : ℝ) ^ 2 + n + 1) * arithmetic_size_bound_1 d n * Real.log |(discr F : ℝ)| +
          (n + 2) * (1 + polynomial_height f + Real.log |(discr F : ℝ)|) := by
      ring
    rw [key]
    positivity
  · intro i
    dsimp only
    have hC' : ((n : ℝ) + 2) * (1 + polynomial_height f) ≤
        ((n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * arithmetic_size_bound_1 d n + (n + 2)) * (1 + polynomial_height f) :=
      mul_le_mul_of_nonneg_right hC (by linarith)
    rcases hPQ i with ⟨hQ, hP⟩ | ⟨hP, hQ, -⟩
    · have hq : (⟨Q i, h_loc_25165 i⟩ : K₃) = 1 := Subtype.ext hQ
      rw [hq, height_singleton_le, add_zero]
      exact (h_loc_19600 φ₃ _ h_loc_9172 _ ⟨i, hP⟩).trans hC'
    · have hp : (⟨P i, h_loc_5735 i⟩ : K₃) = 1 := Subtype.ext hP
      have hq : (⟨Q i, h_loc_25165 i⟩ : K₃) = 0 := Subtype.ext hQ
      rw [hp, hq, height_singleton_le, height_zero, add_zero]
      exact (mul_nonneg (by linarith) (by linarith)).trans hC'
  · intro i j hij h
    apply hdist i j hij
    simpa using congrArg Subtype.val h
  · intro i
    dsimp only
    rcases hPQ i with ⟨hQ, hP⟩ | ⟨hP, hQ, hlt⟩
    · refine Or.inl ⟨Subtype.ext hQ, ?_⟩
      rw [IsRoot.def]
      apply (algebraMap K₃ (AlgebraicClosure F)).injective
      rw [map_zero, eval_map, hom_eval₂, RingHom.algebraMap_toAlgebra, h_loc_9172, ← aeval_def]
      change aeval (P i) f = 0
      rw [hP]
      exact ha i
    · exact Or.inr ⟨Subtype.ext hP, Subtype.ext hQ, hlt⟩

def adjoin_generator_degree_bound (d n : ℕ) : ℕ :=
  n ^ 3 + (n ^ 2 + n + 1) * (2 * d * n ^ 4 * ((d * n ^ 3 + 1) * (n + 2) + 1)) + (n + 2)

theorem exists_extension_of_integral_coefficients (d n : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (f : F[X]) (pairing_neg_left : f.natDegree ≤ n)
    (hroots : 3 ≤ polynomial_extension_index (AlgebraicClosure F) n f) (h_loc_16179 : ∀ i, IsIntegral ℤ (f.coeff i)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (p q : Fin 3 → L),
      finrank ℚ L ≤ d * n ^ 3 ∧
      Real.log |(discr L : ℝ)| ≤
        adjoin_generator_degree_bound d n * (1 + polynomial_height f + Real.log |(discr F : ℝ)|) ∧
      (∀ i, ht (p i) + ht (q i) ≤ adjoin_generator_degree_bound d n * (1 + polynomial_height f)) ∧
      (∀ i j, i ≠ j → p i * q j - p j * q i ≠ 0) ∧
      (∀ i, (q i = 1 ∧ (f.map (algebraMap F L)).IsRoot (p i)) ∨
        (p i = 1 ∧ q i = 0 ∧ f.natDegree < n)) := by
  obtain ⟨C, hCe, -, hC⟩ := uniform_number_field_polynomial_bound_1 dedekind_norm_condition_holds_1 d n
  have e : (adjoin_generator_degree_bound d n : ℝ) = C := by
    rw [hCe, adjoin_generator_degree_bound, arithmetic_size_bound_1]
    push_cast
    ring
  rw [e]
  exact hC F hd f pairing_neg_left hroots h_loc_16179

private theorem le_exp_neg_one_of_lt_one_2 {γ : WithZero (Multiplicative ℤ)} (h : γ < 1) : γ ≤ WithZero.exp (-1) := by
  rcases eq_or_ne γ 0 with rfl | h0
  · exact zero_le
  · rw [← WithZero.exp_log h0] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]
    omega

private theorem valuation_eval_bivariate_bound {L : Type} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) (n : ℕ) {g : L[X]} (hg : ∀ i, v.valuation L (g.coeff i) ≤ 1)
    {x z : L} (hx : v.valuation L x ≤ 1) (hz : v.valuation L z ≤ 1) :
    v.valuation L (eval_bivariate n g x z) ≤ 1 := by
  unfold eval_bivariate
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow]
  exact mul_le_one' (mul_le_one' (hg i) (pow_le_one' hx _)) (pow_le_one' hz _)

open Classical in
theorem integral_polynomial_discriminant_estimate {L : Type} [Field L] [NumberField L] {ε A : ℝ}
    (hA : ∀ y : L, y ≠ 0 → y ≠ 1 →
      ht y ≤ (1 + ε) * logarithmicRadical_1 y + A * (1 + Real.log |(discr L : ℝ)|))
    (hε : 0 ≤ ε) {n : ℕ} {g : L[X]} (hg : g.natDegree ≤ n)
    (h_loc_16179 : ∀ i, IsIntegral ℤ (g.coeff i)) (p q : Fin 3 → L)
    (hD : ∀ i j, i ≠ j → p i * q j - p j * q i ≠ 0)
    (exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ i, (q i = 1 ∧ g.IsRoot (p i)) ∨ (p i = 1 ∧ q i = 0 ∧ g.natDegree < n))
    (S : Finset (HeightOneSpectrum (𝓞 L))) (μ w x z : L) (hμ : μ ≠ 0) (hw : integral_outside_places S w)
    (hz : z ≠ 0) (hx : is_integral_outside S x) (h_mem_158 : is_integral_outside S z)
    (hF : eval_bivariate n g x z = μ * w) :
    ht (x / z) ≤ (1 + ε) * (finite_prime_weight S + ht μ) +
      (1 + ε) * (8 * ∑ i, (ht (p i) + ht (q i)) + 6) +
      A * (1 + Real.log |(discr L : ℝ)|) + 5 * ∑ i, (ht (p i) + ht (q i)) + 5 := by
  obtain ⟨D, h_arg_1973⟩ : ∃ D : Fin 3 → Fin 3 → L, D = fun i j => p i * q j - p j * q i := ⟨_, rfl⟩
  obtain ⟨ℓ, h_arg_12439⟩ : ∃ ℓ : Fin 3 → L, ℓ = fun i => q i * x - p i * z := ⟨_, rfl⟩
  have h_loc_14352 : ∀ i j, i ≠ j → D i j ≠ 0 := fun i j h => by simpa [h_arg_1973] using hD i j h
  have h_loc_7145 : w ≠ 0 := hw.1
  have h_ne_zero_505 : ∀ i, ℓ i ≠ 0 := by
    intro i
    rcases exists_ad_nilpotent_eigenvector_of_row_pairings i with ⟨hq, hr⟩ | ⟨hp, hq, -⟩
    · intro h0
      have hxz : x / z = p i := by
        have : x = p i * z := by simpa [h_arg_12439, hq, sub_eq_zero] using h0
        rw [this, mul_div_cancel_right₀ _ hz]
      have := eval_bivariate_eq_mul_eval_div hg x hz
      rw [hxz, hr.eq_zero, mul_zero, hF] at this
      exact mul_ne_zero hμ h_loc_7145 this
    · simpa [h_arg_12439, hp, hq] using hz
  set h_loc_13693 := (prime_support μ).filter (· ∉ S) with hTμ
  set B := prime_support (p 0) ∪ prime_support (p 1) ∪ prime_support (p 2) ∪
    prime_support (D 1 2) ∪ prime_support (D 2 0) ∪ prime_support (D 0 1) with hB
  set T := S ∪ h_loc_13693 ∪ B with hT
  have hint : ∀ (v : HeightOneSpectrum (𝓞 L)) i, v.valuation L (g.coeff i) ≤ 1 :=
    fun v i => valuation_le_one_of_is_integral_of_bounded v (h_loc_16179 i)
  have hunit : ∀ {y : L} (v : HeightOneSpectrum (𝓞 L)), y ≠ 0 → v ∉ prime_support y →
      v.valuation L y = 1 := fun {y} v hy wed_100 => by
    by_contra h
    exact wed_100 ((mem_valuation_support_iff hy).2 h)
  have hle : ∀ {y : L} (v : HeightOneSpectrum (𝓞 L)), v ∉ prime_support y →
      v.valuation L y ≤ 1 := fun {y} v wed_100 => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · exact (hunit v hy wed_100).le
  have h_ne_zero_144 : ∀ v ∉ T, ∀ i, v.valuation L (ℓ i) = 1 := by
    intro v wed_100 i
    have h_mem_1658 : v ∉ S := fun h => wed_100 (by simp [hT, h])
    have h_loc_25155 : v ∉ h_loc_13693 := fun h => wed_100 (by simp [hT, h])
    have hp0 : v ∉ prime_support (p 0) := fun h => wed_100 (by simp [hT, hB, h])
    have hp1 : v ∉ prime_support (p 1) := fun h => wed_100 (by simp [hT, hB, h])
    have hp2 : v ∉ prime_support (p 2) := fun h => wed_100 (by simp [hT, hB, h])
    have h_loc_15809 : v.valuation L μ = 1 := by
      refine hunit v hμ fun h => h_loc_25155 ?_
      simp [hTμ, h, h_mem_1658]
    have h_loc_15202 : v.valuation L (eval_bivariate n g x z) = 1 := by
      rw [hF, map_mul, h_loc_15809, hw.2 v h_mem_1658, one_mul]
    have h_loc_17970 : ∀ j, v.valuation L (p j) ≤ 1 := by
      intro j
      fin_cases j
      · exact hle v hp0
      · exact hle v hp1
      · exact hle v hp2
    rcases exists_ad_nilpotent_eigenvector_of_row_pairings i with ⟨hq, hr⟩ | ⟨hp, hq, hlt⟩
    · simpa [h_arg_12439, hq] using
        valuation_eval_of_integral_root v hg (hint v) hr (h_loc_17970 i) (hx v h_mem_1658) (h_mem_158 v h_mem_1658) h_loc_15202
    · simpa [h_arg_12439, hp, hq] using
        valuation_eval_integral_coefficients v hlt (hint v) (hx v h_mem_1658) (h_mem_158 v h_mem_1658) h_loc_15202
  have h_loc_17076 : ∀ v ∉ T, v.valuation L (D 1 2) = 1 ∧ v.valuation L (D 2 0) = 1 ∧
      v.valuation L (D 0 1) = 1 := by
    intro v wed_100
    have h12 : v ∉ prime_support (D 1 2) := fun h => wed_100 (by simp [hT, hB, h])
    have h_le_6587 : v ∉ prime_support (D 2 0) := fun h => wed_100 (by simp [hT, hB, h])
    have hei_103 : v ∉ prime_support (D 0 1) := fun h => wed_100 (by simp [hT, hB, h])
    exact ⟨hunit v (h_loc_14352 1 2 (by decide)) h12, hunit v (h_loc_14352 2 0 (by decide)) h_le_6587,
      hunit v (h_loc_14352 0 1 (by decide)) hei_103⟩
  have hN : -(D 1 2 * ℓ 0) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (h_loc_14352 1 2 (by decide)) (h_ne_zero_505 0))
  have h_exists_127 : D 2 0 * ℓ 1 ≠ 0 := mul_ne_zero (h_loc_14352 2 0 (by decide)) (h_ne_zero_505 1)
  have hdiff : -(D 1 2 * ℓ 0) - D 2 0 * ℓ 1 = D 0 1 * ℓ 2 := by
    simp only [h_arg_1973, h_arg_12439]
    ring
  have h_loc_9209 : -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) ≠ 0 := div_ne_zero hN h_exists_127
  have h_ne_48 : -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq h_exists_127]
    intro h
    rw [h, sub_self] at hdiff
    exact mul_ne_zero (h_loc_14352 0 1 (by decide)) (h_ne_zero_505 2) hdiff.symm
  have h_loc_20092 : -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) - 1 = D 0 1 * ℓ 2 / (D 2 0 * ℓ 1) := by
    rw [div_sub_one h_exists_127, hdiff]
  have h_loc_6105 : logarithmicRadical_1 (-(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1)) ≤ finite_prime_weight T := by
    refine log_radical_le_of_unit_outside T fun v wed_100 => ⟨?_, ?_⟩
    · rw [map_div₀, Valuation.map_neg, map_mul, map_mul, (h_loc_17076 v wed_100).1, (h_loc_17076 v wed_100).2.1,
        h_ne_zero_144 v wed_100 0, h_ne_zero_144 v wed_100 1]
      simp
    · rw [h_loc_20092, map_div₀, map_mul, map_mul, (h_loc_17076 v wed_100).2.1, (h_loc_17076 v wed_100).2.2, h_ne_zero_144 v wed_100 1,
        h_ne_zero_144 v wed_100 2]
      simp
  have h_le_627 : finite_prime_weight h_loc_13693 ≤ ht μ := by
    have h := prime_weight_mul_le_height hμ h_loc_13693 1 fun v wed_100 => by
      rw [hTμ, Finset.mem_filter] at wed_100
      have eva_108 : v.valuation L μ ≠ 1 := (mem_valuation_support_iff hμ).1 wed_100.1
      have h_le_3971 := valuation_eval_bivariate_bound v n (hint v) (hx v wed_100.2) (h_mem_158 v wed_100.2)
      rw [hF, map_mul, hw.2 v wed_100.2, mul_one] at h_le_3971
      simpa using le_exp_neg_one_of_lt_one_2 (lt_of_le_of_ne h_le_3971 eva_108)
    simpa using h
  have h_loc_22652 : finite_prime_weight B ≤ 2 * (ht (p 0) + ht (p 1) + ht (p 2) + ht (D 1 2) + ht (D 2 0) +
      ht (D 0 1)) := by
    have u1 := ideal_bound_union_le (prime_support (p 0) ∪ prime_support (p 1) ∪ prime_support (p 2) ∪
      prime_support (D 1 2) ∪ prime_support (D 2 0)) (prime_support (D 0 1))
    have mem_subfield_of_algebraic_sequence := ideal_bound_union_le (prime_support (p 0) ∪ prime_support (p 1) ∪ prime_support (p 2) ∪
      prime_support (D 1 2)) (prime_support (D 2 0))
    have triple_sub_one_mul_eq_zero := ideal_bound_union_le (prime_support (p 0) ∪ prime_support (p 1) ∪
      prime_support (p 2)) (prime_support (D 1 2))
    have u4 := ideal_bound_union_le (prime_support (p 0) ∪ prime_support (p 1)) (prime_support (p 2))
    have h_loc_20248 := ideal_bound_union_le (prime_support (p 0)) (prime_support (p 1))
    have s0 := ideal_height_le_twice_height (p 0)
    have s1 := ideal_height_le_twice_height (p 1)
    have s2 := ideal_height_le_twice_height (p 2)
    have mul_vec_eq_zero_of_det_ne_zero := ideal_height_le_twice_height (D 1 2)
    have determinant_product_equations_of_pos := ideal_height_le_twice_height (D 2 0)
    have det_102 := ideal_height_le_twice_height (D 0 1)
    rw [hB]
    linarith
  have h_le_3913 : finite_prime_weight T ≤ finite_prime_weight S + ht μ + finite_prime_weight B := by
    have u1 := ideal_bound_union_le (S ∪ h_loc_13693) B
    have mem_subfield_of_algebraic_sequence := ideal_bound_union_le S h_loc_13693
    rw [hT]
    linarith
  have h_loc_17854 : ∀ i j, ht (D i j) ≤ ht (p i) + ht (q j) + ht (p j) + ht (q i) + Real.log 2 := by
    intro i j
    have h1 := height_sub_le_1 (p i * q j) (p j * q i)
    have h2 := height_mul_le_2 (p i) (q j)
    have h3 := height_mul_le_2 (p j) (q i)
    rw [h_arg_1973]
    linarith
  have exc_100 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have h_loc_11107 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have dif_105 : -(D 1 2 * q 0) * -(D 2 0 * p 1) - D 1 2 * p 0 * (D 2 0 * q 1) ≠ 0 := by
    have h : -(D 1 2 * q 0) * -(D 2 0 * p 1) - D 1 2 * p 0 * (D 2 0 * q 1) =
        D 1 2 * D 2 0 * D 1 0 := by
      simp only [h_arg_1973]
      ring
    rw [h]
    exact mul_ne_zero (mul_ne_zero (h_loc_14352 1 2 (by decide)) (h_loc_14352 2 0 (by decide)))
      (h_loc_14352 1 0 (by decide))
  have h_loc_2849 := height_le_mobius_height_add (-(D 1 2 * q 0)) (D 1 2 * p 0) (D 2 0 * q 1)
    (-(D 2 0 * p 1)) x z dif_105
  have h_loc_14436 : (-(D 1 2 * q 0) * x + D 1 2 * p 0 * z) / (D 2 0 * q 1 * x + -(D 2 0 * p 1) * z) =
      -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) := by
    congr 1 <;> (simp only [h_arg_12439]; ring)
  rw [h_loc_14436, height_neg, height_neg] at h_loc_2849
  have m1 := height_mul_le_2 (D 1 2) (q 0)
  have dot_product_singleton_words := height_mul_le_2 (D 1 2) (p 0)
  have ad_cube_apply_eq_ad_apply := height_mul_le_2 (D 2 0) (q 1)
  have number_field_polynomial_data_2 := height_mul_le_2 (D 2 0) (p 1)
  have habc := hA _ h_loc_9209 h_ne_48
  have hypersurface_presentation_fst_snd := h_loc_17854 1 2
  have h_loc_1718 := h_loc_17854 2 0
  have residue_specialization_eval_ne_zero := h_loc_17854 0 1
  have hp0 := ht_nonneg_of_number_field (p 0)
  have hp1 := ht_nonneg_of_number_field (p 1)
  have hp2 := ht_nonneg_of_number_field (p 2)
  have tan_101 := ht_nonneg_of_number_field (q 0)
  have tangent_size_one_of_height_axioms := ht_nonneg_of_number_field (q 1)
  have rat_norm_inv_two_le_one := ht_nonneg_of_number_field (q 2)
  simp only [Fin.sum_univ_three]
  have h_loc_15676 : logarithmicRadical_1 (-(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1)) ≤ finite_prime_weight S + ht μ +
      (8 * (ht (p 0) + ht (q 0) + (ht (p 1) + ht (q 1)) + (ht (p 2) + ht (q 2))) + 6) := by
    linarith
  have := mul_le_mul_of_nonneg_left h_loc_15676 (by linarith : (0 : ℝ) ≤ 1 + ε)
  nlinarith

end IntegralModel
