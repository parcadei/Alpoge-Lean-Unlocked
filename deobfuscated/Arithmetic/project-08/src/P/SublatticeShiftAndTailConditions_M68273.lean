module
public import P.DedekindIntegralityCondition_M09629
public import P.ValuationComparisonOfLinearForms_M78168

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1.IntermediateNumberField_2
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel

section h_arg_2914
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def bounded_field_expression (F : Type) [Field F] [Algebra F K] (t y : K) (n d : ℕ) (f : K) : Prop :=
  ∃ (A : F[X][X]) (B : F[X]), B ≠ 0 ∧ DegreeLe_1 A n ∧ B.natDegree ≤ d ∧
    aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y

private theorem bounded_field_expression.mono {t y f : K} {n d n' d' : ℕ} (h : bounded_field_expression F t y n d f) (hn : n ≤ n') (hd
    : d ≤ d') :
    bounded_field_expression F t y n' d' f := by
  obtain ⟨A, B, hB, hA, h_le_2249, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hn, fun i => (hA.2 i).trans hn⟩, h_le_2249.trans hd, he⟩

private theorem bounded_of_module_limit [NumberField F] {t y f : K} {g : ℕ} {H : ℝ} (h : SubmoduleLimitModel F t y g H f) :
    bounded_field_expression F t y g g f := by
  obtain ⟨A, B, hB, hA, h_le_2249, -, -, he⟩ := h
  exact ⟨A, B, hB, hA, h_le_2249, he⟩

private theorem abc_height_nonneg [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem ht_zero_5 [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private theorem differential_cover_transform [NumberField F] {t y f : K} {g : ℕ} (h : bounded_field_expression F t y g g f) : ∃ H : ℝ,
    SubmoduleLimitModel F t y g H f := by
  classical
  obtain ⟨A, B, hB, hA, h_le_2249, he⟩ := h
  set H : ℝ := (∑ i ∈ A.support, ∑ j ∈ (A.coeff i).support, ht ((A.coeff i).coeff j)) +
    ∑ j ∈ B.support, ht (B.coeff j)
  have h1 : 0 ≤ ∑ i ∈ A.support, ∑ j ∈ (A.coeff i).support, ht ((A.coeff i).coeff j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abc_height_nonneg _
  have h2 : 0 ≤ ∑ j ∈ B.support, ht (B.coeff j) := Finset.sum_nonneg fun j _ => abc_height_nonneg _
  refine ⟨H, A, B, hB, hA, h_le_2249, fun i j => ?_, fun j => ?_, he⟩
  · by_cases hij : (A.coeff i).coeff j = 0
    · rw [hij, ht_zero_5]; linarith
    · have hi : i ∈ A.support := by
        rw [Polynomial.mem_support_iff]; intro h0; rw [h0] at hij; exact hij (coeff_zero j)
      have hj : j ∈ (A.coeff i).support := Polynomial.mem_support_iff.mpr hij
      have := (Finset.single_le_sum (fun j _ => abc_height_nonneg ((A.coeff i).coeff j)) hj).trans
        (Finset.single_le_sum (f := fun i => ∑ j ∈ (A.coeff i).support, ht ((A.coeff i).coeff j))
          (fun i _ => Finset.sum_nonneg fun j _ => abc_height_nonneg _) hi)
      linarith
  · by_cases hj : B.coeff j = 0
    · rw [hj, ht_zero_5]; linarith
    · have := Finset.single_le_sum (fun j _ => abc_height_nonneg (B.coeff j))
          (Polynomial.mem_support_iff.mpr hj)
      linarith

private theorem bounded_zero (t y : K) (n d : ℕ) : bounded_field_expression F t y n d 0 :=
  ⟨0, 1, one_ne_zero, ⟨by simp, fun i => by simp⟩, by simp, by simp⟩

private theorem bounded_field_expression.add {t y a b : K} {n n₁ n₂ d₁ d₂ : ℕ} (ha : bounded_field_expression F t y n₁ d₁ a)
    (hb : bounded_field_expression F t y n₂ d₂ b) (h₁ : n₁ + d₂ ≤ n) (h₂ : n₂ + d₁ ≤ n) :
    bounded_field_expression F t y n (d₁ + d₂) (a + b) := by
  obtain ⟨A₁, B₁, hB₁, hA₁, hd₁, he₁⟩ := ha
  obtain ⟨A₂, B₂, hB₂, hA₂, hd₂, he₂⟩ := hb
  refine ⟨C B₂ * A₁ + C B₁ * A₂, B₁ * B₂, mul_ne_zero hB₁ hB₂, ⟨?_, fun i => ?_⟩, ?_, ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (hA₁.1.trans (by omega))
    · exact (natDegree_C_mul_le _ _).trans (hA₂.1.trans (by omega))
  · rw [coeff_add, coeff_C_mul, coeff_C_mul]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by have := hA₁.2 i; omega)
    · exact natDegree_mul_le.trans (by have := hA₂.2 i; omega)
  · exact natDegree_mul_le.trans (by omega)
  · simp only [eval₂_add, eval₂_mul, eval₂_C, map_mul, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom] at he₁ he₂ ⊢
    linear_combination (aeval t B₂) * he₁ + (aeval t B₁) * he₂

private theorem bounded_field_expression.bounded_const_mul_pow_mul {t y f : K} {n d : ℕ} (h : bounded_field_expression F t y n d f) (c : F) (j : ℕ)
    :
    bounded_field_expression F t y (n + j) d (algebraMap F K c * t ^ j * f) := by
  obtain ⟨A, B, hB, hA, h_le_2249, he⟩ := h
  refine ⟨C (C c * X ^ j) * A, B, hB, ⟨?_, fun i => ?_⟩, h_le_2249, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (by omega))
  · rw [coeff_C_mul]
    exact natDegree_mul_le.trans (by have := hA.2 i; have := natDegree_C_mul_X_pow_le c j; omega)
  · simp only [eval₂_mul, eval₂_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at he ⊢
    simp only [map_mul, map_pow, aeval_C, aeval_X]
    linear_combination (algebraMap F K c * t ^ j) * he

private theorem bounded_finset_sum {ι : Type} (s : Finset ι) (t y : K) (f : ι → K) {n₀ d₀ : ℕ}
    (h : ∀ i ∈ s, bounded_field_expression F t y n₀ d₀ (f i)) :
    bounded_field_expression F t y (n₀ + s.card * d₀) (s.card * d₀) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_zero (F := F) t y n₀ 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have := bounded_field_expression.add h1 h2 (n := n₀ + (s.card + 1) * d₀) (by nlinarith) (by nlinarith)
    convert this using 1
    ring

private theorem encard_biunion_le {ι α : Type} (s : Finset ι) (A : ι → Set α) :
    (⋃ i ∈ s, A i).encard ≤ ∑ i ∈ s, (A i).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

private theorem value_add_1 [NumberField F] (h_subset_62 : ded_100) (O : poi_100 F K) {a b : K} (ha :
    a ∈ O.1) (hb : b ∈ O.1) :
    value_1 O (a + b) = value_1 O a + value_1 O b := by
  obtain ⟨φ, hφ, -, -⟩ := (h_subset_62 F K).1 O
  rw [← hφ ⟨a + b, add_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_add]
  rfl

private theorem poi_101 [NumberField F] (h_subset_62 : ded_100) (O : poi_100 F K) {a b : K} (ha :
    a ∈ O.1) (hb : b ∈ O.1) :
    value_1 O (a * b) = value_1 O a * value_1 O b := by
  obtain ⟨φ, hφ, -, -⟩ := (h_subset_62 F K).1 O
  rw [← hφ ⟨a * b, mul_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_mul]
  rfl

private theorem value_linear_combination_1 [NumberField F] (h_subset_62 : ded_100) (O : poi_100 F K) {ι : Type} (s :
    Finset ι) (c : ι → F)
    (f : ι → K) (hf : ∀ i ∈ s, f i ∈ O.1) :
    value_1 O (∑ i ∈ s, algebraMap F K (c i) * f i) = ∑ i ∈ s, c i * value_1 O (f i) := by
  classical
  have hc : ∀ c : F, algebraMap F K c ∈ O.1 := O.2.1
  induction s using Finset.induction_on with
  | empty =>
    simpa using (h_subset_62 F K).1 O |>.elim fun φ h => h.2.1 0
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ O.1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, value_add_1 h_subset_62 O
      (mul_mem (hc _) (hf a (Finset.mem_insert_self a s)))
      (Subring.sum_mem _ fun i hi => mul_mem (hc _) (hs i hi)), ih hs,
      poi_101 h_subset_62 O (hc _) (hf a (Finset.mem_insert_self a s))]
    obtain ⟨φ, -, wed_100, -⟩ := (h_subset_62 F K).1 O
    rw [wed_100]

private theorem zero_set_of_linear_combination [NumberField F] (h_mem_2241 : reduced_period_basis_and_differential_laws) {G : ℕ → ℕ} (h_loc_4793 : chart_representation_and_extension_laws G)
    {𝓑 : Med_100 F K} {P₁ : F[X][X]} {y : K} {g₂ : ℕ} {H₁ : ℝ} (hS : Sized_1 𝓑 P₁ y g₂ H₁)
    (c : 𝓑.sta_100 → F) (hc : c ≠ 0) :
    {O : poi_100 F K | value_1 O (∑ b, algebraMap F K (c b) * 𝓑.s b) = 0}.encard ≤ G ((g₂ + 2) ^ 2) :=
        by
  classical
  set f := ∑ b, algebraMap F K (c b) * 𝓑.s b
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    intro h0
    apply hc
    have hli := (h_mem_2241 F K 𝓑).1
    rw [Fintype.linearIndependent_iff] at hli
    funext b
    refine hli c ?_ b
    simpa [f, Algebra.smul_def] using h0
  have h_loc_5629 : ∀ b ∈ (Finset.univ : Finset 𝓑.sta_100),
      bounded_field_expression F 𝓑.t y (2 * g₂) g₂ (algebraMap F K (c b) * 𝓑.s b) := by
    intro b _
    have h := (bounded_of_module_limit (hS.basis b.1).2).bounded_const_mul_pow_mul (c b) (b.2 : ℕ)
    have hj : (b.2 : ℕ) ≤ g₂ := by have := b.2.2; have := hS.degree_le_card_standard_monomials b.1; omega
    have h' := h.mono (n' := 2 * g₂) (d' := g₂) (by omega) le_rfl
    simpa [Med_100.s, mul_assoc] using h'
  have hsum := bounded_finset_sum Finset.univ 𝓑.t y _ h_loc_5629
  have hcard : (Finset.univ : Finset 𝓑.sta_100).card ≤ g₂ := hS.card_le
  have hR := hsum.mono (n' := (g₂ + 2) ^ 2) (d' := (g₂ + 2) ^ 2) (by nlinarith) (by nlinarith)
  obtain ⟨transform_lift_condition_1, h_loc_6203⟩ := differential_cover_transform hR
  set H' := max H₁ transform_lift_condition_1
  have h_loc_22674 : SubmoduleLimitModel F 𝓑.t y ((g₂ + 2) ^ 2) H' f := by
    obtain ⟨A, B, hB, hA, h_le_2249, h_loc_8034, h_ne_zero_85, he⟩ := h_loc_6203
    exact ⟨A, B, hB, hA, h_le_2249, fun i j => (h_loc_8034 i j).trans (le_max_right _ _),
      fun j => (h_ne_zero_85 j).trans (le_max_right _ _), he⟩
  have exists_weighted_homogeneous_monic_relation : DegreeLe_1 P₁ ((g₂ + 2) ^ 2) :=
    ⟨hS.degree.1.trans (by nlinarith), fun i => (hS.degree.2 i).trans (by nlinarith)⟩
  have hL := ((h_loc_4793 F K P₁ 𝓑.t y 𝓑.D ((g₂ + 2) ^ 2) H' hS.model 𝓑.derivation_eq exists_weighted_homogeneous_monic_relation
    (hS.height_le.trans (le_max_left _ _))).2 f f h_loc_22674 h_loc_22674).2.1 eq_zero_of_rat_mul_integral
  exact (Set.encard_le_encard fun O hO => Or.inl hO).trans hL

end h_arg_2914

section Points
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]


private theorem ht_one : ht (1 : F) = 0 := by
  simp [ht, Height.logHeight₁_one]

private theorem binary_height_nonneg (P : F[X][X]) : 0 ≤ height_1 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abc_height_nonneg _

private theorem point_value_zero (h_subset_62 : ded_100) (O : poi_100 F K) : value_1 O 0 = 0 := by
  obtain ⟨φ, hφ, -, -⟩ := (h_subset_62 F K).1 O
  have := hφ 0
  simpa using this.symm

omit [NumberField F] in
private theorem mem_of_value_ne_zero {O : poi_100 F K} {f : K} (h : value_1 O f ≠ 0) : f ∈ O.1 := by
  by_contra hf
  exact h (by simp [value_1, hf])

private theorem encard_union_le_mul {ι α : Type} (s : Finset ι) (A : ι → Set α) (c : ℕ∞)
    (h : ∀ i ∈ s, (A i).encard ≤ c) : (⋃ i ∈ s, A i).encard ≤ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
    refine (Set.encard_union_le _ _).trans ?_
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    push_cast
    ring

private theorem encard_union_le_add {α : Type} {s t : Set α} {a b : ℕ∞} (hs : s.encard ≤ a)
    (ht : t.encard ≤ b) : (s ∪ t).encard ≤ a + b :=
  (Set.encard_union_le s t).trans (add_le_add hs ht)

omit [NumberField F] [Field K] [Algebra F K] in
private theorem nat_degree_det_le_2 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n F[X]) {b :
    ℕ}
    (h : ∀ i j, (A i j).natDegree ≤ b) : A.det.natDegree ≤ Fintype.card n * b := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  calc ∑ i, (A (σ i) i).natDegree ≤ ∑ _i : n, b := Finset.sum_le_sum fun i _ => h _ _
    _ = Fintype.card n * b := by simp

omit [NumberField F] in
private theorem table_constant_term_eval (𝓑 : Med_100 F K) (l l' : Fin (𝓑.m + 1)) :
    Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω l') =
      ((𝓑.m + 1 : ℕ) : F⟮𝓑.t⟯) * aeval (AdjoinSimple.gen F 𝓑.t) (𝓑.table l l' 0) := by
  have hgen : ∀ p : F[X], algebraMap F⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen F 𝓑.t) p) = aeval 𝓑.t p :=
    fun p => by rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  rw [𝓑.mul_eq, map_sum, Finset.sum_eq_single 0]
  · rw [𝓑.pow_zero_eq, mul_one, ← hgen, Algebra.trace_algebraMap, finrank_eq_card_basis 𝓑.ω,
        Fintype.card_fin,
      nsmul_eq_mul]
  · intro a _ ha
    rw [← hgen, ← Algebra.smul_def, LinearMap.map_smul, 𝓑.trace_power_specialization a ha, smul_zero]
  · simp

private theorem period_table_det_ne_zero (𝓑 : Med_100 F K) :
    (Matrix.of fun l l' => 𝓑.table l l' 0).det ≠ 0 := by
  intro h
  have : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have : Algebra.IsSeparable F⟮𝓑.t⟯ K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  apply Algebra.discr_not_zero_of_basis F⟮𝓑.t⟯ 𝓑.ω
  set ψ := (aeval (AdjoinSimple.gen F 𝓑.t) : F[X] →ₐ[F] F⟮𝓑.t⟯).toRingHom
  have hM : Algebra.traceMatrix F⟮𝓑.t⟯ 𝓑.ω =
      ((𝓑.m + 1 : ℕ) : F⟮𝓑.t⟯) • (Matrix.of fun l l' => 𝓑.table l l' 0).map ψ := by
    ext l l'
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, table_constant_term_eval]
    simp [ψ, Matrix.smul_apply]
  rw [Algebra.discr_def, hM, Matrix.det_smul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h,
      map_zero,
    mul_zero]

def SublatticeShiftAndTailConditions (𝓑 : Med_100 F K) (y t₀ y₀ : K) (A H₁ : ℝ) (O : poi_100 F K) : Prop :=
  (∀ f ∈ O.1, 𝓑.D f ∈ O.1) ∧
  (Matrix.of fun l l' => 𝓑.table l l' 0).det.eval (value_1 O 𝓑.t) ≠ 0 ∧
  (∀ e ≤ Fintype.card 𝓑.sta_100, value_1 O 𝓑.t ≠ (e : ℕ)) ∧
  (∀ f, f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual → f ∈ O.1) ∧
  ht (value_1 O y) ≤ A * (1 + H₁ + ht (value_1 O 𝓑.t)) ∧
  (∀ l, ht (value_1 O (𝓑.ω l)) ≤ A * (1 + H₁ + ht (value_1 O 𝓑.t) + ht (value_1 O y)) ∧
    ht (value_1 O (𝓑.dual l)) ≤ A * (1 + H₁ + ht (value_1 O 𝓑.t) + ht (value_1 O y))) ∧
  ht (value_1 O 𝓑.t) ≤ A * (1 + H₁ + ht (value_1 O t₀)) ∧
  ht (value_1 O t₀) ≤ A * (1 + H₁ + ht (value_1 O 𝓑.t) + ht (value_1 O y)) ∧
  ht (value_1 O y₀) ≤ A * (1 + H₁ + ht (value_1 O 𝓑.t) + ht (value_1 O y))

theorem limit_model_coordinate_bound (h_subset_62 : ded_100) {G : ℕ → ℕ} (h_loc_4793 : chart_representation_and_extension_laws G)
    (hC : IsCurveFunctionField F K) {𝓑 : Med_100 F K} {P₁ : F[X][X]} {y t₀ y₀ : K} {g₂ : ℕ} {H₁ : ℝ}
    (hS : Sized_1 𝓑 P₁ y g₂ H₁) (ht₀ : SubmoduleLimitModel F 𝓑.t y g₂ H₁ t₀) (hy₀ : SubmoduleLimitModel F 𝓑.t y g₂ H₁ y₀)
    (trace_bound_of_entry_bounds : Transcendental F t₀) (hG : 1 ≤ G g₂) :
    ∃ CoprimeTripleSequence : Set (poi_100 F K), CoprimeTripleSequence.encard ≤ ((8 * g₂ ^ 3 + 8) * G g₂ : ℕ) ∧
      ∀ O ∉ CoprimeTripleSequence, SublatticeShiftAndTailConditions 𝓑 y t₀ y₀ (G g₂) H₁ O := by
  classical
  have hfd : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hrank : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have hm : 𝓑.m + 1 ≤ g₂ := by
    rw [← hrank, ← hS.model.natDegree_eq]; exact hS.degree.1
  have hH₁ : 0 ≤ H₁ := (binary_height_nonneg P₁).trans hS.height_le
  have hei_103 : ∀ x : F, x = 0 ∨ x = 1 → ht x ≤ H₁ := by
    rintro x (rfl | rfl)
    · rw [ht_zero_5]; exact hH₁
    · rw [ht_one]; exact hH₁
  have h_loc_7742 : SubmoduleLimitModel F 𝓑.t y g₂ H₁ 𝓑.t := by
    refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => hei_103 _ ?_, fun j => hei_103
        _ ?_, by simp⟩
    · rw [coeff_C]; split_ifs <;> simp; omega
    · rw [coeff_C]; split_ifs
      · rw [coeff_X]; split_ifs <;> simp
      · simp
    · rw [coeff_one]; split_ifs <;> simp
  have h_le_1430 : SubmoduleLimitModel F 𝓑.t y g₂ H₁ y := by
    refine ⟨X, 1, one_ne_zero, ⟨by simp; omega, fun i => ?_⟩, by simp, fun i j => hei_103 _ ?_, fun j
        => hei_103 _ ?_, by simp⟩
    · rw [coeff_X]; split_ifs <;> simp
    · rw [coeff_X]; split_ifs
      · rw [coeff_one]; split_ifs <;> simp
      · simp
    · rw [coeff_one]; split_ifs <;> simp
  obtain ⟨h_ne_zero_677, h_loc_23921⟩ := h_loc_4793 F K P₁ 𝓑.t y 𝓑.D g₂ H₁ hS.model 𝓑.derivation_eq hS.degree hS.height_le
  have blm_100 : ∀ a, SubmoduleLimitModel F 𝓑.t y g₂ H₁ a → a ≠ 0 → ∃ S : Set (poi_100 F K), S.encard ≤ G g₂ ∧ ∀ O ∉ S,
      value_1 O a ≠ 0 ∧ ht (value_1 O a) ≤ G g₂ * (1 + H₁ + ht (value_1 O 𝓑.t) + ht (value_1 O y)) := by
    intro a ha ha0
    refine ⟨_, (h_loc_23921 a a ha ha).2.1 ha0, fun O hO => ?_⟩
    simpa only [Set.mem_ofPred_eq, not_or, not_lt] using hO
  have def_100 : ∀ a b, SubmoduleLimitModel F 𝓑.t y g₂ H₁ a → SubmoduleLimitModel F 𝓑.t y g₂ H₁ b → 𝓑.D a ≠ 0 → ∃ S : Set (poi_100 F K),
      S.encard ≤ G g₂ ∧ ∀ O ∉ S, ht (value_1 O b) ≤ G g₂ * (1 + H₁ + ht (value_1 O a)) := by
    intro a b ha hb h_loc_21159
    refine ⟨_, (h_loc_23921 a b ha hb).2.2 h_loc_21159, fun O hO => ?_⟩
    simpa only [Set.mem_ofPred_eq, not_lt] using hO
  have hlo_133 : ∀ c : F, {O : poi_100 F K | value_1 O 𝓑.t = c}.encard ≤ ((2 * g₂ : ℕ) : ℕ∞) := fun c =>
    ((h_subset_62 F K).2 𝓑.t 𝓑.transcendental hfd c).trans (by rw [hrank]; exact_mod_cast (by omega))
  have h_ne_zero_1149 : 𝓑.D t₀ ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := exists_separating_partial.mem_constants_of_derivative_eq_zero hC 𝓑 h
    exact trace_bound_of_entry_bounds (hc ▸ isAlgebraic_algebraMap c)
  have h_ne_zero_476 : t₀ ≠ 0 := by
    rintro rfl; exact trace_bound_of_entry_bounds isAlgebraic_zero
  obtain ⟨h_arg_8305, h_arg_7263, h_arg_12128⟩ := def_100 _ _ h_loc_7742 h_le_1430 (by rw [𝓑.derivation_eq]; exact one_ne_zero)
  obtain ⟨h_arg_4296, h_arg_13195, h_arg_2423⟩ := def_100 _ _ ht₀ h_loc_7742 h_ne_zero_1149
  obtain ⟨h_arg_2454, h_arg_9522, h_arg_13106⟩ := blm_100 _ ht₀ h_ne_zero_476
  obtain ⟨h_arg_9537, h_arg_3521, h_arg_11950⟩ : ∃ S : Set (poi_100 F K), S.encard ≤ G g₂ ∧ ∀ O ∉ S,
      ht (value_1 O y₀) ≤ G g₂ * (1 + H₁ + ht (value_1 O 𝓑.t) + ht (value_1 O y)) := by
    by_cases hy0 : y₀ = 0
    · refine ⟨∅, by simp, fun O _ => ?_⟩
      rw [hy0, point_value_zero h_subset_62, ht_zero_5]
      exact mul_nonneg (Nat.cast_nonneg _)
        (by linarith [abc_height_nonneg (value_1 O 𝓑.t), abc_height_nonneg (value_1 O y)])
    · obtain ⟨S, h1, h2⟩ := blm_100 y₀ hy₀ hy0
      exact ⟨S, h1, fun O hO => (h2 O hO).2⟩
  have hω : ∀ l, ∃ S : Set (poi_100 F K), S.encard ≤ G g₂ ∧ ∀ O ∉ S, value_1 O (𝓑.ω l) ≠ 0 ∧
      ht (value_1 O (𝓑.ω l)) ≤ G g₂ * (1 + H₁ + ht (value_1 O 𝓑.t) + ht (value_1 O y)) :=
    fun l => blm_100 _ (hS.basis l).1 (𝓑.ω.ne_zero l)
  have hd : ∀ l, ∃ S : Set (poi_100 F K), S.encard ≤ G g₂ ∧ ∀ O ∉ S, value_1 O (𝓑.dual l) ≠ 0 ∧
      ht (value_1 O (𝓑.dual l)) ≤ G g₂ * (1 + H₁ + ht (value_1 O 𝓑.t) + ht (value_1 O y)) := by
    intro l
    refine blm_100 _ (hS.basis l).2 fun h => ?_
    have := 𝓑.trace_dual_basis_mul l l
    simp [h] at this
  choose h_arg_13394 h_arg_10749 h_arg_3591 using hω
  choose HeightGrowthBounds hSd h_arg_2387 using hd
  set p := (Matrix.of fun l l' => 𝓑.table l l' 0).det with h_arg_135
  have hp : p ≠ 0 := period_table_det_ne_zero 𝓑
  have hpdeg : p.natDegree ≤ (𝓑.m + 1) * (2 * g₂) := by
    refine (nat_degree_det_le_2 _ fun l l' => ?_).trans (by rw [Fintype.card_fin])
    simp only [Matrix.of_apply]
    by_cases h : 𝓑.table l l' 0 = 0
    · simp [h]
    · have := 𝓑.transition_compatibility l l' 0 h
      have := hS.degree_le_card_standard_monomials l
      have := hS.degree_le_card_standard_monomials l'
      omega
  set h_loc_5754 := ⋃ c ∈ p.roots.toFinset, {O : poi_100 F K | value_1 O 𝓑.t = c}
  set h_loc_3831 := ⋃ e ∈ Finset.range (Fintype.card 𝓑.sta_100 + 1), {O : poi_100 F K | value_1 O 𝓑.t = ((e :
      ℕ) : F)}
  set S0 := {O : poi_100 F K | ¬ (𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1)}
  refine ⟨S0 ∪ h_arg_8305 ∪ (⋃ l ∈ Finset.univ, h_arg_13394 l) ∪ (⋃ l ∈ Finset.univ, HeightGrowthBounds l) ∪ h_arg_4296 ∪ h_arg_2454 ∪ h_arg_9537 ∪ h_loc_5754
      ∪ h_loc_3831,
    ?_, fun O hO => ?_⟩
  · have h_loc_8869 : Fintype.card 𝓑.sta_100 ≤ g₂ := hS.card_le
    have hroots : p.roots.toFinset.card ≤ (𝓑.m + 1) * (2 * g₂) :=
      (Multiset.toFinset_card_le _).trans ((card_roots' p).trans hpdeg)
    have e1 := encard_union_le_mul Finset.univ h_arg_13394 _ fun l _ => h_arg_10749 l
    have e2 := encard_union_le_mul Finset.univ HeightGrowthBounds _ fun l _ => hSd l
    have spe_100 := encard_union_le_mul p.roots.toFinset (fun c => {O : poi_100 F K | value_1 O 𝓑.t = c})
        _
      fun c _ => hlo_133 c
    have finite_prime_condition_of_max_valuation_diff := encard_union_le_mul (Finset.range (Fintype.card 𝓑.sta_100 + 1))
      (fun e => {O : poi_100 F K | value_1 O 𝓑.t = ((e : ℕ) : F)}) _ fun e _ => hlo_133 _
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_range] at e1 e2 finite_prime_condition_of_max_valuation_diff
    have szp_100 := encard_union_le_add (encard_union_le_add (encard_union_le_add (encard_union_le_add
      (encard_union_le_add (encard_union_le_add (encard_union_le_add (encard_union_le_add h_ne_zero_677
          h_arg_7263) e1) e2)
        h_arg_13195) h_arg_9522) h_arg_3521) spe_100) finite_prime_condition_of_max_valuation_diff
    refine szp_100.trans ?_
    have log_height_nat_cast_le_finrank_mul : G g₂ + G g₂ + (𝓑.m + 1) * G g₂ + (𝓑.m + 1) * G g₂ + G g₂ + G g₂ + G g₂ +
        p.roots.toFinset.card * (2 * g₂) + (Fintype.card 𝓑.sta_100 + 1) * (2 * g₂) ≤ (8 * g₂ ^ 3 + 8)
            * G g₂ := by
      have h1 : p.roots.toFinset.card * (2 * g₂) ≤ (𝓑.m + 1) * (2 * g₂) * (2 * g₂) :=
        Nat.mul_le_mul_right _ hroots
      have h2 : (𝓑.m + 1) * (2 * g₂) * (2 * g₂) ≤ 4 * g₂ ^ 3 := by
        have := Nat.mul_le_mul_right (4 * g₂ * g₂) hm
        nlinarith
      have h3 : (Fintype.card 𝓑.sta_100 + 1) * (2 * g₂) ≤ (g₂ + 1) * (2 * g₂) := Nat.mul_le_mul_right
          _ (by omega)
      have h4 : (𝓑.m + 1) * G g₂ ≤ g₂ * G g₂ := Nat.mul_le_mul_right _ hm
      have hg1 : 1 ≤ g₂ := by omega
      have h5 : g₂ ≤ g₂ ^ 3 := by nlinarith
      have h_le_3014 : 4 * g₂ ^ 3 + (g₂ + 1) * (2 * g₂) ≤ 6 * g₂ ^ 3 + 3 := by
        rcases Nat.lt_or_ge g₂ 2 with h | h
        · interval_cases g₂; norm_num
        · have h' : g₂ + 1 ≤ g₂ * g₂ := by nlinarith
          have h'' : (g₂ + 1) * g₂ ≤ g₂ * g₂ * g₂ := Nat.mul_le_mul_right _ h'
          nlinarith
      have abv_100 : 4 * g₂ ^ 3 + (g₂ + 1) * (2 * g₂) ≤ (6 * g₂ ^ 3 + 3) * G g₂ :=
        h_le_3014.trans (Nat.le_mul_of_pos_right _ hG)
      have h7 : g₂ * G g₂ ≤ g₂ ^ 3 * G g₂ := Nat.mul_le_mul_right _ h5
      nlinarith
    calc _ = (((G g₂ + G g₂ + (𝓑.m + 1) * G g₂ + (𝓑.m + 1) * G g₂ + G g₂ + G g₂ + G g₂ +
        p.roots.toFinset.card * (2 * g₂) + (Fintype.card 𝓑.sta_100 + 1) * (2 * g₂) : ℕ)) : ℕ∞) := by
            push_cast; ring
      _ ≤ _ := by exact_mod_cast log_height_nat_cast_le_finrank_mul
  · simp only [Set.mem_union, not_or] at hO
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, hy⟩, h_loc_10146⟩, hd'⟩, hτ⟩, exc_101⟩, hy0⟩, dif_105⟩, hint⟩ := hO
    have h_loc_5610 : ∀ l, O ∉ h_arg_13394 l := fun l h => h_loc_10146 (Set.mem_iUnion₂.mpr ⟨l, Finset.mem_univ l, h⟩)
    have h_loc_21113 : ∀ l, O ∉ HeightGrowthBounds l := fun l h => hd' (Set.mem_iUnion₂.mpr ⟨l, Finset.mem_univ l, h⟩)
    have h_loc_23187 : 𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1 := by
      by_contra h; exact h0 h
    refine ⟨h_loc_23187.2.2, fun h => dif_105 (Set.mem_iUnion₂.mpr ⟨value_1 O 𝓑.t, ?_, rfl⟩), fun e he h => hint
      (Set.mem_iUnion₂.mpr ⟨e, Finset.mem_range.mpr (by omega), h⟩), ?_, h_arg_12128 O hy, fun l =>
      ⟨(h_arg_3591 l O (h_loc_5610 l)).2, (h_arg_2387 l O (h_loc_21113 l)).2⟩, h_arg_2423 O hτ, (h_arg_13106 O exc_101).2, h_arg_11950 O hy0⟩
    · exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h)
    · rintro f (rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩)
      · exact h_loc_23187.1
      · exact h_loc_23187.2.1
      · exact mem_of_value_ne_zero (h_arg_3591 l O (h_loc_5610 l)).1
      · exact mem_of_value_ne_zero (h_arg_2387 l O (h_loc_21113 l)).1

theorem point_set_model_estimate (h_subset_62 : ded_100) (h_mem_2241 : reduced_period_basis_and_differential_laws) {G : ℕ → ℕ} (h_loc_4793 : chart_representation_and_extension_laws G)
    {𝓑 : Med_100 F K} {P₁ : F[X][X]} {y : K} {g₂ : ℕ} {H₁ : ℝ} (hS : Sized_1 𝓑 P₁ y g₂ H₁)
    (T : Set (poi_100 F K))
    (hmem : ∀ O ∈ T, ∀ f, f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual → f ∈ O.1)
    (h_ne_165 : ∀ O ∈ T, ∀ e ≤ Fintype.card 𝓑.sta_100, value_1 O 𝓑.t ≠ (e : ℕ))
    (hcard : ((2 * g₂ * G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) < T.encard) :
    ∃ q : 𝓑.sta_100 → poi_100 F K, (∀ j, q j ∈ T) ∧ Moc_102 𝓑 q := by
  classical
  have hlo_133 : ∀ c : F, {O : poi_100 F K | value_1 O 𝓑.t = c}.encard ≤ ((2 * g₂ : ℕ) : ℕ∞) := by
    intro c
    have hfin : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
    have hr : finrank F⟮𝓑.t⟯ K ≤ g₂ := by rw [← hS.model.natDegree_eq]; exact hS.degree.1
    exact ((h_subset_62 F K).2 𝓑.t 𝓑.transcendental hfin c).trans (Nat.cast_le.mpr (by omega))
  set h_loc_24730 : poi_100 F K → F := fun O => value_1 O 𝓑.t with h_loc_12933
  have hW : ((G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) < (h_loc_24730 '' T).encard := by
    by_contra hle
    replace hle := not_lt.mp hle
    have h_finite_114 : (h_loc_24730 '' T).Finite := Set.finite_of_encard_le_coe hle
    have hsub : T ⊆ ⋃ c ∈ h_finite_114.toFinset, {O : poi_100 F K | value_1 O 𝓑.t = c} := by
      intro O hO
      simp only [Set.mem_iUnion, Set.Finite.mem_toFinset]
      exact ⟨h_loc_24730 O, ⟨O, hO, rfl⟩, rfl⟩
    have h1 := (Set.encard_le_encard hsub).trans (encard_biunion_le _ _)
    have h2 : ∑ c ∈ h_finite_114.toFinset, {O : poi_100 F K | value_1 O 𝓑.t = c}.encard ≤
        h_finite_114.toFinset.card • ((2 * g₂ : ℕ) : ℕ∞) := Finset.sum_le_card_nsmul _ _ _ fun c _ => hlo_133
            c
    have h3 : (h_finite_114.toFinset.card : ℕ∞) ≤ (G ((g₂ + 2) ^ 2) : ℕ) := by
      rw [← h_finite_114.encard_eq_coe_toFinset_card]; exact hle
    have h4 : h_finite_114.toFinset.card * (2 * g₂) ≤ 2 * g₂ * G ((g₂ + 2) ^ 2) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ (by exact_mod_cast h3)
    have h5 : T.encard ≤ ((2 * g₂ * G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) := by
      refine (h1.trans h2).trans ?_
      rw [nsmul_eq_mul]
      exact_mod_cast h4
    exact absurd (hcard.trans_le h5) (lt_irrefl _)
  obtain ⟨W', h_arg_8176, h_arg_951⟩ := Set.exists_subset_encard_eq
    (k := ((G ((g₂ + 2) ^ 2) + 1 : ℕ) : ℕ∞)) (by push_cast; exact Order.add_one_le_of_lt hW)
  have h_finite_131 : W'.Finite := Set.finite_of_encard_eq_coe h_arg_951
  have : Nonempty (poi_100 F K) := by
    obtain ⟨O, -⟩ := Set.nonempty_of_encard_ne_zero (pos_of_gt hcard).ne'
    exact ⟨O⟩
  set σ : F → poi_100 F K := Function.invFunOn h_loc_24730 T
  have hσ : ∀ c ∈ W', σ c ∈ T ∧ value_1 (σ c) 𝓑.t = c := by
    intro c hc
    obtain ⟨O, hO, h_loc_24491⟩ := h_arg_8176 hc
    exact ⟨Function.invFunOn_mem ⟨O, hO, h_loc_24491⟩, Function.invFunOn_eq ⟨O, hO, h_loc_24491⟩⟩
  have h_mem_2222 : ∀ O ∈ T, ∀ b, 𝓑.s b ∈ O.1 := by
    intro O hO b
    exact mul_mem (pow_mem (hmem O hO _ (Or.inl rfl)) _)
      (hmem O hO _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩))))
  set r : W' → (𝓑.sta_100 → F) := fun c b => value_1 (σ c.1) (𝓑.s b)
  have hlo_136 : Submodule.span F (Set.range r) = ⊤ := by
    by_contra eva_108
    obtain ⟨φ, h_le_170, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 eva_108)
    set c : 𝓑.sta_100 → F := fun b => φ (fun j => if b = j then 1 else 0)
    have hφ : ∀ v, φ v = ∑ b, c b * v b := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ]
      simp [c, smul_eq_mul, mul_comm]
    have hc : c ≠ 0 := by
      intro h0
      apply h_le_170
      ext v
      simp [hφ, h0]
    have hz : σ '' W' ⊆ {O : poi_100 F K | value_1 O (∑ b, algebraMap F K (c b) * 𝓑.s b) = 0} := by
      rintro _ ⟨w, hw, rfl⟩
      have h0 : φ (r ⟨w, hw⟩) = 0 := hle (Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩)
      rw [hφ] at h0
      change value_1 (σ w) (∑ b, algebraMap F K (c b) * 𝓑.s b) = 0
      rw [value_linear_combination_1 h_subset_62 _ _ _ _ fun b _ => h_mem_2222 _ (hσ w hw).1 b]
      exact h0
    have hinj : Set.InjOn σ W' := by
      intro a ha b hb hab
      rw [← (hσ a ha).2, ← (hσ b hb).2, hab]
    have h1 := (Set.encard_le_encard hz).trans (zero_set_of_linear_combination h_mem_2241 h_loc_4793 hS c hc)
    rw [hinj.encard_image, h_arg_951] at h1
    have : G ((g₂ + 2) ^ 2) + 1 ≤ G ((g₂ + 2) ^ 2) := by exact_mod_cast h1
    omega
  obtain ⟨κ, a, ha, h_arg_2546, hli⟩ := exists_linearIndependent' F r
  have : Finite W' := h_finite_131.to_subtype
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let h_loc_7838 := Module.Basis.mk hli (by rw [h_arg_2546, hlo_136])
  have h_le_7361 : Fintype.card κ = Fintype.card 𝓑.sta_100 := by
    rw [← Module.finrank_eq_card_basis h_loc_7838, Module.finrank_fintype_fun_eq_card]
  let e : κ ≃ 𝓑.sta_100 := Fintype.equivOfCardEq h_le_7361
  refine ⟨fun j => σ (a (e.symm j)).1, fun j => (hσ _ (a (e.symm j)).2).1, ?_, fun j => h_ne_165 _
      (hσ _ (a (e.symm j)).2).1, ?_⟩
  · intro i j hij
    simp only at hij
    rw [(hσ _ (a (e.symm i)).2).2, (hσ _ (a (e.symm j)).2).2] at hij
    exact e.symm.injective (ha (Subtype.ext hij))
  · have hrows : LinearIndependent F (Matrix.of fun j b => value_1 (σ (a (e.symm j)).1) (𝓑.s b)).row
        :=
      hli.comp e.symm e.symm.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp
        hrows)).ne_zero

end Points

end Corollaries_1.Curves_1.IntermediateNumberField_2
