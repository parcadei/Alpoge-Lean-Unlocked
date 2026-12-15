module
public import P.IndependentRationalCombinations_M16479
public import P.LocalizedIndicatorWeightSubEq_M51492

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

private def bounded_polynomial_submodule_1 (g M N : ℕ) : Submodule ℂ (polynomial_index_space_1 g) :=
  Submodule.span ℂ {F | F ∈ rational_polynomial_subalgebra g M ∧ ∃ e < N, period_degree_condition e F}

private theorem bounded_polynomial_submodule_mono_1 {M A B : ℕ} (h : A ≤ B) : bounded_polynomial_submodule_1 g M A ≤ bounded_polynomial_submodule_1 g M B :=
  Submodule.span_mono fun _ ⟨hF, e, he, hd⟩ => ⟨hF, e, he.trans_le h, hd⟩

private theorem mem_bounded_submodule_of_degree_lt {M N e : ℕ} {F : polynomial_index_space_1 g} (hF : F ∈ rational_polynomial_subalgebra g M)
    (hd : period_degree_condition e F) (he : e < N) : F ∈ bounded_polynomial_submodule_1 g M N :=
  Submodule.subset_span ⟨hF, e, he, hd⟩

private theorem bounded_polynomial_space_zero (g M : ℕ) : bounded_polynomial_submodule_1 g M 0 = ⊥ := by
  rw [bounded_polynomial_submodule_1, Submodule.span_eq_bot]
  rintro _ ⟨_, e, he, _⟩
  exact absurd he (Nat.not_lt_zero e)

private theorem bounded_polynomial_space_succ (g M N : ℕ) : bounded_polynomial_submodule_1 g M (N + 1) = bounded_polynomial_submodule_1 g M N ⊔ bounded_monomial_span g M N := by
  rw [bounded_polynomial_submodule_1, bounded_polynomial_submodule_1, bounded_monomial_span, ← Submodule.span_union]
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨hF, e, he, hd⟩
    rcases Nat.lt_add_one_iff_lt_or_eq.1 he with he | rfl
    · exact Or.inl ⟨hF, e, he, hd⟩
    · exact Or.inr ⟨hF, hd⟩
  · rintro (⟨hF, e, he, hd⟩ | ⟨hF, hd⟩)
    · exact ⟨hF, e, he.trans (Nat.lt_add_one N), hd⟩
    · exact ⟨hF, N, Nat.lt_add_one N, hd⟩

private theorem bounded_polynomial_space_finrank_le {M C n : ℕ} (hC : ∀ d : ℕ, FiniteDimensional ℂ (bounded_monomial_span g M d) ∧
      Module.finrank ℂ (bounded_monomial_span g M d) ≤ C * (d + 1) ^ n) (N : ℕ) :
    FiniteDimensional ℂ (bounded_polynomial_submodule_1 g M N) ∧ Module.finrank ℂ (bounded_polynomial_submodule_1 g M N) ≤ N * (C * N ^ n) := by
  induction N with
  | zero =>
    rw [bounded_polynomial_space_zero]
    exact ⟨inferInstance, by simp⟩
  | succ N ih =>
    obtain ⟨hfin, hle⟩ := ih
    obtain ⟨h_loc_13710, hle'⟩ := hC N
    rw [bounded_polynomial_space_succ]
    refine ⟨inferInstance, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_⟩
    have hp : N ^ n ≤ (N + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ N) n
    calc Module.finrank ℂ (bounded_polynomial_submodule_1 g M N) + Module.finrank ℂ (bounded_monomial_span g M N)
        ≤ N * (C * N ^ n) + C * (N + 1) ^ n := add_le_add hle hle'
      _ ≤ N * (C * (N + 1) ^ n) + C * (N + 1) ^ n := by gcongr
      _ = (N + 1) * (C * (N + 1) ^ n) := by ring

private theorem mul_mem_bounded_polynomial_submodule {M A B : ℕ} {F G : polynomial_index_space_1 g} (hF : F ∈ bounded_polynomial_submodule_1 g M A)
    (hG : G ∈ bounded_polynomial_submodule_1 g M B) : F * G ∈ bounded_polynomial_submodule_1 g M (A + B) := by
  have h : bounded_polynomial_submodule_1 g M A * bounded_polynomial_submodule_1 g M B ≤ bounded_polynomial_submodule_1 g M (A + B) := by
    rw [bounded_polynomial_submodule_1, bounded_polynomial_submodule_1, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨F, ⟨hF, e, he, hd⟩, G, ⟨hG, e', lie_bracket_eq_zero_of_ne, hd'⟩, rfl⟩
    exact mem_bounded_submodule_of_degree_lt (mul_mem hF hG) (hd.mul hd') (by omega)
  exact h (Submodule.mul_mem_mul hF hG)

private theorem one_mem_bounded_polynomial_submodule (g M : ℕ) : (1 : polynomial_index_space_1 g) ∈ bounded_polynomial_submodule_1 g M 1 :=
  mem_bounded_submodule_of_degree_lt (one_mem _) (by simpa using constant_has_degree_zero (g := g) 1) Nat.zero_lt_one

private theorem prod_mem_bounded_polynomial_space {M : ℕ} {ι : Type*} (s : Finset ι) (F : ι → polynomial_index_space_1 g) (A : ι → ℕ)
    (h : ∀ i ∈ s, F i ∈ bounded_polynomial_submodule_1 g M (A i)) : ∏ i ∈ s, F i ∈ bounded_polynomial_submodule_1 g M (∑ i ∈ s, A i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_bounded_polynomial_submodule g M
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, add_assoc]
    exact mul_mem_bounded_polynomial_submodule (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem pow_mem_bounded_polynomial_space {M D : ℕ} {F : polynomial_index_space_1 g} (hF : F ∈ bounded_polynomial_submodule_1 g M D) (a : ℕ) :
    F ^ a ∈ bounded_polynomial_submodule_1 g M (D * a + 1) := by
  induction a with
  | zero => simpa using one_mem_bounded_polynomial_submodule g M
  | succ a ih =>
    rw [pow_succ]
    have h := mul_mem_bounded_polynomial_submodule ih hF
    rwa [show D * a + 1 + D = D * (a + 1) + 1 by ring] at h

private theorem exists_polynomial_space_bound {M : ℕ} {F : polynomial_index_space_1 g} (hF : F ∈ rational_polynomial_subalgebra g M) :
    ∃ D, F ∈ bounded_polynomial_submodule_1 g M D := by
  obtain ⟨D, G, hG, rfl⟩ := finite_level_condition_holds g M F hF
  exact ⟨D, Submodule.sum_mem _ fun d hd => mem_bounded_submodule_of_degree_lt (hG d).1 (hG d).2 (Finset.mem_range.1 hd)⟩

private theorem exists_polynomial_submodule_of_period_algebra {M : ℕ} {F : polynomial_index_space_1 g} (hF : F ∈ bounded_period_subalgebra g M) :
    ∃ D, F ∈ bounded_polynomial_submodule_1 g M D := by
  rw [bounded_period_subalgebra] at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF => exact exists_polynomial_space_bound hF
  | algebraMap c =>
    refine ⟨1, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (one_mem_bounded_polynomial_submodule g M)
  | add F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, add_mem (bounded_polynomial_submodule_mono_1 (Nat.le_add_right A B) hA) (bounded_polynomial_submodule_mono_1 (Nat.le_add_left B A) hB)⟩
  | mul F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, mul_mem_bounded_polynomial_submodule hA hB⟩

private theorem monomial_family_span {m : ℕ} (k : ℕ) {x : Fin m → polynomial_index_space_1 g}
    (hx : AlgebraicIndependent ℂ x) :
    LinearIndependent ℂ (fun f : Fin m → Fin (k + 1) => ∏ i, x i ^ (f i : ℕ)) := by
  classical
  let e : (Fin m → Fin (k + 1)) → (Fin m →₀ ℕ) := fun f => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have he : Function.Injective e := by
    intro f f' h
    funext i
    exact Fin.ext (by simpa [e] using DFunLike.congr_fun h i)
  have h := ((MvPolynomial.basisMonomials (Fin m) ℂ).linearIndependent.comp e he).map'
    (MvPolynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.2 hx)
  convert h using 1
  funext f
  simp [e, MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _)]

private theorem not_independent_of_mem_rational_subalgebra {M C n : ℕ}
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (bounded_monomial_span g M d) ∧
      Module.finrank ℂ (bounded_monomial_span g M d) ≤ C * (d + 1) ^ n)
    (x : Fin (n + 2) → polynomial_index_space_1 g) (hxR : ∀ i, x i ∈ bounded_period_subalgebra g M) :
    ¬ AlgebraicIndependent ℂ x := by
  intro hx
  choose D hD using fun i => exists_polynomial_submodule_of_period_algebra (hxR i)
  obtain ⟨D', hD'⟩ : ∃ D', D' = ∑ i, D i := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (n + 2) * (D' + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = C * A ^ (n + 1) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (n + 2) * (D' * k + 1) + 1 := ⟨_, rfl⟩
  let v : (Fin (n + 2) → Fin (k + 1)) → polynomial_index_space_1 g := fun f => ∏ i, x i ^ (f i : ℕ)
  have h_le_8635 : ∀ f, v f ∈ bounded_polynomial_submodule_1 g M N := by
    intro f
    have h_loc_20039 : ∀ i, x i ∈ bounded_polynomial_submodule_1 g M D' := fun i =>
      bounded_polynomial_submodule_mono_1 (hD'.symm ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (D j)) (Finset.mem_univ i)) (hD i)
    have h1 := prod_mem_bounded_polynomial_space Finset.univ (fun i => x i ^ (f i : ℕ)) (fun i => D' * (f i : ℕ) + 1)
      (fun i _ => pow_mem_bounded_polynomial_space (h_loc_20039 i) _)
    refine bounded_polynomial_submodule_mono_1 ?_ h1
    have hf : ∀ i, D' * (f i : ℕ) + 1 ≤ D' * k + 1 := fun i => by
      have := (f i).is_lt
      gcongr
      omega
    calc ∑ i, (D' * (f i : ℕ) + 1) + 1 ≤ ∑ _i : Fin (n + 2), (D' * k + 1) + 1 :=
          Nat.add_le_add_right (Finset.sum_le_sum fun i _ => hf i) 1
      _ = N := by simp [hN]
  have h_loc_16694 := monomial_family_span k hx
  obtain ⟨hfin, hle⟩ := bounded_polynomial_space_finrank_le hC N
  have hw : LinearIndependent ℂ (fun f => (⟨v f, h_le_8635 f⟩ : bounded_polynomial_submodule_1 g M N)) :=
    LinearIndependent.of_comp (bounded_polynomial_submodule_1 g M N).subtype h_loc_16694
  have hcard := hw.fintype_card_le_finrank
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  have h_mem_1609 : N ≤ A * (k + 1) := by
    rw [hN, hA]
    have : D' * k + 1 ≤ (D' + 1) * (k + 1) := by nlinarith
    nlinarith
  have h2 : N * (C * N ^ n) ≤ A * (k + 1) * (C * (A * (k + 1)) ^ n) := by gcongr
  have h3 : A * (k + 1) * (C * (A * (k + 1)) ^ n) = k * (k + 1) ^ (n + 1) := by
    calc A * (k + 1) * (C * (A * (k + 1)) ^ n) = C * A ^ (n + 1) * (k + 1) ^ (n + 1) := by
          rw [mul_pow]
          ring
      _ = k * (k + 1) ^ (n + 1) := by rw [← hk]
  have hP : 0 < (k + 1) ^ (n + 1) := by positivity
  have h4 : k * (k + 1) ^ (n + 1) < (k + 1) ^ (n + 2) := by
    rw [pow_succ (k + 1) (n + 1)]
    nlinarith
  omega

private theorem IndependentRationalCombinations.frame_div_pow_mem {M : ℕ} (N : IndependentRationalCombinations g M) (i : polynomial_grid g) :
    N.gram_form_eq_quadratic_of_sum i ∈ bounded_period_subalgebra g M :=
  Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (derivation_matrix_mem M a)) _

theorem IndependentRationalCombinations.mem_bounded_period_subalgebra {M : ℕ} {c : ℝ} (hL : finite_size_condition g c M) :
    ∀ (N : IndependentRationalCombinations g M) (F : polynomial_index_space_1 g), F ∈ bounded_period_subalgebra g M →
      IsAlgebraic (Algebra.adjoin ℂ (Set.range N.gram_form_eq_quadratic_of_sum)) F := by
  intro N F hF
  obtain ⟨C, hC⟩ := finrank_monomial_span_le hL
  by_contra h_loc_6618
  have hind : AlgebraicIndependent ℂ (fun o : Option (polynomial_grid g) => o.elim F N.gram_form_eq_quadratic_of_sum) :=
    AlgebraicIndependent.option_iff.2 ⟨N.algebraic_independent_of_independent_triple, h_loc_6618⟩
  have hcard : Fintype.card (Option (polynomial_grid g)) = Fintype.card (upper_triangular_indices g) + 2 := by
    simp [Fintype.card_option]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine not_independent_of_mem_rational_subalgebra hC (fun i => (e i).elim F N.gram_form_eq_quadratic_of_sum) (fun i => ?_) (hind.comp e e.injective)
  rcases e i with _ | j
  · exact hF
  · exact N.frame_div_pow_mem j

theorem IndependentRationalCombinations.algebraic_family_intermediate_field_bound (h : complex_matrix_condition) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ (N : IndependentRationalCombinations g M) (F : polynomial_index_space_1 g), F ∈ bounded_period_subalgebra g M →
      IsAlgebraic (Algebra.adjoin ℂ (Set.range N.gram_form_eq_quadratic_of_sum)) F := by
  obtain ⟨c, M₀, h_loc_3537⟩ := eventually_finite_size_of_matrix_condition h g
  exact ⟨M₀, fun M hM first_period_eq h4 => IndependentRationalCombinations.mem_bounded_period_subalgebra (h_loc_3537 M hM first_period_eq h4)⟩

end w_arith.AbelianHeights_1
