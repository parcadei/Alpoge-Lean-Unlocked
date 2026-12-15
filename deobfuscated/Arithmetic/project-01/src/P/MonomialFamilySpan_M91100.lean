module
public import P.FinrankMonomialSpanLe_M80421
public import P.LinearIndependentComplexOfAdjoin_M31816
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

private theorem finite_dimensional_adjoin_residue_character {M : ℕ} (hM : 0 < M) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ {residue_character_component M}) := by
  have hN : 8 * M ^ 2 ≠ 0 := by positivity
  have hζ : IsPrimitiveRoot (residue_character_component M) (8 * M ^ 2) := by
    have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN
    rw [residue_character_component]
    convert h using 3
    push_cast
    ring
  exact IntermediateField.adjoin.finiteDimensional ((hζ.isIntegral (by positivity)).tower_top)

private theorem monomial_family_span {M : ℕ} (hM : 0 < M) {m : ℕ} (k : ℕ) {x : Fin m → polynomial_index_space_1 g}
    (hx : AlgebraicIndependent ℚ x) :
    LinearIndependent (IntermediateField.adjoin ℚ {residue_character_component M})
      (fun f : Fin m → Fin (k + 1) => ∏ i, x i ^ (f i : ℕ)) := by
  classical
  set K := IntermediateField.adjoin ℚ {residue_character_component M}
  have := finite_dimensional_adjoin_residue_character hM
  let φ : K →+* polynomial_index_space_1 g := (algebraMap ℂ (polynomial_index_space_1 g)).comp K.val.toRingHom
  let ψ : MvPolynomial (Fin m) K →+* polynomial_index_space_1 g := MvPolynomial.eval₂Hom φ x
  have hψ : Function.Injective ψ := by
    let _ := MvPolynomial.algebraMvPolynomial (σ := Fin m) (R := ℚ) (S := K)
    have hcomp : ψ.comp (algebraMap (MvPolynomial (Fin m) ℚ) (MvPolynomial (Fin m) K)) =
        (MvPolynomial.aeval x : MvPolynomial (Fin m) ℚ →ₐ[ℚ] polynomial_index_space_1 g).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun q => ?_) (fun i => ?_)
      · simp [ψ, φ, IsScalarTower.algebraMap_apply ℚ ℂ (polynomial_index_space_1 g)]
      · simp [ψ]
    have hint : ∀ p : MvPolynomial (Fin m) K, IsIntegral (MvPolynomial (Fin m) ℚ) p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        have h := (Algebra.IsIntegral.isIntegral (R := ℚ) a).map
          (IsScalarTower.toAlgHom ℚ K (MvPolynomial (Fin m) K))
        exact h.tower_top
      | add p q hp hq => exact hp.add hq
      | mul_X p i hp =>
        have hX : IsIntegral (MvPolynomial (Fin m) ℚ) (MvPolynomial.X i : MvPolynomial (Fin m) K) := by
          simpa using isIntegral_algebraMap (R := MvPolynomial (Fin m) ℚ)
            (A := MvPolynomial (Fin m) K) (x := MvPolynomial.X i)
        exact hp.mul hX
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    apply Ideal.under_ne_bot_of_integral_mem (I := RingHom.ker ψ) hp0 (RingHom.mem_ker.2 hp) (hint p)
    rw [Ideal.under, RingHom.comap_ker, hcomp]
    exact algebraicIndependent_iff_ker_eq_bot.1 hx
  rw [linearIndependent_iff']
  intro s c hc f hf
  let e : (Fin m → Fin (k + 1)) → (Fin m →₀ ℕ) := fun f => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have he : Function.Injective e := by
    intro f f' h
    funext i
    exact Fin.ext (by simpa [e] using DFunLike.congr_fun h i)
  let p : MvPolynomial (Fin m) K := ∑ f ∈ s, MvPolynomial.monomial (e f) (c f)
  have hp : ψ p = 0 := by
    rw [← hc, map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    change _ = (c f : ℂ) • ∏ i, x i ^ (f i : ℕ)
    rw [Algebra.smul_def]
    simp [e, φ]
  have hp0 : p = 0 := hψ (hp.trans ψ.map_zero.symm)
  have h := congrArg (fun q : MvPolynomial (Fin m) K => q.coeff (e f)) hp0
  simpa [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, he.eq_iff, hf] using h

private theorem not_independent_of_mem_rational_subalgebra {M C n : ℕ} (hM : 0 < M)
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (bounded_monomial_span g M d) ∧
      Module.finrank ℂ (bounded_monomial_span g M d) ≤ C * (d + 1) ^ n)
    (x : Fin (n + 2) → polynomial_index_space_1 g) (hxR : ∀ i, x i ∈ rational_polynomial_subalgebra g M) :
    ¬ AlgebraicIndependent ℚ x := by
  intro hx
  choose D hD using fun i => exists_polynomial_space_bound (hxR i)
  obtain ⟨D', hD'⟩ : ∃ D', D' = ∑ i, D i := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (n + 2) * (D' + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = C * A ^ (n + 1) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (n + 2) * (D' * k + 1) + 1 := ⟨_, rfl⟩
  let v : (Fin (n + 2) → Fin (k + 1)) → polynomial_index_space_1 g := fun f => ∏ i, x i ^ (f i : ℕ)
  have h_mem_2323 : ∀ f, v f ∈ rational_polynomial_subalgebra g M := fun f => prod_mem fun i _ => pow_mem (hxR i) _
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
  have hK := monomial_family_span hM k hx
  have h_loc_16694 := linear_independent_complex_of_adjoin (g := g) hM _ v h_mem_2323 hK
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

theorem level_relation_of_finite_size {g M : ℕ} {c : ℝ} (hL : finite_size_condition g c M) :
    level_algebraic_relation_condition g M := by
  obtain ⟨C, hC⟩ := finrank_monomial_span_le hL
  unfold level_algebraic_relation_condition Algebra.trdeg
  rw [Fintype.card_option]
  refine ciSup_le' fun s => ?_
  by_contra hs
  push Not at hs
  have hle : ((Fintype.card (upper_triangular_indices g) + 2 : ℕ) : Cardinal) ≤ Cardinal.mk s.1 := by
    have := Order.succ_le_of_lt hs
    rw [Cardinal.succ_natCast] at this
    exact_mod_cast this
  rw [← Cardinal.mk_fin, Cardinal.le_def] at hle
  obtain ⟨e⟩ := hle
  have hx : AlgebraicIndependent ℚ (fun i => ((e i : rational_polynomial_subalgebra g M) : polynomial_index_space_1 g)) :=
    (s.2.comp e e.injective).map' (f := (rational_polynomial_subalgebra g M).val) Subtype.val_injective
  exact not_independent_of_mem_rational_subalgebra hL.localized_indicator_weight_sub_eq hC _ (fun i => (e i : rational_polynomial_subalgebra g M).2) hx

theorem eventually_level_algebraic_relation (h : complex_matrix_condition) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    level_algebraic_relation_condition g M := by
  obtain ⟨c, M₀, h_loc_3537⟩ := eventually_finite_size_of_matrix_condition h g
  exact ⟨M₀, fun M hM first_period_eq h4 => level_relation_of_finite_size (h_loc_3537 M hM first_period_eq h4)⟩

end w_arith.AbelianHeights_1
