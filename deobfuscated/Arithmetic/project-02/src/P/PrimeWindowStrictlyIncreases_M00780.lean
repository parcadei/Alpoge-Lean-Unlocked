module
public import P.ExistsEliminationPolynomials_M01230
public import P.FgAdjoinAndIsTranscendenceBasis_M56140
public import P.InvariantSiegelFamily_M34407
public import P.LeSizeParameter_M94570

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

private theorem prime_window_strictly_increases {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem quotient_size_family_bound {G : ℕ → ℕ} (hG : Num_100 G) (h_loc_22492 : Pol_100.is_adapted_family G)
    (E : FinitelyIndexedField) {ι κ : Type} (W : ι → E.K) (m : ℕ) (hW : ∀ l, Alg_102 (G m) E.y (W l))
    (a : κ → E.K) (ha : ∀ j, Quo_100 (EffectiveForm_1.size_parameter m) W (a j)) (j : κ) :
    Alg_102 (G (G (EffectiveForm_1.size_parameter m))) E.y (a j) :=
  (h_loc_22492 E (G (EffectiveForm_1.size_parameter m)) ι).1 W (a j) (fun l ↦ Alg_102.mono (hG.1 (EffectiveForm_1.le_size_parameter m)) (hW l))
    (Quo_100.mono (prime_window_strictly_increases hG _).le (ha j))

theorem quotient_size_coordinate_bound {G : ℕ → ℕ} (h_loc_21843 : Num_100 G) (h_loc_22492 : Pol_100.is_adapted_family G) (E : FinitelyIndexedField)
    {ι κ : Type} (W : ι → E.K) (m : ℕ) (hW : ∀ l, Alg_102 (G m) E.y (W l))
    (a : κ → E.K) (ha : ∀ j, Quo_100 (EffectiveForm_1.size_parameter m) W (a j)) (j : κ) :
    Alg_102 (EffectiveForm_1.iterate_bound G m) E.y (a j) :=
  Alg_102.mono (h_loc_21843.1 (prime_window_strictly_increases h_loc_21843 _).le)
    (quotient_size_family_bound h_loc_21843 h_loc_22492 E W m hW a ha j)

theorem algebraic_size_transfer {G : ℕ → ℕ} (h_loc_21843 : Num_100 G) (h_loc_22492 : Pol_100.is_adapted_family G)
    (hlo_138 : Pol_100.pol_104 G) (E : FinitelyIndexedField) {ι κ : Type} [Fintype κ] (W : ι → E.K)
    (m : ℕ) (hτ : Fintype.card E.τ ≤ m) (hW : ∀ l, Alg_102 (G m) E.y (W l))
    (hκ : Fintype.card κ ≤ EffectiveForm_1.size_parameter m) (a : κ → E.K)
    (ha : ∀ j, Quo_100 (EffectiveForm_1.size_parameter m) W (a j)) (y : E.K) (h_loc_1835 : Alg_102 (G m) E.y y)
    (hy : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range a)) y) :
    ∃ (L : ℕ) (A : Fin (L + 1) → MvPolynomial κ ℤ), L ≤ EffectiveForm_1.iterate_bound G m ∧
      (∀ j, Bounded_1 (EffectiveForm_1.iterate_bound G m) (A j)) ∧
      aeval a (A (Fin.last L)) ≠ 0 ∧ ∑ j, aeval a (A j) * y ^ (j : ℕ) = 0 := by
  classical
  set g₂ := G (G (EffectiveForm_1.size_parameter m))
  have hf : EffectiveForm_1.size_parameter m < G (EffectiveForm_1.size_parameter m) := prime_window_strictly_increases h_loc_21843 _
  have hf₂ : G (EffectiveForm_1.size_parameter m) < g₂ := prime_window_strictly_increases h_loc_21843 _
  have exists_homogeneous_specialization : m ≤ g₂ := (EffectiveForm_1.le_size_parameter m).trans (hf.trans hf₂).le
  have h_measurable_43 : G m ≤ g₂ := (h_loc_21843.1 (EffectiveForm_1.le_size_parameter m)).trans hf₂.le
  obtain ⟨s, hs⟩ := (AlgebraicIndependent.matroid ℚ E.K).exists_isBasis (Set.range a)
  obtain ⟨hind, hsub, -⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hs
  have h_loc_18858 : IsAlgebraic (Algebra.adjoin ℚ s) y :=
    (AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis hs).mpr
      (IntermediateField.isAlgebraic_adjoin_iff.mp hy)
  choose e he using fun x : s ↦ hsub x.2
  have hae : a ∘ e = ((↑) : s → E.K) := funext he
  have h_inj_139 : Function.Injective e := fun x x' h ↦ Subtype.ext (by rw [← he x, ← he x', h])
  have : Fintype s := Fintype.ofInjective e h_inj_139
  have hcard : Fintype.card s ≤ Fintype.card κ := Fintype.card_le_of_injective e h_inj_139
  have h_inj_21 : AlgebraicIndependent ℚ ((↑) : s → E.K) := hind
  have h_linIndep_45 : ¬ AlgebraicIndependent ℚ (fun o : Option s ↦ o.elim y ((↑) : s → E.K)) := by
    rw [AlgebraicIndependent.option_iff, Subtype.range_coe]
    exact fun h ↦ h.2 h_loc_18858
  have extended_function_family : E.Inv_100 g₂ (fun o : Option s ↦ o.elim y ((↑) : s → E.K)) := by
    refine ⟨hτ.trans exists_homogeneous_specialization, ?_, ?_⟩
    · rw [Fintype.card_option]
      omega
    · rintro (_ | x)
      · exact Alg_102.mono h_measurable_43 h_loc_1835
      · obtain ⟨j, hj⟩ := hsub x.2
        change Alg_102 g₂ E.y (x : E.K)
        rw [← hj]
        exact quotient_size_family_bound h_loc_21843 h_loc_22492 E W m hW a ha j
  obtain ⟨H, hH, h_loc_24104, h_loc_9833⟩ := hlo_138 E g₂ (Option s) _ extended_function_family h_linIndep_45
  obtain ⟨L, A, hL, hA, hlast, hsum⟩ :=
    exists_elimination_polynomials _ h_inj_21 y H hH h_loc_9833
  refine ⟨L, fun j ↦ rename e (A j), hL.trans h_loc_24104.1, fun j ↦ ?_, ?_, ?_⟩
  · dsimp only
    rw [hA j]
    exact Bounded_1.rename e (Bounded_1.option_equiv_coeff_constant h_loc_24104 j)
  · rwa [aeval_rename, hae]
  · simpa only [aeval_rename, hae] using hsum

end Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
