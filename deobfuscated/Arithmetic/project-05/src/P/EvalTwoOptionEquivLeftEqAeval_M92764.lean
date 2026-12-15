module
public import P.GrowthDualityHypotheses_M48503
public import P.OneMatrixAction_M60378
public import P.FgAdjoinAndIsTranscendenceBasis_M56140
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.normalized_valuation_condition_2
open MvPolynomial w_arith.V.EffectiveForm_1

theorem eval_two_option_equiv_left_eq_aeval_1 {σ K : Type} [CommRing K] (y : σ → K) (x : K) (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x = aeval (fun o : Option σ => o.elim x y) H := by
  have h : (Polynomial.eval₂RingHom (aeval y).toRingHom x).comp (optionEquivLeft ℤ σ).toRingHom =
      (aeval (fun o : Option σ => o.elim x y)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact RingHom.congr_fun h H

theorem algebraic_of_eval_relation {E K : Type} [Field E] [Field K] [Algebra E K] (F : IntermediateField E K)
    {σ : Type} (y : σ → K) (hy : ∀ s, y s ∈ F) (x : K) (H : MvPolynomial (Option σ) ℤ)
    (hH : aeval (fun o : Option σ => o.elim x y) H = 0)
    (hl : aeval y (optionEquivLeft ℤ σ H).leadingCoeff ≠ 0) : IsAlgebraic F x := by
  let f : MvPolynomial σ ℤ →+* F := (aeval fun s => (⟨y s, hy s⟩ : F)).toRingHom
  have hcomp : (algebraMap F K).comp f = (aeval y).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [f]) (fun s => by simp [f])
  have hlc : f (optionEquivLeft ℤ σ H).leadingCoeff ≠ 0 := by
    intro h0
    apply hl
    have hfK : ∀ q, algebraMap F K (f q) = aeval y q := fun q => RingHom.congr_fun hcomp q
    rw [← hfK, h0, map_zero]
  refine ⟨(optionEquivLeft ℤ σ H).map f, fun h0 => hlc ?_, ?_⟩
  · rw [← Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero f hlc, h0, Polynomial.leadingCoeff_zero]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, eval_two_option_equiv_left_eq_aeval_1, hH]

theorem aeval_int_ne_zero_of_independent {E K : Type} [Field E] [CharZero E] [Field K] [Algebra E K]
    {σ : Type} {y : σ → K} (hy : AlgebraicIndependent E y) {p : MvPolynomial σ ℤ} (hp : p ≠ 0) :
    aeval y p ≠ 0 := by
  have hz : AlgebraicIndependent ℤ y := hy.restrictScalars (algebraMap ℤ E).injective_int
  intro h0
  exact hp (algebraicIndependent_iff_injective_aeval.mp hz (h0.trans (map_zero _).symm))

theorem is_algebraic_adjoin_of_alg_of_size {E K : Type} [Field E] [CharZero E] [Field K] [Algebra E K] {σ : Type}
    {y : σ → K} (hy : AlgebraicIndependent E y) {g : ℕ} {x : K} (hx : Alg_102 g y x) :
    IsAlgebraic (IntermediateField.adjoin E (Set.range y)) x := by
  obtain ⟨H, h_ne_zero_173, -, hH⟩ := hx
  refine algebraic_of_eval_relation _ y (fun s => IntermediateField.subset_adjoin _ _ (Set.mem_range_self s)) x H hH ?_
  refine aeval_int_ne_zero_of_independent hy ?_
  rw [Ne, Polynomial.leadingCoeff_eq_zero]
  exact fun h => h_ne_zero_173 ((optionEquivLeft ℤ σ).injective (h.trans (map_zero _).symm))

theorem independent_family_cardinality_bound {G : ℕ → ℕ} (hD : Pol_100.pol_104 G) {F : Type} [Field F] [CharZero F] {σ τ : Type}
    [Fintype σ] [Fintype τ] {y : σ → F} (hy : AlgebraicIndependent ℚ y) {v : τ → F}
    {g : ℕ} (hσ : Fintype.card σ ≤ g) (hτ : Fintype.card τ + 1 ≤ g)
    (hvs : ∀ i, Alg_102 g y (v i)) {x : F} (hx : Alg_102 g y x)
    (hxa : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range v)) x) : Alg_102 (G g) v x := by
  let B : FinitelyIndexedField := { K := F, τ := σ, y := y, indep := hy }
  have extended_function_family : B.Inv_100 g (fun o : Option τ => o.elim x v) := by
    refine ⟨hσ, by simpa [Fintype.card_option] using hτ, ?_⟩
    rintro (_ | i)
    · exact hx
    · exact hvs i
  have h_linIndep_45 : ¬ AlgebraicIndependent ℚ (fun o : Option τ => o.elim x v) := fun h =>
    (AlgebraicIndependent.option_iff.mp h).2 (IntermediateField.isAlgebraic_adjoin_iff.mp hxa)
  exact hD B g (Option τ) _ extended_function_family h_linIndep_45

theorem exists_nonzero_multihomogeneous_eval {τ : Type} [Fintype τ] {a : MvPolynomial τ ℤ} (ha : a ≠ 0) :
    ∃ c : τ → ℕ, (∀ i, c i ≤ a.totalDegree) ∧ eval (fun i => (c i : ℤ)) a ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  apply ha
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset a
    (fun _ => (Finset.range (a.totalDegree + 1)).image (fun n : ℕ => (n : ℤ))) (fun i => ?_) (fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (degreeOf_le_totalDegree a i)
  · choose c hc using fun i => Finset.mem_image.mp (hx i)
    have hxc : x = fun i => (c i : ℤ) := funext fun i => (hc i).2.symm
    rw [hxc]
    exact h c fun i => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hc i).1)

theorem homogeneous_family_embedding {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : HomogeneousCoefficientSystem ρ} {K L A : Type} [Field K] [Field L] [Algebra k K] [Algebra k L] [CommRing A] [Algebra k A]
    (i : A →ₐ[k] K) (hi : Function.Injective i) (φ : A →ₐ[k] L) {P : ω.FieldValuedPoint K} {p p' : ω.FieldValuedPoint L}
    (z z' : Fin (r + 1) → A) (hz : P.BaseChangeCompatibility fun l => i (z l)) (hz' : P.BaseChangeCompatibility fun l => i (z' l))
    (hp : p.BaseChangeCompatibility fun l => φ (z l)) (hp' : p'.BaseChangeCompatibility fun l => φ (z' l)) : p = p' := by
  obtain ⟨u, -, hzu⟩ := hz.exists_nonzero_smul_of_common_image hz'
  have hrel : ∀ a b, z' a * z b = z' b * z a := by
    intro a b
    apply hi
    have ha := congrFun hzu a
    have hb := congrFun hzu b
    simp only [Pi.smul_apply, smul_eq_mul] at ha hb
    rw [map_mul, map_mul, ha, hb]
    ring
  obtain ⟨b, hb⟩ : ∃ b, φ (z b) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hp.local_factor_congruence (funext h)
  have aeval_smul_of_homogeneous_2 : (fun l => φ (z' l)) = (φ (z' b) / φ (z b)) • fun l => φ (z l) := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hb, ← map_mul, ← map_mul, hrel a b]
  have eva_108 : φ (z' b) / φ (z b) ≠ 0 := by
    intro h0
    apply hp'.local_factor_congruence
    rw [aeval_smul_of_homogeneous_2, h0, zero_smul]
  have hp'' := hp.smul eva_108
  rw [← aeval_smul_of_homogeneous_2] at hp''
  exact hp''.ext hp'

end Corollaries_1.LogCotangent_1.normalized_valuation_condition_2
