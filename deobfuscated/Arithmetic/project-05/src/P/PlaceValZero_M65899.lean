module
public import P.UltrafilterBoxFamily_M11172
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.growth_duality_lift.Fra_100
open NumberField Height Module MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

private theorem bounded_of_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem sum_nat_abs_coeff_eq_sum_support {σ : Type} {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) :
    ∑ a ∈ s, (P.coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs :=
  (Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]).symm

private theorem coeff_norm_sub_le_1 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [← sum_nat_abs_coeff_eq_sum_support (support_sub σ P Q),
    ← sum_nat_abs_coeff_eq_sum_support (s := P.support ∪ Q.support) Finset.subset_union_left,
    ← sum_nat_abs_coeff_eq_sum_support (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_sub_le _ _

private theorem coeff_norm_sum_rename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (rename f P).support, ((rename f P).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

private theorem bounded_x_none_sub_rename {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) :
    Bounded_1 (g + 1) (X none - rename some P : MvPolynomial (Option σ) ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), (coeff_norm_sub_le_1 _ _).trans ?_⟩
  · rw [totalDegree_X]
    omega
  · exact (totalDegree_rename_le _ _).trans (hP.1.trans (Nat.le_succ g))
  · classical
    rw [coeff_norm_sum_rename (Option.some_injective σ), support_X, Finset.sum_singleton,
      coeff_X]
    simp only [ite_true, Int.natAbs_one, pow_succ]
    have := hP.2
    have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    omega

private theorem x_none_sub_rename_ne_zero {σ : Type} (P : MvPolynomial σ ℤ) :
    (X none - rename some P : MvPolynomial (Option σ) ℤ) ≠ 0 := by
  intro h
  have := congrArg (aeval fun o : Option σ => o.elim (P + 1) X) h
  rw [map_sub, aeval_X, aeval_rename] at this
  simp [Function.comp_def] at this

private theorem alg_of_size_normalized_eval {τ K : Type} [CommRing K] {g : ℕ} (y : τ → K)
    {P : MvPolynomial τ ℤ} (hP : Bounded_1 g P) : Alg_102 (g + 1) y (aeval y P) := by
  refine ⟨X none - rename some P, x_none_sub_rename_ne_zero P, bounded_x_none_sub_rename hP, ?_⟩
  rw [map_sub, aeval_X, aeval_rename]
  simp [Function.comp_def]

private theorem alg_103 {τ K : Type} [CommRing K] (y : τ → K) (a : τ) : Alg_102 1 y (y a) := by
  have eva_108 : (X none - X (some a) : MvPolynomial (Option τ) ℤ) ≠ 0 := sub_ne_zero.mpr fun h => by
    have := X_injective (R := ℤ) h
    simp at this
  have hb : Bounded_1 1 (X none - X (some a) : MvPolynomial (Option τ) ℤ) := by
    refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le), ?_⟩
    refine (coeff_norm_sub_le_1 _ _).trans ?_
    simp [support_X, coeff_X]
  refine ⟨_, eva_108, hb, ?_⟩
  simp

private theorem height_bound_option_equiv_left_1 {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : Bounded_1 g R) : height_polynomial_bound g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0
  exact h R hR

private theorem aeval_option_eq_eval {σ A : Type} [CommRing A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim a v) P =
      (optionEquivLeft ℤ σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem aeval_ne_zero_of_independent_vars {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {c : MvPolynomial τ ℤ} (hc : c ≠ 0) : aeval y c ≠ 0 := by
  intro h
  rw [← MvPolynomial.aeval_map_algebraMap ℚ] at h
  refine hc (map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
  rw [algebraicIndependent_iff.1 hy _ h, map_zero]

private theorem valuation_aeval {ι K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (Q : MvPolynomial ι ℤ) :
    aeval w Q ∈ z.A ∧ z.val (aeval w Q) = aeval (z.val ∘ w) Q := by
  classical
  set ψ : MvPolynomial ι ℤ →+* z.A := eval₂Hom (Int.castRingHom z.A) fun l => ⟨w l, hw l⟩
  have h1 : z.A.subtype.comp ψ = (aeval w).toRingHom :=
    ringHom_ext (fun r => by simp [ψ]) fun l => by simp [ψ]
  have h2 : z.φ.comp ψ = (aeval (z.val ∘ w)).toRingHom :=
    ringHom_ext (fun r => by simp [ψ]) fun l => by simp [ψ, FieldValuedPoint.val, hw l]
  have e : aeval w Q = ψ Q := (congrArg (· Q) h1).symm
  have hmem : aeval w Q ∈ z.A := e ▸ (ψ Q).2
  refine ⟨hmem, ?_⟩
  rw [FieldValuedPoint.val, dite_eq_left hmem, show (⟨aeval w Q, hmem⟩ : z.A) = ψ Q from Subtype.ext e]
  exact congrArg (· Q) h2

private theorem place_val_zero {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : z.val 0 = 0 := by
  rw [FieldValuedPoint.val, dite_eq_left z.A.zero_mem]
  exact map_zero z.φ

theorem field_point_specialization_principle {G : ℕ → ℕ} (hR : Lang_1.specialized_root_height_bound G) {K : Type} [Field K] [CharZero K] {τ : Type}
    [Fintype τ] {v : τ → K} (wed_100 : AlgebraicIndependent ℚ v) {m m' : ℕ} (hm : m + 1 ≤ m') {x : K}
    (hx : Alg_102 m v x) {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint K F) (hz : point_preserves_bounded_nonvanishing m' v z) :
    logHeight₁ (z.val x) ≤ G m * (finrank ℚ F + ∑ a, logHeight₁ (z.val (v a))) := by
  classical
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩ := hx
  have h_lt_65 : ∀ a, v a ∈ z.A := fun a =>
    (hz (v a) (let ⟨P, hP0, hPb, h_mem_1051⟩ := alg_103 v a; ⟨P, hP0, bounded_of_lift (by omega) hPb, h_mem_1051⟩)).1
  have hxA : x ∈ z.A := (hz x ⟨H, h_ne_zero_173, bounded_of_lift (by omega) h_loc_24104, h_loc_17913⟩).1
  have hRb : height_polynomial_bound m (optionEquivLeft ℤ τ H) := height_bound_option_equiv_left_1 h_loc_24104
  have hlo_118 : optionEquivLeft ℤ τ H ≠ 0 := fun h =>
    h_ne_zero_173 ((optionEquivLeft ℤ τ).injective (h.trans (map_zero _).symm))
  have hq : (optionEquivLeft ℤ τ H).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hlo_118
  have hc : aeval v (optionEquivLeft ℤ τ H).leadingCoeff ≠ 0 := aeval_ne_zero_of_independent_vars wed_100 hq
  have h_loc_24499 : Alg_102 m' v (aeval v (optionEquivLeft ℤ τ H).leadingCoeff) :=
    let ⟨P, hP0, hPb, h_mem_1051⟩ := alg_of_size_normalized_eval v (hRb.2 (optionEquivLeft ℤ τ H).natDegree)
    ⟨P, hP0, bounded_of_lift hm hPb, h_mem_1051⟩
  have hcz := (hz _ h_loc_24499).2 hc
  rw [(valuation_aeval z v h_lt_65 _).2] at hcz
  have hw : ∀ o, (fun o : Option τ => o.elim x v) o ∈ z.A := fun o => by cases o <;> simp [hxA, h_lt_65]
  have h_loc_22190 := (valuation_aeval z _ hw H).2
  rw [h_loc_17913, place_val_zero] at h_loc_22190
  have hcomp : (z.val ∘ fun o : Option τ => o.elim x v) = fun o => o.elim (z.val x) (z.val ∘ v) := by
    funext o
    cases o <;> rfl
  rw [hcomp, aeval_option_eq_eval] at h_loc_22190
  have key := hR m F τ (z.val ∘ v) (z.val x) _ hRb ⟨_, hcz⟩ h_loc_22190.symm
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have e : ∀ y : F, AbcStatement_1.ht y = logHeight₁ y / finrank ℚ F := fun y => rfl
  simp only [e, Function.comp_apply, ← Finset.sum_div] at key
  rw [div_le_iff₀ hF] at key
  calc logHeight₁ (z.val x) ≤ G m * (1 + (∑ a, logHeight₁ (z.val (v a))) / finrank ℚ F) * finrank ℚ F := key
    _ = G m * (finrank ℚ F + ∑ a, logHeight₁ (z.val (v a))) := by field_simp

end Corollaries_1.LogCotangent_1.growth_duality_lift.Fra_100
