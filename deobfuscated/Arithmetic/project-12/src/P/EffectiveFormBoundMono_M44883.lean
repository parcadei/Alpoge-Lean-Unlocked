module
public import P.InvariantSiegelFamily_M34407
public import P.CoefficientHeightMonomialLe_M28704

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Pol_100
open MvPolynomial

section h_arg_6098
variable {σ : Type}

private theorem effective_form_bound_mono {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem mv_polynomial_mul_bounded_add {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) :
    Bounded_1 (g + g') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  have h := w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2.coefficient_height_mul_le P Q
  unfold w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height at h
  calc _ ≤ _ := h
    _ ≤ 2 ^ g * 2 ^ g' := Nat.mul_le_mul hP.2 hQ.2
    _ = 2 ^ (g + g') := (pow_add 2 g g').symm

private theorem bounded_finset_prod {ι : Type} {h : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded_1 h (f i)) : Bounded_1 (s.card * h) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    have h1 := w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2.coefficient_height_one (σ := σ)
    unfold w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height at h1
    simp at h1 ⊢
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm]
    exact mv_polynomial_mul_bounded_add (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem coeff_coeff_sum_alg_equiv {τ γ : Type} (P : MvPolynomial (τ ⊕ γ) ℤ) (β : τ →₀ ℕ) (δ : γ →₀ ℕ) :
    ((sumAlgEquiv ℤ τ γ P).coeff β).coeff δ = P.coeff (Finsupp.sumElim β δ) := by
  classical
  induction P using MvPolynomial.induction_on generalizing β δ with
  | C a =>
    have key : (0 = Finsupp.sumElim β δ) ↔ (0 = β ∧ 0 = δ) := by
      refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [← h.1, ← h.2]; ext (b | c) <;> simp⟩
      · ext b; simpa using DFunLike.congr_fun h (Sum.inl b)
      · ext c; simpa using DFunLike.congr_fun h (Sum.inr c)
    rw [sumAlgEquiv_C_inl, coeff_C, coeff_C]
    simp only [key]
    by_cases hβ : 0 = β
    · subst hβ
      by_cases hδ : 0 = δ
      · subst hδ; exact (coeff_C 0 a).trans (by simp)
      · simp only [true_and, ↓reduceIte, hδ]; exact (coeff_C δ a).trans (by simp [hδ])
    · simp [hβ]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n ih =>
    rcases n with b | c
    · rw [map_mul, sumAlgEquiv_X_inl, coeff_mul_X', coeff_mul_X']
      have hs : (Sum.inl b ∈ (Finsupp.sumElim β δ).support) ↔ b ∈ β.support := by simp
      by_cases hb : b ∈ β.support
      · simp only [hs, hb, ↓reduceIte, ih]
        congr 1; ext (b' | c') <;> simp [Finsupp.single_apply]
      · simp [hb]
    · rw [map_mul, sumAlgEquiv_X_inr, mul_comm, coeff_C_mul, mul_comm, coeff_mul_X', coeff_mul_X']
      have hs : (Sum.inr c ∈ (Finsupp.sumElim β δ).support) ↔ c ∈ δ.support := by simp
      by_cases hc : c ∈ δ.support
      · simp only [hs, hc, ↓reduceIte, ih]
        congr 1; ext (b' | c') <;> simp [Finsupp.single_apply]
      · simp [hc]

private theorem bounded_sum_equiv_coeff_2 {τ γ : Type} {h : ℕ} (P : MvPolynomial (τ ⊕ γ) ℤ) (hP : Bounded_1 h P)
    (β : τ →₀ ℕ) : Bounded_1 h ((sumAlgEquiv ℤ τ γ P).coeff β) := by
  classical
  set Q := (sumAlgEquiv ℤ τ γ P).coeff β
  have hmem : ∀ δ ∈ Q.support, Finsupp.sumElim β δ ∈ P.support := fun δ hδ => by
    rw [mem_support_iff] at hδ ⊢; rwa [← coeff_coeff_sum_alg_equiv]
  have hinj : Function.Injective (Finsupp.sumElim β : (γ →₀ ℕ) → (τ ⊕ γ →₀ ℕ)) := fun δ δ' h => by
    ext c; simpa using DFunLike.congr_fun h (Sum.inr c)
  refine ⟨?_, ?_⟩
  · refine (Finset.sup_le fun δ hδ => ?_).trans hP.1
    refine le_trans ?_ (le_totalDegree (hmem δ hδ))
    rw [Finsupp.sum_sumElim]
    · exact Nat.le_add_left _ _
  · calc ∑ δ ∈ Q.support, (Q.coeff δ).natAbs
        = ∑ m ∈ Q.support.image (Finsupp.sumElim β), (P.coeff m).natAbs := by
          rw [Finset.sum_image fun a _ b _ hab => hinj hab]
          exact Finset.sum_congr rfl fun δ _ => by rw [coeff_coeff_sum_alg_equiv]
      _ ≤ ∑ m ∈ P.support, (P.coeff m).natAbs :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 hmem)
      _ ≤ 2 ^ h := hP.2

private theorem aeval_sum_alg_equiv_1 {τ γ L K : Type} [CommRing L] [CommRing K] [Algebra L K] (u : τ → K)
    (c : γ → L) (q : MvPolynomial (τ ⊕ γ) ℤ) :
    aeval u (map (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] L).toRingHom (sumAlgEquiv ℤ τ γ q)) =
      aeval (Sum.elim u (algebraMap L K ∘ c)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [AlgHom.toRingHom_eq_coe] at hp hq ⊢; simp [hp, hq]
  | mul_X p n ih =>
    simp only [AlgHom.toRingHom_eq_coe] at ih ⊢
    rcases n with b | b <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr, ih]

end h_arg_6098

section Compare
variable {K : Type} [Field K]

private theorem aeval_mem_of_integral_coeffs {F : Type} [Field F] [Algebra F K] (T : IntermediateField F K) {γ : Type} (w : γ → K)
    (hw : ∀ i, w i ∈ T) (p : MvPolynomial γ ℤ) : aeval w p ∈ T := by
  have h := aeval_algebraMap_apply K (fun i => (⟨w i, hw i⟩ : T)) p
  have hw' : (⇑(algebraMap T K) ∘ fun i => (⟨w i, hw i⟩ : T)) = w := rfl
  rw [hw'] at h
  rw [h]
  exact SetLike.coe_mem _

private theorem polynomial_coordinates_of_linear_independent {F : Type} [Field F] [Algebra F K] (T : IntermediateField F K) {κ ι γ : Type} [Fintype κ] [Fintype ι]
    (w : γ → K) (hw : ∀ i, w i ∈ T) (e : κ → K) (he : LinearIndependent T e) (Q : MvPolynomial γ ℤ)
    (P : Option ι → κ → MvPolynomial γ ℤ) (v : Option ι → K) (hQ : aeval w Q ≠ 0)
    (wed_100 : ∀ m, aeval w Q * v m = ∑ k, aeval w (P m k) * e k) (b : ι → K) (hb : ∀ j, b j ∈ T) :
    (∑ j, b j * v (some j) = v none) ↔ ∀ k, ∑ j, b j * aeval w (P (some j) k) = aeval w (P none k) := by
  have key : aeval w Q * (∑ j, b j * v (some j) - v none) =
      ∑ k, (∑ j, b j * aeval w (P (some j) k) - aeval w (P none k)) * e k := by
    simp only [mul_sub, Finset.mul_sum, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_left_comm, wed_100, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    · rw [wed_100]
  have hmem : ∀ k, ∑ j, b j * aeval w (P (some j) k) - aeval w (P none k) ∈ T := fun k =>
    T.sub_mem (T.sum_mem fun j _ => T.mul_mem (hb j) (aeval_mem_of_integral_coeffs T w hw _)) (aeval_mem_of_integral_coeffs T w hw _)
  constructor
  · intro h k
    have h0 := Fintype.linearIndependent_iff.mp he (fun k => (⟨_, hmem k⟩ : T)) (by
      simp only [Algebra.smul_def]
      change ∑ k, (∑ j, b j * aeval w (P (some j) k) - aeval w (P none k)) * e k = 0
      rw [← key, h, sub_self, mul_zero]) k
    exact sub_eq_zero.mp (congrArg Subtype.val h0)
  · intro h
    have h0 : aeval w Q * (∑ j, b j * v (some j) - v none) = 0 := by
      rw [key]; exact Finset.sum_eq_zero fun k _ => by rw [h k, sub_self, zero_mul]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hQ)

private theorem algebraic_independence_affine_substitution {F : Type} [Field F] [Algebra F K] (L : IntermediateField F K)
    {τ γ ι : Type} [Fintype ι] (u : τ → K) (c : γ → K) (hu : AlgebraicIndependent L u) (hc : ∀ i, c i ∈ L)
    (b : ι → K) (hb : ∀ j, b j ∈ L) (P : Option ι → MvPolynomial (τ ⊕ γ) ℤ) :
    (∑ j, b j * aeval (Sum.elim u c) (P (some j)) = aeval (Sum.elim u c) (P none)) ↔
      ∀ β, ∑ j, b j * aeval c ((sumAlgEquiv ℤ τ γ (P (some j))).coeff β) =
        aeval c ((sumAlgEquiv ℤ τ γ (P none)).coeff β) := by
  set extension_set_of_finset : γ → L := fun i => ⟨c i, hc i⟩
  set φ := (aeval extension_set_of_finset : MvPolynomial γ ℤ →ₐ[ℤ] L).toRingHom
  set Φ : MvPolynomial τ L := ∑ j, C (⟨b j, hb j⟩ : L) * map φ (sumAlgEquiv ℤ τ γ (P (some j))) -
    map φ (sumAlgEquiv ℤ τ γ (P none))
  have extension_size_le : Sum.elim u (⇑(algebraMap L K) ∘ extension_set_of_finset) = Sum.elim u c := rfl
  have exi_115 : aeval u Φ = ∑ j, b j * aeval (Sum.elim u c) (P (some j)) - aeval (Sum.elim u c) (P none) := by
    simp only [Φ, φ, map_sub, map_sum, map_mul, aeval_C, aeval_sum_alg_equiv_1, extension_size_le]
    rfl
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ q : MvPolynomial γ ℤ, algebraMap L K (aeval extension_set_of_finset q) = aeval c q := fun q =>
    (aeval_algebraMap_apply K extension_set_of_finset q).symm
  have hbL : ∀ j, algebraMap L K ⟨b j, hb j⟩ = b j := fun j => rfl
  have hcoeff : ∀ β, algebraMap L K (Φ.coeff β) = ∑ j, b j * aeval c ((sumAlgEquiv ℤ τ γ (P (some j))).coeff β) -
      aeval c ((sumAlgEquiv ℤ τ γ (P none)).coeff β) := fun β => by
    simp only [Φ, φ, coeff_sub, coeff_sum, coeff_C_mul, coeff_map, map_sub, map_sum, map_mul,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, co_mul_vec_eq_map_of_real_mul_vec, hbL]
  constructor
  · intro h β
    have hΦ : Φ = 0 := hu (by rw [map_zero, exi_115, h, sub_self])
    have := hcoeff β
    rw [hΦ] at this
    simp only [AddMonoidAlgebra.coeff_zero] at this
    exact (sub_eq_zero.mp this.symm)
  · intro h
    have hΦ : Φ = 0 := by
      refine MvPolynomial.ext _ _ fun β => (algebraMap L K).injective ?_
      rw [hcoeff, h β, sub_self]
      simp
    have := exi_115
    rw [hΦ, map_zero] at this
    exact (sub_eq_zero.mp this.symm)

end Compare

section Base
variable {K : Type} [Field K] [CharZero K]

private theorem algebraic_dependence_over_adjoin {τ γ : Type} (y : τ → K) (c : γ → K) :
    ∃ B J : Set K, B ⊆ Set.range c ∧ J ⊆ B ∪ Set.range y ∧ B ⊆ J ∧
      AlgebraicIndependent ℚ ((↑) : J → K) ∧ (∀ i, IsAlgebraic (Algebra.adjoin ℚ B) (c i)) ∧
      ∀ a : K, IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) a → IsAlgebraic (Algebra.adjoin ℚ J) a := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid ℚ K).exists_isBasis (Set.range c) (by simp)
  obtain ⟨J, blo_104, h_loc_13168⟩ := hB.indep.subset_isBasis_of_subset (X := B ∪ Set.range y) Set.subset_union_left
    (by simp)
  have hB' := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have hJ' := AlgebraicIndependent.matroid_isBasis_iff.mp blo_104
  refine ⟨B, J, hB'.2.1, hJ'.2.1, h_loc_13168, hJ'.1, fun i => hB'.2.2 _ ⟨i, rfl⟩, fun a ha => ?_⟩
  exact (AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis blo_104).mpr
    (IsAlgebraic.tower_top_of_subalgebra_le (Algebra.adjoin_mono Set.subset_union_right) ha)

private theorem algebraic_independent_adjoin_algebraic_1 {γ : Type} (c : γ → K) (B J : Set K) (h_loc_13168 : B ⊆ J)
    (blo_104 : AlgebraicIndependent ℚ ((↑) : J → K)) (hc : ∀ i, IsAlgebraic (Algebra.adjoin ℚ B) (c i)) :
    AlgebraicIndependent (IntermediateField.adjoin (IntermediateField.adjoin ℚ B) (Set.range c))
      (fun j : {j : J | (j : K) ∉ B} => ((j : J) : K)) := by
  have h1 := blo_104.adjoin_of_disjoint (s := {j : J | (j : K) ∈ B}) (t := {j : J | (j : K) ∉ B})
    (Set.disjoint_left.mpr fun j h1 h2 => h2 h1)
  have h_loc_2541 : ((↑) : J → K) '' {j : J | (j : K) ∈ B} = B := by
    ext a; constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro ha; exact ⟨⟨a, h_loc_13168 ha⟩, ha, rfl⟩
  rw [h_loc_2541] at h1
  have h2 := IntermediateField.algebraicIndependent_adjoin_iff.mpr h1
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ B)
      (IntermediateField.adjoin (IntermediateField.adjoin ℚ B) (Set.range c)) := by
    refine IntermediateField.isAlgebraic_adjoin fun a ha => ?_
    obtain ⟨i, rfl⟩ := ha
    exact (IntermediateField.isAlgebraic_adjoin_iff.mpr (hc i)).isIntegral
  exact h2.extendScalars _

end Base

section Main

private theorem bounded_of_variable_or_constant {σ : Type} (h : ℕ) : Bounded_1 h (1 : MvPolynomial σ ℤ) :=
  effective_form_bound_mono (Nat.zero_le h) (by simpa using bounded_finset_prod (σ := σ) (h := h) (∅ : Finset Unit) (fun _ => 1) (by simp))

private theorem alg_of_size_mono_2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x :=
  let ⟨H, hH, hb, he⟩ := hx
  ⟨H, hH, effective_form_bound_mono h hb, he⟩

private theorem is_algebraic_adjoin_of_alg_of_size {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {g : ℕ} {v : K} (wed_100 : Alg_102 g y v) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) v := by
  by_contra hT
  have hind := (hy.option_iff_transcendental v).mpr hT
  obtain ⟨H, hH, -, house_zero_2⟩ := wed_100
  apply hH
  apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [map_zero]
  apply hind
  rw [map_zero, aeval_map_algebraMap]
  exact house_zero_2

private theorem mul_le_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) {g h : ℕ} (hgh : g ≤ h) :
    ((g + 1) * g + 1) * h ≤ G h := by
  refine le_trans ?_ (hG.2 h)
  have h1 : h ≤ (h + 2) ^ h := (Nat.lt_pow_self (by omega)).le
  have h2 : (h + 2) ^ (h + 2) = (h + 2) ^ h * (h + 2) ^ 2 := pow_add _ _ _
  have h3 : (g + 1) * g + 1 ≤ (h + 2) ^ 2 := by nlinarith
  rw [h2, mul_comm ((h + 2) ^ h)]
  exact Nat.mul_le_mul h3 h1

private theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

theorem multivariate_polynomial_condition_holds_8 : multivariate_polynomial_condition_11 := by
  intro G G' hL h_mem_1466 h_loc_22492 hlo_138 h_loc_1261 hSA har_101 E g γ ι _ _ c z x hc hz hx hlo_136
  classical
  have hG := hL.1
  have self_le_of_prime_power_window : ∀ b, b ≤ G b := fun b => le_trans (by omega) (prime_power_window_bounds_1 hG b)
  have hg3 := prime_power_window_bounds_1 hG g
  obtain ⟨B, J, hBc, h_arg_10356, h_loc_13168, blo_104, h_loc_13642, h_arg_11006⟩ := algebraic_dependence_over_adjoin E.y c
  have h_finite_80 : J.Finite := ((Set.finite_range c).union (Set.finite_range E.y)).subset
    (h_arg_10356.trans (Set.union_subset_union_left _ hBc))
  have : Fintype J := h_finite_80.fintype
  have h_le_2946 : Fintype.card J ≤ 2 * g := by
    have h1 : Fintype.card J ≤ Fintype.card (Set.range (Sum.elim c E.y)) := by
      apply Set.card_le_card
      refine h_arg_10356.trans (Set.union_subset (hBc.trans ?_) ?_)
      · rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩
      · rintro _ ⟨i, rfl⟩; exact ⟨.inr i, rfl⟩
    have h2 := Fintype.card_range_le (Sum.elim c E.y)
    rw [Fintype.card_sum] at h2
    have := hc.1; have := hc.2.1; omega
  let E' : FinitelyIndexedField := { K := E.K, τ := J, y := Subtype.val, indep := blo_104 }
  have h_loc_7969 : ∀ i, Alg_102 (G g) E.y (E.y i) := (h_mem_1466 E g x x hx hx).2.2.2.2.1
  have prime_condition_change_point : ∀ v, Alg_102 g E.y v → Alg_102 (G (G g)) (Subtype.val : J → E.K) v := by
    intro v wed_100
    refine hlo_138 E (G g) (Option J) (fun o => o.elim v Subtype.val) ⟨hc.1.trans (self_le_of_prime_power_window g), ?_, ?_⟩ ?_
    · rw [Fintype.card_option]; omega
    · rintro (_ | ⟨j, hj⟩)
      · exact alg_of_size_mono_2 (self_le_of_prime_power_window g) wed_100
      · rcases h_arg_10356 hj with h_le_4432 | ⟨i, rfl⟩
        · obtain ⟨i, rfl⟩ := hBc h_le_4432
          exact alg_of_size_mono_2 (self_le_of_prime_power_window g) (hc.2.2 i)
        · exact h_loc_7969 i
    · rw [blo_104.option_iff_transcendental, Subtype.range_coe]
      exact fun hT => hT (h_arg_11006 v (is_algebraic_adjoin_of_alg_of_size E.indep wed_100))
  set g1 := G (G g) with hg1
  have h_loc_21873 : G g ≤ g1 := self_le_of_prime_power_window _
  set t : Set J := {j : J | (j : E.K) ∉ B}
  set u : t → E.K := fun j => ((j : J) : E.K)
  have hu : AlgebraicIndependent (IntermediateField.adjoin (IntermediateField.adjoin ℚ B) (Set.range c)) u :=
    algebraic_independent_adjoin_algebraic_1 c B J h_loc_13168 blo_104 h_loc_13642
  have h_loc_15926 : ∀ i, c i ∈ IntermediateField.adjoin (IntermediateField.adjoin ℚ B) (Set.range c) := fun i =>
    IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have h_mem_1885 : ∀ a ∈ gen c, a ∈ IntermediateField.adjoin (IntermediateField.adjoin ℚ B) (Set.range c) := by
    intro a ha
    have hle : gen c ≤ (IntermediateField.adjoin (IntermediateField.adjoin ℚ B) (Set.range c)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact h_loc_15926 i)
    exact hle ha
  set w : t ⊕ γ → E.K := Sum.elim u c
  set T := gen w
  have h_mem_1890 : ∀ i, w i ∈ T := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have h_le_2069 : gen c ≤ T := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact h_mem_1890 (.inr i))
  have hyT : ∀ j : J, (j : E.K) ∈ T := by
    intro j
    by_cases h_le_4432 : (j : E.K) ∈ B
    · obtain ⟨i, hi⟩ := hBc h_le_4432
      rw [← hi]; exact h_mem_1890 (.inr i)
    · exact h_mem_1890 (.inl ⟨j, h_le_4432⟩)
  obtain ⟨κ, f, hf, h_arg_5744, hli⟩ := exists_linearIndependent' T z
  have : Fintype κ := Fintype.ofInjective f hf
  have h_le_7361 : Fintype.card κ ≤ g := (Fintype.card_le_of_injective f hf).trans hz.2.1
  set e := z ∘ f
  set v : Option ι → E.K := fun o => o.elim x z
  obtain ⟨a0, ha0⟩ := (Submodule.mem_span_range_iff_exists_fun (gen c)).mp hlo_136
  have h_loc_12293 : ∑ j, (a0 j : E.K) * z j = x := by rw [← ha0]; rfl
  have h_mem_960 : ∀ m, v m ∈ Submodule.span T (Set.range e) := by
    rw [h_arg_5744]
    rintro (_ | j)
    · show x ∈ _
      rw [← h_loc_12293]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ (⟨(a0 j : E.K), h_le_2069 (a0 j).2⟩ : T) (Submodule.subset_span ⟨j, rfl⟩)
    · exact Submodule.subset_span ⟨j, rfl⟩
  have h_loc_6946 : E'.Inv_100 g1 e := ⟨by simp only [E']; omega, by omega, fun k => prime_condition_change_point _ (hz.2.2 (f k))⟩
  have h_loc_3659 : ∀ m, Alg_102 g1 (Subtype.val : J → E.K) (v m) := by
    rintro (_ | j)
    · exact prime_condition_change_point x hx
    · exact prime_condition_change_point _ (hz.2.2 j)
  have h_mem_785 : ∀ m, ∃ Z : κ → E.K, (∀ k, Z k ∈ T ∧ Alg_102 (G g1) (Subtype.val : J → E.K) (Z k)) ∧
      v m = ∑ k, Z k * e k := fun m => hSA E' g1 T κ e (v m) hyT h_loc_6946 (h_loc_3659 m) (h_mem_960 m)
  choose Z int_109 h_mem_612 using h_mem_785
  have h_le_2608 : Fintype.card t ≤ Fintype.card J := Fintype.card_subtype_le _
  have h_loc_18131 : E'.Inv_100 (G g1) w := by
    have := self_le_of_prime_power_window g1
    refine ⟨by simp only [E']; omega, ?_, ?_⟩
    · rw [Fintype.card_sum]; have := hc.2.1; have := self_le_of_prime_power_window g1; omega
    · rintro (j | i)
      · exact (h_mem_1466 E' g1 x x (prime_condition_change_point x hx) (prime_condition_change_point x hx)).2.2.2.2.1 (j : J)
      · exact alg_of_size_mono_2 (self_le_of_prime_power_window _) (prime_condition_change_point _ (hc.2.2 i))
  have hQ' : ∀ m k, Quo_100 (G (G g1)) w (Z m k) := fun m k =>
    har_101 E' (G g1) (t ⊕ γ) w (Z m k) h_loc_18131 (int_109 m k).2 (int_109 m k).1
  choose A D hA hD hD0 hAD using hQ'
  set h := G (G g1) with hh
  set Q : MvPolynomial (t ⊕ γ) ℤ := ∏ p : Option ι × κ, D p.1 p.2
  set P : Option ι → κ → MvPolynomial (t ⊕ γ) ℤ := fun m k =>
    A m k * ∏ p ∈ Finset.univ.erase (m, k), D p.1 p.2
  have h_ne_zero_368 : aeval w Q ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun p _ => hD0 p.1 p.2
  have wed_100 : ∀ m, aeval w Q * v m = ∑ k, aeval w (P m k) * e k := by
    intro m
    rw [h_mem_612 m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc]; congr 1
    simp only [P, Q, map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun p => aeval w (D p.1 p.2)) (Finset.mem_univ (m, k)), ← hAD m k]
    ring
  set N := Fintype.card (Option ι × κ)
  set H := (N + 1) * h
  have hPb : ∀ m k, Bounded_1 H (P m k) := fun m k => by
    have h1 := mv_polynomial_mul_bounded_add (hA m k)
      (bounded_finset_prod (Finset.univ.erase (m, k)) (fun p => D p.1 p.2) (fun p _ => hD p.1 p.2))
    refine effective_form_bound_mono ?_ h1
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have := Nat.mul_le_mul_right h (Nat.sub_le N 1)
    change h + (N - 1) * h ≤ (N + 1) * h
    rw [Nat.succ_mul]
    omega
  have hgh : g ≤ h := le_trans (self_le_of_prime_power_window g) (h_loc_21873.trans ((self_le_of_prime_power_window g1).trans (self_le_of_prime_power_window _)))
  have h_loc_10879 : g ≤ H := hgh.trans (Nat.le_mul_of_pos_left h (Nat.succ_pos N))
  set S := sumAlgEquiv ℤ t γ
  have h_loc_576 : ∀ q : MvPolynomial γ ℤ, Bounded_1 H q → aeval c q ∈ gen c ∧ Alg_102 (G H) E.y (aeval c q) :=
    fun q hq => ⟨aeval_mem_of_integral_coeffs (gen c) c (fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) q,
      (h_loc_22492 E H γ).1 c (aeval c q) (fun l => alg_of_size_mono_2 h_loc_10879 (hc.2.2 l))
        ⟨q, 1, hq, bounded_of_variable_or_constant H, by simp, by simp⟩⟩
  have h_loc_9977 : ∀ b : ι → E.K, (∀ j, b j ∈ gen c) → ((∑ j, b j * z j = x) ↔
      ∀ p : κ × (t →₀ ℕ), ∑ j, aeval c ((S (P (some j) p.1)).coeff p.2) * b j =
        aeval c ((S (P none p.1)).coeff p.2)) := by
    intro b hb
    have e1 := polynomial_coordinates_of_linear_independent T w h_mem_1890 e hli Q P v h_ne_zero_368 wed_100 b (fun j => h_le_2069 (hb j))
    refine e1.trans ⟨fun h' p => ?_, fun h' k => ?_⟩
    · have := (algebraic_independence_affine_substitution _ u c hu h_loc_15926 b (fun j => h_mem_1885 _ (hb j)) (fun m => P m p.1)).mp
        (h' p.1) p.2
      simpa only [mul_comm] using this
    · refine (algebraic_independence_affine_substitution _ u c hu h_loc_15926 b (fun j => h_mem_1885 _ (hb j)) (fun m => P m k)).mpr
        fun β => ?_
      simpa only [mul_comm] using h' (k, β)
  obtain ⟨b, hb, h_arg_13426⟩ := h_loc_1261 E (G H) (gen c) (κ × (t →₀ ℕ)) ι
    (fun p j => aeval c ((S (P (some j) p.1)).coeff p.2)) (fun p => aeval c ((S (P none p.1)).coeff p.2))
    (hz.2.1.trans (h_loc_10879.trans (self_le_of_prime_power_window H)))
    (fun p => ⟨h_loc_576 _ (bounded_sum_equiv_coeff_2 _ (hPb none p.1) p.2),
      fun j => h_loc_576 _ (bounded_sum_equiv_coeff_2 _ (hPb (some j) p.1) p.2)⟩)
    ⟨fun j => a0 j, (h_loc_9977 (fun j => a0 j) fun j => (a0 j).2).mp h_loc_12293⟩
  have hN : N ≤ (g + 1) * g := by
    simp only [N, Fintype.card_prod, Fintype.card_option]
    exact Nat.mul_le_mul (by have := hz.2.1; omega) h_le_7361
  have h_le_5420 : H ≤ G h := le_trans (Nat.mul_le_mul_right h (by omega)) (mul_le_prime_power_window hG hgh)
  have h_loc_11490 : ∀ n, G^[n] g ≤ G^[n + 1] g := fun n => by
    rw [Function.iterate_succ_apply']; exact self_le_of_prime_power_window _
  have h_le_4222 : G (G H) ≤ G' g :=
    calc G (G H) ≤ G (G (G h)) := hG.1 (hG.1 h_le_5420)
      _ = G^[7] g := rfl
      _ ≤ G^[99] g := monotone_nat_of_le_succ h_loc_11490 (by norm_num)
      _ ≤ G' g := hL.2 g
  exact ⟨b, fun j => ⟨(hb j).1, alg_of_size_mono_2 h_le_4222 (hb j).2⟩,
    ((h_loc_9977 b fun j => (hb j).1).mpr h_arg_13426).symm⟩

end Main

end w_arith.V.EffectiveForm_1.Pol_100
