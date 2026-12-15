import P.BoundedOfVariableOrConstant_M22686
import P.AevalSubstitution_M98525
import P.AevalScaledAlgebraMapOfHomogeneous_M11772
import P.ResidueCongrMul_M22373

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel
open MvPolynomial

namespace augmented_substitution_pderiv_identity

variable {s : ℕ} {F K ι : Type} [Field F] [Field K] [Algebra F K] [Fintype ι]

def exists_integral_reindexing : ι ⊕ Option (Fin s) ≃ Option (ι ⊕ Fin s) where
  toFun := Sum.elim (fun l => some (.inl l)) fun o => o.elim none fun i => some (.inr i)
  invFun := fun o => o.elim (.inr none) (Sum.elim .inl fun i => .inr (some i))
  left_inv := by rintro (l | _ | i) <;> rfl
  right_inv := by rintro (_ | l | i) <;> rfl

def exists_homogeneous_dot_product : MvPolynomial (ι ⊕ Option (Fin s)) F ≃ₐ[F] Polynomial (MvPolynomial (ι ⊕ Fin s) F) :=
  (renameEquiv F exists_integral_reindexing).trans (optionEquivLeft F _)

def eval_right_variables (t : Fin s → K) : MvPolynomial (ι ⊕ Fin s) F →ₐ[F] MvPolynomial ι K :=
  aeval (Sum.elim X fun i => C (t i))

def affine_combination_derivation (x : ι → K) : MvPolynomial ι K := ∑ l, C (x l) * X l

theorem option_equiv_pderiv_none_2 {S : Type} (p : MvPolynomial (Option S) F) :
    optionEquivLeft F S (pderiv none p) = Polynomial.derivative (optionEquivLeft F S p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h =>
    cases n <;> simp [Derivation.leibniz, pderiv_X, Polynomial.derivative_mul, h, mul_comm]

omit [Fintype ι] in
theorem pderiv_homogeneous_representation (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    exists_homogeneous_dot_product (pderiv (.inr none) p) = Polynomial.derivative (exists_homogeneous_dot_product p) := by
  have h := pderiv_rename (R := F) (exists_integral_reindexing (ι := ι) (s := s)).injective (.inr none) p
  simp only [exists_homogeneous_dot_product, AlgEquiv.trans_apply, renameEquiv_apply, ← h]
  exact option_equiv_pderiv_none_2 _

theorem eval_affine_combination (x : ι → K) (t : Fin s → K) (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    aeval (augmented_substitution x t) p = (exists_homogeneous_dot_product p).eval₂ (eval_right_variables t).toRingHom (affine_combination_derivation x) := by
  have hX : ∀ n, aeval (augmented_substitution x t) (X n : MvPolynomial (ι ⊕ Option (Fin s)) F) =
      (exists_homogeneous_dot_product (X n : MvPolynomial (ι ⊕ Option (Fin s)) F)).eval₂ (eval_right_variables t).toRingHom
          (affine_combination_derivation x) := by
    rintro (l | _ | i) <;> simp [exists_homogeneous_dot_product, exists_integral_reindexing, eval_right_variables, augmented_substitution, affine_combination_derivation]
  induction p using MvPolynomial.induction_on with
  | C a => simp [exists_homogeneous_dot_product, eval_right_variables, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h => rw [map_mul, map_mul, Polynomial.eval₂_mul, h, hX]

omit [Fintype ι] in
theorem eval_right_injective_of_algebraic_independent {t : Fin s → K} (ht : AlgebraicIndependent F t) :
    Function.Injective (eval_right_variables (F := F) (ι := ι) t) := by
  have h : (eval_right_variables (F := F) (ι := ι) t : MvPolynomial (ι ⊕ Fin s) F →ₐ[F] MvPolynomial ι K) =
      (mapAlgHom (aeval t)).comp (sumAlgEquiv F ι (Fin s)).toAlgHom := by
    apply MvPolynomial.algHom_ext
    rintro (l | i) <;> simp [eval_right_variables, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  rw [h]
  exact (map_injective _ (algebraicIndependent_iff_injective_aeval.mp ht)).comp
    (sumAlgEquiv F ι (Fin s)).injective

theorem exists_irreducible_dvd_map_eq_zero {A B : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing B]
    [IsDomain B] (φ : A →+* B) {W : A} (hW : W ≠ 0) (hz : φ W = 0) :
    ∃ V, Irreducible V ∧ V ∣ W ∧ φ V = 0 := by
  revert hW hz
  refine UniqueFactorizationMonoid.induction_on_prime W ?_ ?_ ?_
  · intro h
    exact absurd rfl h
  · intro u hu _ hz
    exact absurd hz (hu.map φ).ne_zero
  · intro a p _ hp ih hW hz
    rw [map_mul] at hz
    rcases mul_eq_zero.mp hz with h | h
    · exact ⟨p, hp.irreducible, dvd_mul_right p a, h⟩
    · obtain ⟨V, hV, hd, hz'⟩ := ih (right_ne_zero_of_mul hW) h
      exact ⟨V, hV, hd.mul_left p, hz'⟩

theorem total_degree_aeval_le_of_weighted_homogeneous {σ τ R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (g : σ → MvPolynomial τ A) (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (aeval g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (g i ^ m i).totalDegree ≤ ∑ i ∈ m.support, m i :=
        Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
            (by simpa using Nat.mul_le_mul_left (m i) (hg i))
    _ ≤ p.totalDegree := le_totalDegree hm

theorem total_degree_pderiv_le_of_le_succ {σ R : Type} [CommSemiring R] (i : σ) (p : MvPolynomial σ R) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  refine Finset.sup_le fun m hm => ?_
  rw [mem_support_iff, coeff_pderiv] at hm
  have hmem : m + Finsupp.single i 1 ∈ p.support := mem_support_iff.mpr (left_ne_zero_of_mul hm)
  refine le_trans ?_ (le_totalDegree hmem)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  exact Nat.le_add_right _ _

theorem exists_nonzero_multihomogeneous_eval [CharZero K] {Q : MvPolynomial ι K} (hQ : Q ≠ 0) {d : ℕ}
    (hd : Q.totalDegree ≤ d) :
    ∃ μ : ι → ℕ, (∀ l, μ l ≤ d) ∧ eval (fun l => (μ l : K)) Q ≠ 0 := by
  classical
  by_contra eva_108
  push Not at eva_108
  apply hQ
  refine eq_zero_of_eval_zero_at_prod_finset Q
      (fun _ => (Finset.range (d + 1)).image (Nat.cast : ℕ → K))
    (fun l => ?_) (fun y hy => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree Q l).trans hd)
  · choose μ hμ using fun l => Finset.mem_image.mp (hy l)
    have hy' : y = fun l => (μ l : K) := funext fun l => ((hμ l).2).symm
    rw [hy']
    exact eva_108 μ (fun l => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hμ l).1))

theorem eval_augmented_substitution (μ : ι → ℕ) (x : ι → K) (t : Fin s → K)
    (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    eval (fun l => (μ l : K)) (aeval (augmented_substitution x t) p) = aeval (extended_coordinate_tuple μ x t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n h =>
    simp only [map_mul, h]
    rcases n with l | _ | i <;> simp [augmented_substitution, extended_coordinate_tuple, mul_comm]

theorem pderiv_augmented_substitution (x : ι → K) (t : Fin s → K) (l : ι)
    (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    pderiv l (aeval (augmented_substitution x t) p) = aeval (augmented_substitution x t) (pderiv (.inl l) p) +
      C (x l) * aeval (augmented_substitution x t) (pderiv (.inr none) p) := by
  classical
  have hX : ∀ n, pderiv l (augmented_substitution x t n) =
      aeval (augmented_substitution x t) (pderiv (.inl l) (X n : MvPolynomial (ι ⊕ Option (Fin s)) F)) +
        C (x l) * aeval (augmented_substitution x t)
            (pderiv (.inr none) (X n : MvPolynomial (ι ⊕ Option (Fin s)) F)) := by
    rintro (j | _ | i)
    · by_cases hj : j = l
      · subst hj
        simp [augmented_substitution]
      · simp [augmented_substitution, pderiv_X_of_ne hj, pderiv_X_of_ne (Sum.inl_injective.ne hj)]
    · simp [augmented_substitution, pderiv_X, Pi.single_apply]
    · simp [augmented_substitution]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p n h =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, aeval_X, h, hX]
    ring

theorem eval₂_derivative_ne_zero {R B : Type} (k L : Type) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R]
    [CharZero R] [CommRing B] [IsDomain B] [Field k] [Algebra R k] [IsFractionRing R k] [Field L]
        [Algebra B L]
    [IsFractionRing B L] (ψ : R →+* B) (hψ : Function.Injective ψ) {p : Polynomial R}
        (hp : Irreducible p)
    (exists_weighted_homogeneous_monic_relation : p.natDegree ≠ 0) {θ : B} (hθ : p.eval₂ ψ θ = 0) :
        (Polynomial.derivative p).eval₂ ψ θ ≠ 0 := by
  have hg : Function.Injective ((algebraMap B L).comp ψ) := (IsFractionRing.injective B L).comp hψ
  have hj : (IsFractionRing.lift (K := k) hg).comp (algebraMap R k) = (algebraMap B L).comp ψ := by
    ext r
    exact IsFractionRing.lift_algebraMap hg r
  have heval : ∀ q : Polynomial R, (q.map (algebraMap R k)).eval₂ (IsFractionRing.lift hg)
      (algebraMap B L θ) =
      algebraMap B L (q.eval₂ ψ θ) := by
    intro q
    rw [Polynomial.eval₂_map, hj, Polynomial.hom_eval₂]
  have h_loc_11488 := ((hp.isPrimitive exists_weighted_homogeneous_monic_relation).irreducible_iff_irreducible_map_fraction_map (K := k)).mp hp
  have hsep : (p.map (algebraMap R k)).Separable := by
    rw [Polynomial.separable_iff_derivative_ne_zero h_loc_11488, Polynomial.derivative_map]
    exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective R k)).mpr
      fun h => exists_weighted_homogeneous_monic_relation (Polynomial.derivative_eq_zero.mp h)
  have h1 := hsep.eval₂_derivative_ne_zero (IsFractionRing.lift hg) (x := algebraMap B L θ)
    (by rw [heval, hθ, map_zero])
  rw [Polynomial.derivative_map, heval] at h1
  exact fun h => h1 (by rw [h, map_zero])

theorem total_degree_augmented_substitution_le_one (x : ι → K) (t : Fin s → K) (n : ι ⊕ Option (Fin s)) :
    (augmented_substitution x t n).totalDegree ≤ 1 := by
  rcases n with l | _ | i
  · exact (totalDegree_X l).le
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_X l).le
  · simp [augmented_substitution]

theorem aeval_pderiv_aux_ne_zero [CharZero F] {x : ι → K} {t : Fin s → K}
    (ht : AlgebraicIndependent F t)
    {V : MvPolynomial (ι ⊕ Option (Fin s)) F} (hV : Irreducible V)
    (hz : aeval (augmented_substitution x t) V = 0) :
    aeval (augmented_substitution x t) (pderiv (.inr none) V) ≠ 0 := by
  have hirr : Irreducible (exists_homogeneous_dot_product V) :=
    (MulEquiv.irreducible_iff (exists_homogeneous_dot_product (F := F) (ι := ι) (s := s)).toMulEquiv).mpr hV
  have hpz : (exists_homogeneous_dot_product V).eval₂ (eval_right_variables t).toRingHom (affine_combination_derivation x) = 0 := by
    rw [← eval_affine_combination]
    exact hz
  have exists_weighted_homogeneous_monic_relation : (exists_homogeneous_dot_product V).natDegree ≠ 0 := by
    intro h0
    have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hc, Polynomial.eval₂_C] at hpz
    have h1 : (exists_homogeneous_dot_product V).coeff 0 = 0 := eval_right_injective_of_algebraic_independent ht (by simpa using hpz)
    exact hirr.ne_zero (by rw [hc, h1, map_zero])
  rw [eval_affine_combination, pderiv_homogeneous_representation]
  exact eval₂_derivative_ne_zero (FractionRing (MvPolynomial (ι ⊕ Fin s) F))
      (FractionRing (MvPolynomial ι K)) _
    (eval_right_injective_of_algebraic_independent ht) hirr exists_weighted_homogeneous_monic_relation hpz

end augmented_substitution_pderiv_identity

open augmented_substitution_pderiv_identity in
theorem multivariate_polynomial_bound_holds : augmented_substitution_pderiv_identity := by
  intro s F K ι _ _ _ _ _ W x t hW ht hz
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨V, hirr, hdvd, hV⟩ := exists_irreducible_dvd_map_eq_zero (aeval (augmented_substitution x t)).toRingHom hW hz
  replace hV : aeval (augmented_substitution x t) V = 0 := hV
  have hD := aeval_pderiv_aux_ne_zero ht hirr hV
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.mp hirr.ne_zero
  obtain ⟨c, hc⟩ : ∃ c, c = (V.coeff α)⁻¹ := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hc ▸ inv_ne_zero hα
  have h_le_8713 : algebraMap F K c ≠ 0 := (map_ne_zero _).mpr hc0
  have h_ne_126 : ∀ P, aeval (augmented_substitution x t) (C c * P) =
      C (algebraMap F K c) * aeval (augmented_substitution x t) P := by
    intro P
    rw [map_mul, aeval_C, MvPolynomial.algebraMap_apply]
  have hVW : C c * V ∣ W := (IsUnit.mul_left_dvd ((Ne.isUnit hc0).map C)).mpr hdvd
  have hQ : aeval (augmented_substitution x t) (pderiv (.inr none) (C c * V)) ≠ 0 := by
    rw [pderiv_C_mul, h_ne_126]
    exact mul_ne_zero (by simpa using h_le_8713) hD
  have exists_weighted_homogeneous_monic_relation : (aeval (augmented_substitution x t) (pderiv (.inr none) (C c * V))).totalDegree ≤
      W.totalDegree := by
    obtain ⟨U, hU⟩ := hVW
    have h_loc_10578 : U ≠ 0 := by
      rintro rfl
      exact hW (by simpa using hU)
    have hV0 : C c * V ≠ 0 := mul_ne_zero (by simpa using hc0) hirr.ne_zero
    have h1 := total_degree_aeval_le_of_weighted_homogeneous (R := F) (A := K) (augmented_substitution x t)
        (total_degree_augmented_substitution_le_one x t)
      (pderiv (.inr none) (C c * V))
    have h2 := total_degree_pderiv_le_of_le_succ (.inr none) (C c * V)
    have h3 : (C c * V).totalDegree ≤ W.totalDegree := by
      rw [hU, totalDegree_mul_of_isDomain hV0 h_loc_10578]
      exact Nat.le_add_right _ _
    exact h1.trans (h2.trans h3)
  obtain ⟨μ, hμ, h_loc_775⟩ := exists_nonzero_multihomogeneous_eval hQ exists_weighted_homogeneous_monic_relation
  refine ⟨C c * V, μ, hVW, ⟨α, by rw [coeff_C_mul, hc, inv_mul_cancel₀ hα]⟩, hμ, ?_, ?_, ?_⟩
  · rw [← eval_augmented_substitution, h_ne_126, hV, mul_zero, map_zero]
  · rwa [← eval_augmented_substitution]
  · intro l
    have h := pderiv_augmented_substitution x t l (C c * V)
    rw [h_ne_126, hV, mul_zero, map_zero] at h
    have h2 := congrArg (eval fun l => (μ l : K)) h
    rw [map_zero, map_add, MvPolynomial.eval_mul, eval_C, eval_augmented_substitution,
        eval_augmented_substitution] at h2
    linear_combination -h2

end w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel

end

section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel
open MvPolynomial NumberField AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 Height
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

namespace PolynomialSubstitution_11

variable {F γ : Type} [Field F] [Fintype γ] {s : ℕ}

private lemma subst_monomial_1 (c : γ → F) (m : γ ⊕ Fin s →₀ ℕ) (a : ℤ) :
    subst c (monomial m a) = C ((a : F) * ∏ k, c k ^ m (Sum.inl k)) * ∏ i, X i ^ m (Sum.inr i) := by
  simp only [subst]
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp [map_mul, map_prod, map_pow, mul_assoc]

private lemma specialization_eq_sum_monomials (c : γ → F) (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    subst c q = ∑ m ∈ q.support,
      C ((q.coeff m : F) * ∏ k, c k ^ m (Sum.inl k)) * ∏ i, X i ^ m (Sum.inr i) := by
  conv_lhs => rw [← support_sum_monomial_coeff q]
  simp only [subst, map_sum]
  exact Finset.sum_congr rfl fun m _ => subst_monomial_1 c m _

private lemma abs_coeff_prod_x_pow_le_one (v : AbsoluteValue F ℝ) (e : Fin s → ℕ) (α : Fin s →₀ ℕ) :
    v ((∏ i, X i ^ e i : MvPolynomial (Fin s) F).coeff α) ≤ 1 := by
  simp_rw [X_pow_eq_monomial]
  rw [← monomial_sum_one, coeff_monomial]
  split_ifs <;> simp

private lemma abs_int_cast_le (v : AbsoluteValue F ℝ) (n : ℤ) : v (n : F) ≤ n.natAbs := by
  have log_height_nat_cast_le_finrank_mul : ∀ k : ℕ, v (k : F) ≤ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      exact (v.add_le _ _).trans (by simp [ih])
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using log_height_nat_cast_le_finrank_mul k
  · simpa using log_height_nat_cast_le_finrank_mul k

private lemma abs_pow_le_max_pow_one (v : AbsoluteValue F ℝ) (x : F) {e g : ℕ} (he : e ≤ g) :
    v x ^ e ≤ max (v (x ^ g)) 1 := by
  rw [map_pow]
  rcases le_or_gt (v x) 1 with h | h
  · exact (pow_le_one₀ (v.nonneg x) h).trans (le_max_right _ _)
  · exact (pow_le_pow_right₀ h.le he).trans (le_max_left _ _)

private lemma specialized_coeff_valuation_bound (v : AbsoluteValue F ℝ) (c : γ → F) {g : ℕ}
    {q : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hq : q.totalDegree ≤ g) {m : γ ⊕ Fin s →₀ ℕ} (hm : m ∈ q.support) (α : Fin s →₀ ℕ) :
    v ((C ((q.coeff m : F) * ∏ k, c k ^ m (Sum.inl k)) * ∏ i, X i ^ m (Sum.inr i) :
      MvPolynomial (Fin s) F).coeff α) ≤ v (q.coeff m : F) * ∏ k, max (v (c k ^ g)) 1 := by
  have exists_weighted_homogeneous_monic_relation : ∀ k, m (Sum.inl k) ≤ g := fun k =>
    (Finsupp.le_degree _ m).trans ((le_totalDegree hm).trans hq)
  have h1 := abs_coeff_prod_x_pow_le_one v (fun i => m (Sum.inr i)) α
  have h2 : v (∏ k, c k ^ m (Sum.inl k)) ≤ ∏ k, max (v (c k ^ g)) 1 := by
    rw [map_prod]
    gcongr with k
    rw [map_pow]
    exact abs_pow_le_max_pow_one v (c k) (exists_weighted_homogeneous_monic_relation k)
  rw [coeff_C_mul, map_mul, map_mul]
  calc v (q.coeff m : F) * v (∏ k, c k ^ m (Sum.inl k)) * v ((∏ i, X i ^ m (Sum.inr i) :
        MvPolynomial (Fin s) F).coeff α)
      ≤ v (q.coeff m : F) * v (∏ k, c k ^ m (Sum.inl k)) * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h2 (v.nonneg _)

private lemma subst_coeff_archimedean_bound (v : AbsoluteValue F ℝ) (c : γ → F) {g : ℕ}
    {q : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hq : Bounded_1 g q) (tan_101 : q ≠ 0) (α : Fin s →₀ ℕ) :
    max (v ((subst c q).coeff α)) 1 ≤
      ((∑ m ∈ q.support, (q.coeff m).natAbs : ℕ) : ℝ) * ∏ k, max (v (c k ^ g)) 1 := by
  have hP : 1 ≤ ∏ k, max (v (c k ^ g)) 1 := Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  obtain ⟨m₀, hm₀⟩ : q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr tan_101)
  have hS : (1 : ℝ) ≤ ((∑ m ∈ q.support, (q.coeff m).natAbs : ℕ) : ℝ) := by
    have : 1 ≤ (q.coeff m₀).natAbs := Int.natAbs_pos.mpr (mem_support_iff.mp hm₀)
    exact_mod_cast this.trans (Finset.single_le_sum (f := fun m => (q.coeff m).natAbs)
        (fun _ _ => Nat.zero_le _) hm₀)
  refine max_le ?_ (one_le_mul_of_one_le_of_one_le hS hP)
  rw [specialization_eq_sum_monomials, coeff_sum]
  refine (v.sum_le _ _).trans ?_
  rw [Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun m hm => (specialized_coeff_valuation_bound v c hq.1 hm α).trans
    (mul_le_mul_of_nonneg_right (abs_int_cast_le v _) (by positivity))

private lemma subst_coeff_nonarchimedean_bound (v : AbsoluteValue F ℝ) (wed_100 : IsNonarchimedean v)
    (c : γ → F) {g : ℕ}
    {q : MvPolynomial (γ ⊕ Fin s) ℤ} (hq : q.totalDegree ≤ g) (α : Fin s →₀ ℕ) :
    max (v ((subst c q).coeff α)) 1 ≤ ∏ k, max (v (c k ^ g)) 1 := by
  have hP : 1 ≤ ∏ k, max (v (c k ^ g)) 1 := Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  refine max_le ?_ hP
  rw [specialization_eq_sum_monomials, coeff_sum]
  rcases q.support.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty, map_zero]
    linarith
  refine (wed_100.apply_sum_le_sup h).trans (Finset.sup'_le _ _ fun m hm => ?_)
  refine (specialized_coeff_valuation_bound v c hq hm α).trans ?_
  have h1 : v (q.coeff m : F) ≤ 1 := wed_100.apply_intCast_le_one (by simp) (map_one v)
      (map_neg_eq_map v)
  calc _ ≤ 1 * ∏ k, max (v (c k ^ g)) 1 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := one_mul _

private lemma total_degree_subst_le_2 (c : γ → F) {g : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hq : q.totalDegree ≤ g) :
    (subst c q).totalDegree ≤ g := by
  rw [specialization_eq_sum_monomials]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  simp only [totalDegree_X_pow]
  calc ∑ i, m (Sum.inr i) ≤ ∑ k, m (Sum.inl k) + ∑ i, m (Sum.inr i) := Nat.le_add_left _ _
    _ = m.degree := by rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
    _ ≤ g := (le_totalDegree hm).trans hq

variable [NumberField F]

private lemma nonarchimedean_value_family (x : F) :
    (fun v : AdmissibleAbsValues.nonarchAbsVal (K := F) ↦ v.val x ⊔ 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  refine Set.Finite.subset (AdmissibleAbsValues.hasFiniteMulSupport hx) fun v wed_100 => ?_
  intro h
  simp [h] at wed_100

private lemma mul_height_le_of_local_bounds (x : F) (y : γ → F) (A : ℕ)
    (h_loc_1904 : ∀ v : AbsoluteValue F ℝ, max (v x) 1 ≤ A * ∏ k, max (v (y k)) 1)
    (hnon : ∀ v : AbsoluteValue F ℝ, IsNonarchimedean v → max (v x) 1 ≤ ∏ k, max (v (y k)) 1) :
    mulHeight₁ x ≤ A ^ totalWeight F * ∏ k, mulHeight₁ (y k) := by
  have hf := nonarchimedean_value_family (F := F)
  simp only [Height.mulHeight₁_eq, Height.totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ (fun k _ => hf (y k)), ← Multiset.prod_map_prod, ← mul_assoc,
        ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact Multiset.prod_map_nonneg fun _ _ ↦ by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun v _ ↦ h_loc_1904 v
  · exact finprod_le_finprod₀ (hf x) (fun _ ↦ by positivity)
      (Function.HasFiniteMulSupport.prod (fun k => hf (y k)) _) <|
      fun v ↦ hnon v.1 (AdmissibleAbsValues.isNonarchimedean _ v.prop)

private lemma coeff_height_le_of_root_bound (c : γ → F) {g : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ} (hq : Bounded_1 g q)
    (tan_101 : q ≠ 0)
    (α : Fin s →₀ ℕ) : ht ((subst c q).coeff α) ≤ (g + 1) * (1 + ∑ k, ht (c k)) := by
  set S : ℕ := ∑ m ∈ q.support, (q.coeff m).natAbs with h_loc_17124
  obtain ⟨m₀, hm₀⟩ : q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr tan_101)
  have hS1 : (1 : ℝ) ≤ S := by
    have : 1 ≤ (q.coeff m₀).natAbs := Int.natAbs_pos.mpr (mem_support_iff.mp hm₀)
    exact_mod_cast this.trans (Finset.single_le_sum (f := fun m => (q.coeff m).natAbs)
        (fun _ _ => Nat.zero_le _) hm₀)
  have hS2 : (S : ℝ) ≤ 2 ^ g := by exact_mod_cast hq.2
  have hmul := mul_height_le_of_local_bounds ((subst c q).coeff α) (fun k => c k ^ g) S
    (fun v => subst_coeff_archimedean_bound v c hq tan_101 α) (fun v wed_100 => subst_coeff_nonarchimedean_bound v wed_100 c hq.1 α)
  have exh_100 : logHeight₁ ((subst c q).coeff α) ≤
      totalWeight F * Real.log S + g * ∑ k, logHeight₁ (c k) := by
    rw [logHeight₁_eq_log_mulHeight₁]
    refine (Real.log_le_log (mulHeight₁_pos _) hmul).trans_eq ?_
    have hpos : ∀ k ∈ (Finset.univ : Finset γ), mulHeight₁ (c k ^ g) ≠ 0 :=
        fun k _ => mulHeight₁_ne_zero _
    rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hpos), Real.log_pow,
        Real.log_prod hpos,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← logHeight₁_eq_log_mulHeight₁, logHeight₁_pow]
  have h_le_6265 : Real.log S ≤ g := by
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      norm_num at this
      linarith
    calc Real.log S ≤ Real.log (2 ^ g) := Real.log_le_log (by linarith) hS2
      _ = g * Real.log 2 := Real.log_pow _ _
      _ ≤ g * 1 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = g := mul_one _
  rw [totalWeight_eq_finrank] at exh_100
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ ∑ k, logHeight₁ (c k) := Finset.sum_nonneg fun k _ => zero_le_logHeight₁ _
  have hsum : ∑ k, ht (c k) = (∑ k, logHeight₁ (c k)) / Module.finrank ℚ F := by
    simp only [ht, Finset.sum_div]
  rw [hsum, ht, div_le_iff₀ hd]
  have e : ((g : ℝ) + 1) * (1 + (∑ k, logHeight₁ (c k)) / Module.finrank ℚ F) * Module.finrank ℚ F =
      (g + 1) * (Module.finrank ℚ F + ∑ k, logHeight₁ (c k)) := by
    field_simp
  rw [e]
  have h3 : (Module.finrank ℚ F : ℝ) * Real.log S ≤ Module.finrank ℚ F * g :=
    mul_le_mul_of_nonneg_left h_le_6265 hd.le
  nlinarith

end PolynomialSubstitution_11

theorem arithmetic_polynomial_condition_proved : arithmetic_polynomial_family_condition_1 := by
  intro g s F γ _ _ _ c q t hq hH wed_100
  have tan_101 : q ≠ 0 := by
    rintro rfl
    exact hH (by simp [subst])
  refine ⟨subst c q, hH, PolynomialSubstitution_11.total_degree_subst_le_2 c hq.1,
    fun α => PolynomialSubstitution_11.coeff_height_le_of_root_bound c hq tan_101 α, ?_⟩
  rwa [← coe_aeval_eq_eval]

end w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel

end

end

section

namespace w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel

theorem stable_lift_of_trace_congruence : w_arith.V.CoprimeSumHypotheses.arithmetic_polynomial_of_siegel_step :=
  w_arith.V.CoprimeSumHypotheses.arithmetic_condition_of_tangent_rank number_field_polynomial_condition_holds_12 arithmetic_polynomial_condition_proved tangent_finrank_eq_trdeg

end w_arith.Variants_1.PrimeFamilyCompatibility.DifferentialMatrixModel

end
