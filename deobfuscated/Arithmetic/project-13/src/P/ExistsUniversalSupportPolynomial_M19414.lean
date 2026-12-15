import P.SmoothDiscriminantChart_M72512
import P.WittInverseCoeffClearingCondition_M62833
import P.MatrixMeasureMulLe_M23272

noncomputable section
namespace w_arith.FixedDegree_1.PolynomialRelations_6
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)
open Fintype (card)

structure MultiplicativeAlgebraFiltration {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (Φ : ℤ → Submodule K S) : Prop where
  mono : Monotone Φ
  one : (1 : S) ∈ Φ 0
  mul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)

def GradedFractionGenerators (p m : ℕ) {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (Φ : ℤ → Submodule K S) (ω : (RelationTerm fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (Pol_101 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

section GradedFractionGenerators
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
  {Φ : ℤ → Submodule K S} {ω : (RelationTerm fun _ : κ => m + 1) → ℤ}

theorem GradedFractionGenerators.exists_bounded_local_ideal_expansion (γ : ℤ) : GradedFractionGenerators p m Φ ω γ 0 := by
  intro j _ I
  simp

theorem GradedFractionGenerators.mono (hΦ : MultiplicativeAlgebraFiltration Φ) {γ γ' : ℤ} (h : γ' ≤ γ) {a} (ha : GradedFractionGenerators p m Φ ω γ a) :
    GradedFractionGenerators p m Φ ω γ' a := by
  intro j hj I
  refine hΦ.mono ?_ (ha j hj I)
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

theorem GradedFractionGenerators.add [CharP K p] (hSub : CharacteristicPhaseAction) (hΦ : MultiplicativeAlgebraFiltration Φ) {γ : ℤ} {a b}
    (ha : GradedFractionGenerators p m Φ ω γ a) (hb : GradedFractionGenerators p m Φ ω γ b) : GradedFractionGenerators p m Φ ω γ (a + b) ∧ GradedFractionGenerators p m Φ ω γ (-a) :=
  (hSub p m K S κ Φ ω hΦ.mono hΦ.one hΦ.mul).1 γ a b ha hb

theorem GradedFractionGenerators.mul [CharP K p] (hSub : CharacteristicPhaseAction) (hΦ : MultiplicativeAlgebraFiltration Φ) {γ γ' : ℤ} {a b}
    (ha : GradedFractionGenerators p m Φ ω γ a) (hb : GradedFractionGenerators p m Φ ω γ' b) : GradedFractionGenerators p m Φ ω (γ + γ') (a * b) :=
  (hSub p m K S κ Φ ω hΦ.mono hΦ.one hΦ.mul).2.1 γ γ' a b ha hb

theorem GradedFractionGenerators.fg_adjoin_and_is_transcendence_basis [CharP K p] (hSub : CharacteristicPhaseAction) (hΦ : MultiplicativeAlgebraFiltration Φ) {γ : ℤ} {a b}
    (ha : GradedFractionGenerators p m Φ ω γ a) (hb : GradedFractionGenerators p m Φ ω γ b) : GradedFractionGenerators p m Φ ω γ (a - b) := by
  rw [sub_eq_add_neg]
  exact (GradedFractionGenerators.add hSub hΦ ha (GradedFractionGenerators.add hSub hΦ hb hb).2).1

theorem GradedFractionGenerators.pol_100 [CharP K p] (hSub : CharacteristicPhaseAction) (hΦ : MultiplicativeAlgebraFiltration Φ) {γ : ℤ} {ι : Type}
    (s : Finset ι) (f : ι → WittVector p (Pol_101 S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, GradedFractionGenerators p m Φ ω γ (f i)) : GradedFractionGenerators p m Φ ω γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (GradedFractionGenerators.exists_bounded_local_ideal_expansion γ : GradedFractionGenerators p m Φ ω γ 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (GradedFractionGenerators.add hSub hΦ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).1

private theorem GradedFractionGenerators.tendsto_of_flat_valuation_transfer (hΦ : MultiplicativeAlgebraFiltration Φ) :
    GradedFractionGenerators p m Φ ω 0 (1 : WittVector p (Pol_101 S fun _ : κ => m + 1)) := by
  classical
  intro j _ I
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.one_coeff_zero, MvPolynomial.coeff_one]
    split_ifs with h
    · subst h
      simpa using hΦ.one
    · exact zero_mem _
  · rw [WittVector.one_coeff_eq_of_pos (p := p) (R := Pol_101 S fun _ : κ => m + 1) (hn := hj0),
        MvPolynomial.coeff_zero]
    exact zero_mem _

theorem GradedFractionGenerators.witt_filtration_finset_prod [CharP K p] (hSub : CharacteristicPhaseAction) (hΦ : MultiplicativeAlgebraFiltration Φ) {ι : Type}
    (s : Finset ι) (g : ι → ℤ) (f : ι → WittVector p (Pol_101 S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, GradedFractionGenerators p m Φ ω (g i) (f i)) : GradedFractionGenerators p m Φ ω (∑ i ∈ s, g i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (GradedFractionGenerators.tendsto_of_flat_valuation_transfer hΦ : GradedFractionGenerators p m Φ ω 0 (1 : WittVector p (Pol_101 S fun _ : κ => m + 1)))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact GradedFractionGenerators.mul hSub hΦ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem GradedFractionGenerators.pow [CharP K p] (hSub : CharacteristicPhaseAction) (hΦ : MultiplicativeAlgebraFiltration Φ) {γ : ℤ} {a}
    (ha : GradedFractionGenerators p m Φ ω γ a) (n : ℕ) : GradedFractionGenerators p m Φ ω (n * γ) (a ^ n) := by
  induction n with
  | zero => simpa using (GradedFractionGenerators.tendsto_of_flat_valuation_transfer hΦ : GradedFractionGenerators p m Φ ω 0 (1 : WittVector p (Pol_101 S fun _ : κ => m + 1)))
  | succ n ih =>
    rw [pow_succ]
    have e : ((n + 1 : ℕ) : ℤ) * γ = n * γ + γ := by push_cast; ring
    rw [e]
    exact GradedFractionGenerators.mul hSub hΦ ih ha

theorem GradedFractionGenerators.witt_constant_map_identity {γ : ℤ} (s : WittVector p S)
    (hs : ∀ j ≤ m, s.coeff j ∈ Φ (-(p ^ j * (γ - 2 * j)))) :
    GradedFractionGenerators p m Φ ω γ (WittVector.map (C : S →+* Pol_101 S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs with h
  · subst h
    simpa using hs j hj
  · exact zero_mem _

theorem GradedFractionGenerators.exists_universal_support_polynomial (hΦ : MultiplicativeAlgebraFiltration Φ) {γ : ℤ} (a : κ)
    (h : ∀ j (hj : j < m + 1), (p : ℤ) ^ j * (γ - 2 * j) ≤ ω ⟨(a, j), hj⟩) :
    GradedFractionGenerators p m Φ ω γ (exists_universal_support_polynomial p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  have hj' : j < m + 1 := by omega
  have hc : (Ari_102.Pri_101.PolynomialElimination_2.exists_universal_support_polynomial p (fun _ : κ => m + 1) S a).coeff j =
      MvPolynomial.X (⟨(a, j), hj'⟩ : RelationTerm fun _ : κ => m + 1) := by
    simp [Ari_102.Pri_101.PolynomialElimination_2.exists_universal_support_polynomial, hj]
    rfl
  rw [hc]
  by_cases h' : Finsupp.single (⟨(a, j), hj'⟩ : RelationTerm fun _ : κ => m + 1) 1 = I
  swap
  · have : (MvPolynomial.X (⟨(a, j), hj'⟩ : RelationTerm fun _ : κ => m + 1) : Pol_101 S fun _ : κ => m + 1).coeff
        I = 0 := by
      erw [MvPolynomial.coeff_X', if_neg h']
    erw [this]
    exact zero_mem _
  · subst h'
    erw [MvPolynomial.coeff_X]
    try erw [if_pos rfl]
    refine hΦ.mono ?_ hΦ.one
    have := h j hj'
    have hw : Finsupp.weight ω (Finsupp.single (⟨(a, j), hj'⟩ : RelationTerm fun _ : κ => m + 1) 1) =
        ω ⟨(a, j), hj'⟩ := by
      first
        | (rw [Finsupp.weight_apply, Finsupp.sum_single_index] <;> simp)
        | (erw [Finsupp.weight_single]; simp)
    erw [hw]
    linarith

theorem GradedFractionGenerators.graded_witt_substitution_bound [CharP K p] (hSub : CharacteristicPhaseAction) (hΦ : MultiplicativeAlgebraFiltration Φ) {ι : Type}
    (γ : ι → ℤ) (z : WittCoordinateLift p ι (Pol_101 S fun _ : κ => m + 1)) (h : ∀ l, GradedFractionGenerators p m Φ ω (γ l) (z l))
    (I' : Mat_100 fun _ : ι => m + 1) (I : Mat_100 fun _ : κ => m + 1) :
    (ev S _ z (monomial I' 1)).coeff I ∈
      Φ (Finsupp.weight ω I - Finsupp.weight
          (fun v => (p : ℤ) ^ v.1.2 * (γ v.1.1 - 2 * v.1.2)) I') := by
  have key := (hSub p m K S κ Φ ω hΦ.mono hΦ.one hΦ.mul).2.2 ι γ z h I' I
  have e : ev S (fun _ : ι => m + 1) z (MvPolynomial.monomial I' 1) =
      ev K (fun _ : ι => m + 1) z (MvPolynomial.monomial I' 1) := by
    simp only [ev, aeval_monomial, map_one, one_mul]
  rw [e]
  exact key

theorem GradedFractionGenerators.eval [CharP K p] (hSub : CharacteristicPhaseAction) (hΦ : MultiplicativeAlgebraFiltration Φ) {ι B : Type}
    [CommRing B] (f : B →+* WittVector p (Pol_101 S fun _ : κ => m + 1))
    (z : ι → WittVector p (Pol_101 S fun _ : κ => m + 1)) (hf : ∀ b, GradedFractionGenerators p m Φ ω 0 (f b))
    (hz : ∀ l, GradedFractionGenerators p m Φ ω 0 (z l)) (F : MvPolynomial ι B) : GradedFractionGenerators p m Φ ω 0 (eval₂ f z F) := by
  induction F using MvPolynomial.induction_on with
  | C b => rw [eval₂_C]; exact hf b
  | add P Q hP hQ => rw [eval₂_add]; exact (GradedFractionGenerators.add hSub hΦ hP hQ).1
  | mul_X P n hP =>
    rw [eval₂_mul, eval₂_X]
    have := GradedFractionGenerators.mul hSub hΦ hP (hz n)
    rwa [add_zero] at this

theorem GradedFractionGenerators.graded_fraction_generators_aeval [CharP K p] (hSub : CharacteristicPhaseAction) (hΦ : MultiplicativeAlgebraFiltration Φ) {ι B : Type}
    [CommRing B] (f : B →+* WittVector p (Pol_101 S fun _ : κ => m + 1))
    (z : ι → WittVector p (Pol_101 S fun _ : κ => m + 1)) (hf : ∀ b, GradedFractionGenerators p m Φ ω 0 (f b))
    (hz : ∀ l, GradedFractionGenerators p m Φ ω (-1) (z l)) (F : MvPolynomial ι B) {d : ℕ} (hF : F.totalDegree ≤ d) :
    GradedFractionGenerators p m Φ ω (-d) (eval₂ f z F) := by
  classical
  rw [F.as_sum, eval₂_sum]
  refine GradedFractionGenerators.pol_100 hSub hΦ _ _ fun s hs => ?_
  rw [eval₂_monomial]
  have height_bound_prod : GradedFractionGenerators p m Φ ω (∑ i ∈ s.support, ((s i : ℕ) : ℤ) * (-1))
      (∏ i ∈ s.support, z i ^ s i) :=
    GradedFractionGenerators.witt_filtration_finset_prod hSub hΦ s.support _ (fun i => z i ^ s i) fun i _ => GradedFractionGenerators.pow hSub hΦ (hz i) (s i)
  have hmul := GradedFractionGenerators.mul hSub hΦ (hf (F.coeff s)) height_bound_prod
  refine GradedFractionGenerators.mono hΦ ?_ hmul
  have exists_weighted_homogeneous_monic_relation : (s.sum fun _ e => e) ≤ F.totalDegree := le_totalDegree hs
  have hsum : (∑ i ∈ s.support, ((s i : ℕ) : ℤ)) = ((s.sum fun _ e => e : ℕ) : ℤ) := by
    simp [Finsupp.sum]
  simp only [mul_neg, mul_one, Finset.sum_neg_distrib, zero_add, hsum]
  omega

theorem GradedFractionGenerators.exists_eval_sub_eq_sum [CharP K p] (hSub : CharacteristicPhaseAction) (hΦ : MultiplicativeAlgebraFiltration Φ) {ι B : Type}
    [Fintype ι] [CommRing B] (f : B →+* WittVector p (Pol_101 S fun _ : κ => m + 1))
    (x y : ι → WittVector p (Pol_101 S fun _ : κ => m + 1)) (hf : ∀ b, GradedFractionGenerators p m Φ ω 0 (f b))
    (hx : ∀ l, GradedFractionGenerators p m Φ ω 0 (x l)) {γ : ℤ} (hγ : 0 ≤ γ) (hy : ∀ l, GradedFractionGenerators p m Φ ω γ (y l))
    (F : MvPolynomial ι B) :
    GradedFractionGenerators p m Φ ω γ (eval₂ f (fun l => x l + y l) F - eval₂ f x F) ∧
      GradedFractionGenerators p m Φ ω (2 * γ) (eval₂ f (fun l => x l + y l) F - eval₂ f x F -
        ∑ l, eval₂ f x (pderiv l F) * y l) := by
  classical
  have hxy : ∀ l, GradedFractionGenerators p m Φ ω 0 (x l + y l) :=
    fun l => (GradedFractionGenerators.add hSub hΦ (hx l) (GradedFractionGenerators.mono hΦ hγ (hy l))).1
  induction F using MvPolynomial.induction_on with
  | C b =>
    simp only [eval₂_C, sub_self, pderiv_C, eval₂_zero, zero_mul, Finset.sum_const_zero]
    exact ⟨GradedFractionGenerators.exists_bounded_local_ideal_expansion γ, GradedFractionGenerators.exists_bounded_local_ideal_expansion _⟩
  | add P Q hP hQ =>
    have e1 : eval₂ f (fun l => x l + y l) (P + Q) - eval₂ f x (P + Q) =
        (eval₂ f (fun l => x l + y l) P - eval₂ f x P) +
          (eval₂ f (fun l => x l + y l) Q - eval₂ f x Q) := by
      simp only [eval₂_add]; ring
    have e2 : eval₂ f (fun l => x l + y l) (P + Q) - eval₂ f x (P + Q) -
        ∑ l, eval₂ f x (pderiv l (P + Q)) * y l =
        (eval₂ f (fun l => x l + y l) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * y l) +
          (eval₂ f (fun l => x l + y l) Q - eval₂ f x Q - ∑ l, eval₂ f x (pderiv l Q) * y l) := by
      simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [e2, e1]
    exact ⟨(GradedFractionGenerators.add hSub hΦ hP.1 hQ.1).1, (GradedFractionGenerators.add hSub hΦ hP.2 hQ.2).1⟩
  | mul_X P n hP =>
    have hs : ∑ l, eval₂ f x (pderiv l (P * X n)) * y l =
        eval₂ f x P * y n + x n * ∑ l, eval₂ f x (pderiv l P) * y l := by
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_X,
        add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_eq_single n]
        · simp
        · intro l _ hl
          simp [Pi.single_apply, Ne.symm hl]
        · simp
      · refine Finset.sum_congr rfl fun l _ => ?_
        ring
    have e1 : eval₂ f (fun l => x l + y l) (P * X n) - eval₂ f x (P * X n) =
        (eval₂ f (fun l => x l + y l) P - eval₂ f x P) * (x n + y n) + eval₂ f x P * y n := by
      simp only [eval₂_mul, eval₂_X]; ring
    have e2 : eval₂ f (fun l => x l + y l) (P * X n) - eval₂ f x (P * X n) -
        ∑ l, eval₂ f x (pderiv l (P * X n)) * y l =
        (eval₂ f (fun l => x l + y l) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * y l) * x n +
          (eval₂ f (fun l => x l + y l) P - eval₂ f x P) * y n := by
      rw [hs]; simp only [eval₂_mul, eval₂_X]; ring
    rw [e2, e1]
    have hPx := GradedFractionGenerators.eval hSub hΦ f x hf hx P
    have a1 := GradedFractionGenerators.mul hSub hΦ hP.1 (hxy n)
    have a2 := GradedFractionGenerators.mul hSub hΦ hPx (hy n)
    rw [add_zero] at a1
    rw [zero_add] at a2
    have evr_100 := GradedFractionGenerators.mul hSub hΦ hP.2 (hx n)
    have blm_100 := GradedFractionGenerators.mul hSub hΦ hP.1 (hy n)
    rw [add_zero] at evr_100
    rw [← two_mul] at blm_100
    exact ⟨(GradedFractionGenerators.add hSub hΦ a1 a2).1, (GradedFractionGenerators.add hSub hΦ evr_100 blm_100).1⟩
end GradedFractionGenerators

section h_arg_8457
variable {K S μ : Type} [Field K] [CommRing S] [Algebra K S]

def ring_filtration_of_submodules (p m : ℕ) (Ψ : ℤ → ℕ → Submodule K S) (n : ℤ) :
    Submodule K (Pol_101 S fun _ : μ => m + 1) where
  carrier := {f | ∀ d, f.coeff d ∈ Ψ n (Finsupp.weight
      (fun v : RelationTerm fun _ : μ => m + 1 => p ^ v.1.2) d)}
  add_mem' := by
    intro a b ha hb d
    rw [MvPolynomial.coeff_add]
    exact add_mem (ha d) (hb d)
  zero_mem' := by
    intro d
    simp
  smul_mem' := by
    intro c a ha d
    rw [MvPolynomial.coeff_smul]
    exact Submodule.smul_mem _ c (ha d)

theorem multiplicative_filtration_of_submodules {p m : ℕ} {Ψ : ℤ → ℕ → Submodule K S}
    (hmono : ∀ U a b, a ≤ b → Ψ a U ≤ Ψ b U) (h1 : (1 : S) ∈ Ψ 0 0)
    (hmul : ∀ a b U U', Ψ a U * Ψ b U' ≤ Ψ (a + b) (U + U')) :
    MultiplicativeAlgebraFiltration (ring_filtration_of_submodules (μ := μ) p m Ψ) := by
  classical
  refine ⟨fun a b hab f hf d => hmono _ a b hab (hf d), fun d => ?_, fun a b => ?_⟩
  · rw [MvPolynomial.coeff_one]
    split_ifs with h
    · subst h; simpa using h1
    · exact zero_mem _
  · rw [Submodule.mul_le]
    intro f hf g hg d
    rw [MvPolynomial.coeff_mul]
    refine Submodule.sum_mem _ fun unflatten_column huv => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    have := hmul a b _ _ (Submodule.mul_mem_mul (hf unflatten_column.1) (hg unflatten_column.2))
    rwa [← map_add, huv] at this
end h_arg_8457

end w_arith.FixedDegree_1.PolynomialRelations_6
