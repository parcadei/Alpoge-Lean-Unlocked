module
public import P.InvariantFamilyPolynomialBounds_M48614
public import P.Jump_M35996
public import P.CoefficientHeightMonomialLe_M81379
public import P.MulEqIffOfUnitRelation_M26415

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open MvPolynomial w_arith.V.is_adapted_family
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (coefficient_height coefficient_height_mul_le coefficient_height_sum_le_2 coefficient_height_monomial_le coefficient_height_add_le coefficient_height_neg)
open Fintype (card)

namespace has_affine_solution

def exists_embedding_tensor_retraction (γ ι φ : Type) : γ ⊕ ι → Option γ ⊕ IndependentTriple ι φ :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))

def partial_degree {γ ι : Type} (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v n => Sum.elim (fun _ => n) (fun _ => 0) v

def block_degree {γ ι : Type} (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v n => Sum.elim (fun _ => 0) (fun _ => n) v

theorem total_degree_eq_sum_exponents {γ ι : Type} (s : γ ⊕ ι →₀ ℕ) :
    partial_degree s + block_degree s = s.sum fun _ n => n := by
  unfold partial_degree block_degree
  rw [← Finsupp.sum_add]
  congr 1
  funext v n
  cases v <;> simp

theorem eval_scaled_monomial {γ ι R : Type} [CommRing R] (u w : R) (c : γ → R) (t : ι → R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v n => Sum.elim (fun g => u * c g) (fun l => w * t l) v ^ n) =
      u ^ partial_degree s * w ^ block_degree s * s.prod fun v n => Sum.elim c t v ^ n := by
  unfold partial_degree block_degree Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp [mul_pow]

def exists_homogeneous_extension {γ ι : Type} (φ : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ :=
  ∑ s ∈ P.support, C (P.coeff s) * rename (exists_embedding_tensor_retraction γ ι φ) (monomial s 1) * X (.inl none) ^ (K - partial_degree s) *
    X (.inr (.inl none)) ^ (K - block_degree s)

theorem scaled_polynomial_evaluation {γ ι φ R : Type} [CommRing R] {K : ℕ} (P : MvPolynomial (γ ⊕ ι) ℤ)
    (hK : P.totalDegree ≤ K) (c' : Option γ → R) (x : IndependentTriple ι φ → R) (c : γ → R) (t : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    eval_nested_mv_polynomial c' x (exists_homogeneous_extension φ K P) = (c' none * x (.inl none)) ^ K * eval_nested_mv_polynomial c t P := by
  conv_rhs => rw [P.as_sum]
  simp only [exists_homogeneous_extension, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd := total_degree_eq_sum_exponents s
  have hs' := (le_totalDegree hs).trans hK
  have h_loc_24996 : (Sum.elim c' x ∘ exists_embedding_tensor_retraction γ ι φ) = Sum.elim (fun g => c' none * c g) fun l => x (.inl none) * t l := by
    funext v
    cases v <;> simp [exists_embedding_tensor_retraction, hc, hx]
  have h1 : c' none ^ K = c' none ^ partial_degree s * c' none ^ (K - partial_degree s) := by rw [← pow_add]; congr 1; omega
  have h2 : x (.inl none) ^ K = x (.inl none) ^ block_degree s * x (.inl none) ^ (K - block_degree s) := by
    rw [← pow_add]; congr 1; omega
  simp only [eval_nested_mv_polynomial, map_mul, map_pow, coe_eval₂Hom, eval₂_C, eval₂_X, eval₂_rename, h_loc_24996, eval₂_monomial,
    eval_scaled_monomial, Sum.elim_inl, Sum.elim_inr, mul_pow, h1, h2, map_one]
  ring

theorem effective_form_bound_mono {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : Bounded_1 a P) : Bounded_1 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem bounded_homogeneous_extension {γ ι : Type} (φ : Type) {b K : ℕ} {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded_1 b P)
    (hK : b ≤ K) : Bounded_1 (2 * K) (exists_homogeneous_extension φ K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), (coefficient_height_sum_le_2 _ _).trans ?_⟩
  · have hd := total_degree_eq_sum_exponents s
    have hs' := (le_totalDegree hs).trans hP.1
    have h4 := totalDegree_mul (C (P.coeff s) * rename (exists_embedding_tensor_retraction γ ι φ) (monomial s 1) * X (.inl none) ^
      (K - partial_degree s)) (X (.inr (.inl none)) ^ (K - block_degree s) : MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ)
    have h3 := totalDegree_mul (C (P.coeff s) * rename (exists_embedding_tensor_retraction γ ι φ) (monomial s 1))
      (X (.inl none) ^ (K - partial_degree s) : MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ)
    have h2 := totalDegree_mul (C (P.coeff s) : MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ)
      (rename (exists_embedding_tensor_retraction γ ι φ) (monomial s 1))
    have hr := totalDegree_rename_le (exists_embedding_tensor_retraction γ ι φ) (monomial s (1 : ℤ))
    rw [totalDegree_C] at h2
    rw [totalDegree_X_pow] at h3 h4
    rw [totalDegree_monomial _ one_ne_zero] at hr
    omega
  · calc _ ≤ ∑ s ∈ P.support, (P.coeff s).natAbs := Finset.sum_le_sum fun s _ => by
          have h_loc_3096 : ∀ (v : Option γ ⊕ IndependentTriple ι φ) (k : ℕ), coefficient_height (X v ^ k : MvPolynomial _ ℤ) = 1 := by
            intro v k
            rw [X_pow_eq_monomial, coefficient_height_monomial_le]
            rfl
          refine (coefficient_height_mul_le _ _).trans ?_
          rw [h_loc_3096, mul_one]
          refine (coefficient_height_mul_le _ _).trans ?_
          rw [h_loc_3096, mul_one]
          refine (coefficient_height_mul_le _ _).trans ?_
          rw [C_apply, coefficient_height_monomial_le, rename_monomial, coefficient_height_monomial_le]
          simp
      _ ≤ 2 ^ b := hP.2
      _ ≤ 2 ^ (2 * K) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem degree_coeff_bound_variable {σ : Type} (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, by rw [show (∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs)
    = coefficient_height (X i : MvPolynomial σ ℤ) from rfl, X, coefficient_height_monomial_le]; norm_num⟩

theorem mv_polynomial_mul_bounded_add {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 a P) (hQ : Bounded_1 b Q) :
    Bounded_1 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (coefficient_height_mul_le P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem bounded_pow_1 {σ : Type} {a : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 a P) (k : ℕ) :
    Bounded_1 (k * a) (P ^ k) := by
  induction k with
  | zero => exact ⟨by simp, by simp⟩
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact mv_polynomial_mul_bounded_add ih hP

theorem bounded_finset_prod {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {k : ℕ} (hf : ∀ i ∈ s, Bounded_1 k (f i)) :
    Bounded_1 (s.card * k) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    exact mv_polynomial_mul_bounded_add (hf a (by simp)) (ih fun i hi => hf i (by simp [hi]))

theorem bounded_sum_of_card_le_pow_two {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {k : ℕ} (hf : ∀ i ∈ s, Bounded_1 k (f i)) :
    Bounded_1 (k + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (hf i hi).1.trans (by omega)),
    (coefficient_height_sum_le_2 _ _).trans ?_⟩
  calc ∑ i ∈ s, coefficient_height (f i) ≤ ∑ _i ∈ s, 2 ^ k := Finset.sum_le_sum fun i hi => (hf i hi).2
    _ = s.card * 2 ^ k := by simp
    _ ≤ 2 ^ s.card * 2 ^ k := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (k + s.card) := by rw [pow_add, mul_comm]

theorem bounded_neg {σ : Type} {a : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 a P) : Bounded_1 a (-P) :=
  ⟨(totalDegree_neg P).le.trans hP.1, (coefficient_height_neg P).le.trans hP.2⟩

theorem bounded_sub_succ_1 {σ : Type} {a : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 a P) (hQ : Bounded_1 a Q) :
    Bounded_1 (a + 1) (P - Q) := by
  refine ⟨(totalDegree_sub P Q).trans (max_le (hP.1.trans (by omega)) (hQ.1.trans (by omega))), ?_⟩
  rw [sub_eq_add_neg]
  refine (coefficient_height_add_le _ _).trans ?_
  rw [coefficient_height_neg, pow_succ, mul_two]
  exact Nat.add_le_add hP.2 hQ.2

theorem bounded_polynomial_eval {σ : Type} {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} {y : MvPolynomial σ ℤ}
    (hq : height_polynomial_bound g q) (hy : Bounded_1 g y) : Bounded_1 ((g + 1) ^ 2) (q.eval y) := by
  rw [Polynomial.eval_eq_sum_range]
  have h := bounded_sum_of_card_le_pow_two (Finset.range (q.natDegree + 1)) (fun i => q.coeff i * y ^ i) (k := g + g * g)
    fun i hi => effective_form_bound_mono (Nat.add_le_add_left (Nat.mul_le_mul_right _
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hq.1)) _) (mv_polynomial_mul_bounded_add (hq.2 i) (bounded_pow_1 hy i))
  rw [Finset.card_range] at h
  exact effective_form_bound_mono (by nlinarith [hq.1]) h

variable {γ ι ζ φ : Type} [Fintype φ]

def auxiliary_coordinate_transform (A K : ℕ) (evaluation_hom_condition : MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ) (h_loc_6597 h_loc_18442 : φ → MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ) :
    MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ :=
  (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
    (X (.inr (.inl none)) ^ A * evaluation_hom_condition * (∏ f, h_loc_6597 f) *
      (∏ f, (X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f true)) * X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f false)))) *
      X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
      ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f true)) ^ A * h_loc_18442 f)

def bilinear_coordinate_transform (e K : ℕ) (evaluation_hom_condition bilinear_indexed_matrix : MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ) (h_loc_6597 : φ → MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ) :
    MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ :=
  X (.inl none) * X (.inr (.inl none)) * bilinear_indexed_matrix * evaluation_hom_condition * (∏ f, h_loc_6597 f) *
    (∏ f, (X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f true)) * X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f false)))) *
    X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e

def jet_residue_polynomial (A K : ℕ) (evaluation_hom_condition : MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ) (h_loc_6597 h_loc_18442 : φ → MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ)
    (compatible_residues : φ × ζ → MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ) : pol_104 ζ φ → MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ :=
  fun l => Option.elim l
    ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * evaluation_hom_condition * (∏ f, h_loc_6597 f) *
        (∏ f, (X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f true)) * X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f false)))) *
        X (.inr (.inr (.inr 1)))) *
      (X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f true)) ^ A * h_loc_18442 f -
        X (.inr (.inr (.inr 0))) *
          ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f false)) ^ A * h_loc_18442 f))
    fun h_arg_473 => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * (∏ f, h_loc_6597 f) *
        (∏ f, (X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f true)) * X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f true)) ^ A * h_loc_18442 f) *
      (X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation h_arg_473.1 h_arg_473.2.1)) * compatible_residues (h_arg_473.1, h_arg_473.2.2))

open w_arith.V.is_adapted_family.bounded_degree_numerator_representation Classical in
theorem compatible_residue_polynomial_bound (𝒜 : SeparatingFormFamily γ ι ζ φ) (A e K : ℕ) (hW : 𝒜.W.natDegree = 1)
    (evaluation_hom_condition bilinear_indexed_matrix : MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ) (h_loc_6597 h_loc_18442 : φ → MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ)
    (compatible_residues : φ × ζ → MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ)
    (hD : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : IndependentTriple ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        eval_nested_mv_polynomial c' x evaluation_hom_condition = (c' none * x (.inl none)) ^ K * eval_nested_mv_polynomial c t 𝒜.D)
    (hP : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : IndependentTriple ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        eval_nested_mv_polynomial c' x bilinear_indexed_matrix = (c' none * x (.inl none)) ^ K * eval_nested_mv_polynomial c t (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hB : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : IndependentTriple ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, eval_nested_mv_polynomial c' x (h_loc_6597 f) = (c' none * x (.inl none)) ^ K * eval_nested_mv_polynomial c t ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (int_109 : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : IndependentTriple ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ group_action_of_lie_data : φ × ζ, eval_nested_mv_polynomial c' x (compatible_residues group_action_of_lie_data) =
          (c' none * x (.inl none)) ^ K * eval_nested_mv_polynomial c t ((𝒜.z group_action_of_lie_data.1 group_action_of_lie_data.2).eval (-𝒜.W.coeff 0)))
    (hE : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : IndependentTriple ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, eval_nested_mv_polynomial c' x (h_loc_18442 f) = (c' none * x (.inl none)) ^ K *
          eval_nested_mv_polynomial c t (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    CompatiblePolynomialPresentation 𝒜 A e (auxiliary_coordinate_transform A K evaluation_hom_condition h_loc_6597 h_loc_18442) (bilinear_coordinate_transform e K evaluation_hom_condition bilinear_indexed_matrix h_loc_6597) (jet_residue_polynomial A K evaluation_hom_condition h_loc_6597 h_loc_18442 compatible_residues) := by
  unfold auxiliary_coordinate_transform bilinear_coordinate_transform jet_residue_polynomial
  refine fun R _ c' x => ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩
  · simp only [map_mul, map_pow, eval_rat_func_x, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have scaled_root_bound := nested_evaluation_eq 𝒜 hW c t Θ hΘ
    have h_loc_8291 : ∀ j s, eval_nested_mv_polynomial c' x (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (IndependentTriple.exists_denominator_of_polynomial_relation f s)) ^ A * h_loc_18442 f) =
        (c' none * x (.inl none)) ^ K *
          triple_coordinate_term A x (eval_nested_mv_polynomial c t 𝒜.D) (fun f => eval_nested_mv_polynomial c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, eval_rat_func_x, Sum.elim_inr, hE R c' x c t hc hx, map_prod, triple_coordinate_term,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [scaled_root_bound, map_mul, map_pow, map_prod, eval_rat_func_x, Sum.elim_inl, Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, h_loc_8291]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
          true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
        true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, eval_rat_func_x, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            int_109 R c' x c t hc hx, h_loc_8291] at h'
          exact (mul_eq_iff_of_unit_relation hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, eval_rat_func_x, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h_loc_8291] at h'
          exact (mul_eq_iff_cleared_equation hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, eval_rat_func_x, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h_loc_8291]
          exact (mul_eq_iff_cleared_equation hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, eval_rat_func_x, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            int_109 R c' x c t hc hx, h_loc_8291]
          exact (mul_eq_iff_of_unit_relation hu hD' (by ring)).mpr (hs f s i)


theorem height_le_of_sum_bounds {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    20 * ((2 * (g + 1) ^ 3 + 2) * (2 * (g + 1) ^ 3 + 2)) ≤ G' g := by
  have h_loc_21473 : 1000 ≤ G^[2] g := hG.1.thousand_le_majorant g
  have a1 : g + 1 ≤ G^[1] g := hG.1.weight_lt_of_boundary_bound g
  have a2 : g + 1 ≤ G^[2] g := hG.1.up a1 (by norm_num)
  have a3 : (g + 1) ^ 3 ≤ G^[3] g := hG.1.pow_le_span_bounded_monomials a2 ((by norm_num : 3 ≤ 1000).trans h_loc_21473)
  have def_100 : 2 ≤ G^[3] g := hG.1.up ((by norm_num : 2 ≤ 1000).trans h_loc_21473) (by norm_num)
  have le_one_sub_inv_mul : 2 * (g + 1) ^ 3 ≤ G^[4] g := hG.1.mat_101 def_100 a3
  have iterate_two_pow_le_ack : 2 * (g + 1) ^ 3 + 2 ≤ G^[5] g := hG.1.lev_100 le_one_sub_inv_mul (hG.1.up def_100 (by norm_num))
  have iterate_ack_le_higher_ack := hG.1.mat_101 iterate_two_pow_le_ack iterate_two_pow_le_ack
  have a7 : 20 * ((2 * (g + 1) ^ 3 + 2) * (2 * (g + 1) ^ 3 + 2)) ≤ G^[7] g :=
    hG.1.mat_101 (hG.1.up ((by norm_num : 20 ≤ 1000).trans h_loc_21473) (by norm_num)) iterate_ack_le_higher_ack
  exact hG.le a7 (by norm_num)

end has_affine_solution

open has_affine_solution in
theorem exists_affine_solution : has_affine_solution := by
  intro G G' hG γ ι ζ φ _ _ 𝒜 A e g hW hg hS
  classical
  obtain ⟨h_loc_20842, h_le_6269, hzb, h_loc_12144⟩ := hS
  have hw := bounded_neg (h_le_6269.2 0)
  have hφ : card φ ≤ g := by omega
  have h2 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h_loc_8429 : g ≤ (g + 1) ^ 3 := by nlinarith
  have height_bound_prod : ∀ s : Finset φ, s.card ≤ g → g + s.card * (g + 1) ^ 2 ≤ (g + 1) ^ 3 := fun s hs => by
    have := Nat.mul_le_mul_right ((g + 1) ^ 2) hs
    nlinarith
  have hβ' := fun f => bounded_polynomial_eval (h_loc_12144 f) hw
  have finite_configuration_data : Bounded_1 ((g + 1) ^ 3) 𝒜.D := effective_form_bound_mono h_loc_8429 h_loc_20842
  have mem_period_index_set : ∀ f, Bounded_1 ((g + 1) ^ 3) ((𝒜.β f).eval (-𝒜.W.coeff 0)) := fun f => effective_form_bound_mono h2 (hβ' f)
  have iZ : ∀ group_action_of_lie_data : φ × ζ, Bounded_1 ((g + 1) ^ 3) ((𝒜.z group_action_of_lie_data.1 group_action_of_lie_data.2).eval (-𝒜.W.coeff 0)) := fun group_action_of_lie_data =>
    effective_form_bound_mono h2 (bounded_polynomial_eval (hzb group_action_of_lie_data.1 group_action_of_lie_data.2) hw)
  have h_loc_9411 : Bounded_1 ((g + 1) ^ 3) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)) :=
    effective_form_bound_mono ((Nat.le_add_left _ g).trans (height_bound_prod _ (by simpa using hφ))) (bounded_finset_prod _ _ fun f _ => hβ' f)
  have h_loc_17204 : ∀ f, Bounded_1 ((g + 1) ^ 3) (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)) := fun f =>
    effective_form_bound_mono (height_bound_prod _ (Finset.card_erase_le.trans (by simpa using hφ)))
      (mv_polynomial_mul_bounded_add h_loc_20842 (bounded_finset_prod _ _ fun f _ => hβ' f))
  set K := (g + 1) ^ 3 with hK
  set M := 2 * K + 2 with hM
  have hX : ∀ v : Option γ ⊕ IndependentTriple ι φ, Bounded_1 M (X v) := fun v => effective_form_bound_mono (by omega) (degree_coeff_bound_variable v)
  have hH : ∀ {P : MvPolynomial (γ ⊕ ι) ℤ}, Bounded_1 K P → Bounded_1 M (exists_homogeneous_extension φ K P) := fun hP =>
    effective_form_bound_mono (by omega) (bounded_homogeneous_extension φ hP le_rfl)
  have hfin := height_le_of_sum_bounds hG g
  rw [← hK, ← hM] at hfin
  have hc : (Finset.univ : Finset φ).card ≤ M := by rw [Finset.card_univ]; omega
  have hA : A ≤ M := by omega
  have he : e ≤ M := by omega
  have hK1 : K + 1 ≤ M := by omega
  have h1 : 1 ≤ M := by omega
  refine ⟨auxiliary_coordinate_transform A K (exists_homogeneous_extension φ K 𝒜.D) (fun f => exists_homogeneous_extension φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
      (fun f => exists_homogeneous_extension φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))),
    bilinear_coordinate_transform e K (exists_homogeneous_extension φ K 𝒜.D) (exists_homogeneous_extension φ K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
      (fun f => exists_homogeneous_extension φ K ((𝒜.β f).eval (-𝒜.W.coeff 0))),
    jet_residue_polynomial A K (exists_homogeneous_extension φ K 𝒜.D) (fun f => exists_homogeneous_extension φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
      (fun f => exists_homogeneous_extension φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)))
      (fun group_action_of_lie_data => exists_homogeneous_extension φ K ((𝒜.z group_action_of_lie_data.1 group_action_of_lie_data.2).eval (-𝒜.W.coeff 0))), ?_, ?_, ?_,
    compatible_residue_polynomial_bound 𝒜 A e K hW _ _ _ _ _
      (fun R _ c' x c t hc hx => scaled_polynomial_evaluation _ finite_configuration_data.1 c' x c t hc hx)
      (fun R _ c' x c t hc hx => scaled_polynomial_evaluation _ h_loc_9411.1 c' x c t hc hx)
      (fun R _ c' x c t hc hx f => scaled_polynomial_evaluation _ (mem_period_index_set f).1 c' x c t hc hx)
      (fun R _ c' x c t hc hx group_action_of_lie_data => scaled_polynomial_evaluation _ (iZ group_action_of_lie_data).1 c' x c t hc hx)
      (fun R _ c' x c t hc hx f => scaled_polynomial_evaluation _ (h_loc_17204 f).1 c' x c t hc hx)⟩
  · unfold auxiliary_coordinate_transform
    refine effective_form_bound_mono (le_trans ?_ hfin) (mv_polynomial_mul_bounded_add (bounded_pow_1 (mv_polynomial_mul_bounded_add (hX _) (hX _)) _)
      (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (bounded_pow_1 (hX _) _) (hH finite_configuration_data))
        (bounded_finset_prod _ _ fun f _ => hH (mem_period_index_set f))) (bounded_finset_prod _ _ fun f _ => mv_polynomial_mul_bounded_add (hX _) (hX _))) (hX _)) (hX _))
        (bounded_sum_of_card_le_pow_two _ _ fun f _ => mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (hX _) (bounded_pow_1 (hX _) _)) (hH (h_loc_17204 f)))))
    nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M hA, Nat.mul_le_mul_right M hc]
  · unfold bilinear_coordinate_transform
    refine effective_form_bound_mono (le_trans ?_ hfin) (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add
      (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (hX _) (hX _)) (hH h_loc_9411)) (hH finite_configuration_data)) (bounded_finset_prod _ _ fun f _ => hH (mem_period_index_set f)))
      (bounded_finset_prod _ _ fun f _ => mv_polynomial_mul_bounded_add (hX _) (hX _))) (hX _)) (bounded_pow_1 (mv_polynomial_mul_bounded_add (hX _) (hX _)) _))
      (bounded_pow_1 (hX _) _))
    nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M he, Nat.mul_le_mul_right M hc]
  · rintro (_ | h_arg_473)
    · refine effective_form_bound_mono (le_trans ?_ hfin) (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (bounded_pow_1 (mv_polynomial_mul_bounded_add (hX _) (hX _)) _)
        (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (bounded_pow_1 (hX _) _) (hH finite_configuration_data))
          (bounded_finset_prod _ _ fun f _ => hH (mem_period_index_set f))) (bounded_finset_prod _ _ fun f _ => mv_polynomial_mul_bounded_add (hX _) (hX _))) (hX _)))
        (bounded_sub_succ_1 (mv_polynomial_mul_bounded_add (hX _) (bounded_sum_of_card_le_pow_two _ _ fun f _ =>
            mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (hX _) (bounded_pow_1 (hX _) _)) (hH (h_loc_17204 f))))
          (mv_polynomial_mul_bounded_add (hX _) (bounded_sum_of_card_le_pow_two _ _ fun f _ =>
            mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (hX _) (bounded_pow_1 (hX _) _)) (hH (h_loc_17204 f))))))
      nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M hA, Nat.mul_le_mul_right M hc]
    · refine effective_form_bound_mono (le_trans ?_ hfin) (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (bounded_pow_1 (mv_polynomial_mul_bounded_add (hX _) (hX _)) _)
        (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (bounded_pow_1 (hX _) _)
          (bounded_finset_prod _ _ fun f _ => hH (mem_period_index_set f))) (bounded_finset_prod _ _ fun f _ => mv_polynomial_mul_bounded_add (hX _) (hX _))) (hX _))
          (hX _)) (bounded_sum_of_card_le_pow_two _ _ fun f _ => mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (hX _) (bounded_pow_1 (hX _) _)) (hH (h_loc_17204 f)))))
        (mv_polynomial_mul_bounded_add (hX _) (hH (iZ _))))
      nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M hA, Nat.mul_le_mul_right M hc]
end w_arith.V.EffectiveForm_1.FiniteIndexData
