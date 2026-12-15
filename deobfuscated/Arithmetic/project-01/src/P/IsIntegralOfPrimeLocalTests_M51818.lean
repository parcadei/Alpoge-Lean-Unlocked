import Mathlib

noncomputable section

open Matrix MvPolynomial

namespace ProjectiveVarieties_1.K

structure NonarchimedeanPlaceFamily (E L : Type) [Field E] [Field L] where
  P : Type
  e : P → E →+* L
  v : P → AbsoluteValue L ℝ
  nonarchimedean_sum_le_one_mul : ∀ p, IsNonarchimedean (v p)
  nat : ∀ p (n : ℕ), n ≠ 0 → v p n = 1
  fin : ∀ x, {p | 1 < v p (e p x)}.Finite
  prod : ∀ x ≠ 0, ∑ᶠ p, Real.log (v p (e p x)) = 0

section Defs
variable {E L R ι σ Λ : Type} [Field E] [Field L] [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  {m : ℕ}

def matrix_absolute_value_condition_1 (v : AbsoluteValue L ℝ) (k : Matrix ι ι L) : Prop := (∀ i j, v (k i j) ≤ 1) ∧ v k.det = 1

def isi_100 (v : AbsoluteValue L ℝ) (S : Matrix ι σ L) : ℝ := ⨆ I : σ → ι, v (S.submatrix I id).det

def local_matrix_family_condition (A : NonarchimedeanPlaceFamily E L) (g : A.P → Matrix ι ι L) : Prop := (∀ p, (g p).det ≠ 0) ∧ {p | ¬ matrix_absolute_value_condition_1 (A.v p) (g p)}.Finite

def finrank_adjoin_le_card_of_galois_labels (A : NonarchimedeanPlaceFamily E L) (g : A.P → Matrix ι ι L) (S : Matrix ι σ E) : ℝ :=
  -∑ᶠ p, Real.log (isi_100 (A.v p) (g p * S.map (A.e p)))

def matrix_family_valuation_condition (A : NonarchimedeanPlaceFamily E L) (g : A.P → Matrix ι ι L) (T : Set ι) (a : ℝ) : Prop := ∀ (s : ℕ) (S : Matrix ι (Fin s) E),
  LinearIndependent E Sᵀ → (∀ i ∉ T, S i = 0) → finrank_adjoin_le_card_of_galois_labels A g S ≤ a * s

def arithmeticAction_1 (g : Matrix ι ι R) (x : (Fin m → ι) → R) (I : Fin m → ι) : R := ∑ J, (∏ s, g (I s) (J s)) * x J

def base_change_of_transcendence_basis (A : NonarchimedeanPlaceFamily E L) (g : A.P → Matrix ι ι L) (x : (Fin m → ι) → E) : ℝ :=
  -∑ᶠ p, Real.log (⨆ I, A.v p (arithmeticAction_1 (g p) (A.e p ∘ x) I))

def FilteredNilpotentGenerators (κ : ι → Λ) (g : Matrix ι ι R) : Prop := ∀ i j, κ i ≠ κ j → g i j = 0

def wt (I : Fin m → ι) (i : ι) : ℕ := (Finset.univ.filter fun s => I s = i).card

def multiplicity_condition (d : ℕ) (n : ι → ℕ) (x : (Fin m → ι) → R) : Prop := ∃ c : (Fin m → ι) → ℕ, c ≠ 0 ∧ (∀ I, x I = 0 → c I = 0) ∧
  ∀ i, d * ∑ I, c I * wt I i = (∑ I, c I) * n i

def exists_bounded_eliminant_of_invariant_family (n : ι → ℕ) (g : Matrix ι ι R) : R :=
  ∏ t ∈ Finset.range (∑ i, n i), (g.submatrix (Subtype.val : {i // t < n i} → ι) Subtype.val).det

def lead (d : ℕ) (n : ι → ℕ) (x : (Fin m → ι) → R) (I : Fin m → ι) : R := if d * ∑ s, n (I s) = ∑ i, n i ^ 2 then x I else 0

end Defs

def nonarchimedean_matrix_criterion (Q : ∀ (E L ι : Type) [Field E] [Field L] [Fintype ι] [DecidableEq ι] (A : NonarchimedeanPlaceFamily E L)
    (_ : A.P → Matrix ι ι L), Prop) : Prop := ∀ (E L ι : Type) [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Fintype ι]
  [DecidableEq ι] (A : NonarchimedeanPlaceFamily E L) g, local_matrix_family_condition A g → Q E L ι A g

def Local_1 : Prop := ∀ (L ι σ Λ : Type) [Field L] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  (v : AbsoluteValue L ℝ), IsNonarchimedean v → (∀ (k : Matrix ι ι L) (S : Matrix ι σ L) (h : Matrix σ σ L),
    (matrix_absolute_value_condition_1 v k → isi_100 v (k * S) = isi_100 v S ∧ matrix_absolute_value_condition_1 v k⁻¹ ∧ ∀ (m : ℕ) (x : (Fin m → ι) → L),
      ⨆ I, v (arithmeticAction_1 k x I) = ⨆ I, v (x I)) ∧ isi_100 v (S * h) = isi_100 v S * v h.det ∧ (LinearIndependent L Sᵀ → 0 < isi_100 v S) ∧
      ∀ f : σ → ι, (∀ i ∉ Set.range f, S i = 0) → isi_100 v S = v (S.submatrix f id).det) ∧
  ∀ (F : Subfield L) (κ : ι → Λ) (n : ι → ℕ) (g : Matrix ι ι L), FilteredNilpotentGenerators κ g → (∀ i j, g i j ∈ F) → ∃ k b, g = k * b ∧ matrix_absolute_value_condition_1 v k ∧
    FilteredNilpotentGenerators κ k ∧ FilteredNilpotentGenerators κ b ∧ ∀ i j, k i j ∈ F ∧ b i j ∈ F ∧ (n i < n j → b i j = 0)

def local_test_absolute_valuation_condition : Prop := ∀ (R ι : Type) [CommRing R] [Fintype ι] [DecidableEq ι] (m d : ℕ) (n : ι → ℕ) (g h : Matrix ι ι R)
  (x : (Fin m → ι) → R), arithmeticAction_1 (g * h) x = arithmeticAction_1 g (arithmeticAction_1 h x) ∧ arithmeticAction_1 1 x = x ∧
    (∀ c : ι → R, exists_bounded_eliminant_of_invariant_family n (diagonal c) = ∏ i, c i ^ n i ∧ ∀ I, arithmeticAction_1 (diagonal c) x I = (∏ i, c i ^ wt I i) * x I) ∧
    (FilteredNilpotentGenerators n h → exists_bounded_eliminant_of_invariant_family n (g * h) = exists_bounded_eliminant_of_invariant_family n g * exists_bounded_eliminant_of_invariant_family n h ∧ exists_bounded_eliminant_of_invariant_family n hᵀ = exists_bounded_eliminant_of_invariant_family n h ∧ (IsUnit h.det → IsUnit (exists_bounded_eliminant_of_invariant_family n h))) ∧
    (∀ (R' : Type) [CommRing R'] (φ : R →+* R'), φ ∘ arithmeticAction_1 g x = arithmeticAction_1 (g.map φ) (φ ∘ x) ∧ φ (exists_bounded_eliminant_of_invariant_family n g) = exists_bounded_eliminant_of_invariant_family n (g.map φ)) ∧
    ((∀ i j, n i < n j → g i j = 0) → (∀ i j, h i j = if n i = n j then g i j else 0) → exists_bounded_eliminant_of_invariant_family n g = exists_bounded_eliminant_of_invariant_family n h ∧
      ((∀ I, x I ≠ 0 → ∑ i, n i ^ 2 ≤ d * ∑ s, n (I s)) → 0 < d → lead d n (arithmeticAction_1 g x) = arithmeticAction_1 h (lead d n x) ∧
        ∀ I, arithmeticAction_1 g x I ≠ 0 → ∑ i, n i ^ 2 ≤ d * ∑ s, n (I s)))

def MixedIndexAxioms : Prop := nonarchimedean_matrix_criterion fun E _ ι _ _ _ _ A g => ∃ δ : Submodule E (ι → E) → ℝ, BddAbove (Set.range δ) ∧
  (∀ U W, δ U + δ W ≤ δ (U ⊓ W) + δ (U ⊔ W)) ∧ ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (S : Matrix ι σ E),
    LinearIndependent E Sᵀ → finrank_adjoin_le_card_of_galois_labels A g S = δ (Submodule.span E (Set.range Sᵀ)) ∧
      (Function.support fun p => Real.log (isi_100 (A.v p) (g p * S.map (A.e p)))).Finite

def absolute_value_valuation_condition : Prop := ∀ (E V : Type) [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  (δ : Submodule E V → ℝ), BddAbove (Set.range δ) → (∀ U W, δ U + δ W ≤ δ (U ⊓ W) + δ (U ⊔ W)) →
    ∃ N, ∃ ε > 0, ∀ U, δ U ≤ δ N ∧ (¬ U ≤ N → δ U + ε ≤ δ N)

def bombieri_lang_height_hypothesis : Prop := ∀ (E L E' : Type) [Field E] [Field L] [IsAlgClosed L] [Field E'] [CharZero E] [Algebra E E']
  [FiniteDimensional E E'] [IsGalois E E'] (A : NonarchimedeanPlaceFamily E L), ∃ (A' : NonarchimedeanPlaceFamily E' L) (π : A'.P → A.P) (c : ℕ), 0 < c ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (g : A.P → Matrix ι ι L), local_matrix_family_condition A g → local_matrix_family_condition A' (g ∘ π) ∧
      (∀ T a, matrix_family_valuation_condition A g T a → matrix_family_valuation_condition A' (g ∘ π) T (c * a)) ∧
        ∀ (m : ℕ) (x : (Fin m → ι) → E), x ≠ 0 → base_change_of_transcendence_basis A' (g ∘ π) (algebraMap E E' ∘ x) = c * base_change_of_transcendence_basis A g x

def absolute_value_compatibility_6 : Prop := ∀ (ι σ : Type) [Fintype ι] [Fintype σ] [Nonempty σ] (w : σ → ι → ℚ), ∃ c : σ → ℚ, (∀ s, 0 ≤ c s) ∧
  ∑ s, c s = 1 ∧ ∀ t, (∑ s, c s • w s) ⬝ᵥ (∑ s, c s • w s) ≤ (∑ s, c s • w s) ⬝ᵥ w t

def valuation_family_condition : Prop := ∀ (Ω ι Λ : Type) [Field Ω] [IsAlgClosed Ω] [Fintype ι] [DecidableEq ι] (m : ℕ) (κ : ι → Λ)
  (x : (Fin m → ι) → Ω), x ≠ 0 → ∃ (h : Matrix ι ι Ω) (d : ℕ) (n : ι → ℕ), FilteredNilpotentGenerators κ h ∧ h.det ≠ 0 ∧ 0 < d ∧
    (∀ I, arithmeticAction_1 h x I ≠ 0 → ∑ i, n i ^ 2 ≤ d * ∑ s, n (I s)) ∧ ∀ (k : Type) [Field k] (φ : Ω →+* k) (l : Matrix ι ι k),
      FilteredNilpotentGenerators κ l → FilteredNilpotentGenerators n l → l.det ≠ 0 → multiplicity_condition d n (arithmeticAction_1 l (φ ∘ lead d n (arithmeticAction_1 h x)))

def finite_valuation_family_condition (Q : ∀ (Ω ι Λ : Type) [Field Ω] [CharZero Ω] [Fintype ι] [DecidableEq ι] (m _d : ℕ) (_ : ι → ℕ) (_ : ι → Λ)
    (_ : (Fin m → ι) → Ω), Prop) : Prop := ∀ (Ω ι Λ : Type) [Field Ω] [CharZero Ω] [Fintype ι] [DecidableEq ι] (m d : ℕ)
  (n : ι → ℕ) (κ : ι → Λ) (x : (Fin m → ι) → Ω), (∀ i j, κ i = κ j → n i = n j) →
    (∀ (k : Type) [Field k] (φ : Ω →+* k) (l : Matrix ι ι k), FilteredNilpotentGenerators κ l → l.det ≠ 0 → multiplicity_condition d n (arithmeticAction_1 l (φ ∘ x))) →
      Q Ω ι Λ m d n κ x

def abs_value_valuation_compatibility_2 : Prop := ∀ (K ι Λ : Type) [Field K] [Fintype ι] [DecidableEq ι] (O : ValuationSubring K) (κ : ι → Λ)
  (g : Matrix ι ι K), FilteredNilpotentGenerators κ g → ∃ (k k' : Matrix ι ι O) (c : ι → K), FilteredNilpotentGenerators κ k ∧ FilteredNilpotentGenerators κ k' ∧ IsUnit k.det ∧ IsUnit k'.det ∧
    g = k.map O.subtype * diagonal c * k'.map O.subtype

def local_test_absolute_value_compatibility : Prop := finite_valuation_family_condition fun Ω ι _ _ _ _ _ _ d n κ x => ∀ (K : Type) [Field K] (φ : Ω →+* K)
  (O : ValuationSubring K) (l : Matrix ι ι K), (∀ c, φ c ∈ O) → FilteredNilpotentGenerators κ l → l.det ≠ 0 →
    ∃ I, O.valuation (exists_bounded_eliminant_of_invariant_family n l) ≤ O.valuation (arithmeticAction_1 l (φ ∘ x) I) ^ d

def exi_114 {R σ : Type} [CommRing R] (P Q : MvPolynomial σ R) : R :=
  ∑ α ∈ P.support, (α.prod fun _ k => (k.factorial : R)) * P.coeff α * Q.coeff α

def absolute_value_valuation_condition_2 : Prop := (∀ (R σ : Type) [CommRing R] [Fintype σ] (M : Matrix σ σ R) (P Q : MvPolynomial σ R),
  exi_114 P (aeval (fun i => ∑ j, C (M i j) * X j) Q) = exi_114 (aeval (fun i => ∑ j, C (M j i) * X j) P) Q) ∧
    ∀ (σ : Type) (P : MvPolynomial σ ℚ), P ≠ 0 → exi_114 P P ≠ 0

def orbit_label_condition : Prop := finite_valuation_family_condition fun _ ι _ _ _ _ _ m d n κ x => ∃ (i : ℕ) (f : MvPolynomial (Fin m → ι) ℚ), 0 < i ∧
  f.IsHomogeneous (i * d) ∧ aeval x f ≠ 0 ∧ ∀ (k : Type) [Field k] [CharZero k] (l : Matrix ι ι k) (y : (Fin m → ι) → k),
    FilteredNilpotentGenerators κ l → l.det ≠ 0 → aeval (arithmeticAction_1 l y) f = exists_bounded_eliminant_of_invariant_family n l ^ i * aeval y f

def absolute_valuation_compatibility_4 : Prop := nonarchimedean_matrix_criterion fun E _ ι _ _ _ _ A g => ∀ (Λ : Type) (κ : ι → Λ) (a : Λ → ℝ) (m d i : ℕ) (n : ι → ℕ)
  (x : (Fin m → ι) → E) (f : MvPolynomial (Fin m → ι) ℚ) [CharZero E], (∀ p, FilteredNilpotentGenerators κ (g p)) →
  (∀ l, matrix_family_valuation_condition A g {j | κ j = l} (a l)) → 0 < d → 0 < i → (∀ I, x I ≠ 0 → ∑ j, n j ^ 2 ≤ d * ∑ s, n (I s)) →
  f.IsHomogeneous (i * d) → aeval (lead d n x) f ≠ 0 → (∀ (k : Type) [Field k] [CharZero k] (l : Matrix ι ι k) y, FilteredNilpotentGenerators κ l →
    FilteredNilpotentGenerators n l → l.det ≠ 0 → aeval (arithmeticAction_1 l y) f = exists_bounded_eliminant_of_invariant_family n l ^ i * aeval y f) → d * base_change_of_transcendence_basis A g x ≤ ∑ j, n j * a (κ j)

def abs_value_valuation_compatibility : Prop := nonarchimedean_matrix_criterion fun E _ ι _ _ _ _ A g => ∀ (Λ : Type) (κ : ι → Λ) (a : Λ → ℝ) (m : ℕ) (l : Fin m → Λ)
  (x : (Fin m → ι) → E), (∀ p, FilteredNilpotentGenerators κ (g p)) → (∀ l, matrix_family_valuation_condition A g {j | κ j = l} (a l)) → x ≠ 0 →
    (∀ I, x I ≠ 0 → κ ∘ I = l) → base_change_of_transcendence_basis A g x ≤ ∑ s, a (l s)

def MatrixSplittingConditions : Prop := nonarchimedean_matrix_criterion fun E L ι _ _ _ _ A g => ∀ F : A.P → Subfield L, (∀ p, (∀ x, A.e p x ∈ F p) ∧
    ∀ i j, g p i j ∈ F p) → ∃ (s r : ℕ) (h : Matrix ι (Fin s ⊕ Fin r) E) (h' : Matrix (Fin s ⊕ Fin r) ι E)
  (k : A.P → Matrix ι (Fin s ⊕ Fin r) L) (k' : A.P → Matrix (Fin s ⊕ Fin r) ι L) (a : A.P → Matrix (Fin s) (Fin s) L)
  (b : A.P → Matrix (Fin s) (Fin r) L) (c : A.P → Matrix (Fin r) (Fin r) L) (ε : ℝ), h * h' = 1 ∧ h' * h = 1 ∧ 0 < ε ∧
    (∀ p, g p * h.map (A.e p) = k p * fromBlocks (a p) (b p) 0 (c p) ∧ k p * k' p = 1 ∧ k' p * k p = 1 ∧
      ∀ i j, A.v p (k p i j) ≤ 1 ∧ A.v p (k' p j i) ≤ 1 ∧ k p i j ∈ F p ∧ k' p j i ∈ F p) ∧
    local_matrix_family_condition A c ∧ matrix_family_valuation_condition A c Set.univ (-ε) ∧ (local_matrix_family_condition A fun p => fromBlocks (a p)⁻¹ᵀ 0 0 (c p)) ∧
    matrix_family_valuation_condition A (fun p => fromBlocks (a p)⁻¹ᵀ 0 0 (c p)) (Set.range .inl) 0 ∧
    matrix_family_valuation_condition A (fun p => fromBlocks (a p)⁻¹ᵀ 0 0 (c p)) (Set.range .inr) (-ε) ∧
    (finrank_adjoin_le_card_of_galois_labels A g (1 : Matrix ι ι E) ≤ 0 → ¬ matrix_family_valuation_condition A g Set.univ 0 → 0 < s ∧ 0 < r)

end ProjectiveVarieties_1.K
