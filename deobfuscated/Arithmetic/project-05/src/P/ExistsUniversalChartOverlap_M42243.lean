import P.FinsumOverFiberEqBaseAddIte_M06603

noncomputable section
namespace w_arith.witt_homogeneous_certificate.polynomial_relation_condition_1
open NumberField Height MvPolynomial Module NumberFieldPolynomials_2

def indexed_coefficients {ι τ F : Type} [Field F] (ρ : ι → MvPolynomial τ F) : (Σ i, (ρ i).support) → F :=
  fun p => (ρ p.1).coeff p.2

def exists_universal_chart_overlap {ι τ F : Type} [Field F] (ρ : ι → MvPolynomial τ F) (i : ι) :
    MvPolynomial ((Σ i, (ρ i).support) ⊕ τ) ℤ :=
  ∑ α : (ρ i).support, X (.inl ⟨i, α⟩) * monomial (Finsupp.mapDomain Sum.inr α.1) 1

def polynomial_height_condition_17 : Prop := ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] (ρ : ι → MvPolynomial τ F),
  Fintype.card ι ≤ n + 3 → Fintype.card τ ≤ n + 3 → (∀ i, ∃ δ ≤ n + 3, (ρ i).IsHomogeneous δ) →
    Fintype.card ((Σ i, (ρ i).support) ⊕ τ) ≤ unary_polynomial_degree_bound_1 n ∧ ∀ i, projective_point_field_condition Sum.isLeft (unary_polynomial_degree_bound_1 n) (exists_universal_chart_overlap ρ i)

def number_field_polynomial_hypothesis_17 : Prop := ∀ (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] (ρ : ι → MvPolynomial τ F) (z : τ → F)
  (w : (Σ i, (ρ i).support) ⊕ τ → F) (i : ι),
  aeval (Sum.elim (indexed_coefficients ρ) z) (exists_universal_chart_overlap ρ i) = eval z (ρ i) ∧
    ((∀ k, w (.inl k) = 0) → ∑ l, w l * aeval (Sum.elim (indexed_coefficients ρ) z) (pderiv l (exists_universal_chart_overlap ρ i)) =
      ∑ l, w (.inr l) * eval z (pderiv l (ρ i)))

def sum_elim_height_identities : Prop := ∀ (κ τ F : Type) [Fintype κ] [Fintype τ] [Field F] [NumberField F] (c : κ → F) (z : τ → F)
  (Λ : Set τ), fib_104 Sum.isLeft (Sum.elim c z) true = logHeight c ∧
    fib_104 Sum.isLeft (Sum.elim c z) false = logHeight z ∧
    affine_ratio_height Sum.isLeft (Sum.inr '' Λ) (Sum.elim c z) = affine_ratio_height (fun _ => ()) Λ z

def polynomial_degree_condition_50 : Prop := ∀ (κ τ F : Type) [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ] [Field F]
  [NumberField F] (c : κ → F) (z : τ → F) (D : Finset (κ ⊕ τ)) (q : ℕ), (Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) →
    ∑ s : {s // s ∉ D}, fib_104 Sum.isLeft (Sum.elim c z) (Sum.isLeft s.1) ≤
      Fintype.card κ * logHeight c + (q + 1) * logHeight z

def number_field_form_condition_3 : Prop := sum_elim_height_identities → polynomial_degree_condition_50

def has_algebraic_point : Prop := (∀ e U j, U ≤ local_coordinate_height e U j) ∧ (∀ e U j j', j ≤ j' → local_coordinate_height e U j ≤ local_coordinate_height e U j') ∧
  (∀ a b, a ≤ b → fiber_polynomial_size_bound a ≤ fiber_polynomial_size_bound b) ∧
  (∀ e (B : ℕ → ℕ → ℕ) n d j, j ≤ unary_polynomial_degree_bound_1 n → B (local_coordinate_height e (unary_polynomial_degree_bound_1 n) j) d ≤ lift e B n d) ∧
  ∀ n, n + 3 ≤ unary_polynomial_degree_bound_1 n

def exists_stable_rank : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] (β : τ → Bool) (x : τ → F) (e : ℕ → ℕ)
  (U : ℕ), ∃ (j : ℕ) (S : RationalShadowApproximation β x (local_coordinate_height e U j)), S.D.card = j ∧
    ∀ S' : RationalShadowApproximation β x (local_coordinate_height e U (j + 1)), S'.D.card ≠ j + 1

def polynomial_evaluation_condition_45 : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] [CharZero F] (β : τ → Bool)
  (x : τ → F) (N E : ℕ) (S : RationalShadowApproximation β x N) (v : τ → τ → F) (H : MvPolynomial τ ℤ), S.Dual v → H ≠ 0 → projective_point_field_condition β E H →
    (∀ l ∈ H.vars, l ∉ S.D) → aeval x H = 0 → ∃ s, s ∉ S.D ∧ ∃ S' : RationalShadowApproximation β x (N + (E + 1) ^ (E + 1)), S'.D = insert s S.D

def polynomial_evaluation_of_dual_extension : Prop := dual_extension_by_pderiv → uniform_evaluation_hypothesis → polynomial_evaluation_condition_45

def uniform_polynomial_condition_1 : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] [CharZero F] (β : τ → Bool)
  (x : τ → F) (e : ℕ → ℕ) (U j : ℕ) (S : RationalShadowApproximation β x (local_coordinate_height e U j)) (v : τ → τ → F) (ι : Type)
  (ρ : ι → MvPolynomial τ ℤ), S.Dual v → S.D.card = j → (∀ S' : RationalShadowApproximation β x (local_coordinate_height e U (j + 1)), S'.D.card ≠ j + 1) →
    (∀ i, projective_point_field_condition β U (ρ i)) → (∀ i, aeval x (ρ i) = 0) →
    (∀ s ∉ S.D, β s = false → ∀ i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) ∧
      ¬ ∃ H : MvPolynomial τ ℤ, H ≠ 0 ∧ projective_point_field_condition β (e (local_coordinate_height e U j)) H ∧ (∀ l ∈ H.vars, l ∉ S.D) ∧ aeval x H = 0

def number_field_polynomial_evaluation_1 : Prop := dual_extension_by_pderiv → polynomial_evaluation_condition_45 → uniform_polynomial_condition_1

def number_field_polynomial_solution : Prop := number_field_arithmetic_condition_7 → coordinate_reconstruction_2 → number_field_polynomial_bound_4 → mixed_polynomial_evaluation → ideal_sheaf_locus_condition → polynomial_height_condition_17 →
  number_field_polynomial_hypothesis_17 → sum_elim_height_identities → polynomial_degree_condition_50 → has_algebraic_point → exists_stable_rank → uniform_polynomial_condition_1 →
  ∀ evaluation_at_injective_places 𝒟 e B C, uniform_place_evaluation_bound evaluation_at_injective_places 𝒟 e B C → injective_place_evaluation_bound evaluation_at_injective_places 𝒟 e B C

end w_arith.witt_homogeneous_certificate.polynomial_relation_condition_1
