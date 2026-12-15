import P.AffineRelationSystem_M41489
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.P
end ValuedPolynomialAlgebra.P
namespace AlgebraicCoordinates.P
open ValuedPolynomialAlgebra ValuedPolynomialAlgebra.P
variable [lie_coordinate_transform]
open MvPolynomial IntermediateField ValuedFieldExtensions_6 E291425 Matrix ValuedFieldExtensions_3 ArithmeticPolynomials_5 w_arith.V.EffectiveForm_1
open Fintype (card)
noncomputable section
def finite_of_separating_valuations {A : Type} [CommRing A] {M e : ℕ} (c : (Fin (M + 1) → Fin (e + 1)) → A) (x : Fin (M + 1) → A) : A :=
  ∑ μ, c μ * if ∑ l, (μ l : ℕ) = e then ∏ l, x l ^ (μ l : ℕ) else 0
variable {M κ δ k j G : ℕ} {U : ℝ} {D : OrthogonalMatrixSplitting M κ δ} (R : SplittingSizeWitness D k j G U)
def optional_place_transition {A : Type} [CommRing A] {m : ℕ} (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) (o : Option (Fin R.s) × (Fin m → Fin (M + 1))) : A :=
  o.1.elim 1 (v ∘ .inl) ^ ((R.s + 1) * δ ^ ν) * ∏ i, (fun x l => finite_of_separating_valuations (v ∘ .inl ∘ R.f l) x)^[ν] (fun l => v (.inr (i, l))) (o.2 i) ^ w
def reindex_sigma_of_admissible (m : ℕ) : Fin R.q ⊕ Fin m × Fin κ → Fin R.s ⊕ Fin m × Fin (M + 1) := Sum.map R.S fun p => (p.1, R.e p.2.succ)
structure PlaneCurveParametrizationData (m g₁ g : ℕ) where
  L : Type
  [exists_bounded_conjugate_fields : Field L]
  [cl : IsAlgClosed L]
  [exists_galois_equivariant_injection : CharZero L]
  v : Fin R.s ⊕ Fin m × Fin (M + 1) → L
  n : ℕ
  Isr_100 : Fin (n + 1) → Derivation ℚ L L
  S : Fin (n + 1) ≃ Fin R.q ⊕ Fin m × Fin κ
  scalar_tower_polynomial_comparison : SeparatingLiftFamily ℚ Isr_100 (v ∘ reindex_sigma_of_admissible R m ∘ S)
  pro_100 : B.Inv_100 g (v ∘ reindex_sigma_of_admissible R m ∘ S) v
  spec : ∀ z : Fin m → number_field_coordinates M, (∀ i, D.I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (z i) ∧ z i (R.e 0) = 1 ∧ eval (z i) R.Δ ≠ 0) →
    Specialises_1 v (Sum.elim (fun i => (R.b i : base_field)) z.uncurry)
  E : ℕ
  (r w : Fin 2 → ℕ)
  le : E + r 0 + r 1 ≤ g₁
  pos : 0 < r 0
  weight_add_degree_le : ∀ a, w a ≤ (M + 1) * (R.t + δ + 3)
  c : ∀ a, Fin (r a) → (Fin (M + 1) → Fin (E + 1 + a + 1)) → MvPolynomial (Fin R.s) ℚ
  P : ∀ a, Fin (r a) → Fin m → L
  hP : ∀ a l i, P a l i = finite_of_separating_valuations (fun μ => aeval (v ∘ .inl) (c a l μ)) fun l => v (.inr (i, l))
  i₀ : Fin m
  complexity_select_option : Fin (r 1) → Fin (M + 1) × Fin (r 0)
  aeval_factorization : ∀ l, P 1 l i₀ = v (.inr (i₀, (complexity_select_option l).1)) * P 0 (complexity_select_option l).2 i₀
  d : Fin (M + 1) × Fin (r 0) → Option (Fin (r 1)) → MvPolynomial (Fin R.s) ℚ
  hd : ∀ u, aeval (v ∘ .inl) (d u none) ≠ 0 ∧ aeval (v ∘ .inl) (d u none) * (v (.inr (i₀, u.1)) * P 0 u.2 i₀) =
    ∑ l, aeval (v ∘ .inl) (d u (some l)) * P 1 l i₀
  em : ∀ a, Fin (r a) → Fin m
  ind : ∀ a, (of fun i l => P a l (em a i)).det ≠ 0
  C : ∀ a, (Fin m → Fin (r a)) → (Fin m → Fin (r a)) → MvPolynomial (Fin R.s) ℚ
  det : ∀ a, (of fun J J' => aeval (v ∘ .inl) (C a J J')).det ≠ 0
  p : Option (Σ a, Fin m → Fin (r a)) → MvPolynomial (Fin R.s ⊕ Fin m × Fin (M + 1)) ℚ
  ne : ∀ o, aeval v (p o) ≠ 0
  prop : ∀ a J J', aeval v (p (some ⟨a, J⟩)) * ∑ T, aeval (v ∘ .inl) (C a J' T) * ∏ i, P a (T i) i =
    aeval v (p (some ⟨a, J'⟩)) * ∑ T, aeval (v ∘ .inl) (C a J T) * ∏ i, P a (T i) i
  deg : (∀ a l μ, (c a l μ).totalDegree ≤ g) ∧ (∀ u o, (d u o).totalDegree ≤ g) ∧ (∀ a J J', (C a J J').totalDegree ≤ g) ∧
    ∀ o, (p o).totalDegree ≤ g
  reg : ∀ a J, EquivariantDomainMap Isr_100 (aeval v (p (some ⟨a, J⟩)) / aeval v (p none)) (δ ^ m) (sup_coordinate_valuation · (optional_place_transition R (w a) m v))
attribute [instance] PlaneCurveParametrizationData.exists_bounded_conjugate_fields PlaneCurveParametrizationData.cl PlaneCurveParametrizationData.exists_galois_equivariant_injection
def g_of_lefschetz_and_symmetric_operators (e l : ℕ) (x : Fin l → number_field_coordinates M) : Prop := ∃ (c : Fin l → base_field) (z : Fin l → Fin (M + 1) → matrix_index_space), (∀ i, c i ≠ 0 ∧
  (x i = c i • fun l => (z i l : base_field)) ∧ (fun l => (z i l : base_field)) ∈ D.P e ∧ z i (R.e 0) = 1 ∧ eval (fun l => (z i l : base_field)) R.Δ ≠ 0) ∧
    ¬ Exceptional_1 e (Sum.elim R.b z.uncurry ∘ reindex_sigma_of_admissible R l)
def representation_family_condition (P : ∀ {M κ δ k j G : ℕ} {U : ℝ} {D : OrthogonalMatrixSplitting M κ δ}, SplittingSizeWitness D k j G U → Prop) : Prop :=
  ∀ M κ δ k j G U (D : OrthogonalMatrixSplitting M κ δ) (R : SplittingSizeWitness D k j G U), M + δ ≤ k → k ≤ j → P R
def witt_lift_compatible (g : ℕ) : Prop := ∃ (A : SplitLieQuotient R.I) (w : Fin 2 → ℕ), A.e + A.r 0 + A.r 1 ≤ g ∧ (∀ a, w a ≤ (M + 1) * (R.t + δ + 3)) ∧
  (∀ a l α, ∃ p : MvPolynomial (Fin R.s) ℚ, p.totalDegree ≤ g ∧ (A.P a l).coeff α = aeval R.β p) ∧ (∀ l, ∃ i l', A.P 1 l = X i * A.P 0 l') ∧
  ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) R.Ω, C.det ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra R.Ω L]
    [CharZero L] n Isr_100 (y : Fin (n + 1) → L) (x : Fin m → Fin (M + 1) → L), SeparatingLiftFamily ℚ Isr_100 y → compatible_level_coordinates R.I κ x →
    (∀ i, y i ∈ adjoin R.Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin R.Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      EquivariantDomainMap Isr_100 (η * (C.map (algebraMap R.Ω L) *ᵥ exists_ring_model_of_product_independence (A.P a) x) J) (δ ^ ν) (sup_coordinate_valuation · (optional_place_transition R (w a) ν (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry)))
def even_theta_number_field_witnesses : Prop := representation_family_condition fun {_ _ _ _ j _ _ _} R => witt_lift_compatible R (T 50 j)
def product_locus_dimension_bound_1 : Prop := representation_family_condition fun {_ _ _ _ j _ _ _} R => ∀ m, T 50 j ≤ m → witt_lift_compatible R (T 50 j) → Nonempty (PlaneCurveParametrizationData R m (T 50 j) (T (9 * m + 120) m))
def polynomial_pair_relation : Prop := representation_family_condition fun {M _ _ k _ G _ D} R => ∀ e ≤ G, g_of_lefschetz_and_symmetric_operators R e 0 Fin.elim0 ∧ ∀ l x, g_of_lefschetz_and_symmetric_operators R e l x →
  ∃ H, D.uniform_polynomial_criterion (T 14 (e + k + (l + 1) * M)) H ∧ ∀ z ∈ D.P e, eval z H ≠ 0 → g_of_lefschetz_and_symmetric_operators R e (l + 1) (Fin.snoc x z)
def even_theta_valuation_condition_1 : Prop := ∀ (L κ B₀ A₁ A₂ ι 𝒜 τ : Type) (ρ : 𝒜 → Type) [Field L] [IsAlgClosed L] [CharZero L] [Fintype κ] [Fintype B₀] [Fintype A₁]
  [Fintype A₂] [Finite ι] [Fintype 𝒜] [Fintype τ] [∀ a, Fintype (ρ a)] (n g e : ℕ) D (w : B₀ ⊕ κ → L) (S : Fin (n + 1) → B₀ ⊕ κ)
  (π₁ : A₁ → MvPolynomial B₀ ℚ) (π₂ : A₂ → MvPolynomial (B₀ ⊕ κ) ℚ) (F : Option ι → MvPolynomial ((B₀ ⊕ κ) ⊕ A₁ ⊕ A₂) ℤ)
  (p : ∀ a, ρ a → A₂) (q : A₂) (s : 𝒜 → τ → MvPolynomial (B₀ ⊕ κ) ℤ) (b : B₀ → matrix_index_space), Module.finrank ℚ matrix_index_space + AlgebraicCoordinates_1.number_field_real_constant_1 matrix_index_space ≤ lie_coordinate_transform.ω → SeparatingLiftFamily ℚ D (w ∘ S) → B.Inv_100 g (w ∘ S) w →
  card A₁ + card A₂ + e + ∑ a, (card (ρ a) + card τ) ≤ g → 0 < e → (∀ a, (π₁ a).totalDegree ≤ g) → (∀ a, (π₂ a).totalDegree ≤ g) →
  (∀ a, Bounded_1 g (F a)) → (∀ a i, Bounded_1 g (s a i)) →
  (∀ a, aeval (Sum.elim w (Sum.elim (fun a => aeval (w ∘ .inl) (π₁ a)) fun a => aeval w (π₂ a))) (F a) = 0 ↔ a ≠ none) → aeval w (π₂ q) ≠ 0 →
  (∀ a i, EquivariantDomainMap D (aeval w (π₂ (p a i)) / aeval w (π₂ q)) e (sup_coordinate_valuation · fun k => aeval w (s a k))) →
  ∃ (c : A₁ → base_field) (φ : (κ → matrix_index_space) → A₂ → base_field), ∀ (x : κ → matrix_index_space) (u : (B₀ ⊕ κ) ⊕ A₁ ⊕ A₂ → base_field),
    u = Sum.elim (fun l => ((Sum.elim b x l : matrix_index_space) : base_field)) (Sum.elim c (φ x)) → Specialises_1 w (u ∘ .inl) → (∀ a, aeval u (F (some a)) = 0) ∧
      ∀ H : ℝ, 1 ≤ H → ¬ Exceptional_1 (W (T 9 g)) (Sum.elim b x ∘ S) → (∀ l, affineHeight_1 ![1, u (.inl l)] ≤ H) → aeval u (F none) ≠ 0 ∧ ∀ a,
        (∀ O : ValuationSubring matrix_index_space, (∀ l, b l ∈ O) → ∃ ξ : MvPolynomial (B₀ ⊕ κ) ℤ,
          sup_coordinate_valuation O (fun k => aeval (Sum.elim b x) (s a k)) = O.valuation (aeval (Sum.elim b x) ξ) ^ e) →
        e * affineHeight_1 (φ x ∘ p a) ≤ affineHeight_1 (fun k => aeval (u ∘ .inl) (s a k)) + e * ((card B₀ + 1) * H + (W (T 9 g) : ℕ) * lie_coordinate_transform.ω)
def chordal_properties_of_symplectic_action : Prop := even_theta_number_field_witnesses → product_locus_dimension_bound_1 → polynomial_pair_relation → even_theta_valuation_condition_1 → finite_place_chordal_distance_properties

end
end AlgebraicCoordinates.P
