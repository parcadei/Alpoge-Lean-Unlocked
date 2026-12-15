import P.BoundedSpecialization_M55930
import P.ExistsUniformEventualBound_M21668
import P.DistLeOfRareResidueError_M12091
import P.InvariantSiegelFamily_M05671
import P.PadicComplexValuation_M96989
set_option autoImplicit false

namespace ValuedPolynomialAlgebra
open MvPolynomial IntermediateField ValuedFieldExtensions_6 E291425 Matrix ValuedFieldExtensions_3 ArithmeticPolynomials_5 w_arith.V.EffectiveForm_1 NumberField
open Fintype (card)
open Module (finrank)
noncomputable section
def W (g : ℕ) : ℕ := exists_ring_maps_with_nilpotent_images (T 9 g) 1

section
variable (k : Type) {L τ κ : Type} [Field k] [Field L] [Algebra k L] (g : ℕ)
def AnalyticDomainData (y : τ → L) (a : L) : Prop := ∃ P : MvPolynomial (Option τ) k, P ≠ 0 ∧ P.totalDegree ≤ g ∧ aeval (fun o => o.elim a y) P = 0
def valuation_family_scalar_condition (w : κ → L) (a : L) : Prop := ∃ p q : MvPolynomial κ k, p.totalDegree ≤ g ∧ q.totalDegree ≤ g ∧ aeval w q ≠ 0 ∧
  aeval w q * a = aeval w p
def valuation_tuple_relation [Fintype τ] [Fintype κ] (y : τ → L) (w : κ → L) : Prop := AlgebraicIndependent k y ∧ card τ + card κ ≤ g ∧ ∀ l, AnalyticDomainData k g y (w l)
end
def uniform_local_cover_condition (P : ∀ (k L τ κ : Type) [Field k] [Field L] [Algebra k L] [Fintype κ], ℕ → (τ → L) → (κ → L) → Prop) : Prop :=
  ∀ (k L τ κ : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype τ] [Fintype κ] g y w, valuation_tuple_relation k g y w → P k L τ κ g y w
def alg_of_size_of_invariant_siegel_quot : Prop := uniform_local_cover_condition fun k L _ κ _ _ _ _ g y w => (∀ (P : Polynomial (MvPolynomial κ k)) (a : L), P.natDegree ≤ g →
  (∀ i, (P.coeff i).totalDegree ≤ g) → P.map (aeval w).toRingHom ≠ 0 → P.eval₂ (aeval w).toRingHom a = 0 → AnalyticDomainData k (T 8 g) y a) ∧
  (¬ AlgebraicIndependent k w → ∃ P : MvPolynomial κ k, P ≠ 0 ∧ P.totalDegree ≤ T 8 g ∧ aeval w P = 0)
def polynomial_degree_condition_11 : Prop := uniform_local_cover_condition fun k _ _ κ _ _ _ _ g _ w => ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (z : κ → Ω),
  (∀ P ∈ eval_eq_zero_of_mapped_theta_vanishing k w, P.totalDegree ≤ T 20 g → aeval z P = 0) → eval_eq_zero_of_mapped_theta_vanishing k w ≤ eval_eq_zero_of_mapped_theta_vanishing k z
def bounded_relation_of_valuation_cover : Prop := uniform_local_cover_condition fun k L _ κ _ _ _ _ g _ w => ∀ S : Finset κ, (∀ O : ValuationSubring L, Over k O → (∀ l, w l ∈ O) →
  ∃ l ∈ S, O.valuation (w l) = 1) → ∃ Q : κ → MvPolynomial κ k, (∀ l, (Q l).totalDegree ≤ T 30 g) ∧ ∑ l ∈ S, w l * aeval w (Q l) = 1
def number_field_valuation_condition_138 : Prop := uniform_local_cover_condition fun k L _ _ _ _ _ _ g y w => Set.range y ⊆ Set.range w → ∀ a : L, a ∈ adjoin k (Set.range w) → AnalyticDomainData k g y a →
  valuation_family_scalar_condition k (T 20 g) w a
def number_field_valuation_hypothesis_11 : Prop := ∀ (Ω L τ ι ι' : Type) [Field Ω] [CharZero Ω] [Field L] [IsAlgClosed L] [Algebra Ω L] [Finite τ] [Fintype ι] (y : τ → L)
  (v : ι' → ι → L), IsTranscendenceBasis Ω y → ∃ (r : ℕ) (σ : Fin r → L ≃ₐ[Ω] L) (α : Fin r → ι') (c : Fin r ↪ ι),
    (∀ j t, ∃ n : ℤ, n.natAbs ≤ card ι ∧ σ j (y t) = y t + n) ∧ (of fun j j' => σ j (v (α j) (c j'))).det ≠ 0 ∧
    ∀ i ∉ Set.range c, ∃ u : ι → Ω, u i = 1 ∧ (∀ i' ∉ Set.range c, i' ≠ i → u i' = 0) ∧ ∀ a, ∑ l, u l • v a l = 0
def field_integral_degree_bound_condition : Prop := ∀ (k Ω L β τ τ' ι ι' V : Type) [Field k] [CharZero k] [Field Ω] [Field L] [Algebra k Ω] [Algebra Ω L] [Algebra k L]
  [IsScalarTower k Ω L] [Fintype β] [Fintype τ] [Fintype τ'] [Fintype ι] [AddCommGroup V] [Module Ω V] (g : ℕ) (b : β → Ω) (S : τ → β)
  (y : τ' → L) (v : ι' → ι → L) (φ : (ι → Ω) →ₗ[Ω] V), adjoin k (Set.range b) = ⊤ → valuation_tuple_relation k g (b ∘ S) b →
  (∀ a, valuation_tuple_relation k g (Sum.elim (algebraMap Ω L ∘ b ∘ S) y) (v a)) → (∃ u, φ u ≠ 0 ∧ ∀ a, ∑ l, u l • v a l = 0) →
    ∃ u, φ u ≠ 0 ∧ (∀ a, ∑ l, u l • v a l = 0) ∧ ∀ l, ∃ p : MvPolynomial β k, p.totalDegree ≤ T 50 g ∧ u l = aeval b p

def IndicatorDecomposition (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ} (g : ℕ) (y z : Fin n → L) : Prop :=
  ∀ j, z j ≠ 0 ∧ AnalyticDomainData k g (fun i : Set.Iio j => y i) (y j - z j)
abbrev DifferentialGeneratingSystem (k : Type) [Field k] (n : ℕ) := Fin n → MvPolynomial (Fin n) k
def valuation_cover_condition_1 : Prop := tagged_matrix_family_condition fun k L _ _ _ n D y => ∀ g z, IndicatorDecomposition k g y z → ∃ U : Finset (DifferentialGeneratingSystem k (n + 1)), U.card ≤ g ^ (n + 1) ∧
  (∀ u ∈ U, eval_coordinate_pair D (fun i => aeval y (u i)) ≠ 0 ∧ ∀ i, (u i).totalDegree ≤ g) ∧ ∀ O : ValuationSubring L, Over k O →
    ∃ u ∈ U, 1 ≤ O.valuation (∏ j, z j) * O.valuation (eval_coordinate_pair D fun i => aeval y (u i))
def signed_level_compact_cover_criterion : Prop := tagged_matrix_family_condition fun k L _ _ _ n D y => ∀ (g : ℕ) (A : Finset L), valuation_tuple_relation k g y (fun a : A => a.1) → ∃ U : Finset (DifferentialGeneratingSystem k (n + 1)),
  U.card ≤ T (50 * g) g ∧ (∀ u ∈ U, eval_coordinate_pair D (fun i => aeval y (u i)) ≠ 0 ∧ ∀ i, (u i).totalDegree ≤ T (50 * g) g) ∧
  ∀ O : ValuationSubring L, Over k O → (∃ a ∈ A, a ≠ 0 ∧ O.valuation a ≠ 1) → ∃ u ∈ U, ∀ γ ∈ A, ∀ (e l : ℕ) (s : Fin l → L), 0 < e →
    (∀ i, s i ∈ A) → EquivariantDomainMap D γ e (sup_coordinate_valuation · s) → O.valuation γ ^ e < O.valuation (eval_coordinate_pair D fun i => aeval y (u i)) ^ e * sup_coordinate_valuation O s
def independent_multiples_small_span_bound : Prop := tagged_matrix_family_condition fun k L _ _ _ _ D y => ∀ (κ : Type) [Fintype κ] (g l : ℕ) (w : κ → L) (s : Fin l → L), valuation_tuple_relation k g y w → valuation_tuple_relation k g y s →
  Set.range y ⊆ Set.range w → ∃ q : MvPolynomial κ k, q.totalDegree ≤ T 30 g ∧ aeval w q ≠ 0 ∧ ∀ γ ∈ adjoin k (Set.range w), ∀ e, 0 < e →
    EquivariantDomainMap D γ e (sup_coordinate_valuation · s) → ∃ p : MvPolynomial κ k, p.totalDegree ≤ T 30 g ∧ aeval w q * γ = aeval w p

def RelativelyClosedPullbackField {E Λ : Type} [Field E] [NumberField E] (g : ℕ) (lam : Λ → E) : Prop := finrank ℚ E ≤ g ∧ AlgebraicCoordinates_1.number_field_real_constant_1 E ≤ g ∧ ∃ N : ℕ, 0 < N ∧ N ≤ g ∧
  ∀ l, IsIntegral ℤ (N * lam l) ∧ ∀ v : InfinitePlace E, v (lam l) ≤ N
def valuative_field_condition_2 : Prop := ∀ (L τ κ Λ ι : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] [Fintype Λ] [Finite ι] (g : ℕ) (w : κ → L) (S : τ → κ)
  (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ), B.Inv_100 g (w ∘ S) w → card Λ ≤ g → (∀ a, Bounded_1 g (F a)) →
  (∀ a, aeval (Sum.elim w fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none) → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E),
    RelativelyClosedPullbackField (T 60 g) mu ∧ ∀ (Ω : Type) [Field Ω] (j : E →+* Ω) (x : κ → Ω), Specialises_1 w x →
      (∀ a, aeval (Sum.elim x (j ∘ mu)) (F (some a)) = 0) ∧ (aeval (Sum.elim x (j ∘ mu)) (F none) = 0 → Exceptional_1 (T 60 g) (x ∘ S))
def log_sum_bound_for_affine_relations : Prop := ∀ (E Λ B : Type) [Field E] [NumberField E] [Fintype Λ] [Fintype B] (n g : ℕ) (mu : Λ → E) (y : Fin n → E)
  (u : B → Fin n → MvPolynomial (Fin n ⊕ Λ) ℤ) (H : ℝ), n + card Λ + card B ≤ g → RelativelyClosedPullbackField g mu → (∀ β i, Bounded_1 g (u β i)) → 0 ≤ H →
  (∀ i, AlgebraicCoordinates_1.lie_hom_of_commutator ![1, y i] ≤ H) → ¬ Exceptional_1 (T 20 g) y → ∀ (v : B → Fin n → E) (j : B → E), (∀ β i, v β i = aeval (Sum.elim y mu) (u β i)) →
  (∀ β, j β ≠ 0 ∧ j β = (of fun a i => aeval (Sum.elim y mu) (pderiv (.inl a) (u β i)) / v β i).det) →
    ∀ α β, pointwise_sum_mem (fun p => Real.log (isi_100 p)) j v α β ≤ finrank ℚ E * (H + (T 30 g : ℕ))
def coordinate_height_bound_of_place_estimates : Prop := ∀ (E ι ι' ι'' B κ : Type) [Field E] [NumberField E] [Fintype ι] [Fintype ι'] [Fintype ι''] [Finite B] [Finite κ]
  (γ : ι → E) (s : ι' → E) (b : ι'' → E) (j : B → E) (v : B → κ → E) (e N : ℕ) (C : ℝ), 0 < e → 0 < N → s ≠ 0 → (∀ β, j β ≠ 0 ∧ ∀ i, v β i ≠ 0) →
  (∀ (p : InfinitePlace E) i, ∃ β k, p (γ i) ^ e ≤ N * (p (j β) ^ e * p (s k))) →
  (∀ (p : FinitePlace E) i, ∃ β k, p N * p (γ i) ^ e ≤ p (j β) ^ e * p (s k) ∧
    (p N = 1 → (∀ l, p (v β l) = 1) ∨ p (γ i) ^ e < p (j β) ^ e * p (s k))) →
  (∀ p : FinitePlace E, (∀ l, p (b l) ≤ 1) → ∃ ξ, ⨆ k, p (s k) = p ξ ^ e) → (∀ α β, pointwise_sum_mem (fun p => Real.log (isi_100 p)) j v α β ≤ finrank ℚ E * C) →
    e * AlgebraicCoordinates_1.lie_hom_of_commutator γ ≤ AlgebraicCoordinates_1.lie_hom_of_commutator s + e * (∑ l, AlgebraicCoordinates_1.lie_hom_of_commutator ![1, b l] + max C 0 + 3 * N)
def weighted_degree_sequence_condition : Prop := ∀ (L κ Λ ι 𝒜 : Type) [Field L] [IsAlgClosed L] [CharZero L] [Fintype κ] [Fintype Λ] [Finite ι] [Fintype 𝒜] (n g e : ℕ) D
  (w : κ → L) (S : Fin (n + 1) → κ) (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ) (r l : 𝒜 → ℕ)
  (p : ∀ a, Fin (r a) → MvPolynomial (κ ⊕ Λ) ℤ) (q : MvPolynomial (κ ⊕ Λ) ℤ) (s : ∀ a, Fin (l a) → MvPolynomial κ ℤ),
  SeparatingLiftFamily ℚ D (w ∘ S) → B.Inv_100 g (w ∘ S) w → card Λ + e + ∑ a, (r a + l a) ≤ g → 0 < e → (∀ a, Bounded_1 g (F a)) → Bounded_1 g q →
  (∀ a, (∀ i, Bounded_1 g (p a i)) ∧ ∀ i, Bounded_1 g (s a i)) → (∀ a, aeval (Sum.elim w fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none) →
  aeval (Sum.elim w fun l => (lam l : L)) q ≠ 0 → (∀ a i, EquivariantDomainMap D (aeval (Sum.elim w fun l => (lam l : L)) (p a i) /
    aeval (Sum.elim w fun l => (lam l : L)) q) e (sup_coordinate_valuation · fun k => aeval w (s a k))) →
  ∃ mu : Λ → base_field, (∀ x : κ → base_field, Specialises_1 w x → ∀ a, aeval (Sum.elim x mu) (F (some a)) = 0) ∧
    ∀ (x : κ → ℚ) (H : ℝ), Specialises_1 w x → ¬ Exceptional_1 (W g) (x ∘ S) → (∀ l, AlgebraicCoordinates_1.lie_hom_of_commutator ![1, x l] ≤ H) →
      aeval (Sum.elim (fun l => (x l : base_field)) mu) (F none) ≠ 0 ∧ ∀ a (β : Finset κ), (∀ O : ValuationSubring ℚ, (∀ l ∈ β, x l ∈ O) →
        ∃ ξ, sup_coordinate_valuation O (fun k => aeval x (s a k)) = O.valuation ξ ^ e) → e * affineHeight_1 (fun i => aeval (Sum.elim (fun l => (x l : base_field)) mu) (p a i)) ≤
          AlgebraicCoordinates_1.lie_hom_of_commutator (fun k => aeval x (s a k)) + e * ((β.card + 1) * H + (W g : ℕ))

abbrev number_field_coordinates (M : ℕ) := Fin (M + 1) → base_field
def EvenHeightInequalities {M : ℕ} (g : number_field_coordinates M → number_field_coordinates M) (δ l : ℕ) (z : number_field_coordinates M) : Prop := ∃ c : ℝ, ∀ n, l * affineHeight_1 (g^[n] z) ≤ δ ^ n + c
namespace EvenHeightInequalities
variable {M M' δ l l' : ℕ} {g : number_field_coordinates M → number_field_coordinates M} {g' : number_field_coordinates M' → number_field_coordinates M'} {z : number_field_coordinates M}
theorem exists_bounded_local_ideal_expansion : EvenHeightInequalities g δ 0 z := ⟨0, fun n => by simp⟩
theorem mono (q : l' ≤ l) : EvenHeightInequalities g δ l z → EvenHeightInequalities g δ l' z := fun ⟨c, a⟩ => ⟨c, fun n =>
  (mul_le_mul_of_nonneg_right (Nat.cast_le.2 q) (affine_height_nonneg_2 _)).trans (a n)⟩
theorem iterated_finite_family_bound (m : ℕ) : EvenHeightInequalities g δ l z → EvenHeightInequalities g^[m] (δ ^ m) l z := fun ⟨c, a⟩ => ⟨c, fun n => by
  rw [← Function.iterate_mul, Nat.cast_pow, ← pow_mul]; exact a _⟩
theorem next (d : 0 < δ) : EvenHeightInequalities g δ (δ * l) z → EvenHeightInequalities g δ l (g z) := fun ⟨c, a⟩ => ⟨c / δ, fun n => by
  have a := a (n + 1)
  rw [Function.iterate_succ_apply, pow_succ, Nat.cast_mul] at a
  rw [← sub_le_iff_le_add', le_div_iff₀ (Nat.cast_pos.2 d)]
  linarith⟩
theorem map {Z : number_field_coordinates M → number_field_coordinates M' → Prop} (st : ∀ v w, Z v w → Z (g v) (g' w)) {C : ℝ} (b : ∀ v w, Z v w → affineHeight_1 w ≤ affineHeight_1 v + C) {w : number_field_coordinates M'}
    (m : Z z w) : EvenHeightInequalities g δ l z → EvenHeightInequalities g' δ l w := fun ⟨c, a⟩ => ⟨c + l * C, fun n => by
  have : Z (g^[n] z) (g'^[n] w) := n.rec m fun n i => by simp only [Function.iterate_succ_apply']; exact st _ _ i
  linarith [mul_le_mul_of_nonneg_left (b _ _ this) l.cast_nonneg, a n]⟩
theorem mem_of_iterate_smul_relation (d : 2 ≤ δ) (h : number_field_coordinates M → ℝ) {C : ℝ} (b : ∀ v, h v ≤ affineHeight_1 v + C) :
    EvenHeightInequalities g δ 1 z → ∃ n, h z ≤ 2 ∨ h z + h (g (g^[n] z)) ≤ δ * h (g^[n] z) + 2 := fun ⟨c, a⟩ =>
  HomogeneousFieldForms.WeightedIrreducibilityBounds.mem_of_iterate_smul_relation d ⟨c + C, fun n => by have := a n; push_cast at this ⊢; linarith [b (g^[n] z)]⟩
end EvenHeightInequalities
structure OrthogonalMatrixSplitting (M κ δ : ℕ) where
  two : 2 ≤ δ
  pos : 0 < κ
  I : Ideal (OrthogonalTripotentDecomposition M base_field)
  prime : I.IsPrime
  hom : Hom I
  dim : Algebra.trdeg base_field (OrthogonalTripotentDecomposition M base_field ⧸ I) = (κ + 1 : ℕ)
  F : Fin (M + 1) → OrthogonalTripotentDecomposition M base_field
  induced_element_map : ∀ j, (F j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  nd : ∀ x : number_field_coordinates M, I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field x → cont_diff_at_complex_linear_apply F x = 0 → x = 0
namespace OrthogonalMatrixSplitting
variable {M κ δ : ℕ} (D : OrthogonalMatrixSplitting M κ δ)
def P (l : ℕ) : Set (number_field_coordinates M) := {x | x ≠ 0 ∧ D.I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field x ∧ (∀ j, ∃ q : ℚ, x j = q) ∧ EvenHeightInequalities (cont_diff_at_complex_linear_apply D.F) δ l x}
theorem dist_le_of_approximates_linear {l l' : ℕ} (h : l' ≤ l) : D.P l ⊆ D.P l' := fun _ a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.mono h⟩
theorem even_height_inequalities_smul {l : ℕ} {x : number_field_coordinates M} {c : base_field} (h : c ≠ 0) : EvenHeightInequalities (cont_diff_at_complex_linear_apply D.F) δ l x → EvenHeightInequalities (cont_diff_at_complex_linear_apply D.F) δ l (c • x) :=
  EvenHeightInequalities.map (Z := fun v w => ∃ c : base_field, c ≠ 0 ∧ w = c • v) (C := 0) (fun v _ ⟨c, a, b⟩ => ⟨c ^ δ, pow_ne_zero _ a, b ▸ CompatibleValuationFamily.homogeneous_family_smul_pow D.induced_element_map c v⟩)
    (fun v _ ⟨c, a, b⟩ => by rw [b, affine_height_smul _ a, add_zero]) ⟨c, h, rfl⟩
def uniform_polynomial_criterion (G : ℕ) (H : OrthogonalTripotentDecomposition M base_field) : Prop := H ∉ D.I ∧ ∃ e ≤ G, H.IsHomogeneous e
def polynomial_ideal_point_set_condition (G : ℕ) (Y : Set (number_field_coordinates M)) : Prop := ∀ H, D.uniform_polynomial_criterion G H → ∃ x ∈ Y, eval x H ≠ 0
structure AffineRelationSystem (k G : ℕ) : Prop where
  le : M + δ ≤ k
  cut : ∀ x : number_field_coordinates M, (∀ P ∈ D.I, P.totalDegree ≤ k → eval x P = 0) → D.I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field x
  trace_span_of_paired_scalars : ∀ x ∈ D.P 0, ∃ c : base_field, c • cont_diff_at_complex_linear_apply D.F x ∈ D.P 0
  dense : D.polynomial_ideal_point_set_condition G (D.P G)
theorem AffineRelationSystem.next {D : OrthogonalMatrixSplitting M κ δ} {k G l : ℕ} (o : D.AffineRelationSystem k G) {x : number_field_coordinates M} (h : x ∈ D.P (δ * l)) : ∃ c : base_field, c • cont_diff_at_complex_linear_apply D.F x ∈ D.P l :=
  (o.trace_span_of_paired_scalars x (D.dist_le_of_approximates_linear (Nat.zero_le _) h)).imp fun _ a => ⟨a.1, a.2.1, a.2.2.1,
    D.even_height_inequalities_smul (left_ne_zero_of_smul a.1) (h.2.2.2.next (two_pos.trans_le D.two))⟩
def InvolutionPreservingRepresentation : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra base_field L] (x : Fin (M + 1) → L) (φ : L →ₐ[base_field] L)
  (V : Submodule base_field L), eval_eq_zero_of_mapped_theta_vanishing base_field x = D.I → adjoin base_field (Set.range x) = ⊤ → φ ∘ x = cont_diff_at_complex_linear_apply D.F x →
  (∀ a ∈ V, ∀ O : ValuationSubring L, Over base_field O → O.valuation a ≤ sup_coordinate_valuation O x) → V.map φ.toLinearMap ≤ V ^ δ →
    V ≤ Submodule.span base_field (Set.range x)
def wit_100 (g : Matrix (Fin (M + 1)) (Fin (M + 1)) base_field) (U : ℝ) : Prop := ∀ x ∈ D.P 1, affineHeight_1 (g *ᵥ x) ≤ U
end OrthogonalMatrixSplitting
def universal_height_condition (P : ∀ {M κ δ : ℕ}, OrthogonalMatrixSplitting M κ δ → ℕ → ℕ → Prop) : Prop := ∀ M κ δ (D : OrthogonalMatrixSplitting M κ δ) k G, D.AffineRelationSystem k G → P D k G
def map_padic_matrix_to_complex (G : ℕ → ℕ) (k : ℕ) : ℕ := T 12 (G (T 40 k))
def valuation_reduction_principle : Prop := ∀ G : ℕ → ℕ, Monotone G → (∀ k, k ≤ G k) → ∀ M δ e n k₀, 2 ≤ δ → M + δ + e ≤ k₀ → T 9 ((map_padic_matrix_to_complex G)^[M + 2] k₀) ≤ n →
  HomogeneousFieldForms.CompatibleValuationFamily.HomogeneousCoordinateMap (M := M) affineHeight_1 δ e n → ∃ (κ δ' k : ℕ) (D : OrthogonalMatrixSplitting M κ δ'), D.AffineRelationSystem k (G k)
def cocharacter_valuation_extension_condition : Prop := universal_height_condition fun {M _ δ} D k _ => ∃ t ≤ T 6 k, ∃ G : Fin (M + 1) → Fin (M + 1) → OrthogonalTripotentDecomposition M base_field, ∀ i,
  X i ^ (t + δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t
def kronecker_local_valuation_condition : Prop := universal_height_condition fun {M _ _} D k _ => ∃ e ≤ T 20 k, ∃ Δ ∉ D.I, Δ.IsHomogeneous e ∧ ∀ (L : Type) [Field L] [Algebra base_field L]
  (x : Fin (M + 1) → L) (a : L), eval_eq_zero_of_mapped_theta_vanishing base_field x = D.I → a ∈ adjoin base_field (Set.range x) →
  (∀ O : ValuationSubring L, Over base_field O → O.valuation a ≤ sup_coordinate_valuation O x) → ∃ A : OrthogonalTripotentDecomposition M base_field, A.IsHomogeneous (e + 1) ∧ aeval x Δ * a = aeval x A
def matrix_descent_1 : Prop := universal_height_condition fun {_ κ δ} _ k G => ∀ G', T 60 (k + G') ≤ G → ∃ (M' : ℕ) (D' : OrthogonalMatrixSplitting M' κ δ), D'.AffineRelationSystem (T 60 k) G' ∧ D'.InvolutionPreservingRepresentation
def bounded_splitting_with_affine_relations : Prop := universal_height_condition fun {M κ δ} D k G => ∀ g (U : ℝ), D.InvolutionPreservingRepresentation → k ≤ G → g.det ≠ 0 → 1 ≤ U → D.wit_100 g U →
  ∃ D' : OrthogonalMatrixSplitting M κ δ, D'.AffineRelationSystem k G ∧ D'.InvolutionPreservingRepresentation ∧ D'.wit_100 1 ((T 4 k : ℕ) * U)
def theta_stabilizer_action_norm_bound : Prop := universal_height_condition fun D k G => (∃ U, D.wit_100 1 U) ∧ ∀ u : ℕ, T 6 (k + u) ≤ G → ¬ D.wit_100 1 u

structure SplittingSizeWitness {M κ δ : ℕ} (D : OrthogonalMatrixSplitting M κ δ) (k j G : ℕ) (U : ℝ) where
  (s t q : ℕ)
  le : s + t ≤ k
  b : Fin s → ℚ
  low : ∀ i, AlgebraicCoordinates_1.lie_hom_of_commutator ![1, b i] ≤ k * U
  S : Fin q ↪ Fin s
  gen : ¬ Exceptional_1 G (b ∘ S)
  Ω : Type
  [exists_bounded_conjugate_fields : Field Ω]
  [exists_galois_equivariant_injection : CharZero Ω]
  β : Fin s → Ω
  top : adjoin ℚ (Set.range β) = ⊤
  reg : ∀ a : Ω, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField ℚ Ω)
  pro_100 : B.Inv_100 j (β ∘ S) β
  I : Ideal (OrthogonalTripotentDecomposition M Ω)
  hom : Hom I
  exists_iterate_stable_prime_subset : ∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime
  dim : Algebra.trdeg Ω (OrthogonalTripotentDecomposition M Ω ⧸ I) = (κ + 1 : ℕ)
  f : Fin (M + 1) → (Fin (M + 1) → Fin (δ + 1)) → Fin s
  c : Fin (M + 1) → Fin (M + 1) → (Fin (M + 1) → Fin (t + 1)) → Fin s
  maps : ∀ P ∈ I, bind₁ (fun i => C.exists_homogeneous_of_bounded_polynomial (β ∘ f i)) P ∈ I
  polynomial_condition_of_trace : ∀ i, X i ^ (t + δ) - ∑ l, C.exists_homogeneous_of_bounded_polynomial (β ∘ c i l) * C.exists_homogeneous_of_bounded_polynomial (β ∘ f l) ∈ I
  sp : ∃ a : base_field, a ≠ 0 ∧ ∀ i, C.exists_homogeneous_of_bounded_polynomial (fun μ => (b (f i μ) : base_field)) - MvPolynomial.C a * D.F i ∈ D.I ∧
    X i ^ (t + δ) - ∑ l, C.exists_homogeneous_of_bounded_polynomial (fun μ => (b (c i l μ) : base_field)) * C.exists_homogeneous_of_bounded_polynomial (fun μ => (b (f l μ) : base_field)) ∈ D.I
  e : Fin (κ + 1) ↪ Fin (M + 1)
  ind : ∀ P : OrthogonalTripotentDecomposition κ base_field, rename e P ∈ D.I → P = 0
  Δ : OrthogonalTripotentDecomposition M base_field
  off : D.uniform_polynomial_criterion k Δ
  homogeneous_system_of_integral_extension : ∀ m, ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharZero L) (_ : Algebra Ω L) (x : Fin m → Fin (M + 1) → L), compatible_level_coordinates I κ x ∧
    (∀ i, x i (e 0) = 1) ∧ IsTranscendenceBasis Ω (fun p : Fin m × Fin κ => x p.1 (e p.2.succ)) ∧
    (∀ i l, Alg_102 j (Sum.elim (algebraMap Ω L ∘ β ∘ S) fun p : Fin κ => x i (e p.succ)) (x i l)) ∧
    ∀ z : Fin m → number_field_coordinates M, (∀ i, D.I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (z i) ∧ z i (e 0) = 1 ∧ eval (z i) Δ ≠ 0) →
      Specialises_1 (Sum.elim (algebraMap Ω L ∘ β) x.uncurry) (Sum.elim (fun i => (b i : base_field)) z.uncurry)
attribute [instance] SplittingSizeWitness.exists_bounded_conjugate_fields SplittingSizeWitness.exists_galois_equivariant_injection
def exists_compatible_level_operators : Prop := universal_height_condition fun D k G => T 40 k ≤ G → ∀ (U : ℝ) (G₀ : ℕ → ℕ), 1 ≤ U → D.wit_100 1 U → Monotone G₀ → (∀ x, T 60 x ≤ G₀ x) →
  ∃ j, T 40 k ≤ j ∧ j ≤ G₀^[T 42 k] k ∧ Nonempty (SplittingSizeWitness D (T 40 k) j (G₀ j) U)
def affine_relation_valuation_condition : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : Inv_100 ℚ Ω) (t : ℕ) (G : Fin (Φ.M + 1) → Fin (Φ.M + 1) → OrthogonalTripotentDecomposition Φ.M Ω),
  (∀ i, X i ^ (t + Φ.δ) - ∑ l, G i l * Φ.F l ∈ Φ.I ∧ ∀ l, (G i l).IsHomogeneous t) → ∃ (A : SplitLieQuotient Φ.I) (w : Fin 2 → ℕ),
  (∀ a, w a ≤ (Φ.M + 1) * (t + Φ.δ + 3)) ∧ ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧
    ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L] [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), SeparatingLiftFamily ℚ D y →
    compatible_level_coordinates Φ.I Φ.κ x → (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      EquivariantDomainMap D (η * (C.map (algebraMap Ω L) *ᵥ exists_ring_model_of_product_independence (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (sup_coordinate_valuation O (algebraMap Ω L ∘ Φ.b)) ^ ((Φ.s + 1) * Φ.δ ^ ν) * ∏ i, sup_coordinate_valuation O ((cont_diff_at_complex_linear_apply Φ.F)^[ν] (x i)) ^ w a
structure CoordinateComplexityBounds {M κ δ : ℕ} (D : OrthogonalMatrixSplitting M κ δ) (j m G : ℕ) (Θ : ℝ) where
  A : SplitLieQuotient D.I
  le : A.e + A.r 0 + A.r 1 ≤ j
  C : ∀ a, Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) base_field
  det : ∀ a, (C a).det ≠ 0
  PairedRepresentationBounds : ∀ l, (Fin l → number_field_coordinates M) → Prop
  nil : PairedRepresentationBounds 0 Fin.elim0
  smul : ∀ l x (c : Fin l → base_field), (∀ i, c i ≠ 0) → PairedRepresentationBounds l x → PairedRepresentationBounds l fun i => c i • x i
  snoc : ∀ l < m, ∀ x, PairedRepresentationBounds l x → ∃ H, D.uniform_polynomial_criterion G H ∧ ∀ z ∈ D.P G, eval z H ≠ 0 → PairedRepresentationBounds (l + 1) (Fin.snoc x z)
  ht : ∀ x, PairedRepresentationBounds m x → ∀ a, affineHeight_1 (C a *ᵥ exists_ring_model_of_product_independence (A.P a) x) ≤ Θ
def finite_place_chordal_distance_properties : Prop := universal_height_condition fun D k G => ∀ (k' j m G₀ : ℕ) (U : ℝ), k ≤ k' → k' ≤ j → T 50 j ≤ m → W (W m) ≤ G₀ → W (W (W m)) ≤ G → 1 ≤ U → D.wit_100 1 U →
  SplittingSizeWitness D k' j G₀ U → Nonempty (CoordinateComplexityBounds D (T 50 j) m (W (W (W m))) ((T 4 k' : ℕ) * U + (W (W m) : ℕ)))
def modular_matrix_condition_4 : Prop := ∀ (r m : ℕ) (C : Matrix (Fin m → Fin r) (Fin m → Fin r) base_field) (w : Fin m → Fin 2 × Fin r → Fin r → base_field)
  (π : Fin m → Equiv.Perm (Fin 2 × Fin r)) (Θ : ℝ), C.det ≠ 0 → (∀ l h, (of fun i => w l (h, i)).det ≠ 0 ∧ (of fun i => w l (π l (h, i))).det ≠ 0) →
  0 ≤ Θ → (∀ i : Fin m → Fin 2 × Fin r, affineHeight_1 (C *ᵥ fun J => ∏ l, w l (i l) (J l)) ≤ Θ) →
  ∑ l, affineHeight_1 ![∏ h : Fin 2, (of fun i => w l (h, i)).det, ∏ h : Fin 2, (of fun i => w l (π l (h, i))).det] ≤ 2 * r * (Θ + m * r)
def ValuationPullbackBounds {M κ δ : ℕ} (D : OrthogonalMatrixSplitting M κ δ) (j : ℕ) (ε : ℝ) : Prop := ∃ (A : SplitLieQuotient D.I) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) base_field)
  (Y : Finset (number_field_coordinates M)), A.e + A.r 0 + A.r 1 ≤ j ∧ Y.card ≤ T 14 j ∧ (∀ a, (B a).det ≠ 0) ∧ D.polynomial_ideal_point_set_condition (T 10 j) Y ∧ ∀ x ∈ Y, D.I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field x ∧
    ∀ a, ∀ z ∈ ({x, cont_diff_at_complex_linear_apply D.F x} : Set (number_field_coordinates M)), affineHeight_1 (B a *ᵥ fun i => eval z (A.P a i)) ≤ ε
def CompatibleRealComplexCoordinates : Prop := universal_height_condition fun D k G => ∀ j m G' (Θ : ℝ), k ≤ j → 0 < m → T 30 (j + m + G') ≤ G → 0 ≤ Θ → CoordinateComplexityBounds D j m G' Θ →
  ValuationPullbackBounds D j ((T 20 j : ℕ) * (Θ / m + 1))
def number_field_polynomial_height_condition_6 : Prop := universal_height_condition fun D k _ => ∀ j (ε : ℝ), k ≤ j → 1 ≤ ε → D.InvolutionPreservingRepresentation → ValuationPullbackBounds D j ε → ∃ g, g.det ≠ 0 ∧ D.wit_100 g ((T 40 j : ℕ) * ε)
def norm_kronecker_eq_mul (k : ℕ) : ℕ := W^[T 110 k] k
def intermediate_field_place_condition_5 : Prop := ∀ M κ δ (D : OrthogonalMatrixSplitting M κ δ) k, ¬ D.AffineRelationSystem k (norm_kronecker_eq_mul k)
def number_field_valuation_hypothesis_15 : Prop := matrix_descent_1 → bounded_splitting_with_affine_relations → theta_stabilizer_action_norm_bound → exists_compatible_level_operators → finite_place_chordal_distance_properties → CompatibleRealComplexCoordinates → number_field_polynomial_height_condition_6 → intermediate_field_place_condition_5
def polynomial_filtration_condition_2 : Prop := valuation_reduction_principle → intermediate_field_place_condition_5 → projective_point_field_condition

end
end ValuedPolynomialAlgebra
