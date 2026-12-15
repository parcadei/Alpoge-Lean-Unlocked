import P.Lang_M85070
import P.NormKroneckerEqMul_M86950
import P.InvariantSiegelFamily_M99437
import P.DegreeHeightCondition_M54094
set_option autoImplicit false

namespace PolynomialHeightEstimates
open MvPolynomial IntermediateField ValuedFieldExtensions_6 E291425 Matrix ValuedFieldExtensions_3 ArithmeticPolynomials_5 w_arith.V.EffectiveForm_1 NumberField ValuedPolynomialAlgebra
open Fintype (card)
open Module (finrank)
noncomputable section
theorem _root_.ValuedPolynomialAlgebra.EvenHeightInequalities.translated_threshold_lie_estimate {M δ : ℕ} {g : number_field_coordinates M → number_field_coordinates M} {z : number_field_coordinates M} (d : 2 ≤ δ) (h : number_field_coordinates M → ℝ) (a : ∃ c : ℝ, ∀ n, h (g^[n] z) ≤ δ ^ n + c) :
    ∃ n, h z ≤ 2 ∨ h z + h (g (g^[n] z)) ≤ δ * h (g^[n] z) + 2 := HomogeneousFieldForms.WeightedIrreducibilityBounds.mem_of_iterate_smul_relation d (a.imp fun c a n => by have := a n; push_cast; linarith)
abbrev modular_matrix_condition_4 : Prop := ValuedPolynomialAlgebra.modular_matrix_condition_4
abbrev signed_level_compact_cover_criterion : Prop := ValuedPolynomialAlgebra.signed_level_compact_cover_criterion
class lie_coordinate_transform where
  K : translated_modular_norm
  ω : ℝ
  one : 1 ≤ ω
abbrev matrix_index_space [π : lie_coordinate_transform] : Type := π.K.F
def scalar_extension_hypothesis : Prop := ∀ (E₀ κ : Type) [Field E₀] [NumberField E₀] (j : E₀ →+* base_field) (K : translated_modular_norm) (x : κ → K.F) (g : ℕ) (H : ℝ), finrank ℚ E₀ ≤ g →
  AlgebraicCoordinates_1.number_field_real_constant_1 E₀ ≤ g → 0 ≤ H → (∀ l, AlgebraicCoordinates_1.lie_hom_of_commutator ![1, x l] ≤ H) → ∃ E : translated_modular_norm, (∀ a, j a ∈ E.F) ∧ (∀ l, (x l : base_field) ∈ E.F) ∧
    finrank ℚ E.F ≤ g * finrank ℚ K.F ∧ AlgebraicCoordinates_1.number_field_real_constant_1 E.F ≤ finrank ℚ E.F * ((T 3 (finrank ℚ K.F) : ℕ) * (H + 1) + g)
def log_sum_bound_for_affine_relations : Prop := ∀ (E Λ B : Type) [Field E] [NumberField E] [Fintype Λ] [Fintype B] (n g : ℕ) (mu : Λ → E) (y : Fin n → E)
  (u : B → Fin n → MvPolynomial (Fin n ⊕ Λ) ℤ) (H Δ : ℝ) (N : ℕ), n + card Λ + card B ≤ g → finrank ℚ E ≤ g →
  AlgebraicCoordinates_1.number_field_real_constant_1 E ≤ finrank ℚ E * Δ → 0 < N → N ≤ g → (∀ l, IsIntegral ℤ (N * mu l) ∧ ∀ v : InfinitePlace E, v (mu l) ≤ N) → (∀ β i, Bounded_1 g (u β i)) → 0 ≤ H →
  (∀ i, AlgebraicCoordinates_1.lie_hom_of_commutator ![1, y i] ≤ H) → ¬ Exceptional_1 (T 20 g) y → ∀ (v : B → Fin n → E) (j : B → E), (∀ β i, v β i = aeval (Sum.elim y mu) (u β i)) →
  (∀ β, j β ≠ 0 ∧ j β = (of fun a i => aeval (Sum.elim y mu) (pderiv (.inl a) (u β i)) / v β i).det) →
    ∀ α β, pointwise_sum_mem (fun p => Real.log (isi_100 p)) j v α β ≤ finrank ℚ E * (H + Δ + (T 30 g : ℕ))
def AbelianHeights_1 : Prop := ∃ e : ℕ → ℕ, (∀ g, e g ≤ T 9 g) ∧ w_arith.V.EffectiveHeightBounds.degree_height_bound_condition e e
def weighted_degree_sequence_condition : Prop := ∀ (L κ Λ ι 𝒜 : Type) [Field L] [IsAlgClosed L] [CharZero L] [Fintype κ] [Fintype Λ] [Finite ι] [Fintype 𝒜] (n g e : ℕ) D
  (w : κ → L) (S : Fin (n + 1) → κ) (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ) (r l : 𝒜 → ℕ)
  (p : ∀ a, Fin (r a) → MvPolynomial (κ ⊕ Λ) ℤ) (q : MvPolynomial (κ ⊕ Λ) ℤ) (s : ∀ a, Fin (l a) → MvPolynomial κ ℤ),
  SeparatingLiftFamily ℚ D (w ∘ S) → B.Inv_100 g (w ∘ S) w → card Λ + e + ∑ a, (r a + l a) ≤ g → 0 < e → (∀ a, Bounded_1 g (F a)) → Bounded_1 g q →
  (∀ a, (∀ i, Bounded_1 g (p a i)) ∧ ∀ i, Bounded_1 g (s a i)) → (∀ a, aeval (Sum.elim w fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none) →
  aeval (Sum.elim w fun l => (lam l : L)) q ≠ 0 → (∀ a i, EquivariantDomainMap D (aeval (Sum.elim w fun l => (lam l : L)) (p a i) /
    aeval (Sum.elim w fun l => (lam l : L)) q) e (sup_coordinate_valuation · fun k => aeval w (s a k))) →
  ∃ mu : Λ → base_field, (∀ x : κ → base_field, Specialises_1 w x → ∀ a, aeval (Sum.elim x mu) (F (some a)) = 0) ∧
    ∀ (K : translated_modular_norm) (x : κ → K.F) (H : ℝ), finrank ℚ K.F ≤ g → 1 ≤ H → Specialises_1 w x → ¬ Exceptional_1 (W g) (x ∘ S) → (∀ l, AlgebraicCoordinates_1.lie_hom_of_commutator ![1, x l] ≤ H) →
      aeval (Sum.elim (fun l => (x l : base_field)) mu) (F none) ≠ 0 ∧ ∀ a (β : Finset κ), (∀ O : ValuationSubring K.F, (∀ l ∈ β, x l ∈ O) →
        ∃ ξ : MvPolynomial κ ℤ, sup_coordinate_valuation O (fun k => aeval x (s a k)) = O.valuation (aeval x ξ) ^ e) → e * affineHeight_1 (fun i => aeval (Sum.elim (fun l => (x l : base_field)) mu) (p a i)) ≤
          AlgebraicCoordinates_1.lie_hom_of_commutator (fun k => aeval x (s a k)) + e * ((β.card + (T 4 (finrank ℚ K.F) : ℕ)) * H + (W g : ℕ))

def affine_relation_valuation_condition : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : S.Inv_100 ℚ Ω) (t : ℕ) (G : Fin (Φ.M + 1) → Fin (Φ.M + 1) → OrthogonalTripotentDecomposition Φ.M Ω),
  (∀ i, X i ^ (t + Φ.δ) - ∑ l, G i l * Φ.F l ∈ Φ.I ∧ ∀ l, (G i l).IsHomogeneous t) → ∃ (A : SplitLieQuotient Φ.I) (w : Fin 2 → ℕ),
  (∀ a, w a ≤ (Φ.M + 1) * (t + Φ.δ + 3)) ∧ ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧
    ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L] [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), SeparatingLiftFamily ℚ D y →
    compatible_level_coordinates Φ.I Φ.κ x → (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      EquivariantDomainMap D (η * (C.map (algebraMap Ω L) *ᵥ exists_ring_model_of_product_independence (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (sup_coordinate_valuation O (algebraMap Ω L ∘ Φ.b)) ^ ((Φ.s + 1) * Φ.δ ^ ν) * ∏ i, sup_coordinate_valuation O ((cont_diff_at_complex_linear_apply Φ.F)^[ν] (x i)) ^ w a
variable [lie_coordinate_transform]
def EvenHeightInequalities {M : ℕ} (g : number_field_coordinates M → number_field_coordinates M) (δ l : ℕ) (z : number_field_coordinates M) : Prop := ∃ c : ℝ, ∀ n, l * affineHeight_1 (g^[n] z) ≤ lie_coordinate_transform.ω * δ ^ n + c
namespace EvenHeightInequalities
variable {M M' δ l l' : ℕ} {g : number_field_coordinates M → number_field_coordinates M} {g' : number_field_coordinates M' → number_field_coordinates M'} {z : number_field_coordinates M}
theorem exists_bounded_local_ideal_expansion : EvenHeightInequalities g δ 0 z := ⟨0, fun n => by simpa using mul_nonneg (zero_le_one.trans lie_coordinate_transform.one) (by positivity)⟩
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
    EvenHeightInequalities g δ 1 z → ∃ n, h z ≤ 2 * lie_coordinate_transform.ω ∨ h z + h (g (g^[n] z)) ≤ δ * h (g^[n] z) + 2 * lie_coordinate_transform.ω := fun ⟨c, a⟩ => by
  have p : 0 < lie_coordinate_transform.ω := one_pos.trans_le lie_coordinate_transform.one
  refine (ValuedPolynomialAlgebra.EvenHeightInequalities.translated_threshold_lie_estimate (g := g) d (fun v => h v / lie_coordinate_transform.ω) ⟨(c + C) / lie_coordinate_transform.ω, fun n => ?_⟩).imp fun n t => t.imp (div_le_iff₀ p).1 fun t => ?_
  · have := a n
    rw [add_div' _ _ _ p.ne']
    exact div_le_div_of_nonneg_right (by push_cast at this; linarith [b (g^[n] z)]) p.le
  rwa [← add_div, ← mul_div_assoc, div_add' _ _ _ p.ne', div_le_div_iff_of_pos_right p] at t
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
def P (l : ℕ) : Set (number_field_coordinates M) := {x | x ≠ 0 ∧ D.I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field x ∧ (∀ j, ∃ q : matrix_index_space, x j = q) ∧ EvenHeightInequalities (cont_diff_at_complex_linear_apply D.F) δ l x}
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
  deg : finrank ℚ matrix_index_space ≤ k
theorem AffineRelationSystem.next {D : OrthogonalMatrixSplitting M κ δ} {k G l : ℕ} (o : D.AffineRelationSystem k G) {x : number_field_coordinates M} (h : x ∈ D.P (δ * l)) : ∃ c : base_field, c • cont_diff_at_complex_linear_apply D.F x ∈ D.P l :=
  (o.trace_span_of_paired_scalars x (D.dist_le_of_approximates_linear (Nat.zero_le _) h)).imp fun _ a => ⟨a.1, a.2.1, a.2.2.1,
    D.even_height_inequalities_smul (left_ne_zero_of_smul a.1) (h.2.2.2.next (two_pos.trans_le D.two))⟩
def InvolutionPreservingRepresentation : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra base_field L] (x : Fin (M + 1) → L) (φ : L →ₐ[base_field] L)
  (V : Submodule base_field L), eval_eq_zero_of_mapped_theta_vanishing base_field x = D.I → adjoin base_field (Set.range x) = ⊤ → φ ∘ x = cont_diff_at_complex_linear_apply D.F x →
  (∀ a ∈ V, ∀ O : ValuationSubring L, Over base_field O → O.valuation a ≤ sup_coordinate_valuation O x) → V.map φ.toLinearMap ≤ V ^ δ →
    V ≤ Submodule.span base_field (Set.range x)
def wit_100 (g : Matrix (Fin (M + 1)) (Fin (M + 1)) base_field) (U : ℝ) : Prop := ∀ x ∈ D.P 1, affineHeight_1 (g *ᵥ x) ≤ U
def Bou_100 (D' : OrthogonalMatrixSplitting M κ δ) : Prop := ∃ (u : Matrix (Fin (M + 1)) (Fin (M + 1)) base_field) (c : base_field), (∀ i j, ∃ q : matrix_index_space, u i j = q) ∧ u.det ≠ 0 ∧ c ≠ 0 ∧
  ∀ x : number_field_coordinates M, (D'.I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (u *ᵥ x) ↔ D.I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field x) ∧ (D.I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field x → cont_diff_at_complex_linear_apply D'.F (u *ᵥ x) = c • u *ᵥ cont_diff_at_complex_linear_apply D.F x)
end OrthogonalMatrixSplitting
def universal_height_condition (P : ∀ {M κ δ : ℕ}, OrthogonalMatrixSplitting M κ δ → ℕ → ℕ → Prop) : Prop := ∀ M κ δ (D : OrthogonalMatrixSplitting M κ δ) k G, D.AffineRelationSystem k G → P D k G
def cocharacter_valuation_extension_condition : Prop := universal_height_condition fun {M _ δ} D k _ => ∃ t ≤ T 6 k, ∃ G : Fin (M + 1) → Fin (M + 1) → OrthogonalTripotentDecomposition M base_field, ∀ i,
  X i ^ (t + δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t
def bounded_splitting_with_affine_relations : Prop := universal_height_condition fun {M κ δ} D k G => ∀ g (U : ℝ), D.InvolutionPreservingRepresentation → k ≤ G → g.det ≠ 0 → 1 ≤ U → D.wit_100 g U →
  ∃ D' : OrthogonalMatrixSplitting M κ δ, D.Bou_100 D' ∧ D'.AffineRelationSystem k G ∧ D'.InvolutionPreservingRepresentation ∧ D'.wit_100 1 ((T 4 k : ℕ) * U)
def theta_stabilizer_action_norm_bound : Prop := universal_height_condition fun D k G => (∃ U, D.wit_100 1 U) ∧ ∀ u : ℕ, T 12 (k + u) ≤ G → ¬ D.wit_100 1 u

structure SplittingSizeWitness {M κ δ : ℕ} (D : OrthogonalMatrixSplitting M κ δ) (k j G : ℕ) (U : ℝ) where
  (s t q : ℕ)
  le : s + t ≤ k
  b : Fin s → matrix_index_space
  low : ∀ i, AlgebraicCoordinates_1.lie_hom_of_commutator ![1, b i] ≤ k * U
  S : Fin q ↪ Fin s
  gen : ¬ Exceptional_1 G (b ∘ S)
  Ω : Type
  [exists_bounded_conjugate_fields : Field Ω]
  [exists_galois_equivariant_injection : CharZero Ω]
  β : Fin s → Ω
  top : adjoin ℚ (Set.range β) = ⊤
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
  SplittingSizeWitness D k' j G₀ U → Nonempty (CoordinateComplexityBounds D (T 50 j) m (W (W (W m))) ((T 7 k' : ℕ) * U + (W (W m) : ℕ)))
def ValuationPullbackBounds {M κ δ : ℕ} (D : OrthogonalMatrixSplitting M κ δ) (j : ℕ) (ε : ℝ) : Prop := ∃ (A : SplitLieQuotient D.I) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) base_field)
  (Y : Finset (number_field_coordinates M)), A.e + A.r 0 + A.r 1 ≤ j ∧ Y.card ≤ T 14 j ∧ (∀ a, (B a).det ≠ 0) ∧ D.polynomial_ideal_point_set_condition (T 10 j) Y ∧ ∀ x ∈ Y, D.I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field x ∧
    ∀ a, ∀ z ∈ ({x, cont_diff_at_complex_linear_apply D.F x} : Set (number_field_coordinates M)), affineHeight_1 (B a *ᵥ fun i => eval z (A.P a i)) ≤ ε
def CompatibleRealComplexCoordinates : Prop := universal_height_condition fun D k G => ∀ j m G' (Θ : ℝ), k ≤ j → 0 < m → T 30 (j + m + G') ≤ G → 0 ≤ Θ → CoordinateComplexityBounds D j m G' Θ →
  ValuationPullbackBounds D j ((T 20 j : ℕ) * (Θ / m + 1))
def number_field_polynomial_height_condition_6 : Prop := universal_height_condition fun D k _ => ∀ j (ε : ℝ), k ≤ j → lie_coordinate_transform.ω ≤ ε → D.InvolutionPreservingRepresentation → ValuationPullbackBounds D j ε → ∃ g, g.det ≠ 0 ∧ D.wit_100 g ((T 40 j : ℕ) * ε)
def stabilizer_lift_compatibility : Prop := ∀ M κ δ (D : OrthogonalMatrixSplitting M κ δ) k, D.AffineRelationSystem k (W (norm_kronecker_eq_mul k)) → D.InvolutionPreservingRepresentation → ∃ D', D.Bou_100 D' ∧ D'.AffineRelationSystem k (W (norm_kronecker_eq_mul k)) ∧ D'.wit_100 1 ((norm_kronecker_eq_mul k : ℕ) * lie_coordinate_transform.ω)
def stabilizer_lift_compatibility_of_local_data : Prop := bounded_splitting_with_affine_relations → theta_stabilizer_action_norm_bound → exists_compatible_level_operators → finite_place_chordal_distance_properties → CompatibleRealComplexCoordinates → number_field_polynomial_height_condition_6 → stabilizer_lift_compatibility
def valuation_restriction_neighborhood_condition : Prop := universal_height_condition fun {M _ δ} D k G => T 40 k ≤ G → ∀ U : ℝ, 1 ≤ U → D.wit_100 1 U → ∀ β ≤ k, ∃ (r : ℕ) (g : Y.dist_le_of_observable_family_close matrix_index_space M δ β r) (a : base_field), a ≠ 0 ∧
  g.size ≤ (T 50 k : ℕ) * U ∧ ∀ x : number_field_coordinates M, (g.power_series_evaluation_condition x ↔ ∀ P ∈ D.I, P.IsHomogeneous β → eval x P = 0) ∧
    (D.I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field x → g.arithmeticAction_1 x = a • cont_diff_at_complex_linear_apply D.F x)
end
def polynomial_filtration_condition_2 : Prop := (∀ [lie_coordinate_transform], stabilizer_lift_compatibility ∧ theta_stabilizer_action_norm_bound ∧ valuation_restriction_neighborhood_condition) → valuation_coefficient_bound
def bounded_word_polynomial_nonvanishing : Prop := ∀ N δ e, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ValuedPolynomial_5.ProjectiveEndomorphismData K N δ) (x : Fin (N + 1) → K),
  (∀ (G : MvPolynomial (Fin (N + 1)) K) e, G ≠ 0 → G.IsHomogeneous e → ∃ n, eval (f.arithmeticAction_1^[n] x) G ≠ 0) →
  ∀ H : MvPolynomial (Fin (N + 1)) K, H ≠ 0 → H.IsHomogeneous e → ∃ n ≤ W (N + δ + e), eval (f.arithmeticAction_1^[n] x) H ≠ 0
def lang_of_even_theta_and_invariance : Prop := valuation_coefficient_bound → bounded_word_polynomial_nonvanishing → Lang_1

end PolynomialHeightEstimates
