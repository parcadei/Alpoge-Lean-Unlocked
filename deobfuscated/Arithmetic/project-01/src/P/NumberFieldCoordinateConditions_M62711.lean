import P.Lang_M85070
import P.BoundedSpecialization_M55930
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1
open Module Filter Matrix
open Fintype (card)
abbrev Q := AlgebraicClosure ℚ
abbrev LevelFieldConditions := IntermediateField ℚ Q
abbrev TorsionActionCompatibility := AbsoluteValue Q ℝ
def exists_ring_maps_with_nilpotent_images (k R : ℕ) : ℕ := (2 ^ ·)^[20 * k] (R + 65536)
section differential_membership_iff
variable {ι κ T D : Type}
def ht [Finite ι] (x : ι → Q) : ℝ :=
  sSup {r | ∃ (F : LevelFieldConditions) (_ : NumberField F) (y : ι → F), x = (fun i => (y i : Q)) ∧ r = Height.logHeight y / finrank ℚ F}
def tendsto_of_flat_valuation_transfer (x : ι → Q) : Option ι → Q := fun o => o.elim 1 x
def HomogeneousEliminationData (x y : ι → Q) : Prop := ∃ c : Q, c ≠ 0 ∧ x = c • y
def GeneratedFunctionAlgebra (k : LevelFieldConditions) (x : ι → Q) : Prop := ∀ i, x i ∈ k
def LocalAutomorphismCompatibility (k : LevelFieldConditions) (x : ι → Q) : Prop := ∃ y, GeneratedFunctionAlgebra k y ∧ HomogeneousEliminationData x y
def sum_sq_norm_inner_matrix_mul_vec_eq (v : TorsionActionCompatibility) (x : ι → Q) : ℝ := ⨆ i, v (x i)
open Classical in
def wt (v : TorsionActionCompatibility) (C : ℕ) : ℝ := if IsNonarchimedean v then 1 else C
def exists_ring_model_of_product_independence (x : ι → Q) (y : κ → Q) : ι × κ → Q := fun p => x p.1 * y p.2
def compare_compatible_matrix_images (e : ℕ) (x : ι → Q) : (Fin e → ι) → Q := fun w => ∏ s, x (w s)
abbrev OrthogonalTripotentDecomposition (e : ℕ) (ι : Type) := (Fin e → ι) → Q
abbrev AdicLiftingConditions (ι : Type) := Matrix (ι × ι) ((Fin 2 → ι) × (Fin 2 → ι)) Q
variable [Fintype ι] [Fintype κ] [AddCommGroup T] [AddCommGroup D]
def exists_computable_theta_level (L : AdicLiftingConditions ι) (x y : ι → Q) : ι × ι → Q := L *ᵥ exists_ring_model_of_product_independence (compare_compatible_matrix_images 2 x) (compare_compatible_matrix_images 2 y)
structure HomogeneousAdditionLaw (x : T → ι → Q) (L : AdicLiftingConditions ι) : Prop where
  ne : ∀ a, x a ≠ 0
  add : ∀ a b, HomogeneousEliminationData (exists_computable_theta_level L (x a) (x b)) (exists_ring_model_of_product_independence (x (a + b)) (x (a - b)))
def BlockNormalForm (ξ : D → ι → Q) (L : AdicLiftingConditions ι) : Prop := ∀ a b, exists_computable_theta_level L (ξ a) (ξ b) = exists_ring_model_of_product_independence (ξ (a + b)) (ξ (a - b))
omit [AddCommGroup T] in
def is_algebraic_of_mem_adjoin_1 (x : T → ι → Q) (S : Set T) : Set T := {b | ∀ e (p : OrthogonalTripotentDecomposition e ι), (∀ a ∈ S, p ⬝ᵥ compare_compatible_matrix_images e (x a) = 0) → p ⬝ᵥ compare_compatible_matrix_images e (x b) = 0}
def BoundedLatticePairs (S : Set T) (n : ℕ) : Set T := {a | ∃ l : List T, l.length ≤ n ∧ (∀ b ∈ l, b ∈ S ∨ -b ∈ S) ∧ l.sum = a}
def exists_ring_realization_of_stabilizer (h : T → ℝ) (a : T) : ℝ := limUnder atTop fun n : ℕ => h (n • a) / n ^ 2
def admissible_weights (q : T → ℝ) : Prop := (∀ a, 0 ≤ q a) ∧ ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b
def admissible_support_index (h : T → ℝ) : Prop := (∀ a, Tendsto (fun n : ℕ => h (n • a) / n ^ 2) atTop (nhds (exists_ring_realization_of_stabilizer h a))) ∧ admissible_weights (exists_ring_realization_of_stabilizer h)
omit [AddCommGroup D] in
def GradedVanishingFiltration (ξ : D → ι → Q) (H : ℝ) : Prop := ∀ n (a : Fin n → D), ht (fun p : Fin n × ι => ξ (a p.1) p.2) ≤ H
omit [AddCommGroup T] [Fintype ι] in
def padic_matrix_polynomial_condition (x : T → ι → Q) (P : MvPolynomial ι Q) : Prop := ∀ a (c : Q), P.eval (c • x a) = 0
omit [AddCommGroup T] [Fintype ι] in
structure GeneratedDegreeBound (x : T → ι → Q) : Prop where
  minimal_relation_of_independent_eval : ∀ P P', padic_matrix_polynomial_condition x (P * P') → padic_matrix_polynomial_condition x P ∨ padic_matrix_polynomial_condition x P'
  lin : ∀ P, padic_matrix_polynomial_condition x P → P.IsHomogeneous 1 → P = 0
  exists_spanning_field_generators : ∀ P P' n (c : Fin n → MvPolynomial ι Q), ¬ padic_matrix_polynomial_condition x P' → (∀ i, (c i).IsHomogeneous (n - i)) →
    padic_matrix_polynomial_condition x (P ^ n + ∑ i, c i * P ^ i.1 * P' ^ (n - i)) → ∃ L, L.IsHomogeneous 1 ∧ padic_matrix_polynomial_condition x (P - L * P')
omit [AddCommGroup T] in
def CutOutInWeight_1 (β : ℕ) (x : T → ι → Q) : Prop :=
  ∀ y ≠ 0, (∀ p : OrthogonalTripotentDecomposition β ι, (∀ a, p ⬝ᵥ compare_compatible_matrix_images β (x a) = 0) → p ⬝ᵥ compare_compatible_matrix_images β y = 0) → ∃ a, HomogeneousEliminationData y (x a)
structure Gal_100 (k : LevelFieldConditions) (R : ℕ) (ξ : D → ι → Q) : Prop where
  exact : ∃ L, BlockNormalForm ξ L
  fin : ∀ a, (Set.range fun n : ℕ => ξ (n • a)).Finite
  exists_independent_descent : ∀ (s : Q ≃ₐ[k] Q) (a b : D), ∃ U : D →+ D, ∀ m n : ℤ, s ∘ ξ (m • a + n • b) = ξ (U (m • a + n • b))
  five_dimensional_bracket : ∃ (o : ι) (n : ℕ) (t : Fin n → D), 0 < n ∧ n ≤ R ∧ (∀ a i, ∃ a' ζ, IsOfFinOrder ζ ∧ ξ a i = ζ * ξ a' o) ∧
    ∀ a, ∃ ζ : Fin n → Q, (∀ j, IsOfFinOrder (ζ j)) ∧ ∑ j, ζ j * ξ (a + t j) o = n * ξ a o ∧
      ∀ i ≠ o, ∑ j, ζ j * ξ (a + t j) i = 0
structure LevelEliminationConditions (k : LevelFieldConditions) (R β : ℕ) (x : T → ι → Q) (ξ : D → ι → Q) (τ : D →+ T) : Prop where
  fd : FiniteDimensional ℚ k
  le : card ι + β + 5 ≤ R ∧ 0 < β ∧ 2 ≤ card ι
  inj : ∀ a b, HomogeneousEliminationData (x a) (x b) → a = b
  par : ∀ a, HomogeneousEliminationData (ξ a) (x (τ a))
  dense : ∀ b, b ∈ is_algebraic_of_mem_adjoin_1 x (Set.range τ)
  ext : ∀ L, BlockNormalForm ξ L → HomogeneousAdditionLaw x L
  cut : CutOutInWeight_1 β x
  cont_diff_and_polynomial_of_linear_generators : GeneratedDegreeBound x
  tor : Gal_100 k R ξ
structure BlockNormalFormConditions (k : LevelFieldConditions) {β : ℕ} (x : T → ι → Q) (ξ : D → ι → Q) (L : AdicLiftingConditions ι) (G : Matrix (Fin β → ι) (Fin β → ι) Q) : Prop where
  generated_algebra_1 : ∀ i, GeneratedFunctionAlgebra k (L i)
  generated_algebra : ∀ i, GeneratedFunctionAlgebra k (G i)
  exact : ∃ c ∈ k, BlockNormalForm ξ (c • L)
  mem_of_coordinate_extension : HomogeneousAdditionLaw x L
  cut : ∀ y ≠ 0, G *ᵥ compare_compatible_matrix_images β y = 0 ↔ ∃ a, HomogeneousEliminationData y (x a)
omit [Fintype ι] [Fintype κ] in
def co {α α' : Type} (F : Matrix ι α Q) (G : Matrix κ α' Q) : Option ((ι × α) ⊕ (κ × α')) → Q :=
  tendsto_of_flat_valuation_transfer (Sum.elim (fun p => F p.1 p.2) fun p => G p.1 p.2)
def RationalAndLocalMatrixData (β : ℕ) (ξ : D → ι → Q) (H : ℝ) : Prop := ∃ (u : (ι → Q) ≃ₗ[Q] ι → Q) (r : ℕ) (F : Matrix ι (Fin 4 → ι) Q)
  (G : Matrix (Fin r) (Fin β → ι) Q), ht (co F G) ≤ H ∧ (∀ y, G *ᵥ compare_compatible_matrix_images β y = 0 → F *ᵥ compare_compatible_matrix_images 4 y = 0 → y = 0) ∧
    ∀ a, G *ᵥ compare_compatible_matrix_images β (u (ξ a)) = 0 ∧ F *ᵥ compare_compatible_matrix_images 4 (u (ξ a)) = u (ξ (2 • a))
omit [AddCommGroup T] in
def Num_100 (v : TorsionActionCompatibility) (x : T → ι → Q) (L : AdicLiftingConditions ι) : Prop :=
  (∀ i j, v (L i j) ≤ 1) ∧ ∀ a, sum_sq_norm_inner_matrix_mul_vec_eq v (x a) ^ 4 ≤ sum_sq_norm_inner_matrix_mul_vec_eq v (exists_computable_theta_level L (x a) (x a))
omit [Fintype ι] in
def congruent_at_prime (v : TorsionActionCompatibility) (x y : ι → Q) : Prop := ∀ i j, v (x i * y j - x j * y i) < sum_sq_norm_inner_matrix_mul_vec_eq v x * sum_sq_norm_inner_matrix_mul_vec_eq v y
def uniform_polynomial_criterion (H : ℝ) (P : TorsionActionCompatibility → Prop) : Prop := ∃ N : ℕ, 0 < N ∧ Real.log N ≤ H ∧ ∀ v : TorsionActionCompatibility, IsNonarchimedean v → v N = 1 → P v
def sum_100 {r : ℕ} (q : T → ℝ) (P : Fin r → T) : ℝ := (of fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2).det
end differential_membership_iff
def field_tower_derivation_property (P : ∀ {ι T D : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup D], LevelFieldConditions → ℕ → ℕ → (T → ι → Q) → (D → ι → Q) → Prop) :
    Prop := ∀ (ι T D : Type) [Fintype ι] [AddCommGroup T] [AddCommGroup D] k R β (x : T → ι → Q) (ξ : D → ι → Q) τ,
  LevelEliminationConditions k R β x ξ τ → P k R β x ξ

def uniform_height_difference_bound : Prop := (∀ k k' R R', k ≤ k' → R ≤ R' → exists_ring_maps_with_nilpotent_images k R ≤ exists_ring_maps_with_nilpotent_images k' R') ∧ (∀ k R, R + 65536 ≤ exists_ring_maps_with_nilpotent_images k R) ∧
  (∀ k R x, x ≤ exists_ring_maps_with_nilpotent_images k R → (x ^ x ^ x ^ x ^ x).factorial ≤ exists_ring_maps_with_nilpotent_images (k + 1) R) ∧ (∀ k k' R, exists_ring_maps_with_nilpotent_images k (exists_ring_maps_with_nilpotent_images k' R) ≤ exists_ring_maps_with_nilpotent_images (k + k' + 1) R) ∧
  (∀ k ≤ 99, ∀ R, 0 < R → exists_ring_maps_with_nilpotent_images k R ≤ ack 5 R) ∧ ∀ j R, 5 ≤ j → 2 ≤ R → ack j (ack j (ack j R)) ≤ ack (j + 1) (R + 3) ∧
    exists_ring_maps_with_nilpotent_images 9 (ack j (exists_ring_maps_with_nilpotent_images 9 R)) ≤ ack (j + 1) R
def weighted_polynomial_atlas_transform : Prop := ∀ (ι F : Type) [Finite ι] [Field F] [NumberField F] (i : F →+* Q) (y : ι → F),
  ht (i ∘ y) = Height.logHeight y / finrank ℚ F
def siegel_uniformization_of_galois_compatibility : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → Q) (y : κ → Q), 0 ≤ ht x ∧ (∀ x', HomogeneousEliminationData x x' → ht x = ht x') ∧
  (∀ s : Q →+* Q, ht (s ∘ x) = ht x) ∧ (x ≠ 0 → y ≠ 0 → ht (exists_ring_model_of_product_independence x y) = ht x + ht y) ∧ (∀ e, ht (compare_compatible_matrix_images e x) = e * ht x) ∧
  ((∀ j, y j = 0 ∨ ∃ i ζ, IsOfFinOrder ζ ∧ y j = ζ * x i) → ht y ≤ ht x) ∧ ht (tendsto_of_flat_valuation_transfer (Sum.elim x y)) ≤ ht (tendsto_of_flat_valuation_transfer x) + ht (tendsto_of_flat_valuation_transfer y) ∧
  ∀ a : Matrix κ ι Q, ht (a *ᵥ x) ≤ ht (fun p : κ × ι => a p.1 p.2) + ht x + Real.log (card ι)
def number_field_absolute_value_bound_1 : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (x : ι → Q) (y : κ → Q) (z : μ → Q) (Δ : Q) (a b C : ℕ),
  Δ ≠ 0 → y ≠ 0 → z ≠ 0 → 0 < C → (∀ v : TorsionActionCompatibility, v Δ * sum_sq_norm_inner_matrix_mul_vec_eq v x ^ a ≤ wt v C * sum_sq_norm_inner_matrix_mul_vec_eq v y ^ b * sum_sq_norm_inner_matrix_mul_vec_eq v z) → a * ht x ≤ Real.log C + b * ht y + ht z
def valuation_conditions_comap_iff : Prop := ∀ (ι : Type) [Fintype ι] (k : LevelFieldConditions) (x : ι → Q), FiniteDimensional ℚ k → GeneratedFunctionAlgebra k x →
  uniform_polynomial_criterion (finrank ℚ k * ht (tendsto_of_flat_valuation_transfer x)) fun v => ∀ i, v (x i) ≤ 1
def number_field_absolute_bound_4 : Prop := ∀ (ι : Type) [Fintype ι] (R : ℕ) (S : Set (MvPolynomial ι Q)), card ι ≤ R →
  (∀ P ∈ S, ∃ e ≤ R, P.IsHomogeneous e) → (∀ y, (∀ P ∈ S, P.eval y = 0) → y = 0) →
    ∃ t ≤ exists_ring_maps_with_nilpotent_images 1 R, ∀ P : MvPolynomial ι Q, P.IsHomogeneous t → P ∈ Ideal.span S
def eval_zero_set_volume_zero : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (R δ β : ℕ) (F : Matrix κ (Fin δ → ι) Q)
  (G : Matrix μ (Fin β → ι) Q), card ι + δ + β ≤ R → (∀ y, G *ᵥ compare_compatible_matrix_images β y = 0 → F *ᵥ compare_compatible_matrix_images δ y = 0 → y = 0) → ∃ Δ ≠ 0,
    (∀ k, GeneratedFunctionAlgebra k (co F G) → Δ ∈ k) ∧ ∀ v : TorsionActionCompatibility, v Δ ≤ wt v (exists_ring_maps_with_nilpotent_images 2 R) * sum_sq_norm_inner_matrix_mul_vec_eq v (co F G) ^ exists_ring_maps_with_nilpotent_images 2 R ∧ ∀ y ≠ 0, G *ᵥ compare_compatible_matrix_images β y = 0 →
      v Δ * sum_sq_norm_inner_matrix_mul_vec_eq v y ^ δ ≤ wt v (exists_ring_maps_with_nilpotent_images 2 R) * sum_sq_norm_inner_matrix_mul_vec_eq v (co F G) ^ exists_ring_maps_with_nilpotent_images 2 R * sum_sq_norm_inner_matrix_mul_vec_eq v (F *ᵥ compare_compatible_matrix_images δ y)
def intermediate_field_elimination_condition_1 : Prop := ∀ (α ι : Type) [Fintype ι] (k : LevelFieldConditions) (r : α → ι → Q), (∀ (s : Q ≃ₐ[k] Q) a, ∃ a', HomogeneousEliminationData (s ∘ r a) (r a')) →
  ∃ G : Matrix ι ι Q, (∀ i, GeneratedFunctionAlgebra k (G i)) ∧ (∀ p, (∀ a, p ⬝ᵥ r a = 0) ↔ p ∈ Submodule.span Q (Set.range G)) ∧
    ∀ H : ℝ, 0 ≤ H → (∀ a, ht (r a) ≤ H) → ∀ i, ht (tendsto_of_flat_valuation_transfer (G i)) ≤ card ι * (H + card ι)
def polynomial_relation_condition_16 : Prop := ∀ (α ι : Type) [Fintype ι] (k : LevelFieldConditions) (R : ℕ) (H : ℝ) (Y : α → ι → Q), FiniteDimensional ℚ k →
  card ι ≤ R → 0 ≤ H → (∀ a, GeneratedFunctionAlgebra k (Y a) ∧ ht (tendsto_of_flat_valuation_transfer (Y a)) ≤ H) → uniform_polynomial_criterion (finrank ℚ k * exists_ring_maps_with_nilpotent_images 1 R * (H + 1)) fun v => ∀ i j,
    (∀ a, (∀ l, v (Y a l) ≤ 1) → v (Y a i - Y a j) < 1) → ∀ y ∈ Submodule.span Q (Set.range Y), y ≠ 0 → v (y i - y j) < sum_sq_norm_inner_matrix_mul_vec_eq v y
def valuative_field_condition_2 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (e : Q →+* ℂ) (S : Set (MvPolynomial (ι ⊕ κ) ℂ)),
  (∀ P ∈ S, ∃ n, P.IsHomogeneous n) → (∀ y, (∀ P ∈ S, P.eval y = 0) → y ∘ Sum.inl = 0 ∨ y ∘ Sum.inr = 0 → y = 0) →
    ∃ C : ℝ, ∀ (a : ι → Q) (b : κ → Q) (s t : ℂ), s • (e ∘ a) ≠ 0 →
      (∀ P ∈ S, P.eval (Sum.elim (s • (e ∘ a)) (t • (e ∘ b))) = 0) → |ht a - ht b| ≤ C

def valuation_family_scalar_condition : Prop := ∀ (T : Type) [AddCommGroup T] (h : T → ℝ) (C : ℝ), (∀ a, 0 ≤ h a) →
  (∀ a b, |h (a + b) + h (a - b) - 2 * h a - h b - h (-b)| ≤ C) → admissible_support_index h ∧ ∀ a, |h a + h (-a) - 2 * exists_ring_realization_of_stabilizer h a| ≤ 4 * C
def quadratic_scaling_and_torsion_invariance : Prop := ∀ (T : Type) [AddCommGroup T] (q : T → ℝ), admissible_weights q → (∀ (n : ℤ) a, q (n • a) = n ^ 2 * q a) ∧
  (∀ a b, IsOfFinAddOrder b → q (a + b) = q a) ∧ ∀ S n (t : ℝ), 0 ≤ t → (∀ a ∈ S, q a ≤ t) → ∀ a ∈ BoundedLatticePairs S n, q a ≤ n ^ 2 * t
def absolute_value_bound_statement : Prop := ∀ (T : Type) [AddCommGroup T] (U : Submodule Q (T → Q)) (Z S : Set T) (n : ℕ), FiniteDimensional Q U →
  finrank Q U ≤ n → (∀ b, ∃ E ⊆ (U : Set (T → Q)), ∀ a, a + b ∈ Z ↔ ∀ f ∈ E, f a = 0) → BoundedLatticePairs S n ⊆ Z →
    (AddSubgroup.closure S : Set T) ⊆ Z
def dot_product_vanishing_on_add_subgroup_closure : Prop := ∀ (ι κ T : Type) [Fintype ι] [Fintype κ] [AddCommGroup T] (x : T → ι → Q) (y : T → κ → Q) L L' e e' p S,
  HomogeneousAdditionLaw x L → HomogeneousAdditionLaw y L' → (∀ a ∈ BoundedLatticePairs S ((2 * e + 1) ^ card ι * (2 * e' + 1) ^ card κ), p ⬝ᵥ exists_ring_model_of_product_independence (compare_compatible_matrix_images e (x a)) (compare_compatible_matrix_images e' (y a)) = 0) →
    ∀ a ∈ AddSubgroup.closure S, p ⬝ᵥ exists_ring_model_of_product_independence (compare_compatible_matrix_images e (x a)) (compare_compatible_matrix_images e' (y a)) = 0
def irreducibility_polynomial_measure_condition : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L, HomogeneousAdditionLaw x L →
  (∀ Γ : AddSubgroup T, ∃ Γ' : AddSubgroup T, (Γ' : Set T) = is_algebraic_of_mem_adjoin_1 x Γ) ∧
    ∀ k, (∀ i, GeneratedFunctionAlgebra k (L i)) → ∀ a b, LocalAutomorphismCompatibility k (x a) → LocalAutomorphismCompatibility k (x b) → LocalAutomorphismCompatibility k (x (a + b)) ∧ LocalAutomorphismCompatibility k (x (a - b))
def integer_polynomial_root_and_separation_bounds : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L (v : TorsionActionCompatibility) (n : ℕ) a b, HomogeneousAdditionLaw x L →
  IsNonarchimedean v → Num_100 v x L → v n = 1 → n • (a - b) = 0 → congruent_at_prime v (x a) (x b) → HomogeneousEliminationData (x (a - b)) (x 0)
def intermediate_field_valuation_extension_property : Prop := ∀ (T : Type) [AddCommGroup T] (q : T → ℝ) (B : ℕ), admissible_weights q → {a | B * q a ≤ 1}.encard ≤ B →
  (∀ a, ¬ IsOfFinAddOrder a → 1 ≤ B ^ 3 * q a) ∧ ∀ (r t : ℕ) (Γ : AddSubgroup T), Module.rank ℤ Γ ≤ r →
    {a ∈ Γ | q a ≤ t}.encard ≤ (B * ((4 * B ^ 3 * t).sqrt + 1) ^ r : ℕ)
def annihilator_analytic_continuation_condition : Prop := ∀ (r : ℕ) (M : Matrix (Fin r) (Fin r) ℝ) (ε : ℝ), 0 < ε → M.IsSymm →
  (∀ n : Fin r → ℤ, n ≠ 0 → ε ≤ (fun i => (n i : ℝ)) ⬝ᵥ M *ᵥ fun i => (n i : ℝ)) → ∃ n : Matrix (Fin r) (Fin r) ℤ, n.det ≠ 0 ∧
    ∏ j, ((fun i => (n j i : ℝ)) ⬝ᵥ M *ᵥ fun i => (n j i : ℝ)) ≤ r ^ r * M.det
def independent_multiples_small_span_bound : Prop := ∀ (T : Type) [AddCommGroup T] (q : T → ℝ) (B r : ℕ) (P : Fin r → T), admissible_weights q → 0 < B →
  (∀ a, ¬ IsOfFinAddOrder a → 1 ≤ B * q a) → LinearIndependent ℤ P → 1 ≤ (B * r) ^ r * sum_100 q P ∧
    ∃ (t : ℝ) (N : ℕ), N ≠ 0 ∧ B * t ≤ (B * r) ^ r * sum_100 q P ∧ ∀ i, N • P i ∈ AddSubgroup.closure {a | q a ≤ t}
def lattice_span_and_multiple_condition : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Λ S : AddSubgroup E),
  DiscreteTopology Λ → Submodule.span ℝ (Λ : Set E) = ⊤ → Λ ≤ S → IsClosed (S : Set E) → ∃ (U : Submodule ℝ E) (N : ℕ), N ≠ 0 ∧
    (∀ z, z ∈ U ↔ ∀ t : ℝ, t • z ∈ S) ∧ U = Submodule.span ℝ (U ∩ Λ : Set E) ∧ ∀ z ∈ S, ∃ l ∈ Λ, N • z - l ∈ U
def absolute_value_condition_56 : Prop := ∀ (g : ℕ) (p q b : (Fin g → ℂ) → ℂ), Differentiable ℂ p → Differentiable ℂ q → q ≠ 0 → Continuous b →
  (∀ z, ‖p z‖ ≤ ‖b z‖ * ‖q z‖) → ∃ r, Differentiable ℂ r ∧ p = r * q

def uniform_valuative_condition : Prop := field_tower_derivation_property fun {ι _ _} _ _ _ k R β x ξ => ∃ (L : AdicLiftingConditions ι) (G : Matrix (Fin β → ι) _ Q), BlockNormalFormConditions k x ξ L G ∧ LocalAutomorphismCompatibility k (x 0) ∧
  ∀ H, GradedVanishingFiltration ξ H → ht (co L G) ≤ exists_ring_maps_with_nilpotent_images 1 R * (H + 1)
def affine_embedding_principle (P : ∀ {ι T D : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup D], LevelFieldConditions → ℕ → ℕ → (T → ι → Q) → (D → ι → Q) →
    AdicLiftingConditions ι → ℝ → Prop) : Prop := field_tower_derivation_property fun {ι _ _} _ _ _ k R β x ξ =>
  ∀ (L : AdicLiftingConditions ι) (G : Matrix (Fin β → ι) _ Q), BlockNormalFormConditions k x ξ L G → P k R β x ξ L (ht (co L G))
def height_bound_by_coordinate_with_error : Prop := affine_embedding_principle fun _ R _ x _ _ H => admissible_support_index (ht ∘ x) ∧ ∀ a, ht (x a) ≤ exists_ring_realization_of_stabilizer (ht ∘ x) a + exists_ring_maps_with_nilpotent_images 3 R * (H + 1)
def exists_adjoint_weight_projector : Prop := affine_embedding_principle fun k R _ x _ L H => uniform_polynomial_criterion (finrank ℚ k * exists_ring_maps_with_nilpotent_images 3 R * (H + 1)) fun v => Num_100 v x L
def Lw (R d B : ℕ) : Prop := ∀ M β r, 1 ≤ M → M + 4 + β ≤ R → ∀ (K : Type) [Field K] [NumberField K] (f : ValuedFieldExtensions_3.Y.dist_le_of_observable_family_close K M 4 β r),
  finrank ℚ K ≤ d → f.GeneratedDegreeBound → ∃ (r' : ℕ) (u : GL (Fin (M + 1)) K) (g : ValuedFieldExtensions_3.Y.dist_le_of_observable_family_close K M 4 β r') (H : MvPolynomial (Fin (M + 1)) K),
    f.FilteredMatrixExpansion u g ∧ (∃ e ≤ B, H.IsHomogeneous e) ∧ ¬ f.padic_matrix_polynomial_condition (H.map (algebraMap K _)) ∧
      ∀ x : Fin (M + 1) → K, x ≠ 0 → f.power_series_evaluation_condition x → H.eval x ≠ 0 → ∃ B' ≤ B, 1 + g.size ≤ B' * f.iff_exists_bounded_block_data x
def polynomial_identity_condition_5 : Prop := affine_embedding_principle fun {ι _ _} _ _ _ k R β x ξ _ _ => ∀ d B, finrank ℚ k ≤ d → Lw R d B → ∃ (H : ℝ) (e : ℕ) (p : OrthogonalTripotentDecomposition e ι),
  RationalAndLocalMatrixData β ξ H ∧ e ≤ B ∧ (∃ a, p ⬝ᵥ compare_compatible_matrix_images e (x a) ≠ 0) ∧ ∀ a, LocalAutomorphismCompatibility k (x a) → p ⬝ᵥ compare_compatible_matrix_images e (x a) ≠ 0 → 1 + H ≤ d * B * exists_ring_realization_of_stabilizer (ht ∘ x) a
def number_field_absolute_value_condition_2 : Prop := ValuedPolynomialAlgebra.projective_point_field_condition → field_tower_derivation_property fun k R _ x _ =>
  {a | LocalAutomorphismCompatibility k (x a) ∧ (ack 8 (R + finrank ℚ k) : ℕ) * exists_ring_realization_of_stabilizer (ht ∘ x) a ≤ 1}.encard ≤ (ack 8 (R + finrank ℚ k) : ℕ)
def norm_kernel_descent_scaling : Prop := field_tower_derivation_property fun _ R β _ ξ => ∀ H, RationalAndLocalMatrixData β ξ H → 0 ≤ H ∧ GradedVanishingFiltration ξ (exists_ring_maps_with_nilpotent_images 3 R * (H + 1))
def SubobjectUltraproduct : Prop := field_tower_derivation_property fun {_ T _} _ _ _ k R _ x ξ => (∀ Γ : AddSubgroup T, ∃ Γ' : AddSubgroup T, (Γ' : Set T) = is_algebraic_of_mem_adjoin_1 x Γ) ∧
  ∀ d B S (t : ℝ), finrank ℚ k ≤ d → Lw R d B → 0 ≤ t → (∀ a ∈ S, LocalAutomorphismCompatibility k (x a) ∧ exists_ring_realization_of_stabilizer (ht ∘ x) a ≤ t) →
    (∀ b, b ∈ is_algebraic_of_mem_adjoin_1 x (AddSubgroup.closure S)) → 1 ≤ (B + 2 * d) ^ exists_ring_maps_with_nilpotent_images 4 R * t ∧ GradedVanishingFiltration ξ ((B + 2 * d) ^ exists_ring_maps_with_nilpotent_images 4 R * t)
def fixed_point_of_field_action_compatibility : Prop := field_tower_derivation_property fun {ι T _} _ _ _ k R _ x ξ => ∀ (K : LevelFieldConditions) (G : Type) [AddCommGroup G] (ρ : (Q ≃ₐ[K] Q) → G ≃+ G) (ψ : G →+ T)
  (S : Set G) (t H : ℝ), Function.Injective ψ → 0 ≤ t → GradedVanishingFiltration ξ H → (∀ a ∈ S, (∀ s, ρ s a = a) ∧ LocalAutomorphismCompatibility k (x (ψ a)) ∧ exists_ring_realization_of_stabilizer (ht ∘ x) (ψ a) ≤ t) →
    uniform_polynomial_criterion (finrank ℚ k ^ 3 * exists_ring_maps_with_nilpotent_images 5 R * (H + t + 1)) fun v => ∀ (s : Q ≃ₐ[K] Q) (n : ℕ) b, (∀ z, v z ≤ 1 → v (s z - z) < 1) → v n = 1 → n • b = 0 →
      b ∈ is_algebraic_of_mem_adjoin_1 (fun a => exists_ring_model_of_product_independence (x (ψ (ρ s a))) (s ∘ x (ψ a))) (AddSubgroup.closure S) → ρ s b = b
theorem ackermann_height_bound (h : PolynomialHeightEstimates.valuation_coefficient_bound) (R d : ℕ) : Lw R d (ack 7 (R + d)) := fun M β r m l K _ _ f k p =>
  have n := ack_mono_right 7 (Nat.add_le_add l k)
  let ⟨r', u, g, H, a, ⟨e, b, b'⟩, c, c'⟩ := h M 4 β r m (by norm_num) K f p
  ⟨r', u, g, H, a, ⟨e, b.trans n, b'⟩, c, fun x x0 x1 deformed_anticommutator => ⟨_, n, c' x x0 x1 deformed_anticommutator⟩⟩

end CanonicalHeights_1
