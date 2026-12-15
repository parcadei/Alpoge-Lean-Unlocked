import P.Full_M64407

noncomputable section
namespace w_arith.LevelSeven_1.ExplicitInequalities_1
open Classical MvPolynomial w_arith.PolyValuations w_arith.BaseValGeom IntermediateField NumberField Height Module

section SmoothCenterResolutionWithNormalizedGap
def Bounded_1 (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g
def height_bound_or_relation (e K : ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded_1 (e g) H ∧ eval (Fin.init a) H = 0) ∨
      ∀ i, |(a i : ℝ)| ≤ K g * (naturalRadical_1 (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ)
def uniform_polynomial_bound_condition_2 (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * differential_exactness f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (naturalRadical_1 (b * differential_exactness f a b).natAbs : ℝ)
def Sized_1 (g : ℕ) (h : ℝ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ (∑ a ∈ P.support, |(P.coeff a : ℝ)|) ≤ Real.exp h
def polynomial_system_at_point {σ Ω : Type} [CommRing Ω] (I : Set (MvPolynomial σ ℤ)) (u : σ → Ω) : Prop :=
  ∀ f ∈ I, MvPolynomial.aeval u f = 0
def bounded_polynomial_relation_over_extension (n : ℕ) (J : ℝ) (F : Type) [Field F] [NumberField F] : Prop :=
  finrank ℚ F ≤ n ∧ Real.log |(discr F : ℝ)| ≤ J
def bombieri_lang_growth_condition (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (h : ℝ) (σ : Type) [Fintype σ] (I : Set (MvPolynomial σ ℤ)),
  Fintype.card σ ≤ g → 0 ≤ h → (∀ f ∈ I, Sized_1 g h f) → (∃ u : σ → AlgebraicClosure ℚ, polynomial_system_at_point I u) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : σ → F), bounded_polynomial_relation_over_extension (G g) (G g * (1 + h)) F ∧ polynomial_system_at_point I u ∧
      ∀ i, logHeight₁ (u i) ≤ G g * (1 + h)
end SmoothCenterResolutionWithNormalizedGap

def tendsto_inner_completion_zero (s : Fin 4 → ℤ) : ℕ :=
  ((∏ i, s i).natAbs.primeFactors.filter fun l : ℕ => ∃ i, (l : ℤ) ∣ s i ∧ ¬ (l : ℤ) ^ 7 ∣ s i).prod id
def scale_dominates_zero (n : ℕ) : ℕ := 84 * (n ^ 2 + n + 1)
def degree_expression_le_exp (n : ℕ) : ℕ := (9 * n) ^ 7
def exponential_growth_index (n : ℕ) : ℕ := 2 ^ (5 * n + 5) ^ 2
def polynomial_expression_bound_neg_j (G : ℕ → ℕ) (n : ℕ) : ℕ := G (degree_expression_le_exp n ^ 4) * (1 + degree_expression_le_exp n ^ 4)
def bound (k n : ℕ) (G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  (k + 2 + (Finset.range (6 * n ^ 2 + 1)).sup fun d => ρ d (exponential_growth_index n) (2 * scale_dominates_zero n)) ^ (4 * scale_dominates_zero n) * 2 ^ (polynomial_expression_bound_neg_j G n + degree_expression_le_exp n) ^ 7
def four_term_bounds (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ s : Fin 4 → ℤ, system_label_condition s → Finset.univ.gcd s = 1 →
  Odd (tendsto_inner_completion_zero s) → ∀ i, (s i).natAbs ≤ bound (K 3) ((e 3 + 3) ^ 3) G ρ * tendsto_inner_completion_zero s ^ (2 * scale_dominates_zero ((e 3 + 3) ^ 3))

def bombieri_lang_height_condition_13 (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ), (∀ i, Odd (c i)) →
  (∀ i, 7 ≤ k i) → system_label_condition (fun i => c i * x i ^ k i) → Finset.univ.gcd x = 1 → ∀ i, (x i ^ k i).natAbs ≤
    bound (K 3) ((e 3 + 3) ^ 3) G ρ * (∏ i, c i).natAbs ^ (2 * scale_dominates_zero ((e 3 + 3) ^ 3) + 1)
def effective_bombieri_lang_bound : Prop := ∀ e K G ρ, four_term_bounds e K G ρ → bombieri_lang_height_condition_13 e K G ρ

variable (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
def polynomial_expression_bound_map_of_monomials {R : Type} [CommRing R] (z x y : R) (i : Fin 4) : R := c i 0 * z + c i 1 * x + c i 2 * y
def top : Polynomial ℚ := aeval ![1, Polynomial.X] (homogeneousComponent Ψ.totalDegree Ψ)
structure Frame (s : Fin 4 → ℤ) (a b d : ℤ) : Prop where
  size : Bounded_1 n Ψ ∧ ∀ i j, (c i j).natAbs ≤ 2 ^ n
  minimal_relation_of_independent_eval : Irreducible (map (Int.castRingHom ℚ) Ψ)
  inf : (top Ψ).natDegree = Ψ.totalDegree ∧ (top Ψ).Separable ∧ ∀ i, IsCoprime (top Ψ) (polynomial_expression_bound_map_of_monomials c 0 1 Polynomial.X i)
  sum : ∀ j, ∑ i, c i j = 0
  exists_theta_mem_mul_with_smul_identity : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = polynomial_expression_bound_map_of_monomials c z x y
  point : system_label_condition s ∧ Finset.univ.gcd s = 1 ∧ s = polynomial_expression_bound_map_of_monomials c b a d ∧ b ≠ 0 ∧ aeval ![(a / b : ℚ), d / b] Ψ = 0
def field_coordinate_relations : Prop := (f.map (Int.castRingHom ℚ)).Separable ∧ f.natDegree ≤ 6 * n ^ 2 ∧ (∀ i, |f.coeff i| ≤ exponential_growth_index n) ∧
  ∀ x y : AlgebraicClosure ℚ, aeval ![x, y] Ψ = 0 → (aeval ![x, y] (pderiv 1 Ψ) = 0 ∨ ∃ i, polynomial_expression_bound_map_of_monomials c 1 x y i = 0) →
    Polynomial.aeval x f = 0
def CyclicInvariantDivisor (a b d : ℤ) (L : Type) [Field L] [Algebra ℚ L] (x y : L) : Prop := IsCurveFunctionField ℚ L ∧ Transcendental ℚ x ∧
  ℚ⟮x, y⟯ = ⊤ ∧ aeval ![x, y] Ψ = 0 ∧ ∃ O ∈ poi_100 ℚ L, ∃ E : Derivation ℚ L L, E x = 1 ∧ (∀ g ∈ O, E g ∈ O) ∧
    O.valuation (x - algebraMap ℚ L (a / b)) < 1 ∧ O.valuation (y - algebraMap ℚ L (d / b)) < 1
def encard_ge_of_short_vector (a : Fin 7) : ℕ := if a = 0 then 1 else (6 + (a : ℕ)) / a
def subgroup_growth_condition {L : Type} [Field L] [Algebra ℚ L] (x y : L) : Prop := ∃ (T : Finset (Valuation L Γ)) (dg : _ → ℕ)
  (cl : _ → Fin 4 × Fin 7), (∀ v, v ∈ T ↔ Place_1 ℚ v ∧ (∃ t, sum_109 (v t) = 1) ∧ v (Polynomial.aeval x f) < 1) ∧
  (∀ v ∈ T, ((cl v).2 = 0 ∨ sum_109 (v (polynomial_expression_bound_map_of_monomials c 1 x y (cl v).1)) = (cl v).2) ∧ ∀ g : Fin (dg v + 1) → L, (∀ j, v (g j) ≤ 1) →
    ∃ q : Fin (dg v + 1) → ℚ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1) ∧
  ∑ v ∈ T, dg v * (84 / encard_ge_of_short_vector (cl v).2) + 168 * Ψ.totalDegree < 84 * Ψ.totalDegree * f.natDegree

section
variable (k : Type) [Field k] (Q : k → Prop)
def up : MvPolynomial (Fin 2) k := Polynomial.aeval (X 0) f
def AffineRelationSystem (P : MvPolynomial (Fin 2) k) : Prop := P.totalDegree ≤ degree_expression_le_exp n ∧ ∀ m, Q (P.coeff m)
def tensor_valuation_set (P : MvPolynomial (Fin 2) k) : Prop := AffineRelationSystem n k Q P ∧ ∃ r : Fin n → Polynomial k,
  (∀ j, AffineRelationSystem n k Q (Polynomial.aeval (X 0) (r j))) ∧ map (Int.castRingHom k) Ψ ∣
    P ^ n + ∑ j, Polynomial.aeval (X 0) (r j) * P ^ (j : ℕ) * (up f k ^ (2 * n ^ 2)) ^ (n - j)
def ValuationOperatorBounds : Prop := ∃ (π g h A U : MvPolynomial (Fin 2) k) (r : Polynomial k)
    (E : Fin 4 → Fin 7 → Fin 7 → MvPolynomial (Fin 2) k),
  let F := up f k; let φ := F ^ (2 * n ^ 2); let Z := fun P => map (Int.castRingHom k) Ψ ∣ P
  (∀ P ∈ [π, g, h], tensor_valuation_set n Ψ f k Q P) ∧ (∀ i a j, tensor_valuation_set n Ψ f k Q (E i a j)) ∧ AffineRelationSystem n k Q A ∧ AffineRelationSystem n k Q U ∧
  A.totalDegree + 2 * scale_dominates_zero n < scale_dominates_zero n * f.natDegree ∧ r.Monic ∧ AffineRelationSystem n k Q (Polynomial.aeval (X 0) r) ∧
  Z (U * A - Polynomial.aeval (X 0) r) ∧ Z (π ^ n - F * g * φ ^ (n - 1)) ∧ Z (∑ i, ∑ a, E i a 0 - φ - F * h) ∧
  ∀ i a, (a ≠ 0 → Z (E i a 0 * polynomial_expression_bound_map_of_monomials c 1 (X 0) (X 1) i * φ - π * E i a 1 - F * E i a 2 * φ) ∧
      Z (E i a 0 * π ^ (a : ℕ) - (polynomial_expression_bound_map_of_monomials c 1 (X 0) (X 1) i * E i a 3 + F ^ 7 * E i a 4) * φ ^ (a : ℕ))) ∧
    Z ((E i a 0 * A - F ^ scale_dominates_zero n * E i a 6) * φ ^ (scale_dominates_zero n / encard_ge_of_short_vector a) - π ^ (scale_dominates_zero n / encard_ge_of_short_vector a) * E i a 5)
end

def valuation_tower_compatibility_4 : Prop := ∀ m k (H : MvPolynomial (Fin 3) ℤ) (s : Fin 4 → ℤ), H ≠ 0 → H.IsHomogeneous k → Bounded_1 m H →
  eval (Fin.init s) H = 0 → system_label_condition s → Finset.univ.gcd s = 1 →
  ∃ Ψ c a b d, Frame ((m + 3) ^ 3) Ψ c s a b d
def PolynomialIdentityWitness : Prop := ∀ n Ψ c s a b d, Frame n Ψ c s a b d → ∃ f, field_coordinate_relations n Ψ c f
def Smooth_1 : Prop := ∀ n Ψ c f s a b d, Frame n Ψ c s a b d → field_coordinate_relations n Ψ c f → differential_exactness f a b ≠ 0 →
  ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (x y : L), CyclicInvariantDivisor Ψ a b d L x y
def height_bound_conjecture_1 : Prop := ∀ n Ψ c s a b d (L : Type) [Field L] [Algebra ℚ L] (x y t z : L) (p : Polynomial ℚ),
  Frame n Ψ c s a b d → Odd (tendsto_inner_completion_zero s) → CyclicInvariantDivisor Ψ a b d L x y → Squarefree p → p.natDegree = 3 → polynomial_point_condition p t z →
  ¬ BoundedFiltration (polynomial_expression_bound_map_of_monomials c 1 x y) fun _ => {e | e = 0 ∨ 7 ≤ e}
def Count_1 : Prop := ∀ n Ψ c f s a b d (L : Type) [Field L] [Algebra ℚ L] (x y : L), Frame n Ψ c s a b d →
  Odd (tendsto_inner_completion_zero s) → field_coordinate_relations n Ψ c f → CyclicInvariantDivisor Ψ a b d L x y → subgroup_growth_condition Ψ c f x y
def valuation_extension_property_5 : Prop := ∀ n Ψ c f s a b d (L : Type) [Field L] [Algebra ℚ L] (x y : L), Frame n Ψ c s a b d →
  field_coordinate_relations n Ψ c f → CyclicInvariantDivisor Ψ a b d L x y → subgroup_growth_condition Ψ c f x y → ValuationOperatorBounds n Ψ c f ℚ fun _ => True
def weighted_polynomial_condition : Prop := ∀ G n Ψ c f s a b d, bombieri_lang_growth_condition G → Frame n Ψ c s a b d → field_coordinate_relations n Ψ c f →
  (ValuationOperatorBounds n Ψ c f ℚ fun _ => True) → ∃ (F : Type) (_ : Field F) (_ : NumberField F),
    bounded_polynomial_relation_over_extension (polynomial_expression_bound_neg_j G n) (polynomial_expression_bound_neg_j G n) F ∧ ValuationOperatorBounds n Ψ c f F fun q => logHeight₁ q ≤ polynomial_expression_bound_neg_j G n
def local_scalar_congruence : Prop := ∀ n (J : ℕ) Ψ c f s a b d (F : Type) [Field F] [NumberField F] (g a' b' : ℤ),
  Frame n Ψ c s a b d → field_coordinate_relations n Ψ c f → bounded_polynomial_relation_over_extension J J F → (ValuationOperatorBounds n Ψ c f F fun q => logHeight₁ q ≤ J) →
  a = g * a' → b = g * b' → IsCoprime a' b' → differential_exactness f a' b' ≠ 0 →
  max a'.natAbs b'.natAbs ≤ 2 ^ (J + degree_expression_le_exp n) ^ 3 ∨
    naturalRadical_1 (differential_exactness f a' b').natAbs ^ scale_dominates_zero n * max a'.natAbs b'.natAbs ^ (2 * scale_dominates_zero n + 1) ≤
      tendsto_inner_completion_zero s ^ scale_dominates_zero n * 2 ^ (J + degree_expression_le_exp n) ^ 6 * max a'.natAbs b'.natAbs ^ (scale_dominates_zero n * f.natDegree)
def operator_matrix_transport_and_adjoint : Prop := ∀ n Ψ c s a b d (g a' b' : ℤ), Frame n Ψ c s a b d → a = g * a' → b = g * b' →
  ∀ i, (s i).natAbs ≤ 2 ^ (3 * n + 2) * max a'.natAbs b'.natAbs

def uniform_bombieri_lang_bound : Prop := regular_derivation_at_two_spec → weighted_valuation_condition_2 → excludes_valuation_order_seven → height_bound_conjecture_1
def intermediate_field_integrality_27 : Prop := square_corner_absolute_value_condition → fueter_polya_condition → height_bound_conjecture_1 → Count_1
def four_term_local_condition : Prop := ∀ e K G ρ, height_bound_or_relation e K → uniform_polynomial_bound_condition_2 ρ → bombieri_lang_growth_condition G → valuation_tower_compatibility_4 → PolynomialIdentityWitness → Smooth_1 →
  Count_1 → valuation_extension_property_5 → weighted_polynomial_condition → local_scalar_congruence → operator_matrix_transport_and_adjoint → four_term_bounds e K G ρ

end w_arith.LevelSeven_1.ExplicitInequalities_1
