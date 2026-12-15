module
public import P.AffineRatioCover_M61271

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial w_arith.V.EffectiveForm_1 Fintype
open scoped Nat

section
variable {K ι : Type} [Field K] [CharZero K]

abbrev rat_adjoin_range (w : ι → K) : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range w)

def generated_subring_at_level (N : ℕ) (w : ι → K) : Subring K := Subring.closure (insert (N : K)⁻¹ (Set.range w))

abbrev witt_constraint_polynomials (w : ι → K) : Ideal (MvPolynomial ι ℤ) := RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K)

def exists_nearby_value_with_bounded_finset (w : ι → K) (u : MvPolynomial ι ℤ) {k : Type} [Field k] (ω : k) : Ideal (MvPolynomial ι k) :=
  (witt_constraint_polynomials w).map (map_int_coefficients k) ⊔ Ideal.span {map_int_coefficients k u - C ω}

structure ProjectiveImageCriterion (g : ℕ) (w : ι → K) where
  dim : ℕ
  base : Fin dim → MvPolynomial ι ℤ
  prim : MvPolynomial ι ℤ
  lead : ℕ
  eqn : ι → Polynomial (MvPolynomial (Fin dim) ℤ)
  minimal : Polynomial (MvPolynomial (Fin dim) ℤ)
  den : MvPolynomial (Fin dim) ℤ
  num : ι → Polynomial (MvPolynomial (Fin dim) ℤ)
  size : dim ≤ g ∧ lead ≤ g ∧ (∀ k, Bounded_1 g (base k)) ∧ Bounded_1 g prim ∧
    (∀ l, height_polynomial_bound g (eqn l) ∧ height_polynomial_bound g (num l)) ∧ height_polynomial_bound g minimal ∧ Bounded_1 g den
  indep : AlgebraicIndependent ℚ fun k => aeval w (base k)
  one_pos_1 : 0 < lead
  equation_monic : ∀ l, (eqn l).Monic
  integral_polynomial_eq : ∀ l, (eqn l).eval₂ (aeval base).toRingHom (lead • (X l : MvPolynomial ι ℤ)) ∈ witt_constraint_polynomials w
  mapped_monic : minimal.Monic
  polynomial_tower_condition_2 : ∀ q : Polynomial (MvPolynomial (Fin dim) ℤ),
    q.eval₂ (aeval base).toRingHom prim ∈ witt_constraint_polynomials w ↔ minimal ∣ q
  den_ne_zero : den ≠ 0
  den_mul : ∀ l, aeval base den * X l - (num l).eval₂ (aeval base).toRingHom prim ∈ witt_constraint_polynomials w
end

def WeightedPolynomialBound (g : ℕ) {σ : Type} (I : Ideal (MvPolynomial σ ℤ)) : Prop := ∃ f : Fin g → MvPolynomial σ ℤ,
  (∀ j, f j ∈ I ∧ Bounded_1 g (f j)) ∧ ∀ F ∈ I, ∃ a : ℕ, g ! ^ a • F ∈ Ideal.span (Set.range f)

variable (G : ℕ → ℕ)

def exponent_growth_condition : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.Inv_100 g w →
  Nonempty (ProjectiveImageCriterion (G g) w)

def RankOneRootRelations : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.Inv_100 g w →
  WeightedPolynomialBound (G g) (witt_constraint_polynomials w)

def affine_ratio_cover_point_coordinates : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (w : ι → E.K)
  (v : κ × μ → E.K), E.Inv_100 g w → E.Inv_100 g v → card κ ≤ g → ∃ (m : ℕ) (A : Matrix (Fin m) κ (MvPolynomial ι ℤ)),
    projective_point_field_condition (G g) A ∧ ∀ a : κ → E.K, (∀ j, a j ∈ gen w) →
      ((∀ s, ∑ j, a j * v (j, s) = 0) ↔ ∀ i, ∑ j, aeval w (A i j) * a j = 0)

def EquivariantVectorCovectorFamily : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (w : ι → E.K)
  (v : κ × μ → E.K) (x : μ → E.K), E.Inv_100 g w → E.Inv_100 g v → E.Inv_100 g x → card κ ≤ g →
  (∃ a : κ → rat_adjoin_range w, ∀ s, x s = ∑ j, a j * v (j, s)) → ∃ (N : ℕ) (a : κ → MvPolynomial ι ℤ), 0 < N ∧ N ≤ G g ∧
    (∀ j, Bounded_1 (G g) (a j)) ∧ ∀ s, N * x s = ∑ j, aeval w (a j) * v (j, s)

def integral_field_extension_condition_2 : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (w : ι → E.K)
  (v : κ × μ → E.K), E.Inv_100 g w → E.Inv_100 g v → card κ ≤ g → ∃ b : Fin (G g) → κ → MvPolynomial ι ℤ,
    (∀ i j, Bounded_1 (G g) (b i j)) ∧ (∀ i s, ∑ j, aeval w (b i j) * v (j, s) = 0) ∧
    ∀ N, N ≠ 0 → (G g)! ∣ N → ∀ a : κ → generated_subring_at_level N w, (∀ s, ∑ j, a j * v (j, s) = 0) →
      ∃ z : Fin (G g) → generated_subring_at_level N w, ∀ j, (a j : E.K) = ∑ i, z i * aeval w (b i j)

def smooth_at_level_of_formally_smooth : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (w : ι → E.K) (z : κ → E.K),
  E.Inv_100 g w → E.Inv_100 g z → Algebra.FormallySmooth (rat_adjoin_range w) (Algebra.adjoin (rat_adjoin_range w) (Set.range z)) →
    ∀ N, N ≠ 0 → (G g)! ∣ N → Algebra.Smooth (generated_subring_at_level N w) (Algebra.adjoin (generated_subring_at_level N w) (Set.range z))

def irreducibility_under_root_specialization : Prop := ∀ (g : ℕ) (σ : Type) [Fintype σ] (Φ : Polynomial ℤ)
  (W : Polynomial (MvPolynomial (Option σ) ℤ)), card σ ≤ g → Φ.natDegree ≤ g → (∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) →
  W.Monic → height_polynomial_bound g W → (∀ ω : ℂ, Polynomial.aeval ω Φ = 0 →
    Irreducible (W.map (aeval fun o : Option σ => o.elim (C ω) (X : σ → MvPolynomial σ ℂ)).toRingHom)) →
  ∀ (k : Type) [Field k] (ω : k), ((G g)! : k) ≠ 0 → Polynomial.aeval ω Φ = 0 →
    Irreducible (W.map (aeval fun o : Option σ => o.elim (C ω) (X : σ → MvPolynomial σ k)).toRingHom)

def integral_field_comparison : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ)
  (Φ : Polynomial ℤ), E.Inv_100 g w → Bounded_1 g u → Φ.Monic → Φ.natDegree ≤ g → (∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) →
  Polynomial.aeval u Φ ∈ witt_constraint_polynomials w → (∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (exists_nearby_value_with_bounded_finset w u ω).IsPrime) →
  ∀ (k : Type) [Field k] (ω : k), ((G g)! : k) ≠ 0 → Polynomial.aeval ω Φ = 0 → (exists_nearby_value_with_bounded_finset w u ω).IsPrime ∧
    ∀ h, Bounded_1 g h → h ∉ witt_constraint_polynomials w → map_int_coefficients k h ∉ exists_nearby_value_with_bounded_finset w u ω ∧ ∀ h', Bounded_1 g h' →
      (∀ x ∈ rat_adjoin_range w, aeval w h' * x / aeval w h ∈ rat_adjoin_range w → x / aeval w h ∈ rat_adjoin_range w) →
        ∀ x, map_int_coefficients k h' * x ∈ exists_nearby_value_with_bounded_finset w u ω ⊔ Ideal.span {map_int_coefficients k h} → x ∈ exists_nearby_value_with_bounded_finset w u ω ⊔ Ideal.span {map_int_coefficients k h}

def field_extension_type : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.Inv_100 g w →
  ∃ z : Fin (G g) → E.K, E.Inv_100 (G g) z ∧ (∀ i, z i ∈ gen w ∧ IsIntegral (rat_adjoin_range w) (z i)) ∧
    ∀ x ∈ gen w, IsIntegral (rat_adjoin_range w) x → x ∈ Submodule.span (rat_adjoin_range w) (Set.range z)

section ideal_growth_bound
variable {τ L : Type} [Field L] [Algebra (MvPolynomial τ ℚ) L]

def polynomial_submodule_integrality_condition (M : Submodule (MvPolynomial τ ℚ) L) : Prop :=
  ∀ x : L, (∀ π : MvPolynomial τ ℚ, Prime π → ∃ a, ¬π ∣ a ∧ a • x ∈ M) → x ∈ M

def denominator_submodule (O : Subalgebra (MvPolynomial τ ℚ) L) (D : MvPolynomial τ ℚ) : Set L :=
  {x | x ∈ O ∧ ∃ n : ℕ, ∃ y ∈ O, x ^ n = D • y}

def root_relation_subgroup (J : Set L) : Set L := {y | ∀ x ∈ J, y * x ∈ J}
end ideal_growth_bound

def polynomial_subalgebra_condition (P : ∀ (τ L : Type) [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L]
    [Algebra (FractionRing (MvPolynomial τ ℚ)) L], Subalgebra (MvPolynomial τ ℚ) L → MvPolynomial τ ℚ → Prop) : Prop :=
  ∀ (τ L : Type) [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L] [Algebra (FractionRing (MvPolynomial τ ℚ)) L]
    [IsScalarTower (MvPolynomial τ ℚ) (FractionRing (MvPolynomial τ ℚ)) L]
    [FiniteDimensional (FractionRing (MvPolynomial τ ℚ)) L] (O : Subalgebra (MvPolynomial τ ℚ) L)
    (D : MvPolynomial τ ℚ), O.toSubmodule.FG → D ≠ 0 → (∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → D • x ∈ O) → P τ L O D

def denominator_submodule_mem_criterion : Prop := polynomial_subalgebra_condition fun τ L _ _ _ _ O D => ∀ x ∈ O, x ∈ denominator_submodule O D ↔ ∀ z ∈ O, ∀ i,
  ∃ c : MvPolynomial τ ℚ, Algebra.trace (FractionRing (MvPolynomial τ ℚ)) L (x * z) * algebraMap _ _ (pderiv i D) =
    algebraMap _ _ (D * c)

def exists_finite_overalgebra_with_integrality_test : Prop := polynomial_subalgebra_condition fun τ L _ _ _ _ O D => ∃ O' : Subalgebra (MvPolynomial τ ℚ) L,
  (O' : Set L) = root_relation_subgroup (denominator_submodule O D) ∧ O ≤ O' ∧ O'.toSubmodule.FG ∧
    (polynomial_submodule_integrality_condition O.toSubmodule → polynomial_submodule_integrality_condition O'.toSubmodule) ∧
    (O' ≤ O → ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → x ∈ O)

def integral_field_extension_condition_1 : Prop := ∀ (τ L : Type) [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L] (δ : ℕ) (e : Fin δ → L)
  (D : MvPolynomial τ ℚ) (M : ℕ → Submodule (MvPolynomial τ ℚ) L), Function.Injective (algebraMap (MvPolynomial τ ℚ) L) →
  LinearIndependent (MvPolynomial τ ℚ) e → D ≠ 0 → Monotone M → (∀ i, e i ∈ M 0) → (∀ j, polynomial_submodule_integrality_condition (M j)) →
  (∀ j, ∀ x ∈ M j, D • x ∈ Submodule.span (MvPolynomial τ ℚ) (Set.range e)) → ∃ j ≤ δ * D.totalDegree, M (j + 1) ≤ M j

def intermediate_field_integrality : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (z : Fin g → E.K) (D : MvPolynomial E.τ ℤ) (O : Subring E.K),
  E.Inv_100 g z → Bounded_1 g D → D ≠ 0 → (O : Set E.K) = Submodule.span (rat_adjoin_range E.y) (Set.range z) →
  (∀ x ∈ gen (Sum.elim E.y z), IsIntegral (rat_adjoin_range E.y) x → aeval E.y D * x ∈ O) →
  ∃ z' : Fin (G g) → E.K, E.Inv_100 (G g) z' ∧ (Submodule.span (rat_adjoin_range E.y) (Set.range z') : Set E.K) =
    root_relation_subgroup {x | x ∈ O ∧ ∃ n : ℕ, ∃ y ∈ O, x ^ n = aeval E.y D * y}

def ValuationRingParametrization : Prop := RankOneRootRelations G ∧ EquivariantVectorCovectorFamily G ∧ integral_field_extension_condition_2 G ∧ smooth_at_level_of_formally_smooth G ∧ integral_field_comparison G ∧ field_extension_type G

def CommonModulusApproximation_1 : Prop := Pol_100.EquivariantRadialContraction G ∧ Pol_100.siegel_family_integral_extension_condition G

def bounded_linear_noether_normalization_1 : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
  (z : ι → E.K), E.Inv_100 g c → E.Inv_100 g z → ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), (∀ k i, (ℓ k i).natAbs ≤ G g) ∧
    E.Inv_100 (G g) (fun k => ∑ i, ℓ k i * z i) ∧ AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
    ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)

def intermediate_field_lifting : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
  (w : ι → E.K), E.Inv_100 g c → E.Inv_100 g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ n : ι → ℤ,
    (∀ l, (n l).natAbs ≤ G g) ∧ ∀ l, w l ∈ IntermediateField.adjoin (gen c) {∑ i, (n i : E.K) * w i}

def integral_descent_condition : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (q : MvPolynomial E.τ ℤ), card E.τ ≤ g →
  Alg_102 g E.y (aeval E.y q) → Bounded_1 (G g) q

def integral_extension_of_theta_locus_1 : Prop := ∀ G G', theta_locus_at 1 G G' → Pol_100.integral_subfield_condition_1 G → Pol_100.integral_field_extension_condition_3 G → bounded_linear_noether_normalization_1 G'
def intermediate_field_lifting_of_adapted_family : Prop := ∀ G G', Lift G G' → Pol_100.is_adapted_family G → Pol_100.integral_field_extension_condition_3 G → intermediate_field_lifting G'
def integral_lifting_condition_1 : Prop := ∀ G G', Lift G G' → integral_descent_condition G'
def is_defined_over_subfield : Prop := ∀ G G', Lift G G' → CommonModulusApproximation_1 G → bounded_linear_noether_normalization_1 G → intermediate_field_lifting G → integral_descent_condition G →
  exponent_growth_condition G'
def rank_one_root_relations_of_jet_growth : Prop := ∀ G G', Lift G G' → polynomial_jet_compatibility G → exponent_growth_condition G → RankOneRootRelations G'
def point_coordinates_of_common_modulus_lift : Prop := ∀ G G', Lift G G' → CommonModulusApproximation_1 G → affine_ratio_cover_point_coordinates G'
def integral_descent_condition_4 : Prop := ∀ G G', Lift G G' → polynomial_jet_compatibility G → RankOneRootRelations G → affine_ratio_cover_point_coordinates G → EquivariantVectorCovectorFamily G'
def integral_growth_transfer : Prop := ∀ G G', Lift G G' → polynomial_jet_compatibility G → RankOneRootRelations G → affine_ratio_cover_point_coordinates G → integral_field_extension_condition_2 G'
def lift_integrality_of_rank_one_root_relations : Prop := ∀ G G', Lift G G' → polynomial_jet_compatibility G → RankOneRootRelations G → smooth_at_level_of_formally_smooth G'
def lift_integrality_of_polynomial_system : Prop := ∀ G G', Lift G G' → affine_ratio_polynomial_system_condition G → irreducibility_under_root_specialization G'
def lift_field_comparison_of_equivariant_family : Prop := ∀ G G', Lift G G' → CommonModulusApproximation_1 G → polynomial_jet_compatibility G → exponent_growth_condition G → RankOneRootRelations G → EquivariantVectorCovectorFamily G →
  irreducibility_under_root_specialization G → integral_field_comparison G'
def lift_integrality_of_modulus_approximation : Prop := denominator_submodule_mem_criterion → ∀ G G', Lift G G' → CommonModulusApproximation_1 G → integral_field_extension_condition_2 G → intermediate_field_integrality G'
def field_extension_type_of_theta_locus : Prop := exists_finite_overalgebra_with_integrality_test → integral_field_extension_condition_1 → ∀ G G', theta_locus_at 1 G G' → CommonModulusApproximation_1 G → exponent_growth_condition G → intermediate_field_integrality G →
  field_extension_type G'

def projective_image_extension_degree_bound : ℕ → ℕ := jump_1^[6] fun b => (b + 2) ^ (b + 2)

def GrowthDualityHypotheses : Prop := polynomial_matrix_bound_of_total_degree ∧ Num_100 projective_image_extension_degree_bound ∧ Computable projective_image_extension_degree_bound ∧ (∀ g, projective_image_extension_degree_bound g ≤ ack 11 (g + 5)) ∧
  StableLiftFamily projective_image_extension_degree_bound fun G => CommonModulusApproximation_1 G ∧ polynomial_jet_compatibility G ∧ ValuationRingParametrization G

end w_arith.number_field_absolute_value_condition_33
