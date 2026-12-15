import P.ValuativeRankOneBounds_M26280

noncomputable section
namespace w_arith.FixedDegree_1.PolynomialSubstitution_12
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

abbrev polynomial_index_family (s r : ℕ) (φ : Type) : Type :=
  (Fin s ⊕ Fin r) ⊕ ((Fin s ⊕ Fin r) × Fin s) ⊕ Bool ⊕ Unit ⊕
    (Fin (s + 1) × φ × (Fin (s + r) × Fin (s + r))) ⊕ (Fin (s + 1) × φ × Fin (s + r))

abbrev Poly (γ : Type) (s r : ℕ) (φ : Type) : Type := MvPolynomial (γ ⊕ polynomial_index_family s r φ) ℤ

abbrev polynomial_variable_type_1 (s r : ℕ) (φ : Type) : Type :=
  (Fin s ⊕ Fin r) ⊕ Bool ⊕ Unit ⊕ Fin (s + 1) ⊕ (Fin (s + 1) × φ × Fin (s + r)) ⊕ Unit

variable {s r : ℕ} {φ γ : Type}

def exists_geometric_bound_of_generators (l : Fin s ⊕ Fin r) : Poly γ s r φ := X (.inr (.inl l))
def distance_sq_extrapolation_bound (l : Fin s ⊕ Fin r) (k : Fin s) : Poly γ s r φ := X (.inr (.inr (.inl (l, k))))
def eventually_norm_sub_fderiv_le_second_variable (a : Bool) : Poly γ s r φ := X (.inr (.inr (.inr (.inl a))))
def size (a : Bool) : Poly γ s r φ := if a then X (.inr (.inr (.inr (.inr (.inl ()))))) else 1
def matrix_entry_poly (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)) : Poly γ s r φ :=
  if q.1 ≤ q.2 then X (.inr (.inr (.inr (.inr (.inr (.inl (j, f, q))))))) else 0
def split_coordinate_poly (P : SplitIndexSystem s r φ) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) : Poly γ s r φ :=
  if (P.shape f).kind = 1 then X (.inr (.inr (.inr (.inr (.inr (.inr (j, f, i))))))) else 0

def polynomial_level_representation : WeightedLevelRepresentation s r φ (Poly γ s r φ) :=
  ⟨exists_geometric_bound_of_generators, distance_sq_extrapolation_bound, eventually_norm_sub_fderiv_le_second_variable, size, 0, 0, 0, matrix_entry_poly, 0⟩

def split_index_polynomial_1 (P : SplitIndexSystem s r φ) (j : ℕ) : Poly γ s r φ :=
  ((P.valuation_comparison_of_linear_forms (polynomial_level_representation (γ := γ)) j).submatrix finSumFinEquiv.symm id).det

def etale_jacobian_matrix (𝓛 : PointedFieldExtension (Fin s) r) : Poly 𝓛.γ s r φ :=
  rename (Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b)))
    (complement_jacobian fun i => rename (Equiv.sumAssoc _ _ _).symm (𝓛.ρ i))

def split_index_polynomial (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r) : polynomial_variable_type_1 s r φ → Poly 𝓛.γ s r φ :=
  Sum.elim exists_geometric_bound_of_generators <| Sum.elim eventually_norm_sub_fderiv_le_second_variable <| Sum.elim (fun _ => size true) <|
    Sum.elim (fun j => split_index_polynomial_1 P j) <| Sum.elim (fun q => matrix_entry_poly q.1 q.2.1 (q.2.2, q.2.2))
      fun _ => etale_jacobian_matrix 𝓛

def place_degree_bound (g : ℕ) : ℕ := 3 * (g + 2) ^ 2

def exists_denominator_of_polynomial_relation [Fintype φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r) (g : ℕ) : Poly 𝓛.γ s r φ :=
  ∏ i, split_index_polynomial P 𝓛 i ^ place_degree_bound g

def exists_affine_germ_fraction [Fintype φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r) (g : ℕ) (k : polynomial_variable_type_1 s r φ → ℕ)
    (a : Poly 𝓛.γ s r φ) : Poly 𝓛.γ s r φ :=
  a * ∏ i, split_index_polynomial P 𝓛 i ^ (place_degree_bound g - k i)

instance decidable_eq_polynomial_variable [DecidableEq φ] : DecidableEq (polynomial_variable_type_1 s r φ) :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance inferInstance))

instance decidable_eq_polynomial_index [DecidableEq φ] : DecidableEq (polynomial_index_family s r φ) :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ inferInstance inferInstance))))

section polynomial_bound_data_1
variable [DecidableEq φ]
def parametrization_of_codim_one (i : polynomial_variable_type_1 s r φ) (n : ℕ) : polynomial_variable_type_1 s r φ → ℕ := fun i' => if i' = i then n else 0
def branch_index (a : Bool) : polynomial_variable_type_1 s r φ := .inr (.inl a)
def distinguished_variable : polynomial_variable_type_1 s r φ := .inr (.inr (.inl ()))
def ambient_index (l : Fin s ⊕ Fin r) : polynomial_variable_type_1 s r φ := .inl l
def level_variable (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) : polynomial_variable_type_1 s r φ :=
  .inr (.inr (.inr (.inr (.inl (j, f, i)))))
end polynomial_bound_data_1

section Values
variable [Fintype φ] [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r) (D W T e t g : ℕ)

def source_coordinate_polynomial (f : φ) (l : Fin s ⊕ Fin r) : Poly 𝓛.γ s r φ :=
  exists_geometric_bound_of_generators l * eventually_norm_sub_fderiv_le_second_variable (P.shape f).real ^ (-(P.shape f).e l).toNat
def target_coordinate_polynomial (f : φ) (l : Fin s ⊕ Fin r) : Poly 𝓛.γ s r φ :=
  eventually_norm_sub_fderiv_le_second_variable (P.shape f).real ^ ((if (P.shape f).kind = 2 then 1 else 0) + ((P.shape f).e l).toNat)
def infinite_place_theta_matrix (j : Fin (s + 1)) (f : φ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) (Poly 𝓛.γ s r φ) :=
  fun l k => eventually_norm_sub_fderiv_le_second_variable (P.shape f).real * size (P.shape f).real ^ P.σ j k *
    P.valuation_comparison_of_linear_forms (polynomial_level_representation (γ := 𝓛.γ)) j l k
def polynomial_block_matrix (j : Fin (s + 1)) (f : φ) : Matrix (Fin (s + r)) (Fin (s + r)) (Poly 𝓛.γ s r φ) :=
  Matrix.of fun i k => matrix_entry_poly j f (i, k)
def split_index_coordinate_polynomial (j : Fin (s + 1)) (f : φ) (l : Fin s ⊕ Fin r) (i : Fin (s + r)) : Poly 𝓛.γ s r φ :=
  (infinite_place_theta_matrix P 𝓛 j f * (polynomial_block_matrix 𝓛 j f).adjugate) l i -
    ((P.shape f).e l : Poly 𝓛.γ s r φ) * split_coordinate_poly P j f i * ∏ i', matrix_entry_poly j f (i', i')
def coordinate_poly_1 (j : Fin (s + 1)) (f : φ) : Poly 𝓛.γ s r φ :=
  (∏ l, exists_geometric_bound_of_generators l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val, matrix_entry_poly j f (i, i)) ^ (T - 2 * P.y j - 1)
def parameter_polynomial (f : φ) : Poly 𝓛.γ s r φ :=
  exists_geometric_bound_of_generators P.l₁ ^ (if 0 ≤ (P.shape f).e P.l₁ then e + t else e)
def coordinate_exponent_1 (j : Fin (s + 1)) (f : φ) : polynomial_variable_type_1 s r φ → ℕ :=
  parametrization_of_codim_one (branch_index (P.shape f).real) 1 + ∑ i, parametrization_of_codim_one (level_variable j f i) 1
def variable_exponent (j : Fin (s + 1)) (f : φ) : polynomial_variable_type_1 s r φ → ℕ :=
  parametrization_of_codim_one (branch_index (P.shape f).real) ((P.shape f).coordinate_pow_mem_of_homogeneous_system D W) +
    if (P.shape f).real then parametrization_of_codim_one distinguished_variable (P.G j) else 0

def variable_substitution_1 (j : Fin (s + 1)) (f : φ) : PolynomialVariable s r → Poly 𝓛.γ s r φ :=
  let fr := exists_affine_germ_fraction P 𝓛 g
  let κ := P.shape f
  Sum.elim (Sum.elim (Sum.elim
    (fun o => o.elim (fr 0 (eventually_norm_sub_fderiv_le_second_variable κ.real)) fun l => fr (parametrization_of_codim_one (branch_index κ.real) (κ.e l).toNat)
      (source_coordinate_polynomial P 𝓛 f l))
    (fun l => fr (parametrization_of_codim_one (ambient_index l) 1 + parametrization_of_codim_one (branch_index κ.real) (-κ.e l).toNat) (target_coordinate_polynomial P 𝓛 f l)))
    (fun q => q.1.elim (fr 0 (split_coordinate_poly P j f q.2)) fun l => fr (coordinate_exponent_1 P j f) (split_index_coordinate_polynomial P 𝓛 j f l q.2)))
    fun o => o.elim (fr 0 (size κ.real)) fun q => fr 0 (matrix_entry_poly j f q)

def option_coordinate_poly (o : Option (Fin (s + 1))) (f : φ) : Poly 𝓛.γ s r φ :=
  o.elim (exists_affine_germ_fraction P 𝓛 g 0 (parameter_polynomial P 𝓛 e t f)) fun j =>
    exists_affine_germ_fraction P 𝓛 g (variable_exponent P D W j f) (coordinate_poly_1 P 𝓛 D T j f)

open Classical in
def universal_bounded_polynomial (i : Fin r × Option (Fin s)) : Poly 𝓛.γ s r φ :=
  i.2.elim (rename (Sum.map id Sum.inl) (𝓛.ρ i.1)) fun a =>
    ∑ l, rename (Sum.map id Sum.inl) (pderiv (.inr l) (𝓛.ρ i.1)) * (exists_geometric_bound_of_generators l * distance_sq_extrapolation_bound l a)

def finite_family_of_curried_bounds : Int_103 𝓛.γ (polynomial_index_family s r φ) (PolynomialVariable s r) φ (Option (Fin (s + 1))) (Fin r × Option (Fin s)) :=
  ⟨exists_denominator_of_polynomial_relation P 𝓛 g, fun o f => variable_substitution_1 P 𝓛 g (o.getD 0) f, fun o f => option_coordinate_poly P 𝓛 D W T e t g o f,
    universal_bounded_polynomial 𝓛⟩

def weighted_level_of_coordinates {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R) (E : R) : WeightedLevelRepresentation s r φ R :=
  let ev := eval_nested_mv_polynomial c x
  ⟨fun l => ev (exists_geometric_bound_of_generators l), fun l k => ev (distance_sq_extrapolation_bound l k), fun a => ev (eventually_norm_sub_fderiv_le_second_variable a), fun a => ev (size a),
    fun f l => E * ev (variable_substitution_1 P 𝓛 g 0 f (.inl (.inl (.inl (some l))))),
    fun f l => E * ev (variable_substitution_1 P 𝓛 g 0 f (.inl (.inl (.inr l)))),
    fun j f q => E * ev (variable_substitution_1 P 𝓛 g j f (.inl (.inr q))),
    fun j f q => ev (matrix_entry_poly j f q), fun o f => E * ev (option_coordinate_poly P 𝓛 D W T e t g o f)⟩
end Values

def filtered_witt_construction {F : Type} (z : WeightedLevelRepresentation s r φ F) : polynomial_index_family s r φ → F :=
  Sum.elim z.x <| Sum.elim (fun q => z.ν q.1 q.2) <| Sum.elim z.u <| Sum.elim (fun _ => z.v true) <|
    Sum.elim (fun q => z.b q.1 q.2.1 q.2.2) fun q => z.y q.1 q.2.1 (none, q.2.2)

end w_arith.FixedDegree_1.PolynomialSubstitution_12
