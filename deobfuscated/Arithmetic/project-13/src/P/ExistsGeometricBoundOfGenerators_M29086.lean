import P.ValuativeRankOneBounds_M81933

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
  (∏ l, exists_geometric_bound_of_generators l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val,
      matrix_entry_poly j f (i, i)) ^ (T - 2 * P.y j - 1)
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
    (fun l => fr (parametrization_of_codim_one (ambient_index l) 1 + parametrization_of_codim_one (branch_index κ.real) (-κ.e l).toNat)
        (target_coordinate_polynomial P 𝓛 f l)))
    (fun q => q.1.elim (fr 0 (split_coordinate_poly P j f q.2)) fun l =>
        fr (coordinate_exponent_1 P j f) (split_index_coordinate_polynomial P 𝓛 j f l q.2)))
    fun o => o.elim (fr 0 (size κ.real)) fun q => fr 0 (matrix_entry_poly j f q)

def option_coordinate_poly (o : Option (Fin (s + 1))) (f : φ) : Poly 𝓛.γ s r φ :=
  o.elim (exists_affine_germ_fraction P 𝓛 g 0 (parameter_polynomial P 𝓛 e t f)) fun j =>
    exists_affine_germ_fraction P 𝓛 g (variable_exponent P D W j f) (coordinate_poly_1 P 𝓛 D T j f)

open Classical in
def universal_bounded_polynomial (i : Fin r × Option (Fin s)) : Poly 𝓛.γ s r φ :=
  i.2.elim (rename (Sum.map id Sum.inl) (𝓛.ρ i.1)) fun a =>
    ∑ l, rename (Sum.map id Sum.inl) (pderiv (.inr l) (𝓛.ρ i.1)) * (exists_geometric_bound_of_generators l * distance_sq_extrapolation_bound l a)

def finite_family_of_curried_bounds : Int_103 𝓛.γ (polynomial_index_family s r φ) (PolynomialVariable s r) φ (Option (Fin (s + 1)))
    (Fin r × Option (Fin s)) :=
  ⟨exists_denominator_of_polynomial_relation P 𝓛 g, fun o f => variable_substitution_1 P 𝓛 g (o.getD 0) f, fun o f =>
      option_coordinate_poly P 𝓛 D W T e t g o f,
    universal_bounded_polynomial 𝓛⟩

def weighted_level_of_coordinates {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R) (E : R) :
    WeightedLevelRepresentation s r φ R :=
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

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open Fintype (card)

def split_system_bounds {s r : ℕ} {φ : Type} [Fintype φ] (D W T θ e t g : ℕ) (P : SplitIndexSystem s r φ)
    (𝓛 : PointedFieldExtension (Fin s) r) : Prop :=
  P.RankLevelSizeBounds W T θ g ∧ 𝓛.Pol_100 g ∧ s + r + D + W + T + e + t + card φ ≤ g

def split_system_polynomial_image_condition : Prop := ∀ (s r : ℕ) (φ : Type) [Fintype φ],
  card (polynomial_index_family s r φ) ≤ (card φ + 1) * (s + r + 2) ^ 3

def bounded_mul_prod_pow_sub : Prop := bombieri_lang_height_conjecture_1 → ∀ (σ ι : Type) [Fintype ι] (F : ι → MvPolynomial σ ℤ)
  (a : MvPolynomial σ ℤ) (N B b : ℕ) (k : ι → ℕ), Bounded_1 b a → (∀ i, Bounded_1 B (F i)) →
    Bounded_1 (b + card ι * (N * B)) (a * ∏ i, F i ^ (N - k i))

def quadratic_polynomial_bound : Prop := bombieri_lang_height_conjecture_1 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r), split_system_bounds D W T θ e t g P 𝓛 →
    ∀ i, Bounded_1 (3 * (g + 2) ^ 2) (split_index_polynomial P 𝓛 i)

def polynomial_divisibility_condition_2 : Prop := bombieri_lang_height_conjecture_1 → bounded_mul_prod_pow_sub → quadratic_polynomial_bound →
  ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r),
    split_system_bounds D W T θ e t g P 𝓛 → Bounded_1 ((g + 2) ^ 20) (exists_denominator_of_polynomial_relation P 𝓛 g) ∧
      ∀ k a, Bounded_1 ((g + 2) ^ 4) a → Bounded_1 ((g + 2) ^ 20) (exists_affine_germ_fraction P 𝓛 g k a)

def auxiliary_complexity_bounds : Prop := bombieri_lang_height_conjecture_1 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r), split_system_bounds D W T θ e t g P 𝓛 →
    (∀ l : Fin s ⊕ Fin r, Bounded_1 ((g + 2) ^ 4) (exists_geometric_bound_of_generators (γ := 𝓛.γ) (φ := φ) l)) ∧
    (∀ (l : Fin s ⊕ Fin r) (k : Fin s), Bounded_1 ((g + 2) ^ 4) (distance_sq_extrapolation_bound (γ := 𝓛.γ) (φ := φ) l k)) ∧
    (∀ a, Bounded_1 ((g + 2) ^ 4) (eventually_norm_sub_fderiv_le_second_variable (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) ∧
    (∀ a, Bounded_1 ((g + 2) ^ 4) (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) ∧
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)),
        Bounded_1 ((g + 2) ^ 4) (matrix_entry_poly (γ := 𝓛.γ) j f q)) ∧
    (∀ j f i, Bounded_1 ((g + 2) ^ 4) (split_coordinate_poly (γ := 𝓛.γ) P j f i)) ∧
    (∀ f l, Bounded_1 ((g + 2) ^ 4) (source_coordinate_polynomial P 𝓛 f l)) ∧
    (∀ f l, Bounded_1 ((g + 2) ^ 4) (target_coordinate_polynomial P 𝓛 f l)) ∧ ∀ f,
        Bounded_1 ((g + 2) ^ 4) (parameter_polynomial P 𝓛 e t f)

def split_indexed_coordinate_poly_bound : Prop := bombieri_lang_height_conjecture_1 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r), split_system_bounds D W T θ e t g P 𝓛 →
    ∀ j f l i, Bounded_1 ((g + 2) ^ 4) (split_index_coordinate_polynomial P 𝓛 j f l i)

def coordinate_poly_bound_of_split_system : Prop := bombieri_lang_height_conjecture_1 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r), split_system_bounds D W T θ e t g P 𝓛 →
    ∀ j f, Bounded_1 ((g + 2) ^ 4) (coordinate_poly_1 P 𝓛 D T j f)

def coordinate_complexity_bound : Prop := bombieri_lang_height_conjecture_1 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r), split_system_bounds D W T θ e t g P 𝓛 →
    ∀ i, Bounded_1 ((g + 2) ^ 20) (universal_bounded_polynomial (φ := φ) 𝓛 i)

def substitution_and_option_coordinate_bounds : Prop := ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] [DecidableEq φ]
  (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r),
    (∀ k a, Bounded_1 ((g + 2) ^ 4) a → Bounded_1 ((g + 2) ^ 20) (exists_affine_germ_fraction P 𝓛 g k a)) →
    (∀ a, Bounded_1 ((g + 2) ^ 4) (eventually_norm_sub_fderiv_le_second_variable (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) →
    (∀ a, Bounded_1 ((g + 2) ^ 4) (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) →
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)),
        Bounded_1 ((g + 2) ^ 4) (matrix_entry_poly (γ := 𝓛.γ) j f q)) →
    (∀ j f i, Bounded_1 ((g + 2) ^ 4) (split_coordinate_poly (γ := 𝓛.γ) P j f i)) →
    (∀ f l, Bounded_1 ((g + 2) ^ 4) (source_coordinate_polynomial P 𝓛 f l)) →
    (∀ f l, Bounded_1 ((g + 2) ^ 4) (target_coordinate_polynomial P 𝓛 f l)) →
        (∀ f, Bounded_1 ((g + 2) ^ 4) (parameter_polynomial P 𝓛 e t f)) →
    (∀ j f l i, Bounded_1 ((g + 2) ^ 4) (split_index_coordinate_polynomial P 𝓛 j f l i)) →
    (∀ j f, Bounded_1 ((g + 2) ^ 4) (coordinate_poly_1 P 𝓛 D T j f)) →
    (∀ j f i, Bounded_1 ((g + 2) ^ 20) (variable_substitution_1 P 𝓛 g j f i)) ∧
      ∀ o f, Bounded_1 ((g + 2) ^ 20) (option_coordinate_poly P 𝓛 D W T e t g o f)

def multivariate_polynomial_condition_21 : Prop := ∀ (R : Type) [CommRing R] (ι : Type) [Fintype ι] (F : ι → R) (N : ℕ)
  (k : ι → ℕ) (E a : R), (∀ i, k i ≤ N) → E * ∏ i, F i ^ N = 1 →
    E * (a * ∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i = a

def split_system_coefficient_condition : Prop := ∀ (s r : ℕ) (φ γ R : Type) [CommRing R] (P : SplitIndexSystem s r φ) (c : γ → R)
  (x : polynomial_index_family s r φ → R) (z : WeightedLevelRepresentation s r φ R), (∀ l k, z.ν l k = eval_nested_mv_polynomial c x (distance_sq_extrapolation_bound l k)) →
    (∀ j l k, eval_nested_mv_polynomial c x (P.valuation_comparison_of_linear_forms (polynomial_level_representation (γ := γ)) j l k) = P.valuation_comparison_of_linear_forms z j l k) ∧
      ∀ j, eval_nested_mv_polynomial c x (split_index_polynomial_1 (γ := γ) P j) = ((P.valuation_comparison_of_linear_forms z j).submatrix finSumFinEquiv.symm id).det

def univariate_reduction_1 : Prop := ∀ (s r : ℕ) (φ R : Type) [CommRing R] (𝓛 : PointedFieldExtension (Fin s) r)
  (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R),
    eval (fun l => eval_nested_mv_polynomial c x (exists_geometric_bound_of_generators l)) (complement_jacobian fun i => subst c (𝓛.ρ i)) =
      eval_nested_mv_polynomial c x (etale_jacobian_matrix (φ := φ) 𝓛)

def univariate_specialization_condition : Prop := ∀ (s r : ℕ) (φ R : Type) [CommRing R] (𝓛 : PointedFieldExtension (Fin s) r)
  (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R) (z : WeightedLevelRepresentation s r φ R), (∀ l, z.x l = eval_nested_mv_polynomial c x (exists_geometric_bound_of_generators l)) →
    (∀ l k, z.ν l k = eval_nested_mv_polynomial c x (distance_sq_extrapolation_bound l k)) →
      ∀ i, witt_constraint_polynomials (fun i => subst c (𝓛.ρ i)) z i = eval_nested_mv_polynomial c x (universal_bounded_polynomial (φ := φ) 𝓛 i)

def auxiliary_scalar_identities : Prop := multivariate_polynomial_condition_21 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r), split_system_bounds D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R) (E : R),
    eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) * E = 1 → let z := weighted_level_of_coordinates P 𝓛 D W T e t g c x E
    z.v false = 1 ∧ ∀ f, let κ := P.shape f; let u := z.u κ.real
      (∀ l, z.x l * u ^ (-κ.e l).toNat = u ^ (κ.e l).toNat * z.u' f l ∧
        z.t f l * z.u' f l = u ^ if κ.kind = 2 then 1 else 0) ∧
      z.β none f = z.x P.l₁ ^ (if 0 ≤ κ.e P.l₁ then e + t else e)

def weighted_row_factorization : Prop := multivariate_polynomial_condition_21 → split_system_coefficient_condition → ∀ (s r D W T θ e t g : ℕ) (φ : Type)
  [Fintype φ] [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r),
      split_system_bounds D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R) (E : R),
    eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) * E = 1 → let z := weighted_level_of_coordinates P 𝓛 D W T e t g c x E
    ∀ f (j : Fin (s + 1)), let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
      (κ.kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) ∧ (∀ q, q.2 < q.1 → z.b j f q = 0) ∧
      ∀ l k, u * v ^ P.σ j k * P.valuation_comparison_of_linear_forms z j l k =
        ∑ i, (u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)) * z.b j f (i, k)

def polynomial_composition_condition_2 : Prop := multivariate_polynomial_condition_21 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r), split_system_bounds D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R) (E : R),
    eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) * E = 1 → let z := weighted_level_of_coordinates P 𝓛 D W T e t g c x E
    ∀ f (j : Fin (s + 1)), let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
      z.β (some j) f * u ^ κ.coordinate_pow_mem_of_homogeneous_system D W * v ^ P.G j =
        (∏ l, z.x l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val,
            z.b j f (i, i)) ^ (T - 2 * P.y j - 1)

def specialization_preserves_constraints : Prop := multivariate_polynomial_condition_21 → split_system_coefficient_condition → univariate_reduction_1 → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r),
  split_system_bounds D W T θ e t g P 𝓛 →
  (∀ k a, Bounded_1 ((g + 2) ^ 4) a → Bounded_1 ((g + 2) ^ 20) (exists_affine_germ_fraction P 𝓛 g k a)) →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R) (E : R),
    eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) * E = 1 →
    let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ polynomial_index_family s r φ) ℤ,
      A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * eval_nested_mv_polynomial c x A
    let q' := fun a : R => q a ∧ ∃ a', a * a' = 1 ∧ q a'
    let z := weighted_level_of_coordinates P 𝓛 D W T e t g c x E
    P.ScaleSeparationBounds z q' ∧ q' (eval z.x (complement_jacobian fun i => subst c (𝓛.ρ i)))

def weighted_level_bounded_degree_representation : Prop := multivariate_polynomial_condition_21 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r), split_system_bounds D W T θ e t g P 𝓛 →
  (∀ k a, Bounded_1 ((g + 2) ^ 4) a → Bounded_1 ((g + 2) ^ 20) (exists_affine_germ_fraction P 𝓛 g k a)) →
  (∀ j f i, Bounded_1 ((g + 2) ^ 20) (variable_substitution_1 P 𝓛 g j f i)) →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R) (E : R),
    eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) * E = 1 →
    let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ polynomial_index_family s r φ) ℤ,
      A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * eval_nested_mv_polynomial c x A
    P.absolute_value_predicate_condition (weighted_level_of_coordinates P 𝓛 D W T e t g c x E) q

def scaled_coordinate_evaluation : Prop := multivariate_polynomial_condition_21 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r), split_system_bounds D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : polynomial_index_family s r φ → R) (E : R),
    eval_nested_mv_polynomial c x (exists_denominator_of_polynomial_relation P 𝓛 g) * E = 1 → let z := weighted_level_of_coordinates P 𝓛 D W T e t g c x E
    ∀ (j : Option (Fin (s + 1))) f, z.β j f = E * eval_nested_mv_polynomial c x (option_coordinate_poly P 𝓛 D W T e t g j f) ∧
      ∀ i, P.eval2_pderiv_sum_smul_map z j f i = E * eval_nested_mv_polynomial c x (variable_substitution_1 P 𝓛 g (j.getD 0) f i)

def filtered_witt_construction_satisfies_predicate : Prop := ∀ (s r : ℕ) (φ F : Type) [Field F] (P : SplitIndexSystem s r φ) (z : WeightedLevelRepresentation s r φ F)
  (q : F → Prop), P.absolute_value_predicate_condition z q → ∀ l, q (filtered_witt_construction z l)

def subst_eval_nonvanishing_condition : Prop := split_system_coefficient_condition → univariate_reduction_1 → ∀ (s r D W T θ e t g : ℕ) (φ : Type)
  [Fintype φ] [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r),
      split_system_bounds D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : WeightedLevelRepresentation s r φ F), P.ScaleSeparationBounds z (· ≠ 0) →
    eval z.x (complement_jacobian fun i => subst c (𝓛.ρ i)) ≠ 0 → eval_nested_mv_polynomial c (filtered_witt_construction z) (exists_denominator_of_polynomial_relation P 𝓛 g) ≠ 0

def normalized_evaluation_identities : Prop := multivariate_polynomial_condition_21 → split_system_coefficient_condition → univariate_reduction_1 → subst_eval_nonvanishing_condition →
    ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r),
  split_system_bounds D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : WeightedLevelRepresentation s r φ F), P.AuxiliarySizeBounds z D W T e t →
      P.ScaleSeparationBounds z (· ≠ 0) →
    eval z.x (complement_jacobian fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := eval_nested_mv_polynomial c (filtered_witt_construction z); let δ := ev (exists_denominator_of_polynomial_relation P 𝓛 g)
    ∀ (j : Fin (s + 1)) f,
      (∀ o, ev (variable_substitution_1 P 𝓛 g j f (.inl (.inl (.inl o)))) / δ =
          P.eval2_pderiv_sum_smul_map z j f (.inl (.inl (.inl o)))) ∧
      (∀ l, ev (variable_substitution_1 P 𝓛 g j f (.inl (.inl (.inr l)))) / δ =
          P.eval2_pderiv_sum_smul_map z j f (.inl (.inl (.inr l)))) ∧
      (∀ i, ev (variable_substitution_1 P 𝓛 g j f (.inl (.inr (none, i)))) / δ =
          P.eval2_pderiv_sum_smul_map z j f (.inl (.inr (none, i)))) ∧
      (∀ o, ev (variable_substitution_1 P 𝓛 g j f (.inr o)) / δ = P.eval2_pderiv_sum_smul_map z j f (.inr o)) ∧
      ∀ o, ev (option_coordinate_poly P 𝓛 D W T e t g o f) / δ = z.β o f

def variable_substitution_eval_div_eq_coordinate : Prop := multivariate_polynomial_condition_21 → split_system_coefficient_condition → univariate_reduction_1 → subst_eval_nonvanishing_condition →
    ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : SplitIndexSystem s r φ) (𝓛 : PointedFieldExtension (Fin s) r),
  split_system_bounds D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : WeightedLevelRepresentation s r φ F), P.AuxiliarySizeBounds z D W T e t →
      P.ScaleSeparationBounds z (· ≠ 0) →
    eval z.x (complement_jacobian fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := eval_nested_mv_polynomial c (filtered_witt_construction z); let δ := ev (exists_denominator_of_polynomial_relation P 𝓛 g)
    ∀ (j : Fin (s + 1)) f l i, ev (variable_substitution_1 P 𝓛 g j f (.inl (.inr (some l, i)))) / δ =
      z.y j f (some l, i)

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12

theorem polynomial_reduction_of_bounds (hcard : split_system_polynomial_image_condition) (hfb : bounded_mul_prod_pow_sub)
    (valuation_polynomial_data : quadratic_polynomial_bound) (hdb : polynomial_divisibility_condition_2) (hln : auxiliary_complexity_bounds)
    (uniform_point_valuation_bound : split_indexed_coordinate_poly_bound) (hgn : coordinate_poly_bound_of_split_system) (computability_principle_3 : coordinate_complexity_bound) (h_loc_19195 : substitution_and_option_coordinate_bounds)
    (hfe : multivariate_polynomial_condition_21) (hfr : split_system_coefficient_condition) (h_le_7686 : univariate_reduction_1) (twisted_real_part_cosine_bound : univariate_specialization_condition)
    (hul : auxiliary_scalar_identities) (huf : weighted_row_factorization) (h_loc_1141 : polynomial_composition_condition_2)
    (h_ne_zero_489 : specialization_preserves_constraints) (h_loc_5603 : weighted_level_bounded_degree_representation) (h_loc_23147 : scaled_coordinate_evaluation) (hfp : filtered_witt_construction_satisfies_predicate)
    (hfd : subst_eval_nonvanishing_condition) (hfl : normalized_evaluation_identities) (hfc : variable_substitution_eval_div_eq_coordinate) : absolute_value_condition_of_height_conjecture := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hN hS hg
  classical
  have h_loc_4613 : split_system_bounds D W T θ e t g P 𝓛 := ⟨hN, hS, hg⟩
  obtain ⟨hD, h_loc_19293⟩ := hdb hL hfb valuation_polynomial_data s r D W T θ e t g φ P 𝓛 h_loc_4613
  obtain ⟨-, -, hu, wed_100, h_loc_16003, h_loc_1568, hloc, hinv, product_index_transfer⟩ := hln hL s r D W T θ e t g φ P 𝓛 h_loc_4613
  obtain ⟨h_loc_576, h_loc_4271⟩ := h_loc_19195 s r D W T θ e t g φ P 𝓛 h_loc_19293 hu wed_100 h_loc_16003 h_loc_1568 hloc hinv product_index_transfer
    (uniform_point_valuation_bound hL s r D W T θ e t g φ P 𝓛 h_loc_4613) (hgn hL s r D W T θ e t g φ P 𝓛 h_loc_4613)
  refine ⟨polynomial_index_family s r φ, inferInstance, finite_family_of_curried_bounds P 𝓛 D W T e t g, hcard s r φ,
    ⟨hD, fun j f i => h_loc_576 _ _ _, fun j f => h_loc_4271 _ _, computability_principle_3 hL s r D W T θ e t g φ P 𝓛 h_loc_4613⟩,
    ?_, ?_⟩
  · intro R _ c x E hE q q'
    have hl := hul hfe s r D W T θ e t g φ P 𝓛 h_loc_4613 R c x E hE
    have hf := huf hfe hfr s r D W T θ e t g φ P 𝓛 h_loc_4613 R c x E hE
    have h_loc_9990 := h_loc_1141 hfe s r D W T θ e t g φ P 𝓛 h_loc_4613 R c x E hE
    have hu' := h_ne_zero_489 hfe hfr h_le_7686 s r D W T θ e t g φ P 𝓛 h_loc_4613 h_loc_19293 R c x E hE
    refine ⟨weighted_level_of_coordinates P 𝓛 D W T e t g c x E,
      ⟨hl.1, fun f => ⟨(hl.2 f).1, (hl.2 f).2, fun j => ⟨(hf f j).1, (hf f j).2.1, (hf f j).2.2,
        h_loc_9990 f j⟩⟩⟩, hu'.1, hu'.2,
      h_loc_5603 hfe s r D W T θ e t g φ P 𝓛 h_loc_4613 h_loc_19293 h_loc_576 R c x E hE,
      h_loc_23147 hfe s r D W T θ e t g φ P 𝓛 h_loc_4613 R c x E hE,
      twisted_real_part_cosine_bound s r φ R 𝓛 c x _ (fun _ => rfl) (fun _ _ => rfl)⟩
  · intro F _ c z q hF hU blo_104 hE
    have hδ := hfd hfr h_le_7686 s r D W T θ e t g φ P 𝓛 h_loc_4613 F c z hU blo_104
    have h_loc_12753 := hfl hfe hfr h_le_7686 hfd s r D W T θ e t g φ P 𝓛 h_loc_4613 F c z hF hU blo_104
    have hcol := hfc hfe hfr h_le_7686 hfd s r D W T θ e t g φ P 𝓛 h_loc_4613 F c z hF hU blo_104
    refine ⟨filtered_witt_construction z, hfp s r φ F P z q hE, hδ, fun j f => ⟨(h_loc_12753 (j.getD 0) f).2.2.2.2 j, ?_⟩,
      fun i => (twisted_real_part_cosine_bound s r φ F 𝓛 c (filtered_witt_construction z) z (fun l => ?_) (fun l k => ?_) i).symm⟩
    · rintro (((o | l) | ⟨_ | l, i⟩) | o)
      · exact (h_loc_12753 (j.getD 0) f).1 o
      · exact (h_loc_12753 (j.getD 0) f).2.1 l
      · exact (h_loc_12753 (j.getD 0) f).2.2.1 i
      · exact hcol (j.getD 0) f l i
      · exact (h_loc_12753 (j.getD 0) f).2.2.2.1 o
    · simp [exists_geometric_bound_of_generators, filtered_witt_construction, eval_nested_mv_polynomial]
    · simp [distance_sq_extrapolation_bound, filtered_witt_construction, eval_nested_mv_polynomial]

end w_arith.FixedDegree_1

end
