module
public import P.PolynomialFamilyTransform_M80980
public import P.AnalyticGroupCoordinatesAtOne_M09964

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

structure ValuativeRankOneBounds : Type 1 where
  g : ℕ
  two_le : 2 ≤ g
  Γ : Type
  [h_arg_9939 : Fintype Γ]
  base : Fin 2 → Γ
  FilteredRationalSection : Type
  [h_arg_9789 : Fintype FilteredRationalSection]
  wt : FilteredRationalSection → ℕ
  local_factor_pos : ∀ s, 0 < wt s
  s : Γ → Fin 3 → FilteredRationalSection
  weight_eq_four : ∀ c j, wt (s c j) = 4
  inf : Fin 2 → FilteredRationalSection
  weight_infinity : ∀ j, wt (inf j) = 40

attribute [instance] ValuativeRankOneBounds.h_arg_9939 ValuativeRankOneBounds.h_arg_9789

namespace ValuativeRankOneBounds

variable (σ : ValuativeRankOneBounds)

def eight_times_genus_sub_one : ℕ := 8 * σ.g - 8

abbrev subfield_degree_condition_holds_1 : σ.Γ := σ.base 0

section masked_coefficient_condition

variable {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.FilteredRationalSection → R[X][Y])

def polynomial_coordinate_value (c : σ.Γ) (d : ℕ) (q : R[X][Y]) : R[X][Y] :=
  polynomial_map_of_coefficients d q (N (σ.s c 0)) (N (σ.s c 1)) (N (σ.s c 2))

def bivariate_polynomial_1 (c : σ.Γ) : R[X][Y] :=
  σ.polynomial_coordinate_value N c (σ.eight_times_genus_sub_one - 1) (derivative (G c))

def bivariate_relation_1 (c : σ.Γ) : R[X][Y] :=
  scalar_extension_ternary (G σ.subfield_degree_condition_holds_1) (N (σ.s c 0)) (N (σ.s c 1))

def AffineChartSections (c : σ.Γ) (k : ℕ) (u u' : R[X][Y]) : Prop :=
  G σ.subfield_degree_condition_holds_1 ∣ u * (N (σ.s c 0) ^ (σ.eight_times_genus_sub_one + 2) * σ.bivariate_polynomial_1 G N c ^ σ.eight_times_genus_sub_one) ^ k -
    σ.polynomial_coordinate_value N c (k * σ.eight_times_genus_sub_one ^ 2) u' *
      (σ.bivariate_relation_1 G N c * derivative (G σ.subfield_degree_condition_holds_1) ^ (σ.eight_times_genus_sub_one - 1)) ^ k

def finite_polynomial_family_condition : Prop :=
  G σ.subfield_degree_condition_holds_1 ∣ N (σ.s (σ.base 1) 0) ^ 19 - (N (σ.inf 0) * N (σ.s σ.subfield_degree_condition_holds_1 0) ^ 9 +
    N (σ.inf 1) * (N (σ.s σ.subfield_degree_condition_holds_1 0) ^ 8 * derivative (G σ.subfield_degree_condition_holds_1) ^ (4 * σ.eight_times_genus_sub_one)))

end masked_coefficient_condition

inductive ChartCoefficientIndex : Type
  | eqn (c : σ.Γ) (q : degree_polynomial_data σ.eight_times_genus_sub_one)
  | num (c : σ.Γ) (s : σ.FilteredRationalSection) (q : degree_polynomial_data (σ.wt s * σ.eight_times_genus_sub_one ^ 2))
  | unit (c : σ.Γ) (q : degree_polynomial_data (σ.eight_times_genus_sub_one + 8))
  | cover (b : Fin 2) (j : Fin 3) (b' : Fin 2) (q : degree_polynomial_data (3 * σ.eight_times_genus_sub_one + 1))
  | irred (c : σ.Γ) (a : Fin (σ.eight_times_genus_sub_one + 1) × Fin (σ.eight_times_genus_sub_one - 1)) (q : degree_polynomial_data (4 * σ.eight_times_genus_sub_one))
  | nonzero (c : σ.Γ) (q : degree_polynomial_data (4 * σ.eight_times_genus_sub_one ^ 3))

instance : Finite σ.ChartCoefficientIndex := by
  have : ∀ d, Finite (degree_polynomial_data d) := fun _ => inferInstance
  have : Finite σ.Γ := inferInstance
  have : Finite σ.FilteredRationalSection := inferInstance
  have : ∀ n, Finite (Fin n) := inferInstance
  refine @Finite.of_equiv _ _ ?_ (proxy_equiv% σ.ChartCoefficientIndex)
  infer_instance

variable {σ} {R : Type} [CommRing R] (x : σ.ChartCoefficientIndex → R)

def exists_local_hypersurface_presentation (c : σ.Γ) : R[X][Y] := polynomial_bound_reindex fun q => x (.eqn c q)

def auxiliary_variable_polynomial_transform (c : σ.Γ) (s : σ.FilteredRationalSection) : R[X][Y] := coordinate_reindex_condition fun q => x (.num c s q)

abbrev section_polynomial (s : σ.FilteredRationalSection) : R[X][Y] := auxiliary_variable_polynomial_transform x σ.subfield_degree_condition_holds_1 s

abbrev padic_auxiliary_polynomial_1 : R[X][Y] := exists_local_hypersurface_presentation x σ.subfield_degree_condition_holds_1

def chart_bivariate_polynomial (c : σ.Γ) : R[X][Y] := coordinate_reindex_condition fun q => x (.unit c q)

def indexed_bivariate_entry (b : Fin 2) (j : Fin 3) (b' : Fin 2) : R[X][Y] := coordinate_reindex_condition fun q => x (.cover b j b' q)

structure Core : Prop where
  irred : ∀ c, coefficient_family_condition (fun a q => x (.irred c a q)) fun a =>
    scalar_extension_ternary (exists_local_hypersurface_presentation x c) (derivative (exists_local_hypersurface_presentation x c)) (indexed_bivariate_polynomial R σ.eight_times_genus_sub_one a) %ₘ exists_local_hypersurface_presentation x c
  unit : ∀ c, exists_local_hypersurface_presentation x c ∣
    auxiliary_variable_polynomial_transform x c (σ.s c 0) * chart_bivariate_polynomial x c - derivative (exists_local_hypersurface_presentation x c) ^ (4 * σ.eight_times_genus_sub_one + 1)
  nonzero : ∀ c, coefficient_family_condition (fun (_ : Unit) q => x (.nonzero c q)) fun _ =>
    (section_polynomial x (σ.s c 0) * σ.bivariate_polynomial_1 (exists_local_hypersurface_presentation x) (section_polynomial x) c) %ₘ padic_auxiliary_polynomial_1 x
  dvd_specialization_sub_const_mul : padic_auxiliary_polynomial_1 x ∣ section_polynomial x (σ.s σ.subfield_degree_condition_holds_1 1) - C X * section_polynomial x (σ.s σ.subfield_degree_condition_holds_1 0)
  invariant_siegel_family_mod : padic_auxiliary_polynomial_1 x ∣ section_polynomial x (σ.s σ.subfield_degree_condition_holds_1 2) - Y * section_polynomial x (σ.s σ.subfield_degree_condition_holds_1 0)
  eqn : ∀ c, padic_auxiliary_polynomial_1 x ∣ σ.polynomial_coordinate_value (section_polynomial x) c σ.eight_times_genus_sub_one (exists_local_hypersurface_presentation x c)
  transition : ∀ c s, σ.AffineChartSections (exists_local_hypersurface_presentation x) (section_polynomial x) c (σ.wt s) (section_polynomial x s) (auxiliary_variable_polynomial_transform x c s)
  cover : ∀ b j, padic_auxiliary_polynomial_1 x ∣ section_polynomial x (σ.s (σ.base b) j) ^ (4 * σ.eight_times_genus_sub_one + 1) -
    ∑ b', σ.polynomial_coordinate_value (section_polynomial x) (σ.base b') (3 * σ.eight_times_genus_sub_one + 1) (indexed_bivariate_entry x b j b') *
      (section_polynomial x (σ.s (σ.base b') 0) * σ.bivariate_polynomial_1 (exists_local_hypersurface_presentation x) (section_polynomial x) (σ.base b'))
  inf : σ.finite_polynomial_family_condition (exists_local_hypersurface_presentation x) (section_polynomial x)

def independent_embedding_ranges {α : Type} [DecidableEq α] {d : ℕ} (f : α → σ.FilteredRationalSection) (L : α → degree_polynomial_data d → R) : Prop :=
  coefficient_family_condition L fun a => section_polynomial x (f a) %ₘ padic_auxiliary_polynomial_1 x

end ValuativeRankOneBounds

structure PolynomialDegreeParameters (σ : ValuativeRankOneBounds) : Type where
  r : ℕ
  d : ℕ
  d_pos : 0 < d
  m : ℕ
  M : ℕ
  eta : σ.FilteredRationalSection
  index_succ : σ.wt eta + 1 = 4 * m
  top : Fin r → Fin (σ.eight_times_genus_sub_one * d) → σ.FilteredRationalSection
  bot : Fin r → Fin (σ.eight_times_genus_sub_one * d) → σ.FilteredRationalSection
  eq_zero_of_weight_gt_bound : ∀ i e, σ.wt (bot i e) = σ.wt (top i e) + (e.val + 1) * σ.wt eta
  fifth_inclusion : Fin r → σ.FilteredRationalSection
  pointwise_refl_eq : ∀ i, σ.wt (fifth_inclusion i) = 4 * M
  exceptional_index_injection : Fin r → Fin (σ.eight_times_genus_sub_one * d) → σ.FilteredRationalSection
  index_bound_eq : ∀ i e, σ.wt (exceptional_index_injection i e) + σ.wt (top i e) + σ.wt (bot i e) = 4 * M

namespace PolynomialDegreeParameters

variable {σ : ValuativeRankOneBounds} (β : PolynomialDegreeParameters σ)

inductive RootVariable : Type
  | coeff (j : Fin β.d)
  | value (i : Fin β.r)
  | inverse (i j : Fin β.r)

instance : Finite β.RootVariable := Finite.of_equiv _ (proxy_equiv% β.RootVariable)

variable {R : Type} [CommRing R]

structure SectionDivisibilityRelations (G : R[X][Y]) (N : σ.FilteredRationalSection → R[X][Y]) (π : R[X]) (a : Fin β.r → R) : Prop where
  eta : G ∣ (∏ i, C (π - C (a i))) * N (σ.s σ.subfield_degree_condition_holds_1 0) ^ β.m -
    N β.eta * (C (derivative π) * derivative G ^ σ.eight_times_genus_sub_one)
  factor : ∀ i e, G ∣ C (π - C (a i)) * N (β.bot i e) - N (β.top i e) * N β.eta ^ (e.val + 1)
  exists_integer_of_power_basis_exists_root : ∀ i, G ∣ N (σ.s σ.subfield_degree_condition_holds_1 0) ^ β.M -
    (C (π - C (a i)) * N (β.fifth_inclusion i) + ∑ e, N (β.exceptional_index_injection i e) * (N (β.top i e) * N (β.bot i e)))

variable {β} (y : β.RootVariable → R)

def finite_family_polynomial : R[X] := X ^ β.d + ∑ j : Fin β.d, monomial j.val (y (.coeff j))

def fin_indexed_coefficient (i : Fin β.r) : R := y (.value i)

structure PolynomialIdentityWitness (x : σ.ChartCoefficientIndex → R) : Prop where
  identities : β.SectionDivisibilityRelations (ValuativeRankOneBounds.padic_auxiliary_polynomial_1 x) (ValuativeRankOneBounds.section_polynomial x) (finite_family_polynomial y) (fin_indexed_coefficient y)
  inverse : ∀ i j, i ≠ j → (fin_indexed_coefficient y i - fin_indexed_coefficient y j) * y (.inverse i j) = 1

end PolynomialDegreeParameters

end w_arith.scalar_extension_condition_1
