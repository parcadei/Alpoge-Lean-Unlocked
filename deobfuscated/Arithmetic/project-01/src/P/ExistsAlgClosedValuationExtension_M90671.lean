module
public import P.WeightedCoeff_M03981
public import P.ConeEvaluationLogHeightBound_M13879

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2

section PrimeFamilyCompatibility

variable (𝒞 : Cone) (d₀ d' : ℕ)

abbrev intermediate_field_data_3 := Unit ⊕ Fin d₀ ⊕ Fin d' ⊕ Fin d' ⊕ (𝒞.θ × Fin d₀) ⊕ (𝒞.η × Fin d') ⊕ Fin d' ⊕
  (𝒞.Φ × Fin d')

abbrev number_field_extension_data_2 := Unit ⊕ Fin d' ⊕ Fin d' ⊕ Fin d₀

abbrev number_field_polynomial_2 := (Bool × intermediate_field_data_3 𝒞 d₀ d') ⊕ number_field_extension_data_2 d₀ d' ⊕ Fin 6

end PrimeFamilyCompatibility

namespace number_field_polynomial_2

variable {𝒞 : Cone} {d₀ d' : ℕ}

def den (c : Bool) : number_field_polynomial_2 𝒞 d₀ d' := Sum.inl (c, Sum.inl ())
def rational_basis_coordinate (c : Bool) (k : Fin d₀) : number_field_polynomial_2 𝒞 d₀ d' := Sum.inl (c, Sum.inr (Sum.inl k))
def block_coordinate_poly (c : Bool) (k : Fin d') : number_field_polynomial_2 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inl k)))
def indexed_field_polynomial (c : Bool) (k : Fin d') : number_field_polynomial_2 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
def number_field_coordinate (c : Bool) (a : 𝒞.θ) (k : Fin d₀) : number_field_polynomial_2 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (a, k))))))
def paired_polynomial_variable (c : Bool) (j : 𝒞.η) (k : Fin d') : number_field_polynomial_2 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, k)))))))
def uniform_relation_term (c : Bool) (k : Fin d') : number_field_polynomial_2 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))))
def branch_coordinate_polynomial_1 (c : Bool) (f : 𝒞.Φ) (k : Fin d') : number_field_polynomial_2 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (f, k))))))))
def auxiliary_number_field_polynomial : number_field_polynomial_2 𝒞 d₀ d' := Sum.inr (Sum.inl (Sum.inl ()))
def indexed_coordinate_polynomial (k : Fin d') : number_field_polynomial_2 𝒞 d₀ d' := Sum.inr (Sum.inl (Sum.inr (Sum.inl k)))
def indexed_relation_polynomial (k : Fin d') : number_field_polynomial_2 𝒞 d₀ d' :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl k))))
def base_coordinate_polynomial (k : Fin d₀) : number_field_polynomial_2 𝒞 d₀ d' :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr k))))
def exists_alg_closed_valuation_extension (i : Fin 6) : number_field_polynomial_2 𝒞 d₀ d' := Sum.inr (Sum.inr i)

def has_boolean_tag (c : Bool) : number_field_polynomial_2 𝒞 d₀ d' → Prop
  | Sum.inl (c', Sum.inr _) => c' = c
  | _ => False

def has_left_tag (c : Bool) : number_field_polynomial_2 𝒞 d₀ d' → Prop
  | Sum.inl (c', _) => c' = c
  | _ => False

def is_right_left_right : number_field_polynomial_2 𝒞 d₀ d' → Prop
  | Sum.inr (Sum.inl (Sum.inr _)) => True
  | _ => False

instance (c : Bool) : DecidablePred (has_boolean_tag (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) := by
  intro t; rcases t with ⟨c', _ | _⟩ | _ <;> simp [has_boolean_tag] <;> infer_instance
instance (c : Bool) : DecidablePred (has_left_tag (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) := by
  intro t; rcases t with ⟨c', _⟩ | _ <;> simp [has_left_tag] <;> infer_instance
instance : DecidablePred (is_right_left_right (𝒞 := 𝒞) (d₀ := d₀) (d' := d')) := by
  intro t; rcases t with _ | (_ | _) | _ <;> simp [is_right_left_right] <;> infer_instance

end number_field_polynomial_2

section h_arg_1075

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

def multiindex_size (m : ι →₀ ℕ) : ℕ := m.sum fun i k => if T i then k else 0

def polynomial_condition_succ (n : ι) (E : MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  ∑ m ∈ E.support, monomial (m + Finsupp.single n (E.support.sup (multiindex_size T) -
    multiindex_size T m)) (E.coeff m)

def polynomial_bound_succ_1 (n : ι) (D : ℕ) (E : MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  ∑ m ∈ E.support, monomial (m + Finsupp.single n (D - multiindex_size T m)) (E.coeff m)

end h_arg_1075

section System

variable (𝒞 : Cone) (d₀ d' : ℕ)

open number_field_polynomial_2

abbrev indexed_int_mv_polynomial := MvPolynomial (number_field_polynomial_2 𝒞 d₀ d') ℤ

def Cone.defining_polynomials : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :=
  Classical.choose (IsNoetherian.noetherian 𝒞.I)

variable {𝒞 d₀ d'}

def bool_indexed_auxiliary_polynomial (c : Bool) : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d') :=
  Polynomial.X ^ d₀ + ∑ k : Fin d₀, Polynomial.C (X (rational_basis_coordinate c k)) * Polynomial.X ^ (k : ℕ)

def branch_polynomial (c : Bool) : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d') :=
  Polynomial.X ^ d' + ∑ k : Fin d', Polynomial.C (X (block_coordinate_poly c k)) * Polynomial.X ^ (k : ℕ)

def polynomial_of_vector_1 (v : Fin d' → indexed_int_mv_polynomial 𝒞 d₀ d') : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d') :=
  ∑ k : Fin d', Polynomial.C (v k) * Polynomial.X ^ (k : ℕ)

def branch_polynomial_1 (c : Bool) : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d') :=
  polynomial_of_vector_1 fun k => X (indexed_field_polynomial c k)

def extension_coordinate_polynomial (c : Bool) (v : Fin d₀ → indexed_int_mv_polynomial 𝒞 d₀ d') : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d') :=
  ∑ k : Fin d₀, Polynomial.C (v k) * branch_polynomial_1 c ^ (k : ℕ)

def frame_rank_coordinates (c : Bool) : 𝒞.θ ⊕ 𝒞.η → Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d') :=
  Sum.elim (fun a => extension_coordinate_polynomial c fun k => X (number_field_coordinate c a k))
    fun j => polynomial_of_vector_1 fun k => X (paired_polynomial_variable c j k)

def binary_choice_poly (c : Bool) : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d') :=
  polynomial_of_vector_1 fun k => X (uniform_relation_term c k)

def extension_polynomial_1 (c : Bool) (f : 𝒞.Φ) : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d') :=
  polynomial_of_vector_1 fun k => X (branch_coordinate_polynomial_1 c f k)

def extension_polynomial : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d') := polynomial_of_vector_1 fun k => X (indexed_coordinate_polynomial k)

def extension_polynomial_3 : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d') := polynomial_of_vector_1 fun k => X (indexed_relation_polynomial k)

def extension_polynomial_2 : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d') := extension_coordinate_polynomial true fun k => X (base_coordinate_polynomial k)

def polynomial_coefficient_vector (c : Bool) (h : Polynomial (indexed_int_mv_polynomial 𝒞 d₀ d')) : Fin d' → indexed_int_mv_polynomial 𝒞 d₀ d' :=
  truncated_coefficient_vector (branch_polynomial c) d' h

def transform_polynomial (E : indexed_int_mv_polynomial 𝒞 d₀ d') : indexed_int_mv_polynomial 𝒞 d₀ d' :=
  polynomial_condition_succ (has_boolean_tag true) (den true)
    (polynomial_condition_succ (has_boolean_tag false) (den false) (polynomial_condition_succ is_right_left_right auxiliary_number_field_polynomial E))

variable (𝒞 d₀ d')

abbrev coefficient_extension := Fin d' ⊕ ({G // G ∈ 𝒞.defining_polynomials} × Fin d') ⊕ Fin d'

abbrev coefficient_index := Fin d' ⊕ Fin d' ⊕ ((𝒞.θ ⊕ 𝒞.η) × Fin d')

abbrev intermediate_number_field := (Bool × coefficient_extension 𝒞 d') ⊕ coefficient_index 𝒞 d' ⊕ Fin 3

variable {𝒞 d₀ d'}

def polynomial_block_substitution (g : ℕ) (c : Bool) : coefficient_extension 𝒞 d' → indexed_int_mv_polynomial 𝒞 d₀ d'
  | Sum.inl k => polynomial_coefficient_vector c ((bool_indexed_auxiliary_polynomial c).comp (branch_polynomial_1 c)) k
  | Sum.inr (Sum.inl (G, k)) => polynomial_coefficient_vector c (aeval (frame_rank_coordinates c) G.1) k
  | Sum.inr (Sum.inr k) => polynomial_coefficient_vector c
      (∑ f, extension_polynomial_1 c f * aeval (frame_rank_coordinates c) (𝒞.W f) ^ g - binary_choice_poly c ^ g) k

def indexed_coefficient_vector : coefficient_index 𝒞 d' → indexed_int_mv_polynomial 𝒞 d₀ d'
  | Sum.inl k => polynomial_coefficient_vector true ((branch_polynomial false).comp extension_polynomial) k
  | Sum.inr (Sum.inl k) => polynomial_coefficient_vector true (extension_polynomial_3.comp extension_polynomial - Polynomial.X) k
  | Sum.inr (Sum.inr (v, k)) => polynomial_coefficient_vector true
      ((frame_rank_coordinates false v).comp extension_polynomial - extension_polynomial_2 ^ 𝒞.weighted_norm_mul_le v * frame_rank_coordinates true v) k

def indexed_number_field_extension (g a : ℕ) (c : Bool) : indexed_int_mv_polynomial 𝒞 d₀ d' :=
  weighted_coeff (branch_polynomial c) d'
    (((Polynomial.derivative (bool_indexed_auxiliary_polynomial c)).comp (branch_polynomial_1 c) * binary_choice_poly c) ^ (g * a))

def coefficient_field_extension : indexed_int_mv_polynomial 𝒞 d₀ d' := weighted_coeff (branch_polynomial true) d' extension_polynomial_2

def degree_index_weight (g e a : ℕ) : ℤ := a * ((e : ℤ) - g * 𝒞.k₁) + 1

def degree_in_variables {ι : Type} (T : ι → Prop) [DecidablePred T] (E : MvPolynomial ι ℤ) : ℕ :=
  E.support.sup (multiindex_size T)

def extension_compositum (E E' : indexed_int_mv_polynomial 𝒞 d₀ d') : indexed_int_mv_polynomial 𝒞 d₀ d' :=
  polynomial_bound_succ_1 is_right_left_right auxiliary_number_field_polynomial
    (max (degree_in_variables is_right_left_right E) (degree_in_variables is_right_left_right E'))
    (polynomial_bound_succ_1 (has_boolean_tag false) (den false)
      (max (degree_in_variables (has_boolean_tag false) E) (degree_in_variables (has_boolean_tag false) E'))
      (polynomial_bound_succ_1 (has_boolean_tag true) (den true)
        (max (degree_in_variables (has_boolean_tag true) E) (degree_in_variables (has_boolean_tag true) E'))
        E))

def extension_coefficient (g e a a' : ℕ) : indexed_int_mv_polynomial 𝒞 d₀ d' :=
  X (den true) ^ a' * indexed_number_field_extension g a true * coefficient_field_extension ^ (-(degree_index_weight (𝒞 := 𝒞) g e a)).toNat

def auxiliary_field_extension (g e a a' : ℕ) : indexed_int_mv_polynomial 𝒞 d₀ d' :=
  X (den false) ^ a' * indexed_number_field_extension g a false * coefficient_field_extension ^ (degree_index_weight (𝒞 := 𝒞) g e a).toNat

def coordinate_minor_polynomial (g e a a' : ℕ) : Fin 3 → indexed_int_mv_polynomial 𝒞 d₀ d'
  | 0 => X (exists_alg_closed_valuation_extension 0) * extension_compositum (auxiliary_field_extension g e a a') (extension_coefficient g e a a') -
      X (exists_alg_closed_valuation_extension 1) * extension_compositum (extension_coefficient g e a a') (auxiliary_field_extension g e a a')
  | 1 => X (exists_alg_closed_valuation_extension 0) - X (exists_alg_closed_valuation_extension 2) * X (exists_alg_closed_valuation_extension 3)
  | 2 => X (exists_alg_closed_valuation_extension 4) * X (exists_alg_closed_valuation_extension 1) + X (exists_alg_closed_valuation_extension 5) * X (exists_alg_closed_valuation_extension 2) - 1

def cone_variable_substitution (g e a a' : ℕ) : intermediate_number_field 𝒞 d' → indexed_int_mv_polynomial 𝒞 d₀ d'
  | Sum.inl (c, i) => transform_polynomial (polynomial_block_substitution g c i)
  | Sum.inr (Sum.inl i) => transform_polynomial (indexed_coefficient_vector i)
  | Sum.inr (Sum.inr i) => coordinate_minor_polynomial g e a a' i

def theta_parameter_polynomial (a₀ : 𝒞.θ) (α : 𝒞.A) : indexed_int_mv_polynomial 𝒞 d₀ d' :=
  X (den true) * X (den false) * X auxiliary_number_field_polynomial *
    (∏ c : Bool, transform_polynomial (weighted_coeff (branch_polynomial c) d' (Polynomial.derivative (branch_polynomial c))) *
      transform_polynomial (weighted_coeff (branch_polynomial c) d' ((Polynomial.derivative (bool_indexed_auxiliary_polynomial c)).comp
        (branch_polynomial_1 c))) *
      transform_polynomial (weighted_coeff (branch_polynomial c) d' (binary_choice_poly c))) *
    transform_polynomial (weighted_coeff (branch_polynomial true) d' (frame_rank_coordinates true (Sum.inl a₀))) *
    transform_polynomial (weighted_coeff (branch_polynomial true) d' (aeval (frame_rank_coordinates true) (𝒞.Δ α))) *
    transform_polynomial coefficient_field_extension

end System

section h_arg_11073

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

open number_field_polynomial_2

def polynomial_witt_coordinate (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (t : number_field_polynomial_2 𝒞 d₀ d') : WittVector p S :=
  if has_boolean_tag true t then x t * Ring.inverse (x (den true))
  else if has_boolean_tag false t then x t * Ring.inverse (x (den false))
  else if is_right_left_right t then x t * Ring.inverse (x auxiliary_number_field_polynomial) else x t

def witt_eval_hom (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) : indexed_int_mv_polynomial 𝒞 d₀ d' →+* WittVector p S :=
  eval₂Hom (Int.castRingHom _) (polynomial_witt_coordinate x)

def lift_witt_coordinates (c : Bool) (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (ρ : WittVector p S) :
    WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) S :=
  fun v => ((frame_rank_coordinates c v).map (witt_eval_hom x)).eval ρ

variable [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S]

def eval_witt_coordinate_1 (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool) (P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth)
    (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (ρ : WittVector p S) : S :=
  (((Polynomial.derivative (bool_indexed_auxiliary_polynomial c)).map (witt_eval_hom x)).eval
      (((branch_polynomial_1 c).map (witt_eval_hom x)).eval ρ)).coeff 0 ^ (p * g * a) *
    (∑ f, ((((extension_polynomial_1 c f).map (witt_eval_hom x)).eval ρ).coeff 0) ^ p *
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth (lift_witt_coordinates c x ρ) (P f)) ^ a *
    ((lift_witt_coordinates c x ρ (Sum.inl a₀)).coeff 0) ^ (p - a * b)

end h_arg_11073

section ModelLiftingPrinciples

variable {𝒞 : Cone} {d₀ d' : ℕ}

open number_field_polynomial_2

abbrev finite_ball_iteration_bound (𝒞 : Cone) (d₀ d' : ℕ) : number_field_polynomial_2 𝒞 d₀ d' → ℕ := fun _ => 2

def Cone.cone_polynomial_condition (𝒞 : Cone) (p : ℕ) [Fact p.Prime] (g e b : ℕ)
    (P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth) : Prop :=
  (∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.weighted_norm_mul_le v.1.1 * p ^ v.1.2) (p * e + b) ∧
    (P f).totalDegree ≤ p * (e + 1) ∧ weightedTotalDegree (fun v => v.1.2) (P f) ≤ g) ∧
  ∀ (S : Type) [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (y : WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) S),
    𝒞.DifferentialGenericPoint y →
    (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ y (P f) =
      (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ y (P f')) ∧
    ∀ f (t : WittVector p S), t.coeff 0 = 1 →
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => t ^ 𝒞.weighted_norm_mul_le l * y l) (P f) = ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ y (P f)

def local_atlas_condition_1 (p : ℕ) [Fact p.Prime] (g a b a' : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth) (R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound 𝒞 d₀ d')) :
    Prop :=
  R ∈ weight_filtration_1 p _ _ 1 a' ∧ (∀ v ∈ R.vars, has_left_tag c v.1.1) ∧
  ∀ (S : Type) [Field S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S)
    (ρ : Fin d' → WittVector p S),
    (∀ i, aeval x (transform_polynomial (polynomial_block_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0) →
    IsUnit ((x (den c)).coeff 0) →
    (branch_polynomial c).map (witt_eval_hom x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x R =
      ((x (den c)).coeff 0) ^ (p * a') * ∏ σ, eval_witt_coordinate_1 g a b a₀ c P x (ρ σ)

def field_generation_condition_3 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a : ℕ) (a₀ : 𝒞.θ), ∃ a' p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    a * b ≤ p → ∀ P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth, 𝒞.cone_polynomial_condition p g e b P →
      ∀ c : Bool, ∃ R, local_atlas_condition_1 (d₀ := d₀) (d' := d') p g a b a' a₀ c P R

def field_extension_condition_1 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → a * b ≤ p →
    ∀ (P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth), 𝒞.cone_polynomial_condition p g e b P →
    ∀ R R' : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound 𝒞 d₀ d'),
      local_atlas_condition_1 p g a b a' a₀ true P R → local_atlas_condition_1 p g a b a' a₀ false P R' →
      ∀ (S : Type) [Field S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S),
        (∀ i, aeval x (cone_variable_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
        IsUnit ((aeval x (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (disjoint_average_norm_dist_bounds p _ _ (X (exists_alg_closed_valuation_extension 1)) * R) =
          ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x (disjoint_average_norm_dist_bounds p _ _ (X (exists_alg_closed_valuation_extension 0)) * R')

def eventual_witt_nonvanishing_transfer : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → a * b ≤ p →
    ∀ (P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth), 𝒞.cone_polynomial_condition p g e b P →
    ∀ R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound 𝒞 d₀ d'), local_atlas_condition_1 p g a b a' a₀ true P R →
    ∀ (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ : Fin d' → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)),
      (∀ i, aeval x (cone_variable_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
      IsUnit ((aeval x (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
      (branch_polynomial true).map (witt_eval_hom x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
      (∀ σ, ∃ f, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (lift_witt_coordinates true x (ρ σ)) (P f) ≠ 0) →
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x R ≠ 0

end ModelLiftingPrinciples

section Splitting

open number_field_polynomial_2

def intermediate_field_condition_2 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) (c : Bool) (p : ℕ) [Fact p.Prime] (S : Type)
    [Field S] [IsAlgClosed S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S),
    IsUnit ((aeval x (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
    ∃ ρ : Fin d' → WittVector p S,
      (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (witt_eval_hom x) =
        ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) ∧
      Function.Injective (fun σ => (ρ σ).coeff 0) ∧
      ∀ h : Polynomial (WittVector p S),
        weighted_coeff ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (witt_eval_hom x)) d' h =
          ∏ σ, h.eval (ρ σ)

def intermediate_field_extension_property : Prop := polynomial_projection_condition_1 → intermediate_field_condition_2

end Splitting

section h_arg_3894

open number_field_polynomial_2 NumberField Height Module

def log_height_coord_le_of_first_eq_one : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ θ : L, IntermediateField.adjoin ℚ {θ} = ⊤ →
      (∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ C * (logHeight ![(1 : L), θ] + 1)) ∧
      ∀ α : L, ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * θ ^ (k : ℕ) ∧
        ∀ k, logHeight ![(1 : ℚ), c k] ≤
          C * (logHeight ![(1 : L), θ] + logHeight ![(1 : L), α] + 1)

def number_field_extension_condition_145 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g : ℕ) (α : 𝒞.A) (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S]
    [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S) (ρ : WittVector p S),
    (∀ i, aeval x (transform_polynomial (polynomial_block_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g true i)) = 0) →
    IsUnit ((x (den true)).coeff 0) →
    IsUnit ((aeval x (transform_polynomial (weighted_coeff (branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (frame_rank_coordinates true) (𝒞.Δ α))))).coeff 0) →
    ((branch_polynomial true).map (witt_eval_hom x)).eval ρ = 0 → 𝒞.DifferentialGenericPoint (lift_witt_coordinates true x ρ)

def intermediate_field_degree_condition_1 : Prop :=
  ∀ (𝒞 : Cone) (g e d : ℕ) (ε : ℝ), 0 < g → 0 < ε → ∃ a₁ : ℕ, ∀ a : ℕ, a₁ ≤ a →
    ∀ (d₀ d' a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'],
      finrank ℚ L = d₀ → finrank ℚ L' = d' → d' ≤ d →
      ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'), IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.extend_coordinates t y) G = 0) → aeval (𝒞.extend_coordinates t y) (𝒞.Δ α) ≠ 0 →
      t a₀ ≠ 0 →
      (e + ε) * (logHeight t / d₀) + g * (Real.log |(discr L : ℝ)| / d₀) + C <
        g * (logHeight (fun f => aeval (𝒞.extend_coordinates t y) (𝒞.W f)) / d') →
      ∃ ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ,
        (∀ i, eval ζ (cone_variable_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ∧
        eval ζ (theta_parameter_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) ≠ 0 ∧ 0 < ζ (exists_alg_closed_valuation_extension 2) ∧
        (∀ l, w_arith.derivation_finset_prod (ζ l) ≤ C * (logHeight t / d₀ + 1)) ∧
        (∀ l, has_left_tag true l → w_arith.derivation_finset_prod (ζ l) ≤ w_arith.derivation_finset_prod (ζ (den true)) + C) ∧
        a' * w_arith.derivation_finset_prod (ζ (den true)) + ε * a * (logHeight t / d₀) / 2 ≤
          Real.log ((ζ (exists_alg_closed_valuation_extension 2) : ℤ) : ℝ)

def number_field_extension_condition_143 : Prop :=
  padic_derivation_product_bound → power_series_lifting_condition → intermediate_field_condition_2 → field_generation_condition_3 → field_extension_condition_1 →
    eventual_witt_nonvanishing_transfer → number_field_extension_condition_145 → intermediate_field_degree_condition_1 → arithmetic_error_of_dedekind_cone_bound →
    cone_evaluation_log_height_bound → coordinate_extension_polynomial_condition_1

end h_arg_3894

section h_arg_9813

open number_field_polynomial_2

def eval_witt_eq_of_coeff_zero_eq : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e a b : ℕ) (a₀ : 𝒞.θ) (c : Bool) (p : ℕ) [Fact p.Prime]
    (P : 𝒞.Φ → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) 𝒞.depth), 𝒞.cone_polynomial_condition p g e b P →
    ∀ (S : Type) [Field S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (number_field_polynomial_2 𝒞 d₀ d') S)
      (ρ ρ' : WittVector p S),
      (∀ i, aeval x (transform_polynomial (polynomial_block_substitution (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0) →
      IsUnit ((x (den c)).coeff 0) →
      ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (witt_eval_hom x)).eval ρ = 0 →
      ((branch_polynomial (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (witt_eval_hom x)).eval ρ' = 0 →
      ρ.coeff 0 = ρ'.coeff 0 →
      eval_witt_coordinate_1 g a b a₀ c P x ρ = eval_witt_coordinate_1 g a b a₀ c P x ρ'

def intermediate_field_descent_condition_2 : Prop := eval_witt_eq_of_coeff_zero_eq → intermediate_field_condition_2 → field_extension_condition_1

def intermediate_field_comparison_condition : Prop := eval_witt_eq_of_coeff_zero_eq → field_generation_condition_3

end h_arg_9813

end w_arith.AbelianHeights_1
