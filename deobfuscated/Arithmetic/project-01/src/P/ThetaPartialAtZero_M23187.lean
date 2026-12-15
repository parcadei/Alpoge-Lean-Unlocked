module
public import P.ExistsScalarPreimage_M00352
public import P.FourTupleEntries_M52658

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses w_arith.number_field_valuation_condition_1

section Lift

variable {M : ℕ}

def period_scalar_derivation (t : polynomial_grid g) : Derivation ℂ (period_scalar_algebra g) (period_scalar_algebra g) :=
  (exists_derivation_localization_1 (nonZeroDivisors (matrix_index_family_3 g)) (grid_derivation_1 t)).choose

@[simp]
theorem algebra_map_transform (t : polynomial_grid g) (F : matrix_index_family_3 g) :
    period_scalar_derivation t (algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) F) =
      algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) (grid_derivation_1 t F) :=
  (exists_derivation_localization_1 (nonZeroDivisors (matrix_index_family_3 g)) (grid_derivation_1 t)).choose_spec F

theorem algebra_map_polynomial_period (F : polynomial_index_space_1 g) :
    period_algebra_map g F = algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) (polynomial_algebra_map g F) := rfl

theorem period_derivation_of_algebra_map_eq_zero (j : Fin g) (F : polynomial_index_space_1 g) : period_coord_derivation j (period_algebra_map g F) = 0 := by
  rw [algebra_map_polynomial_period, period_derivation_base_scalar, coordinate_derivation_map_eq_zero, map_zero]

theorem period_derivation_apply (t : polynomial_grid g) (F : polynomial_index_space_1 g) :
    period_scalar_derivation t (period_algebra_map g F) =
      period_algebra_map g (holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) F) := by
  rw [algebra_map_polynomial_period, algebra_map_transform, coordinate_derivation_period]
  rfl

def distinguished_period_scalar (g : ℕ) : period_scalar_algebra g := period_algebra_map g (distinguished_polynomial_index g)

def period_scalar (g : ℕ) : period_scalar_algebra g := algebraMap ℂ (period_scalar_algebra g) (2 * Real.pi * I)

def period_term (s : Multiset (Fin g)) (M : ℕ) (e : Der_100 g M) : period_scalar_algebra g :=
  period_algebra_map g (polynomial_index_of_multiset s M e)

theorem period_theta_constant (e : Der_100 g M) :
    period_algebra_map g (theta_constant M e) = distinguished_period_scalar g * period_term 0 M e := by
  rw [theta_constant, map_mul]
  rfl

theorem distinguished_period_scalar_ne_zero : distinguished_period_scalar g ≠ 0 := by
  refine (map_ne_zero_iff (period_algebra_map g) period_algebra_map_injective).2 fun h => ?_
  obtain ⟨t, ht⟩ := siegel_coordinates_nonempty (g := g)
  obtain ⟨x, -, hx⟩ := exists_siegel_lift_with_value (τ := symmetric_matrix_of_upper t) ht 1
  have h1 : holomorphic_subalgebra.value_1 x (distinguished_polynomial_index g) = 1 := hx
  rw [h, map_zero] at h1
  exact zero_ne_one h1

def multiset_characteristic_index (s : Multiset (Fin g)) (M : ℕ) (e : Der_100 g M) : matrix_index_family_3 g :=
  standard_matrix_index g * rank_condition_matrix_data s M 1 e

def period_derivation_coefficient (s : Multiset (Fin g)) (M : ℕ) (e : Der_100 g M) : period_scalar_algebra g :=
  algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) (multiset_characteristic_index s M e)

theorem period_scalar_eq_zero_order_coefficient (e : Der_100 g M) : period_scalar_of_rank_data_1 M e = period_derivation_coefficient 0 M e := rfl

theorem period_ne_zero (e : Der_100 g M) : period_derivation_coefficient 0 M e ≠ 0 :=
  characteristic_ideal_ne_zero M e

theorem period_coefficient_derivation_eq_cons (j : Fin g) (s : Multiset (Fin g)) (e : Der_100 g M) :
    period_coord_derivation j (period_derivation_coefficient s M e) = period_derivation_coefficient (j ::ₘ s) M e := by
  rw [period_derivation_coefficient, period_derivation_base_scalar, multiset_characteristic_index, Derivation.leibniz, coordinate_derivation_period_matrix,
    coordinate_derivation_cons, smul_zero, add_zero, smul_eq_mul]
  rfl

theorem period_coefficient_specializes_to_zero (s : Multiset (Fin g)) (e : Der_100 g M) :
    period_scalar_derivation none (period_derivation_coefficient s M e) = 0 := by
  rw [period_derivation_coefficient, algebra_map_transform, multiset_characteristic_index, Derivation.leibniz, grid_derivation_eq_zero,
    rank_derivative_none_eq_zero, smul_zero, smul_zero, add_zero, map_zero]

theorem period_matrix_derivative_eq_scaled_double_cons (p : upper_triangular_indices g) (s : Multiset (Fin g)) (e : Der_100 g M) :
    period_scalar_derivation (some p) (period_derivation_coefficient s M e) = period_scalar g * period_derivation_coefficient (p.1.1 ::ₘ p.1.2 ::ₘ s) M e := by
  have h : grid_derivation_1 (some p) (multiset_characteristic_index s M e) =
      algebraMap ℂ (matrix_index_family_3 g) (2 * Real.pi * I) * multiset_characteristic_index (p.1.1 ::ₘ p.1.2 ::ₘ s) M e := by
    rw [multiset_characteristic_index, multiset_characteristic_index, Derivation.leibniz, grid_derivation_eq_zero,
      rank_derivative_some, smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]
    ring
  rw [period_derivation_coefficient, algebra_map_transform, h, map_mul, ← IsScalarTower.algebraMap_apply]
  rfl

private theorem holomorphic_subalgebra_ext {ι : Type} [Fintype ι] {U : TopologicalSpace.Opens (ι → ℂ)} {F G : holomorphic_subalgebra U}
    (h : ∀ x, holomorphic_subalgebra.value_1 x F = holomorphic_subalgebra.value_1 x G) : F = G :=
  Subtype.ext (funext h)

private theorem theta_coordinates_apply (s : Multiset (Fin g)) (e : Der_100 g M) (x : period_domain_open g) :
    holomorphic_subalgebra.value_1 x (multiset_characteristic_index s M e) = x.1 (.inr none) *
      theta_partial_derivative s M (matrix_of_coordinates fun t => x.1 (.inl t)) ((1 : ℂ) • fun j => x.1 (.inr (some j))) e := rfl

private theorem theta_partial_at_zero (s : Multiset (Fin g)) (e : Der_100 g M) (x : period_domain_open g) :
    holomorphic_subalgebra.value_1 x (polynomial_algebra_map g (polynomial_index_of_multiset s M e)) =
      theta_partial_derivative s M (matrix_of_coordinates fun t => x.1 (.inl t)) 0 e := by
  rw [← rank_data_zero_eq_polynomial]
  show theta_partial_derivative s M _ ((0 : ℂ) • fun j => x.1 (.inr (some j))) e = _
  rw [zero_smul]

private theorem theta_multiset_derivative_at_zero (s : Multiset (Fin g)) (e : Der_100 g M) (x : complex_coordinate_domain g) :
    holomorphic_subalgebra.value_1 x (polynomial_index_of_multiset s M e) = theta_partial_derivative s M (matrix_of_coordinates x.1) 0 e := rfl

abbrev period_grid_index (g M : ℕ) := Der_100 g M × Der_100 g M × Der_100 g M × Der_100 g M

def period_matrix_entry (j k : Fin g) (a b : Der_100 g M) : period_scalar_algebra g :=
  period_derivation_coefficient {j, k} M a * period_derivation_coefficient 0 M b + period_derivation_coefficient 0 M a * period_derivation_coefficient {j, k} M b -
    period_derivation_coefficient {j} M a * period_derivation_coefficient {k} M b - period_derivation_coefficient {k} M a * period_derivation_coefficient {j} M b

theorem period_coefficient_product_sum_identity (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : Der_100 g M}
    (h : rank_quadruple_relation a b c d) :
    ∃ l : period_grid_index g M → ℂ, (∀ x, l x ∈ level_coefficient_ring M) ∧
      (2 : period_scalar_algebra g) ^ g * period_term 0 M c * period_term 0 M d * (period_derivation_coefficient 0 M a * period_derivation_coefficient 0 M b) =
        ∑ x, algebraMap ℂ (period_scalar_algebra g) (l x) * period_derivation_coefficient 0 M x.1 * period_derivation_coefficient 0 M x.2.1 *
          (period_term 0 M x.2.2.1 * period_term 0 M x.2.2.2) ∧
      ∀ j k : Fin g, (2 : period_scalar_algebra g) ^ g * period_term 0 M c * period_term 0 M d * period_matrix_entry j k a b =
        ∑ x, algebraMap ℂ (period_scalar_algebra g) (l x) * period_derivation_coefficient 0 M x.1 * period_derivation_coefficient 0 M x.2.1 *
          (period_term {j, k} M x.2.2.1 * period_term 0 M x.2.2.2 + period_term 0 M x.2.2.1 * period_term {j, k} M x.2.2.2 +
            period_term {j} M x.2.2.1 * period_term {k} M x.2.2.2 + period_term {k} M x.2.2.1 * period_term {j} M x.2.2.2) := by
  obtain ⟨l, hl, H⟩ := exists_algebraic_period_relation_family hM h2 h
  refine ⟨l, hl, ?_, fun j k => ?_⟩
  · have key : (2 : matrix_index_family_3 g) ^ g * polynomial_algebra_map g (polynomial_index_of_multiset 0 M c) * polynomial_algebra_map g (polynomial_index_of_multiset 0 M d) *
        (multiset_characteristic_index 0 M a * multiset_characteristic_index 0 M b) =
        ∑ x, algebraMap ℂ (matrix_index_family_3 g) (l x) * multiset_characteristic_index 0 M x.1 * multiset_characteristic_index 0 M x.2.1 *
          (polynomial_algebra_map g (polynomial_index_of_multiset 0 M x.2.2.1) * polynomial_algebra_map g (polynomial_index_of_multiset 0 M x.2.2.2)) := by
      refine holomorphic_subalgebra_ext fun x => ?_
      have hx : Siegel_1 (matrix_of_coordinates fun t => x.1 (.inl t)) := x.2
      have H0 := congrArg (x.1 (.inr none) ^ 2 * ·)
        (H _ hx ((1 : ℂ) • fun j => x.1 (.inr (some j)))).1
      simp only [Finset.mul_sum] at H0
      simp only [map_mul, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply, theta_coordinates_apply,
        theta_partial_at_zero]
      convert H0 using 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
    have := congrArg (algebraMap (matrix_index_family_3 g) (period_scalar_algebra g)) key
    simp only [map_mul, map_sum, map_pow, map_ofNat, ← IsScalarTower.algebraMap_apply] at this
    exact this
  · have key : (2 : matrix_index_family_3 g) ^ g * polynomial_algebra_map g (polynomial_index_of_multiset 0 M c) * polynomial_algebra_map g (polynomial_index_of_multiset 0 M d) *
        (multiset_characteristic_index {j, k} M a * multiset_characteristic_index 0 M b + multiset_characteristic_index 0 M a * multiset_characteristic_index {j, k} M b -
          multiset_characteristic_index {j} M a * multiset_characteristic_index {k} M b - multiset_characteristic_index {k} M a * multiset_characteristic_index {j} M b) =
        ∑ x, algebraMap ℂ (matrix_index_family_3 g) (l x) * multiset_characteristic_index 0 M x.1 * multiset_characteristic_index 0 M x.2.1 *
          (polynomial_algebra_map g (polynomial_index_of_multiset {j, k} M x.2.2.1) * polynomial_algebra_map g (polynomial_index_of_multiset 0 M x.2.2.2) +
            polynomial_algebra_map g (polynomial_index_of_multiset 0 M x.2.2.1) * polynomial_algebra_map g (polynomial_index_of_multiset {j, k} M x.2.2.2) +
            polynomial_algebra_map g (polynomial_index_of_multiset {j} M x.2.2.1) * polynomial_algebra_map g (polynomial_index_of_multiset {k} M x.2.2.2) +
            polynomial_algebra_map g (polynomial_index_of_multiset {k} M x.2.2.1) * polynomial_algebra_map g (polynomial_index_of_multiset {j} M x.2.2.2)) := by
      refine holomorphic_subalgebra_ext fun x => ?_
      have hx : Siegel_1 (matrix_of_coordinates fun t => x.1 (.inl t)) := x.2
      have H2 := congrArg (x.1 (.inr none) ^ 2 * ·)
        ((H _ hx ((1 : ℂ) • fun j => x.1 (.inr (some j)))).2 j k)
      simp only [Finset.mul_sum] at H2
      simp only [map_mul, map_sum, map_pow, map_ofNat, map_add, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply,
        theta_coordinates_apply, theta_partial_at_zero]
      convert H2 using 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
    have := congrArg (algebraMap (matrix_index_family_3 g) (period_scalar_algebra g)) key
    simp only [map_mul, map_sum, map_pow, map_ofNat, map_add, map_sub, ← IsScalarTower.algebraMap_apply] at this
    exact this

theorem period_fourfold_product_sum_identity (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : Der_100 g M}
    (h : rank_quadruple_relation a b c d) :
    ∃ l : period_grid_index g M → ℂ, (∀ x, l x ∈ level_coefficient_ring M) ∧
      ∑ x, algebraMap ℂ (period_scalar_algebra g) (l x) * period_term 0 M x.1 * period_term 0 M x.2.1 * period_term 0 M x.2.2.1 *
        period_term 0 M x.2.2.2 = 0 ∧
      ∀ j k : Fin g, (2 : period_scalar_algebra g) ^ g * period_term 0 M c * period_term 0 M d *
          (period_term {j} M a * period_term {k} M b + period_term {k} M a * period_term {j} M b) =
        ∑ x, algebraMap ℂ (period_scalar_algebra g) (l x) * period_term 0 M x.1 * period_term 0 M x.2.1 * period_term 0 M x.2.2.1 *
          period_term {j, k} M x.2.2.2 := by
  obtain ⟨l, hl, H⟩ := exists_algebraic_period_sum_coefficients hM h2 h
  refine ⟨l, hl, ?_, fun j k => ?_⟩
  · have key : ∑ x, algebraMap ℂ (polynomial_index_space_1 g) (l x) * polynomial_index_of_multiset 0 M x.1 * polynomial_index_of_multiset 0 M x.2.1 *
        polynomial_index_of_multiset 0 M x.2.2.1 * polynomial_index_of_multiset 0 M x.2.2.2 = 0 := by
      refine holomorphic_subalgebra_ext fun x => ?_
      simp only [map_mul, map_sum, map_zero, AlgHom.commutes, Algebra.algebraMap_self_apply, theta_multiset_derivative_at_zero]
      exact (H _ x.2).1
    have := congrArg (period_algebra_map g) key
    simp only [map_mul, map_sum, map_zero, AlgHom.commutes] at this
    exact this
  · have key : (2 : polynomial_index_space_1 g) ^ g * polynomial_index_of_multiset 0 M c * polynomial_index_of_multiset 0 M d *
        (polynomial_index_of_multiset {j} M a * polynomial_index_of_multiset {k} M b + polynomial_index_of_multiset {k} M a * polynomial_index_of_multiset {j} M b) =
        ∑ x, algebraMap ℂ (polynomial_index_space_1 g) (l x) * polynomial_index_of_multiset 0 M x.1 * polynomial_index_of_multiset 0 M x.2.1 *
          polynomial_index_of_multiset 0 M x.2.2.1 * polynomial_index_of_multiset {j, k} M x.2.2.2 := by
      refine holomorphic_subalgebra_ext fun x => ?_
      simp only [map_mul, map_sum, map_add, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
        theta_multiset_derivative_at_zero]
      exact (H _ x.2).2 j k
    have := congrArg (period_algebra_map g) key
    simp only [map_mul, map_sum, map_add, map_pow, map_ofNat, AlgHom.commutes] at this
    exact this

def grid_period_scalar (M : ℕ) (e : Der_100 g M) (t : polynomial_grid g) : period_scalar_algebra g :=
  period_algebra_map g (holomorphic_subalgebra.period_derivation (complex_coordinate_domain g) (Pi.single t 1) (theta_constant M e))

@[simp]
theorem period_coordinate_none (e : Der_100 g M) : grid_period_scalar M e none = period_term 0 M e := by
  rw [grid_period_scalar, theta_constant, Derivation.leibniz, single_distinguished_apply, polynomial_index_none_eq_zero, ite_eq_left rfl,
    smul_zero, zero_add, smul_eq_mul, mul_one]
  rfl

@[simp]
theorem period_coordinate_some (e : Der_100 g M) (p : upper_triangular_indices g) :
    grid_period_scalar M e (some p) = period_scalar g * distinguished_period_scalar g * period_term {p.1.1, p.1.2} M e := by
  rw [grid_period_scalar, theta_constant, Derivation.leibniz, single_distinguished_apply, polynomial_index_pair_insert,
    ite_eq_right (Option.some_ne_none p), smul_zero, add_zero, smul_eq_mul, map_mul, map_smul, Algebra.smul_def]
  simp only [period_scalar, distinguished_period_scalar, period_term]
  rw [show (p.1.1 ::ₘ p.1.2 ::ₘ 0 : Multiset (Fin g)) = {p.1.1, p.1.2} from rfl]
  ring

def period_grid_pairing (M : ℕ) (a b : Der_100 g M) (t : polynomial_grid g) : period_scalar_algebra g :=
  t.elim (2 * period_derivation_coefficient 0 M a * period_derivation_coefficient 0 M b) fun p =>
    period_scalar g * distinguished_period_scalar g * period_matrix_entry p.1.1 p.1.2 a b

def period_grid_scalar (M : ℕ) (a b : Der_100 g M) (t : polynomial_grid g) : period_scalar_algebra g :=
  t.elim 0 fun p => period_scalar g * distinguished_period_scalar g *
    (period_term {p.1.1} M a * period_term {p.1.2} M b + period_term {p.1.2} M a * period_term {p.1.1} M b)

variable {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)]

variable (B M) in
def period_grid_submodule_1 : Submodule B (polynomial_grid g → period_scalar_algebra g) := Submodule.span B (Set.range (grid_period_scalar M))

variable (B M) in
def period_grid_submodule : Submodule B (polynomial_grid g → period_scalar_algebra g) :=
  Submodule.span B {v | ∃ a b : Der_100 g M, ∃ w ∈ period_grid_submodule_1 M B,
    v = (period_derivation_coefficient 0 M a * period_derivation_coefficient 0 M b) • w}

theorem matrix_condition_of_compatible_rank_data {r e a b : Der_100 g M} (ha : rank_data_compatible a r) (hb : rank_data_compatible b e) :
    rank_quadruple_relation r e a b := by
  intro j
  obtain ⟨h1, h2⟩ := ha j
  obtain ⟨h3, h4⟩ := hb j
  constructor <;> rw [Nat.even_iff] <;> omega

theorem PeriodCoefficientAlgebra.mem_of_theta_null_smul_mem {c : ℕ} {V : Type} [AddCommGroup V] [Module B V]
    (T : PeriodCoefficientAlgebra g M c B) {N : Submodule B V} {v : V} (r e : Der_100 g M)
    (h : ∀ a b, rank_data_compatible a r → rank_data_compatible b e → (2 ^ g * T.null a * T.null b) • v ∈ N) : v ∈ N := by
  have key : ∀ (s : Der_100 g M) (w : V), (∀ a, rank_data_compatible a s → T.null a • w ∈ N) → w ∈ N := by
    intro s w hw
    have hle : Ideal.span (T.null '' {a | rank_data_compatible a s}) ≤ N.comap (LinearMap.toSpanSingleton B V w) := by
      rw [Ideal.span_le]
      rintro _ ⟨a, ha, rfl⟩
      simpa using hw a ha
    rw [T.polynomial_data_eq_1 s, top_le_iff] at hle
    have h1 : (1 : B) ∈ N.comap (LinearMap.toSpanSingleton B V w) := hle ▸ Submodule.mem_top
    simpa using h1
  have h2 : (2 ^ g : B) • v ∈ N := key r _ fun a ha => key e _ fun b hb => by
    rw [smul_smul, smul_smul]
    convert h a b ha hb using 2
    ring
  obtain ⟨u, hu⟩ := T.is_unit_two_of_odd_char.pow g
  have h3 := N.smul_mem (↑u⁻¹ : B) h2
  rwa [← hu, smul_smul, Units.inv_mul, one_smul] at h3

theorem PeriodCoefficientAlgebra.map_theta_null {c : ℕ} (T : PeriodCoefficientAlgebra g M c B) (a : Der_100 g M) :
    algebraMap B (period_scalar_algebra g) (T.null a) = distinguished_period_scalar g * period_term 0 M a := by
  rw [T.local_polynomial_eq, period_theta_constant]

theorem PeriodCoefficientAlgebra.period_scalar_smul_mem {c : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (T : PeriodCoefficientAlgebra g M c B)
    (r e : Der_100 g M) : distinguished_period_scalar g • period_grid_scalar M r e ∈ period_grid_submodule_1 M B := by
  refine T.mem_of_theta_null_smul_mem r e fun a b ha hb => ?_
  obtain ⟨l, hl, H0, H2⟩ := period_fourfold_product_sum_identity hM h2 (matrix_condition_of_compatible_rank_data ha hb)
  choose β hβ using fun x => T.exists_scalar_preimage hM (hl x)
  have heq : (2 ^ g * T.null a * T.null b) • (distinguished_period_scalar g • period_grid_scalar M r e) =
      ∑ x, (β x * T.null x.1 * T.null x.2.1 * T.null x.2.2.1) • grid_period_scalar M x.2.2.2 := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp only [Algebra.smul_def, Algebra.algebraMap_self_apply, map_mul, map_pow, map_ofNat, T.map_theta_null, hβ]
    cases t with
    | none =>
      have := congrArg (distinguished_period_scalar g ^ 3 * ·) H0
      simp only [Finset.mul_sum, mul_zero] at this
      simp only [period_grid_scalar, Option.elim_none, mul_zero, period_coordinate_none]
      refine (Eq.trans (Finset.sum_congr rfl fun x _ => ?_) this).symm
      ring
    | some p =>
      have := congrArg (distinguished_period_scalar g ^ 4 * period_scalar g * ·) (H2 p.1.1 p.1.2)
      simp only [Finset.mul_sum] at this
      simp only [period_grid_scalar, Option.elim_some, period_coordinate_some]
      convert this using 1
      · ring
      · exact Finset.sum_congr rfl fun x _ => by ring
  rw [heq]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem PeriodCoefficientAlgebra.normalized_period_mem {c : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (T : PeriodCoefficientAlgebra g M c B)
    (a b : Der_100 g M) : (distinguished_period_scalar g)⁻¹ • period_grid_pairing M a b ∈ period_grid_submodule M B := by
  refine T.mem_of_theta_null_smul_mem a b fun c₁ c₂ hc₁ hc₂ => ?_
  obtain ⟨l, hl, H0, H2⟩ := period_coefficient_product_sum_identity hM h2 (matrix_condition_of_compatible_rank_data hc₁ hc₂)
  choose β hβ using fun x => T.exists_scalar_preimage hM (hl x)
  have hκ := distinguished_period_scalar_ne_zero (g := g)
  have heq : (2 ^ g * T.null c₁ * T.null c₂) • ((distinguished_period_scalar g)⁻¹ • period_grid_pairing M a b) =
      ∑ x, β x • ((period_derivation_coefficient 0 M x.1 * period_derivation_coefficient 0 M x.2.1) • (T.null x.2.2.1 • grid_period_scalar M x.2.2.2 +
        T.null x.2.2.2 • grid_period_scalar M x.2.2.1 + distinguished_period_scalar g • period_grid_scalar M x.2.2.1 x.2.2.2)) := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply]
    simp only [Algebra.smul_def, Algebra.algebraMap_self_apply, map_mul, map_pow, map_ofNat, T.map_theta_null, hβ]
    cases t with
    | none =>
      have := congrArg (2 * distinguished_period_scalar g * ·) H0
      simp only [Finset.mul_sum] at this
      simp only [period_grid_pairing, period_grid_scalar, Option.elim_none, mul_zero, add_zero, period_coordinate_none]
      convert this using 1
      · field_simp
      · exact Finset.sum_congr rfl fun x _ => by ring
    | some p =>
      have := congrArg (distinguished_period_scalar g ^ 2 * period_scalar g * ·) (H2 p.1.1 p.1.2)
      simp only [Finset.mul_sum] at this
      simp only [period_grid_pairing, period_grid_scalar, Option.elim_some, period_coordinate_some]
      convert this using 1
      · field_simp
      · exact Finset.sum_congr rfl fun x _ => by ring
  rw [heq]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.1, x.2.1, _, ?_, rfl⟩)
  exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))) (T.period_scalar_smul_mem hM h2 _ _)

end Lift

end w_arith.AbelianHeights_1
