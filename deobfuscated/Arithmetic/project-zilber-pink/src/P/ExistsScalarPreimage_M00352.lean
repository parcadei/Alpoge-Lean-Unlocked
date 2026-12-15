module
public import P.PeriodCoefficientAlgebra_M81914
public import P.RealFourMatrixApply_M00652
public import P.NormalizedAevalMemChart_M58367

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses w_arith.number_field_valuation_condition_1

private theorem period_algebra_map_eq_1 (F : polynomial_index_space_1 g) :
    period_algebra_map g F = algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) (polynomial_algebra_map g F) := rfl

theorem period_derivation_fraction_eq_zero (j : Fin g) (x : FractionRing (polynomial_index_space_1 g)) :
    period_coord_derivation j (period_fraction_map g x) = 0 := by
  have hb : ∀ F : polynomial_index_space_1 g,
      period_coord_derivation j (period_fraction_map g (algebraMap (polynomial_index_space_1 g) (FractionRing (polynomial_index_space_1 g)) F)) = 0 := by
    intro F
    rw [period_fraction_map, IsFractionRing.lift_algebraMap]
    change period_coord_derivation j (period_algebra_map g F) = 0
    rw [period_algebra_map_eq_1, period_derivation_base_scalar, coordinate_derivation_map_eq_zero, map_zero]
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := polynomial_index_space_1 g) x
  rw [map_div₀, Derivation.leibniz_div, hb, hb]
  simp

private theorem residue_character_pow {M : ℕ} (hM : 0 < M) : residue_character_component M ^ (8 * M) = exp (2 * Real.pi * I / M) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [residue_character_component, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem PeriodCoefficientAlgebra.exists_scalar_preimage {M c : ℕ} {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)] (hM : 0 < M)
    (T : PeriodCoefficientAlgebra g M c B) {x : ℂ} (hx : x ∈ level_coefficient_ring M) :
    ∃ b : B, algebraMap B (period_scalar_algebra g) b = algebraMap ℂ (period_scalar_algebra g) x := by
  rw [level_coefficient_ring] at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨T.root ^ (8 * M), by rw [map_pow, T.polynomial_parameter_eq, ← map_pow, residue_character_pow hM]⟩
  | algebraMap n => exact ⟨n, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨b, hb⟩, b', hb'⟩ := And.intro hx hy
    exact ⟨b + b', by rw [(algebraMap B (period_scalar_algebra g)).map_add, (algebraMap ℂ (period_scalar_algebra g)).map_add, hb, hb']⟩
  | mul x y _ _ hx hy =>
    obtain ⟨⟨b, hb⟩, b', hb'⟩ := And.intro hx hy
    exact ⟨b * b', by rw [(algebraMap B (period_scalar_algebra g)).map_mul, (algebraMap ℂ (period_scalar_algebra g)).map_mul, hb, hb']⟩

private abbrev admissible_support_index (g M : ℕ) :=
  Der_100 g M × Der_100 g M × Der_100 g M × Der_100 g M

private theorem mem_of_smul_mem_of_span_eq_top {B V : Type} [CommRing B] [AddCommGroup V] [Module B V] {S : Submodule B V}
    {v : V} {s : Set B} (hs : Ideal.span s = ⊤) (h : ∀ β ∈ s, β • v ∈ S) : v ∈ S := by
  have hle : Ideal.span s ≤ S.comap (LinearMap.toSpanSingleton B V v) :=
    Ideal.span_le.2 fun β hβ => by simpa using h β hβ
  rw [hs] at hle
  simpa using hle (Submodule.mem_top : (1 : B) ∈ ⊤)

private theorem exists_compatible_theta_characteristic {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (a b c : Der_100 g M) :
    ∃ s : Der_100 g M, ∀ d, rank_data_compatible d s → rank_quadruple_relation a b c d := by
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  refine ⟨(fun j => ⟨((a.1 j : ℕ) + b.1 j + c.1 j) % 2, by omega⟩,
    fun j => ⟨((a.2 j : ℕ) + b.2 j + c.2 j) % 2, by omega⟩), fun d hd j => ?_⟩
  have h1 : (d.1 j : ℕ) % 2 = ((a.1 j : ℕ) + b.1 j + c.1 j) % 2 % 2 := (hd j).1
  have h_loc_21736 : (d.2 j : ℕ) % 2 = ((a.2 j : ℕ) + b.2 j + c.2 j) % 2 % 2 := (hd j).2
  constructor <;> rw [Nat.even_iff] <;> omega

private theorem PeriodCoefficientAlgebra.derivation_rank_localization {M c₀ : ℕ} {B V : Type} [CommRing B] [Algebra B (period_scalar_algebra g)]
    [AddCommGroup V] [Module B V] (hM : 0 < M) (h2 : 2 ∣ M) (T : PeriodCoefficientAlgebra g M c₀ B) {S : Submodule B V}
    {v : V} (a b : Der_100 g M) (n : ℕ)
    (h : ∀ c d, rank_quadruple_relation a b c d → ((2 : B) ^ n * T.null c * T.null d) • v ∈ S) : v ∈ S := by
  refine mem_of_smul_mem_of_span_eq_top (T.polynomial_data_eq_1 a) ?_
  rintro _ ⟨c, -, rfl⟩
  obtain ⟨s, hs⟩ := exists_compatible_theta_characteristic hM h2 a b c
  refine mem_of_smul_mem_of_span_eq_top (T.polynomial_data_eq_1 s) ?_
  rintro _ ⟨d, hd, rfl⟩
  rw [smul_smul, ← Submodule.smul_mem_iff_of_isUnit S (T.is_unit_two_of_odd_char.pow n), smul_smul]
  convert h c d (hs d hd) using 2
  ring

private theorem PeriodCoefficientAlgebra.period_derivation_base_scalar {M c : ℕ} {B : Type} [CommRing B]
    [Algebra B (period_scalar_algebra g)] (T : PeriodCoefficientAlgebra g M c B) (j : Fin g) (b : B) :
    period_coord_derivation j (algebraMap B (period_scalar_algebra g) b) = 0 := by
  obtain ⟨x, hx⟩ := RingHom.mem_range.1 (T.mem_range b)
  rw [← hx, period_derivation_fraction_eq_zero]

private def PeriodCoefficientAlgebra.period_derivation {M c : ℕ} {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)]
    (T : PeriodCoefficientAlgebra g M c B) (j : Fin g) : Derivation B (period_scalar_algebra g) (period_scalar_algebra g) :=
  Derivation.mk'
    { toFun := period_coord_derivation j
      map_add' := (period_coord_derivation j).map_add
      map_smul' := fun b f => by
        simp only [RingHom.id_apply, Algebra.smul_def, Derivation.leibniz, T.period_derivation_base_scalar,
          mul_zero, add_zero, Algebra.algebraMap_self_apply] }
    fun f f' => (period_coord_derivation j).leibniz f f'

private theorem PeriodCoefficientAlgebra.period_derivation_eq_coordinate {M c : ℕ} {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)]
    (T : PeriodCoefficientAlgebra g M c B) (j : Fin g) (f : period_scalar_algebra g) : T.period_derivation j f = period_coord_derivation j f := rfl

private theorem period_derivative_relation (M : ℕ) (j : Fin g) (a : Der_100 g M) :
    period_coord_derivation j (algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) (theta_period_value M a)) =
      algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) (standard_matrix_index g * rank_condition_matrix_data {j} M 1 a) := by
  rw [period_derivation_base_scalar, theta_period_value, Derivation.leibniz,
    coordinate_derivation_period_matrix, coordinate_derivation_cons, smul_zero, add_zero, smul_eq_mul, Multiset.cons_zero]

private def period_scalar_of_rank_data (M : ℕ) (b : Der_100 g M) : period_scalar_algebra g :=
  algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) (standard_matrix_index g ^ 4 * rank_condition_matrix_data 0 M 2 b)

private theorem holomorphic_ext {f f' : matrix_index_family_3 g} (h : ∀ x, holomorphic_subalgebra.value_1 x f = holomorphic_subalgebra.value_1 x f') :
    f = f' := Subtype.ext (funext h)

private theorem matrix_scaling_relation (x : period_domain_open g) (s : Multiset (Fin g)) (M : ℕ) (r : ℂ)
    (c : Der_100 g M) : holomorphic_subalgebra.value_1 x (rank_condition_matrix_data s M r c) =
      theta_partial_derivative s M (matrix_of_coordinates fun t => x.1 (.inl t)) (r • fun j => x.1 (.inr (some j))) c := rfl

private theorem value_right_coordinate (x : period_domain_open g) : holomorphic_subalgebra.value_1 x (standard_matrix_index g) = x.1 (.inr none) := rfl

private theorem value_left_coordinate (x : period_domain_open g) :
    holomorphic_subalgebra.value_1 x (polynomial_algebra_map g (distinguished_polynomial_index g)) = x.1 (.inl none) := rfl

private theorem theta_partial_at_zero (x : period_domain_open g) (s : Multiset (Fin g)) (M : ℕ)
    (c : Der_100 g M) : holomorphic_subalgebra.value_1 x (polynomial_algebra_map g (polynomial_index_of_multiset s M c)) =
      theta_partial_derivative s M (matrix_of_coordinates fun t => x.1 (.inl t)) 0 c := rfl

private theorem theta_derivative_product_relation {M : ℕ} {a b c d : Der_100 g M} (l : admissible_support_index g M → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ (z : Fin g → ℂ) (j : Fin g),
      (2 : ℂ) ^ g * theta_partial_derivative 0 M τ 0 c * theta_partial_derivative 0 M τ 0 d *
          (theta_partial_derivative 0 M τ z b * theta_partial_derivative {j} M τ z a - theta_partial_derivative 0 M τ z a * theta_partial_derivative {j} M τ z b) =
        ∑ x : admissible_support_index g M, l x * theta_partial_derivative 0 M τ z x.1 * theta_partial_derivative 0 M τ z x.2.1 *
          theta_partial_derivative 0 M τ 0 x.2.2.1 * theta_partial_derivative {j} M τ 0 x.2.2.2) (j : Fin g) :
    (2 : period_scalar_algebra g) ^ g * period_algebra_map g (theta_constant M c) * period_algebra_map g (theta_constant M d) *
        (period_scalar_of_rank_data_1 M b * period_coord_derivation j (period_scalar_of_rank_data_1 M a) -
          period_scalar_of_rank_data_1 M a * period_coord_derivation j (period_scalar_of_rank_data_1 M b)) =
      ∑ x : admissible_support_index g M, algebraMap ℂ (period_scalar_algebra g) (l x) * period_scalar_of_rank_data_1 M x.1 * period_scalar_of_rank_data_1 M x.2.1 *
        period_algebra_map g (theta_constant M x.2.2.1) * period_generator M x.2.2.2 j := by
  have hA :
      (2 : matrix_index_family_3 g) ^ g * polynomial_algebra_map g (theta_constant M c) * polynomial_algebra_map g (theta_constant M d) *
          (theta_period_value M b * (standard_matrix_index g * rank_condition_matrix_data {j} M 1 a) -
            theta_period_value M a * (standard_matrix_index g * rank_condition_matrix_data {j} M 1 b)) =
        ∑ x : admissible_support_index g M, algebraMap ℂ (matrix_index_family_3 g) (l x) * theta_period_value M x.1 * theta_period_value M x.2.1 *
          polynomial_algebra_map g (theta_constant M x.2.2.1) * polynomial_algebra_map g (distinguished_polynomial_index g * polynomial_index_of_multiset {j} M x.2.2.2) := by
    refine holomorphic_ext fun x => ?_
    have h := congrArg (fun t => x.1 (.inr none) ^ 2 * x.1 (.inl none) ^ 2 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))) j)
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      theta_period_value, theta_constant, matrix_scaling_relation, value_right_coordinate, value_left_coordinate,
      theta_partial_at_zero, one_smul]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (matrix_index_family_3 g) (period_scalar_algebra g)) hA
  simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (matrix_index_family_3 g) (period_scalar_algebra g)] at h
  simp only [period_scalar_of_rank_data_1, period_derivative_relation, period_generator, period_algebra_map_eq_1, map_mul]
  linear_combination h

private theorem theta_derivative_duplication_relation {M : ℕ} {e b c d : Der_100 g M} (l : admissible_support_index g M → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ (z : Fin g → ℂ) (j : Fin g),
      (2 : ℂ) ^ (g + 1) * theta_partial_derivative {j} M τ 0 e * theta_partial_derivative 0 M τ ((2 : ℂ) • z) b *
          theta_partial_derivative 0 M τ 0 c * theta_partial_derivative 0 M τ 0 d =
        ∑ x : admissible_support_index g M, l x * theta_partial_derivative 0 M τ z x.1 * theta_partial_derivative 0 M τ z x.2.1 *
          (theta_partial_derivative 0 M τ z x.2.2.2 * theta_partial_derivative {j} M τ z x.2.2.1 -
            theta_partial_derivative 0 M τ z x.2.2.1 * theta_partial_derivative {j} M τ z x.2.2.2)) (j : Fin g) :
    (2 : period_scalar_algebra g) ^ (g + 1) * period_generator M e j * period_scalar_of_rank_data M b * period_algebra_map g (theta_constant M c) *
        period_algebra_map g (theta_constant M d) =
      period_algebra_map g (distinguished_polynomial_index g) ^ 3 * ∑ x : admissible_support_index g M, algebraMap ℂ (period_scalar_algebra g) (l x) *
        period_scalar_of_rank_data_1 M x.1 * period_scalar_of_rank_data_1 M x.2.1 *
        (period_scalar_of_rank_data_1 M x.2.2.2 * period_coord_derivation j (period_scalar_of_rank_data_1 M x.2.2.1) -
          period_scalar_of_rank_data_1 M x.2.2.1 * period_coord_derivation j (period_scalar_of_rank_data_1 M x.2.2.2)) := by
  have hA :
      (2 : matrix_index_family_3 g) ^ (g + 1) * polynomial_algebra_map g (distinguished_polynomial_index g * polynomial_index_of_multiset {j} M e) *
          (standard_matrix_index g ^ 4 * rank_condition_matrix_data 0 M 2 b) * polynomial_algebra_map g (theta_constant M c) *
          polynomial_algebra_map g (theta_constant M d) =
        polynomial_algebra_map g (distinguished_polynomial_index g) ^ 3 * ∑ x : admissible_support_index g M, algebraMap ℂ (matrix_index_family_3 g) (l x) *
          theta_period_value M x.1 * theta_period_value M x.2.1 *
          (theta_period_value M x.2.2.2 * (standard_matrix_index g * rank_condition_matrix_data {j} M 1 x.2.2.1) -
            theta_period_value M x.2.2.1 * (standard_matrix_index g * rank_condition_matrix_data {j} M 1 x.2.2.2)) := by
    refine holomorphic_ext fun x => ?_
    have h := congrArg (fun t => x.1 (.inl none) ^ 3 * x.1 (.inr none) ^ 4 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))) j)
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      theta_period_value, theta_constant, matrix_scaling_relation, value_right_coordinate, value_left_coordinate,
      theta_partial_at_zero, one_smul, Finset.mul_sum]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (matrix_index_family_3 g) (period_scalar_algebra g)) hA
  simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (matrix_index_family_3 g) (period_scalar_algebra g)] at h
  simp only [period_scalar_of_rank_data_1, period_derivative_relation, period_generator, period_scalar_of_rank_data, period_algebra_map_eq_1,
    map_mul, map_pow]
  linear_combination h

private theorem theta_fourth_power_relation {M : ℕ} {c : Der_100 g M} (l : admissible_support_index g M → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ z : Fin g → ℂ,
      (2 : ℂ) ^ g * theta_partial_derivative 0 M τ z c ^ 4 =
        ∑ x : admissible_support_index g M, l x * theta_partial_derivative 0 M τ ((2 : ℂ) • z) x.1 * theta_partial_derivative 0 M τ 0 x.2.1 *
          theta_partial_derivative 0 M τ 0 x.2.2.1 * theta_partial_derivative 0 M τ 0 x.2.2.2) :
    period_algebra_map g (distinguished_polynomial_index g) ^ 3 * ((2 : period_scalar_algebra g) ^ g * period_scalar_of_rank_data_1 M c ^ 4) =
      ∑ x : admissible_support_index g M, algebraMap ℂ (period_scalar_algebra g) (l x) * period_scalar_of_rank_data M x.1 * period_algebra_map g (theta_constant M x.2.1) *
        period_algebra_map g (theta_constant M x.2.2.1) * period_algebra_map g (theta_constant M x.2.2.2) := by
  have hA :
      polynomial_algebra_map g (distinguished_polynomial_index g) ^ 3 * ((2 : matrix_index_family_3 g) ^ g * theta_period_value M c ^ 4) =
        ∑ x : admissible_support_index g M, algebraMap ℂ (matrix_index_family_3 g) (l x) * (standard_matrix_index g ^ 4 * rank_condition_matrix_data 0 M 2 x.1) *
          polynomial_algebra_map g (theta_constant M x.2.1) * polynomial_algebra_map g (theta_constant M x.2.2.1) *
          polynomial_algebra_map g (theta_constant M x.2.2.2) := by
    refine holomorphic_ext fun x => ?_
    have h := congrArg (fun t => x.1 (.inl none) ^ 3 * x.1 (.inr none) ^ 4 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))))
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      theta_period_value, theta_constant, matrix_scaling_relation, value_right_coordinate, value_left_coordinate,
      theta_partial_at_zero, one_smul]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (matrix_index_family_3 g) (period_scalar_algebra g)) hA
  simp only [map_mul, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (matrix_index_family_3 g) (period_scalar_algebra g)] at h
  simp only [period_scalar_of_rank_data_1, period_scalar_of_rank_data, period_algebra_map_eq_1, map_mul, map_pow]
  linear_combination h

private theorem distinguished_period_ne_zero : period_algebra_map g (distinguished_polynomial_index g) ≠ 0 := fun h => by
  obtain ⟨t, ht⟩ := siegel_coordinates_nonempty (g := g)
  exact one_ne_zero (congrArg (fun f : polynomial_index_space_1 g => f.1 ⟨fun o => o.elim 1 t, ht⟩)
    (period_algebra_map_injective (h.trans (period_algebra_map g).map_zero.symm)) : (1 : ℂ) = 0)

private theorem PeriodCoefficientAlgebra.period_derivation_wronskian_mem_span {M c : ℕ} {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)] (hM : 0 < M)
    (h2 : 2 ∣ M) (T : PeriodCoefficientAlgebra g M c B) (a b : Der_100 g M) :
    (fun j : Fin g => period_scalar_of_rank_data_1 M b * T.period_derivation j (period_scalar_of_rank_data_1 M a) -
      period_scalar_of_rank_data_1 M a * T.period_derivation j (period_scalar_of_rank_data_1 M b)) ∈
        Submodule.span B {v : Fin g → period_scalar_algebra g | ∃ w ∈ local_sq_error_cutoff_estimate B (period_scalar_of_rank_data_1 (g := g) M) 2, ∃ e,
          v = w • period_generator M e} := by
  refine T.derivation_rank_localization hM h2 a b g fun c₁ d hcd => ?_
  obtain ⟨l, hl, hrel⟩ := exists_theta_product_coefficients hM h2 hcd
  choose β hβ using fun x => T.exists_scalar_preimage hM (hl x)
  have key : ((2 : B) ^ g * T.null c₁ * T.null d) • (fun j => period_scalar_of_rank_data_1 M b *
      T.period_derivation j (period_scalar_of_rank_data_1 M a) - period_scalar_of_rank_data_1 M a * T.period_derivation j (period_scalar_of_rank_data_1 M b)) =
      ∑ x : admissible_support_index g M, (β x * T.null x.2.2.1) •
        ((period_scalar_of_rank_data_1 M x.1 * period_scalar_of_rank_data_1 M x.2.1) • period_generator M x.2.2.2) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul (algebraMap B _), map_pow (algebraMap B _), map_ofNat (algebraMap B _),
      T.local_polynomial_eq, hβ, PeriodCoefficientAlgebra.period_derivation_eq_coordinate]
    exact (theta_derivative_product_relation l hrel j).trans (Finset.sum_congr rfl fun x _ => by ring)
  rw [key]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, local_cutoff_mul_mem (coordinate_mem_degree_one _ x.1) (coordinate_mem_degree_one _ x.2.1), x.2.2.2, rfl⟩)

private theorem PeriodCoefficientAlgebra.normalized_period_smul_generator_mem_span {M c : ℕ} {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)]
    (hM : 0 < M) (h2 : 2 ∣ M) (T : PeriodCoefficientAlgebra g M c B) (b e : Der_100 g M) :
    (period_scalar_of_rank_data M b / period_algebra_map g (distinguished_polynomial_index g) ^ 3) • period_generator M e ∈
      Submodule.span B {v : Fin g → period_scalar_algebra g | ∃ w ∈ local_sq_error_cutoff_estimate B (period_scalar_of_rank_data_1 (g := g) M) 2, ∃ a b,
        v = w • fun j : Fin g =>
        period_scalar_of_rank_data_1 M b * T.period_derivation j (period_scalar_of_rank_data_1 M a) -
          period_scalar_of_rank_data_1 M a * T.period_derivation j (period_scalar_of_rank_data_1 M b)} := by
  refine T.derivation_rank_localization hM h2 e b (g + 1) fun c₁ d hcd => ?_
  obtain ⟨l, hl, hrel⟩ := exists_theta_duplication_coefficients hM h2 hcd
  choose β hβ using fun x => T.exists_scalar_preimage hM (hl x)
  have hκ := pow_ne_zero 3 (distinguished_period_ne_zero (g := g))
  have key : ((2 : B) ^ (g + 1) * T.null c₁ * T.null d) •
      ((period_scalar_of_rank_data M b / period_algebra_map g (distinguished_polynomial_index g) ^ 3) • period_generator M e) =
      ∑ x : admissible_support_index g M, β x • ((period_scalar_of_rank_data_1 M x.1 * period_scalar_of_rank_data_1 M x.2.1) • fun j =>
        period_scalar_of_rank_data_1 M x.2.2.2 * T.period_derivation j (period_scalar_of_rank_data_1 M x.2.2.1) -
          period_scalar_of_rank_data_1 M x.2.2.1 * T.period_derivation j (period_scalar_of_rank_data_1 M x.2.2.2)) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul (algebraMap B _), map_pow (algebraMap B _), map_ofNat (algebraMap B _),
      T.local_polynomial_eq, hβ, PeriodCoefficientAlgebra.period_derivation_eq_coordinate]
    calc _ = (2 : period_scalar_algebra g) ^ (g + 1) * period_generator M e j * period_scalar_of_rank_data M b *
          period_algebra_map g (theta_constant M c₁) * period_algebra_map g (theta_constant M d) / period_algebra_map g (distinguished_polynomial_index g) ^ 3 := by
          ring
      _ = period_algebra_map g (distinguished_polynomial_index g) ^ 3 * (∑ x : admissible_support_index g M, algebraMap ℂ (period_scalar_algebra g) (l x) *
          period_scalar_of_rank_data_1 M x.1 * period_scalar_of_rank_data_1 M x.2.1 *
          (period_scalar_of_rank_data_1 M x.2.2.2 * period_coord_derivation j (period_scalar_of_rank_data_1 M x.2.2.1) -
            period_scalar_of_rank_data_1 M x.2.2.1 * period_coord_derivation j (period_scalar_of_rank_data_1 M x.2.2.2))) /
            period_algebra_map g (distinguished_polynomial_index g) ^ 3 := by rw [theta_derivative_duplication_relation l hrel j]
      _ = _ := by
          rw [mul_div_cancel_left₀ _ hκ]
          exact Finset.sum_congr rfl fun x _ => by ring
  rw [key]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, local_cutoff_mul_mem (coordinate_mem_degree_one _ x.1) (coordinate_mem_degree_one _ x.2.1), x.2.2.1, x.2.2.2, rfl⟩)

private theorem PeriodCoefficientAlgebra.period_fourth_pow_smul_generator_mem_span {M c : ℕ} {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)]
    (hM : 0 < M) (h2 : 2 ∣ M) (T : PeriodCoefficientAlgebra g M c B) (c₁ e : Der_100 g M) :
    period_scalar_of_rank_data_1 M c₁ ^ 4 • period_generator M e ∈
      Submodule.span B {v : Fin g → period_scalar_algebra g | ∃ w ∈ local_sq_error_cutoff_estimate B (period_scalar_of_rank_data_1 (g := g) M) 2, ∃ a b,
        v = w • fun j : Fin g =>
        period_scalar_of_rank_data_1 M b * T.period_derivation j (period_scalar_of_rank_data_1 M a) -
          period_scalar_of_rank_data_1 M a * T.period_derivation j (period_scalar_of_rank_data_1 M b)} := by
  obtain ⟨l, hl, hrel⟩ := exists_theta_expansion_1 hM h2 c₁
  choose β hβ using fun x => T.exists_scalar_preimage hM (hl x)
  have hκ := pow_ne_zero 3 (distinguished_period_ne_zero (g := g))
  rw [← Submodule.smul_mem_iff_of_isUnit _ (T.is_unit_two_of_odd_char.pow g)]
  have key : (2 : B) ^ g • (period_scalar_of_rank_data_1 M c₁ ^ 4 • period_generator M e) =
      ∑ x : admissible_support_index g M, (β x * T.null x.2.1 * T.null x.2.2.1 * T.null x.2.2.2) •
        ((period_scalar_of_rank_data M x.1 / period_algebra_map g (distinguished_polynomial_index g) ^ 3) • period_generator M e) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul (algebraMap B _), map_pow (algebraMap B _), map_ofNat (algebraMap B _),
      T.local_polynomial_eq, hβ]
    calc _ = period_algebra_map g (distinguished_polynomial_index g) ^ 3 * ((2 : period_scalar_algebra g) ^ g * period_scalar_of_rank_data_1 M c₁ ^ 4) /
          period_algebra_map g (distinguished_polynomial_index g) ^ 3 * period_generator M e j := by
          rw [mul_div_cancel_left₀ _ hκ]
          ring
      _ = _ := by
          rw [theta_fourth_power_relation l hrel, Finset.sum_div, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
  rw [key]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (T.normalized_period_smul_generator_mem_span hM h2 x.1 e)

private theorem PeriodCoefficientAlgebra.map_minor_eq_mul_det {M c : ℕ} {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)]
    (T : PeriodCoefficientAlgebra g M c B) (E : Fin g → Der_100 g M) :
    algebraMap B (period_scalar_algebra g) (T.minor E) =
      period_scalar_1 g c * (Matrix.of fun i j => period_generator M (E i) j).det := by
  have hm : (Matrix.of fun i j => period_generator M (E i) j) =
      (period_algebra_map g).mapMatrix (distinguished_polynomial_index g • Matrix.of fun i j => polynomial_index_of_multiset {j} M (E i)) := by
    ext i j
    rfl
  rw [T.matrix_strict_bound, period_scalar_1, rank_index_polynomial, hm, ← AlgHom.map_det, det_smul, Fintype.card_fin, mul_assoc,
    ← map_mul]
  congr 2
  ring

theorem PeriodCoefficientAlgebra.exists_period_derivation_model {M c : ℕ} {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : PeriodCoefficientAlgebra g M c B) : ∃ P : GeneratingPointData B (Der_100 g M) g (period_scalar_of_rank_data_1 M),
      (∀ j f, P.deriv j f = period_coord_derivation j f) ∧ P.index_eq = period_generator M ∧
        P.volume = period_scalar_1 g c ∧ P.minor = T.minor :=
  ⟨{ deriv := T.period_derivation
     index_eq := period_generator M
     volume := period_scalar_1 g c
     minor := T.minor
     matrix_strict_bound := T.map_minor_eq_mul_det
     ideal_matrix_eq := T.ideal_matrix_eq
     wronskian := T.period_derivation_wronskian_mem_span hM h2
     gradient := T.period_fourth_pow_smul_generator_mem_span hM h2 }, fun _ _ => rfl, rfl, rfl, rfl⟩

end w_arith.AbelianHeights_1
