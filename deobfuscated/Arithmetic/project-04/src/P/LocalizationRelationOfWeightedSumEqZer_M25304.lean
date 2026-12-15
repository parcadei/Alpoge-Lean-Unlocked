module
public import P.MemErrorCutoffSucc_M25607
public import P.Value_M21121
public import P.WittGrowthCondition_M00354

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial w_arith.number_field_valuation_condition_1 TensorProduct

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

variable (K) in
def localization_relation_of_weighted_sum_eq_zero (h : R) : Subalgebra R K := Algebra.adjoin R {(algebraMap R K h)⁻¹}

def relation_term_combination {ι : Type} (y : ι → K) {m : ℕ} (β : Fin m → ι) : K := ∏ i, y (β i)

theorem monomial_mem_span_1 (B : Type) [CommRing B] [Algebra B K] {ι : Type} (y : ι → K) {m : ℕ}
    (β : Fin m → ι) : relation_term_combination y β ∈ local_sq_error_cutoff_estimate B y m := by
  induction m with
  | zero => simp [relation_term_combination, local_sq_error_cutoff_estimate, Submodule.one_eq_span]
  | succ m ih =>
    rw [relation_term_combination, Fin.prod_univ_castSucc, local_sq_error_cutoff_estimate, pow_succ]
    exact Submodule.mul_mem_mul (ih _) (Submodule.subset_span ⟨_, rfl⟩)

variable (R K) in
structure ProjectiveChartData (g : ℕ) where
  index_type : Type
  rank_condition_eq : Type
  Open : Type
  CommonFormallyEtaleHypersurfaceChart : Type
  Frame : Type
  Member : Type
  [h_arg_13786 : Fintype index_type]
  [h_arg_769 : LinearOrder index_type]
  [h_arg_8351 : Fintype rank_condition_eq]
  [h_arg_3950 : Fintype Open]
  [h_arg_10031 : Fintype CommonFormallyEtaleHypersurfaceChart]
  [h_arg_6465 : Fintype Frame]
  [h_arg_4094 : Fintype Member]
  [h_arg_8283 : DecidableEq Member]
  injective : Function.Injective (algebraMap R K)
  scale : K →+* K
  exists_sum : ∀ r : R, ∃ (D : ℕ) (c : ℕ → R),
    (∀ d, scale (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧ r = ∑ d ∈ Finset.range D, c d
  coord : index_type → K
  selected_coordinate_ne_zero_of_minor_ne_zero : ∀ a, coord a ≠ 0
  local_condition_eq : ∀ a, scale (coord a) = coord a
  origin : index_type
  den : Open → R
  den_ne_zero : ∀ k, den k ≠ 0
  exists_power_bound : ∀ k, ∃ d : ℕ, scale (algebraMap R K (den k)) = 2 ^ d * algebraMap R K (den k)
  deriv : Fin g → Derivation R K K
  index_eq : rank_condition_eq → Fin g → K
  volume : K
  minor : (Fin g → rank_condition_eq) → R
  unit_value_1 : ℕ
  zero_value : ℕ
  local_chart_condition : ∀ j f, scale (deriv j f) = deriv j (scale f)
  coordinate_condition_1 : ∀ e j, scale (index_eq e j) = 2 ^ unit_value_1 * index_eq e j
  polynomial_relation_2 : scale volume = 2 ^ zero_value * volume
  polynomial_eq_1 : ∀ k, GeneratingPointData (localization_relation_of_weighted_sum_eq_zero K (den k)) rank_condition_eq g coord
  local_polynomial_condition_4 : ∀ k j f, (polynomial_eq_1 k).deriv j f = deriv j f
  parameter_condition : ∀ k, (polynomial_eq_1 k).index_eq = index_eq
  mem_chart : ∀ k, (polynomial_eq_1 k).volume = volume
  local_specialization : ∀ k E, (polynomial_eq_1 k).minor E = algebraMap R _ (minor E)
  smooth : ∀ k c, Algebra.Smooth (localization_relation_of_weighted_sum_eq_zero K (den k)) (exists_chart_for_parameter_fiber (localization_relation_of_weighted_sum_eq_zero K (den k)) coord c)
  faithful : ∀ k c, (polynomial_eq_1 k).is_admissible_coordinate c
  eventually_filtration_succ_eq : ∀ k, coordinate_tuple_condition_2 (localization_relation_of_weighted_sum_eq_zero K (den k)) coord
  order : ℕ
  frobenius_lift_approximation : ∀ k (B' : Type) [CommRing B'] [Algebra (localization_relation_of_weighted_sum_eq_zero K (den k)) B'] (q m : ℕ), order ≤ m →
    curve_open_pair_data.witt_growth_condition
      (curve_open_pair_data.tensor_mul_var (RingHom.ker (aeval (R := localization_relation_of_weighted_sum_eq_zero K (den k)) coord)) (Unit →₀ B'))
      (curve_open_pair_data.tensor_degree_filtration (RingHom.ker (aeval (R := localization_relation_of_weighted_sum_eq_zero K (den k)) coord)) (Unit →₀ B')) q m
  rank : ℕ
  projective : ∀ k, Module.Projective (localization_relation_of_weighted_sum_eq_zero K (den k)) (local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K (den k)) coord order)
  finrank_eq : ∀ k, Module.finrank (localization_relation_of_weighted_sum_eq_zero K (den k)) (local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K (den k)) coord order) = rank + 1
  padic_coordinate_eval : CommonFormallyEtaleHypersurfaceChart → (Fin (order + 2) → index_type) → R
  degree_growth_parameter_bound : ℕ
  local_eq_of_bound : ∀ l γ,
    scale (algebraMap R K (padic_coordinate_eval l γ)) = 2 ^ degree_growth_parameter_bound * algebraMap R K (padic_coordinate_eval l γ)
  form : ∀ k, CommonFormallyEtaleHypersurfaceChart → local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K (den k)) coord (order + 2) →ₗ[localization_relation_of_weighted_sum_eq_zero K (den k)] localization_relation_of_weighted_sum_eq_zero K (den k)
  coefficient_bound_5 : ∀ k l γ, form k l ⟨relation_term_combination coord γ, monomial_mem_span_1 _ _ _⟩ = algebraMap R _ (padic_coordinate_eval l γ)
  local_polynomial_condition_3 : ∀ k, ∃ s : CommonFormallyEtaleHypersurfaceChart → local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K (den k)) coord (order + 2), ∀ t, t = ∑ l, form k l t • s l
  reduction_of_canonical_height_hypotheses : ℕ
  independent : ∀ k (A : Type) [Field A] (x : localization_relation_of_weighted_sum_eq_zero K (den k) →+* A), (reduction_of_canonical_height_hypotheses : A) ≠ 0 → ∃ β : Fin rank → Fin order → index_type,
    LinearIndependent A fun b (l : (Fin g → rank_condition_eq) × Fin g × CommonFormallyEtaleHypersurfaceChart) => x (form k l.2.2
      ⟨_, (polynomial_eq_1 k).mem_error_cutoff_succ selected_coordinate_ne_zero_of_minor_ne_zero l.1 l.2.1 origin
        (monomial_mem_span_1 _ coord (β b))⟩)
  exists_point : ∀ k (A : Type) [Field A] (x : localization_relation_of_weighted_sum_eq_zero K (den k) →+* A),
    ∃ e : exists_chart_for_parameter_fiber (localization_relation_of_weighted_sum_eq_zero K (den k)) coord origin →+* A, ∀ b, e (algebraMap _ _ b) = x b
  frame : Frame → Member → R
  jacobian : Frame → R
  vanishing_1 : ℕ
  componentwise_identity : ∀ f i, scale (algebraMap R K (frame f i)) = 2 * algebraMap R K (frame f i)
  frame_condition : ∀ f, scale (algebraMap R K (jacobian f)) = 2 ^ vanishing_1 * algebraMap R K (jacobian f)
  polynomial_instance : ∀ k, Algebra.FormallySmooth ℤ (localization_relation_of_weighted_sum_eq_zero K (den k))
  univariate_coordinate_grading : ∀ k f, valuation_level_condition.ScaledCoordinateDerivations ℤ (fun i => algebraMap R (localization_relation_of_weighted_sum_eq_zero K (den k)) (frame f i))
    (algebraMap R (localization_relation_of_weighted_sum_eq_zero K (den k)) (jacobian f))

attribute [instance] ProjectiveChartData.h_arg_13786 ProjectiveChartData.h_arg_769 ProjectiveChartData.h_arg_8351
  ProjectiveChartData.h_arg_3950 ProjectiveChartData.h_arg_10031 ProjectiveChartData.h_arg_6465 ProjectiveChartData.h_arg_4094
  ProjectiveChartData.h_arg_8283

namespace ProjectiveChartData

variable {g : ℕ} (F : ProjectiveChartData R K g)

structure ResidueFieldSpecialization (k : Type) [Field k] where
  Red : Type
  [h_arg_10902 : CommRing Red]
  [h_arg_667 : IsDomain Red]
  [h_arg_6994 : Algebra k Red]
  red : R →+* Red
  grade : ℕ → Submodule k Red
  [eventually_filtration_succ_eq : GradedAlgebra grade]
  adjoin_range_red_eq_top : Algebra.adjoin k (Set.range red) = ⊤
  reduction_mem_chart : ∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r → red r ∈ grade d
  cast_ne_zero_1 : (F.reduction_of_canonical_height_hypotheses : k) ≠ 0
  den_reduction_ne_zero : ∀ i, red (F.den i) ≠ 0
  jacobian_reduction_ne_zero : ∀ f, red (F.jacobian f) ≠ 0
  mem_range_of_mem_all_dvr : ∀ u v : Red, v ≠ 0 → (∀ i, ∃ n : ℕ, v ∣ red (F.den i) ^ n * u) → v ∣ u
  regular : ∀ (i : F.Open) (L : Type) [Field L] [Algebra Red L] [IsFractionRing Red L]
    [Algebra (localization_relation_of_weighted_sum_eq_zero K (F.den i)) L],
    (∀ r, algebraMap (localization_relation_of_weighted_sum_eq_zero K (F.den i)) L (algebraMap R _ r) = algebraMap Red L (red r)) → ∀ a c,
      (1 : L) ⊗ₜ[localization_relation_of_weighted_sum_eq_zero K (F.den i)] (⟨_, div_coordinate_mem_chart_1 F.coord a c⟩ : exists_chart_for_parameter_fiber (localization_relation_of_weighted_sum_eq_zero K (F.den i)) F.coord c) ∈
        nonZeroDivisors (L ⊗[localization_relation_of_weighted_sum_eq_zero K (F.den i)] exists_chart_for_parameter_fiber (localization_relation_of_weighted_sum_eq_zero K (F.den i)) F.coord c)

attribute [instance] ResidueFieldSpecialization.h_arg_10902 ResidueFieldSpecialization.h_arg_667 ResidueFieldSpecialization.h_arg_6994 ResidueFieldSpecialization.eventually_filtration_succ_eq

def nonzero_of_avoids_subgroup {k : Type} [Field k] (ρ : F.ResidueFieldSpecialization k) : valuation_level_condition.SmoothHomogeneousPresentation k where
  Base := R
  Red := ρ.Red
  AnalyticLocalSection := F.index_type
  Func := Fin F.order → F.index_type
  CommonFormallyEtaleHypersurfaceChart := (Fin g → F.rank_condition_eq) × Fin g × F.CommonFormallyEtaleHypersurfaceChart
  Frame := F.Frame
  Coord := F.Member
  dim := g
  order := F.order
  trace_congruence_successor_bound := F.order + 2
  rank := F.rank
  red := ρ.red
  grade := ρ.grade
  frame := F.frame
  jacobian := F.jacobian
  vanishing_1 := F.vanishing_1
  reduced_jacobian_mem_grade f := ρ.reduction_mem_chart _ _ (F.frame_condition f)
  constant_zero := 0
  degree_growth_parameter_bound := F.degree_growth_parameter_bound + F.zero_value + (g - 1 : ℤ) * F.unit_value_1
  zero_value := -F.zero_value

end ProjectiveChartData

def exists_regular_reconstruction : Prop :=
  ∀ (R K : Type) [CommRing R] [IsNoetherianRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ), 0 < g →
    ∀ (F : ProjectiveChartData R K g) (k : Type) [Field k] (ρ : F.ResidueFieldSpecialization k), Nonempty F.Open →
      ∃ 𝒜 : valuation_level_condition.PolynomialReconstructionConditions (F.nonzero_of_avoids_subgroup ρ),
        (∀ (A : Type) [CommRing A] (x : ρ.Red →+* A) i E,
          IsUnit (x (ρ.red (F.den i * F.minor E))) → ρ.red (F.minor E) ≠ 0 → 𝒜.field_coordinate_relations x) ∧
        ∀ (A : Type) [Field A] (x : ρ.Red →+* A) i, x (ρ.red (F.den i)) ≠ 0 → 𝒜.Regular_1 x

end w_arith.AbelianHeights_1
