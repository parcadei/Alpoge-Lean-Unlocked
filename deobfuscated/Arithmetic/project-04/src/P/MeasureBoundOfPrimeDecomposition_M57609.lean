import P.GradedCoefficientSystem_M31216

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102 Ari_102.Fin_101 Ari_102.int_102
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (preserves_product_and_polynomial Ari_100 admissible_polynomial_family_estimate MonodromySubspaceConditions SubobjectIntervalQuotient TranslatedThresholdFamily HomogeneousEliminationData ModularDivisibilityData WittUnitFamily transform_germ_unique exists_field_extension_of_integral matrix_list_prod_bound)
open Ari_102.Pri_101.PolynomialElimination_2 (Mat_100 RelationTerm Pol_101 uniform_projective_property integer_witt_lift weighted_span_value PolynomialQuotientPresentation weight_filtration_1 weight_filtration weight_filtration_submodule coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero ev)

def exists_compatible_threshold_extension : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p) (n : ℕ)
  (ζ : number_field_zeta_condition.IndependentSum W n) (κ : ℝ) (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (E : B × Bool → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ n)) (d : ModularDivisibilityData ζ κ j E), ∃ X : CompatibleThresholdExtension p W.M j κ, X.toTranslatedThresholdFamily = d.exists_iterate_stable_prime_subset
def polynomial_measure_upper_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ) (c : ℕ)
  (η : ℝ), 0 < η → ∃ s : ℕ, ∀ (M : Fin_101.{0} (preserves_product_and_polynomial p)) (w : SubobjectIntervalQuotient M j c), Nonempty (PolynomialMeasureLift w s η)
def polynomial_measure_condition_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : Fin_101.{0} (preserves_product_and_polynomial p)) (κ : ℝ) (X : TranslatedThresholdFamily p Ω j κ) (P : HomogeneousEliminationData) (D : ℕ) (G : MonodromySubspaceConditions (X.transform_compatible P) (B → ℕ)),
  (∀ H : Set (B → ℕ), G.fg_adjoin_and_is_transcendence_basis H = X.trdeg_of_independent_coordinate_polynomials P (X.C.cell {ω | ∃ h ∈ H, ∀ β, TranslatedThresholdFamily.exists_polynomial_relation_of_finrank_lt (p := p) P D ω β = h β})) →
  ∀ S, X.C.filtration_pair_compatible_1 S → G.GradedWittAction (X.trdeg_of_independent_coordinate_polynomials P S)
def polynomial_measure_condition_10 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : Fin_101.{0} (preserves_product_and_polynomial p)) (κ : ℝ) (X : TranslatedThresholdFamily p Ω j κ) (P : HomogeneousEliminationData) (c : ℕ) (η : ℝ), 0 < η →
  ∀ᶠ D in atTop, WittUnitFamily X D c → Nonempty (ThresholdMeasureWitness X P D η)
def polynomial_measure_lower_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  ∃ π e, PolynomialQuotientPresentation p dep (preserves_product_and_polynomial p) π e ∧ ∀ (Ω : Fin_101.{0} (preserves_product_and_polynomial p)) (κ : ℝ) (X : TranslatedThresholdFamily p Ω (transform_germ_unique dep) κ) (P : HomogeneousEliminationData) (D : ℕ) (η : ℝ),
    0 ≤ P.R + P.Δ → Fintype.card (RelationTerm dep) * (P.R + P.Δ + 2) < p → ThresholdMeasureWitness X P D η → Nonempty (ThresholdEliminationBounds X P η e)
def analytic_measure_condition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (Z : PolynomialMonodromyData p dep), (∀ (a : Mat_100 dep) t u, Z.G.π u * Z.ϱ (MvPolynomial.monomial a 1) * Z.G.π t ≠ 0 →
    ∀ ω : ι → ℝ, relation_term_multiplicity_weight p ω u = relation_term_multiplicity_weight p ω t + weighted_span_value p ω a) ∧
  ∀ φ, MvPolynomial.constantCoeff φ = 1 → IsUnit (Z.ϱ φ)
def polynomial_measure_comparison : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (Z : PolynomialMonodromyData p dep) (h : ℕ), Nonempty (Z.GradedCoefficientSystem h)
def meromorphic_cusp_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω N : Fin_101.{0} (preserves_product_and_polynomial p)) (κ η r : ℝ) (X : TranslatedThresholdFamily p Ω j κ) (P : HomogeneousEliminationData) (G : MonodromySubspaceConditions N (B → ℕ)) (τ : (B → ℕ) → B → ℝ)
  (L : ThresholdSubspaceLift X P η G τ r) (S S' : Ω.Sub Unit), S ≤ X.M P →
  (X.matrix_submodule P ≤ S → X.matrix_submodule P ≤ S' → S' ≤ X.M P → |Con_101.rel S S' - Con_101.rel (L.lift S) (L.lift S')| ≤ η ∧
    Con_101.rel (L.lift (S ⊔ S')) (L.lift S ⊔ L.lift S') ≤ 2 * η) ∧
  (S' ≤ S → eta_100 (L.lift S) - eta_100 (L.lift S') ≤ eta_100 S - eta_100 S' + η)
def projective_bound_condition : Prop := ∀ (b n : ℕ) (a e σ : ℝ) (P : HomogeneousEliminationData), CommonModulusApproximation_1 b n a e σ → P = idempotent_glue_mul b n a e σ →
  80 * b ≤ P.Δ ∧ 8 * P.Δ ≤ P.N ∧ 2 * b * P.Δ = e * P.N ∧ 24 * P.N ≤ σ ∧ 3 * σ ≤ P.A ∧ 8 * b * (P.A * P.N) ≤ σ ^ 2 ∧
    1000 * b * n ≤ σ ∧ b * (P.R + P.Δ + 2) < σ ^ 3
def finite_sum_interval_measure_bound : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (σ c w : ℝ) (T : Finset B), 0 < σ → 0 ≤ w → T.Nonempty →
  (admissible_polynomial_family_estimate j (σ ^ 2)).real {ω | c ≤ ∑ β ∈ T, (ω β).1 ∧ ∑ β ∈ T, (ω β).1 ≤ c + w} ≤ 2 / 5 * w / σ
def polynomial_measure_bound_7 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ) (P : HomogeneousEliminationData),
  (∀ l, dep l ≤ n) → CommonModulusApproximation_1 (Fintype.card (RelationTerm dep)) n a e σ → P = idempotent_glue_mul (Fintype.card (RelationTerm dep)) n a e σ →
  ∃ v : ℝ, 2 * weighted_depth_bound dep n a e ≤ v ∧
    v ≤ (admissible_polynomial_family_estimate (transform_germ_unique dep) (σ ^ 2)).real (P.BoundedProductRing ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}) ∧
    (∀ I : Finset (RelationTerm dep), (admissible_polynomial_family_estimate (transform_germ_unique dep) (σ ^ 2)).real (P.BoundedProductRing ∩ {ω | ∀ β,
      P.y ω β - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) ≤ 3 * v) ∧
    (admissible_polynomial_family_estimate (transform_germ_unique dep) (σ ^ 2)).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ 1 / σ
def polynomial_measure_condition_7 : Prop := prime_depth_elimination_condition fun p _ ι _ _ _ _ _ e _ S _ P => S.X.matrix_submodule P ≤ S.X.Pol_101 P ∧ S.X.Pol_101 P ≤ S.X.M P ∧
  S.Z.G.fg_adjoin_and_is_transcendence_basis {t | (1 + e) * P.N ≤ relation_term_multiplicity_weight p 1 t} ≤ S.Z.L.lift (S.X.Pol_101 P) ∧
  S.Z.L.lift (S.X.Pol_101 P) ≤ S.Z.G.fg_adjoin_and_is_transcendence_basis {t | (1 - e) * P.N ≤ relation_term_multiplicity_weight p 1 t} ∧
  ∀ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) → S.Z.L.lift (thr_101 S.X.toTranslatedThresholdFamily P (.c ω γ)) ≤
    S.Z.G.fg_adjoin_and_is_transcendence_basis {t | (γ - e) * P.N ≤ relation_term_multiplicity_weight p (fun l => ω l) t ∨ (1 - e) * P.N ≤ relation_term_multiplicity_weight p 1 t}
def polynomial_distribution_condition_1 : Prop := prime_depth_elimination_condition fun _ _ _ _ _ _ _ _ _ σ S b P => ∀ z T (θ : ℝ), T.Nonempty →
  S.Z.lifted_constraint_subspace (.t z T θ) ≤ S.Z.L.lift (thr_101 S.X.toTranslatedThresholdFamily P (.t z T θ)) ∧
    Con_101.rel (S.Z.L.lift (thr_101 S.X.toTranslatedThresholdFamily P (.t z T θ))) (S.Z.lifted_constraint_subspace (.t z T θ)) ≤ (18 / 5 * b + 3 / 4) / σ
def polynomial_measure_approximation_1 : Prop := prime_depth_elimination_condition fun _ _ ι _ _ _ _ _ _ σ S b P => ∀ K : BoundedLatticePairs (SevenIndexConstraint ι (ι → ℤ)), K.box_parametrization_principle BoundedAdjointLattice →
  (S.X.Pol_101 P ≤ K.eval (thr_101 S.X.toTranslatedThresholdFamily P) ∧ K.eval (thr_101 S.X.toTranslatedThresholdFamily P) ≤ S.X.M P) ∧
  K.eval S.Z.lifted_constraint_subspace ≤ S.Z.L.lift (K.eval (thr_101 S.X.toTranslatedThresholdFamily P)) ∧
    Con_101.rel (S.Z.L.lift (K.eval (thr_101 S.X.toTranslatedThresholdFamily P))) (K.eval S.Z.lifted_constraint_subspace) ≤ matrix_list_prod_bound K * (5 * b / σ)
def polynomial_measure_comparison_2 : Prop := prime_depth_elimination_condition fun p _ _ _ _ dep _ a _ σ S _ P => ∀ (I : Finset (RelationTerm dep)), ∀ β ∉ I,
  eta_100 (S.Z.G.fg_adjoin_and_is_transcendence_basis {t | ∀ β', relation_multiplicity_div_pow p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)} ⊓
           Sub.transform_submodule_2 (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤
    Real.exp (-(a - 1) ^ 2 / 4) * (admissible_polynomial_family_estimate (transform_germ_unique dep) (σ ^ 2)).real (P.BoundedProductRing ∩ {ω | ∀ β',
      P.y ω β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) +
    (admissible_polynomial_family_estimate (transform_germ_unique dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)
def eventual_prime_scale_difference_bound : Prop := prime_depth_elimination_condition fun _ _ _ _ _ dep n a e σ S b P => weighted_depth_bound dep n a e - 3 / 2 * b / σ ≤
  eta_100 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) - eta_100 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊)
def polynomial_measure_estimate_6 : Prop := prime_depth_elimination_condition fun p _ ι _ _ dep _ _ e _ S _ P => ∀ (ρ : S.Z.GradedCoefficientSystem ⌈P.N⌉₊) z
  (K : BoundedLatticePairs (SevenIndexConstraint ι (ι → ℤ))) (U : S.Z.N.Sub Unit), K.box_parametrization_principle BoundedAdjointLattice → weight_filtration p dep (preserves_product_and_polynomial p) 1 ((1 - e) * P.N) ≤
    weighted_lattice_constraint p dep P.N ((1 - e) * P.N) (K.map (indexed_presentation_estimate e) ⊓ .atom (.t z Finset.univ (2 * e))) →
  U ≤ S.Z.G.fg_adjoin_and_is_transcendence_basis {t | relation_term_multiplicity_weight p 1 t ≤ 2 * e * P.N} → U.transform_submodule (S.Z.ϱ (S.E z)) ≤ K.eval S.Z.lifted_constraint_subspace →
  ∀ a : Mat_100 dep, weighted_span_value p 1 a < (1 - e) * P.N → U.transform_submodule (ρ.π a) = ⊥
def mem_filtration_sup_of_eval_vanishing : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) π E,
  PolynomialQuotientPresentation p dep (preserves_product_and_polynomial p) π E → ∀ (N x : ℝ) (z : ι → ℤ) (ws : List (ι → ℤ)) (T : Finset ι), 0 < N → N ≤ p →
  (∀ F ∈ weight_filtration p dep (preserves_product_and_polynomial p) 1 N, (∀ w ∈ ws, F ∈ weight_filtration_submodule dep (preserves_product_and_polynomial p) (integer_witt_lift p (preserves_product_and_polynomial p) w) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) x) →
    ev (preserves_product_and_polynomial p) dep (integer_witt_lift p (preserves_product_and_polynomial p) z) F = 0) →
  E z ∈ (⨆ w ∈ ws, (Pri_101.PolynomialElimination_2.weighted_filtration p dep (preserves_product_and_polynomial p) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) x).map (LinearMap.mulLeft (preserves_product_and_polynomial p) (E w))) ⊔
    Pri_101.PolynomialElimination_2.weight_filtration_submodule_1 p dep (preserves_product_and_polynomial p) 1 N
def polynomial_parameter_bound : Prop := prime_depth_elimination_condition fun p _ _ _ _ dep _ _ e σ S b P => ∀ z w ws T T' (x x' : ℝ), T.Nonempty → T ⊆ T' →
  (∀ F ∈ weight_filtration p dep (preserves_product_and_polynomial p) 1 ((1 + e) * P.N), (∀ v ∈ w :: ws, F ∈ weight_filtration_submodule dep (preserves_product_and_polynomial p) (integer_witt_lift p (preserves_product_and_polynomial p) v) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (x * P.N)) →
    ev (preserves_product_and_polynomial p) dep (integer_witt_lift p (preserves_product_and_polynomial p) z) F = 0) →
  Con_101.rel (thr_101 S.X.toTranslatedThresholdFamily P (.t z T' x')) ((seven_index_lattice_pairs w ws T (x + x' + e)).eval (thr_101 S.X.toTranslatedThresholdFamily P)) ≤ 5 * b / σ
def integer_parameter_condition : Prop := prime_depth_elimination_condition fun p _ ι _ _ dep n a e σ S b P => ∀ z T (x : ℝ) (K : BoundedLatticePairs (SevenIndexConstraint ι (ι → ℤ))),
  T.Nonempty → e ≤ x → K.box_parametrization_principle BoundedAdjointLattice → weight_filtration p dep (preserves_product_and_polynomial p) 1 ((1 - e) * P.N) ≤
    weighted_lattice_constraint p dep P.N ((1 - e) * P.N) (K.map (indexed_presentation_estimate e) ⊓ .atom (.t z Finset.univ (2 * e))) →
  weighted_depth_bound dep n a e - (matrix_list_prod_bound K + 1) * (5 * b / σ) ≤
    Con_101.rel (thr_101 S.X.toTranslatedThresholdFamily P (.t z T x)) (K.eval (thr_101 S.X.toTranslatedThresholdFamily P))
def filtered_division_of_eval_ne_zero : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (z : ι → ℤ)
  (F G : Pol_101 (preserves_product_and_polynomial p) dep) (x : ℝ), ev (preserves_product_and_polynomial p) dep (integer_witt_lift p (preserves_product_and_polynomial p) z) F ≠ 0 →
  ∃ H ∈ weight_filtration_1 p dep (preserves_product_and_polynomial p) 1 x, G - F * H ∈ weight_filtration_submodule dep (preserves_product_and_polynomial p) (integer_witt_lift p (preserves_product_and_polynomial p) z) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero Finset.univ) x
def polynomial_measure_hypothesis : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι V : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (N e : ℝ)
  (y y' : V → ι → ℤ) (K : BoundedLatticePairs (SevenIndexConstraint ι V)), (∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ dep l]) →
  ∀ F ∈ ConstantTuple_1.dual_lattice_submodule p dep ((1 - e) * N) y K,
    F.1 ∈ weighted_lattice_constraint p dep N ((1 - e) * N) (((K.map (perturb_constraint e)).map (G.map_weierstrass_point y')).map (indexed_presentation_estimate e))
def polynomial_measure_uniformity : Prop := ∀ (ι : Type) [Fintype ι] (dep : ι → ℕ) (n c E : ℕ) (a b F : ℝ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → Fintype.card ι ≤ c → 4 ≤ E → a = local_log_prime_level_bound (c * n) → b = Fintype.card (RelationTerm dep) →
  F = prime_power_bound_1 c n E → 3 ≤ a ∧ 6 * b ≤ Real.exp ((a - 1) ^ 2 / 4) ∧ 2 ≤ F * weighted_depth_bound dep n a (1 / E) ∧
    320 * b ^ 3 * n * a * E ^ 2 ≤ F

def polynomial_measure_concentration : Prop := polynomial_measure_upper_bound → polynomial_measure_condition_1 → polynomial_measure_condition_10
def polynomial_measure_condition_28 : Prop := projective_bound_condition → polynomial_measure_bound_7
def polynomial_measure_convergence : Prop := projective_bound_condition → polynomial_measure_condition_7
def measured_polynomial_condition : Prop := projective_bound_condition → analytic_measure_condition_3 → meromorphic_cusp_condition → finite_sum_interval_measure_bound → polynomial_measure_condition_7 → polynomial_distribution_condition_1
def polynomial_measure_approximation : Prop := projective_bound_condition → meromorphic_cusp_condition → polynomial_measure_condition_7 → polynomial_distribution_condition_1 → polynomial_measure_approximation_1
def homogeneous_counting_condition : Prop := projective_bound_condition → meromorphic_cusp_condition → polynomial_measure_comparison_2
def cone_polynomial_condition_2 : Prop := projective_bound_condition → polynomial_measure_bound_7 → polynomial_measure_comparison_2 → eventual_prime_scale_difference_bound
def polynomial_measure_regularity : Prop := projective_bound_condition → polynomial_measure_condition_7 → polynomial_measure_estimate_6
def core_hypotheses_1 : Prop :=
  projective_bound_condition → analytic_measure_condition_3 → meromorphic_cusp_condition → polynomial_measure_condition_7 → polynomial_distribution_condition_1 → polynomial_measure_approximation_1 → mem_filtration_sup_of_eval_vanishing → polynomial_parameter_bound
def prime_sum_measure_criterion_1 : Prop := projective_bound_condition → analytic_measure_condition_3 → meromorphic_cusp_condition → polynomial_measure_condition_7 → polynomial_measure_comparison → polynomial_distribution_condition_1 → polynomial_measure_approximation_1 →
  eventual_prime_scale_difference_bound → polynomial_measure_estimate_6 → integer_parameter_condition
def prime_power_bound_of_measure_uniformity : Prop := projective_bound_condition → exists_compatible_threshold_extension → polynomial_measure_condition_10 → polynomial_measure_lower_bound → polynomial_parameter_bound →
  integer_parameter_condition → filtered_division_of_eval_ne_zero → polynomial_measure_hypothesis → polynomial_measure_uniformity → prime_power_bound_condition prime_power_bound_1

theorem measure_bound_of_prime_decomposition (exists_iterate_stable_prime_subset : exists_compatible_threshold_extension) (exists_group_factorization : polynomial_measure_upper_bound) (trace : polynomial_measure_condition_1) (eventually_filtration_succ_eq : polynomial_measure_concentration)
    (cells : polynomial_measure_lower_bound) (shift : analytic_measure_condition_3) (res : polynomial_measure_comparison) (len : meromorphic_cusp_condition) (scale : projective_bound_condition)
    (linear_functional_bound_of_thresholds : finite_sum_interval_measure_bound) (box : polynomial_measure_condition_28) (nonproportional_of_distinct_unit_residues : polynomial_measure_convergence) (mab_100 : measured_polynomial_condition) (word : polynomial_measure_approximation)
    (block : homogeneous_counting_condition) (kernel : cone_polynomial_condition_2) (scalar_mul_matrix_eq_zero : polynomial_measure_regularity) (point : mem_filtration_sup_of_eval_vanishing)
    (upper : core_hypotheses_1) (lower : prime_sum_measure_criterion_1) (unit : filtered_division_of_eval_ne_zero) (perturb_constraint : polynomial_measure_hypothesis) (bound : polynomial_measure_uniformity)
    (glue : prime_power_bound_of_measure_uniformity) : prime_power_bound_condition prime_power_bound_1 :=
  have hf := nonproportional_of_distinct_unit_residues scale
  have hn := mab_100 scale shift len linear_functional_bound_of_thresholds hf
  have hw := word scale len hf hn
  glue scale exists_iterate_stable_prime_subset (eventually_filtration_succ_eq exists_group_factorization trace) cells (upper scale shift len hf hn hw point)
    (lower scale shift len hf res hn hw (kernel scale (box scale) (block scale len)) (scalar_mul_matrix_eq_zero scale hf)) unit perturb_constraint bound

end w_arith.PrimeSumEstimates
