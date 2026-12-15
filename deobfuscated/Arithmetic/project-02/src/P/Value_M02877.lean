import P.LaurentEmbeddingBound_M74981
import P.PairedIntegralsEqDiagonal_M14733

noncomputable section

open MvPolynomial Metric w_arith.V.EffectiveForm_1
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility
open Cone Genus_1

section
variable {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ}

def value_1 (p : ℕ → R) (y : R⸨X⸩) : R := ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * p l

def DifferentialGenericPoint (C : FixedPairDecomposition R g) (p : ℕ → R) : Prop :=
  p 0 = 1 ∧ (∀ j ∈ C.card_mul_error_le, p j = 0) ∧ ∀ a b, p a * p b = value_1 p (C.f a * C.f b)

structure CyclicInvariantDivisor (R : Type) [CommRing R] (g n : ℕ) extends FixedPairDecomposition R g where
  val : Fin n → ℕ → R

abbrev sta_100 (n : ℕ) : Type := (ℕ × ℤ) ⊕ (Fin n × ℕ)

def sta_100.weighted_norm_mul_le : sta_100 n → ℤ := Sum.elim Prod.snd fun q => q.2

def bounded_standard_monomials (g n : ℕ) : Finset (sta_100 n) := (Genus_1.bounded_standard_monomials g).disjSum (Finset.univ ×ˢ Finset.Icc 1 (4 * g + 1))

def standard_monomials (g n : ℕ) : Finset (sta_100 n) := (Genus_1.standard_monomials g).disjSum (Finset.univ ×ˢ Finset.Icc (2 * g) (4 * g + 1))

namespace CyclicInvariantDivisor
variable (M : CyclicInvariantDivisor R g n)

def eval2_pderiv_sum_smul_map : sta_100 n → R := Sum.elim (fun p => M.c p.1 p.2) fun q => M.val q.1 q.2

def theta_value_entry_nonvanishing : Prop := M.toFixedPairDecomposition.theta_value_entry_nonvanishing ∧ ∀ i, DifferentialGenericPoint M.toFixedPairDecomposition (M.val i)

def map (ρ : R →+* R') : CyclicInvariantDivisor R' g n := ⟨M.toFixedPairDecomposition.map ρ, fun i => ρ ∘ M.val i⟩

def OrderedFamilyIso (M' : CyclicInvariantDivisor R g n) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : Prop :=
  M.toFixedPairDecomposition.OrderedFamilyIso M'.toFixedPairDecomposition μ Φ ∧ ∀ i j, M.val i j = value_1 (M'.val i) (Φ (M.f j))

def ScaleHierarchy (μ : Rˣ) (M' : CyclicInvariantDivisor R g n) : Prop := M'.card_mul_error_le = M.card_mul_error_le ∧ ∀ p, M'.eval2_pderiv_sum_smul_map p = (μ ^ p.weighted_norm_mul_le : Rˣ) * M.eval2_pderiv_sum_smul_map p

def CoprimeTripleSequence : Prop := ∃ T : R⸨X⸩, laurent_series_condition 1 T ∧ ∀ j ≥ 2 * g, T ^ j ∈ M.ring ∧ ∀ i, value_1 (M.val i) (T ^ j) = 0

def quadruple_pair_condition : Prop := IsIntegrallyClosed M.ring ∧ Function.Injective M.val

def IsForm_1 (S : Finset ℕ) : Prop := M.toFixedPairDecomposition.IsForm_1 S ∧ M.theta_value_entry_nonvanishing

def pair_decomposition_compatible_1 (S : Finset ℕ) (b : Fin (2 * g) → R) (M' : CyclicInvariantDivisor R g n) : Prop := M.toFixedPairDecomposition.pair_decomposition_compatible_1 S b M'.toFixedPairDecomposition ∧
  M'.theta_value_entry_nonvanishing ∧ ∃ Φ, M.OrderedFamilyIso M' 1 Φ ∧ Φ (M.fif_100 b) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1

def pair_decomposition_compatibility {ι : Type} (M' : ι → CyclicInvariantDivisor R g n) : Prop := (∀ a, ∃ b, M.pair_decomposition_compatible_1 (M' a).card_mul_error_le b (M' a)) ∧
  ∀ (L : Type) [Field L] (ρ : R →+* L) S b (D : CyclicInvariantDivisor L g n), (M.map ρ).pair_decomposition_compatible_1 S b D → ∃ a, D = (M' a).map ρ

def pair_decomposition_condition {ι : Type} (δ : ι → R) : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L),
  (∃ l, ρ (δ l) ≠ 0) ↔ (M.map ρ).quadruple_pair_condition

def paired_integrals_eq_diagonal (M : CyclicInvariantDivisor ℂ g n) : ℝ := ∑ p ∈ bounded_standard_monomials g n with 0 < p.weighted_norm_mul_le, ‖M.eval2_pderiv_sum_smul_map p‖ ^ (2 * (small g / p.weighted_norm_mul_le.toNat))

end CyclicInvariantDivisor
end

def ResidueMetricCompatibility : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : FixedPairDecomposition R g), C.theta_value_entry_nonvanishing →
  (∀ χ : C.ring →ₐ[R] R, ∃ p, DifferentialGenericPoint C p ∧ ∀ y, χ y = value_1 p y.1) ∧ ∀ p, DifferentialGenericPoint C p →
    (∃ χ : C.ring →ₐ[R] R, ∀ y, χ y = value_1 p y.1) ∧ (∀ j, value_1 p (C.f j) = p j) ∧
    (∀ p', DifferentialGenericPoint C p' → (∀ j ∈ Set.Icc 1 (4 * g + 1), p' j = p j) → p' = p) ∧
    (∀ S : Subring R, (∀ j w, C.c j w ∈ S) → (∀ j ∈ Set.Icc 1 (4 * g + 1), p j ∈ S) → ∀ j, p j ∈ S) ∧
    (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), DifferentialGenericPoint (C.map ρ) (ρ ∘ p) ∧ ∀ y, value_1 (ρ ∘ p) (y.map ρ) = ρ (value_1 p y)) ∧
    ∀ C' μ Φ, C'.theta_value_entry_nonvanishing → C.OrderedFamilyIso C' μ Φ → (∃! p', DifferentialGenericPoint C' p' ∧ ∀ j, p j = value_1 p' (Φ (C.f j))) ∧
      ∀ p', DifferentialGenericPoint C' p' → (∀ j, p j = value_1 p' (Φ (C.f j))) → ∀ y ∈ C.ring, value_1 p y = value_1 p' (Φ y)

def exists_divisor_with_noncoprime_reduction : Prop := (∀ (R ι : Type) [CommRing R] (g n : ℕ) (M : CyclicInvariantDivisor R g n) (C' : ι → FixedPairDecomposition R g), 0 < g →
    IsUnit (small g : R) → M.theta_value_entry_nonvanishing → M.toFixedPairDecomposition.pair_decomposition_compatibility C' →
      ∃ p : ι → Fin n → ℕ → R, M.pair_decomposition_compatibility fun a => ⟨C' a, p a⟩) ∧
  ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    (g n : ℕ) (M : CyclicInvariantDivisor K g n) (M' : ι → CyclicInvariantDivisor K g n) (μ : Kˣ), 0 < g → IsUnit (small g : O) → M.theta_value_entry_nonvanishing →
    M.pair_decomposition_compatibility M' → (∃ a, ∀ p ∈ standard_monomials g n, (μ : K) ^ p.weighted_norm_mul_le * (M' a).eval2_pderiv_sum_smul_map p ∈ (algebraMap O K).range) →
    (∀ a, ∃ p ∈ standard_monomials g n, (μ : K) ^ p.weighted_norm_mul_le * (M' a).eval2_pderiv_sum_smul_map p ∉ algebraMap O K '' IsLocalRing.maximalIdeal O) →
      ∃ (a : ι) (D : CyclicInvariantDivisor O g n), D.theta_value_entry_nonvanishing ∧ (M' a).ScaleHierarchy μ (D.map (algebraMap O K)) ∧
        ¬ (D.map (IsLocalRing.residue O)).CoprimeTripleSequence

variable {g n : ℕ}

def IntegralProjectiveFamily (M : ℂ → CyclicInvariantDivisor ℂ g n) (N : ℕ) (e : ℤ) (M' : ℂ → CyclicInvariantDivisor ℂ g n) : Prop := 0 < N ∧ ∃ r > (0 : ℝ),
  (∀ p, DifferentiableOn ℂ (fun s => (M' s).eval2_pderiv_sum_smul_map p) (ball 0 r)) ∧
  (∀ s ∈ ball (0 : ℂ) r, (M' s).card_mul_error_le = (M' 0).card_mul_error_le ∧ (M' s).theta_value_entry_nonvanishing) ∧ ∃ Φ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩,
    (∀ j l, ContinuousOn (fun s => (Φ s ((M (s ^ N)).f j)).coeff l) (ball 0 r \ {0})) ∧
    ∀ s : ℂˣ, ‖(s : ℂ)‖ < r → (M (s ^ N)).OrderedFamilyIso (M' s) (s ^ e) (Φ s)

def flag_plane_bound {X : Type} [TopologicalSpace X] {m : ℕ} (U : BoundaryClosedFlags X m) (M : X → CyclicInvariantDivisor ℂ g n) (ψ θ : X → ℝ) : Prop :=
  ∀ σ, U.matrix_orbit_condition σ → (∃ N e M', IntegralProjectiveFamily (M ∘ σ) N e M' ∧ ¬ (M' 0).CoprimeTripleSequence ∧ complex_pullback_growth_condition σ ψ (-e / N) ∧
      (e = 0 → (M' 0).quadruple_pair_condition → complex_pullback_growth_condition σ θ 0)) ∧ (complex_pullback_growth_condition σ θ 0 → ∃ N M', IntegralProjectiveFamily (M ∘ σ) N 0 M' ∧ (M' 0).quadruple_pair_condition)

def projective_family_differential_condition : Prop := ∀ (g n : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R]
  (M : CyclicInvariantDivisor R g n), 0 < g → M.theta_value_entry_nonvanishing → M.Smooth_1 → Function.Injective M.val → ∃ h ≠ (0 : R), ∀ (m : ℕ) (X : Type)
    [TopologicalSpace X] (U : BoundaryClosedFlags X m) (ρ : X → R →+* ℂ) (ψ θ : X → ℝ), (∀ a, Continuous fun x => ρ x a) →
    (∀ x, ρ x h ≠ 0) → U.radial_contraction_and_connected → (∀ a, U.is_differentiable_function fun x => ρ x a) → flag_plane_bound U (fun x => M.map (ρ x)) ψ θ →
      ∃ A : Tow_100 X, A.boundary_flag_condition U ψ ∧ A.bounded_polynomial_representation_1 U θ

structure Isw_100 (g n : ℕ) (S₀ : Finset ℕ) (Q : System) (co : Fin Q.N → sta_100 n) (cell : Fin Q.r → Finset ℕ) :
    Prop where
  box : Set.range co = bounded_standard_monomials g n ∧ (∀ p, Q.wt p = (co p).weighted_norm_mul_le) ∧ ∀ p, p ∈ Q.scaled_ball_mean_le_integral ↔ co p ∈ standard_monomials g n
  deg_101 : Q.W = small g ∧ Q.E = small g * (1 + ∑ i ∈ S₀, i)
  cells : cell Q.base = S₀ ∧ Function.Injective cell ∧ Set.range cell = {S | bounded_triple g S}
  point : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L),
    (∀ i, aeval x (Q.eqn i) = 0) ↔ ∃ M : CyclicInvariantDivisor L g n, M.IsForm_1 S₀ ∧ M.eval2_pderiv_sum_smul_map ∘ co = x
  filtered_piece_le_homogeneous_image : ∀ (L : Type) [Field L] [CharZero L] (M : CyclicInvariantDivisor L g n), M.IsForm_1 S₀ → ∀ z,
    z ∈ Q.filtered_piece_le_homogeneous_image (M.eval2_pderiv_sum_smul_map ∘ co) ↔ ∃ b D, M.pair_decomposition_compatible_1 (cell z.1) b D ∧ D.eval2_pderiv_sum_smul_map ∘ co = z.2
  eq_of_coefficient_map_eq : ∀ (L : Type) [Field L] [CharZero L] (M : CyclicInvariantDivisor L g n) S b, M.IsForm_1 S₀ → Q.pair_decomposition_compatible_1 (M.eval2_pderiv_sum_smul_map ∘ co) S b →
    ∀ v : Fin Q.N ⊕ Fin Q.A → L,
      (∀ i, ∑ l, v l * aeval (Sum.elim (M.eval2_pderiv_sum_smul_map ∘ co) b) (pderiv (Sum.inr l) (Q.exists_local_modular_solution S i)) = 0) → v = 0
  discr : ∀ (R : Type) [CommRing R] (D : CyclicInvariantDivisor R g n) S, IsUnit (small g : R) → D.theta_value_entry_nonvanishing → D.RelatedMatrixImages → D.card_mul_error_le = cell S →
    D.pair_decomposition_condition fun l => aeval (D.eval2_pderiv_sum_smul_map ∘ co) (Q.δ S l)

def polynomial_system_property : Prop := ∀ G G', theta_locus_at 1 G G' → ∀ (g n : ℕ) (S₀ : Finset ℕ), 0 < g → bounded_triple g S₀ →
  ∃ Q co cell, Isw_100 g n S₀ Q co cell ∧ Q.Pol_100 (G' (g + n))

def system_principle (P : System → Prop) : Prop := ∀ g n S₀ Q co cell, 0 < g → Isw_100 g n S₀ Q co cell → P Q

def valuation_differential_condition : Prop := ∀ g n S₀ Q co cell, 0 < g → Isw_100 g n S₀ Q co cell → ∀ (R : Type) [CommRing R]
  [Algebra ℚ R] [Algebra.FiniteType ℚ R] (M : CyclicInvariantDivisor R g n) (len m k : ℕ) (w : Fin 5 → Fin len → R) (X : Type)
  [TopologicalSpace X] (U : BoundaryClosedFlags X k) (ρ : X → R →+* ℂ), M.IsForm_1 S₀ → 0 < m → SignExponentEncoding Q (M.eval2_pderiv_sum_smul_map ∘ co) w m →
  U.radial_contraction_condition → (∀ a, U.is_differentiable_function fun x => ρ x a) → flag_plane_bound U (fun x => M.map (ρ x))
    ((m : ℝ)⁻¹ • (weighted_norm_mul_le ρ (w 0) - weighted_norm_mul_le ρ (w 1))) (weighted_norm_mul_le ρ (w 2) - weighted_norm_mul_le ρ (w 3))

def effective_form_and_divisor_rigidity : Prop := ∀ (g n k : ℕ) (S₀ : Finset ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X k)
  (M : X → CyclicInvariantDivisor ℂ g n) (ψ : X → ℝ), 0 < g → U.radial_contraction_and_connected → U.IsMeromorphicUnitAtCusp ψ → (∀ p, U.is_differentiable_function fun x => (M x).eval2_pderiv_sum_smul_map p) →
  (∀ x ∈ U.Ω, (M x).IsForm_1 S₀ ∧ IsIntegrallyClosed (M x).ring) →
  (∀ σ, U.matrix_orbit_condition σ → ∃ N e M', IntegralProjectiveFamily (M ∘ σ) N e M' ∧ complex_pullback_growth_condition σ ψ (-e / N)) →
    (∀ ε > (0 : ℝ), U.EffectiveForm_1 ((small g * (1 + ∑ i ∈ S₀, i) : ℕ) • ψ - (fun x => Real.log (M x).paired_integrals_eq_diagonal) + ε • U.α)) ∧
    (k = 1 → U.Le ψ 0 → U.Le 0 ψ → ∃ D, ∀ x ∈ U.Ω, M x = D)

def valuation_derivation_condition_2 : Prop := ∀ (g n r : ℕ) (ε B : ℝ), 0 < g →
  (∀ S₀, bounded_triple g S₀ → ∃ Q co cell, Isw_100 g n S₀ Q co cell ∧ Q.function_field_height_condition_1 r ε B) →
    sharp_mordell_bound_with_epsilon g n r ε (B + r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g))

def differential_valuation_condition_1 : Prop := system_principle System.EquivariantRadialContraction → sign_exponent_encoding_over_fg_subring → valuation_differential_condition → projective_family_differential_condition → effective_form_and_divisor_rigidity →
  system_principle System.system_admissible

def sharp_mordell_bound_of_prime_power_window : Prop := ∀ G, Num_100 G → function_field_height_of_differential_exactness G → ∀ s g n : ℕ, 0 < g → g + n ≤ s →
  sharp_mordell_bound_with_epsilon g n s (1 / (s + 1)) (jump_1 (jump_1 G) s)

def valuation_derivation_condition : Prop := polynomial_system_property → system_principle System.EquivariantRadialContraction → system_principle System.DifferentialExactness → valuation_derivation_condition_2 → sharp_mordell_bound_of_prime_power_window

def differential_valuation_bound_2 : Prop := ∀ (g r : ℕ) (ε B : ℝ), sharp_mordell_bound_with_epsilon g 0 r ε B → sharp_mordell_bound_3 g r ε B

theorem valuation_differential_criterion_1 (exists_universal_chart_overlap : polynomial_system_property) (exists_bihomogeneous_coordinates : system_principle System.EquivariantRadialContraction) (square_corner_bounds_reindex : sign_exponent_encoding_over_fg_subring) (uniform_bound_of_projective_generators_1 : valuation_differential_condition)
    (tower_1 : projective_family_differential_condition) (integral_finset_of_finite_data : effective_form_and_divisor_rigidity) (weights : differential_valuation_condition_1) (filtered_piece_le_homogeneous_image : system_extension_property)
    (h_arg_5889 : valuation_derivation_condition_2) (last : valuation_derivation_condition) : sharp_mordell_bound_of_prime_power_window :=
  last exists_universal_chart_overlap exists_bihomogeneous_coordinates (fun g n S Q co cell hg h => filtered_piece_le_homogeneous_image Q (exists_bihomogeneous_coordinates g n S Q co cell hg h)
    (weights exists_bihomogeneous_coordinates square_corner_bounds_reindex uniform_bound_of_projective_generators_1 tower_1 integral_finset_of_finite_data g n S Q co cell hg h)) h_arg_5889

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility
