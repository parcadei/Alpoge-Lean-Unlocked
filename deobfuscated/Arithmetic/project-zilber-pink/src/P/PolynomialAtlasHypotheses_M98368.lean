import Mathlib
import P.ArithmeticAction_M22590
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.ExistsMonicDivisionDegreeBound_M56924

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.P

open Filter Topology UpperHalfPlane Metric ModularForm
open scoped MatrixGroups

noncomputable section

abbrev period_function_space : Type := Germ (𝓝 (0 : ℂ)) ℂ

def Pol_101 : Subring period_function_space where
  carrier := {f | ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ (g : period_function_space) = f}
  mul_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g * h, hg.mul hh, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g + h, hg.add hh, rfl⟩
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  neg_mem' := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨-g, hg.neg, rfl⟩

def Pol_101.const (c : ℂ) : Pol_101 := ⟨((fun _ => c : ℂ → ℂ) : period_function_space), ⟨fun _ => c, analyticAt_const, rfl⟩⟩

def ev : Pol_101 →+* ℂ := Germ.valueRingHom.comp Pol_101.subtype

def polynomial_atlas_data : Pol_101 := ⟨((fun t => t : ℂ → ℂ) : period_function_space), ⟨fun t => t, analyticAt_id, rfl⟩⟩

theorem tendsto_pow_zero_of_pos (e : ℕ+) : Tendsto (fun t : ℂ => t ^ (e : ℕ)) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℂ => t ^ (e : ℕ)) (𝓝 0) (𝓝 ((0 : ℂ) ^ (e : ℕ))) :=
    (continuous_pow (e : ℕ)).tendsto 0
  rwa [zero_pow (PNat.ne_zero e)] at h

def period_function_endomorphism (e : ℕ+) : period_function_space →+* period_function_space where
  toFun f := f.compTendsto (fun t : ℂ => t ^ (e : ℕ)) (tendsto_pow_zero_of_pos e)
  map_one' := rfl
  map_mul' f g := Germ.inductionOn₂ f g fun _ _ => rfl
  map_zero' := rfl
  map_add' f g := Germ.inductionOn₂ f g fun _ _ => rfl

def exists_integral_tuple_nonvanishing (e : ℕ+) : Pol_101 →+* Pol_101 :=
  ((period_function_endomorphism e).comp Pol_101.subtype).codRestrict Pol_101 (by
    rintro ⟨_, g, hg, rfl⟩
    refine ⟨g ∘ fun t : ℂ => t ^ (e : ℕ), AnalyticAt.comp_of_eq hg (analyticAt_id.pow _) ?_, ?_⟩
    · simp [PNat.ne_zero e]
    · exact (Germ.coe_compTendsto g (tendsto_pow_zero_of_pos e)).symm)

def fif_100 (f : Pol_101) : ℂ → ℂ := Quotient.out (f : period_function_space)

theorem period_function_coe_eq (f : Pol_101) : ((fif_100 f : ℂ → ℂ) : period_function_space) = f := Quotient.out_eq _

theorem period_map_apply_of_mem (f : Pol_101) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ fif_100 f =ᶠ[𝓝 0] g := by
  obtain ⟨g, hg, hgf⟩ := f.2
  refine ⟨g, hg, Germ.coe_eq.mp ?_⟩
  rw [period_function_coe_eq, hgf]

def aeval_pi_1 (F : Polynomial Pol_101) (s : ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (F.natDegree + 1), Polynomial.C (fif_100 (F.coeff j) s) * Polynomial.X ^ j

theorem eventually_eq_of_finite (c : ℂ) : ev (Pol_101.const c) = c := rfl

theorem eval_polynomial_atlas_eq_zero : ev polynomial_atlas_data = 0 := rfl

theorem evaluation_preserved_by_nonvanishing_lift (e : ℕ+) (f : Pol_101) : ev (exists_integral_tuple_nonvanishing e f) = ev f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  show (g ∘ fun t : ℂ => t ^ (e : ℕ)) 0 = g 0
  simp [PNat.ne_zero e]

theorem atlas_transform_eq_pow (e : ℕ+) : exists_integral_tuple_nonvanishing e polynomial_atlas_data = polynomial_atlas_data ^ (e : ℕ) := by
  apply Subtype.ext
  show ((((fun t : ℂ => t) ∘ fun t : ℂ => t ^ (e : ℕ)) : ℂ → ℂ) : period_function_space) =
    ((fun t : ℂ => t : ℂ → ℂ) : period_function_space) ^ (e : ℕ)
  rw [← Germ.coe_pow]
  rfl

theorem one_matrix_action {n : ℕ} (z : Fin n → ℂ) : arithmeticAction_1 (fun _ => 1) z = z := by
  funext k
  simp [arithmeticAction_1, exists_polynomial_mobius_transform]

theorem polynomial_atlas_data_ne_zero : polynomial_atlas_data ≠ 0 := by
  intro h
  have h1 : ((fun t : ℂ => t : ℂ → ℂ) : period_function_space) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : period_function_space) :=
    congrArg Subtype.val h
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t = 0 := nhdsWithin_le_nhds (Germ.coe_eq.mp h1)
  obtain ⟨t, ht, ht'⟩ := (h2.and self_mem_nhdsWithin).exists
  exact ht' (Set.mem_singleton_iff.mpr ht)

def finite_point_modification : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (fun τ => discriminant τ / E₄ τ ^ 3)

def complex_sequence_estimate : Prop :=
  (DifferentiableOn ℂ complex_differential_factor matrix_point_compatibility ∧
      DifferentiableOn ℂ (fun z => discriminant (UpperHalfPlane.ofComplex z)) matrix_point_compatibility) ∧
    (∀ (γ : SL(2, ℤ)) (τ : ℍ), modular_function (γ • τ) = modular_function τ ∧
      discriminant (γ • τ) =
        (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
          ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ 12 * discriminant τ) ∧
    (∀ frame_residual : ℝ, 0 < frame_residual → ∃ C : ℝ, ∀ τ : ℍ, frame_residual ≤ τ.im →
      ‖discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im)) ∧
    AnalyticAt ℂ finite_point_modification 0 ∧ finite_point_modification 0 = 0 ∧
    ∃ pol_105 C : ℝ, ∀ z : ℂ, pol_105 ≤ z.im →
      complex_differential_factor z * finite_point_modification (eval_product_coeff_relation z) = 1 ∧ 2 * Real.pi * z.im - C ≤ Real.log ‖complex_differential_factor z‖

def mutual_dependence_and_separation_1 : Prop := Function.Surjective modular_function

def minimal_polynomial_matrix_identity (L : PeriodPair) : ℂ := 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)

def period_lattice_eq_of_invariants_eq : Prop :=
  ∀ L L' : PeriodPair, L.g₂ = L'.g₂ → L.g₃ = L'.g₃ → L.lattice = L'.lattice

def analytic_period_condition_1 : Prop :=
  (∀ L : PeriodPair, 0 < (L.ω₂ / L.ω₁).im → minimal_polynomial_matrix_identity L = complex_differential_factor (L.ω₂ / L.ω₁)) ∧
    (∀ (L : PeriodPair) (l : ℂ), residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) = residue_matrix_condition_6.f l →
      minimal_polynomial_matrix_identity L = (residue_matrix_condition_6.MarkedLabel l).c₄ ^ 3 / (residue_matrix_condition_6.MarkedLabel l).Δ) ∧
    ∀ L L' : PeriodPair, minimal_polynomial_matrix_identity L = minimal_polynomial_matrix_identity L' →
      ∃ s : ℂ, s ≠ 0 ∧ (L'.lattice : Set ℂ) = (fun z => s * z) '' (L.lattice : Set ℂ)

def analytic_derivative_bound_4 : Prop := ∀ τ τ' : ℍ, modular_function τ = modular_function τ' → ∃ γ : SL(2, ℤ), τ' = γ • τ

def continuous_derivative_bound_3 : Prop := period_lattice_eq_of_invariants_eq ∧ analytic_period_condition_1 ∧ analytic_derivative_bound_4

def local_matrix_subgroup : Prop :=
  (∀ (e e' : ℕ+) (f : Pol_101), exists_integral_tuple_nonvanishing e (exists_integral_tuple_nonvanishing e' f) = exists_integral_tuple_nonvanishing (e * e') f) ∧
    (∀ f : Pol_101, f ≠ 0 → ∃ (k : ℕ) (u : Pol_101), IsUnit u ∧ f = polynomial_atlas_data ^ k * u) ∧
    (∀ u : Pol_101, IsUnit u → ∃ g : Pol_101, (u : period_function_space) = Germ.map Complex.exp (g : period_function_space)) ∧
    IsDomain Pol_101

def scaled_corrections_mem_valuation_subring : Prop :=
  ∀ (F : Polynomial Pol_101) (frame_residual : ℂ), (F.map ev).rootMultiplicity frame_residual = 1 →
    ∃ y : Pol_101, ev y = frame_residual ∧ F.IsRoot y

def root_lift_after_polynomial_map : Prop :=
  ∀ (F : Polynomial Pol_101) (frame_residual : ℂ), F.map ev ≠ 0 → (F.map ev).IsRoot frame_residual →
    ∃ (e : ℕ+) (y : Pol_101), ev y = frame_residual ∧ (F.map (exists_integral_tuple_nonvanishing e)).IsRoot y

def monic_splits_after_map : Prop :=
  ∀ F : Polynomial Pol_101, F.Monic →
    ∃ (e : ℕ+) (m : Multiset Pol_101),
      F.map (exists_integral_tuple_nonvanishing e) = (m.map fun a => Polynomial.X - Polynomial.C a).prod

def analytic_differentiability_property : Prop :=
  ∀ F : Polynomial Pol_101, F ≠ 0 →
    ∃ (e : ℕ+) (m : Multiset Pol_101), ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ w : ℂ,
      (aeval_pi_1 F (s ^ (e : ℕ))).IsRoot w →
        ∃ y ∈ m, w = fif_100 y s / fif_100 F.leadingCoeff (s ^ (e : ℕ))

def BinaryPolynomial_1 : Prop := root_lift_after_polynomial_map ∧ monic_splits_after_map ∧ analytic_differentiability_property

def local_composition_after_substitution : Prop :=
  ∀ h y : Pol_101, h ≠ 0 → ev h = 0 → ev y = 0 →
    ∃ (m : ℕ+) (ψ : Pol_101), ev ψ = 0 ∧ (fun s => fif_100 h (fif_100 ψ s)) =ᶠ[𝓝 0] fif_100 (exists_integral_tuple_nonvanishing m y)

def analytic_differential_hypothesis_4 : Prop :=
  ∀ a b : Pol_101, b ≠ 0 → ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : Pol_101),
    (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ pol_105 : ℝ, ∀ u : ℂ, pol_105 ≤ u.im →
      fif_100 a (eval_product_coeff_relation u ^ ((e * m : ℕ+) : ℕ)) / fif_100 b (eval_product_coeff_relation u ^ ((e * m : ℕ+) : ℕ)) =
        complex_differential_factor ((e' : ℂ) * u + fif_100 φ (eval_product_coeff_relation u))

def finite_place_chordal_distance_properties : Prop := local_composition_after_substitution ∧ analytic_differential_hypothesis_4

def exists_reverse_compatibility_same_weight : Prop :=
  ∀ (n : ℕ) (V : FixedPairDecomposition n) (i : Fin n), i ∈ V.S → ∀ z0 ∈ matrix_point_compatibility,
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ 𝓑 : Set (FinitePadicDifferentialData n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V) ∧
      (∀ z : Fin n → ℂ, (∀ k, z k ∈ matrix_point_compatibility) → complex_coordinate_transform_1 z ∈ V.V → 0 < ‖z i - z0‖ → ‖z i - z0‖ < ρ →
        ∃ β ∈ 𝓑, ∃ u ∈ R, ∃ γ : Fin n → SL(2, ℤ), γ i = 1 ∧ z = arithmeticAction_1 γ (β.β u)) ∧
      ∀ β ∈ 𝓑, ∀ w : ℂ, 0 < ‖w - z0‖ → ‖w - z0‖ < ρ → ∃ u ∈ matrix_point_compatibility, β.β u i = w

def local_evaluation_statistic_eq_zero : Prop :=
  ∀ (n : ℕ) (V : FixedPairDecomposition n) (i : Fin n), i ∈ V.S →
    ∃ Y : ℝ, ∃ 𝓑 : Set (FinitePadicDifferentialData n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V ∧ 0 < β.e i) ∧
      (∀ z : Fin n → ℂ, (∀ k, z k ∈ matrix_point_compatibility) → complex_coordinate_transform_1 z ∈ V.V → Y < (z i).im →
        ∃ β ∈ 𝓑, ∃ u ∈ R, ∃ γ : Fin n → SL(2, ℤ),
          γ i ∈ Subgroup.zpowers ModularGroup.T ∧ z = arithmeticAction_1 γ (β.β u)) ∧
      ∀ β ∈ 𝓑, ∀ w : ℂ, Y < w.im → ∃ u ∈ matrix_point_compatibility, β.β u i = w

def height_condition_finitely_generated_subfield : Prop := exists_reverse_compatibility_same_weight ∧ local_evaluation_statistic_eq_zero

def exists_embedding_of_dvd_discr : Prop :=
  ∀ (n : ℕ) (V : FixedPairDecomposition n), V.S.Nonempty →
    ∃ 𝓑 : Set (FinitePadicDifferentialData n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V) ∧
      ∃ vanish_of_mul_vec_eq_zero : Set (Fin n → ℂ), vanish_of_mul_vec_eq_zero.Finite ∧ V.V ⊆ vanish_of_mul_vec_eq_zero ∪ ⋃ β ∈ 𝓑, complex_coordinate_transform_1 '' (β.β '' R)

def analytic_differential_condition_28 : Prop := local_matrix_subgroup ∧ scaled_corrections_mem_valuation_subring ∧ BinaryPolynomial_1 ∧ finite_place_chordal_distance_properties ∧ height_condition_finitely_generated_subfield ∧ exists_embedding_of_dvd_discr

def analytic_differential_condition_43 : Prop := complex_sequence_estimate → mutual_dependence_and_separation_1 → continuous_derivative_bound_3 → analytic_differential_condition_28

end

end EllipticFunctionArithmetic.P
