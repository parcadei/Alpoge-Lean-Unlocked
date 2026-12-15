module

public import P.WeightFiltrationZero_M91226
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

noncomputable section
open scoped NumberField

namespace ExtendedRiemannHypothesis_1.GaloisAction.GaloisGroupArithmetic
open Ari_102 Ari_102.PrimeLocalAnalysis com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

def recursive_integral_coordinate (G : IntegralBasisPrimeParameters b c) (t : 𝓞 L) (y : ∀ k : ℕ, mem_of_coordinate_extension D (G.MonotoneOrbitBounds k)) : ℕ → 𝓞 L
  | 0 => t
  | j + 1 => exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b (G.MonotoneOrbitBounds (G.n - (j + 1)))
      (exists_uniform_adjoint_residual_bound b (y (G.n - (j + 1))) + G.π (G.n - (j + 1)) * recursive_integral_coordinate G t y j))

theorem backward_lift_apply_1 (G : IntegralBasisPrimeParameters b c) (top : characteristic_locus → 𝓞 L) (ω : characteristic_locus) (j : ℕ) :
    G.backward_lift top j ω = recursive_integral_coordinate G (top ω) (fun k => G.X k ω) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [IntegralBasisPrimeParameters.backward_lift, recursive_integral_coordinate, ih]

theorem backward_lift_congr (G : IntegralBasisPrimeParameters b c) (t : 𝓞 L) {y y' : ∀ k : ℕ, mem_of_coordinate_extension D (G.MonotoneOrbitBounds k)} {j : ℕ} (hj : j ≤ G.n)
    (h : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m) : recursive_integral_coordinate G t y j = recursive_integral_coordinate G t y' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h' : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m := fun m h1 h2 => h m (by omega) h2
    simp only [recursive_integral_coordinate, ih (by omega) h', h (G.n - (j + 1)) le_rfl (by omega)]

theorem orbit_residual_recursion (G : IntegralBasisPrimeParameters b c) (t : 𝓞 L) (y : ∀ k : ℕ, mem_of_coordinate_extension D (G.MonotoneOrbitBounds k)) {k : ℕ} (hk : k < G.n) :
    recursive_integral_coordinate G t y (G.n - k) = exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b (G.MonotoneOrbitBounds k) (exists_uniform_adjoint_residual_bound b (y k) + G.π k * recursive_integral_coordinate G t y (G.n - (k + 1)))) := by
  obtain ⟨j, hj⟩ : ∃ j, G.n - k = j + 1 := ⟨G.n - k - 1, by omega⟩
  have hk' : k = G.n - (j + 1) := by omega
  have hj' : G.n - (k + 1) = j := by omega
  rw [hj, hj']
  subst hk'
  rfl

theorem orbit_multiplier_identity (G : IntegralBasisPrimeParameters b c) (t : 𝓞 L) (y : ∀ k : ℕ, mem_of_coordinate_extension D (G.MonotoneOrbitBounds k)) {k : ℕ} (hk : k < G.n) :
    basis_coordinates_mod b (G.MonotoneOrbitBounds k) (recursive_integral_coordinate G t y (G.n - k)) = y k + basis_coordinates_mod b (G.MonotoneOrbitBounds k) (G.π k * recursive_integral_coordinate G t y (G.n - (k + 1))) := by
  rw [orbit_residual_recursion G t y hk, basis_coordinates_mod_lift_1, basis_coordinates_mod_add, basis_coordinates_mod_lift_1]

def orbit_coordinate_extension (G : IntegralBasisPrimeParameters b c) (x : (k : Fin G.n) → mem_of_coordinate_extension D (G.MonotoneOrbitBounds k)) : ∀ k : ℕ, mem_of_coordinate_extension D (G.MonotoneOrbitBounds k) :=
  fun k => if h : k < G.n then x ⟨k, h⟩ else 0

def exists_scaled_comparison_maps (G : IntegralBasisPrimeParameters b c) (t : 𝓞 L) (x : (k : Fin G.n) → mem_of_coordinate_extension D (G.MonotoneOrbitBounds k)) : (k : Fin G.n) → mem_of_coordinate_extension D (G.MonotoneOrbitBounds k) :=
  fun k => basis_coordinates_mod b (G.MonotoneOrbitBounds k) (recursive_integral_coordinate G t (orbit_coordinate_extension G x) (G.n - k))

theorem injective_scaled_comparison (G : IntegralBasisPrimeParameters b c) (t : 𝓞 L) : Function.Injective (exists_scaled_comparison_maps G t) := by
  intro x x' hx
  have key : ∀ k : Fin G.n, recursive_integral_coordinate G t (orbit_coordinate_extension G x) (G.n - k) = recursive_integral_coordinate G t (orbit_coordinate_extension G x') (G.n - k) := by
    intro k
    have e := congrFun hx k
    simp only [exists_scaled_comparison_maps, orbit_residual_recursion G t _ k.2, basis_coordinates_mod_lift_1] at e ⊢
    rw [e]
  have commutator_of_weight_vector : ∀ k : Fin G.n,
      recursive_integral_coordinate G t (orbit_coordinate_extension G x) (G.n - (k + 1)) = recursive_integral_coordinate G t (orbit_coordinate_extension G x') (G.n - (k + 1)) := by
    intro k
    by_cases hk : (k : ℕ) + 1 < G.n
    · exact key ⟨k + 1, hk⟩
    · have h0 : G.n - (k + 1) = 0 := by omega
      rw [h0]
      rfl
  funext k
  have e := congrFun hx k
  simp only [exists_scaled_comparison_maps] at e
  rw [orbit_multiplier_identity G t (orbit_coordinate_extension G x) k.2, orbit_multiplier_identity G t (orbit_coordinate_extension G x') k.2, commutator_of_weight_vector k] at e
  have e' := add_right_cancel e
  simpa [orbit_coordinate_extension, k.2] using e'

end ExtendedRiemannHypothesis_1.GaloisAction.GaloisGroupArithmetic

namespace ExtendedRiemannHypothesis_1.GaloisAction.GaloisAutomorphisms
open Ari_102 Ari_102.PrimeLocalAnalysis com_125 com_125.Field com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.GaloisAction ExtendedRiemannHypothesis_1.GaloisAction.GaloisMeasures

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem uniform_admissible_shift (w : FlatUltrafilterModel L) (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset)
    (is_analytic_over : characteristic_locus → mem_of_coordinate_extension w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ))) (h_loc_16840 : is_analytic_over = G.R ∨ ∃ j < G.N, is_analytic_over = G.admissible_parameter_pair j)
    (c' : ℤ) : siegel_uniformization_1 fun o (k : Fin G.n) => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.MonotoneOrbitBounds k) (G.small (integral_coordinate_lift_1 w c' is_analytic_over) k o) := by
  classical
  let E : characteristic_locus → ((k : Fin G.n) → mem_of_coordinate_extension w.D (G.MonotoneOrbitBounds k)) := fun ω k => G.X k ω
  have hU : Ari_102.PrimeLocalAnalysis.siegel_uniformization_1 (Ari_102.PrimeLocalAnalysis.exi_114 E (fun ω => (G.Z ω, G.R ω, fun j : Fin G.N => (G.admissible_parameter_pair j ω, G.hypersurface_coefficient_family j ω)))) := G.eventually_norm_sub_fderiv_le_second_variable
  obtain ⟨hE, -, hI⟩ := Ari_102.PrimeLocalAnalysis.uniform_pair_iff.1 hU
  have h_loc_10636 : Ari_102.PrimeLocalAnalysis.Indep E is_analytic_over := by
    refine Ari_102.PrimeLocalAnalysis.Indep.mono hI (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.random_variable_relation_refl E) ?_
    intro ω ω' h
    rcases h_loc_16840 with rfl | ⟨j, hj, rfl⟩
    · exact congrArg (fun t => t.2.1) h
    · exact congrArg (fun t => (t.2.2 ⟨j, hj⟩).1) h
  let e : mem_of_coordinate_extension w.D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') →
      ((k : Fin G.n) → mem_of_coordinate_extension w.D (G.MonotoneOrbitBounds k)) ≃ ((k : Fin G.n) → mem_of_coordinate_extension w.D (G.MonotoneOrbitBounds k)) := fun z =>
    Equiv.ofBijective (GaloisGroupArithmetic.exists_scaled_comparison_maps G ((c' : 𝓞 L) * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) z))
      (GaloisGroupArithmetic.injective_scaled_comparison G _).bijective_of_finite
  have h_loc_20222 := (Ari_102.PrimeLocalAnalysis.Indep.finite_polynomial_system_estimate hE h_loc_10636 e).1
  convert h_loc_20222 using 1
  funext o k
  show basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.MonotoneOrbitBounds k) (G.small (integral_coordinate_lift_1 w c' is_analytic_over) k o) =
    GaloisGroupArithmetic.exists_scaled_comparison_maps G ((c' : 𝓞 L) * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (is_analytic_over o)) (E o) k
  simp only [GaloisGroupArithmetic.exists_scaled_comparison_maps, IntegralBasisPrimeParameters.small, GaloisGroupArithmetic.backward_lift_apply_1]
  congr 1
  exact GaloisGroupArithmetic.backward_lift_congr G _ (by omega) (fun m _ hm => by simp [GaloisGroupArithmetic.orbit_coordinate_extension, hm, E])

end ExtendedRiemannHypothesis_1.GaloisAction.GaloisAutomorphisms
