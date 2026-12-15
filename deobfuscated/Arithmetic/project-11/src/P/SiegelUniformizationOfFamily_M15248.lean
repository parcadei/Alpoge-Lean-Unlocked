import P.ValuationComparisonOfLinearForms_M97351
import P.AuxiliaryArithmeticConditionHolds_M86999

open scoped NNReal
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)
open Ari_102.Pri_101 (BoundedLatticePairs)

private theorem prime_is_unit_mod_other_prime_pow {P q : Nat.Primes} (h : P ≠ q) (n : ℕ) :
    IsUnit ((q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
  (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right n <|
    (Nat.coprime_primes q.2 P.2).2 fun e => h (Subtype.ext e.symm)

private theorem residue_reindex_conjugate {Γ : Type} (g h : configuration_permutation_subgroup) (X : characteristic_locus → Γ) :
    prime_power_lift_condition_reindex (g * h * g⁻¹) (prime_power_lift_condition_reindex g X) = prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex h X) := by
  funext ω
  change X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

section valuation_tower_compatibility_4
variable {ι : Type} {dep : ι → ℕ} {N q : ℕ}

private def generator_coordinate_map (u c : ι → ZMod N) : (NormalizedWeightCoordinates dep → ZMod N) →+ (NormalizedWeightCoordinates dep → ZMod N) where
  toFun v
    | (β, false) => v (β, false) + c (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * v (β, true)
    | (β, true) => u (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * v (β, true)
  map_zero' := by funext ⟨β, b⟩; cases b <;> simp
  map_add' v w := by funext ⟨β, b⟩; cases b <;> simp <;> ring

private theorem surjective_zmod_affine_of_units (u c : ι → ZMod N) (hu : ∀ l, IsUnit (u l)) :
    Function.Surjective (generator_coordinate_map (dep := dep) u c) := by
  intro w
  let x : FilteredNilpotentGenerators dep → ZMod N := fun β => ((hu (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)
  refine ⟨fun
    | (β, false) => w (β, false) - c (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * x β
    | (β, true) => x β, ?_⟩
  funext ⟨β, b⟩; cases b
  · change w (β, false) - c (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * x β + c (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * x β = w (β, false)
    ring
  · change u (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * (_ * w (β, true)) = w (β, true)
    rw [← mul_assoc, (hu _).mul_val_inv, one_mul]

private theorem residue_sum_eq_modular_sum (InvolutionPreservingRepresentation : ι → ℕ) (z : ι → ℤ)
    (E : NormalizedWeightCoordinates dep → characteristic_locus → ZMod N) (ω : characteristic_locus) :
    (fun α => residue_linear_combination_2 q InvolutionPreservingRepresentation z E α ω) =
      generator_coordinate_map (fun l => (q : ZMod N) ^ InvolutionPreservingRepresentation l) (fun l => (z l : ZMod N)) (E · ω) := by
  funext ⟨β, b⟩; cases b <;> rfl

end valuation_tower_compatibility_4

theorem local_residue_offset_estimate {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (S : PrimeCutoffData d n) {dep : ι → ℕ} {F : NormalizedWeightCoordinates dep → residue_measure} {z : ι → ℤ}
    {g : configuration_permutation_subgroup} {y : A.M.F} {e p p' m : ℝ} (hF : ∀ α, Loc (F α))
    (hoff : residue_family_comparison_1 (permute_configuration_1 g F) (G.exists_fraction_of_adjoin_eq dep z F) p')
    (hy : PrimeConfigurations.algebraic_coordinate_polynomial_condition S F y e (p + p') m) : PrimeConfigurations.algebraic_coordinate_polynomial_condition S F (g⁻¹ • y) e p m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, finite_residue_criterion_holds, finite_residue_measure_bound_2, modular_measure_condition_holds, -⟩ :=
      auxiliary_arithmetic_condition_holds
  obtain ⟨B, hB, hP⟩ := hy
  refine ⟨B, hB, fun P h_loc_19122 h_loc_24806 E hE => ?_⟩
  let N := (P : ℕ) ^ n
  have h_loc_2252 := finite_residue_criterion_holds _ (permute_configuration_1 g F) (G.exists_fraction_of_adjoin_eq dep z F) _ p p' (finite_residue_measure_bound_2 _ F E p hE hF g) hoff
  let Φ := generator_coordinate_map (dep := dep) (N := N) (fun _ => 1) fun l => ((-z l : ℤ) : ZMod N)
  have hcast : ∀ ω, Φ (fun α => ((G.exists_fraction_of_adjoin_eq dep z F α ω : ℤ) : ZMod N)) =
      fun α => ((F α ω : ℤ) : ZMod N) := by
    intro ω
    funext ⟨β, b⟩
    cases b
    · change (((F (β, false) + z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) • F (β, true)) ω : ℤ) : ZMod N) +
          ((-z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℤ) : ZMod N) * ((F (β, true) ω : ℤ) : ZMod N) =
        ((F (β, false) ω : ℤ) : ZMod N)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · exact one_mul _
  obtain ⟨w, hw, hd⟩ := hP P h_loc_19122 h_loc_24806 _ <|
    modular_measure_condition_holds _ (G.exists_fraction_of_adjoin_eq dep z F) (fun α => prime_power_lift_condition_reindex g (E α)) (p + p') F Φ h_loc_2252
      (surjective_zmod_affine_of_units _ _ fun _ => isUnit_one) hcast
  refine ⟨g⁻¹ • w, fun h hh => ?_, ?_⟩
  · have hk : (g * h * g⁻¹) • w = w := hw _ fun β => funext fun ω =>
      congrArg (fun v => Φ v β) <| funext fun α =>
        congrFun ((residue_reindex_conjugate g h (E α)).trans (congrArg (prime_power_lift_condition_reindex g) (hh α))) ω
    rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
  · rwa [show A.map_105 P (g⁻¹ • y) = g⁻¹ • A.map_105 P y from DenseRationalPlaceSystem.residue_map_permute P g⁻¹ y,
      _root_.dist_smul]

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {N q : ℕ} [NeZero N]

theorem siegel_uniformization_of_family (InvolutionPreservingRepresentation : ι → ℕ) (z : ι → ℤ) (E : NormalizedWeightCoordinates dep → characteristic_locus → ZMod N)
    (hq : IsUnit (q : ZMod N)) (hE : siegel_uniformization_1 fun ω α => E α ω) :
    siegel_uniformization_1 fun ω α => residue_linear_combination_2 q InvolutionPreservingRepresentation z E α ω := by
  have hs := surjective_zmod_affine_of_units (dep := dep) (fun l => (q : ZMod N) ^ InvolutionPreservingRepresentation l)
    (fun l => (z l : ZMod N)) fun l => hq.pow _
  convert hE.comp (PrimeLocalAnalysis.prime_condition_of_surjective _ hs) using 1
  funext ω
  exact residue_sum_eq_modular_sum InvolutionPreservingRepresentation z E ω

omit [DecidableEq ι] [Fintype ι] in
theorem fraction_of_residue_adjoin (InvolutionPreservingRepresentation : ι → ℕ) (z : ι → ℤ) (E : NormalizedWeightCoordinates dep → characteristic_locus → ZMod N)
    (hq : IsUnit (q : ZMod N)) (y : ι → ZMod N) (hy : ∀ l, (q : ZMod N) ^ InvolutionPreservingRepresentation l * y l = z l) :
    G.exists_fraction_of_adjoin_eq dep y (residue_linear_combination_2 q InvolutionPreservingRepresentation 0 E) = residue_linear_combination_2 q InvolutionPreservingRepresentation z E := by
  funext ⟨β, b⟩
  cases b
  · funext ω
    change E (β, false) ω + ((0 : ι → ℤ) (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ZMod N) * E (β, true) ω +
        y (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * ((q : ZMod N) ^ InvolutionPreservingRepresentation (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * E (β, true) ω) =
      E (β, false) ω + (z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ZMod N) * E (β, true) ω
    rw [← hy]
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, add_zero]
    ring
  · rfl

end Frame

namespace PrimeTestData
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : PrimeTestData K dep τ)

theorem residue_condition_generator (z : ι → ℤ) (s t : FilteredNilpotentGenerators dep → ℝ≥0) (b : ℝ) :
    a.normalized_subspace_condition (a.normalized_weight_vector z s t b) := by
  intro P hP h_loc_3991 E hE h hh
  have hF := siegel_uniformization_of_family a.exponents_1 z E (prime_is_unit_mod_other_prime_pow h_loc_3991 n) hE
  obtain ⟨_, _, hz⟩ := (K.level.isExact P hP).zeta
  have hfix : (fun α => prime_power_lift_condition_reindex h (residue_linear_combination_2 a.q a.exponents_1 z E α)) =
      residue_linear_combination_2 a.q a.exponents_1 z E := by
    funext ⟨β, b⟩ ω
    cases b
    · change prime_power_lift_condition_reindex h (E (β, false)) ω + _ * prime_power_lift_condition_reindex h (E (β, true)) ω =
        E (β, false) ω + _ * E (β, true) ω
      rw [hh, hh]
    · change _ * prime_power_lift_condition_reindex h (E (β, true)) ω = _ * E (β, true) ω
      rw [hh]
  change ((A.res P).act.hom h).app Unit
      ((K.level.weight_eq P (residue_linear_combination_2 a.q a.exponents_1 z E) (G.wt dep s t)).step b) =
    (K.level.weight_eq P (residue_linear_combination_2 a.q a.exponents_1 z E) (G.wt dep s t)).step b
  rw [← NormalizedMeasureAction.action_step, ← NormalizedMeasureAction.smul_eq_left_mul_matrix, hz.modular_action_equivariance _ _ h hF, hfix]

theorem residue_condition_eval {α : Type} (U : α → place_family A n (NormalizedWeightCoordinates dep)) (x : BoundedLatticePairs α)
    (hU : ∀ i, a.normalized_subspace_condition (U i)) :
    a.normalized_subspace_condition fun P E => x.eval fun i => U i P E := by
  intro P hP h_loc_3991 E hE h hh
  induction x with
  | atom i => exact hU i P hP h_loc_3991 E hE h hh
  | sup x y ihx ihy => exact (int_102.Hom.app_sup _ _ _).trans (congrArg₂ (· ⊔ ·) ihx ihy)
  | inf x y ihx ihy => exact (int_102.Hom.app_inf _ _ _).trans (congrArg₂ (· ⊓ ·) ihx ihy)

end PrimeTestData

end ExplicitBounds_1.RationalUltrascale
