module

public import P.ExistsUniformIndepResiduePair_M35312

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (prime_power_reduction_eq_cast_hom witt_reduction_eq_iff independent_shift_identity)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.weighted_witt_coordinate_set_inclusion
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {i j n : ℕ}

def valuation_coordinate_map (h : j ≤ n) : ZMod (p ^ n) →+ ZMod (p ^ j) := AddMonoidHom.mk' (dist_le_of_rare_residue_error p j) (residue_reduction_add h)

theorem valuation_coordinate_surjective (h : j ≤ n) : Function.Surjective (valuation_coordinate_map (p := p) h) := fun y =>
  (ZMod.ringHom_surjective (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))) y).imp
    fun x hx => (prime_power_reduction_eq_cast_hom h x).trans hx

theorem valuation_coordinate_eq_zero_iff (h : j ≤ n) (x : ZMod (p ^ n)) :
    valuation_coordinate_map h x = 0 ↔ (p : ZMod (p ^ n)) ^ j ∣ x := by
  rw [← map_zero (valuation_coordinate_map (p := p) h)]; exact (witt_reduction_eq_iff h x 0).trans (by rw [sub_zero])

theorem residue_reduction_nat_cast (h : j ≤ n) (m : ℕ) : dist_le_of_rare_residue_error p j (m : ZMod (p ^ n)) = m := by
  rw [prime_power_reduction_eq_cast_hom h, map_natCast]

variable {E E' : characteristic_locus → ZMod (p ^ n)}

theorem uniform_reduce_prime_power (h : j ≤ n) (hE : siegel_uniformization_1 E) : siegel_uniformization_1 (dist_le_of_rare_residue_error p j ∘ E) := hE.comp (residue_map_of_le h)

theorem uniformization_truncate_pair (h : i ≤ n) (h' : j ≤ n) (hE : siegel_uniformization_1 (exi_114 E E')) :
    siegel_uniformization_1 (exi_114 (dist_le_of_rare_residue_error p i ∘ E) (dist_le_of_rare_residue_error p j ∘ E')) := by
  obtain ⟨h1, h2, h3⟩ := uniform_pair_iff.1 hE
  exact uniform_pair_iff.2 ⟨h1.comp (residue_map_of_le h), h2.comp (residue_map_of_le h'),
    h3.mono (fun _ _ e => congrArg (dist_le_of_rare_residue_error p i) e) fun _ _ e => congrArg (dist_le_of_rare_residue_error p j) e⟩

theorem residue_map_add_comp (h : j ≤ n) (E E' : characteristic_locus → ZMod (p ^ n)) :
    (dist_le_of_rare_residue_error p j ∘ fun ω => E ω + E' ω) = fun ω => (dist_le_of_rare_residue_error p j ∘ E) ω + (dist_le_of_rare_residue_error p j ∘ E') ω :=
  funext fun _ => residue_reduction_add h _ _

theorem residue_digit_expansion (h : j ≤ n) (E E' : characteristic_locus → ZMod (p ^ n)) :
    (dist_le_of_rare_residue_error p j ∘ fun ω => E ω + (p : ZMod (p ^ n)) * E' ω) =
      fun ω => (dist_le_of_rare_residue_error p j ∘ E) ω + (p : ZMod (p ^ j)) * (dist_le_of_rare_residue_error p j ∘ E') ω := by
  funext ω; simp [residue_reduction_add h, reduce_prime_pow_mul h, residue_reduction_nat_cast h]

variable {x y : ReductionCompatible W j}

theorem local_section_transport (h : i ≤ j) (h' : j ≤ n) (x : ReductionCompatible W i) : (x.up j).up n = x.up n :=
  funext fun _ => congrArg x (funext fun _ => residue_residue h h' _)

theorem lift_eq_of_congruent (h : j ≤ n) (x : ReductionCompatible W j) (e : ∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) :
    x.up n E = x.up n E' :=
  congrArg x (funext fun ω => (witt_reduction_eq_iff h _ _).2 (e ω))

theorem equivariant_filtration_assignment_up (h : j ≤ n) (hx : EquivariantFiltrationAssignment x) : EquivariantFiltrationAssignment (x.up n) :=
  ⟨hx.eqv.comp (residue_map_of_le h), fun _ hE => hx.preserved_under_nonneg_shift _ (uniform_reduce_prime_power h hE)⟩

theorem lifted_filtration_mono (h : j ≤ n) (le : Le x y) : Le (x.up n) (y.up n) := fun E E' hE => by
  simp only [ReductionCompatible.up]; rw [residue_map_add_comp h]; exact le _ _ (uniformization_truncate_pair h h hE)

theorem lift_unit_invariant (h : j ≤ n) (hx : ∀ (β : (ZMod (p ^ j))ˣ) E, siegel_uniformization_1 E → x (fun ω => β * E ω) = x E)
    (β : (ZMod (p ^ n))ˣ) (hE : siegel_uniformization_1 E) : x.up n (fun ω => β * E ω) = x.up n E := by
  obtain ⟨u, hu⟩ := is_unit_residue_reduction h β.isUnit
  simp only [ReductionCompatible.up]; rw [← hx u _ (uniform_reduce_prime_power h hE)]
  exact congrArg x (funext fun _ => by simp [reduce_prime_pow_mul h, hu])

theorem lift_add_prime_mul (h : j ≤ n)
    (hx : ∀ L L', siegel_uniformization_1 (exi_114 L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L')
    (hE : siegel_uniformization_1 (exi_114 E E')) :
    x.up n (fun ω => E ω + p * E' ω) ⊞₂ y.up n E' = x.up n E ⊞₂ y.up n E' := by
  simp only [ReductionCompatible.up]; rw [residue_digit_expansion h]; exact hx _ _ (uniformization_truncate_pair h h hE)

theorem residue_distance_comparison_1 (h : j ≤ n) (x y : ReductionCompatible W j) (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) :
    scaled_pair_sum (x.up n) (y.up n) E₁ E₂ = scaled_pair_sum x y (dist_le_of_rare_residue_error p j ∘ E₁) (dist_le_of_rare_residue_error p j ∘ E₂) := by
  funext s
  cases s <;> simp only [scaled_pair_sum, projective_linear_combination, projective_cases, ReductionCompatible.up]
  congr 2; funext ω; simp only [Function.comp_apply, residue_reduction_add h, reduce_prime_pow_mul h, residue_reduction_nat_cast h]

variable [W.IsDense]

theorem up_le_scaled_valuation (h : j ≤ n) (hx : Eqv x) {ϱ : ℝ≥0} (le : Le x fun E => ϱ • witt_lift_matrix_condition W E) :
    Le (x.up n) fun E => ϱ • witt_lift_matrix_condition W E := fun E E' hE => by
  obtain ⟨h1, -, h3⟩ := uniform_pair_iff.1 hE
  simp only [ReductionCompatible.up]; rw [residue_map_add_comp h]
  exact independent_shift_identity hx le (h1.comp (residue_map_of_le h))
    (h3.mono (fun _ _ e => congrArg (dist_le_of_rare_residue_error p j) e) fun _ _ e => e) (dist_le_of_rare_residue_error p j)

theorem lift_le_valuation_condition (h : j ≤ n) (hx : Eqv x) (le : Le x (witt_lift_matrix_condition W)) : Le (x.up n) (witt_lift_matrix_condition W) := by
  simpa using up_le_scaled_valuation h hx (ϱ := 1) (by simpa using le)

theorem multiplier_lift_eq_comp (h : j ≤ n) (hy : Eqv y) (c : ℝ≥0) (hE : siegel_uniformization_1 E) :
    bounded_multiplier_of_cell_bounds W c (y.up n) E = bounded_multiplier_of_cell_bounds W c y (dist_le_of_rare_residue_error p j ∘ E) :=
  bounded_multiplier_comp (φ := valuation_coordinate_map h) (valuation_coordinate_surjective h) hy c hE

theorem filtration_map_perturbation {D : CommonMeasureFamily W} {η l : ℝ} (h : HomogeneousEliminationData p η l) {G : ReductionCompatible W j}
    (hG : Num_100 D η l j G) (hn : j + 1 ≤ n) {c ϱ : ℝ≥0} (h_loc_1054 : c ≤ ϱ) (hE : siegel_uniformization_1 (exi_114 E E')) :
    filtration_level_condition_bounded_filtration_map E (c • witt_lift_matrix_condition W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G.up n E') = c • (reduction_compatible_succ G).up n E := by
  have hj := Nat.le_of_succ_le hn
  refine (independent_lift_estimate (φ := valuation_coordinate_map hn) (valuation_coordinate_surjective hn) (χ := valuation_coordinate_map hj)
    (valuation_coordinate_surjective hj) (μ := AddMonoidHom.mulLeft (p : ZMod (p ^ n)))
    (fun x hx => (valuation_coordinate_eq_zero_iff hn _).2 ?_) (fun y hy => ?_) hE c
    ((hG.equivariant_filtration_assignment_of_approx.eqv.smul ϱ).exists_base_coordinates_of_galois_stable_line (uniform_reduce_prime_power hj hE.snd))).trans ?_
  · rw [pow_succ']; exact mul_dvd_mul_left _ ((valuation_coordinate_eq_zero_iff hj x).1 hx)
  · obtain ⟨k, hk⟩ := (valuation_coordinate_eq_zero_iff hn y).1 hy
    exact ⟨_ * k, (valuation_coordinate_eq_zero_iff hj _).2 (dvd_mul_right _ _), by simp [hk, pow_succ', mul_assoc]⟩
  · convert hG.bounded_scaled_filtration_map h h_loc_1054 (uniformization_truncate_pair hn hj hE) using 5
    · rfl
    · funext ω
      show dist_le_of_rare_residue_error p (j + 1) (E ω + (p : ZMod (p ^ n)) * E' ω) = _
      rw [Function.comp_apply, Function.comp_apply, ← residue_residue (Nat.le_succ j) hn (E' ω), up_reduce_eq_prime_mul,
        residue_reduction_add hn, reduce_prime_pow_mul hn, residue_reduction_nat_cast hn]
    · rfl

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.weighted_witt_coordinate_set_inclusion
