module
public import P.InvariantSiegelFamily_M75256
import P.LiftedFiltrationMono_M80197

@[expose] public section
open Filter Topology
open scoped NNReal
noncomputable section
namespace Ari_102.Pri_101.PrimeReduction_4
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {n j j' : ℕ}

structure ReductionApproximation (D : CommonMeasureFamily W) (γ : ℝ → ℝ≥0) where
  δ : ℕ → ℝ → ℝ≥0
  X : ℕ → ∀ j, ReductionCompatible W j
  meromorphic_data : 7 ≤ p
  frame_vanishing_and_independence : measurable_bounded_on_fundamental_interval p γ
  pro_100 : ∀ k, Inv_100 D (δ k) (X k)
  lim : Tendsto (fun k => summable_on_cone_of_polynomial_bound p γ (δ k)) atTop (𝓝 0)

variable {D : CommonMeasureFamily W} {γ γ' : ℝ → ℝ≥0}

def ReductionApproximation.Z (A : ReductionApproximation D γ) (j : ℕ) : ReductionCompatible W j := fun E => limUnder atTop fun k => A.X k j E

theorem square_corner_bounds_limit {Ξ a b : W.M.F} {x y : ℕ → W.M.F} (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (h : ∀ k, SquareCornerBounds Ξ (x k) (y k)) : SquareCornerBounds Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun k => dist a (x k) + dist b (y k)) ?_ fun k => ?_)
    (matrix_weight_nonneg _ _ _)
  · simpa using ((tendsto_const_nhds (x := a)).dist hx).add ((tendsto_const_nhds (x := b)).dist hy)
  · have h₁ := weighted_dist_triangle Ξ a (x k) b
    rw [(h k).weighted_dist_eq_dist_map] at h₁
    linarith [projected_distance_le_dist Ξ a (x k), projected_distance_le_dist Ξ (y k) b, dist_comm b (y k)]

section Cone
variable {Y : Type} [MetricSpace Y] [MetricCone Y] [Had_100 Y] {a b : Y} {x y : ℕ → Y}
omit [Had_100 Y] in
theorem tendsto_bilinear_form_1 (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => matrix_family_bilinear_form (x k) (y k)) atTop (𝓝 (matrix_family_bilinear_form a b)) := by
  have := ((MetricCone.continuous_bilinear_form_1 (X := Y)).tendsto (a, b)).comp (hx.prodMk_nhds hy)
  simpa only [Function.comp_def] using this
theorem tendsto_cone_add (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => x k ⊞₂ y k) atTop (𝓝 (a ⊞₂ b)) := by
  have := ((MetricCone.continuous_pair_add (X := Y)).tendsto (a, b)).comp (hx.prodMk_nhds hy)
  simpa only [Function.comp_def] using this
end Cone

variable [W.IsDense]
variable (D) in
theorem nonempty_reduction_approximation (hp : 7 ≤ p) (h : InseparableResidueComparison p γ) : Nonempty (ReductionApproximation D γ) := by
  choose δ X F lt using fun k : ℕ => exists_large_invariant_siegel_fiber D hp h (Nat.one_div_pos_of_nat (n := k))
  exact ⟨⟨δ, X, hp, h.1, F, squeeze_zero (fun _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    (fun k => (lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩⟩

theorem dist_low_eq_of_constant_dist (hp : 7 ≤ p) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) (h : measurable_bounded_on_fundamental_interval p γ) (h' : measurable_bounded_on_fundamental_interval p γ') (hj : j ≤ n) :
    dist (low D n γ j E) (low D n γ' j E) ^ 2 = j * summable_on_cone_of_polynomial_bound p γ γ' := by
  rw [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, window_pairing_eq_sum_integrals hp hE h h hj, window_pairing_eq_sum_integrals hp hE h' h' hj, window_pairing_eq_sum_integrals hp hE h h' hj,
    profile_distance_expansion h h', min_self]
  ring

namespace ReductionApproximation
variable (A : ReductionApproximation D γ) {E : characteristic_locus → ZMod (p ^ n)}

theorem tendsto_rel_at_top (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    Tendsto (fun k => low D n (A.δ k) j E) atTop (𝓝 (low D n γ j E)) := by
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have := (A.lim.const_mul (j : ℝ)).sqrt
  simp only [← dist_low_eq_of_constant_dist (D := D) A.meromorphic_data hE A.frame_vanishing_and_independence (A.pro_100 _).frame_vanishing_and_independence hj, Real.sqrt_sq dist_nonneg] at this
  simpa only [dist_comm, mul_zero, Real.sqrt_zero] using this

theorem tendsto_uniformized_sequence {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) : Tendsto (fun k => A.X k j E) atTop (𝓝 (A.Z j E)) := by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (A.tendsto_rel_at_top (le_refl j) hE).cauchySeq ε hε
  refine ⟨N, fun a ha b hb => ?_⟩
  have := (A.pro_100 a).galois_family_estimate A.meromorphic_data (A.pro_100 b) le_rfl hE
  rw [up_self, up_self] at this
  exact this.trans_lt (hN a ha b hb)
theorem tendsto_up (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    Tendsto (fun k => (A.X k j).up n E) atTop (𝓝 ((A.Z j).up n E)) := A.tendsto_uniformized_sequence (weighted_witt_coordinate_set_inclusion.uniform_reduce_prime_power hj hE)

theorem square_corner_bounds_of_form (hj : j ≤ n) (hE : siegel_uniformization_1 E) : SquareCornerBounds (invariant_form_matrix W n E) ((A.Z j).up n E) (low D n γ j E) :=
  square_corner_bounds_limit (A.tendsto_up hj hE) (A.tendsto_rel_at_top hj hE) fun k => (A.pro_100 k).mab_100 A.meromorphic_data hj hE
theorem mab_100 {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) : SquareCornerBounds (invariant_form_matrix W j E) (A.Z j E) (residue_profile_mem D j (fun _ => γ) E) := by
  have := A.square_corner_bounds_of_form le_rfl hE
  rwa [up_self, low, PrimeResidueMeasures.residue_profile_congr (γ' := fun _ => γ) fun i hi => by simp [level_weight, hi]] at this

theorem sum_100 (A' : ReductionApproximation D γ') (hj : j ≤ n) (hj' : j' ≤ n) (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form ((A.Z j).up n E) ((A'.Z j').up n E) = (min j j' : ℕ) * pri_101 p γ γ' := by
  rw [← window_pairing_eq_sum_integrals (D := D) A.meromorphic_data hE A.frame_vanishing_and_independence A'.frame_vanishing_and_independence hj]
  refine tendsto_nhds_unique (tendsto_bilinear_form_1 (A.tendsto_up hj hE) (A'.tendsto_up hj' hE)) ?_
  simp only [fun k => (A.pro_100 k).independent_sum_matrix_estimate A.meromorphic_data (A'.pro_100 k) hj hj' hE]
  exact tendsto_bilinear_form_1 (A.tendsto_rel_at_top hj hE) (A'.tendsto_rel_at_top hj' hE)

theorem paired_integrals_eq_diagonal {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) : matrix_family_bilinear_form (witt_lift_matrix_condition W E) (A.Z j E) = j * prime_profile_value p γ := by
  rw [← low_pairing_eq_mul_prime_profile (D := D) A.meromorphic_data hE A.frame_vanishing_and_independence le_rfl, ← up_self (A.Z j)]
  refine tendsto_nhds_unique (tendsto_bilinear_form_1 tendsto_const_nhds (A.tendsto_up le_rfl hE)) ?_
  simp only [fun k => (A.pro_100 k).paired_integrals_eq_diagonal A.meromorphic_data le_rfl hE]
  exact tendsto_bilinear_form_1 tendsto_const_nhds (A.tendsto_rel_at_top le_rfl hE)

theorem exists_bounded_local_ideal_expansion {E : characteristic_locus → ZMod (p ^ 0)} (hE : siegel_uniformization_1 E) : A.Z 0 E = 0 := by
  have := A.sum_100 A le_rfl le_rfl hE
  rw [up_self, pairing_self_eq_norm_sq, min_self, Nat.cast_zero, zero_mul] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

theorem equivariant_filtration_assignment_of_approx (j : ℕ) : EquivariantFiltrationAssignment (A.Z j) where
  eqv g E hE := by
    refine tendsto_nhds_unique ((A.tendsto_uniformized_sequence hE).const_smul g) ?_
    simp only [fun k => (A.pro_100 k).eqv j g E hE]
    exact A.tendsto_uniformized_sequence (hE.prime_power_lift_condition_reindex g)
  preserved_under_nonneg_shift E hE := mem_polar_of_residue_tests A.meromorphic_data hE (fun _ => A.frame_vanishing_and_independence) (A.mab_100 hE)

omit [W.IsDense] in
theorem exists_adjoin_coeffs_of_valuation_cover (β : (ZMod (p ^ j))ˣ) {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) : A.Z j (fun ω => β * E ω) = A.Z j E := by
  simp only [Z, fun k => (A.pro_100 k).unit j β E hE]

theorem valuation_of_directional_difference (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    PrimeResidueMeasures.HomogeneousMonomialCircuit ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((A.Z j).up n) ((A.Z j').up n) := fun E E' hE => by
  obtain ⟨h₁, h₂, -⟩ := uniform_pair_iff.1 hE
  refine tendsto_nhds_unique (tendsto_cone_add (A.tendsto_up hj (uniform_pair_iff.1 (PrimeResidueMeasures.uniformization_shear_1 hE _)).1)
    (A.tendsto_up hj' h₂)) ?_
  simp only [fun k => (A.pro_100 k).sh n j j' i hj hj' hi E E' hE]
  exact tendsto_cone_add (A.tendsto_up hj h₁) (A.tendsto_up hj' h₂)

theorem model_eq_of_uniformization {X : ∀ j, ReductionCompatible W j} (F : Inv_100 D γ X) {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) : A.Z j E = X j E := by
  rw [← up_self (A.Z j), ← up_self (X j)]
  refine tendsto_nhds_unique (A.tendsto_up le_rfl hE) (tendsto_iff_dist_tendsto_zero.2 ?_)
  simp only [fun k => (A.pro_100 k).galois_family_estimate A.meromorphic_data F le_rfl hE]
  exact tendsto_iff_dist_tendsto_zero.1 (A.tendsto_rel_at_top le_rfl hE)

end ReductionApproximation

end Ari_102.Pri_101.PrimeReduction_4
