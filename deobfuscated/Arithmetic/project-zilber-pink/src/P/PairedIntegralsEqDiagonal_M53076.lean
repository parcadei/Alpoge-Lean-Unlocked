module
public import P.InvariantSiegelFamily_M18411
import P.LiftedFiltrationMono_M08120

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators
@[expose] public section
open Filter Topology
open scoped NNReal
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeReduction_4
open _root_.Ari_102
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
theorem square_corner_bounds_limit {Ξ a b : W.M.F} {x y : ℕ → W.M.F} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) (h : ∀ k, SquareCornerBounds Ξ (x k) (y k)) : SquareCornerBounds Ξ a b := by
  have lim : Tendsto (fun k => dist a (x k) + dist (y k) b) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := a)).dist hx).add (hy.dist (tendsto_const_nhds (x := b)))
  simp only [SquareCornerBounds] at h ⊢
  refine le_antisymm (ge_of_tendsto' lim fun k => ?_) (matrix_weight_nonneg _ _ _)
  linarith [h k, weighted_dist_triangle Ξ a (x k) b, weighted_dist_triangle Ξ (x k) (y k) b, projected_distance_le_dist Ξ a (x k),
    projected_distance_le_dist Ξ (y k) b]
section Cone
variable {Y : Type} [MetricSpace Y] [MetricCone Y] [Had_100 Y] {a b : Y} {x y : ℕ → Y}
omit [Had_100 Y] in
theorem tendsto_bilinear_form_1 (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => matrix_family_bilinear_form (x k) (y k)) atTop (𝓝 (matrix_family_bilinear_form a b)) :=
  ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2
theorem tendsto_cone_add (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => x k ⊞₂ y k) atTop (𝓝 (a ⊞₂ b)) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_translate_scaled_sum _ _ _ _)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy))
end Cone
variable [W.IsDense]
variable (D) in
theorem nonempty_reduction_approximation (hp : 7 ≤ p) (h : InseparableResidueComparison p γ) : Nonempty (ReductionApproximation D γ) := by
  choose δ X F lt using fun k : ℕ => exists_large_invariant_siegel_fiber D hp h (Nat.one_div_pos_of_nat (n := k))
  refine ⟨⟨δ, X, hp, h.1, F, ?_⟩⟩
  exact squeeze_zero (fun _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    (fun k => (lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat
theorem dist_low_eq_of_constant_dist (hp : 7 ≤ p) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) (h : measurable_bounded_on_fundamental_interval p γ)
    (h' : measurable_bounded_on_fundamental_interval p γ') (hj : j ≤ n) :
    dist (low D n γ j E) (low D n γ' j E) ^ 2 = j * summable_on_cone_of_polynomial_bound p γ γ' := by
  rw [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, window_pairing_eq_sum_integrals hp hE h h hj, window_pairing_eq_sum_integrals hp hE h' h' hj,
    window_pairing_eq_sum_integrals hp hE h h' hj, profile_distance_expansion h h', min_self]
  ring
namespace ReductionApproximation
variable (A : ReductionApproximation D γ) {E : characteristic_locus → ZMod (p ^ n)}
theorem tendsto_rel_at_top (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    Tendsto (fun k => low D n (A.δ k) j E) atTop (𝓝 (low D n γ j E)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have e : ∀ k, dist (low D n (A.δ k) j E) (low D n γ j E) = Real.sqrt (j * summable_on_cone_of_polynomial_bound p γ (A.δ k)) :=
    fun k => by
      rw [dist_comm, ← dist_low_eq_of_constant_dist (D := D) A.meromorphic_data hE A.frame_vanishing_and_independence (A.pro_100 k).frame_vanishing_and_independence hj, Real.sqrt_sq dist_nonneg]
  simp only [e]
  simpa using (A.lim.const_mul (j : ℝ)).sqrt
theorem tendsto_uniformized_sequence {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) :
    Tendsto (fun k => A.X k j E) atTop (𝓝 (A.Z j E)) := by
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
  have d : ∀ k k', dist (A.X k j E) (A.X k' j E) =
      dist (low D j (A.δ k) j E) (low D j (A.δ k') j E) := fun k k' => by
    have e := (A.pro_100 k).galois_family_estimate A.meromorphic_data (A.pro_100 k') le_rfl hE
    rwa [up_self, up_self] at e
  have c := (A.tendsto_rel_at_top le_rfl hE).cauchySeq
  rw [Metric.cauchySeq_iff] at c ⊢
  simpa only [d] using c
theorem tendsto_up (hj : j ≤ n) (hE : siegel_uniformization_1 E) :
    Tendsto (fun k => (A.X k j).up n E) atTop (𝓝 ((A.Z j).up n E)) :=
  A.tendsto_uniformized_sequence (hE.comp (residue_map_of_le hj))
theorem square_corner_bounds_of_form (hj : j ≤ n) (hE : siegel_uniformization_1 E) : SquareCornerBounds (invariant_form_matrix W n E) ((A.Z j).up n E) (low D n γ j E) :=
  square_corner_bounds_limit (A.tendsto_up hj hE) (A.tendsto_rel_at_top hj hE) fun k => (A.pro_100 k).mab_100 A.meromorphic_data hj hE
theorem mab_100 {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) :
    SquareCornerBounds (invariant_form_matrix W j E) (A.Z j E) (residue_profile_mem D j (fun _ => γ) E) := by
  have h := A.square_corner_bounds_of_form le_rfl hE
  rwa [up_self, low,
    PrimeResidueMeasures.residue_profile_congr (γ' := fun _ => γ) (fun i hi => by simp [level_weight, hi]) E] at h
theorem sum_100 (A' : ReductionApproximation D γ') (hj : j ≤ n) (hj' : j' ≤ n) (hE : siegel_uniformization_1 E) :
    matrix_family_bilinear_form ((A.Z j).up n E) ((A'.Z j').up n E) = (min j j' : ℕ) * pri_101 p γ γ' := by
  rw [← window_pairing_eq_sum_integrals (D := D) A.meromorphic_data hE A.frame_vanishing_and_independence A'.frame_vanishing_and_independence hj]
  exact tendsto_nhds_unique (tendsto_bilinear_form_1 (A.tendsto_up hj hE) (A'.tendsto_up hj' hE)) <|
    (tendsto_bilinear_form_1 (A.tendsto_rel_at_top hj hE) (A'.tendsto_rel_at_top hj' hE)).congr fun k =>
    ((A.pro_100 k).independent_sum_matrix_estimate A.meromorphic_data (A'.pro_100 k) hj hj' hE).symm
theorem paired_integrals_eq_diagonal {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) : matrix_family_bilinear_form (witt_lift_matrix_condition W E) (A.Z j E) = j * prime_profile_value p γ := by
  rw [← low_pairing_eq_mul_prime_profile (D := D) A.meromorphic_data hE A.frame_vanishing_and_independence le_rfl]
  refine tendsto_nhds_unique (tendsto_bilinear_form_1 tendsto_const_nhds (A.tendsto_uniformized_sequence hE)) ?_
  refine (tendsto_bilinear_form_1 tendsto_const_nhds (A.tendsto_rel_at_top le_rfl hE)).congr fun k => ?_
  have e := (A.pro_100 k).paired_integrals_eq_diagonal A.meromorphic_data le_rfl hE
  rw [up_self] at e
  exact e.symm
theorem exists_bounded_local_ideal_expansion {E : characteristic_locus → ZMod (p ^ 0)} (hE : siegel_uniformization_1 E) : A.Z 0 E = 0 := by
  have h := A.sum_100 A (j := 0) (j' := 0) le_rfl le_rfl hE
  rw [up_self, pairing_self_eq_norm_sq] at h
  simpa [isi_100] using h
theorem equivariant_filtration_assignment_of_approx (j : ℕ) : EquivariantFiltrationAssignment (A.Z j) where
  eqv g E hE := tendsto_nhds_unique
    (((isometry_smul W.M.F g).continuous.tendsto _).comp (A.tendsto_uniformized_sequence hE))
    ((A.tendsto_uniformized_sequence (hE.prime_power_lift_condition_reindex g)).congr fun k => ((A.pro_100 k).eqv j g E hE).symm)
  preserved_under_nonneg_shift _ hE := mem_polar_of_residue_tests A.meromorphic_data hE (fun _ => A.frame_vanishing_and_independence) (A.mab_100 hE)
omit [W.IsDense] in
theorem exists_adjoin_coeffs_of_valuation_cover (β : (ZMod (p ^ j))ˣ) {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) :
    A.Z j (fun ω => β * E ω) = A.Z j E :=
  congrArg (limUnder atTop) (funext fun k => (A.pro_100 k).unit j β E hE)
theorem valuation_of_directional_difference (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    PrimeResidueMeasures.HomogeneousMonomialCircuit ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((A.Z j).up n) ((A.Z j').up n) := fun E E' hE => by
  obtain ⟨h₁, h₂, -⟩ := uniform_pair_iff.1 hE
  have h₃ := (uniform_pair_iff.1 (PrimeResidueMeasures.uniformization_shear_1 hE ((p : ZMod (p ^ n)) ^ (i : ℕ)))).1
  exact tendsto_nhds_unique (tendsto_cone_add (A.tendsto_up hj h₃) (A.tendsto_up hj' h₂))
    ((tendsto_cone_add (A.tendsto_up hj h₁) (A.tendsto_up hj' h₂)).congr fun k =>
      ((A.pro_100 k).sh n j j' i hj hj' hi E E' hE).symm)
theorem model_eq_of_uniformization {X : ∀ j, ReductionCompatible W j} (F : Inv_100 D γ X) {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) :
    A.Z j E = X j E := by
  refine tendsto_nhds_unique (A.tendsto_uniformized_sequence hE) <| tendsto_iff_dist_tendsto_zero.2 <|
    (tendsto_iff_dist_tendsto_zero.1 (A.tendsto_rel_at_top le_rfl hE)).congr fun k => ?_
  have e := (A.pro_100 k).galois_family_estimate A.meromorphic_data F le_rfl hE
  rw [up_self, up_self] at e
  exact e.symm
end ReductionApproximation
end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeReduction_4
