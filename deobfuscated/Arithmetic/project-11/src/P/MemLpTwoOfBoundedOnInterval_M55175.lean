module

public import P.NormKroneckerEqMul_M44995
public import P.ExistsDualCoordinateExpansion_M56694

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 EquivariantVectorCovectorFamily EquivariantPrimeFamilies
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem galois_weight_type.mem_lp_two_of_bounded_on_interval (γ : galois_weight_type (p := p)) {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    MemLp (fun μ => (γ.1 μ : ℝ)) 2 m := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine MemLp.of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C (mem_of_superset h fun μ hμ => ?_)
  simpa using hC ⟨μ, hμ, rfl⟩

variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}
theorem EquivariantVectorCovectorFamily.theta_transformation_law.pairing_polarization {X Y : EquivariantVectorCovectorFamily a} (h : theta_transformation_law X Y) (s) :
    dist (X.change_box_modulus s) (Y.change_box_modulus s) ^ 2 = dist (X.f 0) (Y.f 0) ^ 2 / 2 := by
  rw [dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, norm_sq_eq_add_of_orthogonal, norm_sq_eq_add_of_orthogonal, h.change_modulus_pairing_eq_half]
  ring

namespace FundamentalIntervalMeasure
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : EquivariantVectorCovectorFamily a} (B : FundamentalIntervalMeasure X)
def galois_weight_pair (γ γ' : galois_weight_type (p := p)) (s t : OnePoint (ZMod p)) : M.F := (B.frame_vanishing_and_independence γ).change_box_modulus s ⊞₂ (B.frame_vanishing_and_independence γ').change_box_modulus t
variable {s t u : OnePoint (ZMod p)}
theorem frame_box_sum (γ δ : galois_weight_type) (s) : (B.frame_vanishing_and_independence (γ.add δ)).change_box_modulus s = (B.frame_vanishing_and_independence γ).change_box_modulus s ⊞₂ (B.frame_vanishing_and_independence δ).change_box_modulus s :=
  (B.add γ δ _ fun _ => rfl).change_box_modulus s
theorem change_box_modulus_smul_weight (c : ℝ≥0) (γ : galois_weight_type) (s) : (B.frame_vanishing_and_independence (γ.smul c)).change_box_modulus s = c • (B.frame_vanishing_and_independence γ).change_box_modulus s := by
  rw [(B.smul c γ _ fun _ => rfl).change_box_modulus, EquivariantVectorCovectorFamily.change_box_modulus_smul_weight]
theorem weight_pair_zero (γ : galois_weight_type) (s t) : B.galois_weight_pair γ (.const 0) s t = (B.frame_vanishing_and_independence γ).change_box_modulus s := by
  rw [galois_weight_pair, (B.constant_frame_equiv_smul 0).change_box_modulus, EquivariantVectorCovectorFamily.change_box_modulus_smul_weight, MetricCone.nnreal_zero_smul, box_zero_eq_top]
theorem weight_pair_swap (γ γ' : galois_weight_type) (s t) : B.galois_weight_pair γ' γ s t = B.galois_weight_pair γ γ' t s := binary_sum_comm _ _
theorem weight_pair_smul (c : ℝ≥0) (γ γ' : galois_weight_type) (s t) : B.galois_weight_pair (γ.smul c) (γ'.smul c) s t = c • B.galois_weight_pair γ γ' s t := by
  rw [galois_weight_pair, change_box_modulus_smul_weight, change_box_modulus_smul_weight, ← smul_metric_cone_box, galois_weight_pair]
theorem weight_pair_add (h : s ≠ t) (γ γ' δ δ' : galois_weight_type) :
    B.galois_weight_pair (γ.add δ) (γ'.add δ') s t = B.galois_weight_pair γ γ' s t ⊞₂ B.galois_weight_pair δ δ' s t := by
  rw [galois_weight_pair, frame_box_sum, frame_box_sum, HomogeneousEliminationData.partial_add_interchange ((B.frame_vanishing_and_independence δ).compatible_pair_of_ne_1 h) ((B.frame_vanishing_and_independence δ').compatible_pair_of_ne_1 h.symm)
    (elimination_of_distinct_parameters (B.local_sections_of_radial_contraction _ _) h) (theta_transform_change_modulus (B.local_sections_of_radial_contraction _ _) h) (theta_transform_change_modulus (B.local_sections_of_radial_contraction _ _) h.symm)
    (elimination_of_distinct_parameters (B.local_sections_of_radial_contraction _ _) h.symm) (theta_transform_change_modulus (B.local_sections_of_radial_contraction _ _) h.symm), galois_weight_pair, galois_weight_pair]
private theorem weight_cross_sum_eq (h : s ≠ t) (γ γ' δ' : galois_weight_type) :
    B.galois_weight_pair γ γ' s t ⊞₂ ((B.frame_vanishing_and_independence δ').change_box_modulus s ⊞₂ (B.frame_vanishing_and_independence γ').change_box_modulus s) = (B.frame_vanishing_and_independence (γ.add δ')).change_box_modulus s := by
  rw [galois_weight_pair, frame_box_sum, HomogeneousEliminationData.add_elimination_cancel ((B.frame_vanishing_and_independence γ').compatible_pair_of_ne_1 h.symm) (theta_transform_change_modulus (B.local_sections_of_radial_contraction _ _) h.symm)
    (theta_transform_change_modulus (B.local_sections_of_radial_contraction _ _) h.symm)]
theorem weight_pair_dist_sq (h : s ≠ t) (γ γ' δ δ' : galois_weight_type) : dist (B.galois_weight_pair γ γ' s t) (B.galois_weight_pair δ δ' s t) ^ 2 =
    (∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂B.m) / 2 := by
  have adj_100 := (B.frame_vanishing_and_independence (δ'.add γ')).compatible_pair_of_ne_1 h
  have par : ∀ η η', HomogeneousEliminationData ((B.frame_vanishing_and_independence (δ'.add γ')).change_box_modulus s) ((B.frame_vanishing_and_independence (δ'.add γ')).change_box_modulus t) (B.galois_weight_pair η η' s t) :=
    fun η η' => HomogeneousEliminationData.box adj_100 (elimination_of_distinct_parameters (B.local_sections_of_radial_contraction _ _) h) (theta_transform_change_modulus (B.local_sections_of_radial_contraction _ _) h)
  rw [← HomogeneousEliminationData.dist_translate_scaled_sum adj_100 (par γ γ') (par δ δ'), frame_box_sum, B.weight_cross_sum_eq h, binary_sum_comm ((B.frame_vanishing_and_independence δ').change_box_modulus s),
    B.weight_cross_sum_eq h, (B.local_sections_of_radial_contraction _ _).pairing_polarization, (B.frame_dist_sq_eq_integral _ _).1]
  congr 2 with μ
  simp only [galois_weight_type.add, NNReal.coe_add]
  ring
theorem weight_pair_approx (h : s ≠ t) {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (le : B.m ≤ m)
    {γ γ' δ δ' : galois_weight_type} {ε : ℝ} (hε : 0 < ε)
    (mab_100 : ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε ^ 2) :
    dist (B.galois_weight_pair γ γ' s t) (B.galois_weight_pair δ δ' s t) < ε := by
  have mono := integral_mono_measure le (.of_forall fun _ => sq_nonneg _)
    (((γ.mem_lp_two_of_bounded_on_interval hm).sub (γ'.mem_lp_two_of_bounded_on_interval hm)).sub ((δ.mem_lp_two_of_bounded_on_interval hm).sub (δ'.mem_lp_two_of_bounded_on_interval hm))).integrable_sq
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  rw [B.weight_pair_dist_sq h]
  exact (div_lt_iff₀ two_pos).2 ((mono.trans_lt mab_100).trans (by nlinarith [sq_pos_of_pos hε]))
theorem galois_weight_pair_congr (h : s ≠ t) {γ γ' δ δ' : galois_weight_type} (e : ∀ μ, γ.1 μ + δ'.1 μ = δ.1 μ + γ'.1 μ) :
    B.galois_weight_pair γ γ' s t = B.galois_weight_pair δ δ' s t := by
  have zero : ∀ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 = 0 := fun μ => by
    have : (γ.1 μ + δ'.1 μ : ℝ) = δ.1 μ + γ'.1 μ := by exact_mod_cast e μ
    exact pow_eq_zero_iff two_ne_zero |>.2 (by linarith)
  have := B.weight_pair_dist_sq h γ γ' δ δ'
  simp only [zero, integral_zero, zero_div] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
theorem double_weight_pair (hst : s ≠ t) (finite_family_of_valuation_bound : s ≠ u) (htu : t ≠ u) (γ γ' : galois_weight_type) :
    B.galois_weight_pair γ γ' s t ⊞₂ B.galois_weight_pair γ γ' s u = (2 : ℝ≥0) • (B.frame_vanishing_and_independence (γ.galois_weight_pairing γ')).change_box_modulus s := by
  have diff : ∀ μ, γ.1 μ + (γ'.galois_weight_pairing γ).1 μ = (γ.galois_weight_pairing γ').1 μ + γ'.1 μ := fun μ => by
    change γ.1 μ + (γ'.1 μ - γ.1 μ) = γ.1 μ - γ'.1 μ + γ'.1 μ
    rw [add_tsub_eq_max, tsub_add_eq_max]
  have ske_100 : has_line_deriv_at_pairing (B.frame_vanishing_and_independence (γ.galois_weight_pairing γ')) (B.frame_vanishing_and_independence (γ'.galois_weight_pairing γ)) = 0 := by
    rw [B.independent_sum_matrix_estimate]
    refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    change ((γ.1 μ - γ'.1 μ : ℝ≥0) : ℝ) * (γ'.1 μ - γ.1 μ : ℝ≥0) = 0
    rcases le_total (γ.1 μ) (γ'.1 μ) with le | le <;> simp [tsub_eq_zero_of_le le]
  have par : HomogeneousEliminationData ((B.frame_vanishing_and_independence (γ'.galois_weight_pairing γ)).change_box_modulus t) ((B.frame_vanishing_and_independence (γ'.galois_weight_pairing γ)).change_box_modulus u) ((B.frame_vanishing_and_independence (γ.galois_weight_pairing γ')).change_box_modulus s) := by
    rw [HomogeneousEliminationData, (B.local_sections_of_radial_contraction _ _).bilinear_form_vanishes_on_box_change ske_100, (B.local_sections_of_radial_contraction _ _).bilinear_form_vanishes_on_box_change ske_100, add_zero]
  rw [B.galois_weight_pair_congr hst diff, B.galois_weight_pair_congr finite_family_of_valuation_bound diff, galois_weight_pair, galois_weight_pair,
    HomogeneousEliminationData.add_elimination_cancel ((B.frame_vanishing_and_independence _).compatible_pair_of_ne_1 htu) par par, ← one_add_one_eq_two, ← smul_add_smul_same, _root_.one_smul]
end FundamentalIntervalMeasure

end Ari_102.PrimeLocalAnalysis
