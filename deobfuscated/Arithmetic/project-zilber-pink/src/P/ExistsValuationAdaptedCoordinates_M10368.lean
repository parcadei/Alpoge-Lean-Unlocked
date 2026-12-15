import P.AffineRelationSystem_M15513
import P.DistLeOfRareResidueError_M83668

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.AnalyticMatrixFamilies
open Matrix Complex Filter Topology Metric finite_scale_index.L finite_scale_index.analytic_on_complex_ball.Y finite_scale_index.Z.PolynomialDifferentials_2
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition)
open finite_scale_index.N.AnalyticDerivatives (theta_conjugation_relation local_section_family_1 analytic_at_subalgebra matrix_condition_mul_1 product_automorphism_inv analytic_germ_iff_analytic_at)
open finite_scale_index.analytic_on_complex_ball (local_parameter smooth_continuity_condition_2 height_estimate_of_quartic_duplication sum_100)
open finite_scale_index.analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients local_parameter_action_1)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
variable {D : IsHypersurfacePresentation} {ψ : complex_coordinate_condition D.n ℝ → ℂ} {k : ℕ} {x : complex_coordinate_condition D.n ℝ} {Z Z' n : complex_coordinate_condition D.n ℂ} {P c S : ℝ} {𝒲 : Submodule ℂ (complex_coordinate_condition D.n ℂ)} {W : AddSubmonoid (complex_coordinate_condition D.n ℂ)}
  {ι : Type} {v : ι → complex_coordinate_condition D.n ℂ}

variable (ψ k x Z S W) in
def bounded_affine_relations_on_translate : Prop := ∀ s ∈ W, AffineRelationSystem x (s + Z) ∧ ‖val ψ k x (s + Z)‖ ≤ S
variable (cn : smooth_continuity_condition_2) (h : Ab 𝒲) (w : ∀ s ∈ W, s ∈ 𝒲)
include cn h w
theorem bounded_affine_relations_on_translate.con_101 (b : bounded_affine_relations_on_translate ψ k x Z S W) (hx : x ∈ D.X) (m : Z ∈ 𝒲) (d : PeriodicAffineRelations ψ k n P c) (hn : ∀ r : ℝ, (r : ℂ) • n ∈ W) {t : ℝ}
    (t0 : 0 ≤ t) : bounded_affine_relations_on_translate ψ k x ((I * t) • n + Z) (Real.exp (c * t) * S) W := fun s hs => by
  have o := (b s hs).1
  have m1 := add_mem (w s hs) m
  have dot_product_singleton_words : n ∈ 𝒲 := by simpa using w _ (hn 1)
  have co := fun (ζ : ℂ) z => automorphy_factor_action (ψ := ψ) (k := k) cn h hx m1 (𝒲.smul_mem ζ dot_product_singleton_words) o (d.ok _ (chosen_value_spec o).1 ζ z)
  have j := norm_pos_iff.2 (pow_ne_zero k ((cn D).1 _ (h.algebraic_adjoin_of_dimension_gap m1) x hx _ (chosen_value_spec o)).1)
  have i := t0.trans_eq (valuation_le_aeval_pow t).symm
  rw [add_left_comm, (co _ i).2, norm_div, div_le_iff₀ j, mul_assoc]
  refine ⟨(co _ i).1, d.homogeneous_relation_matrix _ (chosen_value_spec o).1 _ (fun r => ?_) t t0⟩
  have := (b _ (add_mem (hn r) hs)).2
  rwa [add_assoc, (co _ (ofReal_im r).ge).2, norm_div, div_le_iff₀ j] at this
variable (d : ∀ i, PeriodicAffineRelations ψ k (v i) P c ∧ ∀ r : ℝ, (r : ℂ) • v i ∈ W)
include d
theorem bounded_affine_relations_on_translate.pol_100 (b : bounded_affine_relations_on_translate ψ k x 0 S W) (hx : x ∈ D.X) {t : ι → ℝ} (t0 : ∀ i, 0 ≤ t i) (s : Finset ι) :
    bounded_affine_relations_on_translate ψ k x (∑ i ∈ s, (I * t i) • v i) (Real.exp (c * ∑ i ∈ s, t i) * S) W := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using b
  | insert i s n ih =>
    rw [Finset.sum_insert n, Finset.sum_insert n, mul_add, Real.exp_add, mul_assoc]
    exact ih.con_101 cn h w hx (sum_mem fun i _ => by rw [mul_smul]; exact 𝒲.smul_mem _ (w _ ((d i).2 _))) (d i).1 (d i).2 (t0 i)
theorem shift (hx : x ∈ D.X) (m : Z ∈ 𝒲) (o : AffineRelationSystem x Z) (r : ι → ℝ) (s : Finset ι) : AffineRelationSystem x (∑ i ∈ s, (r i : ℂ) • v i + Z) ∧
    ((∀ i, ∃ m : ℤ, r i = P * m) → val ψ k x (∑ i ∈ s, (r i : ℂ) • v i + Z) = val ψ k x Z) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, zero_add]; exact ⟨o, fun _ => rfl⟩
  | insert i s n ih =>
    have co := automorphy_factor_action (ψ := ψ) (k := k) cn h hx (add_mem (sum_mem fun i _ => w _ ((d i).2 (r i))) m) (w _ ((d i).2 (r i))) ih.1
      ((d i).1.ok _ (chosen_value_spec ih.1).1 _ (ofReal_im _).ge)
    rw [Finset.sum_insert n, add_assoc]
    refine ⟨co.1, fun e => co.2.trans ?_⟩
    obtain ⟨m, e'⟩ := e i
    rw [e', (d i).1.eve_101 _ (chosen_value_spec ih.1).1]
    exact ih.2 e
theorem exists_valuation_adapted_coordinates [Fintype ι] (hψ : D.DifferentiablePointGerm ψ) (ch : HomogeneousConePresentation D) (P0 : 0 < P) (sp : ∀ s ∈ W, ∃ r : ι → ℝ, s = ∑ i, (r i : ℂ) • v i)
    {K : Set (complex_coordinate_condition D.n ℝ)} (hK : IsCompact K ∧ K ⊆ D.X) : ∃ S, ∀ x ∈ K, bounded_affine_relations_on_translate ψ k x 0 S W := by
  have ok : ∀ x ∈ D.X, ∀ r : ι → ℝ, AffineRelationSystem x (∑ i, (r i : ℂ) • v i) := fun x hx r => by
    simpa only [add_zero] using (shift cn h w d hx (zero_mem _) (local_condition_of_mem_1 hx) r Finset.univ).1
  have m : ∀ z : ι → ℂ, ∑ i, z i • v i ∈ 𝒲 := fun z => sum_mem fun i _ => 𝒲.smul_mem _ (by simpa using w _ ((d i).2 1))
  obtain ⟨S, hS⟩ := (((isCompact_closedBall (0 : ι → ℝ) P).image (f := fun r i => (r i : ℂ)) (by fun_prop)).prod
    (hK.1.image_of_continuousOn (ch.ana_103.2.mono hK.2))).exists_bound_of_continuousOn
      (f := fun q : (ι → ℂ) × (Fin ch.N → ℂ) => val ψ k (ch.pt q.2) (∑ i, q.1 i • v i)) (by
        rintro ⟨_, _⟩ ⟨⟨r, -, rfl⟩, x, hx, rfl⟩
        have u := (ch.bij.2 x (hK.2 hx)).1
        exact (analytic_cone_composition cn hψ ch (F := fun z : ι → ℂ => ∑ i, z i • v i) (Finset.analyticAt_fun_sum _ fun i _ =>
          AnalyticAt.smul (f := fun z : ι → ℂ => z i) (g := fun _ => v i) (analyticAt_pi_iff.1 analyticAt_id i) analyticAt_const) (fun z => h.algebraic_adjoin_of_dimension_gap (m z)) u
            (ok _ (ch.bij.1 _ u).1 r)).continuousAt.continuousWithinAt)
  refine ⟨S, fun x hx s hs => ?_⟩
  obtain ⟨r, rfl⟩ := sp s hs
  rw [add_zero]
  refine ⟨ok x (hK.2 hx) r, ?_⟩
  choose n r' tendsto_inv_pow_at_top_zero r1 e using fun i => dist_le_of_rare_residue_error P0 (r i)
  have b := hS (_, _) ⟨⟨r', mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg P0.le).2 fun i => (Real.norm_of_nonneg (tendsto_inv_pow_at_top_zero i)).trans_le (r1 i)),
    rfl⟩, x, hx, rfl⟩
  have e' : ∑ i, (r i : ℂ) • v i = ∑ i, ((P * n i : ℝ) : ℂ) • v i + ∑ i, (r' i : ℂ) • v i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← add_smul, ← ofReal_add, ← e]
  rw [e', (shift cn h w d (hK.2 hx) (m _) (ok x (hK.2 hx) r') (fun i => P * n i) Finset.univ).2 fun i => ⟨_, rfl⟩,
    ← (ch.bij.2 x (hK.2 hx)).2.1]
  exact b

end finite_scale_index.polynomial_differentiation_condition_1.AnalyticMatrixFamilies
