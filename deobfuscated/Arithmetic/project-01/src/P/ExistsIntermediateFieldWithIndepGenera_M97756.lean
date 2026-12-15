import P.RationalBoxApproximation_M48317
import P.TendstoOfFlatValuationTransfer_M18499
import P.ArithmeticAction_M07932
import P.ExistsChartForParameterFiber_M57298
import P.EquivariantAdditionCriterion_M74768
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P.RelationTerm
open CategoryTheory AlgebraicGeometry int_106 is_dependent_over_set Additive
open w_arith.AbelianHeights_1 (AbelianVariety_1)
open w_arith.AbelianHeights_1.AbelianVariety_1 (sectionValue_1)
theorem sum_mul_map_sub_sum {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : sectionValue_1 P U s = PairedCoreHypotheses.ev P U s := rfl
variable {K : Ground_1} {A : AbelianVariety_1 K} {ι G : Type} (c : SmoothCoordinateFrame A.toOver ι)
theorem etale_solution_iff {R : Type} [Field R] {P : Spec (.of R) ⟶ A.toOver.left} {j : ι} (h : ⊤ ≤ P ⁻¹ᵁ c.U j) : c.EtaleSolution P fun i => PairedCoreHypotheses.ev P (c.U j) (c.t j i) :=
  have o : PairedCoreHypotheses.ev P (c.U j) (c.t j j) = 1 := by rw [c.one, ← sum_mul_map_sub_sum, SeparatingLiftFamily.section_value_eq_evaluation P h, map_one]
  ⟨j, h, (congrArg IsUnit o).mpr isUnit_one, fun i => ((congrArg (· * PairedCoreHypotheses.ev P (c.U j) (c.t j i)) o).trans (one_mul _)).symm⟩
def exists_map_of_aeval_eq_zero_iff {m : ℕ} (σ : Fin m ≃ ι) : ProjectiveCoordinateCover A m where
  U j := c.U (σ j)
  s j i := c.t (σ j) (σ i)
  cover := (σ.iSup_comp (g := c.U)).trans c.cover
  self _ := c.one _
  inf _ _ := c.inf _ _
  mul R _ _ P i j k h h' := c.mul R (toMul P).left (σ i) (σ j) (σ k) h h'
  inj R _ e P P' j h h' q := by
    have w : (fun i => PairedCoreHypotheses.ev (toMul P).left (c.U (σ j)) (c.t (σ j) i)) = fun i => PairedCoreHypotheses.ev (toMul P').left (c.U (σ j)) (c.t (σ j) i) := funext (σ.surjective.forall.2 q)
    exact SmoothCoordinateFrame.EtaleSolution.ext (c := c) (e := e) (P := toMul P) (Q := toMul P') (etale_solution_iff c h) ((congrArg (c.EtaleSolution (toMul P').left) w).mpr (etale_solution_iff c h'))
variable [AddCommGroup G] {x : G → ι → Q} (θ : TranslatedThresholdFamily A ≃+ G) (co : ∀ P : TranslatedThresholdFamily A, c.EtaleSolution P.derivation_compatibility_of_realizations (x (θ P)))
include co
theorem exists_bounded_integral_realization {m : ℕ} (σ : Fin m ≃ ι) (y : TranslatedThresholdFamily A → Fin m → Q) (hy : SeparatingLiftFamily (exists_map_of_aeval_eq_zero_iff c σ) y) (P : TranslatedThresholdFamily A) : HomogeneousEliminationData (y P) (x (θ P) ∘ σ) := by
  obtain ⟨j, m, e⟩ := hy P
  have ch := SmoothCoordinateFrame.EtaleSolution.exists_chart_for_parameter_fiber (c := c) (co P) (σ j)
  have u := ch.1.1 m
  exact ⟨(x (θ P) (σ j))⁻¹, inv_ne_zero u.ne_zero, e.trans (funext fun i => (eq_inv_mul_iff_mul_eq₀ u.ne_zero).2 (ch.2 u (σ i)).symm)⟩
theorem exists_intermediate_field_with_indep_generators (a : G) (h : LocalAutomorphismCompatibility K (x a)) : ∃ P, θ (up A P) = a := by
  obtain ⟨y, h_loc_19286, r, tendsto_inv_pow_at_top_zero, e⟩ := h
  have h := co (θ.symm a)
  rw [θ.apply_symm_apply] at h
  have h' := (SmoothCoordinateFrame.EtaleSolution.smul (c := c) (y := y) h).2 ⟨(Units.mk0 r tendsto_inv_pow_at_top_zero)⁻¹, eq_inv_smul_iff.2 e.symm⟩
  obtain ⟨P, -, w⟩ := SmoothCoordinateFrame.EtaleSolution.ten_variable_degree_induction (c := c) (RingHom.id K) (algebraMap K Q) (P := (θ.symm a).hom) (x := fun i => ⟨y i, h_loc_19286 i⟩) h'
  exact ⟨ofMul P, θ.eq_symm_apply.1 (PairedCoreHypotheses.WittCoordinateLift.ext w)⟩
theorem den [Fintype ι] (S : Set (cartier_image_condition A)) (hS : ∀ b, b ∈ is_algebraic_of_mem_adjoin_1 x (θ '' (up A '' S))) (O : A.toOver.left.Opens) (n : Nonempty O) : ∃ P ∈ S, point_lies_in_open P O := by
  obtain ⟨z, matrix_entry_mem_valuation_ring⟩ := n
  obtain ⟨j, coordinate_mul_j_mem_adjoin⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge trivial : z ∈ ⨆ j, c.U j)
  obtain ⟨s, le, bounded_complexity_polynomial_locus⟩ := (c.vanishing_of_homogeneous_saturation j).exists_basicOpen_le (V := O) ⟨z, matrix_entry_mem_valuation_ring⟩ coordinate_mul_j_mem_adjoin
  obtain ⟨_, ⟨P₀, rfl⟩, sub⟩ := homogeneous_mem_span_of_degree_gt (algebraMap K Q) A.toOver Set.univ _ isClosed_univ (A.toOver.left.basicOpen s).2 ⟨z, trivial, bounded_complexity_polynomial_locus⟩
  obtain ⟨p, hp⟩ := c.gen j s
  obtain ⟨e, q, hq⟩ := gram_form_eq_quadratic_of_sum (MvPolynomial.map (algebraMap K Q) p) j
  have key : ∀ P : TranslatedThresholdFamily A, q ⬝ᵥ compare_compatible_matrix_images e (x (θ P)) ≠ 0 ↔ ⊤ ≤ P.derivation_compatibility_of_realizations ⁻¹ᵁ A.toOver.left.basicOpen s := fun P => by
    have ch := SmoothCoordinateFrame.EtaleSolution.exists_chart_for_parameter_fiber (c := c) (co P) j
    have w : ⊤ ≤ P.derivation_compatibility_of_realizations ⁻¹ᵁ c.U j → (q ⬝ᵥ compare_compatible_matrix_images e (x (θ P)) ≠ 0 ↔ ⊤ ≤ P.derivation_compatibility_of_realizations ⁻¹ᵁ A.toOver.left.basicOpen s) := fun m =>
      ((hq _).2 _ (ch.1.1 m).ne_zero (ch.2 (ch.1.1 m))).trans ((Eq.congr_left ((MvPolynomial.eval_map _ _ p).trans (hp Q _ P.hom m).symm)).not.trans
        (isUnit_iff_ne_zero.symm.trans (SchemeGeometry_5.is_unit_at_iff_valuation_eq_one m s).symm))
    exact ⟨fun n => (w (ch.1.2 ((hq _).1 n).isUnit)).1 n, fun n => (w (SeparatingLiftFamily.mono P.derivation_compatibility_of_realizations (A.toOver.left.basicOpen_le s) n)).2 n⟩
  by_contra h
  refine (key (ofMul P₀)).2 (fun y _ => (sub ⟨y, rfl⟩).2) (hS _ e q ?_)
  rintro _ ⟨_, ⟨P, m, rfl⟩, rfl⟩
  by_contra n
  exact h ⟨P, m, (SeparatingLiftFamily.germ_submodule_of_spanning P O).1 (SeparatingLiftFamily.mono (up A P).derivation_compatibility_of_realizations le ((key _).1 n))⟩
end CanonicalHeights_1.P.RelationTerm

open CanonicalHeights_1.P.RelationTerm in
theorem CanonicalHeights_1.P.exists_complex_lattice_realization : CanonicalHeights_1.arithmetic_chart_condition := by
  intro k _ ι G _ _ x L eventually_one_le_weighted_norm_sq iL inj vanishing_of_monomial_relations minimal_relation_of_independent_eval ex
  obtain ⟨_, cont_diff_at_smul_fderiv_apply⟩ := arithmeticAction_1 (L := L) eventually_one_le_weighted_norm_sq.ne eventually_one_le_weighted_norm_sq.add (int_106.compatible_group_actions k) (fun g m p w => m _ (iL p w)) inj fun g m a => ex (.ofRingEquiv (f := g) fun z => m z z.2) a
  obtain ⟨⟨X, g, p, i⟩, c, θ, -, co, -⟩ := is_dependent_over_set.EquivariantProjectiveCoordinates.equivariant_addition_criterion (k := k) (x := x) ⟨⟨0⟩, eventually_one_le_weighted_norm_sq.ne, fun a b r e => inj a b ⟨r, fun z => eventually_one_le_weighted_norm_sq.ne a (by rw [e, z, zero_smul]), e⟩, cont_diff_at_smul_fderiv_apply,
    fun y n h => (vanishing_of_monomial_relations y n h).imp fun a u => u.imp fun _ v => v.2, minimal_relation_of_independent_eval⟩ (exists_bihomogeneous_coordinates (L := L) eventually_one_le_weighted_norm_sq.ne eventually_one_le_weighted_norm_sq.add)
  let A : w_arith.AbelianHeights_1.AbelianVariety_1 k := ⟨X, g, p, i⟩
  exact ⟨A, exists_map_of_aeval_eq_zero_iff (A := A) c (Fintype.equivFin ι).symm, θ, (Fintype.equivFin ι).symm, exists_bounded_integral_realization (A := A) c θ co _, exists_intermediate_field_with_indep_generators (A := A) c θ co, den (A := A) c θ co⟩
