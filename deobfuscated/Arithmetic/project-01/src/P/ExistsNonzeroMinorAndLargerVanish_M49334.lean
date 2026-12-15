import P.BihomogeneousAtlasHypotheses_M32477

noncomputable section
open MvPolynomial
namespace ProjectiveVarieties_1.K.polynomial_differentiation_condition_1
variable {N n d : ℕ} {A B J K : Type} [CommRing A] [CommRing B] [Field K]

theorem exists_congruent_lift_of_small_coordinates (ψ : A →+* B) (G : J → is_polynomial_map N A) : gen (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G) = (gen G).map (map ψ) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]; rfl

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem lattice_span_map_le [Algebra A K] [IsFractionRing A K] (I : Ideal (is_polynomial_map N A)) : exists_nsmul_mem_lattice_span (I.map (map (algebraMap A K))) ≤ (exists_nsmul_mem_lattice_span I).map (map (algebraMap A K)) := by
  intro f h
  obtain ⟨⟨g, a⟩, e⟩ := IsLocalization.surj ((nonZeroDivisors A).map (C (σ := Fin N))) f
  choose r hr using h
  choose b evr_100 blm_100 using fun l => (IsLocalization.algebraMap_mem_map_algebraMap_iff ((nonZeroDivisors A).map (C (σ := Fin N))) (is_polynomial_map N K) I (X l ^ r l * g)).1 (by
    rw [map_mul, ← e, ← mul_assoc]
    exact Ideal.mul_mem_right _ _ (by simpa using hr l))
  refine (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units (is_polynomial_map N K) a)).1 (e ▸ (IsLocalization.algebraMap_mem_map_algebraMap_iff
    ((nonZeroDivisors A).map (C (σ := Fin N))) (is_polynomial_map N K) _ g).2 ⟨∏ l, b l, prod_mem fun l _ => evr_100 l, fun l => ⟨r l, ?_⟩⟩)
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ l), mul_left_comm, mul_assoc]
  exact I.mul_mem_left _ (blm_100 l)

variable [Fintype J] (exists_subst_hom_preserving_constant : analytic_polynomial_condition_14) (gb : polynomial_system_jacobian_and_base_change) {G : J → is_polynomial_map N A} (cont_diff_at_smul_fderiv_apply : ShafarevichVarieties_2.FiberwisePrimePresentation n (exists_nsmul_mem_lattice_span (gen G)))
include exists_subst_hom_preserving_constant cont_diff_at_smul_fderiv_apply
theorem analytic_growth_of_local_bounds (ψ : A →+* B) : ∃ γ, ExponentialIntegrabilityBounds n 0 0 0 (gen (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G)) γ :=
  ⟨_, exists_congruent_lift_of_small_coordinates ψ G ▸ ((exists_subst_hom_preserving_constant N A _).2.2.2.2.2.2 B ψ).2.2.1 n 0 0 0 (fun _ _ => 1) (((exists_subst_hom_preserving_constant N A _).2.2.2.2.2.1 _ _ _ _ _).1 ⟨fun _ _ => by simpa using isHomogeneous_one (Fin N) A,
    fun k _ φ x a b => let ⟨w, q⟩ := cont_diff_at_smul_fderiv_apply.smooth k φ x a b; ⟨w, 1, q.1, q.2, one_ne_zero, by simp⟩⟩)⟩

theorem linear_dependence_of_minpoly_degree_bound (ψ : A →+* K) (e : exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G)) = (exists_nsmul_mem_lattice_span (gen G)).map (map ψ)) : (exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G))).IsPrime ∧ ∀ l, X l ∉ exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G)) := by
  obtain ⟨P, p, q, r⟩ := cont_diff_at_smul_fderiv_apply.integral K ψ
  rw [← e] at q
  obtain rfl : P = _ := (Ideal.ext q : P = exists_nsmul_mem_lattice_span _).trans (exists_subst_hom_preserving_constant N K _).2.1
  exact ⟨p, fun l m => X_ne_zero l (r _ m (isHomogeneous_X K l))⟩

include gb
theorem exi_111 (ψ : A →+* B) (k : Type) [Field k] (φ : B →+* k) (x) (o : power_series_evaluation_condition (gen (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G)) φ x) : (∃ (ι : Fin (N - (n + 1)) → J) (κ : _),
    eval₂ φ x (row_100 (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G) ι κ) ≠ 0) ∧ ∀ (ι : Fin (N - (n + 1) + 1) → J) (κ : _), eval₂ φ x (row_100 (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G) ι κ) = 0 :=
  let ⟨_, c⟩ := analytic_growth_of_local_bounds exists_subst_hom_preserving_constant cont_diff_at_smul_fderiv_apply ψ
  let ⟨w, _, q⟩ := c.2 k φ x o.1 o.2
  ((((gb N B J _).1 k φ x).2 o).2 n w ⟨q.1, q.2.1⟩).2

theorem pro_100 [CharZero K] (ge : projective_polynomial_condition) (ψ : A →+* K) (e : exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G)) = (exists_nsmul_mem_lattice_span (gen G)).map (map ψ)) (h : ∀ j, (G j).IsHomogeneous d) :
    polynomial_family_bounds n d 0 0 (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G) := by
  refine ⟨fun j => (h j).map _, ge N _ K J _ (fun L _ φ x o => (exi_111 exists_subst_hom_preserving_constant gb cont_diff_at_smul_fderiv_apply ψ L φ x o).1) fun ι κ l => ?_, 0, analytic_growth_of_local_bounds exists_subst_hom_preserving_constant cont_diff_at_smul_fderiv_apply ψ⟩
  obtain ⟨p, r⟩ := linear_dependence_of_minpoly_degree_bound exists_subst_hom_preserving_constant cont_diff_at_smul_fderiv_apply ψ e
  obtain ⟨j, z⟩ := (exists_subst_hom_preserving_constant N K _).2.2.2.2.1 _ (fun L _ φ x o => (exi_111 exists_subst_hom_preserving_constant gb cont_diff_at_smul_fderiv_apply ψ L φ x o).2 ι κ) l
  exact (p.mem_or_mem (p.mem_of_pow_mem j ((exists_subst_hom_preserving_constant N K _).1 z))).resolve_left (r l) l

omit exists_subst_hom_preserving_constant gb cont_diff_at_smul_fderiv_apply in
theorem exists_finite_bihomogeneous_relations [IsNoetherianRing A] {I : Ideal (is_polynomial_map N A)} (h : ∀ f, f ∈ I ↔ IsSaturated_1 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) :
    ∃ s : Finset (is_polynomial_map N A), (∀ j : s, j.1.IsHomogeneous d) ∧ exists_nsmul_mem_lattice_span (gen (Subtype.val : s → _)) = I := by
  obtain ⟨s, u, v⟩ := (Submodule.fg_span_iff_fg_span_finset_subset {g | g ∈ I ∧ g.IsHomogeneous d}).1 (IsNoetherian.noetherian (Ideal.span _))
  refine ⟨s, fun j => (u j.2).2, ?_⟩
  rw [gen, Subtype.range_coe_subtype, Finset.setOf_mem, ← show Ideal.span _ = Ideal.span (s : Set (is_polynomial_map N A)) from v]
  exact Ideal.ext fun f => (h f).symm

end ProjectiveVarieties_1.K.polynomial_differentiation_condition_1
