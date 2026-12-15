import P.ArithmeticGrowthOfAuxiliaryBounds_M40018
import P.AlgebraicRelationOfCofiniteSpecializat_M36641

set_option autoImplicit false

noncomputable section

namespace ProjectiveVarieties_1.E.joint_observable_filtration
open MvPolynomial estimate_le_of_index_le estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions SmoothHypersurfaces_1.EffectiveForm_1 SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20

theorem total_degree_aeval_le_2 {J V : Type} [Fintype J] (G : J → MvPolynomial V ℂ) (f : MvPolynomial J ℂ) {N : ℕ}
    (h : ∀ j, (G j).totalDegree ≤ N) : (aeval G f).totalDegree ≤ f.totalDegree * N := by
  rw [aeval_def, eval₂_eq']
  refine totalDegree_finsetSum_le fun d m => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun j _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h j))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((Finsupp.sum_fintype d (fun _ e => e) fun _ => rfl).ge.trans (le_totalDegree m))

theorem total_degree_det_le {V : Type} {p N : ℕ} (M : Matrix (Fin p) (Fin p) (MvPolynomial V ℂ)) (h : ∀ i j, (M i j).totalDegree ≤ N) :
    M.det.totalDegree ≤ p * N := by
  rw [Matrix.det_apply']
  refine totalDegree_finsetSum_le fun s _ => (totalDegree_mul _ _).trans ?_
  rw [← map_intCast (C : ℂ →+* MvPolynomial V ℂ), totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ N fun i _ => h _ _).trans_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]

variable (K : NormalLevelSubgroup) {Γ Δ : BoundedCoefficientFamily} {σ : Δ.α → Γ.α} {V J J' : Γ.α → Type} [∀ a, period_endomorphism_algebra (V a)] [∀ a, period_endomorphism_algebra (J a)] [∀ a, period_endomorphism_algebra (J' a)]
  {f g : ∀ a, MvPolynomial (V a) ℂ} {G : ∀ a, J a → MvPolynomial (V a) ℂ} {G' : ∀ a, J' a → MvPolynomial (V a) ℂ}
  {N : Γ.α → ℕ}
include K

theorem coordinate_field_condition_of_eval (n : GeometricallyPrimeLinearPresentation Γ N) (d : ∀ a, (f a).totalDegree ≤ N a) (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ x : ∀ b, V (σ b) → ℂ, complex_coordinate_condition Δ x →
    IsTerm Δ fun b => eval (x b) (f (σ b))) : complex_coordinate_families_condition Γ f := ⟨⟨N, n, d⟩, h _ _ (stable_under_fiber_extension K Γ V) _ (torsion_valuation_of_unit_order K Γ V)⟩

theorem coordinate_field_sigma (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ j : ∀ b, J (σ b), IsHypersurfacePresentation Δ j → complex_coordinate_families_condition Δ fun b => G (σ b) (j b)) :
    complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible J) fun z => G z.1 z.2 := h _ _ (eq_of_pairing_eq_on_submodule K Γ J) _ (is_hypersurface_presentation_snd K Γ J)

theorem coordinate_field_of_hypersurface (m : DifferentialLieComparison Γ Δ σ) (h : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible J) fun z => G z.1 z.2) {j : ∀ b, J (σ b)} (hj : IsHypersurfacePresentation Δ j) :
    complex_coordinate_families_condition Δ fun b => G (σ b) (j b) := (coordinate_components_invariant_1 K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)

theorem exists_presentation_with_degree_bounds [∀ a, Fintype (J a)] (t : SelfAdjointLieProjection Γ J) (h : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible J) fun z => G z.1 z.2) :
    ∃ N, GeometricallyPrimeLinearPresentation Γ N ∧ ∀ a, ∑ j, (G a j).totalDegree ≤ N a ∧ ∀ j, (G a j).totalDegree ≤ N a := by
  obtain ⟨⟨N, n, d⟩, -⟩ := h
  have k : ∀ a, ∑ j, (G a j).totalDegree ≤ ∑ j, N ⟨a, j⟩ := fun a => Finset.sum_le_sum fun j _ => d ⟨a, j⟩
  exact ⟨fun a => ∑ j, N ⟨a, j⟩, (K.num.2.2.2.2 Γ J t).1 (fun a j => N ⟨a, j⟩) n, fun a => ⟨k a, fun j =>
    (Finset.single_le_sum (f := fun j => (G a j).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (k a)⟩⟩

theorem coordinate_field_condition_var {i : ∀ a, V a} (h : IsHypersurfacePresentation Γ i) : complex_coordinate_families_condition Γ fun a => X (i a) :=
  coordinate_field_condition_of_eval K (algebraic_relation_of_cofinite_specializations 1) (fun _ => (totalDegree_X _).le) fun _ _ m _ hx => is_term_congr (is_term_eval_section K hx (map_polynomial_coefficients_2 K m h)) fun _ => eval_X _

theorem centralizer_commute_image {t : Γ.α → ℂ} (h : IsTerm Γ t) : complex_coordinate_families_condition Γ fun a => (C (t a) : MvPolynomial (V a) ℂ) :=
  coordinate_field_condition_of_eval K (algebraic_relation_of_cofinite_specializations 0) (fun _ => (totalDegree_C _).le) fun _ _ m _ _ => is_term_congr (matrix_tuple_value K m h) fun _ => eval_C _

theorem canonical_height_comparison (h : complex_coordinate_families_condition Γ f) (h' : complex_coordinate_families_condition Γ g) : complex_coordinate_families_condition Γ fun a => f a + g a := by
  obtain ⟨⟨N, n, d⟩, t⟩ := h
  obtain ⟨⟨N', n', d'⟩, t'⟩ := h'
  exact ⟨⟨_, prime_linear_presentation_add K n n', fun a => (totalDegree_add _ _).trans (max_le ((d a).trans (Nat.le_add_right _ _))
    ((d' a).trans (Nat.le_add_left _ _)))⟩, is_term_congr (ad K t t') fun _ => map_add _ _ _⟩

theorem coordinate_condition_pow (h : complex_coordinate_families_condition Γ f) (k : GeometricallyPrimeLinearPresentation Γ N) : complex_coordinate_families_condition Γ fun a => f a ^ N a := by
  obtain ⟨⟨N', n, d⟩, t⟩ := h
  exact ⟨⟨_, prime_presentation_mul K k n, fun a => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (d a))⟩,
    is_term_congr (exists_uniform_valuation_bound_of_is_algebraic K t (mul_le_small_rpow K (stable_under_fiber_extension K Γ V) k)) fun _ => map_pow _ _ _⟩

variable [∀ a, Fintype (V a)] (v : SelfAdjointLieProjection Γ V)
include v

theorem complex_coordinate_condition_eval (m : DifferentialLieComparison Γ Δ σ) (h : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible J) fun z => G z.1 z.2) {x : ∀ b, V (σ b) → ℂ} (hx : complex_coordinate_condition Δ x) :
    complex_coordinate_condition Δ fun b j => eval (x b) (G (σ b) j) :=
  coordinate_condition_of_hypersurfaces K fun _ _ m' _ hj => flat_step_of_bounded_projectors K (self_adjoint_lie_projection_reindex K (exists_computable_bound K m m') v) (coordinate_field_of_hypersurface K (exists_computable_bound K m m') h hj) (coordinate_condition_comp K m' hx)

theorem coordinate_field_of_matrix (local_congruence_of_intertwining : laurent_arithmetic_geometry_condition) {p : Γ.α → ℕ} {M : ∀ a, Fin (p a) × Fin (p a) → MvPolynomial (V a) ℂ} (hp : GeometricallyPrimeLinearPresentation Γ p)
    (h : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible fun a => Fin (p a) × Fin (p a)) fun z => M z.1 z.2) : complex_coordinate_families_condition Γ fun a => (Matrix.of fun i j => M a (i, j)).det := by
  obtain ⟨N, n, d⟩ := exists_presentation_with_degree_bounds K (pri_110 K (analytic_relation_fraction K hp) (analytic_relation_fraction K hp)) h
  exact coordinate_field_condition_of_eval K (prime_presentation_mul K hp n) (fun a => total_degree_det_le _ fun i j => (d a).2 (i, j)) fun _ _ m _ hx =>
    is_term_congr (local_congruence_of_intertwining.2.2.2 _ _ _ (mul_le_small_rpow K m hp) (complex_coordinate_condition_eval K v m h hx)) fun _ => RingHom.map_det _ _

variable [∀ a, Fintype (J a)] (t : SelfAdjointLieProjection Γ J) (h : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible J) fun z => G z.1 z.2)
include t h

theorem coordinate_field_sum : complex_coordinate_families_condition Γ fun a => ∑ j, G a j := by
  obtain ⟨N, n, d⟩ := exists_presentation_with_degree_bounds K t h
  exact coordinate_field_condition_of_eval K n (fun a => totalDegree_finsetSum_le fun j _ => (d a).2 j) fun _ _ m _ hx =>
    is_term_congr (cont_diff_at_smul_fderiv_apply K (self_adjoint_lie_projection_reindex K m t) (complex_coordinate_condition_eval K v m h hx)) fun _ => map_sum _ _ _

theorem coordinate_condition_prod : complex_coordinate_families_condition Γ fun a => ∏ j, G a j := by
  obtain ⟨N, n, d⟩ := exists_presentation_with_degree_bounds K t h
  exact coordinate_field_condition_of_eval K n (fun a => (totalDegree_finsetProd _ _).trans (d a).1) fun _ _ m _ hx =>
    is_term_congr (thi_100 K (self_adjoint_lie_projection_reindex K m t) (complex_coordinate_condition_eval K v m h hx)) fun _ => map_prod _ _ _

theorem coordinate_condition_aeval {f : ∀ a, MvPolynomial (J a) ℂ} (hf : complex_coordinate_families_condition Γ f) : complex_coordinate_families_condition Γ fun a => aeval (G a) (f a) := by
  obtain ⟨N, n, d⟩ := exists_presentation_with_degree_bounds K t h
  obtain ⟨N', n', d'⟩ := hf.1
  exact coordinate_field_condition_of_eval K (prime_presentation_mul K n' n) (fun a => (total_degree_aeval_le_2 _ _ (d a).2).trans (Nat.mul_le_mul_right _ (d' a))) fun _ _ m _ hx =>
    is_term_congr (flat_step_of_bounded_projectors K (self_adjoint_lie_projection_reindex K m t) (coordinate_components_invariant_1 K m hf) (complex_coordinate_condition_eval K v m h hx)) fun _ => eval₂Hom_bind₁ _ _ _ _

theorem reindex_sum_condition (h' : complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible J') fun z => G' z.1 z.2) :
    complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible fun a => J a ⊕ J' a) fun z => Sum.elim (G z.1) (G' z.1) z.2 := by
  obtain ⟨N, ⟨r, pr, e⟩, d⟩ := h.1
  obtain ⟨N', ⟨r', integral_realization, e'⟩, d'⟩ := h'.1
  have q : Primrec fun c : ℕ => c.unpair.1.pair (c.unpair.2 / 2) := Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.nat_div.comp (Primrec.snd.comp Primrec.unpair) (.const 2))
  have up : ∀ a n c : ℕ, c / 2 = n → (a.pair c).unpair.1.pair ((a.pair c).unpair.2 / 2) = a.pair n := fun a n c e => by
    rw [Nat.unpair_pair, e]
  refine coordinate_field_condition_of_eval K (Γ := Γ.reindex_sigma_of_admissible fun a => J a ⊕ J' a) (V := fun z => V z.1) ⟨_, Primrec.nat_add.comp (pr.comp q) (integral_realization.comp q), fun _ => rfl⟩ ?_
    fun Δ σ m x hx => ?_
  · rintro ⟨a, j | j⟩
    · refine ((d ⟨a, j⟩).trans_eq ((e ⟨a, j⟩).trans (congrArg r ?_))).trans (Nat.le_add_right _ _)
      exact (up (Γ.enc a) (period_endomorphism_algebra.cd j) (2 * period_endomorphism_algebra.cd j) (by omega)).symm
    · refine ((d' ⟨a, j⟩).trans_eq ((e' ⟨a, j⟩).trans (congrArg r' ?_))).trans (Nat.le_add_left _ _)
      exact (up (Γ.enc a) (period_endomorphism_algebra.cd j) (2 * period_endomorphism_algebra.cd j + 1) (by omega)).symm
  · have m' := exists_computable_bound K (eq_of_pairing_eq_on_submodule K Γ fun a => J a ⊕ J' a) m
    refine is_term_congr (is_term_eval_section K (has_deriv_at_matrix_subst K (self_adjoint_lie_projection_reindex K m' t) (complex_coordinate_condition_eval K v m' h hx) (complex_coordinate_condition_eval K v m' h' hx)) (map_polynomial_coefficients_2 K m (is_hypersurface_presentation_snd K Γ fun a => J a ⊕ J' a))) fun b => ?_
    show eval (x b) (Sum.elim _ _ (σ b).2) = Sum.elim _ _ (σ b).2
    rcases (σ b).2 with j | j <;> rfl

theorem rational_box_approximation_of_common_zeros : RationalBoxApproximation Γ fun a => {x | x ≠ 0 ∧ ∀ j, eval x (G a j) = 0} :=
  ana_103 K (not_adjoint_spectral_of_saturation K (valuation_eq_complexity K (self_adjoint_lie_projection_reindex K (stable_under_fiber_extension K Γ V) v) (torsion_valuation_of_unit_order K Γ V) (y := fun _ _ => 0) (adjoint_relation_of_comparison K _)))
    (definable_forall_sigma K (self_adjoint_lie_projection_reindex K (stable_under_fiber_extension K Γ V) t) (eq K (complex_coordinate_condition_eval K v (stable_under_fiber_extension K Γ V) h (torsion_valuation_of_unit_order K Γ V)) (adjoint_relation_of_comparison K _)))

omit t [∀ a, Fintype (J a)] in
theorem coordinate_condition_jacobian (local_congruence_of_intertwining : laurent_arithmetic_geometry_condition) {c : Γ.α → ℕ} (hc : GeometricallyPrimeLinearPresentation Γ c) :
    complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible fun a => (Fin (c a) → J a) × (Fin (c a) → V a)) fun z =>
      (Matrix.of fun i j => pderiv (z.2.2 j) (G z.1 (z.2.1 i))).det :=
  coordinate_field_sigma K (G := fun a (u : (Fin (c a) → J a) × (Fin (c a) → V a)) => (Matrix.of fun i j => pderiv (u.2 j) (G a (u.1 i))).det)
    fun _ σ m u hu => coordinate_field_of_matrix K (self_adjoint_lie_projection_reindex K m v) local_congruence_of_intertwining (M := fun b w => pderiv ((u b).2 w.2) (G (σ b) ((u b).1 w.1))) (mul_le_small_rpow K m hc)
      (coordinate_field_sigma K (G := fun b (w : Fin (c (σ b)) × Fin (c (σ b))) => pderiv ((u b).2 w.2) (G (σ b) ((u b).1 w.1))) fun _ _ m' _ hw =>
        coordinate_field_condition_pderiv_1 K (self_adjoint_lie_projection_reindex K (exists_computable_bound K m m') v) (coordinate_field_of_hypersurface K (exists_computable_bound K m m') h (padic_differential_relation K (map_polynomial_coefficients_2 K m' (hypersurface_presentation_fst_snd K hu).1) (hypersurface_presentation_fst_snd K hw).1))
          (padic_differential_relation K (map_polynomial_coefficients_2 K m' (hypersurface_presentation_fst_snd K hu).2) (hypersurface_presentation_fst_snd K hw).2))

end ProjectiveVarieties_1.E.joint_observable_filtration
