import P.SeparatingFormFamily_M23661
import P.FactorialMemPrimeOfLogNormBound_M81257
import P.ExistsRescaledParameterBounds_M27290
import P.CurvePointVanishingOfFiberHypotheses_M07487

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomials_9.PolynomialCharts
open Matrix finite_scale_index Sym_100.B Sym_100.MatrixDifferential B.rational_matrix_point_condition MvPolynomial
open finite_scale_index.RationalBoxApproximation (algebraic_adjoin_of_dimension_gap matrix_action_mem_of_maps_le matrix_mul_action_eq_comp_apply inverse_action_action)
variable {D : IsHypersurfacePresentation} {Γ N : Subgroup (matrix_transformation_group D.n)} {M R k w r r' : ℕ} {θ : Fin r → DifferentialGeneratingSystem D.L D.y₀ → ℂ} {Θ : Fin r' → DifferentialGeneratingSystem D.L D.y₀ → ℂ} {ζ : ℂ}
  (lv : F.CanonicalHeights_1) (fr : RationalBoxApproximation.weighted_irreducibility_automorphism_condition) (exists_valuation_comparison_family : RationalBoxApproximation.dehomogenization_coeff_spec_1) (exists_bezout_on_zero_locus : B.finite_encoding_bound) {Q : Type} [Fintype Q] {o : Q → matrix_transformation_group D.n} (def_101 : ∀ q, o q ∈ D.norm_kronecker_eq_mul M)
  (ist_100 : ∀ μ ∈ D.norm_kronecker_eq_mul M, (∃ q, o q * μ ∈ Γ) ∧ ∃ π : Q ≃ Q, ∀ q, o (π q) * μ * (o q)⁻¹ ∈ Γ)
include lv fr exists_valuation_comparison_family exists_bezout_on_zero_locus def_101 ist_100 in
theorem exists_intermediate_field_with_indep_generators (m : ProjectiveImageCriterion D.L D.y₀ θ M R ζ) (a : is_arithmetic_subgroup D.L D.y₀ (D.norm_kronecker_eq_mul M)) (h : ∀ i, IsForm_1 D.L D.y₀ (D.norm_kronecker_eq_mul M) k (θ i))
    (ch : ∀ j f, IsForm_1 D.L D.y₀ (D.norm_kronecker_eq_mul M) (k * j) f → ∀ x ∈ con_100 D.L D.y₀ θ D.X, ∃ (e : ℕ) (P T : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ T.IsHomogeneous e ∧ eval x T ≠ 0 ∧ ∀ J B, IntegralDifferentialBasis D.L D.y₀ J B → f B * eval (θ · B) T = eval (θ · B) P)
    (h' : ∀ i, IsForm_1 D.L D.y₀ Γ (k * w) (Θ i)) (ne : ∀ J B, IntegralDifferentialBasis D.L D.y₀ J B → (Θ · B) ≠ 0) :
    ∃ S : Set ℂ, S.Finite ∧ ζ ∈ S ∧ ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ S, σ z = z) → ∀ J ∈ D.X, ∃ J' ∈ D.X,
      (σ ∘ ·) '' con_100 D.L D.y₀ θ {J} = con_100 D.L D.y₀ θ {J'} ∧ (σ ∘ ·) '' con_100 D.L D.y₀ Θ {J} = con_100 D.L D.y₀ Θ {J'} := by
  obtain ⟨g, hg⟩ : ∃ g : (Fin r' → Fin (Fintype.card Q + 1)) → DifferentialGeneratingSystem D.L D.y₀ → ℂ, ∀ x B, g x B = ∏ q, ∑ i, ((x i).1 : ℂ) * Θ i (aeval_preserves_congruence (o q) B) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, ∑ _ : Q, k * w = k * j := ⟨_, (Finset.mul_sum _ _ _).symm⟩
  have fg : ∀ x, IsForm_1 D.L D.y₀ (D.norm_kronecker_eq_mul M) (k * j) (g x) := fun x => by
    have := is_form_prod (Γ := ⊥) Finset.univ (k := fun _ => k * w) (f := fun q => ∑ i, ((x i).1 : ℂ) • (Θ i ∘ aeval_preserves_congruence (o q))) fun q =>
      (automorphic_subspace ⊥ (k * w)).sum_mem fun i _ => (automorphic_subspace ⊥ _).smul_mem _ (is_form_comp_of_conjugate_mem (algebraic_adjoin_of_dimension_gap lv (def_101 q)) (h' i) fun β u => by
        rw [Subgroup.mem_bot.1 u, mul_one, mul_inv_cancel]; exact one_mem _)
    rw [hj, show (∏ q, ∑ i, ((x i).1 : ℂ) • (Θ i ∘ aeval_preserves_congruence (o q))) = g x from funext fun B => by simp [hg]] at this
    refine ⟨this.1, this.2, fun μ u J B v => ?_, this.4⟩
    obtain ⟨π, p⟩ := (ist_100 μ u).2
    show g x (aeval_preserves_congruence μ B) = g x B
    rw [hg, hg, ← π.prod_comp]
    refine Finset.prod_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (Eq.trans (congrArg (Θ i) ?_)
      ((h' i).inv _ (p q) _ _ (exists_transformed_coordinate_family (algebraic_adjoin_of_dimension_gap lv (def_101 q)) v)))
    show aeval_preserves_congruence _ (aeval_preserves_congruence μ B) = aeval_preserves_congruence _ (aeval_preserves_congruence (o q) B)
    rw [← paired_matrix_action_mul, ← paired_matrix_action_mul, inv_mul_cancel_right]
  choose s s1 s2 using fun x => fin lv exists_valuation_comparison_family exists_bezout_on_zero_locus a (fun (c : {c : ℕ × MvPolynomial (Fin r) ℂ × MvPolynomial (Fin r) ℂ //
    c.2.1.IsHomogeneous (c.1 + j) ∧ c.2.2.IsHomogeneous c.1 ∧ ∀ J B, IntegralDifferentialBasis D.L D.y₀ J B → g x B * eval (θ · B) c.2.2 = eval (θ · B) c.2.1})
      B => eval (θ · B) c.1.2.2) fun c => ⟨_, is_form_eval_homogeneous h c.2.2.1⟩
  refine ⟨insert ζ (⋃ x, ⋃ c ∈ s x, c.1.2.1.coeff '' c.1.2.1.support ∪ c.1.2.2.coeff '' c.1.2.2.support), (Set.finite_iUnion fun x =>
    (s1 x).biUnion fun c _ => ((Finset.finite_toSet _).image _).union ((Finset.finite_toSet _).image _)).insert ζ, .inl rfl, fun σ t J u => ?_⟩
  obtain ⟨B, b, b'⟩ := tor fr u
  have evr_100 : (θ · B) ∈ con_100 D.L D.y₀ θ D.X := ⟨J, u, B, b, 1, one_ne_zero, funext fun _ => (one_mul _).symm⟩
  obtain ⟨𝓔, 𝓧, -, e⟩ := m.eqn
  have ae := aeval_option_map_1 σ (t ζ (.inl rfl)) (θ · B)
  obtain ⟨J₁, u₁, B₁, b₁, c, c0, e₁⟩ : σ ∘ (θ · B) ∈ con_100 D.L D.y₀ θ D.X := e.ge ⟨fun P p => (ae P).trans
    ((congrArg σ ((e.le evr_100).1 P p)).trans (map_zero σ)), (e.le evr_100).2.imp fun P p => ⟨p.1, (ae P).trans_ne ((map_ne_zero σ).2 p.2)⟩⟩
  replace e₁ : ∀ i, σ (θ i B) = c * θ i B₁ := congrFun e₁
  obtain ⟨q₀, p₀⟩ := (ist_100 1 (one_mem _)).1
  rw [mul_one] at p₀
  obtain ⟨q, c', c1, c2⟩ := factorial_mem_prime_of_log_norm_bound (u := fun q i => σ (Θ i (aeval_preserves_congruence (o q) B))) (v := fun q i => Θ i (aeval_preserves_congruence (o q) B₁)) (pow_ne_zero j c0)
    (fun q => ne _ _ (exists_transformed_coordinate_family (algebraic_adjoin_of_dimension_gap lv (def_101 q)) b₁)) (fun x => by
      obtain ⟨d, y, z⟩ : ∃ d ∈ s x, eval (θ · B) d.1.2.2 ≠ 0 := by_contra fun n =>
        let ⟨e, P, T, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := ch j _ (fg x) _ evr_100
        projection_eq_of_bracket_eq_zero (s2 x J u (fun d y => b' _ _ _ (is_form_eval_homogeneous h d.2.2.1) (by_contra fun z => n ⟨d, y, z⟩)) ⟨(e, P, T), p1, p2, transpose_mul_form_eq_form_mul⟩ B b)
      have shifted_commutator_sandwich_eq_zero := homogeneous_eval_under_automorphism σ d.2.1 (fun μ v => t _ (.inr (Set.mem_iUnion.2 ⟨x, Set.mem_biUnion y (.inl ⟨μ, v, rfl⟩)⟩))) e₁
      have mul_106 := homogeneous_eval_under_automorphism σ d.2.2.1 (fun μ v => t _ (.inr (Set.mem_iUnion.2 ⟨x, Set.mem_biUnion y (.inr ⟨μ, v, rfl⟩)⟩))) e₁
      rw [← d.2.2.2 J B b, ← d.2.2.2 J₁ B₁ b₁, map_mul] at shifted_commutator_sandwich_eq_zero
      have : σ (g x B) = c ^ j * g x B₁ := mul_right_cancel₀ ((map_ne_zero σ).2 z) (by rw [shifted_commutator_sandwich_eq_zero, mul_106]; ring)
      simpa only [hg, map_prod, map_sum, map_mul, map_natCast] using this) q₀
  have b₂ := exists_transformed_coordinate_family (algebraic_adjoin_of_dimension_gap lv (def_101 q)) b₁
  exact ⟨_, b₂.1, exists_common_indicator_set fr h σ b b₂ c0 fun i => (e₁ i).trans (congrArg (c * ·) ((h i).inv _ (def_101 q) _ _ b₁).symm),
    exists_common_indicator_set fr h' σ b b₂ c1 fun i => (congrArg σ ((h' i).inv _ p₀ _ _ b)).symm.trans (c2 i)⟩
include lv exists_valuation_comparison_family exists_bezout_on_zero_locus def_101 in
theorem exists_finite_form_family (a : is_arithmetic_subgroup D.L D.y₀ Γ) (a' : is_arithmetic_subgroup D.L D.y₀ N) (l : N ≤ Γ) (n : ∀ γ ∈ D.norm_kronecker_eq_mul M, ∀ β ∈ N, γ * β * γ⁻¹ ∈ Γ) :
    ∃ S : Set {p : ℕ × (DifferentialGeneratingSystem D.L D.y₀ → ℂ) // IsForm_1 D.L D.y₀ Γ p.1 p.2}, S.Finite ∧ ∀ q, ∀ J ∈ D.X, (∀ p ∈ S, ∀ B, IntegralDifferentialBasis D.L D.y₀ J B →
      p.1.2 (aeval_preserves_congruence (o q) B) ^ (k + 1) = p.1.2 B ^ (k + 1)) → ∃ γ ∈ Γ, arithmeticAction_1 (o q) J = arithmeticAction_1 γ J := by
  choose s s1 s2 using fun q => fin lv exists_valuation_comparison_family exists_bezout_on_zero_locus a' (fun p : {p : ℕ × (DifferentialGeneratingSystem D.L D.y₀ → ℂ) // IsForm_1 D.L D.y₀ Γ p.1 p.2} =>
    (p.1.2 ∘ aeval_preserves_congruence (o q)) ^ (k + 1) - p.1.2 ^ (k + 1)) fun p => ⟨_, (automorphic_subspace N _).sub_mem (is_form_pow (is_form_comp_of_conjugate_mem (algebraic_adjoin_of_dimension_gap lv (def_101 q)) p.2 (n _ (def_101 q))) _)
      (is_form_pow (valuation_eval_le_one l p.2) _)⟩
  refine ⟨_, Set.finite_iUnion s1, fun q J u h => ?_⟩
  obtain ⟨T, t, e⟩ := ((exists_bezout_on_zero_locus D Γ a).2.1 J u).1
  refine e.ge ⟨matrix_action_mem_of_maps_le lv (def_101 q) u, fun f v => (vanishing_iff_vanishing_on_translate lv (RationalBoxApproximation.mem_unit_bound_of_transformation lv (algebraic_adjoin_of_dimension_gap lv (def_101 q)))).1 fun B b => ?_⟩
  obtain ⟨j, x⟩ := t f v
  have : f (aeval_preserves_congruence (o q) B) ^ (k + 1) - f B ^ (k + 1) = 0 :=
    s2 q J u (fun p y B b => sub_eq_zero.2 (h p (Set.mem_iUnion.2 ⟨q, y⟩) B b)) ⟨(j, f), x⟩ B b
  simpa [(e.le ⟨1, one_mem _, (RationalBoxApproximation.one_matrix_action J).symm⟩).2 f v B b] using this
include lv fr exists_valuation_comparison_family exists_bezout_on_zero_locus
theorem exists_bounded_irreducible_cover_1 (reindex_sigma_of_admissible : RationalBoxApproximation.paired_indices_of_signed_level_realization) (M0 : 0 < M) (m : ProjectiveImageCriterion D.L D.y₀ θ M R ζ) (a : is_arithmetic_subgroup D.L D.y₀ Γ) {V} (cl : Closed_1 D.L D.y₀ Γ V) :
    ∃ (s r' : ℕ) (Θ : Fin r' → DifferentialGeneratingSystem D.L D.y₀ → ℂ) (δ d : ℕ) (K : IntermediateField ℚ ℂ),
      complex_intermediate_field_bound d K ∧ ζ ∈ K ∧ SeparatingFormFamily D.L D.y₀ θ (Γ ⊓ D.norm_kronecker_eq_mul M) Θ K s ∧ height_region_condition D.L D.y₀ Θ K δ V := by
  obtain ⟨T, t, rfl⟩ := cl
  obtain ⟨g1, Λ, le, f1, -, nm⟩ := (reindex_sigma_of_admissible D).2 Γ a
  have f2 := (reindex_sigma_of_admissible D).1 M M0
  have map_ring_bifiltration_exp_mul_exp : ((Λ ⊓ D.norm_kronecker_eq_mul M).subgroupOf (D.norm_kronecker_eq_mul 1)).FiniteIndex := by
    have := f1.2
    have := f2.2
    exact inferInstanceAs (Λ.subgroupOf (D.norm_kronecker_eq_mul 1) ⊓ (D.norm_kronecker_eq_mul M).subgroupOf (D.norm_kronecker_eq_mul 1)).FiniteIndex
  have analytic_at_of_local_condition := inf_le_inf_right (D.norm_kronecker_eq_mul M) le
  have a0 := auxiliary_quartic_bounds lv analytic_at_of_local_condition (inf_le_right.trans f2.1) map_ring_bifiltration_exp_mul_exp
  obtain ⟨T₀, t1, t2⟩ := a0.2
  obtain ⟨Q, _, o, -, def_101, ist_100⟩ := exists_theta_addition_numerator (Λ := D.norm_kronecker_eq_mul M) (T := t1.toFinset) fun γ u => (t2 γ (algebraic_adjoin_of_dimension_gap lv u)).imp fun _ v => ⟨t1.mem_toFinset.2 v.1, v.2⟩
  obtain ⟨k, com_109, -, h, ch⟩ := m.form
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero com_109.ne'
  replace h : ∀ i, IsForm_1 D.L D.y₀ (D.norm_kronecker_eq_mul M) (k + 1) (θ i) := h
  obtain ⟨S, s1, s2⟩ := exists_finite_form_family (k := k) lv exists_valuation_comparison_family exists_bezout_on_zero_locus def_101 a0 (auxiliary_quartic_bounds lv le_rfl (inf_le_right.trans f2.1) map_ring_bifiltration_exp_mul_exp) analytic_at_of_local_condition fun γ u β v =>
    ⟨le (nm γ (f2.1 u) β v.1), (D.norm_kronecker_eq_mul M).mul_mem ((D.norm_kronecker_eq_mul M).mul_mem u v.2) ((D.norm_kronecker_eq_mul M).inv_mem u)⟩
  obtain ⟨S', mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := fin lv exists_valuation_comparison_family exists_bezout_on_zero_locus a (fun f : T => f.1) fun f => t f f.2
  choose w hw using fun f : T => t f f.2
  have := s1.fintype
  have := mul_vec_eq_zero_of_det_ne_zero.fintype
  obtain ⟨φ, c, p0, p1, p2, projection_eq_of_bracket_eq_zero⟩ : ∃ (φ : Fin r ⊕ S ⊕ S' → DifferentialGeneratingSystem D.L D.y₀ → ℂ) (c : _ → ℕ), (∀ a, IsForm_1 D.L D.y₀ (Γ ⊓ D.norm_kronecker_eq_mul M) ((k + 1) * c a) (φ a)) ∧
      (∀ i, φ (.inl i) = θ i ∧ c (.inl i) = 1) ∧ (∀ p B, φ (.inr (.inl p)) B = p.1.1.2 B ^ (k + 1)) ∧
        ∀ f B, φ (.inr (.inr f)) B = f.1.1 B ^ (k + 1) :=
    ⟨Sum.elim θ (Sum.elim (fun p => p.1.1.2 ^ (k + 1)) fun f => f.1.1 ^ (k + 1)), Sum.elim 1 (Sum.elim (fun p => p.1.1.1) fun f => w f.1),
      fun a => by
        rw [mul_comm]
        rcases a with i | p | f
        exacts [(congrArg (IsForm_1 _ _ _ · (θ i)) (one_mul _)).mpr (valuation_eval_le_one inf_le_right (h i)), is_form_pow p.1.2 _, is_form_pow (valuation_eval_le_one inf_le_left (hw f.1)) _],
      fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, ∀ a, c a ≤ W := ⟨_, fun a => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)⟩
  have e := Fintype.equivFin ((Fin r ⊕ S ⊕ S') × Fin r)
  obtain ⟨Θ, h', bracket_quadratic_form_le⟩ : ∃ Θ : Fin _ → DifferentialGeneratingSystem D.L D.y₀ → ℂ, (∀ i, IsForm_1 D.L D.y₀ (Γ ⊓ D.norm_kronecker_eq_mul M) ((k + 1) * W) (Θ i)) ∧
      ∀ a j B, Θ (e (a, j)) B = φ a B * θ j B ^ (W - c a) :=
    ⟨fun i => φ (e.symm i).1 * θ (e.symm i).2 ^ (W - c (e.symm i).1), fun i => by
      have := is_form_mul (p0 (e.symm i).1) (is_form_pow (valuation_eval_le_one inf_le_right (h (e.symm i).2)) (W - c (e.symm i).1))
      rwa [← mul_add, Nat.add_sub_cancel' (hW _)] at this, fun a j B => by simp⟩
  have nz : ∀ J B, IntegralDifferentialBasis D.L D.y₀ J B → ∃ j, θ j B ≠ 0 := fun J B b => by_contra fun z =>
    m.ne ⟨J, b.1, B, b, 1, one_ne_zero, funext fun j => ((one_mul _).trans (by_contra fun y => z ⟨j, y⟩)).symm⟩
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := exists_intermediate_field_with_indep_generators lv fr exists_valuation_comparison_family exists_bezout_on_zero_locus def_101 ist_100 m (auxiliary_quartic_bounds lv le_rfl f2.1 f2.2) h ch h' fun J B b z => (nz J B b).elim fun j y =>
    mul_ne_zero ((congrFun (p1 j).1 B).trans_ne y) (pow_ne_zero _ y) ((bracket_quadratic_form_le (.inl j) j B).symm.trans (congrFun z _))
  obtain ⟨d, K, shifted_commutator_sandwich_eq_zero, mul_106⟩ := IntegralExtensionTheory.IntegralExtension_4.exists_bounded_field_containing_finset map_zeta_ratio_inv_action.toFinset
  refine ⟨_, _, Θ, 1, d, K, shifted_commutator_sandwich_eq_zero, mul_106 ζ (map_zeta_ratio_inv_action.mem_toFinset.2 determinant_product_equations_of_fintype), ⟨⟨_, le_rfl, h'⟩, fun J u J' u' v => ?_, fun σ x =>
    unit_equation_ratio_height_le σ fun z y => x z (mul_106 z (map_zeta_ratio_inv_action.mem_toFinset.2 y))⟩, Set.range fun p : S' × Fin r => X (e (.inr (.inr p.1), p.2)),
      Set.forall_mem_range.2 fun p => ⟨by simp, fun μ => by rw [MvPolynomial.X, coeff_monomial]; split_ifs; exacts [one_mem K, zero_mem K]⟩,
        Set.ext fun J => and_congr_right fun u => ⟨fun x => Set.forall_mem_range.2 fun p => ?_, fun x f y => determinant_product_equations_of_pos J u (fun f y B b => ?_) ⟨f, y⟩⟩⟩
  · have pa : ∀ B B', IntegralDifferentialBasis D.L D.y₀ J B → IntegralDifferentialBasis D.L D.y₀ J' B' → ∃ s : ℂ, s ≠ 0 ∧
        ∀ a j, φ a B' * θ j B' ^ (W - c a) = s * (φ a B * θ j B ^ (W - c a)) := fun B B' b b' =>
      ((fderiv_scalar_mul_at_one fr h' b).1 (v.ge ((fderiv_scalar_mul_at_one fr h' b').2 ⟨1, one_ne_zero, rfl⟩))).imp fun s x => ⟨x.1, fun a j => by
        simpa only [bracket_quadratic_form_le, one_mul] using congrFun x.2 (e (a, j))⟩
    obtain ⟨B, b, -⟩ := tor fr u
    obtain ⟨B', b', -⟩ := tor fr u'
    obtain ⟨s, s0, x⟩ := pa B B' b b'
    obtain ⟨j, y⟩ := nz J' B' b'
    replace x : ∀ i, θ i B' = s * θ j B ^ (W - 1) / θ j B' ^ (W - 1) * θ i B := fun i => by
      have := x (.inl i) j
      rw [(p1 i).1, (p1 i).2] at this
      rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ y), this]; ring
    obtain ⟨γ, g, rfl⟩ := m.sep J u J' u' ((exists_common_indicator_set fr h (.refl ℂ) b' b (left_ne_zero_of_mul ((x j).symm.trans_ne y)) x).symm.trans
      (Set.image_id _))
    replace g : γ ∈ D.norm_kronecker_eq_mul M := g
    obtain ⟨q, i⟩ := (ist_100 _ (inv_mem g)).1
    obtain ⟨β, i', z⟩ := s2 q J u fun p y B b => by
      have b' := exists_transformed_coordinate_family (algebraic_adjoin_of_dimension_gap lv g) b
      obtain ⟨s, -, x⟩ := pa B (aeval_preserves_congruence γ B) b b'
      obtain ⟨j, y'⟩ := nz J B b
      have exists_uniform_adjoint_residual_bound : θ j (aeval_preserves_congruence γ B) = θ j B := (h j).inv γ g _ _ b
      have x1 := x (.inl j) j
      have deformed_anticommutator := x (.inr (.inl ⟨p, y⟩)) j
      rw [(p1 j).1, exists_uniform_adjoint_residual_bound, right_eq_mul₀ (mul_ne_zero y' (pow_ne_zero _ y'))] at x1
      rw [x1, exists_uniform_adjoint_residual_bound, one_mul, mul_left_inj' (pow_ne_zero _ y'), p2, p2] at deformed_anticommutator
      refine Eq.trans ?_ deformed_anticommutator
      rw [← inv_mul_cancel_right (o q) γ, paired_matrix_action_mul]
      exact congrArg (· ^ (k + 1)) (p.2.inv _ i _ _ b')
    exact ⟨_, mul_mem (inv_mem i) i', by rw [matrix_mul_action_eq_comp_apply, ← z, ← matrix_mul_action_eq_comp_apply, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]⟩
  · rintro _ ⟨_, rfl, B, b, s, -, rfl⟩
    rw [eval_X, bracket_quadratic_form_le, projection_eq_of_bracket_eq_zero, x _ p.1.1.2 B b, zero_pow k.succ_ne_zero, zero_mul, mul_zero]
  · obtain ⟨j, y'⟩ := nz J B b
    simpa [bracket_quadratic_form_le, projection_eq_of_bracket_eq_zero, y'] using x _ ⟨(⟨f, y⟩, j), rfl⟩ _ ⟨J, rfl, B, b, 1, one_ne_zero, rfl⟩
theorem exists_member_of_binary_open_cover (reindex_sigma_of_admissible : RationalBoxApproximation.paired_indices_of_signed_level_realization) : field_coordinate_relations := fun n L J₀ _ _ h₀ _ M0 _ _ _ _ _ m _ a _ cl =>
  exists_bounded_irreducible_cover_1 (D := ⟨n, L, J₀, h₀⟩) lv fr exists_valuation_comparison_family exists_bezout_on_zero_locus reindex_sigma_of_admissible M0 m a cl
end PolynomialMethods.ArithmeticPolynomials_9.PolynomialCharts
