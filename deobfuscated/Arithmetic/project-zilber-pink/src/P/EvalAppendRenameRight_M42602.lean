import P.ExistsUniformAdjointResidualBound_M90048
import P.AlgebraicAdjoinOfDimensionGap_M05710
import P.ExistsColumnChoiceForDetProduct_M84839
import P.ExistsUniformValuationBoundOfIsAlgebra_M37443
import P.FgAdjoinAndIsTranscendenceBasis_M67993

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AnalyticCoordinates.PolynomialMatrixEvaluation_2
open Matrix MvPolynomial finite_scale_index adjoint_mem_and_neg_eigenvalue Filter
open analytic_on_complex_ball (sum_100)

section
variable {κ : Type} {r r' : ℕ}
theorem eventually_degree_and_coeff_bounded (P : MvPolynomial κ ℤ) : ∀ᶠ b : ℕ in atTop, PolynomialExpressionBound b P := by
  filter_upwards [eventually_ge_atTop P.totalDegree, (eventually_all_finset P.support).2 fun m _ => nz |P.coeff m|] with b l h
  refine ⟨l, fun m => by_cases (h m) fun k => ?_⟩
  rw [notMem_support_iff.1 k, abs_zero]
  exact b.cast_nonneg
theorem eventually_polynomial_of_coeff_mem_range {s : ℕ} {ζ : V s} {Q : MvPolynomial κ ℂ} (h : ∀ m ∈ Q.support, Q.coeff m ∈ Set.range ζ) : ∀ᶠ b in atTop, complex_polynomial_condition_2 ζ b Q := by
  obtain ⟨P, e⟩ : Q ∈ (aeval (Sum.elim (fun i => C (ζ i)) X) : MvPolynomial (Fin s ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ ℂ).range := by
    rw [Q.as_sum]
    refine sum_mem fun m k => ?_
    obtain ⟨i, e⟩ := h m k
    rw [monomial_eq, ← e, Finsupp.prod]
    exact mul_mem ((AlgHom.mem_range _).2 ⟨X (.inl i), aeval_X _ _⟩)
      (Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ ((AlgHom.mem_range _).2 ⟨X (Sum.inr j), aeval_X _ _⟩) _)
  exact (eventually_degree_and_coeff_bounded P).mono fun b u => ⟨P, u, e.symm⟩
theorem eventually_polynomial_condition {𝒬 : Set (MvPolynomial κ ℂ)} (f : 𝒬.Finite) : ∃ Z : Set ℂ, Z.Finite ∧
    ∀ s (ζ : V s), Z ⊆ Set.range ζ → ∀ᶠ b in atTop, ∀ Q ∈ 𝒬, complex_polynomial_condition_2 ζ b Q :=
  ⟨⋃ Q ∈ 𝒬, (fun m => Q.coeff m) '' Q.support, f.biUnion fun Q _ => Q.support.finite_toSet.image _, fun _ _ h =>
    (eventually_all_finite f).2 fun _ k => eventually_polynomial_of_coeff_mem_range fun m u => h (Set.mem_biUnion k ⟨m, u, rfl⟩)⟩
def CutOutInWeight_1 (S : Set (V r)) : Prop :=
  ∀ p ∈ S, ∀ p', (∀ Q, (∀ x ∈ S, eval x Q = 0) → eval p' Q = 0) → (∀ i, p i ≠ 0 → p' i ≠ 0) → p' ∈ S
theorem exists_bounded_span_witness {S : Set (V r)} (h : CutOutInWeight_1 S) : ∃ Z : Set ℂ, Z.Finite ∧ ∀ s (ζ : V s), Z ⊆ Set.range ζ → ∀ᶠ b in atTop, stable_under_bounded_equations ζ b S := by
  obtain ⟨G, e⟩ := IsNoetherian.noetherian (⨅ x ∈ S, RingHom.ker (eval x) : Ideal (MvPolynomial (Fin r) ℂ))
  obtain ⟨Z, f, k⟩ := eventually_polynomial_condition (G.finite_toSet.union (Set.finite_range (X : Fin r → MvPolynomial (Fin r) ℂ)))
  have m : ∀ Q, Q ∈ Submodule.span (MvPolynomial (Fin r) ℂ) (G : Set (MvPolynomial (Fin r) ℂ)) ↔ ∀ x ∈ S, eval x Q = 0 := fun Q => by
    rw [e]
    simp only [Submodule.mem_iInf, RingHom.mem_ker]
  refine ⟨Z, f, fun s ζ u => (k s ζ u).mono fun b v p w p' q => h p w p' (fun Q z => ?_) fun i n z => n ?_⟩
  · exact (Submodule.span_le (p := RingHom.ker (eval p'))).2
      (fun g t => (q g (v g (.inl t))).1 ((m g).1 (Submodule.subset_span t) p w)) ((m Q).2 z)
  · simpa [z] using q _ (v _ (.inr ⟨i, rfl⟩))
theorem power_series_lift_of_generators [Fintype κ] {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  obtain ⟨ι, _, c, a, e⟩ := fib_100.PolynomialDifferential_1.exists_extension_matrix_data h
  rw [e, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring
theorem eval_append_rename_right (v : V r) (v' : V r') (Q : MvPolynomial (Fin r') ℂ) : eval (Fin.append v v') (rename (Fin.natAdd r) Q) = eval v' Q := by
  rw [eval_rename]
  exact congrArg (eval · Q) (funext (Fin.append_right v v'))
theorem mat_100 {A : Type} {Y : Set A} {θ : A → V r} {θ' : A → V r'} {𝒯 h_arg_14064} {k j : ℕ} (m : SiegelGeometry.F.ProjectiveImageCriterion Y θ 𝒯) (m' : SiegelGeometry.F.ProjectiveImageCriterion Y θ' h_arg_14064)
    {P : Fin r → Fin r → MvPolynomial (Fin r') ℂ} (h : ∀ a c, (P a c).IsHomogeneous k)
    (h' : ∀ a c, ∀ y ∈ Y, θ y a ^ j * θ y c = eval (θ' y) (P a c)) : CutOutInWeight_1 {p | ∃ u u', joint_value_condition Y θ θ' (u, u') ∧ p = Fin.append u u'} := by
  rintro _ ⟨u, u', ⟨y, hy, s, s', s0, h_loc_22890, e⟩, rfl⟩ p' z n
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨v, v', rfl⟩ : ∃ v v', p' = Fin.append v v' := ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
  have padic_value_prime_zpow : ∀ i, θ y i ≠ 0 → v i ≠ 0 := fun i h => by simpa using n (Fin.castAdd _ i) (by simpa [s0] using h)
  have galois_valuation_estimate : ∀ i, θ' y i ≠ 0 → v' i ≠ 0 := fun i h => by simpa using n (Fin.natAdd _ i) (by simpa [h_loc_22890] using h)
  have ev : ∀ x ∈ Y, ∀ (w : V r) (t : ℂ) a c, eval (Fin.append w (t • θ' x)) (rename (Fin.natAdd r) (P a c)) =
      t ^ k * (θ x a ^ j * θ x c) := fun x hx w t a c => by rw [eval_append_rename_right, power_series_lift_of_generators (h a c), h' a c x hx]
  obtain ⟨y', hy', t, t0, rfl⟩ := m'.image v' (Function.ne_iff.2 ((Function.ne_iff.1 (m'.ne y hy)).imp galois_valuation_estimate))
    ((m'.exists_bounded_eliminant_of_invariant_family y hy).imp fun T h => ⟨h.1, Finset.prod_ne_zero_iff.2 fun i k => galois_valuation_estimate i (Finset.prod_ne_zero_iff.1 h.2 i k)⟩)
    fun l Q q w => (eval_append_rename_right v _ _).symm.trans (z _ (by
      rintro _ ⟨_, _, ⟨x, hx, a, a', -, -, e⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [eval_append_rename_right, power_series_lift_of_generators q, w x hx, mul_zero]))
  obtain ⟨a, ha : θ y' a ≠ 0⟩ := Function.ne_iff.1 (m.ne y' hy')
  have q : ∀ c, v c = v a / θ y' a * θ y' c := fun c => by
    have := z (X (Fin.castAdd r' c) * rename (Fin.natAdd r) (P a a) - X (Fin.castAdd r' a) * rename (Fin.natAdd r) (P a c)) (by
      rintro _ ⟨_, _, ⟨x, hx, b, b', -, -, e⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simp only [map_sub, map_mul, eval_X, Fin.append_left, ev x hx, Pi.smul_apply, smul_eq_mul]
      ring)
    simp only [map_sub, map_mul, eval_X, Fin.append_left, ev y' hy'] at this
    rw [div_mul_eq_mul_div, eq_div_iff ha]
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k t0) (pow_ne_zero j ha)) (by linear_combination this)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (m.ne y hy)
  exact ⟨v, _, ⟨y', hy', v a / θ y' a, t, fun n0 => padic_value_prime_zpow i hi ((q i).trans (by rw [n0, zero_mul])), t0, Prod.ext (funext q) rfl⟩, rfl⟩
end

theorem dyadic_degree_bounds {ε η B J g T φ E : ℝ} {k j : ℕ} (eventually_eq_of_equal_invariants : 0 < j) (ε0 : 0 < ε) (eta_pos : 0 < η) (complex_block_matrix : 0 ≤ J) (symmetric_shear_conjugation : 0 ≤ g) (h1 : ε * J ^ j ≤ φ)
    (h2 : φ ^ k ≤ B * T ^ j) (h3 : η ≤ g * J ^ 2) (decode_assignment : 1 ≤ E) (E2 : B ^ 2 / ((ε ^ k) ^ 2 * η ^ (k * j)) ≤ E) :
    1 ≤ E * (T ^ 2 * g ^ k) := by
  have n0 : 0 ≤ T ^ 2 * g ^ k := by positivity
  rcases le_total 1 (T ^ 2 * g ^ k) with l | l
  · exact one_le_mul_of_one_le_of_one_le decode_assignment l
  refine le_trans ?_ (mul_le_mul_of_nonneg_right E2 n0)
  rw [div_mul_eq_mul_div, one_le_div (by positivity)]
  calc _ ≤ (ε ^ k) ^ 2 * (g * J ^ 2) ^ (k * j) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ eta_pos.le h3 _) (sq_nonneg _)
    _ = ((ε * J ^ j) ^ k) ^ 2 * g ^ (k * j) := by ring
    _ ≤ (B * T ^ j) ^ 2 * g ^ (k * j) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      ((pow_le_pow_left₀ (by positivity) h1 k).trans h2) 2) (by positivity)
    _ = B ^ 2 * (T ^ 2 * g ^ k) ^ j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_of_le_one n0 l eventually_eq_of_equal_invariants.ne') (sq_nonneg _)
variable {D : IsHypersurfacePresentation} {M k r : ℕ} {θ : complex_coordinate_condition D.n ℝ → V r}
theorem tripotent_decomposition_congr_1 {a a' f} (h : D.OrthogonalTripotentDecomposition M a f) (e : a = a') : D.OrthogonalTripotentDecomposition M a' f := e ▸ h
theorem weight_zero_form_constant (w : RationalBoxApproximation.DifferentialHeightData D M θ k) (i) : D.OrthogonalTripotentDecomposition M k (θ · i) :=
  tripotent_decomposition_congr_1 ((w.2 1 _).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => (eval_X _).symm⟩) (mul_one k)
theorem factorial_cardinality_bound (reindex_sigma_of_admissible : RationalBoxApproximation.paired_indices_of_signed_level_realization) (M0 : 0 < M) : ∀ᶠ b in atTop, ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∃ t, Adj_101 b t ∧ t⁻¹ * γ ∈ D.norm_kronecker_eq_mul M := by
  have := ((reindex_sigma_of_admissible D).1 M M0).2
  filter_upwards [eventually_all.2 fun q : D.norm_kronecker_eq_mul 1 ⧸ (D.norm_kronecker_eq_mul M).subgroupOf (D.norm_kronecker_eq_mul 1) => eventually_all.2 fun i => eventually_all.2 fun j =>
    (nz |q.out.1.1 i j|).and (nz |q.out.1⁻¹.1 i j|)] with b h γ m
  exact ⟨_, h _, Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq'
    (QuotientGroup.mk ⟨γ, ((reindex_sigma_of_admissible D).1 3 three_pos).1 m⟩ : D.norm_kronecker_eq_mul 1 ⧸ (D.norm_kronecker_eq_mul M).subgroupOf (D.norm_kronecker_eq_mul 1))))⟩
variable (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (h_loc_2298 : analytic_on_complex_ball.analytic_matrix_hypothesis)
include cn h_loc_2298
theorem eventually_one_le_weighted_norm_sq (w : RationalBoxApproximation.DifferentialHeightData D M θ k) (a : D.CompactDomainData) (h : ∃ j f, 0 < j ∧ D.OrthogonalTripotentDecomposition M j f ∧ analytic_on_complex_ball.wit_100 a j f) :
    ∀ᶠ E : ℝ in atTop, ∀ y ∈ a.set, 1 ≤ E * (‖θ y‖ ^ 2 * sum_100 D y ^ k) := by
  obtain ⟨j, f, eventually_eq_of_equal_invariants, exists_valuation_comparison_family, ε, ε0, lo⟩ := h
  obtain ⟨P, p, e⟩ := (w.2 j _).1 (tripotent_decomposition_congr_1 (analytic_on_complex_ball.Y.orthogonal_decomposition_pow h_loc_2298 exists_valuation_comparison_family k) (mul_comm j k))
  obtain ⟨B, -, hB⟩ := fib_100.PolynomialDifferential_1.exists_uniform_lattice_bound_1 p
  obtain ⟨R, hR⟩ := a.exists_finite_valuation_cover_2.1.isBounded.exists_norm_le
  obtain ⟨η, eta_pos, -, hη⟩ := Z.Moc_103.exists_uniform_positive_pairing_bound cn D R
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (B ^ 2 / ((ε ^ k) ^ 2 * η ^ (k * j)))] with E decode_assignment E2
  rintro y ⟨t, t0, x, hx, tr⟩
  have im : ∀ j, 0 ≤ (Complex.I * t j).im := fun j => by simpa using t0 j
  exact dyadic_degree_bounds eventually_eq_of_equal_invariants ε0 eta_pos (norm_nonneg _) (norm_nonneg _) (lo x hx _ y im tr) (((norm_pow _ _).symm.trans (congrArg _ (e y tr.1))).trans_le (hB _))
    ((hη x (a.exists_finite_valuation_cover_2.2 hx) (hR x hx)).trans (analytic_on_complex_ball.Y.low L.zilber_pink_height_bound_holds_2 a cn im (a.exists_finite_valuation_cover_2.2 hx) tr)) decode_assignment E2
theorem ranked_value_space_of_polynomial_relations (bp : analytic_on_complex_ball.linear_relations_analytic_matrix_condition) (pow_100 : finite_scale_index.valuation_reduction_principle) (w : RationalBoxApproximation.DifferentialHeightData D 3 θ k) : ∃ E : ℝ, ∀ y ∈ D.X, 1 ≤ E * ‖θ y‖ := by
  obtain ⟨c, PP, c0, red⟩ := pow_100 D
  obtain ⟨_, _, g, -⟩ := (cn D).2.2.2.2
  choose 𝒞 fin local_orbit_comparison lo using fun P => bp D 3 P c ⊤ D.y₀ three_pos c0 ⟨analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients, fun _ _ _ _ => trivial, fun _ _ => L.mem_derivation_residue_set_top⟩
  obtain ⟨E, decode_assignment, hE⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_all_finset PP).2 fun P _ =>
    (eventually_all_finite (fin P)).2 fun a m => eventually_one_le_weighted_norm_sq cn h_loc_2298 w a (lo P a m).2.2)).exists
  refine ⟨E, fun y m => ?_⟩
  obtain ⟨γ, p, P, q, u⟩ := red y m
  obtain ⟨a, v, v'⟩ := local_orbit_comparison P _ ⟨u.1, L.mem_derivation_residue_set_top⟩ u
  have e : ‖θ (arithmeticAction_1 γ y)‖ ^ 2 * sum_100 D (arithmeticAction_1 γ y) ^ k = ‖θ y‖ ^ 2 * sum_100 D y ^ k := by
    rw [show θ (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (analytic_on_complex_ball.local_parameter D γ) y ^ k • θ y from funext fun i => (weight_zero_form_constant w i).2 γ p y m, ← (analytic_on_complex_ball.P.valuation_subring_coordinate_criterion cn (Z.Moc_103.algebraic_adjoin_of_dimension_gap p) m).2.2,
      norm_smul, norm_pow]
    ring
  refine le_of_sq_le_sq ((one_pow 2).trans_le ((hE P q a v _ v').trans ?_)) (by positivity)
  rw [e, mul_pow]
  exact mul_le_mul (le_self_pow₀ decode_assignment two_ne_zero) (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (g y m).1.le (g y m).2.1))
    (mul_nonneg (sq_nonneg _) (pow_nonneg (g y m).1.le k)) (sq_nonneg _)

theorem polynomial_condition_of_valuation_data (bp : analytic_on_complex_ball.linear_relations_analytic_matrix_condition) (pow_100 : finite_scale_index.valuation_reduction_principle) (wr : holds_after_finite_extension.analytic_regularity_3) (reindex_sigma_of_admissible : RationalBoxApproximation.paired_indices_of_signed_level_realization) (scaled_det_eq_of_mem_span : H.signed_level_action_growth_bounds) (ge : global_valuation_condition_6) : polynomial_growth_condition_35 := fun D C M M0 d => by
  obtain ⟨K, g⟩ := ge D
  have def_100 := (C.base 3 three_pos dvd_rfl).1
  have bM := (C.base M M0 d).1
  have lv : D.norm_kronecker_eq_mul M ≤ D.norm_kronecker_eq_mul 3 := Subgroup.closure_mono fun _ u => ⟨u.1, fun i l => (Int.natCast_dvd_natCast.2 d).trans (u.2 i l)⟩
  obtain ⟨k, w⟩ := def_100.full
  obtain ⟨k', com_109, w'⟩ := bM.full
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero com_109.ne'
  choose Q hq eq using fun J : Fin (K.N + 1) → Fin (C.r 3) => (w.2 (k * (K.N + 1) + 1) _).1 (tripotent_decomposition_congr_1 (analytic_on_complex_ball.Y.orthogonal_decomposition_pow h_loc_2298
    (wr D K.toHomogeneousConePresentation 3 k (fun i x => C.θ 3 x (J i)) fun i => weight_zero_form_constant w (J i)) k) (by ring))
  choose P hp f670928 using fun a c => (w' k fun y => C.θ 3 y a ^ j * C.θ 3 y c).1 (tripotent_decomposition_congr_1 (M := M) (a := k * (j + 1)) (And.imp_right
    (fun h γ m => h γ (lv m))
      ((w.2 (j + 1) _).2 ⟨X a ^ j * X c, (isHomogeneous_X_pow a j).mul (isHomogeneous_X _ _), fun _ _ => by simp⟩)) (mul_comm _ _))
  obtain ⟨Z, f, z⟩ := eventually_polynomial_condition (Set.finite_range Q)
  obtain ⟨Z', f', z'⟩ := exists_bounded_span_witness (mat_100 def_100.model bM.model hp f670928)
  obtain ⟨s, ζ, -, e⟩ := (f.union f').fin_param
  obtain ⟨B, n, -, up⟩ := finite_scale_index.Z.Moc_103.period_matrix_norm_estimate def_100.integral_of_derivation_valuation_bounds
  obtain ⟨E, lo⟩ := ranked_value_space_of_polynomial_relations cn h_loc_2298 bp pow_100 w
  obtain ⟨c, hc⟩ := scaled_det_eq_of_mem_span D C
  refine ⟨K, s, ζ, Eventually.exists (f := atTop) ?_⟩
  filter_upwards [g, eventually_ge_atTop M, eventually_ge_atTop (C.r 3), eventually_ge_atTop (C.r M), eventually_ge_atTop k,
    z s ζ (Set.subset_union_left.trans e.ge), z' s ζ (Set.subset_union_right.trans e.ge), ev (n := D.n) B n, ev (n := D.n) E 0, galois_valuation_estimate c,
    factorial_cardinality_bound (D := D) reindex_sigma_of_admissible M0] with b g l1 exists_square_decomposition_of_quartic exi_119 exists_affine_fourth_power_repr z z' u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero co
  exact ⟨⟨g.1.cont_diff_at_smul_fderiv_apply.1, g.1.cont_diff_at_smul_fderiv_apply.2, ⟨M0, d, l1⟩, exists_square_decomposition_of_quartic, exi_119, g.2⟩, ⟨k, exists_affine_fourth_power_repr, w, 1, Q, by rw [norm_one, mul_one]; exact Nat.one_le_cast.2 (M0.trans_le l1),
    fun J => ⟨hq J, z _ ⟨J, rfl⟩, fun y m => (eq J y m).trans (one_mul _).symm⟩⟩, ⟨fun y m => ⟨(up y m).trans (u1 y), (lo y m).trans
      (mul_le_mul_of_nonneg_right (le_of_eq_of_le (by rw [pow_zero, mul_one]) (mem_subfield_of_algebraic_sequence y)) (norm_nonneg _))⟩, fun y m Y pol_105 h =>
        (hc y m Y pol_105 h).imp fun γ v => ⟨v.1, v.2.trans (mul_le_mul_of_nonneg_right triple_sub_one_mul_eq_zero (by positivity))⟩⟩, co, z'⟩

end PolynomialMethods.AnalyticCoordinates.PolynomialMatrixEvaluation_2
