import P.BlockDiagonalAdjoint_M76958
import P.TrdegOfIndependentCoordinatePolynomial_M99357
import P.ExistsGeometricBoundOfGenerators_M57893
import P.IsAlgebraicOfSubset_M72093
import P.ExistsRingMapsWithNilpotentImages_M58304

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.U.SubfieldPolynomials
open finite_scale_index MvPolynomial
open PolynomialMatrix_4 (CommonFormallyEtaleHypersurfaceChart Le ThetaLevelHypotheses)
open SiegelGeometry.F (exists_valuation_comparison_family complex_point_set exists_column_choice_for_det_product)
variable {Y Y' κ : Type} {j : ℕ}

section
variable {𝒳 V : Set Y} {θ : Y → κ → ℂ} {𝓕 : Set (Y → ℂ)}
theorem combine_coordinate_families (h : SiegelGeometry.F.Closed_1 𝒳 𝓕 V) : V ⊆ 𝒳 := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ a => a.1
theorem valuation_of_transcendence_basis {τ : Fin j → Y} (h : ∀ i, τ i ∈ V) (i : Fin j) {x : Y} (hx : x ∈ V) (l : Fin j) : Function.update τ i x l ∈ V := by
  rw [Function.update_apply]
  split_ifs
  exacts [hx, h l]
variable (θ)
def exists_uniform_valuation_bound_of_is_algebraic (τ : Fin j → Y) (c : Fin j → κ) : ℂ := ∏ i, θ (τ i) (c i)
def vanishes_on_lifts (V : Set Y) (P : MvPolynomial (Fin j → κ) ℂ) : Prop := ∃ τ : Fin j → Y, (∀ i, τ i ∈ V) ∧ eval (exists_uniform_valuation_bound_of_is_algebraic θ τ) P ≠ 0
theorem exists_homogeneous_block_restriction {P : MvPolynomial (Fin j → κ) ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (τ : Fin j → Y) (i : Fin j) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ ∀ x, eval (θ x) Q = eval (exists_uniform_valuation_bound_of_is_algebraic θ (Function.update τ i x)) P := by
  refine ⟨aeval (fun c => C (∏ l ∈ Finset.univ.erase i, θ (τ l) (c l)) * X (c i)) P, by
    simpa only [one_mul] using hP.aeval _ fun c => isHomogeneous_C_mul_X _ _, fun x => ?_⟩
  refine (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (eval · P) (funext fun c => ?_))
  change eval (θ x) _ = _
  rw [exists_uniform_valuation_bound_of_is_algebraic, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, map_mul, eval_C, eval_X]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])
variable {θ}
theorem lift_vanishing_reduction {Θ : MvPolynomial (Fin j → κ) ℂ} {k : ℕ} (hΘ : Θ.IsHomogeneous k) (nz : vanishes_on_lifts θ V Θ) {S : Set Y} (s : S ⊆ V)
    (z : ∀ τ : Fin j → Y, (∀ i, τ i ∈ S) → eval (exists_uniform_valuation_bound_of_is_algebraic θ τ) Θ = 0) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ (∃ y ∈ V, eval (θ y) Q ≠ 0) ∧ ∀ y ∈ S, eval (θ y) Q = 0 := by
  by_contra hn
  have key : ∀ t : Finset (Fin j), ∃ a : Fin j → Y, (∀ i, a i ∈ V) ∧ eval (exists_uniform_valuation_bound_of_is_algebraic θ a) Θ ≠ 0 ∧ ∀ i ∈ t, a i ∈ S := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact nz.imp fun a h => ⟨h.1, h.2, by simp⟩
    | insert i t _ ih =>
      obtain ⟨a, a1, a2, e⟩ := ih
      obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_homogeneous_block_restriction θ hΘ a i
      by_contra hc
      refine hn ⟨Q, bracket_quadratic_form_le, ⟨a i, a1 i, by rwa [definable_formula_exists_arrays, Function.update_eq_self]⟩, fun x hx => by_contra fun x0 =>
        hc ⟨_, valuation_of_transcendence_basis a1 i (s hx), definable_formula_exists_arrays x ▸ x0, fun l hl => ?_⟩⟩
      rw [Function.update_apply]
      split_ifs with h
      exacts [hx, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, -, a2, e⟩ := key Finset.univ
  exact a2 (z a fun i => e i (Finset.mem_univ i))
theorem exists_orbit_with_local_defect (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (no : SiegelGeometry.F.NoetherianHeightHypotheses 𝒳 𝓕) (is_subalgebra_orbit_image : Set Y → Prop) {W₀ : Set Y} (h : SiegelGeometry.F.matrix_domain_condition 𝒳 𝓕 W₀) (s : W₀ ⊆ V) :
    ∃ W, W₀ ⊆ W ∧ SiegelGeometry.F.domain_pair_condition 𝒳 𝓕 is_subalgebra_orbit_image V W ∧ SiegelGeometry.F.local_derivation_defect 𝒳 𝓕 is_subalgebra_orbit_image W ≤ SiegelGeometry.F.local_derivation_defect 𝒳 𝓕 is_subalgebra_orbit_image W₀ := by
  have norm_sq_mul_pow_le_sum_of_squares : BddAbove (SiegelGeometry.F.dim 𝒳 𝓕 '' {W | SiegelGeometry.F.matrix_domain_condition 𝒳 𝓕 W ∧ W₀ ⊆ W ∧ W ⊆ V ∧ SiegelGeometry.F.local_derivation_defect 𝒳 𝓕 is_subalgebra_orbit_image W ≤ SiegelGeometry.F.local_derivation_defect 𝒳 𝓕 is_subalgebra_orbit_image W₀}) :=
    ⟨SiegelGeometry.F.dim 𝒳 𝓕 V, by rintro _ ⟨W, u, rfl⟩; exact (n1 Y 𝒳 𝓕 no).2.2.2.1 _ _ u.2.2.1⟩
  obtain ⟨W, ⟨tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient⟩, e⟩ := Nat.sSup_mem (by exact ⟨_, W₀, ⟨h, subset_rfl, s, le_rfl⟩, rfl⟩) norm_sq_mul_pow_le_sum_of_squares
  refine ⟨W, twm_100, ⟨tez_100, analytic_tensor_entry, fun W' u v w => lt_of_le_of_lt invariant_period_coefficient (not_le.1 fun z => ?_)⟩, invariant_period_coefficient⟩
  exact absurd (((n1 Y 𝒳 𝓕 no).2.2.2.2 W tez_100).2 W' u v) (not_lt.2 ((le_csSup norm_sq_mul_pow_le_sum_of_squares ⟨W', ⟨u, twm_100.trans v.le, w, z⟩, rfl⟩).trans e.ge))
variable (hV : SiegelGeometry.F.matrix_domain_condition 𝒳 (exists_valuation_comparison_family θ) V)
include hV
theorem both {P Q : MvPolynomial κ ℂ} {k l : ℕ} (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous l) {a b : Y} (ha : a ∈ V) (hb : b ∈ V)
    (pa : eval (θ a) P ≠ 0) (rational_matrix_bound_of_similitude : eval (θ b) Q ≠ 0) : ∃ x ∈ V, eval (θ x) P ≠ 0 ∧ eval (θ x) Q ≠ 0 := by
  have cl : ∀ {P : MvPolynomial κ ℂ} {k : ℕ}, P.IsHomogeneous k → SiegelGeometry.F.Closed_1 𝒳 (exists_valuation_comparison_family θ) {τ ∈ 𝒳 | eval (θ τ) P = 0} := fun {P k} h =>
    ⟨{fun τ => eval (θ τ) P}, Set.singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  by_contra hn
  rcases hV.2.2 _ _ (cl hP) (cl hQ) (fun x hx => by
    by_cases e : eval (θ x) P = 0
    · exact Or.inl ⟨combine_coordinate_families hV.1 hx, e⟩
    · exact Or.inr ⟨combine_coordinate_families hV.1 hx, by_contra fun e' => hn ⟨x, hx, e, e'⟩⟩) with h | h
  exacts [pa (h ha).2, rational_matrix_bound_of_similitude (h hb).2]
theorem vanishes_on_lifts_mul {P Q : MvPolynomial (Fin j → κ) ℂ} {k l : ℕ} (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous l) (p : vanishes_on_lifts θ V P)
    (q : vanishes_on_lifts θ V Q) : vanishes_on_lifts θ V (P * Q) := by
  have key : ∀ s : Finset (Fin j), ∃ a b : Fin j → Y, (∀ i, a i ∈ V) ∧ (∀ i, b i ∈ V) ∧
      eval (exists_uniform_valuation_bound_of_is_algebraic θ a) P ≠ 0 ∧ eval (exists_uniform_valuation_bound_of_is_algebraic θ b) Q ≠ 0 ∧ ∀ i ∈ s, a i = b i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := p
      obtain ⟨b, evr_100, blm_100⟩ := q
      exact ⟨a, b, a1, evr_100, a2, blm_100, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, b, a1, evr_100, a2, blm_100, e⟩ := ih
      obtain ⟨P', p1, p2⟩ := exists_homogeneous_block_restriction θ hP a i
      obtain ⟨Q', bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_homogeneous_block_restriction θ hQ b i
      obtain ⟨x, hx, x1, deformed_anticommutator⟩ := both hV p1 bracket_quadratic_form_le (a1 i) (evr_100 i) (by rwa [p2, Function.update_eq_self]) (by rwa [definable_formula_exists_arrays, Function.update_eq_self])
      refine ⟨_, _, valuation_of_transcendence_basis a1 i hx, valuation_of_transcendence_basis evr_100 i hx, p2 x ▸ x1, definable_formula_exists_arrays x ▸ deformed_anticommutator, fun l hl => ?_⟩
      simp only [Function.update_apply]
      split_ifs with h
      exacts [rfl, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, b, a1, -, a2, blm_100, e⟩ := key Finset.univ
  obtain rfl : a = b := funext fun i => e i (Finset.mem_univ i)
  exact ⟨a, a1, by rw [map_mul]; exact mul_ne_zero a2 blm_100⟩
theorem exists_auxiliary_polynomial_1 (η : Y' → (Fin j → κ) → ℂ) (d : ℕ) (t : Finset (Set Y'))
    (h : ∀ W ∈ t, ∃ P, CommonFormallyEtaleHypersurfaceChart Set.univ d P ∧ vanishes_on_lifts θ V P ∧ ∀ T ∈ W, eval (η T) P = 0) : ∃ (Θ : MvPolynomial (Fin j → κ) ℂ) (k : ℕ),
      k ≤ t.card * d ∧ Θ.IsHomogeneous k ∧ vanishes_on_lifts θ V Θ ∧ ∀ W ∈ t, ∀ T ∈ W, eval (η T) Θ = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hV.2.1
    exact ⟨1, 0, Nat.zero_le _, isHomogeneous_one _ _, ⟨fun _ => x, fun _ => hx, by simp⟩, by simp⟩
  | insert W t hW ih =>
    obtain ⟨Θ, k, a1, a2, a3, le_one_sub_inv_mul⟩ := ih fun W' m => h W' (Finset.mem_insert_of_mem m)
    obtain ⟨P, ⟨⟨l, evr_100, blm_100⟩, -⟩, def_100, par_102⟩ := h W (Finset.mem_insert_self _ _)
    refine ⟨Θ * P, k + l, by rw [Finset.card_insert_of_notMem hW, add_mul, one_mul]; omega, a2.mul blm_100,
      vanishes_on_lifts_mul hV a2 blm_100 a3 def_100, fun W' m T hT => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.1 m with rfl | m
    · rw [par_102 T hT, mul_zero]
    · rw [le_one_sub_inv_mul W' m T hT, zero_mul]
end

theorem refinement_le_ack_four (k x : ℕ) : PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, PolynomialMatrix_4.refinement_succ_eq_mul, pow_add]
    have h1 : 2 ^ PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images k x = z at h1 ⊢
    omega
theorem le_expanded_bound_of_level_le {k R a : ℕ} (B : ContainsSpecialLinear_1 R) (h : Le k R a) (u : k ≤ R) : a ≤ A 1 R :=
  ((h B).trans (refinement_le_ack_four k R)).trans (((ack_mono_right 4 (((show R + k ≤ 2 * R + 3 by omega).trans (ack_two R).ge).trans
    (ack_mono_left R (show 2 ≤ 4 + 1 by norm_num)))).trans (ack_succ_succ 4 R).ge).trans (ack_succ_right_le_ack_succ_left (4 + 1) R))

structure GermExpressionBound (D : IsHypersurfacePresentation) (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) : Prop where
  mono : ∀ W W', W ⊆ W' → mollify_support_and_fderiv D θ W ≤ mollify_support_and_fderiv D θ W'
  al : ∀ U y, D.lie_subspace_compatible U y → SiegelGeometry.F.Closed_1 D.X (exists_valuation_comparison_family θ) (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U y)) ∧ mollify_support_and_fderiv D θ (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U y)) = D.dyadic_quadratic_valuation_bound U y
  sp : ∀ S, D.is_subalgebra_orbit_image S ↔ ∃ U y, D.SmallRangeSequence U y ∧ S = mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U y)
  le : ∀ p ∈ D.X, IsLeast {S | D.is_subalgebra_orbit_image S ∧ p ∈ S} (D.witt_lift_neighborhood p)
variable {D : IsHypersurfacePresentation} {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {p q : complex_coordinate_condition D.n ℝ} {W : Set (complex_coordinate_condition D.n ℝ)} {U : RootCorootAxioms D.n}
theorem theta_level_comparison (f : ThetaLevelHypotheses) (bs : absolute_value_hypothesis) (homogeneous_pullback_vanishing : bounded_relation_of_valuation_cover) (alg : finite_scale_index.alg_of_size_of_invariant_siegel_quot) (t0 : finite_scale_index.F.extension_polynomial_atlas_condition) [Fintype κ] {𝒯} (local_congruence_of_intertwining : SiegelGeometry.F.ProjectiveImageCriterion D.X θ 𝒯)
    (h : ∀ W, fib_100.SubspaceDivisorData D 3 W ↔ SiegelGeometry.F.Closed_1 D.X (exists_valuation_comparison_family θ) W) : GermExpressionBound D θ := by
  obtain ⟨r, θ', h_arg_14064, b⟩ := bs D 3 three_pos dvd_rfl
  have e : SiegelGeometry.F.Closed_1 D.X (exists_valuation_comparison_family θ) = SiegelGeometry.F.Closed_1 D.X (exists_valuation_comparison_family θ') := funext fun W =>
    propext ((h W).symm.trans (homogeneous_pullback_vanishing D 3 _ θ' h_arg_14064 three_pos dvd_rfl b W).symm)
  have d : ∀ W, SiegelGeometry.F.dim D.X (exists_valuation_comparison_family θ) W = SiegelGeometry.F.dim D.X (exists_valuation_comparison_family θ') W := fun W => by simp only [SiegelGeometry.F.dim, SiegelGeometry.F.exists_convex_interpolation_data, SiegelGeometry.F.matrix_domain_condition, e]
  obtain ⟨t1, t2⟩ := t0 D 3 _ θ' h_arg_14064 three_pos dvd_rfl b rfl
  exact ⟨(f.symplectic_shift _ _ _ (f.siegel_finiteness _ _ _ _ _ local_congruence_of_intertwining).1).2.2.2.1, fun U y n => let ⟨u, v⟩ := alg D 3 _ θ' h_arg_14064 three_pos dvd_rfl b U y n
    ⟨(congrFun e _).mpr u.1, (d _).trans v⟩, t1, fun p m => (t2 p m).1⟩
theorem top (h : p ∈ D.X) : D.SmallRangeSequence ⊤ p ∧ D.X ⊆ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses ⊤ p) :=
  ⟨⟨h, fun _ _ _ _ => trivial, L.mem_derivation_residue_set_top⟩, fun _ m => local_approximation_bound.subset_group_saturation _ _ ⟨m, L.mem_derivation_residue_set_top⟩⟩
variable (s : GermExpressionBound D θ)
include s
theorem GermExpressionBound.padic_differential_relation (h : p ∈ D.X) : mollify_support_and_fderiv D θ (D.witt_lift_neighborhood p) = D.sd p := (s.al _ p (L.lie_compatible_of_small_range (L.small_range_sequence_of_det h))).2
theorem GermExpressionBound.low (h : p ∈ W) (w : W ⊆ D.X) : (D.sd p : ℤ) - mollify_support_and_fderiv D θ W ≤ transfer_definable_iff_from_distinguished_model D θ W := by
  obtain ⟨S, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := Nat.sInf_mem (s := {n | ∃ S, D.is_subalgebra_orbit_image S ∧ W ⊆ S ∧ SiegelGeometry.F.dim D.X (exists_valuation_comparison_family θ) S = n})
    ⟨_, _, (s.sp _).2 ⟨_, _, (top (w h)).1, rfl⟩, w.trans (top (w h)).2, rfl⟩
  exact sub_le_sub_right (Nat.cast_le.2 (((s.padic_differential_relation (w h)).ge.trans (s.mono _ _ ((s.le p (w h)).2 ⟨s1, s2 h⟩))).trans mul_vec_eq_zero_of_det_ne_zero.le)) _
theorem GermExpressionBound.up (a : D.SmallRangeSequence U p) (w : W ⊆ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U p)) : transfer_definable_iff_from_distinguished_model D θ W ≤ D.dyadic_quadratic_valuation_bound U p - mollify_support_and_fderiv D θ W :=
  sub_le_sub_right (Nat.cast_le.2 (Nat.sInf_le (s := {n | ∃ S, D.is_subalgebra_orbit_image S ∧ W ⊆ S ∧ SiegelGeometry.F.dim D.X (exists_valuation_comparison_family θ) S = n})
    ⟨_, (s.sp _).2 ⟨_, _, a, rfl⟩, w, (s.al _ _ (L.lie_compatible_of_small_range a)).2⟩)) _
theorem GermExpressionBound.linearized_chart_bound (h : p ∈ D.X) (h' : q ∈ D.X) (o : p ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) {q}) : D.sd p ≤ D.sd q :=
  let ⟨γ, u, _, v, w⟩ := o
  ((s.padic_differential_relation h).ge.trans (s.mono _ _ ((s.le p h).2 ⟨(s.le q h').1.1, γ, u, q, local_approximation_bound.mem_analytic_sequence_of_transform h', w.trans (congrArg _ v)⟩))).trans (s.padic_differential_relation h').le
theorem GermExpressionBound.exists_bounded_conjugate_fields [Fintype κ] (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : SiegelGeometry.F.prime_level_subgroup_1) (c : SiegelGeometry.F.Closed_1 D.X (exists_valuation_comparison_family θ) W) : ∃ t : Set ℂ, t.Countable ∧ ∀ K : Subfield ℂ, t ⊆ K →
    ∀ S ∈ insert W {S | D.is_subalgebra_orbit_image S}, ∀ p ∈ S, exists_column_choice_for_det_product D.X θ K p ⊆ S := by
  have : Countable (RootCorootAxioms D.n) := Function.Surjective.countable (f := fun t : Finset (complex_coordinate_condition D.n ℚ) => Submodule.span ℚ (t : Set (complex_coordinate_condition D.n ℚ)))
    fun U => IsNoetherian.noetherian U
  choose! t ht using fun S (m : S ∈ insert W {S | D.is_subalgebra_orbit_image S}) => (((ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ κ D.X θ).1 S) (m.elim (fun e => e ▸ c) fun m =>
    let ⟨_, _, a, e⟩ := (s.sp S).1 m; e ▸ (s.al _ _ (L.lie_compatible_of_small_range a)).1)).1
  refine ⟨⋃ S ∈ insert W {S | D.is_subalgebra_orbit_image S}, ↑(t S), Set.Countable.biUnion (Set.Countable.insert _ (Set.Countable.mono (s₁ := {S | D.is_subalgebra_orbit_image S})
    (fun S m => m.imp fun _ e => e.2.2.symm) (Set.countable_range fun U => mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (exists_uniform_specialization_bounds D.L D.y₀ U)))) fun S _ => (t S).countable_toSet,
    fun K h S m p u x w => ?_⟩
  obtain ⟨T, t1, t2⟩ := ht S m
  refine t2.ge ⟨w.1, fun f v => w.2 f ?_ ((t2.le u).2 f v)⟩
  obtain ⟨k, P, a, b, e⟩ := t1 v
  exact ⟨k, P, a, fun n => Subfield.closure_le.2 ((Set.subset_biUnion_of_mem (u := fun S => (t S : Set ℂ)) m).trans h) (b n), e⟩
omit s

theorem theta_level_polynomial_estimate (f : ThetaLevelHypotheses) (bs : absolute_value_hypothesis) (homogeneous_pullback_vanishing : bounded_relation_of_valuation_cover) (alg : finite_scale_index.alg_of_size_of_invariant_siegel_quot) (t0 : finite_scale_index.F.extension_polynomial_atlas_condition) (polynomial_continuity_2 : finite_scale_index.F.polynomial_continuity_condition_17) (polynomial_matrix_data_5 : finite_scale_index.F.small_range_lie_subspace_laws) (theta_image_and_ideal_locus : combined_theta_image_and_orbit_condition) (up : SubobjectUltraproduct)
    (low : polynomial_identity_condition_5) (gen : product_locus_dimension_bound_1) : arithmetic_family_specialization_condition := fun D E j e C valuation_bound_polynomial_eval μ R V Z hR hM hj hV int_109 h_loc_20766 hermitian_coordinate_derivation ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction⟩ => by
  classical
  obtain ⟨⟨𝒯, local_congruence_of_intertwining⟩, dq, cl, permuted_coordinate_valuation_gap⟩ := theta_image_and_ideal_locus D E j e C valuation_bound_polynomial_eval
  have b := (C.base 3 three_pos dvd_rfl).1
  have h_loc_14320 := theta_level_comparison f bs homogeneous_pullback_vanishing alg t0 b.model fun W => (homogeneous_pullback_vanishing D 3 _ _ _ three_pos dvd_rfl b W).symm
  have affine_product_remainder_le := theta_level_comparison f bs homogeneous_pullback_vanishing alg t0 local_congruence_of_intertwining cl
  replace up := up D E j e C valuation_bound_polynomial_eval
  replace low := low D E j e C valuation_bound_polynomial_eval
  replace gen := gen D E j e C valuation_bound_polynomial_eval
  have e0 : ∀ p, exists_combined_theta_data e (C.θ 3) (block_diagonal_adjoint e p) = exists_uniform_valuation_bound_of_is_algebraic (C.θ 3) p := fun p => funext fun c => by simp only [exists_combined_theta_data, block_diagonal_adjoint, exists_uniform_valuation_bound_of_is_algebraic, Equiv.symm_apply_apply]
  have c0 : Fintype.card (Fin j → Fin (C.r 3)) ≤ R := by simpa using hM
  have variable_degree_and_coeff_sum_le := fun p => (valuation_bound_polynomial_eval.2.1 p).2
  beta_reduce at gen
  generalize exists_combined_theta_data e (C.θ 3) = η at *
  obtain ⟨t, t1, t2⟩ := affine_product_remainder_le.exists_bounded_conjugate_fields f.level_subgroup_1 int_109
  obtain ⟨K, K1, K2, prime_level_subgroup_1⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K ∧ t ⊆ K := by
    have : Countable (Subfield.closure t) := Cardinal.mk_le_aleph0_iff.1
      ((Subfield.cardinalMk_closure_le_max _).trans (max_le t1.le_aleph0 le_rfl))
    exact ⟨_, PolynomialMatrix_4.differential_coordinate_value.countable_algebraic_closure_1 (Subfield.closure t), PolynomialMatrix_4.differential_coordinate_value.is_alg_closed_relative_closure_1 _, fun x m =>
      IntermediateField.algebraMap_mem _ (⟨x, Subfield.subset_closure m⟩ : Subfield.closure t)⟩
  have legendre_parameter := fun p m => t2 K prime_level_subgroup_1 _ (Or.inr (affine_product_remainder_le.le p m).1.1) p (affine_product_remainder_le.le p m).1.2
  have sV := combine_coordinate_families hV.1
  obtain ⟨x, hx⟩ := hV.2.1
  have ex : ∃ k, ∃ U y, D.lie_subspace_compatible U y ∧ V ⊆ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U y) ∧ D.dyadic_quadratic_valuation_bound U y = k :=
    ⟨_, ⊤, x, L.lie_compatible_of_small_range (top (sV hx)).1, sV.trans (top (sV hx)).2, rfl⟩
  obtain ⟨U, y₀, n, hl, prime_bound_of_valuation_reduction⟩ := Nat.find_spec ex
  obtain ⟨p₀, g1, g2, -⟩ := gen (fun _ => V) K K1 K2 fun _ => hV
  have lo := low V p₀ _ hV (fun i => (g1 i).1) (fun U' y a b => Nat.find_min' ex ⟨U', y, a, b, rfl⟩)
    fun τ h => legendre_parameter _ (variable_degree_and_coeff_sum_le p₀ fun i => sV (g1 i).1) (g2 τ h)
  rw [← prime_bound_of_valuation_reduction] at lo
  obtain ⟨Θ, k, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := exists_auxiliary_polynomial_1 hV η ((R + 2) ^ differentiable_function_integral_estimate.A.transfer_of_algebraic_independent_images (Fintype.card (Fin j → Fin (C.r 3))))
    (def_101.toFinset.filter fun W => block_diagonal_adjoint e p₀ ∉ W) fun W m => by
    obtain ⟨m1, dot_product_singleton_words⟩ := Finset.mem_filter.1 m
    have ad_cube_apply_eq_ad_apply := def_101.mem_toFinset.1 m1
    obtain ⟨𝒢, c1, c2⟩ := differentiable_function_integral_estimate.A.global_bound_of_projective_image f local_congruence_of_intertwining ad_cube_apply_eq_ad_apply.1 (Nat.add_le_add_right c0 2) fun c =>
      let ⟨_, P, a, b, ⟨⟨k, u, v⟩, w⟩, z⟩ := matrix_criterion_of_valuation_reduction W ad_cube_apply_eq_ad_apply c
      ⟨P, b, ⟨⟨k, (u.trans (Nat.cast_le.1 a)).trans le_self_add, v⟩, w⟩, z⟩
    by_contra hc
    exact dot_product_singleton_words (c2.superset ⟨variable_degree_and_coeff_sum_le p₀ fun i => sV (g1 i).1, fun P hP => by_contra fun P0 =>
      hc ⟨P, c1 P hP, ⟨p₀, fun i => (g1 i).1, e0 p₀ ▸ P0⟩, fun T hT => (c2.subset hT).2 P hP⟩⟩)
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := lift_vanishing_reduction mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero (S := {y | ∃ W, (valuation_tuple_equivalent D (C.θ 3) W ∧ W ⊆ V ∧ transfer_definable_iff_from_distinguished_model D (C.θ 3) W < transfer_definable_iff_from_distinguished_model D (C.θ 3) V) ∧ y ∈ W})
    (fun _ ⟨_, a, b⟩ => a.2.1 b) fun τ hτ => by
    choose W hW hτ using hτ
    obtain ⟨p, h1, h2, h3⟩ := gen W K K1 K2 fun i => (hW i).1
    have coordinate_condition_comp := fun i => (hW i).2.1 (h1 i).1
    have bp := variable_degree_and_coeff_sum_le p fun i => sV (coordinate_condition_comp i)
    obtain ⟨W', twm_100, tez_100, analytic_tensor_entry⟩ := exists_orbit_with_local_defect f.symplectic_shift (f.siegel_finiteness _ _ _ _ _ local_congruence_of_intertwining).1 E.is_subalgebra_orbit_image ((f.binary_polynomial_1 _ _ _ _ _ local_congruence_of_intertwining).2 dq K K2 _ bp).1
      (t2 K prime_level_subgroup_1 Z (Or.inl rfl) _ (h_loc_20766 p coordinate_condition_comp))
    rw [← e0]
    refine u4 W' (Finset.mem_filter.2 ⟨def_101.mem_toFinset.2 tez_100, fun m => ?_⟩) _ (twm_100 (h2 τ hτ))
    choose γ tendsto_inv_pow_at_top_zero q r1 r2 using fun i => hl (coordinate_condition_comp i)
    have e1 := affine_product_remainder_le.linearized_chart_bound bp (variable_degree_and_coeff_sum_le q fun i => (r1 i).1) ((permuted_coordinate_valuation_gap q p).2 fun i => ⟨γ i, tendsto_inv_pow_at_top_zero i, _, rfl, r2 i⟩)
    have u := up U y₀ q n r1
    have s1 : ∑ i, (Module.finrank ℂ ↥(D.slice U (q i) ⊓ D.slice (D.subobject_of_weighted_submodule (q i)) (q i)) + (mollify_support_and_fderiv D (C.θ 3) V + 1)) ≤
        ∑ i, (mollify_support_and_fderiv D (C.θ 3) (W i) + D.dyadic_quadratic_valuation_bound U y₀) := Finset.sum_le_sum fun i _ => by
      obtain ⟨a1, a2⟩ := (polynomial_continuity_2 D U y₀ n).1 _ (r1 i)
      obtain ⟨a3, le_one_sub_inv_mul⟩ := (polynomial_matrix_data_5 D U (q i)).2 a1
      have a := h_loc_14320.up a3 (W := V) fun y m => let ⟨δ, u, z, v, w⟩ := hl m
        ⟨δ, u, z, ⟨v.1, local_approximation_bound.derivation_residue_set_mono_1 le_sup_left ((local_approximation_bound.chart_fiber_eq (r1 i).2).ge v).2⟩, w⟩
      have b := h_loc_14320.low (h1 i).1 ((hW i).2.1.trans sV)
      have c := (hW i).2.2
      have d := h_loc_14320.linearized_chart_bound (r1 i).1 (sV (coordinate_condition_comp i)) ⟨(γ i)⁻¹, inv_mem (tendsto_inv_pow_at_top_zero i), _, rfl, by rw [r2 i, ← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel, local_approximation_bound.one_matrix_action]⟩
      omega
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_add, mul_one] at s1
    have a := (affine_product_remainder_le.low m (combine_coordinate_families tez_100.1.1)).trans (analytic_tensor_entry.trans (affine_product_remainder_le.up (L.small_range_sequence_of_det bp) (legendre_parameter _ bp)))
    have b := hermitian_coordinate_derivation W' tez_100.2.1 tez_100.1
    rw [show E.dyadic_quadratic_valuation_bound (E.subobject_of_weighted_submodule (block_diagonal_adjoint e p)) (block_diagonal_adjoint e p) = E.sd (block_diagonal_adjoint e p) from rfl] at a
    omega
  refine ⟨Q, ⟨⟨k, u1.trans (le_expanded_bound_of_level_le (k := 8) hR (Le.mul (Le.measure_singleton_eq_zero ((Finset.card_filter_le _ _).trans ?_))
    (Le.pow (Le.add (Le.measure_singleton_eq_zero le_rfl) Le.exists_exponential_counting_parameters) (Le.mul (Le.pow Le.exists_exponential_counting_parameters (Le.mul (Le.add (Le.measure_singleton_eq_zero c0) Le.exists_exponential_counting_parameters) (Le.add (Le.measure_singleton_eq_zero c0) Le.exists_exponential_counting_parameters)))
      (Le.pow (Le.add (Le.measure_singleton_eq_zero c0) Le.exists_exponential_counting_parameters) Le.exists_exponential_counting_parameters)))) (le_trans (by norm_num) hR)), bracket_quadratic_form_le⟩, fun _ => trivial⟩, definable_formula_exists_arrays,
    fun W a b c y m => eva_104 y ⟨W, ⟨a, b, c⟩, m⟩⟩
  rwa [Nat.cast_le, Set.ncard_eq_toFinset_card _ def_101] at ist_100

end PolynomialMethods.U.SubfieldPolynomials
