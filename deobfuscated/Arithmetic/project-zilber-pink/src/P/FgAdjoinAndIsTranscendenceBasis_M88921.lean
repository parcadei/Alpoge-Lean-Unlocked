import P.EvalNeZeroIffEventually_M96293

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integer_exponent_data.B
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization MvPolynomial finite_scale_index.admissible_weight
open finite_scale_index.exists_large_orbit_image_subset (homogeneous_aeval_mul)
open finite_scale_index.dist_le_of_observable_family_close.T (inv_mem')
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses PadicComplexValuation ScaledLaurentMonomialData admissible_real_coordinates has_normalized_inverse_data GermExpressionBound arithmetic_function_family_of_intertwining)
variable {T : CompatibleLevelOperators} {D D' : IsHypersurfacePresentation} {o : ProjectiveRealization T D} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {C : D'.LevelIndexedCoordinateFamily} {m : T.PadicComplexRealization} {x x' : T.X}
  {γ : matrix_transformation_group D'.n} {d M N a j p w : ℕ} {A : Subgroup T.G} {κ : Type} {v : PadicComplexValuation p} {i : Fin (C.r 3)} {y y' : complex_coordinate_condition D'.n ℝ} {F : complex_coordinate_condition D'.n ℝ → ℂ}

theorem exists_homogeneous_polynomial_over_algebra {R : Type} (S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra R ℂ] [Algebra S ℂ] [IsScalarTower R S ℂ] [Finite κ]
    {P : MvPolynomial (Fin a → κ) R} (h : P.IsHomogeneous j) : ∃ Q : MvPolynomial κ S, Q.IsHomogeneous (a * j) ∧
      ∀ (θ : κ → ℂ) s ξ, (∀ I, ξ I = s * ∏ l, θ (I l)) → aeval ξ P = aeval θ Q * s ^ j :=
  ⟨_, h.aeval _ (prod_vars_is_homogeneous S), fun θ s ξ e => by
    rw [show ξ = _ from _root_.funext fun I => (e I).trans (mul_comm _ _), homogeneous_aeval_mul h]
    exact congrArg (· * _) (((comp_aeval_apply _ ((aeval θ).restrictScalars R) P).trans (by simp)).symm)⟩
theorem level_element_mem_transport (k : γ ∈ D'.norm_kronecker_eq_mul (N * p ^ j)) : γ ∈ arithmetic_function_family_of_intertwining v D' N j := ⟨fib_100.generated_le_of_subset (Dvd.intro _ rfl) k, fun ξ q _ i => by
  choose c e using exists_entry_sub_one_eq_mul k i
  refine ⟨∑ l, ((N * c l : ℤ) : ℂ) * ξ l, sum_mem fun l _ => mul_mem (intCast_mem v.V _) (q l), ?_⟩
  rw [Finset.mul_sum, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le γ.1 - 1) i l = (γ.1 - 1) i l by by_cases z : i = l <;> simp [z], e]; push_cast; ring⟩
theorem index_set_erase_insert {i'} (c : ScaledLaurentMonomialData v C i' y) (u : v.V.valuation (C.θ 3 y i / C.θ 3 y i') = 1) : ScaledLaurentMonomialData v C i y := by
  have e := fun l => (div_div_div_cancel_right₀ c.2.1 (C.θ 3 y l) (C.θ 3 y i)).symm.trans (div_eq_mul_inv _ _)
  exact ⟨c.1, (div_ne_zero_iff.1 (window_unit_ne_zero u)).1, fun l => e l ▸ mul_mem (c.2.2.1 l) (inv_mem' _ u.not_lt), c.2.2.2.imp fun _ =>
    And.imp_right fun q l r => by rw [e, map_mul, map_inv₀, q l r, u, inv_one, one_mul]⟩
theorem arithmetic_action_invariant (p0 : 0 < N) (t : 3 ∣ N) (norm_sq_mul_pow_le_sum_of_squares : has_normalized_inverse_data v C N i F) (k : γ ∈ D'.norm_kronecker_eq_mul N) (q : y ∈ D'.X) (n : C.θ 3 y i ≠ 0) : F (arithmeticAction_1 γ y) = F y := by
  have q' : arithmeticAction_1 γ y ∈ D'.X := matrix_action_eq_arithmetic_action γ y ▸ (exists_weighted_pullback_2 k).choose_spec.2.1.2 y q
  obtain ⟨s, s0, e⟩ := ((C.base N p0 t).1.sep y q _ q').2 ⟨γ, k, rfl⟩
  obtain ⟨r, tendsto_inv_pow_at_top_zero, e'⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y q _ q').2 ⟨γ, fib_100.generated_le_of_subset t k, rfl⟩
  obtain ⟨l, P, Q, a, b, c, f⟩ := norm_sq_mul_pow_le_sum_of_squares.2 y q n
  have := f _ q' (by simp [e', tendsto_inv_pow_at_top_zero, n])
  rw [e, show s • C.θ N y = _ from _root_.funext fun _ => mul_comm _ _, ← aeval_eq_eval, homogeneous_aeval_mul a, homogeneous_aeval_mul b, aeval_eq_eval, ← f y q n,
    ← mul_assoc] at this
  exact mul_right_cancel₀ c (mul_right_cancel₀ (pow_ne_zero _ s0) this)
variable (o α)
theorem exists_signed_level_realization (N) : ∃ A, Sig_100 o α N A := ⟨⟨⟨⟨{g | ∃ γ ∈ D'.norm_kronecker_eq_mul N, α * o.mat g = pairing_condition_of_abs_det_le γ.1 * α}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ =>
  ⟨_, mul_mem a c, intertwining_mul b d⟩⟩, 1, one_mem _, unit_relations_iff_algebraic_independent⟩, fun ⟨_, a, b⟩ => ⟨_, inv_mem a, anticommutation_inv b⟩⟩, fun _ => Iff.rfl⟩
def subgroup_transform_condition (S : Set (matrix_transformation_group D'.n)) (A : Subgroup T.G) : Prop := ∀ g, g ∈ A ↔ ∃ γ ∈ S, α * o.mat g = pairing_condition_of_abs_det_le γ.1 * α
variable (C)
def EvenAutomorphicFunctionConditions : Prop := ∀ N A, 0 < N → 3 ∣ N → Sig_100 o α N A → ∃ (a w : ℕ) (b : (Fin (a + 1) → Fin (C.r N)) → T.R),
  (∀ I, T.ideal_tuple_condition (w + 1) (b I) ∧ b I ∈ T.exists_base_coordinates_of_galois_stable_line A) ∧ (∀ x, is_projective_tensor_power (fun I => T.ev x (b I)) (C.θ N (field_range_le_of_ratios_generate o α x))) ∧
    ∀ j, ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, T.ideal_tuple_condition ((w + 1) * j) f → ∃ P : MvPolynomial _ Alg_100, P.IsHomogeneous j ∧ f = aeval b P
structure FilteredCoefficientConditions (m : T.PadicComplexRealization) (v : PadicComplexValuation p) (w : ℕ) (b : (Fin (a + 1) → Fin (C.r 3)) → T.R) : Prop where
  hk : ∃ d, WeightedPullbackData D D' d α
  exists_rational_intertwiner_of_weight_vanishing : EvenAutomorphicFunctionConditions o α C
  g_of_lefschetz_and_symmetric_operators : IntegralValuations.PairedRepresentationBounds m v.V p
  dg : ∀ I, T.ideal_tuple_condition (w + 1) (b I) ∧ b I ∈ m.A v.V ⊤
  vr : ∀ x, is_projective_tensor_power (fun I => T.ev x (b I)) (C.θ 3 (field_range_le_of_ratios_generate o α x))
  un : ∀ x, m.WittCoordinateLift v.V x → ∃ I, v.V.valuation (T.ev x (b I)) = 1
  compatible_lift_of_unit_eval : ∀ x, (∃ t : ℂˣ, m.WittCoordinateLift v.V (t • x)) ↔ admissible_real_coordinates v C (field_range_le_of_ratios_generate o α x)
variable {o α C}
theorem valuation_condition_transport (l : Sig_100 o α N A) : subgroup_transform_condition o α (arithmetic_function_family_of_intertwining v D' N 0) A := fun g =>
  (l g).trans (exists_congr fun _ => and_congr_left' ⟨fun k => level_element_mem_transport (by rwa [pow_zero, mul_one]), And.left⟩)
section
variable (h : WeightedPullbackData D D' d α) (p0 : 0 < M) (t0 : 3 ∣ M) (is : Is o α C M m)
include h p0 t0 is
theorem eval_coordinate_ne_zero (exists_rational_intertwiner_of_weight_vanishing : analytic_differential_condition_101) : EvenAutomorphicFunctionConditions o α C := fun N A p t l => by
  obtain ⟨w, wt⟩ := (C.base N p t).1.full
  have := exists_rational_intertwiner_of_weight_vanishing T D D' o α C M m N w ⟨d, h⟩ p0 t0 is p t wt A l
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 wt.1
  obtain ⟨a, e⟩ := Nat.exists_eq_add_one.2 T.kpos
  rw [e] at this
  obtain ⟨b, s, q, r⟩ := this
  obtain ⟨l, -⟩ := Function.ne_iff.1 ((C.base N p t).1.model.ne _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients)
  exact ⟨a, w, b, fun I => ⟨(q I).1, (q I).2.1⟩, fun x => ⟨s x, ((q fun _ => l).2.2 x).1, fun I => ((q I).2.2 x).2⟩, r⟩
theorem exists_theta_valuation_chart (V : ValuationSubring ℂ) (x : T.X) : (∃ t : ℂˣ, m.WittCoordinateLift V (t • x)) ↔ ∃ j, field_range_le_of_ratios_generate o α x ∈ D'.X ∧ C.θ M (field_range_le_of_ratios_generate o α x) j ≠ 0 ∧
    (∀ l, C.θ M (field_range_le_of_ratios_generate o α x) l / C.θ M (field_range_le_of_ratios_generate o α x) j ∈ V) ∧ ∃ A ∈ C.𝒯 M, ∀ l ∈ A, V.valuation (C.θ M (field_range_le_of_ratios_generate o α x) l / C.θ M (field_range_le_of_ratios_generate o α x) j) = 1 := by
  classical
  obtain ⟨a, e, v, cd, ch⟩ := is.exists_veronese_factorization
  refine ⟨fun ⟨t, k⟩ => ?_, fun ⟨j, _, n, u, A, k, b⟩ => ?_⟩
  · rw [← exists_smul_projective_repr t x]
    obtain ⟨j, n, u⟩ := exists_nonzero_maximal_coordinate V.valuation.toMonoidWithZeroHom ((C.base M p0 t0).1.model.ne _ (combined_coordinates_mem_range (o := o) h (t • x)))
    obtain ⟨c, q, r⟩ := (witt_coordinate_lift_iff.1 k).2
    have u' := fun l => (V.valuation_le_one_iff _).1 (u l)
    refine ⟨j, combined_coordinates_mem_range h _, n, u', ((ch c).1 q).2.imp fun A => And.imp_right fun s l z => ?_⟩
    obtain ⟨i, s, l, rfl⟩ := s l z
    have := (projective_tensor_of_product (v _)).eq n (e i)
    rw [e.symm_apply_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)] at this
    exact (valuation_factors_eq_one_of_mul_eq_one (u' _) (prod_mem fun _ _ => u' _) (valuation_factors_eq_one_of_mul_eq_one (k.1 _) (mul_mem (u' _) (prod_mem fun _ _ => u' _)) (this ▸ r i s)).2).1
  · have n' := ((projective_tensor_of_product (v x)).eval_ne_zero_iff_eventually j).2 n
    have z : ∀ I, T.ev ((Units.mk0 _ n')⁻¹ • x) (m.z (e.symm I)) = ∏ l, C.θ M (field_range_le_of_ratios_generate o α x) (I l) / C.θ M (field_range_le_of_ratios_generate o α x) j := fun I => by
      rw [eval_chart_coordinate, (projective_tensor_of_product (v x)).eq n I, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ n']; rfl
    refine ⟨_, witt_coordinate_lift_iff.2 ⟨e.symm.surjective.forall.2 fun I => z I ▸ prod_mem fun _ _ => u _, ∑ l ∈ A, .single (e.symm fun _ => l) 1 +
      .single (e.symm fun _ => j) (m.e - A.card), (ch _).2 ⟨by simp [cd A k, -Finsupp.single_tsub], A, k, fun l q =>
        ⟨e.symm fun _ => l, Finsupp.mem_support_iff.2 fun z => ?_, 0, by simp⟩⟩, fun i s => ?_⟩⟩
    · rw [Finsupp.add_apply, Finsupp.finset_sum_apply, add_eq_zero, Finset.sum_eq_zero_iff] at z
      simpa using z.1 l q
    · rcases Finset.mem_union.1 (Finsupp.support_add s) with s | s
      · obtain ⟨l, q, s⟩ := Finsupp.mem_support_finset_sum _ s
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset s), z, map_prod]
        exact Finset.prod_eq_one fun _ _ => b l q
      · simp [Finset.mem_singleton.1 (Finsupp.support_single_subset s), z, n]
end
theorem filtered_coefficients_zero (exists_rational_intertwiner_of_weight_vanishing : analytic_differential_condition_101) (h : WeightedPullbackData D D' d α) (is : Is o α C 3 m) : ∃ (a : ℕ) (e : m.κ ≃ (Fin (a + 1) → _)), ∀ p (v : PadicComplexValuation p), IntegralValuations.PairedRepresentationBounds m v.V p →
    FilteredCoefficientConditions o α C m v 0 fun I => m.z (e.symm I) :=
  let ⟨a, e, q, _⟩ := is.exists_veronese_factorization
  ⟨a, e, fun _ v g_of_lefschetz_and_symmetric_operators => ⟨⟨d, h⟩, eval_coordinate_ne_zero h three_pos dvd_rfl is exists_rational_intertwiner_of_weight_vanishing, g_of_lefschetz_and_symmetric_operators, fun _ => ⟨m.map_zeta_ratio_inv_action _, m.coordinate_mem_of_irreducible_chart _ _⟩, fun x => projective_tensor_of_product (q x),
    fun _ k => e.symm.surjective.exists.1 (exists_coordinate_valuation_one_1 k), exists_theta_valuation_chart h three_pos dvd_rfl is v.V⟩⟩
namespace FilteredCoefficientConditions
variable {b : (Fin (a + 1) → Fin (C.r 3)) → T.R} (c : FilteredCoefficientConditions o α C m v w b)
include c
theorem valuation_constant_evaluation_eq_one (k : m.WittCoordinateLift v.V x) (q : ScaledLaurentMonomialData v C i (field_range_le_of_ratios_generate o α x)) : v.V.valuation (T.ev x (b fun _ => i)) = 1 :=
  let ⟨I, u⟩ := c.un x k
  (valuation_factors_eq_one_of_mul_eq_one (m.eval_mem_of_generators_mem_1 k.1 _ (c.dg _).2) (prod_mem fun _ _ => q.2.2.1 _) ((congrArg _ ((c.vr x).eq q.2.1 I)).symm.trans u)).1
theorem arithmetic_family_of_ratio_map (k : m.WittCoordinateLift v.V x) : ∃ i, ScaledLaurentMonomialData v C i (field_range_le_of_ratios_generate o α x) := (c.compatible_lift_of_unit_eval x).1 ⟨1, (one_smul ℂˣ x).symm ▸ k⟩
theorem scaled_value_eq_twice (k : m.WittCoordinateLift v.V x) (u : v.V.valuation (T.ev x (b fun _ => i)) = 1) : ScaledLaurentMonomialData v C i (field_range_le_of_ratios_generate o α x) := by
  obtain ⟨l, q⟩ := c.arithmetic_family_of_ratio_map k
  have := (congrArg _ ((c.vr x).eq q.2.1 fun _ => i)).symm.trans u
  rw [map_mul, c.valuation_constant_evaluation_eq_one k q, one_mul, Fin.prod_const, map_pow] at this
  exact index_set_erase_insert q ((pow_eq_one_iff_of_nonneg zero_le a.succ_ne_zero).1 this)
theorem chordal_distance_affine (q : ScaledLaurentMonomialData v C i y) : ∃ x, field_range_le_of_ratios_generate o α x = y ∧ m.WittCoordinateLift v.V x :=
  let ⟨x, e⟩ := exists_projective_preimage c.hk.choose_spec o q.1; let ⟨t, k⟩ := (c.compatible_lift_of_unit_eval x).2 ⟨i, e ▸ q⟩
  ⟨_, (exists_smul_projective_repr t x).trans e, k⟩
variable (p0 : 0 < N) (t0 : 3 ∣ N)
include p0 t0
theorem eval_ratio_eq_div (l : Sig_100 o α N A) (le : A ≤ m.Γ) {f n} (k : f ∈ m.B v.V A) (dg : T.ideal_tuple_condition ((w + 1) * n) f) :
    ∃ F, has_normalized_inverse_data v C N i F ∧ ∀ x, F (field_range_le_of_ratios_generate o α x) = T.ev x f / T.ev x (b fun _ => i) ^ n := by
  obtain ⟨d, h⟩ := c.hk
  have e := Function.FactorsThrough.extend_apply (f := field_range_le_of_ratios_generate o α) (g := fun x => T.ev x f / T.ev x (b fun _ => i) ^ n) (fun x x' q => by
    obtain ⟨s, rfl⟩ := lattice_coordinate_injective h q
    simp only [aeval_conjugate_diagonal dg, aeval_conjugate_diagonal (c.dg _).1, mul_pow, pow_mul]
    exact (mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ s.ne_zero))).symm) 0
  refine ⟨_, ⟨fun y q => ?_, fun y q z => ?_⟩, e⟩
  · obtain ⟨x, rfl, r⟩ := c.chordal_distance_affine q
    rw [e, div_eq_mul_inv, ← inv_pow]
    exact mul_mem (eval_mem_of_generators_mem r.1 k) (pow_mem (inv_mem' _ (c.valuation_constant_evaluation_eq_one r q).not_lt) n)
  obtain ⟨a', w', b', -, vr, fl⟩ := c.exists_rational_intertwiner_of_weight_vanishing N A p0 t0 l
  have u : b (fun _ => i) ∈ ThetaLevelHypotheses A := (m.sum_smul_div_pow_mem.1 (m.top_bound_le_subgroup_bound le (c.dg _).2)).1
  obtain ⟨P, ist_101, ite_101⟩ := fl ((w + 1) * n) _ ((ThetaLevelHypotheses A).mul_mem (m.sum_smul_div_pow_mem.1 k).1 (pow_mem u (n * w'))) (by
    convert total_degree_mul_le_of_add_le dg (total_degree_pow_le_of_mul_le (c.dg _).1 _) using 1; ring)
  obtain ⟨Q, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := fl ((w + 1) * n) _ (mul_mem (pow_mem u n) (pow_mem u (n * w'))) (by
    convert total_degree_mul_le_of_add_le (total_degree_pow_le_of_mul_le (c.dg _).1 _) (total_degree_pow_le_of_mul_le (c.dg _).1 _) using 1; ring)
  obtain ⟨P', ite_102, fou_104⟩ := exists_homogeneous_polynomial_over_algebra ℂ ist_101
  obtain ⟨Q', tensor_valuation_bound, coordinate_ratio_bound⟩ := exists_homogeneous_polynomial_over_algebra ℂ derivation_coordinate_eq_sum
  have : ∀ y ∈ D'.X, C.θ 3 y i ≠ 0 → eval (C.θ N y) Q' ≠ 0 ∧ _ * eval (C.θ N y) Q' = eval (C.θ N y) P' := fun y q z => by
    obtain ⟨x, rfl⟩ := exists_projective_preimage h o q
    obtain ⟨s, s0, hs⟩ := vr x
    have n0 := pow_ne_zero n (((c.vr x).eval_ne_zero_iff_eventually i).2 z)
    have iterate_five_apply := fou_104 _ s _ hs
    have h_loc_22924 := coordinate_ratio_bound _ s _ hs
    rw [← comp_aeval_apply, aeval_eq_eval] at iterate_five_apply h_loc_22924
    rw [← ite_101, map_mul] at iterate_five_apply
    rw [← deriv_eq_sub_base_value, map_mul, map_pow] at h_loc_22924
    refine ⟨left_ne_zero_of_mul (h_loc_22924 ▸ mul_ne_zero n0 (by rw [map_pow, pow_mul]; exact pow_ne_zero _ n0)),
      (congrArg (· * _) (e x)).trans (mul_right_cancel₀ (pow_ne_zero ((w + 1) * n) s0) ?_)⟩
    rw [mul_assoc, ← iterate_five_apply, ← h_loc_22924, ← mul_assoc, div_mul_cancel₀ _ n0]
  exact ⟨_, P', Q', ite_102, tensor_valuation_bound, (this y q z).1, fun y q z => (this y q z).2⟩
theorem fif_100 (norm_sq_mul_pow_le_sum_of_squares : has_normalized_inverse_data v C N i F) {S} (l : subgroup_transform_condition o α S A) (inv : ∀ γ ∈ S, ∀ y ∈ D'.X, C.θ 3 y i ≠ 0 → F (arithmeticAction_1 γ y) = F y) :
    Mie_100 m v.V A (b fun _ => i) fun x => F (field_range_le_of_ratios_generate o α x) := by
  obtain ⟨d, h⟩ := c.hk
  obtain ⟨a', -, b', -, vr, -⟩ := c.exists_rational_intertwiner_of_weight_vanishing N _ p0 t0 (exists_signed_level_realization o α N).choose_spec
  refine ⟨⟨(c.dg _).2, _, (c.dg _).1⟩, ⟨_, inferInstance, b', fun x z => ?_⟩, fun s x => by simp [exists_smul_projective_repr], fun g k x z =>
    let ⟨γ, q, r⟩ := (l g).1 k; (congrArg F (ratio_map_equivariant r x)).trans (inv γ q _ (combined_coordinates_mem_range h x) (((c.vr x).eval_ne_zero_iff_eventually i).1 z)),
    fun x k u => norm_sq_mul_pow_le_sum_of_squares.1 _ (c.scaled_value_eq_twice k u)⟩
  obtain ⟨n, P, Q, ist_101, ite_101, ite_102, fou_104⟩ := norm_sq_mul_pow_le_sum_of_squares.2 _ (combined_coordinates_mem_range h x) (((c.vr x).eval_ne_zero_iff_eventually i).1 z)
  obtain ⟨l, analytic_at_of_local_condition⟩ := Function.ne_iff.1 ((C.base N p0 t0).1.model.ne _ (combined_coordinates_mem_range (o := o) h x))
  choose s s0 hs using vr
  have e : ∀ x, ∀ P : MvPolynomial _ ℂ, P.IsHomogeneous n → aeval (fun I => T.ev x (b' I)) (rename (Fin.cons · fun _ => l) P) =
      eval (C.θ N (field_range_le_of_ratios_generate o α x)) P * (s x * C.θ N (field_range_le_of_ratios_generate o α x) l ^ a') ^ n := fun x P k => by
    rw [aeval_rename, ← aeval_eq_eval, ← homogeneous_aeval_mul k]
    exact congrArg (aeval · P) (_root_.funext fun j => (hs x _).trans (by simp [Fin.prod_univ_succ, mul_left_comm]))
  exact ⟨_, _, (e x Q ite_101).trans_ne (mul_ne_zero ite_102 (pow_ne_zero _ (mul_ne_zero (s0 x) (pow_ne_zero _ analytic_at_of_local_condition)))), fun x z =>
    Eq.trans (by rw [e x Q ite_101, ← mul_assoc, fou_104 _ (combined_coordinates_mem_range h x) (((c.vr x).eval_ne_zero_iff_eventually i).1 z)]) (e x P ist_101).symm⟩
variable (analytic_integral_condition_holds : analytic_integral_condition_1) (l : subgroup_transform_condition o α (arithmetic_function_family_of_intertwining v D' N j) A) (le : A ≤ m.Γ) (exists_unique_adic_variable_lift : m.SplitInvariantFrame v.V A)
include l
omit t0 in
theorem fg_adjoin_and_is_transcendence_basis : 0 < N * p ^ j ∧ A ∈ T.Op ∧ ∃ B ≤ A, Sig_100 o α (N * p ^ j) B :=
  let ⟨B, q⟩ := exists_signed_level_realization o α (N * p ^ j)
  have z := Nat.mul_pos p0 (pow_pos c.g_of_lefschetz_and_symmetric_operators.1.pos j)
  have s : B ≤ A := fun g k => (l g).2 (((q g).1 k).imp fun _ => And.imp_left level_element_mem_transport)
  ⟨z, (T.up B (mem_op_of_signed_level_set c.hk.choose_spec z q)).1 A s, B, s, q⟩
include le
theorem germ_bound_of_coordinate_lifts (k : m.WittCoordinateLift v.V x) (k' : m.WittCoordinateLift v.V x') (q : GermExpressionBound v C N j (field_range_le_of_ratios_generate o α x) (field_range_le_of_ratios_generate o α x')) : ∃ s s' : ℂˣ, m.ConjugatePeriodLattice v.V A (s • x) (s' • x') := by
  obtain ⟨i, c1, c2, q⟩ := q
  obtain ⟨p1, -, B, s, lb⟩ := c.fg_adjoin_and_is_transcendence_basis p0 l
  have r : ∀ n, ∀ f ∈ m.B v.V A, T.ideal_tuple_condition ((w + 1) * n) f →
      (T.ev x f / T.ev x (b fun _ => i) ^ n, T.ev x' f / T.ev x' (b fun _ => i) ^ n) ∈ BoundedProjectionData v.V := fun n f t dg => by
    obtain ⟨F, norm_sq_mul_pow_le_sum_of_squares, e⟩ := c.eval_ratio_eq_div (i := i) p1 (t0.mul_right _) lb (s.trans le) (m.sum_smul_div_pow_mem.2 ⟨fun g a => (m.sum_smul_div_pow_mem.1 t).1 g (s a), (m.sum_smul_div_pow_mem.1 t).2⟩) dg
    rw [← e, ← e]
    refine ⟨norm_sq_mul_pow_le_sum_of_squares.1 _ c1, norm_sq_mul_pow_le_sum_of_squares.1 _ c2, q F norm_sq_mul_pow_le_sum_of_squares fun γ a y z _ => ?_⟩
    obtain ⟨x, rfl⟩ := exists_projective_preimage c.hk.choose_spec o z
    obtain ⟨g, r⟩ := lift c.hk.choose_spec o a.1
    rw [← ratio_map_equivariant r, e, e, eval_smul_of_invariant (m.sum_smul_div_pow_mem.1 t).1 ((l g).2 ⟨γ, a, r⟩), eval_smul_of_invariant (m.mem_of_mem_function_space (c.dg _).2) (le ((l g).2 ⟨γ, a, r⟩))]
  obtain ⟨n, u⟩ := exists_coordinate_valuation_one_1 k
  have z := m.top_bound_le_subgroup_bound (V := v.V) le (m.coordinate_mem_of_irreducible_chart _ n)
  have g := r 1 _ (pow_mem z (w + 1)) (mul_comm 1 _ ▸ total_degree_pow_le_of_mul_le (m.map_zeta_ratio_inv_action n) _)
  have u' : v.V.valuation (T.ev x' (m.z n)) = 1 := (pow_eq_one_iff_of_nonneg zero_le w.succ_ne_zero).1 (by
    simpa [c.valuation_constant_evaluation_eq_one k' c2] using valuation_one_of_bounded_projection g (by simp [u, c.valuation_constant_evaluation_eq_one k c1]))
  refine ⟨(Units.mk0 _ (window_unit_ne_zero u))⁻¹, (Units.mk0 _ (window_unit_ne_zero u'))⁻¹, conjugate_period_lattice_of_bounded_eval (k.exists_adjoin_coeffs_of_valuation_cover (by simp [u])) (k'.exists_adjoin_coeffs_of_valuation_cover (by simp [u'])) fun e f t dg =>
    bounded_projection_cancel_left (show (_ ^ e, _ ^ e) ∈ _ from pow_mem g e) (by simp [u, c.valuation_constant_evaluation_eq_one k c1]) ?_⟩
  have := window_unit_ne_zero u
  have := window_unit_ne_zero u'
  convert r e _ (mul_mem t (pow_mem z (w * e))) (by convert total_degree_mul_le_of_add_le dg (total_degree_pow_le_of_mul_le (m.map_zeta_ratio_inv_action n) _) using 1; ring) using 2 <;>
    simp only [aeval_conjugate_diagonal dg, map_mul, map_pow, Units.val_inv_eq_inv_val, Units.val_mk0, pow_one, div_pow, inv_pow] <;> field_simp <;> ring
include analytic_integral_condition_holds exists_unique_adic_variable_lift
theorem theta_level_comparison (k : m.ConjugatePeriodLattice v.V A x x') : GermExpressionBound v C N j (field_range_le_of_ratios_generate o α x) (field_range_le_of_ratios_generate o α x') :=
  let ⟨i, q⟩ := c.arithmetic_family_of_ratio_map k.1; let ⟨p1, op, _⟩ := c.fg_adjoin_and_is_transcendence_basis p0 l
  ⟨i, q, c.scaled_value_eq_twice k.2.1 (valuation_one_of_bounded_projection (evaluation_pair_mem k (m.top_bound_le_subgroup_bound le (c.dg _).2)) (c.valuation_constant_evaluation_eq_one k.1 q)), fun _ norm_sq_mul_pow_le_sum_of_squares inv =>
    (mem_bounded_projection_of_period_lattice analytic_integral_condition_holds ⟨c.g_of_lefschetz_and_symmetric_operators, op, le, exists_unique_adic_variable_lift⟩ (c.fif_100 p1 (t0.mul_right _) norm_sq_mul_pow_le_sum_of_squares l inv) k.1 (c.valuation_constant_evaluation_eq_one k.1 q) k).2.2⟩
theorem period_lattice_iff_smul (x x') : GermExpressionBound v C N j (field_range_le_of_ratios_generate o α x) (field_range_le_of_ratios_generate o α x') ↔ ∃ s s' : ℂˣ, m.ConjugatePeriodLattice v.V A (s • x) (s' • x') := by
  refine ⟨fun q => ?_, fun ⟨s, s', k⟩ => exists_smul_projective_repr s x ▸ exists_smul_projective_repr s' x' ▸ c.theta_level_comparison p0 t0 analytic_integral_condition_holds l le exists_unique_adic_variable_lift k⟩
  obtain ⟨t, k⟩ := (c.compatible_lift_of_unit_eval x).2 (q.imp fun _ => And.left)
  obtain ⟨t', k'⟩ := (c.compatible_lift_of_unit_eval x').2 (q.imp fun _ r => r.2.1)
  obtain ⟨s, s', r⟩ := c.germ_bound_of_coordinate_lifts p0 t0 l le k k' (by rwa [exists_smul_projective_repr, exists_smul_projective_repr])
  exact ⟨_, _, mul_smul s t x ▸ mul_smul s' t' x' ▸ r⟩
end FilteredCoefficientConditions
theorem le_group_of_transport (l₀ : Sig_100 o α M m.Γ) (t : M ∣ N) (l : subgroup_transform_condition o α (arithmetic_function_family_of_intertwining v D' N j) A) : A ≤ m.Γ := fun g k =>
  (l₀ g).2 (((l g).1 k).imp fun _ => And.imp_left fun q => fib_100.generated_le_of_subset t q.1)
theorem ad_mem_of_mem_span (exists_rational_intertwiner_of_weight_vanishing : analytic_differential_condition_101) (analytic_integral_condition_holds : analytic_integral_condition_1) : polynomial_valuation_bounds := fun _ _ _ _ _ _ _ ⟨_, h⟩ is p v _ _ g_of_lefschetz_and_symmetric_operators p0 t0 l exists_unique_adic_variable_lift =>
  let ⟨_, _, c⟩ := filtered_coefficients_zero exists_rational_intertwiner_of_weight_vanishing h is
  (c p v g_of_lefschetz_and_symmetric_operators).period_lattice_iff_smul p0 t0 analytic_integral_condition_holds (valuation_condition_transport l) (le_group_of_transport is.norm_kronecker_eq_mul t0 (valuation_condition_transport (v := v) l)) exists_unique_adic_variable_lift

end finite_scale_index.integer_exponent_data.B
