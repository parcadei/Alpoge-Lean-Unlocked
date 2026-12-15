import P.FinsumOverFiberEqBaseAddIte_M95075

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.differential_independence_3
open Matrix Filter Topology finite_scale_index.L finite_scale_index.E.comm_ring_condition finite_scale_index.Z.Ari_100
open finite_scale_index.E (PeriodIsogenyData rational_matrix_point_condition complex_linear_map_of_rational)
open finite_scale_index.multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
open finite_scale_index.H (aeval_preserves_congruence)
open finite_scale_index.W (valuative_differential_condition)
variable {n l M N : ℕ} {D : IsHypersurfacePresentation} {α β : transform_compatible D.n ℚ}

theorem trace_transpose_mul_pos_1 {H H' a : transform_compatible n ℝ} (p : H.PosDef) (i : H * H' = 1) (e : (a * (H' * aᵀ * H)).trace = 0) : a = 0 := by
  obtain ⟨B, rfl⟩ : ∃ B : transform_compatible n ℝ, H = Bᵀ * B := by
    open scoped MatrixOrder in exact CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.posSemidef.nonneg
  have ist_101 : B * H' * Bᵀ = 1 := mul_eq_one_comm.1 (by rwa [← mul_assoc])
  have ite_101 : H' * Bᵀ * B = 1 := by rw [mul_assoc]; exact mul_eq_one_comm.1 i
  have s : H'ᵀ = H' := left_inv_eq_right_inv (a := Bᵀ * B) (by
    rw [← transpose_one, ← i, transpose_mul, transpose_mul, transpose_transpose]) i
  have : B * a * (H' * Bᵀ) = 0 := trace_mul_conjTranspose_self_eq_zero_iff.1 (by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, s, mul_assoc,
      ← mul_assoc (H' * Bᵀ), ← mul_assoc (H' * Bᵀ), ite_101, one_mul, mul_assoc, trace_mul_comm, ← e]
    simp only [mul_assoc])
  rw [← one_mul a, ← mul_one a, ← ite_101, mul_assoc _ B, ← mul_assoc a, ← mul_assoc B, ← mul_assoc B, this, zero_mul, mul_zero]
theorem eq_zero_of_trace_pairing_zero_1 (S : Submonoid (transform_compatible D.n ℚ)) (i : ∀ α ∈ S, D.OrderedFamilyIso D α) (s : ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ (S : Set (transform_compatible D.n ℚ)))
    (m : α ∈ Submodule.span ℚ (S : Set (transform_compatible D.n ℚ))) (e : ∀ β ∈ S, (α * β).trace = 0) : α = 0 := by
  obtain ⟨A, hA⟩ : ∃ A : Subalgebra ℚ (transform_compatible D.n ℚ), ∀ a, a ∈ A ↔ a ∈ Submodule.span ℚ (S : Set (transform_compatible D.n ℚ)) :=
    ⟨Algebra.adjoin ℚ S, fun a => by rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq]⟩
  have k := nonsing_inv_mul _ (killing_det_ne_zero (R := ℚ) D.mem).isUnit
  have m' : (scaled_mul_mem_filtration D.L ℚ)⁻¹ * αᵀ * scaled_mul_mem_filtration D.L ℚ ∈ A := by
    clear e
    induction m using Submodule.span_induction with
    | zero => simpa using zero_mem A
    | add a b _ _ p q => simpa only [transpose_add, mul_add, add_mul] using add_mem p q
    | smul c a _ p => simpa only [transpose_smul, mul_smul_comm, smul_mul_assoc] using A.smul_mem p c
    | mem a p =>
      have u : (scaled_mul_mem_filtration D.L ℚ)⁻¹ * aᵀ * scaled_mul_mem_filtration D.L ℚ * a = 1 := by rw [mul_assoc _ aᵀ, mul_assoc, preserves_bilinear_form (i a p), k]
      obtain ⟨b, hb⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (LinearMap.mulLeft ℚ
        (⟨a, (hA a).2 (Submodule.subset_span p)⟩ : A)) from fun x y z => Subtype.ext
          (((isUnit_iff_isUnit_det a).2 (is_unit_det_of_ordered_family_iso (i a p))).mul_left_cancel (congrArg Subtype.val z))) 1
      rw [left_inv_eq_right_inv u (congrArg Subtype.val hb)]
      exact b.2
  obtain ⟨A', a1, a2⟩ : ∃ A' : Subalgebra ℝ (transform_compatible D.n ℝ), (∀ a ∈ A, intermediate_field_of_polynomial_hypotheses ℝ a ∈ A') ∧ ∀ b ∈ A', (intermediate_field_of_polynomial_hypotheses ℝ α * b).trace = 0 := by
    refine ⟨Algebra.adjoin ℝ (A.toSubmonoid.map (intermediate_field_of_polynomial_hypotheses ℝ)), fun a p => Algebra.subset_adjoin ⟨a, p, rfl⟩, fun b p => ?_⟩
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at p
    refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ (intermediate_field_of_polynomial_hypotheses ℝ α)))).2 ?_ p
    rintro _ ⟨a, q, rfl⟩
    have : (α * a).trace = 0 := (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ α))).2
      e ((hA a).1 q)
    exact (congrArg Matrix.trace (map_mul (intermediate_field_of_polynomial_hypotheses ℝ) α a)).symm.trans ((map_sum (Rat.castHom ℝ) _ _).symm.trans
      ((congrArg _ this).trans (map_zero _)))
  have t : affine_map_intertwines D.L D.y₀ ∈ A' := add_mem (one_mem _) (A'.smul_mem (pow_mem (show ad D.L ℝ D.y₀ ∈ A' by
    rw [ad_eq_structure_matrix]
    exact (mul_vec_mem_of_generators (U := ⊤) (W := A'.toSubmodule.comap (matrix_to_derivation_polynomial D.L ℝ))).2 (fun x _ => show matrix_to_derivation_polynomial D.L ℝ (cartier_operator_of_perfect_field x) ∈ A' by
      rw [← ad_eq_structure_matrix, ad_rat_cast_2]; exact a1 _ ((hA _).2 (s x))) mem_derivation_residue_set_top) 2) 2)
  have e1 := a2 _ (mul_mem (mul_mem t (a1 _ m')) t)
  have shifted_commutator_sandwich_eq_zero := congrArg (intermediate_field_of_polynomial_hypotheses ℝ) (mul_eq_one_comm.1 k)
  rw [map_mul, map_mul, map_scaled_matrix] at e1
  rw [map_mul, map_one, map_scaled_matrix] at shifted_commutator_sandwich_eq_zero
  refine Matrix.map_injective (f := Rat.castHom ℝ) Rat.cast_injective ((trace_transpose_mul_pos_1 (H := -(scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L D.y₀))
    (H' := -(affine_map_intertwines D.L D.y₀ * intermediate_field_of_polynomial_hypotheses ℝ (scaled_mul_mem_filtration D.L ℚ)⁻¹)) (a := intermediate_field_of_polynomial_hypotheses ℝ α) D.mem.2 (by
      rw [neg_mul_neg, mul_assoc, ← mul_assoc (affine_map_intertwines D.L D.y₀), intertwiner_mul_self D.mem.1, one_mul, shifted_commutator_sandwich_eq_zero]) ?_).trans (map_zero (intermediate_field_of_polynomial_hypotheses ℝ)).symm)
  rw [neg_mul, neg_mul_neg, ← e1]
  simp only [mul_assoc]
  rfl

variable [Fact l.Prime]
theorem ordered_family_iso_of_period_isogeny (h : α ∈ PeriodIsogenyData D l M) : D.OrderedFamilyIso D α := ordered_family_iso_of_lift h.2.1.choose_spec.2.1.isUnit h.1.1 h.1.2
theorem period_isogeny_mul (h : α ∈ PeriodIsogenyData D l M) (h' : β ∈ PeriodIsogenyData D l M) : α * β ∈ PeriodIsogenyData D l M := by
  obtain ⟨γ, m, e⟩ := (bounded_doubled_coordinates l D M).mul_mem ⟨α, h, rfl⟩ ⟨β, h', rfl⟩
  rwa [show α * β = γ from Matrix.map_injective (f := Rat.castHom ℚ_[l]) Rat.cast_injective ((map_mul (intermediate_field_of_polynomial_hypotheses ℚ_[l]) α β).trans e)]
theorem generated_algebra_of_period_isogeny (h : α ∈ PeriodIsogenyData D l M) : GeneratedFunctionAlgebra (lie_functional_bound l) α := let ⟨_, _, _, _, a, _⟩ := (exists_generated_affine_relation (Fact.out : l.Prime).pos).1 h; a
theorem doubled_coordinates_bound (h : α ∈ PeriodIsogenyData D l M) : α⁻¹ ∈ PeriodIsogenyData D l M := by
  obtain ⟨-, α', B, i, a, a', b, e⟩ := (exists_generated_affine_relation (Fact.out : l.Prime).pos).1 h
  obtain rfl := inv_eq_right_inv i
  refine (exists_generated_affine_relation (Fact.out : l.Prime).pos).2 ⟨(ordered_family_iso_inv (ordered_family_iso_of_period_isogeny h)).2.2, α, -(B * α⁻¹), mul_eq_one_comm.1 i, a', a,
    fun p q => neg_mem (b.mul a' p q), ?_⟩
  generalize α⁻¹ = α' at i
  rw [e, add_mul, one_mul, smul_mul_assoc] at i
  rw [smul_neg, ← i, add_neg_cancel_right]
theorem exists_lift_smul_of_padic_bound {A : transform_compatible n ℚ} (h : GeneratedFunctionAlgebra (lie_functional_bound l) A) {c : ℚ} (m : c ∈ lie_functional_bound l) (d : ‖(c : ℚ_[l])‖ * ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] A‖ ≤ 1) : ∃ B, pairing_condition_of_abs_det_le B = c • A := by
  choose B hB using fun i j => exists_int_of_padic_norm_le_one (mul_mem m (h i j)) (by
    rw [Rat.cast_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left ((padic_inv_norm_le_of_dvd (norm_nonneg _)).1 le_rfl i j) (norm_nonneg _)).trans d)
  exact ⟨of B, Matrix.ext fun i j => (hB i j).symm⟩
theorem exists_congruence_lift_1 (c : M.Coprime l) (h : α ∈ PeriodIsogenyData D l M) {j : ℕ} (d : ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] α - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ j) :
    ∃ γ ∈ D.norm_kronecker_eq_mul (M * l ^ j), inv_height_bound_iff_mul_mem γ = α := by
  obtain ⟨-, -, B, -, -, -, b, e⟩ := (exists_generated_affine_relation (Fact.out : l.Prime).pos).1 h
  have q0 : (l : ℚ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  rw [e, map_add, map_one, add_sub_cancel_left, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul,
    Padic.norm_natCast_eq_one_iff.2 c.symm, one_mul] at d
  obtain ⟨S, hS⟩ := exists_lift_smul_of_padic_bound b (c := ((l : ℚ) ^ j)⁻¹) ⟨j, 1, by rw [mul_inv_cancel₀ q0, Int.cast_one]⟩ (by
    rw [Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast, norm_inv, norm_pow]; exact (inv_mul_le_one₀ (pow_pos tendsto_inv_pow_at_top_zero j)).2 d)
  exact exists_witness_of_equiv_pullbacks (ordered_family_iso_of_period_isogeny h) ⟨S, hS⟩ (by
    rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_mul, Nat.cast_pow, mul_smul, smul_inv_smul₀ q0]; exact e)
theorem comparison_of_bounded_embedding {A : Set (transform_compatible D.n ℚ)} {R : ℝ} (h : ∀ α ∈ A, α ∈ PeriodIsogenyData D l M ∧ ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] α‖ ≤ R) : DifferentialComparisonFamily (l := l) A := by
  obtain ⟨j, a, b⟩ := ((aeval_map_subring (l := l) R one_pos).and (aeval_map_subring (l := l) (‖intermediate_field_of_polynomial_hypotheses ℚ_[l] (scaled_mul_mem_filtration D.L ℚ)⁻¹‖ * R * ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] (scaled_mul_mem_filtration D.L ℚ)‖)
    one_pos)).exists
  refine ⟨j, fun α m => ?_⟩
  obtain ⟨u, r⟩ := h α m
  have k : ∀ {A : transform_compatible D.n ℚ} {R : ℝ}, GeneratedFunctionAlgebra (lie_functional_bound l) A → ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] A‖ ≤ R → ‖(l : ℚ_[l])‖ ^ j * R < 1 →
      ∃ B, pairing_condition_of_abs_det_le B = ((l ^ j : ℕ) : ℚ) • A := fun p q s => exists_lift_smul_of_padic_bound p (natCast_mem _ _) (by
    rw [Rat.cast_natCast, Nat.cast_pow, norm_pow]; exact (mul_le_mul_of_nonneg_left q (by positivity)).trans s.le)
  obtain ⟨B, hB⟩ := k (generated_algebra_of_period_isogeny u) r a
  obtain ⟨B', hB'⟩ := k (generated_algebra_of_period_isogeny (doubled_coordinates_bound u)) (by
    rw [inv_eq_left_inv (A := α) (B := (scaled_mul_mem_filtration D.L ℚ)⁻¹ * αᵀ * scaled_mul_mem_filtration D.L ℚ) (by
      rw [mul_assoc _ αᵀ, mul_assoc, preserves_bilinear_form (ordered_family_iso_of_period_isogeny u), nonsing_inv_mul _ (killing_det_ne_zero D.mem).isUnit]), map_mul, map_mul]
    have local_pair_relation := (norm_nonneg _).trans r
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((padic_inv_norm_le_of_dvd local_pair_relation).2 fun i j => (padic_inv_norm_le_of_dvd local_pair_relation).1 r j i) (norm_nonneg _))) (norm_nonneg _))) b
  exact ⟨pow_pos (Fact.out : l.Prime).pos j, (is_unit_det_of_ordered_family_iso (ordered_family_iso_of_period_isogeny u)).ne_zero, B, B', hB, hB'⟩

theorem divisor_level_prime_power (norm_sq_mul_pow_le_sum_of_squares : analytic_matrix_data.MatrixNorms_1.compact_domain_coordinate_bound) (ta : prime_continuity_condition) (bu : matrix_monoid_bound_of_bounded_traces) (id : minimal_prime_count_and_generator_bounds) (s : valuative_differential_condition D) (M0 : 0 < M) (c : M.Coprime l) {j : ℕ}
    (lie_word_functional_list : 3 ∣ M * l ^ j) {𝒲} (cl : fib_100.SubspaceDivisorData D (M * l ^ j) 𝒲) (ne : 𝒲.Nonempty) (measure_element : 𝒲 ≠ D.X) :
    DifferentialComparisonFamily (l := l) {α ∈ PeriodIsogenyData D l M | aeval_preserves_congruence D α '' 𝒲 ⊆ 𝒲} := by
  have p0 := (Fact.out : l.Prime).pos
  have is_compatible_lie_extension : 0 < M * l ^ j := by positivity
  have lv : ∀ γ ∈ D.norm_kronecker_eq_mul (M * l ^ j), inv_height_bound_iff_mul_mem γ ∈ PeriodIsogenyData D l M ∧ aeval_preserves_congruence D (inv_height_bound_iff_mul_mem γ) '' 𝒲 ⊆ 𝒲 := fun γ g =>
    ⟨mem_period_isogeny_data p0 (fib_100.generated_le_of_subset (dvd_mul_right _ _) g), Set.image_subset_iff.2 fun y m => cl.2.le ⟨γ, g, y, m, eval_mul_arithmetic_action γ y⟩⟩
  obtain ⟨S, hS⟩ : ∃ S : Submonoid (transform_compatible D.n ℚ), ∀ α, α ∈ S ↔ α ∈ PeriodIsogenyData D l M ∧ aeval_preserves_congruence D α '' 𝒲 ⊆ 𝒲 :=
    ⟨⟨⟨{α ∈ PeriodIsogenyData D l M | aeval_preserves_congruence D α '' 𝒲 ⊆ 𝒲}, fun a b => ⟨period_isogeny_mul a.1 b.1, Set.image_subset_iff.2 fun y m =>
      a.2 ⟨_, b.2 ⟨y, m, rfl⟩, (paired_matrix_action_mul _ _ y).symm⟩⟩⟩, Set.mem_of_eq_of_mem matrix_lift_one.symm (lv 1 (one_mem _))⟩, fun _ => Iff.rfl⟩
  have sp := mem_span_level_differences norm_sq_mul_pow_le_sum_of_squares (not_countable_image_ball s) is_compatible_lie_extension lie_word_functional_list
  obtain ⟨R, hR⟩ := bu ℚ_[l] D.n (S.map (intermediate_field_of_polynomial_hypotheses ℚ_[l])) (fun a m e => Matrix.ext fun p q =>
      (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun₂ (eq_zero_of_trace_pairing_zero_1 S (fun α m => ordered_family_iso_of_period_isogeny ((hS α).1 m).1) (fun x =>
        Submodule.span_le.2 (by
          rintro _ ⟨γ, g, rfl⟩
          exact sub_mem (Submodule.subset_span ((hS _).2 (lv γ g))) (Submodule.subset_span (one_mem S))) (sp x)) (α := a.map φ) (by
        clear e
        induction m using Submodule.span_induction generalizing φ with
        | zero => exact Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => map_zero φ) (zero_mem _)
        | add a b _ _ u v => exact Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => map_add φ _ _) (add_mem (u φ) (v φ))
        | smul c a _ u => exact u (φ ∘ₗ LinearMap.mulLeft ℚ c)
        | mem a u =>
          obtain ⟨α, u, rfl⟩ := u
          exact Set.mem_of_eq_of_mem (Matrix.ext fun p q => (congrArg φ (Rat.smul_one_eq_cast ℚ_[l] _).symm).trans
            ((map_smul φ _ _).trans (mul_comm _ _))) (Submodule.smul_mem _ (φ 1) (Submodule.subset_span u))) fun β m => by
        refine Eq.trans ?_ ((congrArg φ (e _ ⟨β, m, rfl⟩)).trans (map_zero φ))
        simp only [Matrix.trace, diag, mul_apply, map_sum]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => (mul_comm _ _).trans ((map_smul φ _ _).symm.trans
          (congrArg φ ((Rat.smul_def _ _).trans (mul_comm _ _))))) p q) (by
    rintro _ ⟨α, m, rfl⟩
    obtain ⟨C, hC, C0⟩ : ∃ C : Submonoid (transform_compatible D.n ℚ_[l]), (∀ g, g ∈ C ↔ ∀ ε > 0, ∃ α ∈ S, ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] α - g‖ < ε) ∧
        intermediate_field_of_polynomial_hypotheses ℚ_[l] α ∈ C := ⟨(S.map (intermediate_field_of_polynomial_hypotheses ℚ_[l])).topologicalClosure, fun g => Metric.mem_closure_iff.trans (forall₂_congr fun ε e =>
      ⟨fun ⟨_, ⟨α, m, e1⟩, d⟩ => ⟨α, m, by rwa [dist_comm, dist_eq_norm, ← e1] at d⟩,
        fun ⟨α, m, d⟩ => ⟨_, ⟨α, m, rfl⟩, by rwa [dist_comm, dist_eq_norm]⟩⟩), subset_closure ⟨α, m, rfl⟩⟩
    obtain ⟨ε, e, e1, analytic_condition_of_polynomial_estimate⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ g, SurjectiveParabolicLieEndomorphism D.L g → ‖g - 1‖ < ε → g ∈ C := by
      obtain ⟨ε, e, H⟩ := E.ContinuousPrimeFamilies.exists_finite_valuation_neighborhood D l _ (fib_100.generated_le_of_subset lie_word_functional_list) sp
      refine ⟨min ε 1, lt_min e one_pos, min_le_right _ _, fun g a d => (hC g).2 fun ε' e' => ?_⟩
      obtain ⟨g', i, -⟩ := square_corner_bounds_inv (d.trans_le (min_le_right _ _))
      obtain ⟨γ, m, d'⟩ := H g ⟨IsUnit.of_mul_eq_one _ i, a⟩ ((matrix_norm_lt_iff e).1 (d.trans_le (min_le_left _ _))) ε' e'
      exact ⟨_, (hS _).2 (lv γ m), (matrix_norm_lt_iff e').2 d'⟩
    have h_lt_745 : ∀ g, Lie.ProductFieldAutomorphism D.L g → rational_matrix_point_condition ε g 1 → g ∈ C ∧ ∃ g' ∈ C, g * g' = 1 ∧ ‖g'‖ ≤ 1 := fun g a d => by
      replace d := (matrix_norm_lt_iff e).2 d
      obtain ⟨g', i, -, n'⟩ := square_corner_bounds_inv (d.trans_le e1)
      refine ⟨analytic_condition_of_polynomial_estimate g a.2 d, g', analytic_condition_of_polynomial_estimate g' (SurjectiveParabolicLieEndomorphism.exi_104 a.2 i) ?_, i, n'⟩
      rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
      exact (galois_valuation_estimate n' _).trans_lt d
    have h_loc_10923 := ordered_family_iso_of_period_isogeny ((hS α).1 m).1
    obtain ⟨E, h, σ, k, k', R, inverse_matrix_relations, t, h_loc_21055, fx, ack_lower_bounds, integrable_fderiv_smul, cm, eq, hR⟩ := exists_approx_of_decomposition_invariant D.mem (g := intermediate_field_of_polynomial_hypotheses ℚ_[l] α) (g' := intermediate_field_of_polynomial_hypotheses ℚ_[l] α⁻¹)
      (parabolic_automorphism_map _ h_loc_10923.2.2.1) (by rw [← map_mul, mul_nonsing_inv _ (is_unit_det_of_ordered_family_iso h_loc_10923), map_one])
    obtain ⟨ν, h_loc_2383, h_arg_1936⟩ := exists_positive_recurrence_sequence (isCompact_closedBall (0 : transform_compatible D.n ℚ_[l]) R) integrable_fderiv_smul fun m =>
      ⟨mem_closedBall_zero_iff.2 (hR m).1, mem_closedBall_zero_iff.2 (hR m).2⟩
    obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.1 h_arg_1936 ε e).exists
    have denominator_ne_zero_and_spec := h_loc_2383 i
    generalize ν i = ν at hi denominator_ne_zero_and_spec
    have m1 : σ ^ ν ∈ C := by
      have := C.mul_mem (C.pow_mem (C.pow_mem C0 E) ν) (analytic_condition_of_polynomial_estimate _ (parabolic_lie_automorphism_pow ack_lower_bounds ν) (by rwa [dist_eq_norm] at hi))
      rwa [eq, cm.mul_pow, mul_assoc, pow_mul_pow_eq_one ν (mul_eq_one_comm.1 integrable_fderiv_smul), mul_one] at this
    obtain ⟨a, sq, ha⟩ := derivation_frame_base_change (K := ℚ_[l]) D.mem h
    obtain ⟨τ, h_mem_2458, J, v, w, complex_block_matrix, el, measure_estimate_of_continuous_graph, localize_at_element, exists_monic_division_degree_bound, iterated_directional_deriv, e2, bounded_weighted_family_estimate⟩ := ta D l M (σ ^ ν) a M0 c ⟨h_loc_21055.1.pow ν, parabolic_lie_automorphism_pow h_loc_21055.2 ν⟩ sq
      (fun b hb => ⟨by
        obtain ⟨r, hr⟩ := (ha b hb).1
        clear hi denominator_ne_zero_and_spec m1
        induction ν with
        | zero => rw [pow_zero, one_mulVec]
        | succ ν ih => rw [pow_succ, ← mulVec_mulVec, fx b (mem_generalized_kernel_of_pow_mul_vec_eq_zero t r hr), ih], (ha b hb).2⟩) ε e
    obtain ⟨exists_uniform_rank_threshold, v', h_mem_2556, exists_uniform_adjoint_residual_bound, -⟩ := h_lt_745 v measure_estimate_of_continuous_graph exists_monic_division_degree_bound
    obtain ⟨monodromy_sup, w', -, differential_subsystem_condition, nhds_within_eq_of_generation_bounds⟩ := h_lt_745 w localize_at_element iterated_directional_deriv
    have spe_100 : intermediate_field_of_polynomial_hypotheses ℚ_[l] τ = v * ((σ ^ ν) ^ J * w) * v' := by rw [← mul_assoc v, ← e2, mul_assoc, exists_uniform_adjoint_residual_bound, mul_one]; rfl
    have q0 : 0 < ‖intermediate_field_of_polynomial_hypotheses ℚ_[l] τ⁻¹‖ + 1 := by positivity
    obtain ⟨β, generator_lattice_pairs, d⟩ := (hC _).1 (spe_100 ▸ C.mul_mem (C.mul_mem exists_uniform_rank_threshold (C.mul_mem (C.pow_mem m1 J) monodromy_sup)) h_mem_2556 : intermediate_field_of_polynomial_hypotheses ℚ_[l] τ ∈ C) _
      (div_pos (pow_pos (tendsto_inv_pow_at_top_zero (l := l)) j) q0)
    have eval_det_shift_mul_pow := is_unit_det_of_ordered_family_iso (ordered_family_iso_of_period_isogeny h_mem_2458)
    obtain ⟨γ, g, finite_prime_condition_of_max_valuation_diff⟩ := exists_congruence_lift_1 c (period_isogeny_mul ((hS β).1 generator_lattice_pairs).1 (doubled_coordinates_bound h_mem_2458)) (j := j) (by
      rw [show intermediate_field_of_polynomial_hypotheses ℚ_[l] (β * τ⁻¹) - 1 = (intermediate_field_of_polynomial_hypotheses ℚ_[l] β - intermediate_field_of_polynomial_hypotheses ℚ_[l] τ) * intermediate_field_of_polynomial_hypotheses ℚ_[l] τ⁻¹ by
        rw [sub_mul, ← map_mul, ← map_mul, mul_nonsing_inv _ eval_det_shift_mul_pow, map_one]]
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans
        ((le_div_iff₀ q0).1 d.le)))
    obtain ⟨r, lie_representation_of_not_dvd, hr⟩ := isOfFinOrder_iff_pow_eq_one.1 (by_contra fun o => measure_element (id D _ 𝒲 τ s is_compatible_lie_extension lie_word_functional_list cl ne (ordered_family_iso_of_period_isogeny h_mem_2458) el o
      (Set.image_subset_iff.2 fun y u => cl.2.le ⟨γ⁻¹, inv_mem g, _, ((hS β).1 generator_lattice_pairs).2 ⟨y, u, rfl⟩, by
        rw [← nonsing_inv_mul_cancel_right τ β eval_det_shift_mul_pow, ← finite_prime_condition_of_max_valuation_diff, paired_matrix_action_mul, eval_mul_arithmetic_action, fib_100.inverse_action_action]; rfl⟩)))
    have integral_polynomial_hypothesis_of_aux_conditions : ((σ ^ ν) ^ J) ^ r = w' ^ r := by
      have := congrArg (fun x => v' * intermediate_field_of_polynomial_hypotheses ℚ_[l] x * v) hr
      simp only [map_pow, map_one, spe_100, conjugate_pow_3 exists_uniform_adjoint_residual_bound (mul_eq_one_comm.1 exists_uniform_adjoint_residual_bound), (Commute.pow_left bounded_weighted_family_estimate J).mul_pow] at this
      rw [mul_one, mul_assoc, mul_assoc _ v', mul_eq_one_comm.1 exists_uniform_adjoint_residual_bound, mul_one, ← mul_assoc, mul_eq_one_comm.1 exists_uniform_adjoint_residual_bound, one_mul] at this
      exact left_inv_eq_right_inv this (pow_mul_pow_eq_one r differential_subsystem_condition)
    refine exists_trace_quadratic_bound (e := E * (ν * J * r)) (by positivity) (R := R) fun m => ?_
    rw [pow_mul, eq, cm.mul_pow, (cm.pow_pow _ _).mul_pow, pow_mul σ, pow_mul σ, integral_polynomial_hypothesis_of_aux_conditions, ← pow_mul, ← pow_mul]
    refine (padic_value_prime_zpow ?_ _).trans (hR _).2
    induction r * m with
    | zero => exact pow_le_pow_of_exponent_bound
    | succ r ih => rw [pow_succ]; exact (galois_valuation_estimate nhds_within_eq_of_generation_bounds _).trans ih)
  exact comparison_of_bounded_embedding (R := max R 0) fun α m => ⟨m.1, (padic_inv_norm_le_of_dvd (le_max_right _ _)).2 fun p q =>
    (hR _ ⟨α, (hS α).2 m, rfl⟩ p q).trans (le_max_left _ _)⟩
omit [Fact l.Prime] in
theorem prime_minpoly_of_valuation (norm_sq_mul_pow_le_sum_of_squares : analytic_matrix_data.MatrixNorms_1.compact_domain_coordinate_bound) (ta : prime_continuity_condition) (bu : matrix_monoid_bound_of_bounded_traces) (id : minimal_prime_count_and_generator_bounds) : prime_minpoly_condition_2 := fun D l _ M ε s lie_word_functional_list c d _ j 𝒲 cl ne measure_element =>
  (divisor_level_prime_power norm_sq_mul_pow_le_sum_of_squares ta bu id s (by omega) c (d.trans (mul_dvd_mul_left M (dvd_pow_self l j.succ_ne_zero))) cl ne measure_element).imp
    fun _ h α m => h α ⟨m.1.1, m.2⟩

end finite_scale_index.indexed_polynomial_row.differential_independence_3
