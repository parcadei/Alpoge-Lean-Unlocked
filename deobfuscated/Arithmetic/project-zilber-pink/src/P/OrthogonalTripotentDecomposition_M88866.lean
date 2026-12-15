import P.ZeroFreePolydiscIffRingBifiltration_M99213
import P.ExistsUniformValuationConstant_M51106

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.C
open Matrix Complex
open finite_scale_index (IntegralLieBracket ad scaled_mul_mem_filtration block_mem_lie_algebra_iff arithmeticAction_1)
open finite_scale_index.L (SurjectiveParabolicLieEndomorphism killing_det_ne_zero ad_zero_2 exists_congruent_lift_of_small_coordinates lift_mul_inv_and_inv_mul transpose_mul_form_mul_eq_1)
variable {n : ℕ} {L : IntegralLieBracket n} {J₀ J : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {k : ℕ}

variable (L J₀ Γ) in
structure OrthogonalTripotentDecomposition {d : ℕ} (k : ℕ) (f : (Fin n → Fin d → ℂ) → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ J, absolute_value_profile_condition L J₀ J B}
  wt : ∀ J B, absolute_value_profile_condition L J₀ J B → ∀ g : Matrix (Fin d) (Fin d) ℂ, g.det ≠ 0 → f (of B * g :) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ J B, absolute_value_profile_condition L J₀ J B → f (exists_congruent_lift_of_small_coordinates ℂ γ * of B :) = f B
  bdd : ∃ C : ℝ, ∀ J B, absolute_value_profile_condition L J₀ J B → ‖f B‖ ^ 2 * ‖((of B)ᴴ * scaled_mul_mem_filtration L ℂ * of B).det‖ ^ k ≤ C
variable (L J₀ Γ) in
def exists_local_analytic_test (d : ℕ) : Set ((Fin n → ℝ) → ℂ) := {F | ∃ (k : ℕ) (f : (Fin n → Fin d → ℂ) → ℂ), OrthogonalTripotentDecomposition L J₀ Γ k f ∧
  ∀ J ∈ finite_scale_index.prime_quotient_substitution_relations L J₀, F J = 0 ↔ ∀ B, absolute_value_profile_condition L J₀ J B → f B = 0}

theorem mollified_local_test_estimate : finite_scale_index.Closed_1 L J₀ Γ = is_admissible_matrix.Closed_1 (finite_scale_index.prime_quotient_substitution_relations L J₀) (exists_local_analytic_test L J₀ Γ (finite_scale_index.mollify_support_and_fderiv L J₀)) := by
  classical
  ext W
  constructor
  · rintro ⟨T, t, rfl⟩
    refine ⟨(fun f J => if ∀ B, absolute_value_profile_condition L J₀ J B → f B = 0 then 0 else 1) '' T, ?_, Set.ext fun J => and_congr_right fun _ => ?_⟩
    · rintro _ ⟨f, m, rfl⟩
      obtain ⟨k, a, b, c, d⟩ := t f m
      exact ⟨k, f, ⟨a, b, c, d⟩, fun J _ => by simp⟩
    · rw [Set.forall_mem_image]
      exact forall₂_congr fun f _ => show (∀ B, absolute_value_profile_condition L J₀ J B → f B = 0) ↔ _ by simp
  · rintro ⟨T, t, rfl⟩
    refine ⟨{f | (∃ k, finite_scale_index.IsForm_1 L J₀ Γ k f) ∧ ∃ F ∈ T, ∀ J ∈ finite_scale_index.prime_quotient_substitution_relations L J₀, F J = 0 ↔ ∀ B, absolute_value_profile_condition L J₀ J B → f B = 0},
      fun f m => m.1, Set.ext fun J => and_congr_right fun j => ⟨fun e f ⟨_, F, p, q⟩ => (q J j).1 (e F p), fun e F p => ?_⟩⟩
    obtain ⟨k, f, ⟨a, b, c, d⟩, q⟩ := t p
    exact (q J j).2 (e f ⟨⟨k, a, b, c, d⟩, F, p, q⟩)

theorem analytic_at_matrix_mul_entry {d : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (s : Set (Fin n → Fin d → ℂ)) :
    AnalyticOn ℂ (fun B : Fin n → Fin d → ℂ => (fun i j => (M * of B) i j : Fin n → Fin d → ℂ)) s :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := Fin n → Fin d → ℂ) (F' := Fin n → Fin d → ℂ)
    { toFun := fun B i j => (M * of B) i j
      map_add' := fun a b => Matrix.mul_add M (of a) (of b)
      map_smul' := fun c a => Matrix.mul_smul M c (of a) }).analyticOn s

theorem exists_common_coordinate_indexing (μ₀ : Fin n → ℂ) (f : DifferentialGeneratingSystem (approximation_of_integral L) μ₀ → ℂ) (s : Fin n → ℂ) (hs : s ∈ transfer_invariant_valuation_predicate L 0 ℂ 2) (B : DifferentialGeneratingSystem (approximation_of_integral L) μ₀) :
    f ((1 + ad L ℂ s)ᵀ * of B :) = is_admissible_matrix.eval_product_coeff_relation (derivation_valuation_bound_mono ℂ 0 ⬝ᵥ s) * f B := by
  rw [valuation_predicate_eq_power_sum two_ne_zero hs, ad_zero_2, add_zero, transpose_one, Matrix.one_mul, dotProduct_zero, is_admissible_matrix.eval_product_coeff_relation, mul_zero, exp_zero, one_mul]
  rfl

theorem weighted_quotient_sum_identity {μ₀ : Fin n → ℂ} {s : Finset (Fin n → ℚ)} {f : (Fin n → ℚ) → DifferentialGeneratingSystem (approximation_of_integral L) μ₀ → ℂ}
    (h : ∀ χ ∈ s, IsForm_1 (approximation_of_integral L) μ₀ Γ k χ (f χ)) : IsForm_1 (approximation_of_integral L) μ₀ Γ k 0 fun B => ∑ χ ∈ s, f χ B where
  holo := Finset.analyticOn_fun_sum s fun χ m => (h χ m).holo
  wt μ B b g e := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun χ m => (h χ m).wt μ B b g e
  inv γ c μ B b := Finset.sum_congr rfl fun χ m => (h χ m).inv γ c μ B b
  index t ht _ B _ := exists_common_coordinate_indexing μ₀ (fun B => ∑ χ ∈ s, f χ B) t ht B
  bdd μ B b := by
    choose! C c using fun χ m => (h χ m).bdd μ B b
    exact ⟨∑ χ ∈ s, C χ, fun a p => (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ m => c χ m a p)⟩

theorem vanishing_on_profiles_iff (h : J₀ ∈ finite_scale_index.homogeneous_system_of_integral_extension L) {d : ℕ} (hd : d = finite_scale_index.mollify_support_and_fderiv L J₀) {f : (Fin n → Fin d → ℂ) → ℂ} (m : OrthogonalTripotentDecomposition L J₀ Γ k f)
    {F : Fin n → Fin d → ℂ} (p : absolute_value_profile_condition L J₀ J F) : (∀ B, absolute_value_profile_condition L J₀ J B → f B = 0) ↔ f F = 0 := by
  refine ⟨fun e => e F p, fun e B q => ?_⟩
  obtain ⟨B₀, b, c⟩ := frames h hd p.1
  obtain ⟨-, u, u1, mem_subfield_of_algebraic_sequence⟩ := c F p
  obtain ⟨-, v, v1, v2⟩ := c B q
  have e1 : f F * u.det ^ k = f B₀ := (congrArg (fun x => f x * u.det ^ k) mem_subfield_of_algebraic_sequence).trans (m.wt J B₀ b u u1)
  have e2 : f B * v.det ^ k = f B₀ := (congrArg (fun x => f x * v.det ^ k) v2).trans (m.wt J B₀ b v v1)
  rw [← e1, e, zero_mul] at e2
  exact (mul_eq_zero.1 e2).resolve_right (pow_ne_zero _ v1)

theorem coordinate_map_equivariant (γ : GL (Fin n) ℤ) : (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = exists_congruent_lift_of_small_coordinates ℂ γ := Matrix.ext fun _ _ => ofReal_intCast _

theorem up (h : J₀ ∈ finite_scale_index.homogeneous_system_of_integral_extension L) (ar : ∀ γ ∈ Γ, finite_scale_index.real_matrix_condition L J₀ γ) {f : DifferentialGeneratingSystem (approximation_of_integral L) (normalized_coordinate_ratio J₀) → ℂ} (m : OrthogonalTripotentDecomposition L J₀ Γ k f) :
    IsForm_1 (approximation_of_integral L) (normalized_coordinate_ratio J₀) Γ k 0 fun B => f fun i j => ((scaled_mul_mem_filtration L ℂ)⁻¹ * of B) i j := by
  have c : ∀ F : Matrix (Fin n) (Fin (mollify_support_and_fderiv (approximation_of_integral L) (normalized_coordinate_ratio J₀))) ℂ, (scaled_mul_mem_filtration L ℂ)⁻¹ * (scaled_mul_mem_filtration L ℂ * F) = F := fun F =>
    nonsing_inv_mul_cancel_left _ F (killing_det_ne_zero (R := ℂ) h).isUnit
  refine ⟨m.holo.comp (analytic_at_matrix_mul_entry _ _) ?_, fun μ B b g e => ?_, fun γ g μ B b => ?_,
    fun s hs _ B _ => exists_common_coordinate_indexing _ (fun B => f fun i j => ((scaled_mul_mem_filtration L ℂ)⁻¹ * of B) i j) s hs B, fun μ B b => ?_⟩
  · rintro B ⟨μ, b⟩
    obtain ⟨J, F, p, rfl, rfl⟩ := exists_profile_system h b
    exact ⟨J, show absolute_value_profile_condition L J₀ J ((scaled_mul_mem_filtration L ℂ)⁻¹ * (scaled_mul_mem_filtration L ℂ * of F) :) by rwa [c]⟩
  all_goals obtain ⟨J, F, p, rfl, rfl⟩ := exists_profile_system h b
  · show f ((scaled_mul_mem_filtration L ℂ)⁻¹ * (scaled_mul_mem_filtration L ℂ * of F * g) :) * _ = f ((scaled_mul_mem_filtration L ℂ)⁻¹ * (scaled_mul_mem_filtration L ℂ * of F) :)
    rw [Matrix.mul_assoc, c, c]
    exact m.wt J F p g e
  · obtain ⟨J', F', p', -, e1, e2, -⟩ := exists_transformed_coordinate_family h ((real_matrix_condition_iff h).2 (ar γ g)) p
    rw [coordinate_map_equivariant] at e1 e2
    show f ((scaled_mul_mem_filtration L ℂ)⁻¹ * ((exists_congruent_lift_of_small_coordinates ℂ γ)ᵀ * (scaled_mul_mem_filtration L ℂ * of F)) :) = f ((scaled_mul_mem_filtration L ℂ)⁻¹ * (scaled_mul_mem_filtration L ℂ * of F) :)
    rw [e2, c, c, e1]
    exact (m.inv γ g J' F' p').symm
  · obtain ⟨C, q⟩ := m.bdd
    obtain ⟨B₀, -, r⟩ := frames h (adjoint_intertwining_criterion h) p.1
    have r := pow_pos (norm_pos_iff.2 (r F p).1) k
    refine ⟨√(C / ‖((of F)ᴴ * scaled_mul_mem_filtration L ℂ * of F).det‖ ^ k), fun a u => Real.le_sqrt_of_sq_le ((le_div_iff₀ r).2 ?_)⟩
    obtain ⟨J', F', p', -, -, e2, spe_100⟩ := exists_transformed_coordinate_family h u p
    show ‖f ((scaled_mul_mem_filtration L ℂ)⁻¹ * ((a.map ofReal)ᵀ * (scaled_mul_mem_filtration L ℂ * of F)) :)‖ ^ 2 * _ ≤ C
    rw [e2, c, spe_100]
    exact q J' F' p'

theorem exists_prime_le_of_derivative_det_not_mem (h : J₀ ∈ finite_scale_index.homogeneous_system_of_integral_extension L) (ar : ∀ γ ∈ Γ, finite_scale_index.real_matrix_condition L J₀ γ) {f : DifferentialGeneratingSystem (approximation_of_integral L) (normalized_coordinate_ratio J₀) → ℂ}
    (m : IsForm_1 (approximation_of_integral L) (normalized_coordinate_ratio J₀) Γ k 0 f) : OrthogonalTripotentDecomposition L J₀ Γ k fun F => f fun i j => (scaled_mul_mem_filtration L ℂ * of F) i j := by
  refine ⟨m.holo.comp (analytic_at_matrix_mul_entry _ _) fun F ⟨J, p⟩ => ⟨_, (pairing_condition_iff_profile h F).2 p⟩, fun J F p g e => ?_, fun γ g J F p => ?_, ?_⟩
  · show f (scaled_mul_mem_filtration L ℂ * (of F * g) :) * _ = _
    rw [← Matrix.mul_assoc]
    exact m.wt _ _ ((pairing_condition_iff_profile h F).2 p) g e
  · refine Eq.trans (congrArg f ?_) (m.inv γ⁻¹ (inv_mem g) _ _ ((pairing_condition_iff_profile h F).2 p))
    show scaled_mul_mem_filtration L ℂ * (exists_congruent_lift_of_small_coordinates ℂ γ * of F) = (exists_congruent_lift_of_small_coordinates ℂ γ⁻¹)ᵀ * (scaled_mul_mem_filtration L ℂ * of F)
    conv_lhs => rw [← transpose_mul_form_mul_eq_1 (ar _ (inv_mem g))]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (exists_congruent_lift_of_small_coordinates ℂ γ⁻¹), (lift_mul_inv_and_inv_mul γ).2, Matrix.one_mul, Matrix.mul_assoc]
  · obtain ⟨B₀, b, c⟩ := frames h (adjoint_intertwining_criterion h) (mem_connectedComponentIn h)
    obtain ⟨C, q⟩ := m.bdd _ _ ((pairing_condition_iff_profile h B₀).2 b)
    refine ⟨C ^ 2 * ‖((of B₀)ᴴ * scaled_mul_mem_filtration L ℂ * of B₀).det‖ ^ k, fun J F p => ?_⟩
    obtain ⟨a, u, e⟩ := trans h p.1
    obtain ⟨J', F', p', e0, -, e2, spe_100⟩ := exists_transformed_coordinate_family h u b
    obtain rfl : J' = J := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u.1.isUnit) (e0.trans e.symm)
    obtain ⟨B, -, r⟩ := frames h (adjoint_intertwining_criterion h) p.1
    obtain ⟨-, v, v1, v2⟩ := r F p
    obtain ⟨-, w, tez_100, twm_100⟩ := r F' p'
    have z : of F = of F' * (w⁻¹ * v) := by rw [v2, twm_100, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ tez_100.isUnit]
    have map_zeta_ratio_inv_action : (w⁻¹ * v).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero (isUnit_nonsing_inv_det _ tez_100.isUnit).ne_zero v1
    generalize w⁻¹ * v = t at z map_zeta_ratio_inv_action
    have y := m.wt _ _ ((pairing_condition_iff_profile h F').2 p') t map_zeta_ratio_inv_action
    have x := q a u
    change ‖f ((a.map ofReal)ᵀ * (scaled_mul_mem_filtration L ℂ * of B₀) :)‖ ≤ C at x
    change f (scaled_mul_mem_filtration L ℂ * of F' * t :) * _ = f (scaled_mul_mem_filtration L ℂ * of F' :) at y
    rw [e2, ← y, Matrix.mul_assoc, ← z, norm_mul, norm_pow] at x
    show ‖f (scaled_mul_mem_filtration L ℂ * of F :)‖ ^ 2 * _ ≤ _
    generalize ‖f (scaled_mul_mem_filtration L ℂ * of F :)‖ = N, norm_nonneg (f (scaled_mul_mem_filtration L ℂ * of F :)) = hN at x ⊢
    rw [spe_100, z, Sym_100.MatrixDifferential.sum_100, mul_pow, ← mul_assoc, ← pow_mul, mul_comm 2 k, pow_mul, ← mul_pow]
    gcongr

theorem span_maximal_ideal_iff (U : Set (Fin n → ℚ)) :
    normalized_coordinate_ratio J ∈ is_admissible_matrix.rational_span ℂ U ↔ J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' U) := by
  refine ⟨fun m => ?_, fun m => Submodule.smul_mem _ (-I) (x := block_mem_lie_algebra_iff J) ?_⟩
  · rw [← recover_normalized_coordinates_1 J, ← one_smul ℂ (normalized_coordinate_ratio J)]
    generalize normalized_coordinate_ratio J = z at m
    generalize (1 : ℂ) = c
    induction m using Submodule.span_induction generalizing c with
    | mem x p =>
      obtain ⟨x, p, rfl⟩ := p
      convert Submodule.smul_mem _ (-c.im) (Submodule.subset_span (Set.mem_image_of_mem _ p)) using 1
      funext i; simp [zero_free_polydisc_iff_ring_bifiltration]
    | zero => convert Submodule.zero_mem _; funext i; simp [zero_free_polydisc_iff_ring_bifiltration]
    | add x y _ _ p q => convert Submodule.add_mem _ (p c) (q c) using 1; funext i; simp [zero_free_polydisc_iff_ring_bifiltration]; ring
    | smul a x _ p => rw [smul_smul]; exact p _
  · induction m using Submodule.span_induction with
    | mem x p =>
      obtain ⟨x, p, rfl⟩ := p
      exact Submodule.subset_span ⟨x, p, funext fun i => by simp [block_mem_lie_algebra_iff]⟩
    | zero => convert Submodule.zero_mem _; funext i; simp [block_mem_lie_algebra_iff]
    | add x y _ _ p q => convert Submodule.add_mem _ p q using 1; funext i; simp [block_mem_lie_algebra_iff]
    | smul a x _ p => convert Submodule.smul_mem _ (a : ℂ) p using 1; funext i; simp [block_mem_lie_algebra_iff]

theorem equiv_iff_entrywise_congruent {J' : Fin n → ℝ} : Eqv (approximation_of_integral L) Γ (normalized_coordinate_ratio J) (normalized_coordinate_ratio J') ↔ ∃ γ ∈ Γ, J' = arithmeticAction_1 γ J := by
  have e : ∀ γ : GL (Fin n) ℤ, (γ.1.map (Int.cast : ℤ → ℂ) * (1 + ad L ℂ 0)) *ᵥ normalized_coordinate_ratio J = normalized_coordinate_ratio (arithmeticAction_1 γ J) := fun γ => by
    rw [ad_zero_2, add_zero, mul_one, arithmeticAction_1, ← complexification_commutes_with_matrix_action, coordinate_map_equivariant]
  refine exists_congr fun γ => and_congr_right fun _ => ⟨fun ⟨s, m, p⟩ => ?_, fun p => ⟨0, zero_mem _, p ▸ (e γ).symm⟩⟩
  obtain rfl : s = 0 := by
    refine (Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ m)
    rintro _ ⟨x, p, rfl⟩
    obtain rfl : x = 0 := p
    exact funext fun i => Rat.cast_zero
  exact normalized_coordinate_ratio_injective (p.trans (e γ))

theorem complex_matrix_condition_15 : matrix_differential_to_finite_scale_index := fun H n L J₀ Γ h ar => by
  have z := H n (approximation_of_integral L) (normalized_coordinate_ratio J₀) Γ (neg_imaginary_smul_mem L J₀ h) ⟨fun γ g => (real_matrix_condition_iff h).2 (ar.1 γ g),
    ar.2.imp fun T t => ⟨t.1, fun γ g => t.2 γ ((real_matrix_condition_iff h).1 g)⟩⟩
  have mp : Set.MapsTo normalized_coordinate_ratio (finite_scale_index.prime_quotient_substitution_relations L J₀) (ArithmeticMatrix.prime_quotient_substitution_relations (approximation_of_integral L) (normalized_coordinate_ratio J₀)) := fun J j => (period_mem_substitution_relations h).2 j
  have ac : ∀ γ ∈ Γ, ∀ J ∈ finite_scale_index.prime_quotient_substitution_relations L J₀, arithmeticAction_1 γ J ∈ finite_scale_index.prime_quotient_substitution_relations L J₀ := fun γ g J j => (ar.1 γ g).2.le ⟨J, j, rfl⟩
  have exi_145 : ∀ U, exists_uniform_specialization_bounds (approximation_of_integral L) (normalized_coordinate_ratio J₀) U = normalized_coordinate_ratio '' finite_scale_index.exists_uniform_specialization_bounds L J₀ U := fun U => Set.ext fun μ =>
    ⟨fun m => by
      obtain ⟨J, j, rfl⟩ := (map_mem_valuation_subring_iff h).le m.1
      exact ⟨J, ⟨j, (span_maximal_ideal_iff _).1 m.2⟩, rfl⟩, by
      rintro ⟨J, j, rfl⟩
      exact ⟨mp j.1, (span_maximal_ideal_iff _).2 j.2⟩⟩
  have hl : ∀ U, {J | ∃ γ ∈ Γ, ∃ J' ∈ finite_scale_index.exists_uniform_specialization_bounds L J₀ U, J = arithmeticAction_1 γ J'} =
      finite_scale_index.prime_quotient_substitution_relations L J₀ ∩ normalized_coordinate_ratio ⁻¹' is_admissible_matrix.exists_bounded_galois_extension (Eqv (approximation_of_integral L) Γ) (exists_uniform_specialization_bounds (approximation_of_integral L) (normalized_coordinate_ratio J₀) U) := fun U => Set.ext fun J => by
    rw [exi_145]
    constructor
    · rintro ⟨γ, g, J', j, rfl⟩
      exact ⟨ac γ g J' j.1, _, ⟨J', j, rfl⟩, equiv_iff_entrywise_congruent.2 ⟨γ, g, rfl⟩⟩
    · rintro ⟨-, _, ⟨J', j, rfl⟩, e⟩
      obtain ⟨γ, g, e⟩ := equiv_iff_entrywise_congruent.1 e
      exact ⟨γ, g, J', j, e⟩
  replace z := transfer_of_closed_preimages (𝓕 := exists_local_analytic_test L J₀ Γ (mollify_support_and_fderiv (approximation_of_integral L) (normalized_coordinate_ratio J₀))) (S := finite_scale_index.dyadic_derivation_condition L J₀ Γ) (R := fun p q => ∃ γ ∈ Γ, q = arithmeticAction_1 γ p)
    (𝓖 := filtered_piece_le_homogeneous_image (approximation_of_integral L) (normalized_coordinate_ratio J₀) Γ) (T := dyadic_derivation_condition (approximation_of_integral L) (normalized_coordinate_ratio J₀) Γ) (R' := Eqv (approximation_of_integral L) Γ) (map_mem_valuation_subring_iff h).symm
    (exists_uniform_arithmetic_bound_1 mp fun F ⟨k, s, f, a, b⟩ => ⟨F ∘ normalized_coordinate_ratio, ⟨k, _, exists_prime_le_of_derivative_det_not_mem h ar.1 (weighted_quotient_sum_identity fun χ m => (a χ m).1), fun J j => by
      obtain ⟨B, p, -⟩ := frames h (adjoint_intertwining_criterion h) j
      exact ⟨fun e B p => (b _ _ ((pairing_condition_iff_profile h B).2 p)).1 e, fun e => (b _ _ ((pairing_condition_iff_profile h B).2 p)).2 (e B p)⟩⟩,
      fun _ _ => Iff.rfl⟩)
    (exists_uniform_valuation_constant_1 mp fun F ⟨k, f, a, b⟩ => ⟨F ∘ zero_free_polydisc_iff_ring_bifiltration, ⟨k, {0}, fun _ B => f fun i j => ((scaled_mul_mem_filtration L ℂ)⁻¹ * of B) i j, fun χ m => by
      rw [Finset.mem_singleton.1 m]
      exact ⟨up h ar.1 a, fun χ' m' x _ => by rw [Finset.mem_singleton.1 m']⟩, fun μ B p => by
      obtain ⟨J, E, q, rfl, rfl⟩ := exists_profile_system h p
      rw [Finset.sum_singleton, Function.comp_apply, recover_normalized_coordinates_1, b J q.1, vanishing_on_profiles_iff h (adjoint_intertwining_criterion h) a q]
      show _ ↔ f ((scaled_mul_mem_filtration L ℂ)⁻¹ * (scaled_mul_mem_filtration L ℂ * of E) :) = 0
      rw [nonsing_inv_mul_cancel_left _ _ (killing_det_ne_zero (R := ℂ) h).isUnit]
      rfl⟩, fun J _ => by rw [Function.comp_apply, recover_normalized_coordinates_1]⟩)
    (fun W => ⟨fun ⟨U, a, b, c⟩ => ⟨_, ⟨U, a, bot_le, exi_145 U ▸ b.image _, rfl⟩, c.trans (hl U)⟩,
      fun ⟨_, ⟨U, a, _, b, c⟩, e⟩ => ⟨U, a, (exi_145 U ▸ b).of_image, by rw [e, c, hl]⟩⟩)
    (fun p hp q => ⟨fun ⟨γ, g, e⟩ => ⟨e ▸ ac γ g p hp, equiv_iff_entrywise_congruent.2 ⟨γ, g, e⟩⟩, fun e => equiv_iff_entrywise_congruent.1 e.2⟩) z
  rw [show Module.finrank ℚ (approximation_of_integral L).u = 0 from finrank_bot ℚ _, Nat.sub_zero, adjoint_intertwining_criterion h] at z
  unfold finite_scale_index.search_procedure_spec finite_scale_index.matrix_differential_condition_5 finite_scale_index.coordinate_triple_condition finite_scale_index.domain_pair_condition finite_scale_index.local_derivation_defect finite_scale_index.dim finite_scale_index.exists_convex_interpolation_data finite_scale_index.matrix_domain_condition
  rw [mollified_local_test_estimate]
  refine ⟨⟨fun x hx => ?_, z.1.2.2⟩, z.2⟩
  have := z.1.1 x hx
  rwa [show is_admissible_matrix.exists_bounded_galois_extension (fun p q => ∃ γ ∈ Γ, q = arithmeticAction_1 γ p) {x} = {q | ∃ γ ∈ Γ, q = arithmeticAction_1 γ x} from
    Set.ext fun _ => exists_eq_left] at this
end ArithmeticMatrix.C
