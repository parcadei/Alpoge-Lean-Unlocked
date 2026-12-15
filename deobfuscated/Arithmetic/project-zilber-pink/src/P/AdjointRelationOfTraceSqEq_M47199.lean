import P.IntermediateFieldOfPolynomialHypothese_M13989
import P.EtaleSolutionProductRatio_M44064
import P.ExpMulExpNeg_M62028
import P.FgAdjoinAndIsTranscendenceBasis_M67993

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace finite_scale_index.monomial_parameter_count_condition.K
open Matrix Polynomial finite_scale_index.L
open Lie (exists_integral_commutator_expansion ProductFieldAutomorphism)
open NormedSpace (exp)
variable {D : IsHypersurfacePresentation} {x x' y h Z : complex_coordinate_condition D.n ℂ} {g g' P P' : transform_compatible D.n ℂ}

theorem exists_nonzero_specialized_relation {c : ℂ} (e : ad D.L ℂ x *ᵥ Z = c • Z) : ad D.L ℂ x * ad D.L ℂ Z = ad D.L ℂ Z * (ad D.L ℂ x + c • 1) := by
  rw [mul_add, mul_smul_comm, mul_one, ← ad_smul_of_comm_ring, ← e, ad_mul_vec_eq_commutator, add_sub_cancel]
theorem adjoint_annihilator_products_zero (a : assemble_complex_blocks D.L x) (e : ad D.L ℂ x *ᵥ Z = Z) :
    ad D.L ℂ Z ^ 3 = 0 ∧ ad D.L ℂ Z * exi_101 (ad D.L ℂ x) = 0 ∧ exi_101 (-ad D.L ℂ x) * ad D.L ℂ Z = 0 :=
  mem_of_coordinate_extension a (by simpa using exists_nonzero_specialized_relation (c := 1) (e.trans (one_smul _ _).symm))
theorem complex_blocks_neg (a : assemble_complex_blocks D.L x) : assemble_complex_blocks D.L (-x) := by rw [assemble_complex_blocks, ad_neg_2]; exact polynomial_family_relation_of_det_bound a
theorem affine_relation_arithmetic_action (a : SurjectiveParabolicLieEndomorphism D.L g) (e : g * g' = 1) (j : ℕ) : ad D.L ℂ (g *ᵥ x) ^ j = g * ad D.L ℂ x ^ j * g' :=
  (congrArg (· ^ j) (a.adjoint_matrix_eq e x)).trans (Units.conj_pow ⟨g, g', e, mul_eq_one_comm.1 e⟩ _ j)
theorem adjoint_trace_square_invariant (a : SurjectiveParabolicLieEndomorphism D.L g) (e : g * g' = 1) :
    (assemble_complex_blocks D.L x → assemble_complex_blocks D.L (g *ᵥ x)) ∧ (ad D.L ℂ (g *ᵥ x) ^ 2).trace = (ad D.L ℂ x ^ 2).trace :=
  ⟨fun b => (affine_relation_arithmetic_action a e 3).trans (by rw [b, a.adjoint_matrix_eq e]), by rw [affine_relation_arithmetic_action a e, trace_mul_cycle, mul_eq_one_comm.1 e, one_mul]⟩
theorem quadratic_exp_mul_neg (e : ad D.L ℂ Z ^ 3 = 0) : D.e2 Z * D.e2 (-Z) = 1 := by
  have : ad D.L ℂ Z * (ad D.L ℂ Z * ad D.L ℂ Z) = 0 := (pow_three _).symm.trans e
  simp only [IsHypersurfacePresentation.e2, ad_neg_2, mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, sq, mul_assoc, this, mul_one,
    one_mul, mul_zero]
  module
theorem aeval_preserves_congruence (a : assemble_complex_blocks D.L x) (e : exists_integral_commutator_expansion D.L ℂ x y = y - x ∨ exists_integral_commutator_expansion D.L ℂ x y = x - y) :
    ∃ Z, (Z = x - y ∨ Z = y - x) ∧ ad D.L ℂ Z ^ 3 = 0 ∧ y = D.e2 Z *ᵥ x := by
  have k : ∀ Z (c : ℂ), ad D.L ℂ x *ᵥ Z = c • Z → D.e2 Z *ᵥ x = x - c • Z := fun Z c b => by
    simp only [IsHypersurfacePresentation.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap Z x, b, mulVec_neg, mulVec_smul, ad_mul_vec_self_1,
      smul_zero, neg_zero, add_zero, sub_eq_add_neg]
  unfold exists_integral_commutator_expansion at e
  rcases e with e | e
  · have : ad D.L ℂ x *ᵥ (x - y) = x - y := by rw [mulVec_sub, ad_mul_vec_self_1, e, zero_sub, neg_sub]
    exact ⟨_, .inl rfl, (adjoint_annihilator_products_zero a this).1, by rw [k _ 1 (by rwa [one_smul]), one_smul, sub_sub_cancel]⟩
  have : ad D.L ℂ x *ᵥ (y - x) = -(y - x) := by rw [mulVec_sub, ad_mul_vec_self_1, e, sub_zero, neg_sub]
  exact ⟨_, .inr rfl, (adjoint_annihilator_products_zero (complex_blocks_neg a) (by rw [ad_neg_2, neg_mulVec, this, neg_neg])).1, by
    rw [k _ (-1) (by rwa [neg_one_smul]), neg_one_smul, sub_neg_eq_add, add_sub_cancel]⟩
theorem exists_equal_ad_square_trace (c : RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) x x') (a : assemble_complex_blocks D.L x) : assemble_complex_blocks D.L x' ∧ (ad D.L ℂ x' ^ 2).trace = (ad D.L ℂ x ^ 2).trace := by
  induction c with
  | refl => exact ⟨a, rfl⟩
  | tail _ e i =>
    obtain ⟨Z, -, b, rfl⟩ := aeval_preserves_congruence i.1 e
    exact (adjoint_trace_square_invariant (parabolic_automorphism_of_ad b) (quadratic_exp_mul_neg b)).imp (· i.1) (·.trans i.2)
theorem rational_and_local_matrix_data_symm (c : RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) x x') : RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) x' x := by
  induction c with
  | refl => exact .refl
  | tail _ e i => exact .head (e.imp (fun e => (ad_mul_vec_eq_neg_swap _ _).trans ((congrArg _ e).trans (neg_sub _ _)))
      fun e => (ad_mul_vec_eq_neg_swap _ _).trans ((congrArg _ e).trans (neg_sub _ _))) i
theorem rational_local_data_map {V W : Type} [Sub V] [Sub W] {B : V → V → V} {B' : W → W → W} (f : V → W) (φ : V → W) (s : ∀ a b, f a - f b = φ (a - b))
    (b : ∀ a b, B' (f a) (f b) = φ (B a b)) {x y : V} (c : RationalAndLocalMatrixData B x y) : RationalAndLocalMatrixData B' (f x) (f y) :=
  c.lift f fun _ _ e => by rw [Function.onFun, b, s, s]; exact e.imp (congrArg φ) (congrArg φ)
theorem rational_local_data_mul_vec (a : SurjectiveParabolicLieEndomorphism D.L g) (c : RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) x y) : RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) (g *ᵥ x) (g *ᵥ y) :=
  rational_local_data_map _ _ (fun _ _ => (mulVec_sub _ _ _).symm) (fun _ _ => (a.exists_integral_commutator_expansion _ _).symm) c
theorem local_matrix_data_neg (c : RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) x y) : RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) (-x) (-y) := c.lift (- ·) fun _ _ e => by
  simpa only [Function.onFun, exists_integral_commutator_expansion, ad_neg_2, neg_mulVec, mulVec_neg, neg_neg, neg_sub_neg] using e.symm
theorem exists_spanning_families_of_power_bound (x : complex_coordinate_condition D.n ℂ) : (exi_101 (ad D.L ℂ x))ᵀ * scaled_mul_mem_filtration D.L ℂ = scaled_mul_mem_filtration D.L ℂ * exi_101 (-ad D.L ℂ x) :=
  .trans (by rw [exi_101, exi_101, transpose_smul, transpose_add, transpose_pow]) (matrix_function_intertwines ((transpose_ad_mul_eq_neg_mul_ad x).trans (mul_neg _ _).symm))

theorem adj_100 (a : assemble_complex_blocks D.L x) (a' : assemble_complex_blocks D.L x') (t : (ad D.L ℂ x ^ 2).trace = (ad D.L ℂ x' ^ 2).trace) {S : transform_compatible D.n ℂ}
    (s : exi_101 (ad D.L ℂ x') = S * (exi_101 (ad D.L ℂ x) * exi_101 (ad D.L ℂ x'))) : RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) x x' := by
  have u := (isUnit_iff_isUnit_det _).2 (killing_det_ne_zero (R := ℂ) D.mem).isUnit
  obtain ⟨w, e⟩ := mulVec_surjective_iff_isUnit.2 u (Sᵀ *ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ x)
  obtain ⟨ξ, e1, e2⟩ : ∃ ξ, ad D.L ℂ (-x) *ᵥ ξ = ξ ∧ exi_101 (-ad D.L ℂ x') *ᵥ (x - ξ) = 0 := by
    refine ⟨exi_101 (-ad D.L ℂ x) *ᵥ w, by rw [ad_neg_2, mulVec_mulVec, mul_fixed_projector (polynomial_family_relation_of_det_bound a)], mulVec_injective_iff_isUnit.2 u ?_⟩
    rw [mulVec_zero, mulVec_mulVec, ← exists_spanning_families_of_power_bound, mulVec_sub, mulVec_mulVec, mul_assoc, ← exists_spanning_families_of_power_bound, ← mul_assoc, ← mulVec_mulVec w, e,
      mulVec_mulVec, ← transpose_mul, ← transpose_mul, ← s, mulVec_mulVec, sub_self]
  have p := (adjoint_annihilator_products_zero (complex_blocks_neg a) e1).2.2
  rw [ad_neg_2, neg_neg] at p
  rw [ad_neg_2, neg_mulVec, neg_eq_iff_eq_neg] at e1
  have c1 : RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) x (x - ξ) := .single (.inr (by rw [exists_integral_commutator_expansion, mulVec_sub, ad_mul_vec_self_1, e1]; simp))
  replace p : exi_101 (ad D.L ℂ x) * ad D.L ℂ (x - ξ) = exi_101 (ad D.L ℂ x) := by rw [ad_sub_1, mul_sub, p, sub_zero, annihilator_mul_fixed a]
  generalize x - ξ = y at e2 c1 p
  obtain ⟨Z, z⟩ : ∃ Z, exi_101 (ad D.L ℂ x') *ᵥ y = Z := ⟨_, rfl⟩
  have map_zeta_ratio_inv_action : ad D.L ℂ x' *ᵥ Z = Z := by rw [← z, mulVec_mulVec, mul_fixed_projector a']
  have cm := exists_nonzero_specialized_relation (x := x') (Z := y - Z) (c := 0) (by
    rw [mulVec_sub, map_zeta_ratio_inv_action, ← positive_part_sub_negative_part (ad D.L ℂ x'), sub_mulVec, e2, z, sub_zero, sub_self, zero_smul])
  rw [zero_smul, add_zero] at cm
  have q : ad D.L ℂ (y - Z) * exi_101 (ad D.L ℂ x') = ad D.L ℂ y * exi_101 (ad D.L ℂ x') := by rw [ad_sub_1, sub_mul, (adjoint_annihilator_products_zero a' map_zeta_ratio_inv_action).2.1, sub_zero]
  have bracket_quadratic_form_le : exi_101 (ad D.L ℂ x') * ad D.L ℂ (y - Z) = exi_101 (ad D.L ℂ x') := (congrArg (· * _) s).trans (by
    rw [mul_assoc, mul_assoc, matrix_function_intertwines cm, q, ← mul_assoc (exi_101 _), p, ← s])
  have c2 : RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) x (y - Z) := c1.tail (.inl (by
    rw [exists_integral_commutator_expansion, mulVec_sub, ad_mul_vec_self_1, ← congrArg (_ *ᵥ ·) z, mulVec_mulVec, ← q, ← matrix_function_intertwines cm, bracket_quadratic_form_le, z]; simp))
  obtain ⟨b, t'⟩ := exists_equal_ad_square_trace c2 a
  have definable_formula_exists_arrays : ad D.L ℂ (y - Z) * exi_101 (-ad D.L ℂ x') = -exi_101 (-ad D.L ℂ x') := u.mul_left_cancel (by
    rw [← mul_assoc, neg_eq_iff_eq_neg.1 (transpose_ad_mul_eq_neg_mul_ad (L := D.L) (y - Z)).symm, neg_mul,
      mul_assoc, mul_neg, ← exists_spanning_families_of_power_bound, ← mul_assoc, ← transpose_mul, bracket_quadratic_form_le])
  rw [matrix_function_intertwines cm] at bracket_quadratic_form_le
  have eva_104 : ad D.L ℂ (y - Z) * ad D.L ℂ x' = ad D.L ℂ x' * ad D.L ℂ x' := by
    linear_combination (norm := noncomm_ring) bracket_quadratic_form_le - definable_formula_exists_arrays - mul_fixed_projector a' - mul_fixed_projector (polynomial_family_relation_of_det_bound a') -
      (ad D.L ℂ (y - Z) - ad D.L ℂ x') * positive_part_sub_negative_part (ad D.L ℂ x')
  refine ad_injective_1 D.mem (sub_eq_zero.1 ?_ : ad D.L ℂ (y - Z) = ad D.L ℂ x') ▸ c2
  rw [← t'] at t
  unfold assemble_complex_blocks at b a'
  generalize ad D.L ℂ (y - Z) = A, ad D.L ℂ x' = B at *
  have mul_106 : (A - B) ^ 2 = A ^ 2 - B ^ 2 := by linear_combination (norm := noncomm_ring) -(2 * eva_104 + cm)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (A - B) * (A - B) ^ 2 = A - B := by
    rw [mul_106]
    linear_combination (norm := noncomm_ring) b - a' - eva_104 * B - (cm + eva_104) * A - B * (cm + eva_104)
  have := trace_eq_rank_of_idempotent (A := (A - B) ^ 2) (by linear_combination (norm := noncomm_ring) (A - B) * ad_mul_vec_eq_inclusion_mul_ad_mul_projection)
  rw [congrArg trace mul_106, trace_sub, t, sub_self, eq_comm, Nat.cast_eq_zero, rank, Submodule.finrank_eq_zero,
    LinearMap.range_eq_bot] at this
  rw [← ad_mul_vec_eq_inclusion_mul_ad_mul_projection, toLin'.injective (this.trans (map_zero _).symm), mul_zero]

theorem exp_ad_mem_lie_endomorphisms (a : complex_coordinate_condition D.n ℂ) : exp (ad D.L ℂ a) ∈ LieEndomorphismCompatibility D.L := by
  unfold LieEndomorphismCompatibility; exact Submonoid.subset_closure (Set.mem_range_self a)
theorem exists_extension_of_transcendence_basis (a : complex_coordinate_condition D.n ℂ) : exp (ad D.L ℂ a) * exp (ad D.L ℂ (-a)) = 1 := by
  rw [ad_neg_2, ← Matrix.exp_add_of_commute _ _ (Commute.refl (ad D.L ℂ a)).neg_right, add_neg_cancel, NormedSpace.exp_zero]
theorem local_data_exp_ad (a : assemble_complex_blocks D.L x) (y : complex_coordinate_condition D.n ℂ) : RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) x (exp (ad D.L ℂ y) *ᵥ x) := by
  obtain ⟨k, t, e, T, u⟩ := small (ad D.L ℂ y) (exi_101 (ad D.L ℂ x))
  rw [← one_smul ℂ (ad D.L ℂ y), ← e, smul_assoc, Matrix.exp_nsmul]
  rw [← ad_smul_of_comm_ring] at u ⊢
  have b := map_exp_ad_eq_conj (L := D.L) (t • y)
  have i := exists_extension_of_transcendence_basis (t • y)
  generalize exp (ad D.L ℂ (t • y)) = g, exp (ad D.L ℂ (-(t • y))) = g' at *
  have c : RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) x (g *ᵥ x) := adj_100 a ((adjoint_trace_square_invariant b i).1 a) (adjoint_trace_square_invariant (x := x) b i).2.symm (S := g * T⁻¹.1) (by
    rw [show exi_101 (ad D.L ℂ (g *ᵥ x)) = g * exi_101 (ad D.L ℂ x) * g' by rw [← matrix_function_intertwines (b x).symm, mul_assoc, i, mul_one]]
    have := annihilator_idempotent a
    generalize exi_101 (ad D.L ℂ x) = π at u this
    linear_combination (norm := noncomm_ring) g * T⁻¹.1 * (u * π - this) * g' - g * T.inv_mul * π * g')
  induction k + 1 with
  | zero => rw [pow_zero, one_mulVec]; exact .refl
  | succ j i => rw [pow_succ', ← mulVec_mulVec]; exact c.trans (rational_local_data_mul_vec b i)
theorem split_frame_polynomial_bound (m : g ∈ LieEndomorphismCompatibility D.L) : SurjectiveParabolicLieEndomorphism D.L g ∧ (∃ g' ∈ LieEndomorphismCompatibility D.L, g * g' = 1) ∧ ∀ x, assemble_complex_blocks D.L x → RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) x (g *ᵥ x) := by
  induction m using Submonoid.closure_induction with
  | mem _ m => obtain ⟨a, rfl⟩ := m; exact ⟨map_exp_ad_eq_conj a, ⟨_, exp_ad_mem_lie_endomorphisms _, exists_extension_of_transcendence_basis a⟩, fun x b => local_data_exp_ad b a⟩
  | one => exact ⟨fun x => by simp, ⟨1, one_mem _, mul_one _⟩, fun x _ => (one_mulVec x).symm ▸ .refl⟩
  | mul g h _ _ a b =>
    obtain ⟨a1, ⟨g', a2, a3⟩, le_one_sub_inv_mul⟩ := a
    obtain ⟨evr_100, ⟨h', blm_100, def_100⟩, par_102⟩ := b
    exact ⟨a1.mul evr_100, ⟨_, mul_mem blm_100 a2, by rw [mul_assoc, ← mul_assoc h, def_100, one_mul, a3]⟩, fun x c =>
      mulVec_mulVec x g h ▸ (le_one_sub_inv_mul x c).trans (rational_local_data_mul_vec a1 (par_102 x c))⟩
theorem ad_complexification (y : complex_coordinate_condition D.n ℝ) : ad D.L ℂ (block_mem_lie_algebra_iff y) = Complex.ofRealHom.mapMatrix (ad D.L ℝ y) := by
  ext i j; simp [ad, block_mem_lie_algebra_iff, Matrix.sum_apply]
theorem cocharacter_block_condition {y : complex_coordinate_condition D.n ℝ} (m : y ∈ homogeneous_system_of_integral_extension D.L) : assemble_complex_blocks D.L (exists_bounded_conjugate_cocharacter y) := by
  rw [assemble_complex_blocks, exists_bounded_conjugate_cocharacter, ad_smul_of_comm_ring, _root_.smul_pow, ad_complexification, ← map_pow, m.1, map_neg, smul_neg, ← neg_smul, Odd.neg_pow (by decide), neg_neg,
    Complex.I_pow_three]

theorem real_exp_mul_complex_eigenvector (hc : Lie.bounded_convex_lie_chart_laws) : lie_action_and_matrix_relation_symmetry := fun D => ⟨fun g m => let ⟨a, ⟨_, b, c⟩, d⟩ := split_frame_polynomial_bound m
  ⟨⟨.of_mul_eq_one _ c, a⟩, (inv_eq_right_inv c).symm ▸ b, d⟩, fun y m => ⟨cocharacter_block_condition (connectedComponentIn_subset _ _ m), by
    obtain ⟨Y, -, -, rfl⟩ := (hc _ _ _ D.mem).2.2.2.2.2.1 y m
    convert local_data_exp_ad (cocharacter_block_condition D.mem) (block_mem_lie_algebra_iff Y) using 1
    open scoped Matrix.Norms.Operator in
    rw [exists_bounded_conjugate_cocharacter, exists_bounded_conjugate_cocharacter, mulVec_smul, ad_complexification, ← show _ = exp (Complex.ofRealHom.mapMatrix (ad D.L ℝ Y)) from
      NormedSpace.map_exp _ (continuous_id.matrix_map Complex.continuous_ofReal) _]
    exact congrArg _ (funext fun i => Complex.ofRealHom.map_mulVec _ _ i)⟩, fun _ _ c => ⟨rational_and_local_matrix_data_symm c, fun a => (exists_equal_ad_square_trace c a).1⟩⟩

theorem tor (u : P' * P = 1) {b c : complex_coordinate_condition D.n ℂ} (a : SurjectiveParabolicLieEndomorphism D.L (P * diagonal b * P')) (r : ∀ i j l, b i * b j = b l → c i + c j = c l) :
    ∃ h, P * diagonal c * P' = ad D.L ℂ h := by
  have k : ∀ (c : complex_coordinate_condition D.n ℂ) i, (P * diagonal c * P') *ᵥ P *ᵥ Pi.single i 1 = c i • P *ᵥ Pi.single i 1 := fun c i => by
    rw [mulVec_mulVec, mul_assoc, u, mul_one, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul, ← Pi.single_smul']; rfl
  have k' : ∀ c w : complex_coordinate_condition D.n ℂ, P' *ᵥ (P * diagonal c * P') *ᵥ w = fun l => c l * (P' *ᵥ w) l := fun c w => by
    rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, u, one_mul, ← mulVec_mulVec]; exact funext (mulVec_diagonal _ _)
  refine exists_ad_eq_of_derivation D.mem fun x => ?_
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 (.of_mul_eq_one_right _ u) x
  refine LinearMap.congr_fun (f := matrix_to_derivation_polynomial D.L ℂ ∘ₗ mulVecLin _ ∘ₗ mulVecLin P) (g := (LinearMap.mulLeft ℂ _ - LinearMap.mulRight ℂ _) ∘ₗ
    matrix_to_derivation_polynomial D.L ℂ ∘ₗ mulVecLin P) (LinearMap.pi_ext' fun i => LinearMap.ext_ring ((IsUnit.of_mul_eq_one_right _ u).mul_right_cancel
      (toLin'.injective (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_)))) x
  change (ad D.L ℂ (_ *ᵥ P *ᵥ Pi.single i 1) * P) *ᵥ Pi.single j 1 =
    ((_ * ad D.L ℂ (P *ᵥ Pi.single i 1) - ad D.L ℂ (P *ᵥ Pi.single i 1) * _) * P) *ᵥ Pi.single j 1
  have e := congrArg (P' *ᵥ ·) (a.exists_integral_commutator_expansion (P *ᵥ Pi.single i 1) (P *ᵥ Pi.single j 1))
  simp only [k, k', ad_smul_of_comm_ring, smul_mulVec, mulVec_smul] at e
  rw [← mulVec_mulVec, ← mulVec_mulVec _ _ P, sub_mulVec, ← mulVec_mulVec _ _ (ad _ _ _), ← mulVec_mulVec _ (ad _ _ _), k, k, ad_smul_of_comm_ring,
    smul_mulVec, mulVec_smul, eq_sub_iff_add_eq, ← add_smul]
  refine mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ u) ((mulVec_smul _ _ _).trans (.trans (funext fun l => ?_) (k' _ _).symm))
  exact mul_eq_mul_right_iff.2 ((mul_eq_mul_right_iff.1 (show b i * b j * _ = b l * _ by
    linear_combination (norm := skip) -congrFun e l; simp; ring)).imp_left (r i j l))

theorem exists_growth_model_of_invariance (wei_130 : growth_subalgebra.witt_coordinate_lift_condition) : integral_polynomial_condition_5 := fun D g a t => by
  obtain ⟨s, e, -, -, b, c, -, d, rfl, f, -⟩ := wei_130 _ D.L ℂ (killing_det_ne_zero D.mem) g a
  refine mul_mem ?_ (nilpotent_exp_eq_exp d ▸ exp_ad_mem_lie_endomorphisms e)
  obtain ⟨P, P', v, u, rfl, -⟩ := diagonalize_of_separable_annihilator (A := s) (PerfectField.separable_iff_squarefree.2 c.minpoly_squarefree)
    (by rw [minpoly_toLin', minpoly.aeval])
  have v0 : ∀ i, v i ≠ 0 := fun i z => spectrum.zero_notMem ℂ b.1 ((symplectic_similitude_identity u v).ge ⟨i, z⟩)
  have cm : Commute (P * diagonal v * P') (IsNilpotent.exp (ad D.L ℂ e) - 1) := .sub_right (nilpotent_exp_eq_exp d ▸ Commute.exp_right
    (show Commute _ _ from (b.2 e).trans (by rw [f]))) (.one_right _)
  obtain ⟨w, tez_100, twm_100⟩ := eta_100 (fun i => .mk0 _ (v0 i)) fun z m => t z (Subgroup.closure_mono (by
    rintro _ ⟨i, rfl⟩ k
    refine (symplectic_similitude_identity u v).ge ⟨i, rfl⟩ (spectrum.mem_resolventSet_iff.2 ?_)
    have := ((Commute.refl _).mul_left cm.symm).add_right (.refl _)
    rw [← mul_one_add, add_sub_cancel] at this
    convert (cm.isNilpotent_mul_left d.isNilpotent_exp_sub_one).isUnit_add_left_of_commute k (.sub_right
      (Algebra.commute_algebraMap_right _ _) this) using 1
    simp [mul_sub]) m)
  obtain ⟨h, k⟩ := tor u b.2 fun i j l k => twm_100 i j l (Units.ext k)
  exact (congrArg exp k).symm.trans ((exp_conjugate_diagonal u w).trans (congrArg (P * diagonal · * P') (funext tez_100))) ▸ exp_ad_mem_lie_endomorphisms h

end finite_scale_index.monomial_parameter_count_condition.K
