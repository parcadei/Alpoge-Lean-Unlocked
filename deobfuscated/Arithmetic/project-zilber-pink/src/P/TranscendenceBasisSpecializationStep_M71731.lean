import P.MemBaseOfMemDvrLocalizations_M59330
import P.HomIntertwinesAd_M13423
import P.WedgeDerivativePullbackSmul_M76441

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace finite_scale_index.monomial_parameter_count_condition.K
open Matrix Polynomial finite_scale_index.L
open Lie (exists_integral_commutator_expansion ProductFieldAutomorphism)
open NormedSpace (exp)
open IntegralExtensions (GeneratedDegreeBound CompatibleLevelCorrespondences)
open has_prescribed_valuation_exponents (bou_100)
variable {n m : ℕ} {D D₁ : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ}

theorem eq_zero_of_mem_kernel (h : y ∈ D.X) : ∃ U, D.ultrafilter_bounded U y ∧ U ≤ D.subobject_of_weighted_submodule y ∧ D.aev_100 (D.subobject_of_weighted_submodule y) ≤ U := by
  obtain ⟨U, s, a, b⟩ : ∃ U, D.Sub U ∧ derivation_residue_set (D.subobject_of_weighted_submodule y) ⊓ D.pp y ≤ derivation_residue_set U ∧ ∀ V, D.Sub V → derivation_residue_set (D.subobject_of_weighted_submodule y) ⊓ D.pp y ≤ derivation_residue_set V → U ≤ V :=
    ⟨sInf {V | D.Sub V ∧ derivation_residue_set (D.subobject_of_weighted_submodule y) ⊓ D.pp y ≤ derivation_residue_set V}, sub_closed_under_infimum fun _ => And.left, fun _ c => mem_residue_set_sinf.2 fun _ d => d.2 c,
      fun V c d => sInf_le ⟨c, d⟩⟩
  have le := b _ (small_range_sequence_of_det h).2.1 inf_le_left
  have c : ∀ x ∈ D.subobject_of_weighted_submodule y, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x ∈ derivation_residue_set U := fun x k => a ⟨(lie_compatible_of_small_range (small_range_sequence_of_det h)).2.2 x k, _, rfl⟩
  have e : ∀ w, w ∈ fib_100.transcendental_div_of_algebraic_independent D (D.subobject_of_weighted_submodule y) U ↔ ∀ x ∈ D.subobject_of_weighted_submodule y, ad D.L ℚ w *ᵥ x ∈ U := fun w => by simp [fib_100.transcendental_div_of_algebraic_independent, ad_mul_vec_eq_neg_swap w]
  refine ⟨U, ⟨⟨h, s, fun x k => c x (le k)⟩, fun V d f => b V d ((le_inf a inf_le_right).trans f)⟩, le, Submodule.span_le.2 ?_⟩
  rintro _ ⟨x, k, x', k', rfl⟩
  refine (e x).1 ((show D.subobject_of_weighted_submodule y ≤ fib_100.transcendental_div_of_algebraic_independent D (D.subobject_of_weighted_submodule y) U from sInf_le ⟨fun w p w' p' => (e _).2 fun z q => ?_, mem_real_span_of_rational_duals.2 fun φ => (e _).2 fun z q =>
    linear_map_ad_mul_vec φ y z ▸ mem_real_span_of_rational_duals.1 (c z q) φ⟩) k) x' k'
  rw [ad_mul_vec_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_mem ((e w).1 p _ (le ((e w').1 p' z q))) ((e w').1 p' _ (le ((e w).1 p z q)))
theorem transcendence_basis_specialization_step {l : ℕ} [Fact l.Prime] (j : ℚ_[l] →+* ℂ) {u : ℕ → transform_compatible n ℤ} {v : ℕ → transform_compatible m ℤ} {a : transform_compatible n ℤ_[l]} {b : transform_compatible m ℤ_[l]} {α β}
    (h : ScaledFiltrationCompatibility u v α β) (p : ∀ j i i', (l : ℤ_[l]) ^ j ∣ a i i' - u (l ^ j) i i') (q : ∀ j i i', (l : ℤ_[l]) ^ j ∣ b i i' - v (l ^ j) i i') :
    map_padic_matrix_to_complex j b * intermediate_field_of_polynomial_hypotheses α = intermediate_field_of_polynomial_hypotheses β * map_padic_matrix_to_complex j a := by
  obtain ⟨d, A, B, d0, e, f, c⟩ := h
  have k : b * A.map Int.cast = B.map Int.cast * a := Matrix.ext fun i i' => sub_eq_zero.1 (by_contra fun z => by
    obtain ⟨s, t⟩ := FiniteMultiplicity.of_not_isUnit PadicInt.p_nonunit z
    have := dvd_sub (dvd_add (Int.cast_dvd_cast (α := ℤ_[l]) _ _ (c _ (pow_pos (NeZero.pos l) (s + 1)) i i')) (by
      exact_mod_cast Finset.dvd_sum (s := .univ) fun r _ => (q (s + 1) i r).mul_right (A r i')))
      (by exact_mod_cast Finset.dvd_sum (s := .univ) fun r _ => (p (s + 1) r i').mul_left (B i r))
    exact t (show _ ∣ ∑ r, b i r * A r i' - ∑ r, B i r * a r i' by simpa [Matrix.mul_apply, mul_sub, sub_mul] using this))
  have g : ∀ {A : Matrix (Fin m) (Fin n) ℤ} {α}, A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α →
      (A.map Int.cast).map (j.comp PadicInt.Coe.ringHom) = (d : ℂ) • intermediate_field_of_polynomial_hypotheses α := fun e => Matrix.ext fun i i' => by
    simpa using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i i')
  replace k := Matrix.map_mul.symm.trans ((congrArg (Matrix.map · (j.comp PadicInt.Coe.ringHom)) k).trans Matrix.map_mul)
  rw [g e, g f, Matrix.mul_smul, Matrix.smul_mul] at k
  exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') k
theorem exists_specialization_preserving_aeval (Q : GeneratedDegreeBound m ℂ) (X : Matrix (Fin m) (Fin n) ℂ) (Y : Matrix (Fin n) (Fin m) ℂ) : 
    ∃ Q', ∀ g : transform_compatible n ℂ, aeval_tower_eq_eval_map Q' g = aeval_tower_eq_eval_map Q (X * g * Y) :=
  ⟨Q.aeval fun i => ∑ b, (∑ a, .C (X i.1 a) * .X (a, b)) * .C (Y b i.2), fun g => (MvPolynomial.comp_aeval_apply _
    (MvPolynomial.aeval _) Q).trans (congrArg (Q.eval ·) (funext fun i => by simp [Matrix.mul_apply]))⟩
theorem uniform_points_of_dehomogenization_2 {α : Matrix (Fin m) (Fin n) ℚ} (h : Function.Injective α.mulVec) : ∃ β : Matrix (Fin n) (Fin m) ℚ, β * α = 1 :=
  let ⟨f, e⟩ := (toLin' α).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)
  ⟨LinearMap.toMatrix' f, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', e, toLin'_one])⟩
theorem matrix_lift_mul_2 {k : ℕ} (α : Matrix (Fin m) (Fin n) ℚ) (β : Matrix (Fin n) (Fin k) ℚ) : intermediate_field_of_polynomial_hypotheses (α * β) = intermediate_field_of_polynomial_hypotheses α * intermediate_field_of_polynomial_hypotheses β :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem transform_single_one : intermediate_field_of_polynomial_hypotheses (1 : transform_compatible n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem map_rat_mul_vec (α : Matrix (Fin m) (Fin n) ℚ) (y : complex_coordinate_condition n ℝ) : intermediate_field_of_polynomial_hypotheses α *ᵥ exists_bounded_conjugate_cocharacter y = exists_bounded_conjugate_cocharacter (exists_positive_trace_ratio α *ᵥ y) :=
  (mulVec_smul _ _ _).trans (congrArg _ (funext fun i => by simp [mulVec, dotProduct, block_mem_lie_algebra_iff, exists_positive_trace_ratio]))
theorem value_direct_sum_ge_log_card {φ : Matrix (Fin D.n) (Fin D₁.n) ℂ} (h : ∀ x, φ * ad D₁.L ℂ x = ad D.L ℂ (φ *ᵥ x) * φ) {c : complex_coordinate_condition D.n ℂ}
    (z : ad D.L ℂ c * φ = 0) {x x' : complex_coordinate_condition D₁.n ℂ} (a : assemble_complex_blocks D.L (φ *ᵥ x + c)) (k : RationalAndLocalMatrixData (exists_integral_commutator_expansion D₁.L ℂ) x x') : ∃ l : List (complex_coordinate_condition D.n ℂ),
      (∀ Z ∈ l, (∃ w, Z = φ *ᵥ w) ∧ ad D.L ℂ Z ^ 3 = 0) ∧ ProductFieldAutomorphism D.L (l.map D.e2).prod ∧ (l.map D.e2).prod *ᵥ (φ *ᵥ x + c) = φ *ᵥ x' + c := by
  have s : ∀ a b, φ *ᵥ a + c - (φ *ᵥ b + c) = φ *ᵥ (a - b) := fun a b => by rw [add_sub_add_right_eq_sub, mulVec_sub]
  have b : ∀ a b, exists_integral_commutator_expansion D.L ℂ (φ *ᵥ a + c) (φ *ᵥ b + c) = φ *ᵥ exists_integral_commutator_expansion D₁.L ℂ a b := fun a b => by
    rw [exists_integral_commutator_expansion, exists_integral_commutator_expansion, ad_add_3, add_mulVec, mulVec_add, mulVec_add, ad_mul_vec_eq_neg_swap _ c, ad_mul_vec_self_1]
    simp only [mulVec_mulVec, z, h, zero_mulVec, neg_zero, add_zero]
  induction k with
  | refl => exact ⟨[], by simp, ⟨isUnit_one, fun x => by simp⟩, one_mulVec _⟩
  | @tail _ q k e i =>
    obtain ⟨l, l1, exists_square_decomposition_of_quartic, exi_119⟩ := i
    obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := aeval_preserves_congruence (y := φ *ᵥ q + c) (exists_equal_ad_square_trace (rational_local_data_map (φ *ᵥ · + c) _ s b k) a).1
      (by rw [b, s, s]; exact e.imp (congrArg _) (congrArg _))
    exact ⟨Z :: l, List.forall_mem_cons.2 ⟨⟨map_zeta_ratio_inv_action.elim (fun e => ⟨_, e.trans (s _ _)⟩) fun e => ⟨_, e.trans (s _ _)⟩, determinant_product_equations_of_fintype⟩, l1⟩,
      ⟨(IsUnit.of_mul_eq_one _ (quadratic_exp_mul_neg determinant_product_equations_of_fintype)).mul exists_square_decomposition_of_quartic.1, (parabolic_automorphism_of_ad determinant_product_equations_of_fintype).mul exists_square_decomposition_of_quartic.2⟩, (mulVec_mulVec _ _ _).symm.trans (exi_119 ▸ unit_equation_ratio_height_le.symm)⟩

theorem integral_polynomial_relation_holds : integral_polynomial_relation_4 := fun _ _ exists_ring_model_of_product_independence exi_138 _ intermediate_field_integrality_bound matrix_condition_of_eq_one hul S ht D y k hk l _ j => by
  obtain ⟨_, t, u1, mem_subfield_of_algebraic_sequence⟩ := eq_zero_of_mem_kernel hk.1
  obtain ⟨D₁, φ, partial_derivative_relations, i, rfl⟩ := intermediate_field_integrality_bound.1 D _ y t
  obtain ⟨D', α, U₀, ho, i', ⟨s1, E, p, s2, mul_vec_eq_zero_of_det_ne_zero⟩, m, exists_matrix_descent⟩ := hul D₁ partial_derivative_relations.1
  obtain ⟨r₀, _, r2, cont_diff_at_smul_fderiv_apply⟩ := exi_138 D' U₀ ⟨s1, E, p, s2, mul_vec_eq_zero_of_det_ne_zero⟩
  have frame_residual := ho.2 _ partial_derivative_relations.1.1.1
  obtain ⟨a1, a2⟩ := intermediate_field_integrality_bound.2 D₁ D (S.C _) (S.C _) φ _ y partial_derivative_relations
  obtain ⟨a3, le_one_sub_inv_mul⟩ := intermediate_field_integrality_bound.2 D₁ D' (S.C _) (S.C _) α D₁.y₀ _ ⟨partial_derivative_relations.1, frame_residual, fun x _ => ⟨fun x' _ => by
    rw [mulVec_mulVec, ho.1, mulVec_mulVec], by rw [← lifted_matrix_mul_vec, mulVec_mulVec, mulVec_mulVec, hom_intertwines_ad ho]; rfl⟩⟩
  obtain ⟨k₁, l1, h1⟩ := (a2 k).1 i hk
  obtain ⟨k₂, exists_square_decomposition_of_quartic, h2⟩ := (le_one_sub_inv_mul k₁).2 ho rfl h1
  obtain ⟨h', c', hu⟩ := ht D' ⟨E, p, s2⟩ r₀ r2 _ k₂ (cont_diff_at_smul_fderiv_apply _ frame_residual (mem_residue_set_comap.1 (mem_real_span_of_rational_duals.2 fun _ => m _))) h2 l j
  obtain ⟨ρ, evr_100, -⟩ := matrix_condition_of_eq_one D _ k y l hk
  obtain ⟨ρ₁, blm_100, -⟩ := matrix_condition_of_eq_one D₁ _ k₁ _ l h1
  obtain ⟨ψ, e1⟩ := uniform_points_of_dehomogenization_2 i
  obtain ⟨β, e2⟩ := uniform_points_of_dehomogenization_2 i'
  replace e2 := (matrix_lift_mul_2 _ _).symm.trans ((congrArg intermediate_field_of_polynomial_hypotheses e2).trans transform_single_one)
  have hα : ∀ x, intermediate_field_of_polynomial_hypotheses α * ad D₁.L ℂ x = ad D'.L ℂ (intermediate_field_of_polynomial_hypotheses α *ᵥ x) * intermediate_field_of_polynomial_hypotheses α := map_ad_intertwining (Rat.castHom ℂ) ho.1
  have hφ : ∀ x, intermediate_field_of_polynomial_hypotheses φ * ad D₁.L ℂ x = ad D.L ℂ (intermediate_field_of_polynomial_hypotheses φ *ᵥ x) * intermediate_field_of_polynomial_hypotheses φ := map_ad_intertwining (Rat.castHom ℂ) fun x => ext_iff_mulVec.2 fun x' => by
    rw [← mulVec_mulVec, (partial_derivative_relations.2.2 x trivial).1 x' trivial, mulVec_mulVec]
  have g : ∀ σ a, bou_100 k₂ σ → CompatibleLevelCorrespondences (S.C D') σ _ _ a → map_padic_matrix_to_complex j a * intermediate_field_of_polynomial_hypotheses α = intermediate_field_of_polynomial_hypotheses α * map_padic_matrix_to_complex j (ρ₁ σ) ∧ map_padic_matrix_to_complex j (ρ σ) * intermediate_field_of_polynomial_hypotheses φ = intermediate_field_of_polynomial_hypotheses φ * map_padic_matrix_to_complex j (ρ₁ σ) :=
    fun σ a f ⟨w, p, q⟩ =>
      let ⟨_, p1, bracket_quadratic_form_le⟩ := ((blm_100 σ fun z h => f z (exists_square_decomposition_of_quartic h)).1 _).2 rfl
      let ⟨_, p2, definable_formula_exists_arrays⟩ := ((evr_100 σ fun z h => f z (exists_square_decomposition_of_quartic (l1 h))).1 _).2 rfl
      ⟨transcendence_basis_specialization_step j (a3 _ _ _ p1 p) bracket_quadratic_form_le q, transcendence_basis_specialization_step j (a1 _ _ _ p1 p2) bracket_quadratic_form_le definable_formula_exists_arrays⟩
  have lin : ∀ X Y Z : transform_compatible D'.n ℂ, (∀ σ a, bou_100 k₂ σ → CompatibleLevelCorrespondences (S.C D') σ _ _ a → X * map_padic_matrix_to_complex j a * Y = Z) → X * ad D'.L ℂ h' * Y = 0 :=
    fun X Y Z h => by
      have k : ∀ z, z ≠ 0 → X * residue_factors_through_zmod (ad D'.L ℂ h') z * Y = Z := fun z z0 => Matrix.ext fun a b => by
        obtain ⟨Q, e⟩ := exists_specialization_preserving_aeval (.X (a, b) - .C (Z a b)) X Y
        simpa [aeval_tower_eq_eval_map, sub_eq_zero] using (e _).symm.trans (hu Q (fun σ a f m => by rw [e, h σ a f m]; simp [aeval_tower_eq_eval_map]) z z0)
      have := sub_eq_zero.2 ((k 2 two_ne_zero).trans (k 2⁻¹ (inv_ne_zero two_ne_zero)).symm)
      rwa [← sub_mul, ← mul_sub, show residue_factors_through_zmod _ 2 - residue_factors_through_zmod _ 2⁻¹ = (3 / 2 : ℂ) • ad D'.L ℂ h' by simp only [residue_factors_through_zmod, inv_inv]; module,
        mul_smul_comm, smul_mul_assoc, smul_eq_zero_iff_right (by norm_num)] at this
  have n1 : ad D'.L ℂ h' * intermediate_field_of_polynomial_hypotheses α = intermediate_field_of_polynomial_hypotheses α * (intermediate_field_of_polynomial_hypotheses β * ad D'.L ℂ h' * intermediate_field_of_polynomial_hypotheses α) := by
    have := congrArg (· * intermediate_field_of_polynomial_hypotheses α) (lin (1 - intermediate_field_of_polynomial_hypotheses α * intermediate_field_of_polynomial_hypotheses β) (intermediate_field_of_polynomial_hypotheses α * intermediate_field_of_polynomial_hypotheses β) 0 fun σ a f m => by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (intermediate_field_of_polynomial_hypotheses α), (g σ a f m).1, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_assoc _ (intermediate_field_of_polynomial_hypotheses β), e2]
      simp)
    simpa only [Matrix.mul_assoc, e2, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.zero_mul, sub_eq_zero] using this
  obtain ⟨h, common_divisor_coordinates⟩ := exists_ad_eq_of_derivation D₁.mem (δ := intermediate_field_of_polynomial_hypotheses β * ad D'.L ℂ h' * intermediate_field_of_polynomial_hypotheses α) fun x => by
    generalize intermediate_field_of_polynomial_hypotheses β * ad D'.L ℂ h' * intermediate_field_of_polynomial_hypotheses α = δ at n1
    have : intermediate_field_of_polynomial_hypotheses α * ad D₁.L ℂ (δ *ᵥ x) = intermediate_field_of_polynomial_hypotheses α * (δ * ad D₁.L ℂ x - ad D₁.L ℂ x * δ) := by
      rw [hα, mulVec_mulVec, ← n1, ← mulVec_mulVec, ad_mul_vec_eq_commutator, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, n1, ← hα,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, n1, ← hα, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
    simpa only [← Matrix.mul_assoc, e2, one_mul] using congrArg (intermediate_field_of_polynomial_hypotheses β * ·) this
  rw [common_divisor_coordinates] at n1
  have c := exists_matrix_descent _ h h' (map_rat_mul_vec α _ ▸ cocharacter_block_condition (connectedComponentIn_subset _ _ frame_residual)) (map_rat_mul_vec α _ ▸ c') n1 fun b z => by
    refine (Submodule.span_le (p := LinearMap.ker (ad D'.L ℂ h').mulVecLin)).2 ?_ ((mem_rat_span_iff_forall_linear
      (U := D'.exists_common_valuation_denominator (LinearMap.range α.mulVecLin))).2 fun f => mem_matrix_centralizer_iff.2 ?_)
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨d, B, -, d0, e, -⟩ := fib_100.exists_common_denominator_pair x x
      have e' : (vecMulVec B 1).map (Int.cast : ℤ → ℚ) = (d : ℚ) • vecMulVec x (1 : complex_coordinate_condition D'.n ℚ) := Matrix.ext fun s t => by
        simpa [vecMulVec, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero] using congrFun e s
      have hB := mem_centralizer_iff_ad_mul_vec_eq_zero.1 (rational_cast_mem_real_span (e ▸ Submodule.smul_mem _ _ a : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero B ∈ _)) (exists_positive_trace_ratio α *ᵥ D₁.y₀)
        (mem_residue_set_comap.1 (mem_real_span_of_rational_duals.2 fun _ => LinearMap.mem_range_self _ _))
      have := lin 1 (intermediate_field_of_polynomial_hypotheses (vecMulVec x 1)) _ fun σ a f ⟨w, p, q⟩ => (congrArg (· * _) (one_mul _)).trans (transcendence_basis_specialization_step j (u := 1) (a := 1)
        ⟨d, _, _, d0, e', e', fun N is_compatible_lie_extension s t => by
          rw [Pi.one_apply, mul_one]
          simpa [Matrix.mul_apply, vecMulVec, mulVec, dotProduct] using exists_ring_model_of_product_independence D' _ σ _ w p B hB N s is_compatible_lie_extension⟩
        (fun _ s t => by simp [one_apply]) q)
      rw [one_mul] at this
      exact funext fun s => by simpa [Matrix.mul_apply, vecMulVec, mulVec, dotProduct] using congrFun₂ this s s
    rintro _ ⟨x, rfl⟩
    have := congrArg (· *ᵥ fun i => (x i : ℂ)) z
    simp only [← mulVec_mulVec, ad_mul_vec_eq_neg_swap b, zero_mulVec, neg_eq_zero] at this
    rw [show ad D'.L ℂ _ = intermediate_field_of_polynomial_hypotheses (ad D'.L ℚ (α *ᵥ x)) from Matrix.ext fun s t => by simp [ad, Matrix.sum_apply, mulVec, dotProduct]] at this
    exact funext fun s => by simpa [mulVec, dotProduct, ← Rat.smul_def] using congrArg f (congrFun this s)
  have z : ad D.L ℂ (exists_bounded_conjugate_cocharacter y - intermediate_field_of_polynomial_hypotheses φ *ᵥ exists_bounded_conjugate_cocharacter D₁.y₀) * intermediate_field_of_polynomial_hypotheses φ = 0 := by
    rw [ad_sub_1, Matrix.sub_mul, ← hφ, exists_bounded_conjugate_cocharacter, exists_bounded_conjugate_cocharacter, ad_smul_of_comm_ring, ad_smul_of_comm_ring, Matrix.smul_mul, Matrix.mul_smul,
      ad_complexification, ad_complexification, sub_eq_zero]
    refine congrArg _ (Matrix.ext fun s t => ?_)
    simpa [Matrix.mul_apply, mulVec, dotProduct, cartier_operator_of_perfect_field, exists_positive_trace_ratio, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)] using
      congrArg Complex.ofReal (congrFun (partial_derivative_relations.2.2 (Pi.single t 1) trivial).2 s)
  obtain ⟨w, tez_100, twm_100, analytic_tensor_entry⟩ := value_direct_sum_ge_log_card (φ := intermediate_field_of_polynomial_hypotheses φ) hφ z (by rw [add_sub_cancel]; exact cocharacter_block_condition (connectedComponentIn_subset _ _ hk.1)) c
  rw [add_sub_cancel] at analytic_tensor_entry
  refine ⟨_, w.get, _, fun s => (tez_100 _ (w.get_mem s)).imp_left ?_, rfl, fun A Q a q x x0 => ?_⟩
  · rintro ⟨v, e⟩
    rw [e, mulVec_eq_sum]
    exact sum_mem fun t _ => (op_smul_eq_smul (v t) ((intermediate_field_of_polynomial_hypotheses φ)ᵀ t)).symm ▸ Submodule.smul_mem _ (v t) (Submodule.subset_span
      ⟨_, rational_cast_mem_real_span (u1 ⟨Pi.single t 1, rfl⟩), funext fun r => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field]⟩)
  obtain ⟨B, rfl⟩ : ∃ B, A = φ * B := ⟨ψ * A, ext_iff_mulVec.2 fun v => by
    obtain ⟨v', e⟩ := mem_subfield_of_algebraic_sequence (a v)
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← e, mulVecLin_apply, mulVec_mulVec v' ψ, e1, one_mulVec]⟩
  obtain ⟨Q', e⟩ := exists_specialization_preserving_aeval Q (intermediate_field_of_polynomial_hypotheses φ * intermediate_field_of_polynomial_hypotheses β) (intermediate_field_of_polynomial_hypotheses α * intermediate_field_of_polynomial_hypotheses B)
  have k : ∀ {X : transform_compatible D'.n ℂ} {Y : transform_compatible D₁.n ℂ}, X * intermediate_field_of_polynomial_hypotheses α = intermediate_field_of_polynomial_hypotheses α * Y → intermediate_field_of_polynomial_hypotheses φ * intermediate_field_of_polynomial_hypotheses β * X * (intermediate_field_of_polynomial_hypotheses α * intermediate_field_of_polynomial_hypotheses B) = intermediate_field_of_polynomial_hypotheses φ * Y * intermediate_field_of_polynomial_hypotheses B := fun h => by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (intermediate_field_of_polynomial_hypotheses α), h, ← Matrix.mul_assoc, Matrix.mul_assoc _ (intermediate_field_of_polynomial_hypotheses β), e2, Matrix.mul_one]
  rw [List.ofFn_comp' w.get, List.ofFn_get, show 1 + _ + _ = residue_factors_through_zmod (ad D.L ℂ (exists_bounded_conjugate_cocharacter y)) x by
    simp only [residue_factors_through_zmod, IsHypersurfacePresentation.exi_101, IsHypersurfacePresentation.pm, IsHypersurfacePresentation.complex_structure_intertwine, exists_bounded_conjugate_cocharacter, ad_smul_of_comm_ring, _root_.smul_pow, neg_sq, Complex.I_sq]; module, ← residue_intertwining (twm_100.2 _).symm,
    mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 twm_100.1), analytic_tensor_entry, matrix_lift_mul_2, ← Matrix.mul_assoc,
    residue_intertwining (B := ad D₁.L ℂ h) (by rw [ad_add_3, Matrix.add_mul, z, add_zero]; exact (hφ h).symm), ← k (residue_intertwining n1 x), ← e]
  refine hu Q' (fun σ b f m => ?_) x x0
  rw [e, k (g σ b f m).1, ← (g σ b f m).2, Matrix.mul_assoc, ← matrix_lift_mul_2]
  exact q σ _ (fun z h => f z (exists_square_decomposition_of_quartic (l1 h))) (((evr_100 σ fun z h => f z (exists_square_decomposition_of_quartic (l1 h))).1 _).2 rfl)

end finite_scale_index.monomial_parameter_count_condition.K
