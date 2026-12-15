import P.NormKroneckerEqMul_M94257
import P.WedgeDerivativePullbackSmul_M43602
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArithmeticPolynomials_5.C.HomogeneousCoordinates
open MvPolynomial hiding funext
open Module AlgebraicCoordinates_1.admissible_local_sections
open Matrix hiding map
open E291425 (base_field GeneratedDegreeBound CommonFormallyEtaleHypersurfaceChart)
open ValuedFieldExtensions_6 (affineHeight_1)
noncomputable section

theorem affine_height_embedding_1 {L ι : Type} [Field L] [NumberField L] [Fintype ι] (j : L →+* base_field) (x : ι → L) : affineHeight_1 (j ∘ x) = AlgebraicCoordinates_1.lie_hom_of_commutator x :=
  AlgebraicCoordinates_1.X.height_comp_embedding_eq_normalized_log_height j x
theorem affine_height_le_of_signed_selection {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → base_field} {y : κ → base_field}
    (a : ∀ a, y a = 0 ∨ ∃ b, y a = x b ∨ y a = -x b) : affineHeight_1 y ≤ affineHeight_1 x := by
  obtain ⟨L, _, _, j, x, y, rfl, rfl⟩ := AlgebraicCoordinates_1.X.exists_common_number_field_lift x y
  rw [affine_height_embedding_1, affine_height_embedding_1]
  exact AlgebraicCoordinates_1.commutator_bound_of_eq_or_neg fun b => (a b).imp (map_eq_zero j).1 fun ⟨c, u⟩ =>
    ⟨c, u.imp (fun v => j.injective v) fun v => j.injective (v.trans (map_neg j _).symm)⟩
theorem reconstruct_polynomial_family {L : Type} [Field L] {m : ℕ} {P : Fin 3 → AlgebraicCoordinates_1.EmbeddingParameters L 1} (b : ∀ i, (P i).IsHomogeneous m) :
    AlgebraicCoordinates_1.T.has_deriv_at_analytic_curve (fun p : AlgebraicCoordinates_1.T.FiniteRelationWitnesses m => (P p.1).coeff (Finsupp.equivFunOnFinite.symm fun i => p.2 i)) = P := funext fun i => by
  unfold AlgebraicCoordinates_1.T.has_deriv_at_analytic_curve AlgebraicCoordinates_1.exi_136
  exact exists_dual_tangent_expansion (σ := Fin (1 + 1)) (b i)
theorem ht : HeightAxioms (k := base_field) @affineHeight_1 where
  sub := affine_height_le_of_signed_selection
  mul := AlgebraicCoordinates_1.X.norm_kernel_mul_le
  lin := fun {ι κ _ _} A x => by
    obtain ⟨L, _, _, j, A, x, rfl, rfl⟩ := AlgebraicCoordinates_1.X.exists_common_number_field_lift A x
    rw [show (fun l => ∑ i, (j ∘ A) (l, i) * (j ∘ x) i) = j ∘ fun l => ∑ i, A (l, i) * x i from funext fun l => by simp,
      affine_height_embedding_1, affine_height_embedding_1, affine_height_embedding_1]
    cases isEmpty_or_nonempty κ
    · exact (AlgebraicCoordinates_1.commutator_bound_of_eq_or_neg fun _ => .inl (Fintype.sum_empty _)).trans
        (le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) (AlgebraicCoordinates_1.integer_invariant_nonneg _)))
    · exact AlgebraicCoordinates_1.linear_combination_height_le A x
  smul := fun x _ => ValuedFieldExtensions_6.affine_height_smul x
  one := ValuedFieldExtensions_6.affine_height_const 1
  mono := AlgebraicCoordinates_1.X.monomial_norm_bound
  small := fun {ρ κ _} R J complex_block_matrix a v v0 z => by
    obtain ⟨β, s, -, e, i⟩ := exists_linearIndependent' base_field R
    have := i.finite_of_isNoetherian
    have := Fintype.ofFinite β
    obtain ⟨L, _, _, j, A, v, u, rfl⟩ := AlgebraicCoordinates_1.X.exists_common_number_field_lift (fun p : β × κ => R (s p.1) p.2) v
    have r : ∀ b, R (s b) = j ∘ fun c => A (b, c) := fun b => funext fun c => congrFun u (b, c)
    have d : ∀ b w, R (s b) ⬝ᵥ j ∘ w = j ((fun c => A (b, c)) ⬝ᵥ w) := fun b w => by rw [r, j.map_dotProduct]
    obtain ⟨w, wei_121, tez_100, twm_100⟩ := AlgebraicCoordinates_1.small (fun b c => A (b, c)) complex_block_matrix (fun b => (affine_height_embedding_1 j _).ge.trans (r b ▸ a (s b))) LinearMap.id
      ⟨v, fun x => v0 (funext fun c => (map_eq_zero j).2 (congrFun x c)), fun b => (map_eq_zero j).1 ((d b v).symm.trans (z _))⟩
    refine ⟨j ∘ w, fun x => wei_121 (funext fun c => (map_eq_zero j).1 (congrFun x c)), fun l => ?_, (affine_height_embedding_1 j w).trans_le twm_100⟩
    have : R l ∈ Submodule.span base_field (Set.range (R ∘ s)) := e ▸ Submodule.subset_span ⟨l, rfl⟩
    generalize R l = y at this
    induction this using Submodule.span_induction with
    | mem x h => obtain ⟨b, rfl⟩ := h; exact (d b w).trans ((map_eq_zero j).2 (tez_100 b))
    | zero => exact zero_dotProduct _
    | add x y _ _ p q => rw [add_dotProduct, p, q, add_zero]
    | smul c x _ p => rw [smul_dotProduct, p, smul_zero]
  root := fun {q P e m} a b n t z => by
    have u := reconstruct_polynomial_family b
    refine (AlgebraicCoordinates_1.T.homogeneous_norm_le_support_bound a _ (u.symm ▸ n) (u.symm ▸ z)).trans (add_le_add_right (add_le_add_right
      (mul_le_mul_of_nonneg_left (affine_height_le_of_signed_selection fun p => or_iff_not_imp_left.2 fun w => ?_) e.cast_nonneg) _) _)
    exact ⟨⟨p.1, _, mem_support_iff.2 w⟩, .inl rfl⟩
variable {ι : Type} [Fintype ι] {N e m D : ℕ} {S : ℝ}
omit [Fintype ι] in
theorem eventually_map_ne_zero {P : ι → is_polynomial_map N} (n : ∀ y, (∀ i, eval y (P i) = 0) → y = 0) : P ≠ 0 := fun z => one_ne_zero (n 1 fun i => by simp [z])
theorem homogeneous_dehomogenization_bound {P : ι → is_polynomial_map N} (g : ∀ i, (P i).IsHomogeneous e) (n : ∀ y, (∀ i, eval y (P i) = 0) → y = 0) : degree_bounded_family e P := fun G h c => by
  obtain ⟨r, q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := E291425.exists_homogeneous_power_certificate P e g n
  have a : ∀ i j, X i ^ (r + e) * G j = (∑ l, q i l * G l) * P j := fun i j => by
    rw [← definable_formula_exists_arrays, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc, c]; ring
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (eventually_map_ne_zero n)
  obtain ⟨t, u⟩ := (AlgebraicCoordinates_1.DifferentialLieComparison.exists_uniform_valuation_bound_of_is_algebraic base_field N (r + e)).proportional_of_torsion (G := fun i => ∑ l, q i l * G l)
    (fun i => IsHomogeneous.sum _ _ _ fun l _ => (bracket_quadratic_form_le i l).mul (h l)) fun i l => mul_right_cancel₀ hj (by
      rw [mul_assoc, mul_assoc, ← a, ← a]; exact mul_left_comm _ _ _)
  exact ⟨t, fun i => mul_left_cancel₀ (pow_ne_zero (r + e) (X_ne_zero 0)) (by rw [a, u, ← mul_assoc, mul_comm _ (C t)]; rfl)⟩
theorem general_position_height_bound {P : ι → is_polynomial_map 1} (c : Fintype.card ι ≤ 3) (m0 : 0 < m) (d : m ≤ D) (g : ∀ i, (P i).IsHomogeneous m)
    (n : ∀ y, (∀ i, eval y (P i) = 0) → y = 0) {Y : Set (number_field_coordinates 1)} (adjoin_image_eq_top_of_base_change : AlgebraicCoordinates_1.GeneralPosition_1 (2 * D) Y) (s : 1 ≤ S)
    (b : ∀ x ∈ Y, affineHeight_1 x + affineHeight_1 (fun i => eval x (P i)) ≤ S) :
    wed_100 @affineHeight_1 P ≤ (156 * D ^ 4 : ℕ) * S ∧ ∀ t, SeparatingPolynomialData P t → affineHeight_1 t ≤ (352 * D ^ 4 : ℕ) * S := by
  have d1 : (1 : ℝ) ≤ D := Nat.one_le_cast.2 (m0.trans_le d)
  have d2 : (m : ℝ) ≤ D := Nat.cast_le.2 d
  have a := ht.homogeneous_bound_of_uniqueness g (eventually_map_ne_zero n) (homogeneous_dehomogenization_bound g n) (fun G u => AlgebraicCoordinates_1.general_position_iff.1 adjoin_image_eq_top_of_base_change G _ u (by omega)) (J := D * S) (by positivity) (fun x y => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (b x y) D.cast_nonneg)
    rw [mul_add, add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_right d2 (ValuedFieldExtensions_6.affine_height_nonneg_2 _)) (le_mul_of_one_le_left (ValuedFieldExtensions_6.affine_height_nonneg_2 _) d1))
    (c := 12 * D ^ 2) (by
      rw [Fintype.card_fin]
      exact (Nat.mul_le_mul c (Nat.pow_le_pow_left (show m + 1 ≤ 2 * D by omega) _)).trans_eq (by ring))
  have r := mul_pow_add_sq_le (a := 12) (j := 1) d1 s
  push_cast at a r ⊢
  refine ⟨by linarith, fun t u => ?_⟩
  have := ht.filtered_independent_frame m0 g (homogeneous_dehomogenization_bound g n) (not_forall.1 fun z => one_ne_zero (congrFun (n _ z) 0)) u
  have : (m : ℝ) ^ 2 ≤ D ^ 4 * S := ((pow_le_pow_left₀ m.cast_nonneg d2 2).trans (pow_le_pow_right₀ d1 (by norm_num))).trans
    (le_mul_of_one_le_right (by positivity) s)
  linarith
theorem exists_separating_factor (φ : ℕ → MonomialPhaseOperator 1) (k : ℕ) {t} (u : SeparatingPolynomialData (comp φ k).F t) : ∃ i < k, SeparatingPolynomialData (φ i).F ((comp φ i).cont_diff_at_complex_linear_apply t) := by
  induction k with
  | zero => exact (not_separating_variables u).elim
  | succ k ih => exact (SeparatingPolynomialData.comp u).elim (fun v => let ⟨i, a, b⟩ := ih v; ⟨i, by omega, b⟩) fun v => ⟨k, by omega, v⟩

structure LocalMatrixApproximation (f : MonomialPhaseOperator 2) (J : ℕ) extends ScaledLaurentMonomialData f (3 * J) where
  (D C₀ : ℕ)
  (U τ : ℝ)
  X : ℕ → Set (number_field_coordinates 1)
  two : 2 ≤ f.d
  one : 1 ≤ τ ∧ 1 ≤ U
  le : ∀ j ≤ 3 * J, m j ≤ D
  gen : ∀ j ≤ 3 * J, AlgebraicCoordinates_1.GeneralPosition_1 (2 * (f.d ^ 2 * D ^ 2)) (X j)
  low : ∀ j ≤ 3 * J, ∀ t ∈ X j, affineHeight_1 t ≤ τ ∧ affineHeight_1 (field_range_le_of_ratios_generate (ι j) t) ≤ U
  prime_degree_bounds_map_cast_int_matrix : ∀ j < 3 * J, ∀ t ∈ X j, affineHeight_1 ((φ j).cont_diff_at_complex_linear_apply t) ≤ τ
  ge : ∀ j < 3 * J, ∀ z, (φ j).d * affineHeight_1 z ≤ affineHeight_1 ((φ j).cont_diff_at_complex_linear_apply z) + C₀ * (τ + 1)
namespace LocalMatrixApproximation
variable {f : MonomialPhaseOperator 2} {J j k : ℕ} (c : LocalMatrixApproximation f J) {t : number_field_coordinates 1}
def W : ℝ := c.τ + c.U / f.d ^ J
def Φ (j k : ℕ) : MonomialPhaseOperator 1 := comp (fun i => c.φ (j + i)) k
def θ (u : ℕ) : ℝ := ((2 * c.C₀ + (u + 704 * f.d ^ 8)) * c.D ^ 7 : ℕ) * c.W
theorem ad_on_lower_blocks : 1 ≤ c.D := (c.pr 0).localized_indicator_weight_sub_eq.trans_le (c.le 0 (Nat.zero_le _))
theorem singleton_height_bound_iff : c.τ ≤ c.W := le_add_of_nonneg_right (div_nonneg (zero_le_one.trans c.one.2) (by positivity))
theorem coordinate_degree_condition : 1 ≤ c.τ + c.U := by linarith [c.one.1, c.one.2]
theorem automorphic_forms : c.τ + c.U ≤ f.d ^ J * c.W := add_le_mul_add_div (one_le_pow₀ (Nat.one_le_cast.2 f.d_pos)) (zero_le_one.trans c.one.1)
theorem adjoin_generator_comparison (a : j + k ≤ 3 * J) {B n u : ℕ} (b : affineHeight_1 ((c.Φ j k).cont_diff_at_complex_linear_apply t) ≤ B * (f.d ^ k * c.W)) (n1 : 1 ≤ n)
    (e : B ≤ n * ((u + 704 * f.d ^ 8) * c.D ^ 6)) : affineHeight_1 t ≤ n * c.θ u := by
  have h_le_5033 := c.one.1
  have : ∀ k, j + k ≤ 3 * J → (f.d : ℝ) ^ k * (c.m j * affineHeight_1 t - c.D * (c.C₀ * (c.τ + 1))) ≤
      c.m (j + k) * affineHeight_1 ((c.Φ j k).cont_diff_at_complex_linear_apply t) - c.D * (c.C₀ * (c.τ + 1)) := fun k => by
    induction k with
    | zero => exact fun _ => by rw [pow_zero, one_mul, show (c.Φ j 0).cont_diff_at_complex_linear_apply t = t from funext fun i => aeval_X _ _]; rfl
    | succ k ih =>
      intro a
      rw [pow_succ, show (c.Φ j (k + 1)).cont_diff_at_complex_linear_apply t = (c.φ (j + k)).cont_diff_at_complex_linear_apply ((c.Φ j k).cont_diff_at_complex_linear_apply t) from E291425.DifferentialLieComparison.composition_apply _ _ _]
      exact intertwine_and_conjugate_hom (ih (by omega)) (by exact_mod_cast (c.step (j + k) a).1) (c.ge _ a _) (Nat.cast_nonneg _)
        (Nat.cast_le.2 (c.le _ a)) (by exact_mod_cast c.two) (by positivity)
  refine (weighted_growth_inequality (this k a) (pow_pos (Nat.cast_pos.2 f.d_pos) _) (Nat.one_le_cast.2 (c.pr j).localized_indicator_weight_sub_eq) (Nat.cast_le.2 (c.le _ a))
    (Nat.cast_nonneg _) (ValuedFieldExtensions_6.affine_height_nonneg_2 _) (ValuedFieldExtensions_6.affine_height_nonneg_2 _) (Nat.cast_nonneg _) b h_le_5033 c.singleton_height_bound_iff).trans ?_
  rw [θ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast HomogeneousCoordinates.pow_le_pow_of_exponent_bound c.ad_on_lower_blocks n1 e) (zero_le_one.trans (h_le_5033.trans c.singleton_height_bound_iff))
theorem separating_polynomial_height_le (a : j ≤ 3 * J) : wed_100 @affineHeight_1 (c.ι j) ≤ (156 * c.D ^ 4 : ℕ) * (c.τ + c.U) ∧
    ∀ t, SeparatingPolynomialData (c.ι j) t → affineHeight_1 t ≤ (352 * c.D ^ 4 : ℕ) * (c.τ + c.U) :=
  general_position_height_bound (Fintype.card_fin 3).le (c.pr j).localized_indicator_weight_sub_eq (c.le j a) (c.pr j).hom.1 (c.pr j).nz ((c.gen j a).mono (Nat.mul_le_mul_left _
    ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos f.d_pos)))) subset_rfl) c.coordinate_degree_condition
    fun x y => add_le_add (c.low j a x y).1 (c.low j a x y).2
theorem pull (a : j + k ≤ 3 * J) {V : is_polynomial_map 2} (v : V.IsHomogeneous e) : ∃ x : base_field, x ≠ 0 ∧
    (c.Φ j k).pull (bind₁ (c.ι (j + k)) V) = C x * bind₁ (c.ι j) ((f.pow k).pull V) :=
  let ⟨x, x0, w⟩ := (power_series_map_of_derivations f _ c.toScaledLaurentMonomialData j k a).2
  ⟨x ^ e, pow_ne_zero _ x0, (bind₁_bind₁ _ _ _).trans (((congrArg (bind₁ · V) (funext w)).trans (E291425.aeval_smul_of_homogeneous_3 v (C x) _)).trans
    (congrArg₂ _ (map_pow C x e).symm (bind₁_bind₁ _ _ _).symm))⟩
theorem homogeneous_pullback_vanishing (a : j ≤ 2 * J) {V : is_polynomial_map 2} (v : V.IsHomogeneous e) (prime_bound_of_valuation_reduction : e ≤ k) {H n u : ℕ} (h : corrected_block_apply V ≤ H * (c.τ + c.U))
    (q : ¬ c.q (j + J) ∣ V) (z : eval (field_range_le_of_ratios_generate (c.ι j) t) ((f.pow J).pull V) = 0) (n1 : 1 ≤ n)
    (l : (k + 2) ^ 3 * c.D ^ 2 + (H + k * (156 * c.D ^ 4)) ≤ n * ((u + 704 * f.d ^ 8) * c.D ^ 6)) : affineHeight_1 t ≤ n * c.θ u := by
  have b : j + J ≤ 3 * J := by omega
  obtain ⟨x, -, w⟩ := c.pull b v
  refine c.adjoin_generator_comparison b ((ht.root v (c.pr _).hom.1 (mt (eval_eq_zero_iff_dvd (c.pr _) v).1 q) _ (((c.Φ j J).aeval_pull t _).symm.trans (by
    rw [w, map_mul]; exact mul_eq_zero_of_right _ ((witt_lift_and_cartier_image _ _ _).symm.trans z)))).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left c.automorphic_forms (Nat.cast_nonneg _)))) n1 l
  conv_rhs => rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul k, add_mul, add_mul, mul_assoc]
  exact add_le_add ((Nat.cast_le.2 (degree_sum_le_cubic_bound c.ad_on_lower_blocks (c.le _ b) prime_bound_of_valuation_reduction)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) c.coordinate_degree_condition))
    (add_le_add h (mul_le_mul (Nat.cast_le.2 prime_bound_of_valuation_reduction) (c.separating_polynomial_height_le b).1 (ValuedFieldExtensions_6.affine_height_nonneg_2 _) (Nat.cast_nonneg _)))
theorem affine_height_le_of_pullback_vanishes (a : j ≤ 2 * J) {V : is_polynomial_map 2} (v : LevelFieldConditions k V) {u : ℕ} (h : corrected_block_apply V ≤ k * (u * c.U)) (q : ¬ c.q (j + J) ∣ V)
    (z : eval (field_range_le_of_ratios_generate (c.ι j) t) ((f.pow J).pull V) = 0) : affineHeight_1 t ≤ (k + 2) ^ 3 * c.θ u := by
  exact_mod_cast c.homogeneous_pullback_vanishing a v.1.2 v.2 (H := k * u) (h.trans (by
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (zero_le_one.trans c.one.1)) (Nat.cast_nonneg _))) q z
    (Nat.pow_pos (Nat.succ_pos _)) (power_growth_estimate_of_le_pow c.ad_on_lower_blocks (Nat.pow_pos f.d_pos))
theorem homogeneous_quotient_span_eq_iff {i : ℕ} (a : i ≤ 2 * J) (b : j ≤ 2 * J) (n : i ≠ j) (u : ℕ) (z : eval (field_range_le_of_ratios_generate (c.ι j) t) (c.q i) = 0) : affineHeight_1 t ≤ c.θ u := by
  have l : i + J ≤ 3 * J := by omega
  have p := c.pr (i + J)
  have d := c.le _ l
  have d1 := c.ad_on_lower_blocks
  have s := c.coordinate_degree_condition
  obtain ⟨G, period_function_space, extend_with_witnesses, G2, assemble_complex_blocks⟩ := ht.exists_normalized_relation (P := fun _ : Unit => c.q (i + J)) (fun _ => p.hom.2)
    (fun x => p.prime.ne_zero (congrFun x ())) (fun (_ : c.X (i + J)) _ => 1) (fun x => field_range_le_of_ratios_generate (c.ι (i + J)) x.1)
    (J := c.D * (c.τ + c.U)) (by positivity) (fun x => by
      rw [ValuedFieldExtensions_6.affine_height_const, zero_add]
      exact mul_le_mul (Nat.cast_le.2 d) ((c.low _ l _ x.2).2.trans (le_add_of_nonneg_left (zero_le_one.trans c.one.1)))
        (ValuedFieldExtensions_6.affine_height_nonneg_2 _) (Nat.cast_nonneg _)) (fun x => by simp [witt_lift_and_cartier_image, p.on]) (c := 8 * c.D ^ 3) (by
      rw [Fintype.card_fin, Fintype.card_unit, one_mul]
      exact (Nat.pow_le_pow_left (show c.m (i + J) + 1 ≤ 2 * c.D by omega) _).trans_eq (by ring))
  have g : bind₁ (c.ι (i + J)) (G ()) = 0 := AlgebraicCoordinates_1.general_position_iff.1 (c.gen _ l) _ _ ((extend_with_witnesses ()).aeval _ p.hom.1)
    (((Nat.mul_le_mul d d).trans_eq (sq _).symm).trans ((Nat.le_mul_of_pos_left _ (Nat.pow_pos f.d_pos)).trans
      (Nat.le_mul_of_pos_left _ two_pos))) fun x y => by simpa [witt_lift_and_cartier_image] using G2 ⟨x, y⟩
  obtain ⟨x, x0, w⟩ := c.pull l (extend_with_witnesses ())
  rw [g, map_zero, eq_comm, mul_eq_zero_iff_left (C_ne_zero.2 x0), eval_eq_zero_iff_dvd (c.pr i) ((f.pow J).is_homogeneous_pull (extend_with_witnesses ()))] at w
  have r := mul_pow_add_sq_le (a := 8) (j := 2) (Nat.one_le_cast.2 d1) s
  simpa using c.homogeneous_pullback_vanishing b (extend_with_witnesses ()) d (H := 72 * c.D ^ 6) ((ht.height_le_of_signed_coefficients (P := G) (y := fun α : (G ()).support => (G ()).coeff α) fun α => .inr ⟨(), α.1, .inl rfl⟩).trans (by
    push_cast at assemble_complex_blocks r ⊢; linarith)) (fun v => by
      have := (c.bound_of_disjoint_prime_supports (S := {i + J, j + J}) (fun y => period_function_space (funext fun _ => y)) (by
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        exact ⟨⟨l, (eval_eq_zero_iff_dvd p (extend_with_witnesses ())).1 g⟩, by omega, v⟩)).trans (extend_with_witnesses ()).totalDegree_le
      rw [Finset.sum_pair (by omega)] at this
      have := (c.pr (j + J)).localized_indicator_weight_sub_eq
      omega) (zero_dvd_iff.1 (z ▸ map_dvd (eval _) w)) le_rfl (polynomial_bound_by_sixth_power (u := u) d1 (Nat.pow_pos f.d_pos))
theorem matrix_submodule_bound_combined (a : j ≤ 2 * J) (b : k ≤ J) (u : ℕ) (z : CompactDomainData (fun i => bind₁ (c.ι j) ((f.pow k).F i)) t) : affineHeight_1 t ≤ c.θ u := by
  have l : j + J ≤ 3 * J := by omega
  have d1 := c.ad_on_lower_blocks
  have d2 : 0 < f.d ^ 8 := Nat.pow_pos f.d_pos
  have h_le_5033 := c.one.1
  obtain ⟨x, -, w⟩ := (power_series_map_of_derivations f _ c.toScaledLaurentMonomialData j J l).2
  have y := (SeparatingPolynomialData.post z (f.pow (J - k)).F).smul x
  rw [show (fun i => C x * bind₁ (fun i => bind₁ (c.ι j) ((f.pow k).F i)) ((f.pow (J - k)).F i)) =
    fun i => bind₁ (c.Φ j J).F (c.ι (j + J) i) from funext fun i => ((w i).trans (by
      rw [show f.pow J = _ from (congrArg _ (Nat.add_sub_cancel' b).symm).trans (f.iterate_add_1 k (J - k))]
      exact congrArg _ (bind₁_bind₁ _ _ _))).symm] at y
  refine le_of_le_of_eq ?_ (show (1 : ℕ) * c.θ u = _ by rw [Nat.cast_one, one_mul])
  rcases y.comp with y | y
  · obtain ⟨i, ist_101, y⟩ := exists_separating_factor _ _ y
    have s : j + i < 3 * J := by omega
    refine c.adjoin_generator_comparison s.le (((general_position_height_bound (by simp) (c.φ _).d_pos (c.step _ s).2.1 (c.φ _).hom (c.φ _).common_zero_eq_zero ((c.gen _ s.le).mono
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos d1))) subset_rfl) (by linarith)
      fun x y => add_le_add (c.low _ s.le x y).1 (c.prime_degree_bounds_map_cast_int_matrix _ s x y)).2 _ y).trans ?_) le_rfl (B := 704 * f.d ^ 8)
      (((Nat.le_add_left _ u).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos d1))).trans_eq (one_mul _).symm)
    refine le_of_eq_of_le (by push_cast; ring) (mul_le_mul_of_nonneg_left (c.singleton_height_bound_iff.trans (le_mul_of_one_le_left
      (zero_le_one.trans (h_le_5033.trans c.singleton_height_bound_iff)) (one_le_pow₀ (Nat.one_le_cast.2 f.d_pos)))) (Nat.cast_nonneg _))
  · exact c.adjoin_generator_comparison l (((c.separating_polynomial_height_le l).2 _ y).trans (mul_le_mul_of_nonneg_left c.automorphic_forms (Nat.cast_nonneg _))) le_rfl
      ((Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right d1 (by norm_num))).trans_eq (one_mul _).symm)
end LocalMatrixApproximation

end
end ArithmeticPolynomials_5.C.HomogeneousCoordinates
