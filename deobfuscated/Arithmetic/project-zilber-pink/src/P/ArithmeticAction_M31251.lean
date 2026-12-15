import P.ExistsNonzeroMinorAndLargerVanish_M81994

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.matrix_analytic_at
open Matrix Complex finite_scale_index
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal derivation_to_triples stacked_period_matrix PlaceSpecialization)
section
variable {n G N : ℕ} {L : IntegralLieBracket n} {φ : complex_coordinate_condition n ℂ →ₗ[ℂ] upper_half_plane_relation G ℂ} {T T' : WittCoordinateLift G} {μ : complex_coordinate_condition n ℂ}

theorem exists_valuation_residue_factorization {a b : Type} [Fintype a] [DecidableEq a] {A B : Matrix a b ℂ} (h : ∀ x, x ᵥ* A = x ᵥ* B) : A = B := by
  ext i j; simpa using congrFun (h (Pi.single i 1)) j
theorem det_mul_coordinate_mem (ψ : complex_coordinate_condition n ℂ →ₗ[ℂ] complex_coordinate_condition N ℂ) (x : complex_coordinate_condition n ℂ) : x ᵥ* (of fun i => ψ (Pi.single i 1)) = ψ x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  ext j; simp [vecMul, dotProduct]
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b]
omit [Fintype a] [DecidableEq a] in
theorem analytic_at_matrix_mul_entry {A : E → Matrix a b ℂ} {B : E → Matrix b c ℂ} (h : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x)
    (h' : ∀ i j, AnalyticAt ℂ (fun z => B z i j) x) (i j) : AnalyticAt ℂ (fun z => (A z * B z) i j) x := by
  simp only [mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (h i k).mul (h' k j)
theorem analytic_at_det_2 {A : E → Matrix a a ℂ} (h : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x) : AnalyticAt ℂ (fun z => (A z).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem analytic_at_matrix_inverse_entry {A : E → Matrix a a ℂ} (h : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x) (o : (A x).det ≠ 0) (i j) :
    AnalyticAt ℂ (fun z => (A z)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply, smul_eq_mul]
  refine ((analytic_at_det_2 h).inv o).mul (analytic_at_det_2 fun k l => ?_)
  by_cases e : k = j
  · simp only [updateRow_apply, ite_eq_left e]; exact analyticAt_const
  · simp only [updateRow_apply, ite_eq_right e]; exact h k l
omit [DecidableEq a] in
theorem analytic_at_quartic_coordinate {F : a → b → ℂ} (i j) : AnalyticAt ℂ (fun z : a → b → ℂ => z i j) F :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : b => ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : a => b → ℂ) i)).analyticAt F
end
theorem analytic_at_eval_two_witt_period (X : upper_half_plane_relation G ℂ) (T : Fin G → Fin G → ℂ) (a b) :
    AnalyticAt ℂ (fun T : Fin G → Fin G → ℂ => (derivation_to_triples (of T) * X * stacked_period_matrix (of T)) a b) T := by
  refine analytic_at_matrix_mul_entry (A := fun T => derivation_to_triples (of T) * X) (B := fun T => stacked_period_matrix (of T))
    (analytic_at_matrix_mul_entry (A := fun T => derivation_to_triples (of T)) (B := fun _ => X) ?_ fun _ _ => analyticAt_const) ?_ a b
  · rintro a (b | b)
    · simp only [derivation_to_triples, fromCols_apply_inl]; exact analyticAt_const
    · simp only [derivation_to_triples, fromCols_apply_inr]; exact (analytic_at_quartic_coordinate a b).neg
  · rintro (a | a) b
    · simp only [stacked_period_matrix, fromRows_apply_inl, of_apply]; exact analytic_at_quartic_coordinate a b
    · simp only [stacked_period_matrix, fromRows_apply_inr]; exact analyticAt_const

theorem symplectic_pairing_eq_dot_difference (h : T.IsSymm) : (stacked_period_matrix T)ᵀ * J (Fin G) ℂ = derivation_to_triples T := by
  rw [stacked_period_matrix, derivation_to_triples, transpose_fromRows, J, fromCols_mul_fromBlocks, h.eq]; simp
theorem relation_mul_period_eq_zero (T : WittCoordinateLift G) : derivation_to_triples T * stacked_period_matrix T = 0 := by rw [derivation_to_triples, stacked_period_matrix, fromCols_mul_fromRows]; simp
theorem linear_combination_zero_iff_derivative_zero {b : Type} {Z : Matrix (power_series_order_ideal G) b ℂ} (h : derivation_to_triples T * Z = 0) : Z = stacked_period_matrix T * Z.toRows₂ := by
  rw [← fromRows_toRows Z, derivation_to_triples, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at h
  rw [stacked_period_matrix, fromRows_mul, Matrix.one_mul, ← h, fromRows_toRows]
theorem factor_of_mul_period_eq_zero_1 {b : Type} {Z : Matrix b (power_series_order_ideal G) ℂ} (h : Z * stacked_period_matrix T = 0) : Z = Z.toCols₁ * derivation_to_triples T := by
  rw [← fromCols_toCols Z, stacked_period_matrix, fromCols_mul_fromRows, Matrix.mul_one] at h
  rw [derivation_to_triples, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← eq_neg_of_add_eq_zero_right h, fromCols_toCols]
theorem lower_block_mul_period (T : WittCoordinateLift G) : fromCols (0 : WittCoordinateLift G) (1 : WittCoordinateLift G) * stacked_period_matrix T = 1 := by rw [stacked_period_matrix, fromCols_mul_fromRows]; simp
theorem germ_span_eq_of_mutual_mem {X : upper_half_plane_relation G ℂ} (h : PlaceSpecialization X) : Xᵀ * J (Fin G) ℂ = -(J (Fin G) ℂ * X) := eq_neg_of_add_eq_zero_left h

def ev (φ : complex_coordinate_condition n ℂ →ₗ[ℂ] upper_half_plane_relation G ℂ) (T : WittCoordinateLift G) : complex_coordinate_condition n ℂ →ₗ[ℂ] WittCoordinateLift G where
  toFun x := derivation_to_triples T * φ x * stacked_period_matrix T
  map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem eval_eq_quadratic_remainder (x : complex_coordinate_condition n ℂ) : ev φ T x = derivation_to_triples T * φ x * stacked_period_matrix T := rfl
theorem block_action_expansion {x : complex_coordinate_condition n ℂ} {a b d : WittCoordinateLift G} (h : φ x = fromBlocks a b 0 d) : ev φ T x = a * T + (b - T * d) := by
  rw [eval_eq_quadratic_remainder, h, derivation_to_triples, stacked_period_matrix, fromCols_mul_fromBlocks, fromCols_mul_fromRows]; simp [sub_eq_add_neg]
structure LieRepresentationData (L : IntegralLieBracket n) (φ : complex_coordinate_condition n ℂ →ₗ[ℂ] upper_half_plane_relation G ℂ) : Prop where
  inj : Function.Injective φ
  sp : ∀ x, PlaceSpecialization (φ x)
  exists_integral_commutator_expansion : ∀ x y, φ (ad L ℂ x *ᵥ y) = φ x * φ y - φ y * φ x
  tr : ∀ S : WittCoordinateLift G, S.IsSymm → ∃ x, φ x = fromBlocks 0 S 0 0
  h : ∃ x, φ x = fromBlocks 1 0 0 (-1)
def PairedRepresentationBounds (φ : complex_coordinate_condition n ℂ →ₗ[ℂ] upper_half_plane_relation G ℂ) (T : WittCoordinateLift G) (μ : complex_coordinate_condition n ℂ) : Prop := T.IsSymm ∧ φ μ * stacked_period_matrix T = (2 : ℂ)⁻¹ • stacked_period_matrix T
namespace LieRepresentationData
variable (R : LieRepresentationData L φ)
include R
theorem sym (h : T.IsSymm) (x : complex_coordinate_condition n ℂ) : (ev φ T x).IsSymm := by
  rw [IsSymm, eval_eq_quadratic_remainder, ← symplectic_pairing_eq_dot_difference h, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
    Matrix.mul_neg, ← Matrix.mul_assoc (φ x)ᵀ, germ_span_eq_of_mutual_mem (R.sp x), Matrix.neg_mul, neg_neg]
  simp only [Matrix.mul_assoc]
variable (h : PairedRepresentationBounds φ T μ)
include h
theorem uniform_points_of_dehomogenization_2 : derivation_to_triples T * φ μ = -((2 : ℂ)⁻¹ • derivation_to_triples T) := by
  rw [← symplectic_pairing_eq_dot_difference h.1, Matrix.mul_assoc, ← neg_neg (J _ _ * φ μ), ← germ_span_eq_of_mutual_mem (R.sp μ), Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul,
    h.2, transpose_smul, Matrix.smul_mul]
theorem eval_ad_eq_neg (x : complex_coordinate_condition n ℂ) : ev φ T (ad L ℂ μ *ᵥ x) = -ev φ T x := by
  rw [eval_eq_quadratic_remainder, eval_eq_quadratic_remainder, R.exists_integral_commutator_expansion, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, R.uniform_points_of_dehomogenization_2 h, ← Matrix.mul_assoc, Matrix.mul_assoc _ (φ μ),
    h.2, Matrix.neg_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
  module
theorem local_bound_matrix_image {x : complex_coordinate_condition n ℂ} (e : ev φ T x = 0) : ad L ℂ μ *ᵥ ad L ℂ μ *ᵥ x = ad L ℂ μ *ᵥ x := by
  have a := linear_combination_zero_iff_derivative_zero (T := T) (Z := 1 + (φ μ + φ μ)) (by
    rw [Matrix.mul_add, Matrix.mul_add, R.uniform_points_of_dehomogenization_2 h, Matrix.mul_one]; module)
  have b := factor_of_mul_period_eq_zero_1 (T := T) (Z := 1 - (φ μ + φ μ)) (by
    rw [Matrix.sub_mul, Matrix.add_mul, h.2, Matrix.one_mul]; module)
  have c : ∀ X : upper_half_plane_relation G ℂ, derivation_to_triples T * X * stacked_period_matrix T = 0 → (1 - (φ μ + φ μ)) * X * (1 + (φ μ + φ μ)) = 0 := fun X e => by
    rw [a, b, ← Matrix.mul_assoc, Matrix.mul_assoc _ (derivation_to_triples T), Matrix.mul_assoc _ _ (stacked_period_matrix T), e, Matrix.mul_zero, Matrix.zero_mul]
  have c1 := c 1 (by rw [Matrix.mul_one, relation_mul_period_eq_zero])
  have c2 := c _ e
  refine R.inj (smul_right_injective _ (by norm_num : (2 + 2 : ℂ) ≠ 0) ?_)
  simp only [R.exists_integral_commutator_expansion, add_smul, two_smul]
  linear_combination (norm := noncomm_ring) 2 * c2 - c1 * φ x - φ x * c1
theorem inf_binary_row_kernel : LinearMap.ker (ev φ T) = LinearMap.range (ad L ℂ μ + 1).mulVecLin := by
  refine le_antisymm (fun x e => ?_) ?_
  · refine ⟨x - (2 : ℂ)⁻¹ • ad L ℂ μ *ᵥ x, ?_⟩
    rw [mulVecLin_apply, add_mulVec, one_mulVec, mulVec_sub, mulVec_smul, R.local_bound_matrix_image h e]; module
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, map_add, R.eval_ad_eq_neg h, neg_add_cancel]
theorem mem_adjoin_iff_exists_preimage (S : WittCoordinateLift G) : S ∈ LinearMap.range (ev φ T) ↔ S.IsSymm :=
  ⟨by rintro ⟨x, rfl⟩; exact R.sym h.1 x, fun s => (R.tr S s).imp fun x e => by simp [block_action_expansion e]⟩
theorem exists_symmetric_coordinate_maps (e : N = n - (ad L ℂ μ + 1).rank) : ∃ (l : WittCoordinateLift G →ₗ[ℂ] complex_coordinate_condition N ℂ) (l' : complex_coordinate_condition N ℂ →ₗ[ℂ] WittCoordinateLift G),
    (∀ w, l (l' w) = w ∧ (l' w).IsSymm) ∧ ∀ S : WittCoordinateLift G, S.IsSymm → l' (l S) = S := by
  have k := (ev φ T).finrank_range_add_finrank_ker
  rw [R.inf_binary_row_kernel h, Module.finrank_fin_fun] at k
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.range (ev φ T)) (n := N) ((Nat.eq_sub_of_add_eq k).trans e.symm)
  obtain ⟨l, q⟩ := ((LinearMap.range (ev φ T)).subtype ∘ₗ b.equivFun.symm.toLinearMap).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp b.equivFun.symm.injective))
  refine ⟨l, _, fun w => ⟨LinearMap.congr_fun q w, (R.mem_adjoin_iff_exists_preimage h _).1 (b.equivFun.symm w).2⟩, fun S s => ?_⟩
  obtain ⟨w, e⟩ := b.equivFun.symm.surjective ⟨S, (R.mem_adjoin_iff_exists_preimage h S).2 s⟩
  obtain rfl : (b.equivFun.symm w).1 = S := congrArg Subtype.val e
  exact congrArg (fun z => (b.equivFun.symm z).1) (LinearMap.congr_fun q w)
omit h
theorem exists_homogeneous_of_bounded_polynomial {l : WittCoordinateLift G →ₗ[ℂ] complex_coordinate_condition N ℂ} {l' : complex_coordinate_condition N ℂ →ₗ[ℂ] WittCoordinateLift G} (q : ∀ w, l (l' w) = w ∧ (l' w).IsSymm)
    (q' : ∀ S : WittCoordinateLift G, S.IsSymm → l' (l S) = S) :
    ∃ (B : WittCoordinateLift G → Fin n → Fin N → ℂ) (t : (Fin n → Fin N → ℂ) → Fin G → Fin G → ℂ),
      Differentiable ℂ (fun T : Fin G → Fin G → ℂ => B (of T)) ∧ (∀ F, (of (t F)).IsSymm) ∧ ∀ T μ, PairedRepresentationBounds φ T μ →
        ((ad L ℂ μ)ᵀ * of (B T) = -of (B T) ∧ (of (B T)).rank = N) ∧
        (∀ F, (ad L ℂ μ)ᵀ * of F = -of F → (of F).rank = N → of (t F) = T ∧ AnalyticAt ℂ t F) ∧
        ∀ (p : upper_half_plane_relation G ℂ) (a : transform_compatible n ℂ) T', pᵀ * J (Fin G) ℂ * p = J (Fin G) ℂ → (∀ x, φ (a *ᵥ x) * p = p * φ x) → PairedRepresentationBounds φ T' (a *ᵥ μ) →
          ∃ d : WittCoordinateLift G, p * stacked_period_matrix T = stacked_period_matrix T' * d ∧ d.det ≠ 0 ∧
            aᵀ * of (B T') * (of fun i => l (dᵀ * l' (Pi.single i 1) * d)) = of (B T) := by
  choose A eA using fun j : Fin N => R.tr _ (q (Pi.single j 1)).2
  obtain ⟨η, eη⟩ := R.h
  have vA : ∀ T w, ev φ T (w ᵥ* of A) = l' w := fun T w => LinearMap.congr_fun
    ((Pi.basisFun ℂ (Fin N)).ext (f₁ := ev φ T ∘ₗ (of A).vecMulLinear) (f₂ := l') fun j => by
      have : (of A).row j = A j := rfl
      simp [this, block_action_expansion (eA j)]) w
  have quadratic_residual_le_two : ∀ T x, x ᵥ* (of fun i => l (ev φ T (Pi.single i 1))) = l (ev φ T x) := fun T x => det_mul_coordinate_mem (l ∘ₗ ev φ T) x
  refine ⟨fun T i => l (ev φ T (Pi.single i 1)), fun F => l' (((2 : ℂ)⁻¹ • η) ᵥ* (of F * (of A * of F)⁻¹)),
    differentiable_pi.2 fun i T => ?_, fun F => (q _).2, fun T μ h => ⟨⟨exists_valuation_residue_factorization fun x => ?_, ?_⟩, fun F e k => ?_, fun p a T' s c h' => ?_⟩⟩
  · exact (((LinearMap.toContinuousLinearMap (l ∘ₗ (ofLinearEquiv ℂ).toLinearMap)).analyticAt _).comp
      (f := fun T : Fin G → Fin G → ℂ => fun a b => (derivation_to_triples (of T) * φ (Pi.single i 1) * stacked_period_matrix (of T)) a b)
      (analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.2 fun b => analytic_at_eval_two_witt_period _ T a b)).differentiableAt
  · rw [← vecMul_vecMul, vecMul_transpose, vecMul_neg, quadratic_residual_le_two, quadratic_residual_le_two, R.eval_ad_eq_neg h, map_neg]
  · refine le_antisymm (rank_le_width _) ?_
    have : of A * (of fun i => l (ev φ T (Pi.single i 1))) = 1 := exists_valuation_residue_factorization fun w => by
      rw [← vecMul_vecMul, quadratic_residual_le_two, vA, vecMul_one, (q w).1]
    have k := rank_mul_le_right (of A) (of fun i => l (ev φ T (Pi.single i 1)))
    rwa [this, rank_one, Fintype.card_fin] at k
  · have f : of F = (of fun i => l (ev φ T (Pi.single i 1))) * (of A * of F) := exists_valuation_residue_factorization fun x => by
      obtain ⟨z, u⟩ := (R.inf_binary_row_kernel h).le (show ev φ T (x - l (ev φ T x) ᵥ* of A) = 0 by
        rw [map_sub, vA, q' _ (R.sym h.1 x), sub_self])
      rw [← vecMul_vecMul, ← vecMul_vecMul, quadratic_residual_le_two, ← sub_eq_zero, ← sub_vecMul, ← u, mulVecLin_apply, ← vecMul_transpose,
        vecMul_vecMul, transpose_add, Matrix.add_mul, e, transpose_one, Matrix.one_mul, neg_add_cancel, vecMul_zero]
    have o : (of A * of F).det ≠ 0 := fun o => by
      obtain ⟨v, v0, v1⟩ := exists_mulVec_eq_zero_iff.2 o
      have u := (of F).mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fin_fun, ← Matrix.rank, k, add_eq_left, Submodule.finrank_eq_zero] at u
      exact v0 ((LinearMap.ker_eq_bot'.1 u) v (by rw [mulVecLin_apply, f, ← mulVec_mulVec, v1, mulVec_zero]))
    refine ⟨?_, ((LinearMap.toContinuousLinearMap ((ofLinearEquiv ℂ).symm.toLinearMap ∘ₗ l')).analyticAt _).comp
      (f := fun F : Fin n → Fin N → ℂ => ((2 : ℂ)⁻¹ • η) ᵥ* (of F * (of A * of F)⁻¹)) (analyticAt_pi_iff.2 fun j =>
        Finset.analyticAt_fun_sum (f := fun i (F : Fin n → Fin N → ℂ) => ((2 : ℂ)⁻¹ • η) i * (of F * (of A * of F)⁻¹) i j) Finset.univ fun i _ =>
          analyticAt_const.mul (analytic_at_matrix_mul_entry (A := fun F => of F) analytic_at_quartic_coordinate
          (analytic_at_matrix_inverse_entry (A := fun F => of A * of F) (analytic_at_matrix_mul_entry (B := fun F => of F) (fun _ _ => analyticAt_const) analytic_at_quartic_coordinate) o) i j))⟩
    show l' (_ ᵥ* (of F * _)) = T
    nth_rw 1 [f]
    rw [Matrix.mul_assoc, mul_nonsing_inv _ (Ne.isUnit o), Matrix.mul_one, quadratic_residual_le_two, q' _ (R.sym h.1 _), map_smul, block_action_expansion eη,
      one_mul, mul_neg, mul_one]
    module
  · have z : derivation_to_triples T' * (p * stacked_period_matrix T) = 0 := by
      have u : derivation_to_triples T' * (φ (a *ᵥ μ) * p) * stacked_period_matrix T = derivation_to_triples T' * (p * φ μ) * stacked_period_matrix T := by rw [c]
      rw [← Matrix.mul_assoc, R.uniform_points_of_dehomogenization_2 h', Matrix.mul_assoc (derivation_to_triples T'), Matrix.mul_assoc p, h.2, Matrix.neg_mul, Matrix.neg_mul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc, neg_eq_iff_add_eq_zero, ← add_smul] at u
      exact (smul_eq_zero_iff_right (by norm_num)).1 u
    obtain ⟨d, e⟩ : ∃ d, p * stacked_period_matrix T = stacked_period_matrix T' * d := ⟨_, linear_combination_zero_iff_derivative_zero z⟩
    refine ⟨d, e, (isUnit_det_of_left_inverse
      (B := fromCols (0 : WittCoordinateLift G) (1 : WittCoordinateLift G) * (-J (Fin G) ℂ * (pᵀ * J (Fin G) ℂ)) * stacked_period_matrix T') ?_).ne_zero, exists_valuation_residue_factorization fun x => ?_⟩
    · rw [Matrix.mul_assoc, ← e, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ p, Matrix.mul_assoc _ _ p, s, neg_mul, J_squared, neg_neg,
        Matrix.mul_one, lower_block_mul_period]
    · rw [← vecMul_vecMul, ← vecMul_vecMul, vecMul_transpose, quadratic_residual_le_two, quadratic_residual_le_two]
      refine (det_mul_coordinate_mem (l ∘ₗ LinearMap.mulLeftRight ℂ (dᵀ, d) ∘ₗ l') _).trans (congrArg l ?_)
      show dᵀ * l' _ * d = _
      rw [q' _ (R.sym h'.1 _), eval_eq_quadratic_remainder, eval_eq_quadratic_remainder, ← symplectic_pairing_eq_dot_difference h.1, ← symplectic_pairing_eq_dot_difference h'.1]
      calc _ = (stacked_period_matrix T' * d)ᵀ * J (Fin G) ℂ * φ (a *ᵥ x) * (stacked_period_matrix T' * d) := by simp only [transpose_mul, Matrix.mul_assoc]
        _ = (stacked_period_matrix T)ᵀ * (pᵀ * J (Fin G) ℂ * (φ (a *ᵥ x) * p)) * stacked_period_matrix T := by simp only [← e, transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [c, ← Matrix.mul_assoc _ p, s, ← Matrix.mul_assoc]
end LieRepresentationData

section
open is_admissible_matrix (local_component_lifting low idempotent_glue_mul bounded_aeval_of_common_denominator)
variable {g r : ℕ}
theorem sum_symmetric_single_eq {S : WittCoordinateLift r} (h : S.IsSymm) : ∑ i, ∑ j, (S i j / 2) • (single i j 1 + single j i 1 : WittCoordinateLift r) = S := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, single_apply, ite_and, smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]
  rw [h.apply a b]; ring
theorem lift_zero_blocks (S : WittCoordinateLift r) : bounded_aeval_of_common_denominator 0 0 (0 : is_admissible_matrix.is_projective_tensor_power g r ℂ) S = fromBlocks 0 (idempotent_glue_mul g S) 0 0 := by
  ext a b
  obtain ⟨a, rfl⟩ := (is_admissible_matrix.spe_100 g r).surjective a
  obtain ⟨b, rfl⟩ := (is_admissible_matrix.spe_100 g r).surjective b
  rcases a with (a | a) | a | a <;> rcases b with (b | b) | b | b <;> simp [bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul, is_admissible_matrix.spe_100, idempotent_glue_mul]
theorem period_factor_eq_lower_blocks {p : upper_half_plane_relation G ℂ} {d : WittCoordinateLift G} (e : p * stacked_period_matrix T = stacked_period_matrix T' * d) : d = p.toBlocks₂₁ * T + p.toBlocks₂₂ := by
  have := congrArg toRows₂ e
  rw [← fromBlocks_toBlocks p, stacked_period_matrix, stacked_period_matrix, fromBlocks_mul_fromRows, fromRows_mul] at this
  simpa using this.symm
theorem det_block_column_product {γ : upper_half_plane_relation G ℤ} (h : (SiegelGeometry.den γ T).det ≠ 0) : γ.map (Int.cast : ℤ → ℂ) * stacked_period_matrix T = stacked_period_matrix (SiegelGeometry.arithmeticAction_1 γ T) * SiegelGeometry.den γ T := by
  rw [stacked_period_matrix, stacked_period_matrix, fromRows_mul, SiegelGeometry.arithmeticAction_1, nonsing_inv_mul_cancel_right _ _ (Ne.isUnit h), SiegelGeometry.den]
  conv_lhs => rw [← fromBlocks_toBlocks (γ.map _), fromBlocks_mul_fromRows]
  simp
def eventually_bounded_family_relation_of_mem_adjoin (T : WittCoordinateLift (g + r)) : ℝ := ((local_component_lifting T).map im).det
theorem period_symplectic_pairing (h : T.IsSymm) : (stacked_period_matrix T)ᴴ * J (Fin G) ℂ * stacked_period_matrix T = (2 * I) • (T.map im).map ofReal := by
  rw [stacked_period_matrix, conjTranspose_fromRows_eq_fromCols_conjTranspose, J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  ext a b
  simp [conjTranspose_apply, h.apply a b, Complex.ext_iff]
  ring
theorem period_determinant_transform {T T' d : WittCoordinateLift (g + r)} {p : upper_half_plane_relation (g + r) ℂ} (h : T.IsSymm) (h' : T'.IsSymm) (c : pᴴ = pᵀ)
    (s : pᵀ * J _ ℂ * p = J _ ℂ) (l : ∀ j, p *ᵥ low ℂ g j = low ℂ g j) (e : p * stacked_period_matrix T = stacked_period_matrix T' * d) : eventually_bounded_family_relation_of_mem_adjoin T = ‖d.det‖ ^ 2 * eventually_bounded_family_relation_of_mem_adjoin T' := by
  have a : (T.map im).map ofReal = dᴴ * (T'.map im).map ofReal * d :=
    smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by
      show (2 * I) • _ = (2 * I) • _
      rw [← smul_mul_assoc, ← mul_smul_comm, ← period_symplectic_pairing h, ← period_symplectic_pairing h']
      calc _ = (p * stacked_period_matrix T)ᴴ * J (Fin (g + r)) ℂ * (p * stacked_period_matrix T) := by
            conv_lhs => rw [← s]
            simp only [conjTranspose_mul, c, Matrix.mul_assoc]
        _ = _ := by simp only [e, conjTranspose_mul, Matrix.mul_assoc])
  have u : ∀ (T : WittCoordinateLift (g + r)) j, low ℂ g j ᵥ* J (Fin (g + r)) ℂ ᵥ* stacked_period_matrix T = -Pi.single (Fin.natAdd g j) 1 := fun T j => by
    rw [vecMul_vecMul, J, stacked_period_matrix, fromBlocks_mul_fromRows]
    ext b; simp [low, one_apply, Pi.single_apply, eq_comm]
  have v : ∀ j b, d (Fin.natAdd g j) b = (Pi.single (Fin.natAdd g j) 1 : Fin (g + r) → ℂ) b := fun j b => by
    have := u T j
    rw [← s, ← vecMul_vecMul, ← vecMul_vecMul, vecMul_transpose, l, vecMul_vecMul _ p, e, ← vecMul_vecMul, u,
      neg_vecMul, neg_inj] at this
    simpa using congrFun this b
  have w : d.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks (local_component_lifting d) (is_admissible_matrix.adjoint_conjugate_bracket_coordinates d) 0 1 := by
    ext (a | a) (b | b)
    exacts [rfl, rfl, (v a _).trans (by simp [Pi.single_apply, Fin.ext_iff]; omega),
      (v a _).trans (by simp [Pi.single_apply, one_apply, eq_comm])]
  have x : d.det = (local_component_lifting d).det := by rw [← det_submatrix_equiv_self finSumFinEquiv, w, det_fromBlocks_zero₂₁, det_one, mul_one]
  have y := congrArg (fun A : WittCoordinateLift (g + r) => (A.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁.det) a
  simp only [← submatrix_mul_equiv _ _ _ finSumFinEquiv, ← conjTranspose_submatrix, w] at y
  rw [← fromBlocks_toBlocks (((T'.map im).map ofReal).submatrix _ _), fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_multiply] at y
  simp only [toBlocks_fromBlocks₁₁, conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, det_mul, det_conjTranspose] at y
  have k : ∀ T : WittCoordinateLift (g + r), (((T.map im).map ofReal).submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁.det = (eventually_bounded_family_relation_of_mem_adjoin T : ℂ) :=
    fun T => (ofRealHom.map_det ((local_component_lifting T).map im)).symm
  rw [k, k, ← x, mul_right_comm, star_def, conj_mul'] at y
  exact_mod_cast y
theorem det_add_lower_bound {c : ℝ} (c0 : 0 < c) {τ : WittCoordinateLift g} (h : SiegelGeometry.Med_100 c τ) : (c ^ 2) ^ g ≤ (τ.map im).det := by
  have H := h.1.2.isHermitian
  rw [H.det_eq_prod_eigenvalues, ← Fin.prod_const]
  gcongr with i
  have a := h.2.2.2.1 (H.eigenvectorBasis i)
  have b : ⇑(H.eigenvectorBasis i) ⬝ᵥ ⇑(H.eigenvectorBasis i) = 1 := by
    have := EuclideanSpace.real_norm_sq_eq (H.eigenvectorBasis i)
    rw [H.eigenvectorBasis.orthonormal.1 i] at this
    simpa [dotProduct, pow_two] using this.symm
  rw [H.mulVec_eigenvectorBasis, dotProduct_smul, b, smul_eq_mul, mul_one] at a
  refine le_trans ?_ a
  rw [pow_two, ← mul_one (c * c), ← b, mul_assoc, dotProduct, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) c0.le
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (h.2.1 j) (mul_self_nonneg _)
end

end

open SiegelGeometry (GermExpressionBound exists_derivation_over_algebraic_extension)
open is_admissible_matrix (theta_coordinate_value_pow_four_transform is_semisimple_ad_of_commuting local_component_lifting low bounded_aeval_of_common_denominator idempotent_glue_mul block_coordinate_linearity_and_recovery exists_action_period_matrix_bound upper_half_plane_action_laws analytic_continuity_condition_1)
variable {n g r : ℕ} {𝔲 : is_admissible_matrix.Sub r} {D : ApproximateRootTranslations n} {ρ : complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ} {T : WittCoordinateLift (g + r)} {μ : complex_coordinate_condition n ℂ}
  {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K']

theorem map_coordinate_matrix_1 (f : K →+* K') (x : complex_coordinate_condition n K) : exi_111 ρ K' (f ∘ x) = f.mapMatrix (exi_111 ρ K x) := by
  ext a b; simp [exi_111, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem representation_map_rat (x : complex_coordinate_condition n ℚ) : exi_111 ρ K (derivation_valuation_bound_mono K x) = (ρ x).map Rat.cast := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  ext a b
  simp [exi_111, derivation_valuation_bound_mono, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem period_map_absolute_value_bound.map (f : K →+* K') {p : upper_half_plane_relation (g + r) K} {a : transform_compatible n K} (h : period_map_absolute_value_bound ρ K p a) : period_map_absolute_value_bound ρ K' (p.map f) (a.map f) := by
  have l : ∀ {ι : Type} [DecidableEq ι] (i : ι), (Pi.single i 1 : ι → K') = f ∘ Pi.single i 1 := fun i => funext fun k => by
    simp [Pi.single_apply, apply_ite f]
  refine ⟨SymplecticGroup.mem_iff'.2 ?_, fun j => funext fun k => ?_, fun x => ?_⟩
  · rw [← Matrix.map_J _ f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, SymplecticGroup.mem_iff'.1 h.1]
  · rw [low, l, ← RingHom.map_mulVec]
    exact congrArg f (congrFun (h.2.1 j) k)
  · refine LinearMap.congr_fun ((Pi.basisFun K' (Fin n)).ext
      (f₁ := LinearMap.mulRight K' (p.map f) ∘ₗ exi_111 ρ K' ∘ₗ (a.map f).mulVecLin) (f₂ := LinearMap.mulLeft K' (p.map f) ∘ₗ exi_111 ρ K')
      fun i => ?_) x
    show exi_111 ρ K' (a.map f *ᵥ _) * f.mapMatrix p = f.mapMatrix p * exi_111 ρ K' _
    rw [Pi.basisFun_apply, l, show a.map f *ᵥ (f ∘ Pi.single i 1) = f ∘ (a *ᵥ Pi.single i 1) from
      funext fun k => (RingHom.map_mulVec _ _ _ _).symm, map_coordinate_matrix_1, map_coordinate_matrix_1, ← map_mul, ← map_mul, h.2.2]
theorem EtaleSolution.g_of_lefschetz_and_symmetric_operators (number_field_polynomial_data_2 : upper_half_plane_action_laws) (h : EtaleSolution ρ T μ) : PairedRepresentationBounds (exi_111 ρ ℂ) T μ := ⟨h.1.1, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by
  have e : is_admissible_matrix.transfer_invariant_valuation_predicate T * stacked_period_matrix T = I • stacked_period_matrix T := (((number_field_polynomial_data_2 g r T h.1).2.1 _).2 rfl).1
  show (2 * I) • (exi_111 ρ ℂ μ * stacked_period_matrix T) = (2 * I) • (2 : ℂ)⁻¹ • stacked_period_matrix T
  rw [← Matrix.smul_mul, ← h.2, e, smul_smul]
  congr 1; ring)⟩
theorem EtaleSolution.arithmeticAction_1 (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (number_field_polynomial_data_2 : upper_half_plane_action_laws) {β : GermExpressionBound (g + r)} {a : transform_compatible n ℤ} (A : period_map_absolute_value_bound ρ ℚ (exists_derivation_over_algebraic_extension β.1) (a.map Int.cast)) (h : EtaleSolution ρ T μ) :
    period_map_absolute_value_bound ρ ℂ (β.1.map Int.cast) (a.map Int.cast) ∧ EtaleSolution ρ (SiegelGeometry.arithmeticAction_1 β.1 T) (a.map (Int.cast : ℤ → ℂ) *ᵥ μ) := by
  have c : ∀ {ι : Type} (b : Matrix ι ι ℤ), (b.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℂ) = b.map Int.cast :=
    fun b => Matrix.ext fun _ _ => Rat.cast_intCast _
  have A' := A.map (Rat.castHom ℂ)
  obtain ⟨x, y, -⟩ := (number_field_polynomial_data_2 g r T h.1).2.2.2 _ ⟨A.1, A.2.1⟩
  rw [← (exists_square_decomposition_of_quartic _).1] at x y
  rw [show is_admissible_matrix.toC (exists_derivation_over_algebraic_extension β.1) = _ from c β.1] at y
  rw [exists_derivation_over_algebraic_extension, c, c] at A'
  refine ⟨A', x, ?_⟩
  rw [y, h.2, mul_smul_comm, ← A'.2.2, smul_mul_assoc, mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det A'.1)]
theorem Int_100.exists_etale_solution_of_det_transform (P : Int_100 𝔲 D ρ) (core_condition_22 : analytic_continuity_condition_1) (t : T ∈ theta_coordinate_value_pow_four_transform g r) : ∃ μ, EtaleSolution ρ T μ := by
  obtain ⟨𝔭, a, b⟩ := (core_condition_22 g r).2.1
  obtain ⟨x, e⟩ := (Submodule.span_le (p := LinearMap.range (exi_111 ρ ℂ))).2 (by
    rintro _ ⟨A, m, rfl⟩
    obtain ⟨x, rfl⟩ := (P.mem_adjoin_iff_exists_preimage A).1 ((a A).1 m)
    exact ⟨_, representation_map_rat x⟩) (b T t).1.2.2
  exact ⟨(2 * I)⁻¹ • x, t, by rw [map_smul, smul_inv_smul₀ (mul_ne_zero two_ne_zero I_ne_zero), e]⟩
def e2 (g : ℕ) (K : Type) [Field K] (m1 : block_coordinate_linearity_and_recovery) : is_admissible_matrix.IteratedIdealBounds r K →ₗ[K] upper_half_plane_relation (g + r) K where
  toFun S := bounded_aeval_of_common_denominator 0 0 0 S
  map_add' S S' := by simpa using ((m1 g r).1 K 0 0 1 0 0 0 0 S S').1.symm
  map_smul' c S := by
    have := ((m1 g r).1 K 0 0 (c - 1) 0 0 0 0 S S).1
    simpa [sub_smul] using this.symm
omit [CharZero K] [CharZero K'] in
theorem map_tensor_block (f : K →+* K') (S : is_admissible_matrix.IteratedIdealBounds r K) : f.mapMatrix (bounded_aeval_of_common_denominator 0 0 (0 : is_admissible_matrix.is_projective_tensor_power g r K) S) = bounded_aeval_of_common_denominator 0 0 0 (S.map f) := by
  ext a b
  obtain ⟨a, rfl⟩ := (is_admissible_matrix.spe_100 g r).surjective a
  obtain ⟨b, rfl⟩ := (is_admissible_matrix.spe_100 g r).surjective b
  rcases a with a | a | a <;> rcases b with b | b | b <;> simp [bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul]
omit [CharZero K] in
theorem place_specialization_and_neg_trace_square {G : ℕ} : PlaceSpecialization (0 : upper_half_plane_relation G K) := by simp [PlaceSpecialization]

variable (P : Int_100 𝔲 D ρ) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (m1 : block_coordinate_linearity_and_recovery)
include P eval_eq_zero_of_aeval_eq_zero_of_indep
theorem Int_100.analytic_matrix_criterion {S : is_admissible_matrix.IteratedIdealBounds r K} (h : S.IsSymm) : ∃ s ∈ transfer_invariant_valuation_predicate D.L D.w K 2, exi_111 ρ K s = bounded_aeval_of_common_denominator 0 0 0 S := by
  obtain ⟨s, e⟩ := ((eval_eq_zero_of_aeval_eq_zero_of_indep n g r 𝔲 D ρ P K).2.1 _).2 ⟨0, 0, 0, S, place_specialization_and_neg_trace_square, h, rfl⟩
  exact ⟨s, ((eval_eq_zero_of_aeval_eq_zero_of_indep n g r 𝔲 D ρ P K).2.2.2.2.2 s).2 ⟨S, e⟩, e⟩
include m1
theorem Int_100.homogeneous_triple_comparison (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) {S : WittCoordinateLift r} (h : S.IsSymm) {s : complex_coordinate_condition n ℂ} (e : exi_111 ρ ℂ s = bounded_aeval_of_common_denominator 0 0 0 S) :
    period_map_absolute_value_bound ρ ℂ (1 + bounded_aeval_of_common_denominator 0 0 0 S) (1 + ad D.L ℂ s) ∧ ∀ T μ, EtaleSolution ρ T μ → EtaleSolution ρ (T + idempotent_glue_mul g S) ((1 + ad D.L ℂ s) *ᵥ μ) := by
  obtain ⟨-, b, c, -⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep n g r 𝔲 D ρ P ℂ
  have z : ∀ S' : WittCoordinateLift r, bounded_aeval_of_common_denominator 0 0 (0 : is_admissible_matrix.is_projective_tensor_power g r ℂ) S' * bounded_aeval_of_common_denominator 0 0 0 S = 0 := fun S' => by
    rw [lift_zero_blocks, lift_zero_blocks, fromBlocks_multiply]; simp
  obtain ⟨p, q⟩ := ((m1 g r).2.1 ℂ _ 0).2 ⟨0, 0, S, place_specialization_and_neg_trace_square, h, rfl⟩
  have k : ∀ c' a v S', PlaceSpecialization a → bounded_aeval_of_common_denominator 0 0 0 S * bounded_aeval_of_common_denominator c' a v S' - bounded_aeval_of_common_denominator c' a v S' * bounded_aeval_of_common_denominator 0 0 0 S = bounded_aeval_of_common_denominator 0 0 (0 : is_admissible_matrix.is_projective_tensor_power g r ℂ) ((2 * c') • S) :=
    fun c' a v S' i => by simpa [is_admissible_matrix.bilinear_operation_bound] using ((m1 g r).1 ℂ 0 c' 0 0 a 0 v S S').2.2.2.2 place_specialization_and_neg_trace_square i
  refine ⟨⟨SymplecticGroup.mem_iff'.2 ?_, fun j => by rw [add_mulVec, one_mulVec, q]; simp, fun x => ?_⟩, fun T μ t => ?_⟩
  · rw [transpose_add, transpose_one, add_mul, germ_span_eq_of_mutual_mem p]
    linear_combination (norm := noncomm_ring) -(J (Fin (g + r)) ℂ * z S)
  · obtain ⟨c', a, v, S', i, -, w⟩ := (b _).1 ⟨x, rfl⟩
    have u := z ((2 * c') • S)
    rw [← k c' a v S' i, ← w] at u
    rw [add_mulVec, one_mulVec, map_add, c, e]
    linear_combination (norm := noncomm_ring) u
  · obtain ⟨x, y, y', w, -⟩ := (ad_cube_apply_eq_ad_apply g r).2.1 (local_component_lifting T) t.1.2 (is_admissible_matrix.elliptic_quotient_parameter T) _ (((ad_cube_apply_eq_ad_apply g r).1 T t.1).2.1.add h)
    rw [show is_admissible_matrix.field_range_le_of_ratios_generate _ _ _ = _ from (((ad_cube_apply_eq_ad_apply g r).1 T t.1).2.2.2 S).symm] at x y y' w
    have u := (number_field_polynomial_data_2 g r T t.1).2.2.1
    obtain ⟨c', a, v, S', i, -, o⟩ := (b _).1 ⟨(2 * I) • μ, rfl⟩
    rw [map_smul, ← t.2, u] at o
    obtain rfl := (((m1 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1.1 o).2.1
    refine ⟨x, ?_⟩
    rw [add_mulVec, one_mulVec, map_add, c, e, smul_add, smul_sub, ← mul_smul_comm, ← smul_mul_assoc, ← t.2, u, k _ _ _ _ i,
      (number_field_polynomial_data_2 g r _ x).2.2.1, y, w, y', ← one_smul ℂ (bounded_aeval_of_common_denominator 0 0 0 _), ((m1 g r).1 ℂ _ _ _ _ _ _ _ _ _).1]
    congr 1
    exacts [by simp, by simp, by simp, by module]
theorem Int_100.exists_bounded_integral_realization {A : upper_half_plane_relation (g + r) K} {c : K} (h : PlaceSpecialization A) (l : ∀ j, A *ᵥ low K g j = -c • low K g j) : ∃ x, exi_111 ρ K x = A :=
  ((eval_eq_zero_of_aeval_eq_zero_of_indep n g r 𝔲 D ρ P K).2.1 _).2 ⟨c, ((m1 g r).2.1 K A c).1 ⟨h, l⟩⟩
theorem Int_100.exists_finite_level_representatives : LieRepresentationData D.L (exi_111 ρ ℂ) := by
  obtain ⟨a, b, c, -⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep n g r 𝔲 D ρ P ℂ
  refine ⟨a, fun x => ?_, c, fun S s => P.exists_bounded_integral_realization eval_eq_zero_of_aeval_eq_zero_of_indep m1 (c := 0) ?_ fun j => ?_, P.exists_bounded_integral_realization eval_eq_zero_of_aeval_eq_zero_of_indep m1 (c := -1) ?_ fun j => ?_⟩
  · obtain ⟨c, e⟩ := (b _).1 ⟨x, rfl⟩
    exact (((m1 g r).2.1 ℂ _ c).2 e).1
  · simp [PlaceSpecialization, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, s.eq]
  · ext (a | a) <;> simp [low]
  · simp [PlaceSpecialization, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add]
  · ext (a | a) <;> simp [low, one_apply, Pi.single_apply]
theorem Int_100.exists_common_coordinate_indexing (χ : complex_coordinate_condition n ℚ) : ∃ m : is_admissible_matrix.IteratedIdealBounds r ℚ, ∀ (S : WittCoordinateLift r) s, S.IsSymm → exi_111 ρ ℂ s = bounded_aeval_of_common_denominator 0 0 0 S →
    is_admissible_matrix.eval_product_coeff_relation (m.map (Rat.cast : ℚ → ℂ) * S).trace * is_admissible_matrix.eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ ⬝ᵥ s) = 1 := by
  choose x _ e using fun i j : Fin r => P.analytic_matrix_criterion eval_eq_zero_of_aeval_eq_zero_of_indep (K := ℚ) (S := single i j 1 + single j i 1) (by
    rw [IsSymm, transpose_add, transpose_single, transpose_single, add_comm])
  refine ⟨of fun j i => -(χ ⬝ᵥ x i j) / 2, fun S s h q => ?_⟩
  obtain rfl : s = ∑ i, ∑ j, (S i j / 2) • (Rat.castHom ℂ ∘ x i j) := (eval_eq_zero_of_aeval_eq_zero_of_indep n g r 𝔲 D ρ P ℂ).1 (by
    rw [q, ← congrArg (bounded_aeval_of_common_denominator 0 0 0) (sum_symmetric_single_eq h)]
    refine (map_sum (e2 g ℂ m1) _ _).trans ?_
    simp only [map_sum, map_smul, map_coordinate_matrix_1, e, map_tensor_block]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ ?_
    show bounded_aeval_of_common_denominator _ _ _ _ = _
    congr 1
    ext; simp [single_apply, apply_ite (Rat.cast : ℚ → ℂ)])
  have k : ∀ y : complex_coordinate_condition n ℚ, derivation_valuation_bound_mono ℂ χ ⬝ᵥ (Rat.castHom ℂ ∘ y) = (χ ⬝ᵥ y : ℚ) := fun y => ((Rat.castHom ℂ).map_dotProduct _ _).symm
  rw [is_admissible_matrix.eval_product_coeff_relation, is_admissible_matrix.eval_product_coeff_relation, ← Complex.exp_add, ← mul_add, trace_mul_comm]
  simp only [trace, diag, mul_apply, dotProduct_sum, dotProduct_smul, k, ← Finset.sum_add_distrib, map_apply, of_apply]
  rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by push_cast; rw [smul_eq_mul]; ring, mul_zero, Complex.exp_zero]
omit P

theorem exists_homogeneous_of_bounded_polynomial (number_field_polynomial_data_2 : upper_half_plane_action_laws) (pt : etale_solution_specialization_lift) (auxiliary_polynomial_substitution_1 : analytic_curve_condition) : dehomogenization_coeff_spec_1 := fun n g r 𝔲 D ρ T₀ μ₀ P h₀ => by
  have R := P.exists_finite_level_representatives eval_eq_zero_of_aeval_eq_zero_of_indep m1
  obtain ⟨l, l', q, q'⟩ := R.exists_symmetric_coordinate_maps (h₀.g_of_lefschetz_and_symmetric_operators number_field_polynomial_data_2) (N := mollify_support_and_fderiv D μ₀) rfl
  obtain ⟨e, dt⟩ := auxiliary_polynomial_substitution_1 _ _ l l' q q'
  obtain ⟨B, t, a, b, c⟩ := R.exists_homogeneous_of_bounded_polynomial q q'
  refine ⟨e, B, t, a, b, fun T μ h => ?_⟩
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := c T μ (h.g_of_lefschetz_and_symmetric_operators number_field_polynomial_data_2)
  refine ⟨⟨((pt n g r 𝔲 D ρ T₀ μ₀ P h₀).2 μ).2 ⟨T, h⟩, c1⟩, fun F f => c2 F f.2.1 f.2.2, fun p a T' A h' => ?_⟩
  obtain ⟨d, d1, d2, d3⟩ := curve_point_vanishing_of_fiber_hypotheses p a T' (SymplecticGroup.mem_iff'.1 A.1) A.2.2 (h'.g_of_lefschetz_and_symmetric_operators number_field_polynomial_data_2)
  refine ⟨d, _, d1, d2, ?_, dt d, d3⟩
  rintro rfl
  ext i j
  simp [(q _).1, one_apply, Pi.single_apply, eq_comm]

end ArithmeticMatrix.matrix_analytic_at
