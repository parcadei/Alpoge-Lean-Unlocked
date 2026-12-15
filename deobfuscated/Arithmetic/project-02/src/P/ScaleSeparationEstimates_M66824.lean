import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.ResidueMeasureTheorem_M77512

open scoped NNReal BigOperators
open Matrix

noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

namespace prime_splitting_condition_3

theorem linear_independent_block_extension {K σ σ' 𝒜 ι : Type} [Field K] [Finite σ] [Fintype σ']
    [Finite 𝒜] [Finite ι] [DecidableEq ι] [DecidableEq σ'] (u : σ ⊕ σ' → 𝒜 → K)
    (M : Matrix σ' σ' K)
    (r : σ ⊕ ι × σ' → 𝒜 ⊕ ι × σ' → K) (hu : LinearIndependent K u) (hM : M.det ≠ 0)
    (h1 : ∀ α l, r (.inl α) (.inl l) = u (.inl α) l) (h2 : ∀ α m, r (.inl α) (.inr m) = 0)
    (h3 : ∀ i β l, r (.inr (i, β)) (.inl l) = u (.inr β) l)
    (h4 : ∀ i β i' β', r (.inr (i, β)) (.inr (i', β')) = if i' = i then M β β' else 0) :
    LinearIndependent K r := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite 𝒜
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro g hg
  have col : ∀ m, ∑ α, g α * r α m = 0 := fun m => by
    simpa using congrFun hg m
  have hinr : ∀ i β, g (.inr (i, β)) = 0 := by
    intro i
    have wed_100 : (fun β => g (.inr (i, β))) ᵥ* M = 0 := by
      funext β'
      have e := col (.inr (i, β'))
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at e
      simp only [h2, h4, mul_zero, Finset.sum_const_zero, zero_add, mul_ite] at e
      simpa [Matrix.vecMul, dotProduct] using e
    intro β
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hM wed_100) β
  have hinl : ∀ α, g (.inl α) = 0 := by
    have key := hu (Sum.elim (fun α => g (.inl α)) 0) ?_
    · intro α
      simpa using key (.inl α)
    funext l
    have e := col (.inl l)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at e
    simp only [h1, h3, hinr, zero_mul, Finset.sum_const_zero, add_zero] at e
    simpa [Fintype.sum_sum_type] using e
  rintro (α | ⟨i, β⟩)
  exacts [hinl α, hinr i β]

variable {R 𝒜 σ σ' ι : Type} [CommRing R] [Fintype 𝒜] [Fintype σ'] [DecidableEq ι]

def augmented_weight_matrix (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ) :
    σ ⊕ ι × σ' → 𝒜 ⊕ ι × σ' → R
  | .inl α, .inl l => w α l
  | .inl _, .inr _ => 0
  | .inr (_, β), .inl l => w' β l
  | .inr (i, β), .inr (i', β') => if i' = i then gram_form_eq_quadratic_of_sum w' β (k β') else 0

def shift (k : σ' → 𝒜 → ℤ) (i : ι) (v : 𝒜 ⊕ ι × σ' → ℤ) : 𝒜 → ℤ :=
  fun l => v (.inl l) + ∑ β, v (.inr (i, β)) * k β l

omit [DecidableEq ι] in
theorem gram_form_shift (u : σ → 𝒜 → R) (k : σ' → 𝒜 → ℤ) (i : ι) (α : σ) (v : 𝒜 ⊕ ι × σ' → ℤ) :
    gram_form_eq_quadratic_of_sum u α (shift k i v) =
      ∑ l, u α l * (v (.inl l) : R) + ∑ β, (v (.inr (i, β)) : R) * gram_form_eq_quadratic_of_sum u α (k β) := by
  simp only [gram_form_eq_quadratic_of_sum, shift, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ => by ring


theorem augmented_weight_shift [Fintype ι] (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ)
    (hk : ∀ α β, gram_form_eq_quadratic_of_sum w α (k β) = 0) (i : ι) :
    weight_map_compatible (shift k i) (Sum.elim w w') fun α => augmented_weight_matrix w w' k (Sum.map id (Prod.mk i) α) := by
  refine ⟨⟨fun v v' => ?_, fun u => ⟨Sum.elim u 0, ?_⟩⟩, ?_⟩
  · funext l
    simp only [shift, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  · funext l
    simp [shift]
  · rintro (α | β) v
    · have hk' : ∀ β, gram_form_eq_quadratic_of_sum (Sum.elim w w') (.inl α) (k β) = 0 := fun β => hk α β
      rw [gram_form_shift]
      simp only [hk', mul_zero, Finset.sum_const_zero, add_zero]
      simp [gram_form_eq_quadratic_of_sum, Fintype.sum_sum_type, augmented_weight_matrix]
    · rw [gram_form_shift]
      simp [gram_form_eq_quadratic_of_sum, Fintype.sum_sum_type, Fintype.sum_prod_type, augmented_weight_matrix, mul_comm]

theorem linear_relation_of_gram_unit {A : MaskedCoefficientBounds} (P : A.IntegralFieldRealization) [Finite σ] [Finite ι] [DecidableEq σ']
    (w : σ → 𝒜 → A.Pol_101) (w' : σ' → 𝒜 → A.Pol_101) (k : σ' → 𝒜 → ℤ) (hw : projective_direction_relation P (Sum.elim w w'))
    (hu : IsUnit (P.2 (Matrix.of fun β β' => gram_form_eq_quadratic_of_sum w' β (k β')).det)) :
    projective_direction_relation P (augmented_weight_matrix (ι := ι) w w' k) := by
  set f : A.Pol_101 →+* PrimeLocalAnalysis.padic_matrix_set_transform P.1 := WittVector.constantCoeff.comp P.2 with hf
  have dif_105 : (Matrix.of fun β β' => f (gram_form_eq_quadratic_of_sum w' β (k β'))).det ≠ 0 := by
    have e := f.map_det (Matrix.of fun β β' => gram_form_eq_quadratic_of_sum w' β (k β'))
    have e' : f.mapMatrix (Matrix.of fun β β' => gram_form_eq_quadratic_of_sum w' β (k β')) =
        Matrix.of fun β β' => f (gram_form_eq_quadratic_of_sum w' β (k β')) := by
      ext β β'
      simp
    rw [e', hf] at e
    rw [← e]
    exact (hu.map WittVector.constantCoeff).ne_zero
  refine linear_independent_block_extension (fun α l => (P.2 (Sum.elim w w' α l)).coeff 0) _ _ hw dif_105
    (fun α l => rfl) (fun α m => ?_) (fun i β l => rfl) (fun i β i' β' => ?_)
  · simp [augmented_weight_matrix]
  · simp only [Matrix.of_apply, augmented_weight_matrix, hf, RingHom.comp_apply, WittVector.constantCoeff_apply]
    split_ifs <;> simp

variable {n : ℕ}

def extend_weight_by_zero_1 (a : (σ ⊕ σ') × Fin n → ℝ≥0) (i : ι) : (σ ⊕ ι × σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (.inl α, j)
  | (.inr (i', β), j) => if i' = i then a (.inr β, j) else 0

def scale_left_extend_zero (N : ℝ≥0) (a : (σ ⊕ σ') × Fin n → ℝ≥0) : (σ ⊕ ι × σ') × Fin n → ℝ≥0
  | (.inl α, j) => N * a (.inl α, j)
  | (.inr _, _) => 0

theorem valued_estimate_sum_extensions {A : MaskedCoefficientBounds} (S : SubobjectIntervalQuotient A n) [Fintype σ] [DecidableEq σ] [DecidableEq σ']
    (hG : prime_local_model_condition) (N : ℕ) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (s : ℝ) (hs : ∑ x, (a x : ℝ) ≤ s) :
    g_of_lefschetz_and_symmetric_operators S (∑ i : Fin N, extend_weight_by_zero_1 a i) (scale_left_extend_zero (ι := Fin N) (N : ℝ≥0) a) ^ 2 ≤
      n * S.κ * (N * s ^ 2) := by
  refine (hG S _ _).1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg n.cast_nonneg S.parameter_nonneg_4))
  set t : σ' → ℝ := fun β => ∑ j, (a (.inr β, j) : ℝ)
  have t0 : ∀ β, 0 ≤ t β := fun β => Finset.sum_nonneg fun j _ => (a _).2
  have tsum : ∑ β, t β ≤ s := by
    refine le_trans ?_ hs
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ => (a _).2)
  have sq : ∑ β, t β ^ 2 ≤ s ^ 2 := by
    calc ∑ β, t β ^ 2 ≤ ∑ β, t β * ∑ β', t β' := Finset.sum_le_sum fun β _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun β' _ => t0 β') (Finset.mem_univ β)) (t0 β)
      _ = (∑ β, t β) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ ≤ s ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun β _ => t0 β) tsum 2
  have h1 : ∀ α j, ((∑ i : Fin N, extend_weight_by_zero_1 a i) (.inl α, j) : ℝ) -
      scale_left_extend_zero (ι := Fin N) (N : ℝ≥0) a (.inl α, j) = 0 := by
    intro α j
    simp [Finset.sum_apply, extend_weight_by_zero_1, scale_left_extend_zero]
  have h2 : ∀ i β j, |((∑ i' : Fin N, extend_weight_by_zero_1 a i') (.inr (i, β), j) : ℝ) -
      scale_left_extend_zero (ι := Fin N) (N : ℝ≥0) a (.inr (i, β), j)| = a (.inr β, j) := by
    intro i β j
    simp [Finset.sum_apply, extend_weight_by_zero_1, scale_left_extend_zero]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [h1, h2, abs_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left sq N.cast_nonneg

theorem weight_map_compatible_with_inclusion [Fintype ι] (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ) :
    weight_map_compatible (fun (v : 𝒜 ⊕ ι × σ' → ℤ) l => v (.inl l)) w (augmented_weight_matrix (ι := ι) w w' k ∘ Sum.inl) :=
  ⟨⟨fun _ _ => rfl, fun u => ⟨Sum.elim u 0, rfl⟩⟩, fun α v => by
    simp [gram_form_eq_quadratic_of_sum, Fintype.sum_sum_type, augmented_weight_matrix]⟩

theorem weighted_realization_mono (finite_residue_measure_property : w_arith.E.modular_measure_condition_1) {A : MaskedCoefficientBounds} {n : ℕ} {S : SubobjectIntervalQuotient A n} {P : A.IntegralFieldRealization}
    {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {Z : 𝒜 → augmented_index_sum} {w : σ → 𝒜 → A.Pol_101}
    {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e e' p p' : ℝ} (h : S.weighted_realization_estimate P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.weighted_realization_estimate P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E (finite_residue_measure_property _ _ _ _ _ hE hp)).trans he⟩

theorem scale_separation_estimates_1 {A : MaskedCoefficientBounds} {n : ℕ} {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) :
    100 ≤ L.ε ∧ L.S.scaled_observable_preserves_invariant_tensors ≤ L.h ∧ L.top = (L.U : ℝ) ^ 4 * L.h ∧ 0 ≤ L.h ∧
    (L.U : ℝ) ^ 14 * L.ε = (L.U : ℝ) ^ 9 * L.S.lam ∧ 25 * (n * L.S.κ) ≤ L.U * (L.S.lam : ℝ) ^ 2 ∧
    2 * L.J ^ 2 + (L.U : ℝ) ^ 14 * L.S.prime_density_constant ≤ L.μ₁ := by
  obtain ⟨⟨hU, form_nonneg_of_mem, h_ne_zero_562⟩, ⟨homogeneous_pred, -, h_le_4696⟩, -, h_loc_1517, ⟨h_le_2407, -, hJ2, -⟩, -,
    ⟨hsize, -, hH, hUx⟩⟩ := hL
  have dedekind_valuation_condition_1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU
  have threshold_subspace_1 : (0 : ℝ) < L.U := by linarith
  have number_field_pair_height : 10 * (n : ℝ) ≤ L.U := by exact_mod_cast h_ne_zero_562
  have lam_fst : (L.U : ℝ) ^ 6 ≤ L.S.lam := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans homogeneous_pred
  have ExtensionMatrix : (100 : ℝ) * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 6 := by
    rw [pow_succ]; nlinarith [pow_pos threshold_subspace_1 5]
  have complex_block_matrix : 0 ≤ L.J := by
    have : 0 ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) := mul_nonneg (by positivity) (by linarith)
    linarith
  have c0 := L.S.exists_bihomogeneous_coordinates.nonneg
  have h_loc_10322 : (1 : ℝ) ≤ L.S.ThetaAdditionLaw := by exact_mod_cast L.S.one_le
  have ValuationRing_1 := pow_pos threshold_subspace_1 5
  have complex_submonoid := pow_pos threshold_subspace_1 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ArithmeticScaleData.ε, le_div_iff₀ ValuationRing_1]
    linarith
  · have exists_homogeneous_specialization : L.S.scaled_observable_preserves_invariant_tensors * (L.U : ℝ) ^ 3 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
      have e1 : L.S.scaled_observable_preserves_invariant_tensors ≤ 2 * (L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3) := by
        rw [SubobjectIntervalQuotient.scaled_observable_preserves_invariant_tensors]
        have : (L.S.ThetaAdditionLaw : ℝ) ^ 2 ≤ (L.S.ThetaAdditionLaw : ℝ) ^ 3 := pow_le_pow_right₀ h_loc_10322 (by norm_num)
        nlinarith
      have e2 : (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h_loc_9140 : (L.U : ℝ) ≤ L.S.lam := (le_self_pow₀ (by linarith) (by norm_num)).trans lam_fst
      have spe_100 : (2 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by nlinarith
      have finite_prime_condition_of_max_valuation_diff : 0 ≤ L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3 := by positivity
      have integral_polynomial_hypothesis_of_aux_conditions : 0 ≤ L.S.scaled_observable_preserves_invariant_tensors := by rw [SubobjectIntervalQuotient.scaled_observable_preserves_invariant_tensors]; positivity
      calc L.S.scaled_observable_preserves_invariant_tensors * (L.U : ℝ) ^ 3 ≤ 2 * (L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3) * (L.U : ℝ) ^ 60 :=
            mul_le_mul e1 e2 complex_submonoid.le (by positivity)
        _ = 2 * ((L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.ThetaAdditionLaw : ℝ) ^ 3)) := by ring
        _ ≤ 2 * L.J := by linarith
        _ ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_le_mul_of_nonneg_right spe_100 complex_block_matrix
    rw [ArithmeticScaleData.h, le_div_iff₀ complex_submonoid]
    exact exists_homogeneous_specialization
  · rw [ArithmeticScaleData.top, ArithmeticScaleData.h]
    field_simp
  · rw [ArithmeticScaleData.h]
    positivity
  · rw [ArithmeticScaleData.ε]
    field_simp
  · nlinarith
  · have computation_eq_1 : (4 : ℝ) ≤ (L.U : ℝ) ^ 15 := by
      nlinarith [one_le_pow₀ (M₀ := ℝ) (a := (L.U : ℝ)) (n := 14) (by linarith),
        pow_succ (L.U : ℝ) 14]
    have e : (L.U : ℝ) ^ 15 = (L.U : ℝ) ^ 14 * L.U := pow_succ _ 14
    have arithmetic_polynomial_eq := pow_pos threshold_subspace_1 14
    have mutual_dependence_and_separation_1 := sq_nonneg L.J
    have a1 : 4 * L.J ^ 2 ≤ L.μ₁ := (mul_le_mul_of_nonneg_right computation_eq_1 mutual_dependence_and_separation_1).trans hJ2
    rcases le_or_gt L.S.prime_density_constant 0 with h | h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos arithmetic_polynomial_eq.le h]
    · have a2 : 2 * ((L.U : ℝ) ^ 14 * L.S.prime_density_constant) ≤ (L.U : ℝ) ^ 15 * L.S.prime_density_constant := by
        rw [e]
        nlinarith [mul_pos arithmetic_polynomial_eq h]
      nlinarith

theorem exponential_pair_bounds {A : MaskedCoefficientBounds} {n : ℕ} {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) {m : ℕ}
    (hm : m ≤ L.N + L.U ^ 15) :
    2 * (m : ℝ) * Real.exp (n * L.S.residue_polynomial_1 - L.x) ≤ L.π ∧ 2 * (m : ℝ) * Real.exp (-L.x) ≤ L.π := by
  obtain ⟨⟨hU, -, -⟩, -, -, -, -, ⟨-, -, hπ, h_loc_11775, hN, -⟩, -⟩ := hL
  have dedekind_valuation_condition_1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU
  have exists_symplectic_action_with_shift : (1 : ℝ) ≤ L.N := by exact_mod_cast hN
  have hm' : (m : ℝ) ≤ L.N + (L.U : ℝ) ^ 15 := by exact_mod_cast hm
  have computation_eq_1 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have ValuationRing_1 : (4 : ℝ) ≤ (L.U : ℝ) ^ 5 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have h_loc_24584 : 4 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 20 := by
    rw [show (L.U : ℝ) ^ 20 = (L.U : ℝ) ^ 15 * (L.U : ℝ) ^ 5 by ring]
    nlinarith
  have key : 2 * (m : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have E := Real.exp_pos (n * L.S.residue_polynomial_1 - L.x)
  have first : 2 * (m : ℝ) * Real.exp (n * L.S.residue_polynomial_1 - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right key E.le).trans hπ
  have e0 : Real.exp (-L.x) ≤ Real.exp (n * L.S.residue_polynomial_1 - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h_loc_11775])
  exact ⟨first, (mul_le_mul_of_nonneg_left e0 (by positivity)).trans first⟩

theorem augmented_weight_estimate {A : MaskedCoefficientBounds} {n : ℕ} {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) (h_loc_11661 : number_field_prime_condition_13)
    (residue_measure_condition_holds_1 : w_arith.E.uniform_polynomial_criterion_comp) {𝒜 σ' : Type} [Fintype 𝒜] [Fintype σ'] {N : ℕ}
    (z : 𝒜 → ℝ) (k : σ' → 𝒜 → ℤ) (Z : 𝒜 → augmented_index_sum) (V : Fin N × σ' → augmented_index_sum)
    (h_loc_16461 : CharZeroCoordinateData (Sum.elim Z V) (Sum.elim z fun _ => L.x) 0) (hσ' : Fintype.card σ' ≤ L.U)
    (hk : ∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) (i : Fin N) :
    ∃ g : configuration_permutation_subgroup, uniform_polynomial_criterion (permute_configuration g Z) (cont_diff_at_complex_linear_apply (shift k i) (Sum.elim Z V))
      (2 * (Fintype.card (𝒜 ⊕ Fin N × σ') : ℝ) * Real.exp (-L.x)) := by
  classical
  have h_loc_20051 : (Fintype.card σ' : ℝ) ≤ Real.exp L.x := by
    have : (Fintype.card σ' : ℝ) ≤ L.U := by exact_mod_cast hσ'
    linarith [hL.size.2.2.2, Real.add_one_le_exp L.x]
  refine (fun ⟨g, hg⟩ => ⟨g, residue_measure_condition_holds_1 _ _ _ hg fun l v => v (.inl l)⟩)
    ((h_loc_11661 (Sum.elim Z V) (Sum.elim z fun _ => L.x) L.x h_loc_16461).2 (Set.range Sum.inl)
    (fun v => Sum.elim (fun l => ∑ β, v (.inr (i, β)) * k β l) 0) (fun α => ?_) (fun v α hα => ?_)
    (fun v wed_100 α => ?_))
  · rcases α with l | m
    · intro v v' h
      exact Finset.sum_congr rfl fun β _ => by rw [h (.inr (i, β)) (by simp)]
    · intro v v' _
      rfl
  · rcases α with l | m
    · exact absurd ⟨l, rfl⟩ hα
    · rfl
  · rcases α with l | m
    · have hb : ∀ β, |((v (.inr (i, β)) * k β l : ℤ) : ℝ)| ≤ Real.exp (z l - 2 * L.x) := by
        intro β
        have h1 : |(v (.inr (i, β)) : ℝ)| ≤ Real.exp L.x := wed_100 _
        have h2 : |(k β l : ℝ)| ≤ Real.exp (z l) / Real.exp (3 * L.x) :=
          (le_div_iff₀ (Real.exp_pos _)).2 (hk β l)
        have spe_100 : Real.exp (z l - 2 * L.x) =
            Real.exp L.x * (Real.exp (z l) / Real.exp (3 * L.x)) := by
          rw [← Real.exp_sub, ← Real.exp_add]
          ring_nf
        rw [Int.cast_mul, abs_mul, spe_100]
        exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
      calc |((Sum.elim (fun l => ∑ β, v (.inr (i, β)) * k β l) 0 (.inl l) : ℤ) : ℝ)|
          = |∑ β, ((v (.inr (i, β)) * k β l : ℤ) : ℝ)| := by simp
        _ ≤ ∑ β, |((v (.inr (i, β)) * k β l : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _β : σ', Real.exp (z l - 2 * L.x) := Finset.sum_le_sum fun β _ => hb β
        _ = Fintype.card σ' * Real.exp (z l - 2 * L.x) := by simp
        _ ≤ Real.exp L.x * Real.exp (z l - 2 * L.x) :=
          mul_le_mul_of_nonneg_right h_loc_20051 (Real.exp_pos _).le
        _ = Real.exp (Sum.elim z (fun _ => L.x) (.inl l) - L.x) := by
          rw [← Real.exp_add]
          simp only [Sum.elim_inl]
          ring_nf
    · simp

theorem augmented_family_independence (h_arg_10365 : number_field_prime_condition_7) (h_le_3460 : prime_arithmetic_condition_3) {A : MaskedCoefficientBounds} {n : ℕ} {S : SubobjectIntervalQuotient A n}
    {P : A.IntegralFieldRealization} (hP : P ∈ S.W) {𝒜 σ σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [Fintype σ'] [DecidableEq σ'] {N : ℕ} {Z : 𝒜 → augmented_index_sum} (int_109 : ∀ l, PrimeLocalAnalysis.Loc (Z l))
    (V : Fin N × σ' → augmented_index_sum) (w : σ → 𝒜 → A.Pol_101) (w' : σ' → 𝒜 → A.Pol_101) (k : σ' → 𝒜 → ℤ)
    (exists_det_difference_representation : ∀ α β, gram_form_eq_quadratic_of_sum w α (k β) = 0) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (y : A.M.F) (e p p' : ℝ)
    (i : Fin N) (g : configuration_permutation_subgroup) (hrep : S.weighted_realization_estimate P Z (Sum.elim w w') a y e p)
    (hu : IsUnit (P.2 (Matrix.of fun β β' => gram_form_eq_quadratic_of_sum w' β (k β')).det))
    (hoff : uniform_polynomial_criterion (permute_configuration g Z) (cont_diff_at_complex_linear_apply (shift k i) (Sum.elim Z V)) p') :
    S.weighted_realization_estimate P (Sum.elim Z V) (augmented_weight_matrix w w' k) (extend_weight_by_zero_1 a i) (g • y) e (p - p') := by
  classical
  have hfr : projective_direction_relation P (augmented_weight_matrix (ι := Fin N) w w' k) := linear_relation_of_gram_unit P w w' k hrep.1 hu
  refine ⟨hfr, fun E hE => ?_⟩
  have hc := (h_le_3460 S P Z (Sum.elim w w') a y e p hP hrep).carry (Sum.elim Z V) (shift k i) _ g
    p' int_109 hoff (augmented_weight_shift w w' k exists_det_difference_representation i)
  have hs := ((h_arg_10365 S P (augmented_weight_matrix w w' k) E hP hfr hE.1).sub (Sum.map id (Prod.mk i))
    (extend_weight_by_zero_1 a i) a (Sum.map_injective.2 ⟨Function.injective_id, Prod.mk_right_injective i⟩)
    (fun β j => ?_) (fun x hx => ?_)).2
  · rw [hs]
    exact hc.2 E hE
  · rcases β with α | β
    · rfl
    · simp [extend_weight_by_zero_1]
  · rcases x with ⟨α | ⟨i', β⟩, j⟩
    · exact absurd ⟨.inl α, rfl⟩ hx
    · have : i' ≠ i := fun e => hx ⟨.inr β, by simp [e]⟩
      simp [extend_weight_by_zero_1, this]

theorem weighted_independence_estimate (h_arg_10365 : number_field_prime_condition_7) (finite_residue_measure_property : w_arith.E.modular_measure_condition_1) {A : MaskedCoefficientBounds} {n : ℕ}
    {S : SubobjectIntervalQuotient A n} {P : A.IntegralFieldRealization} (hP : P ∈ S.W) {𝒜 σ σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {N : ℕ}
    (Z : 𝒜 ⊕ Fin N × σ' → augmented_index_sum) (w : σ → 𝒜 → A.Pol_101) (w' : σ' → 𝒜 → A.Pol_101) (k : σ' → 𝒜 → ℤ)
    (a : (σ ⊕ σ') × Fin n → ℝ≥0) (x : A.M.F) (e δ p p' : ℝ)
    (hrep : S.weighted_realization_estimate P Z (augmented_weight_matrix w w' k) (∑ i : Fin N, extend_weight_by_zero_1 a i) x e p)
    (hgd : g_of_lefschetz_and_symmetric_operators S (∑ i : Fin N, extend_weight_by_zero_1 a i) (scale_left_extend_zero (ι := Fin N) (N : ℝ≥0) a) ≤ δ)
    (hp : p' ≤ p) :
    S.weighted_realization_estimate P Z (augmented_weight_matrix (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2)) x (e + δ) p' := by
  refine ⟨hrep.1.comp Sum.inl Sum.inl_injective, fun E hE => ?_⟩
  have hle_121 := finite_residue_measure_property _ _ _ _ _ hE hp
  have exists_bihomogeneous_coordinates := h_arg_10365 S P (augmented_weight_matrix (ι := Fin N) w w' k) E hP hrep.1 hE.1
  have hs : S.field_range_le_of_ratios_generate (augmented_weight_matrix (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2)) P E =
      S.field_range_le_of_ratios_generate (augmented_weight_matrix w w' k) (scale_left_extend_zero (N : ℝ≥0) a) P E :=
    (exists_bihomogeneous_coordinates.sub (τ := σ) Sum.inl (scale_left_extend_zero (N : ℝ≥0) a)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2))
      Sum.inl_injective (fun β j => by simp [scale_left_extend_zero]) fun x hx => ?_).2.symm
  · rw [hs]
    calc dist (A.map_105 P x) (S.field_range_le_of_ratios_generate (augmented_weight_matrix w w' k) (scale_left_extend_zero (N : ℝ≥0) a) P E)
        ≤ dist (A.map_105 P x) (S.field_range_le_of_ratios_generate (augmented_weight_matrix w w' k) (∑ i, extend_weight_by_zero_1 a i) P E) +
          dist (S.field_range_le_of_ratios_generate (augmented_weight_matrix w w' k) (∑ i, extend_weight_by_zero_1 a i) P E)
            (S.field_range_le_of_ratios_generate (augmented_weight_matrix w w' k) (scale_left_extend_zero (N : ℝ≥0) a) P E) := dist_triangle _ _ _
      _ ≤ e + δ := add_le_add (hrep.2 E hle_121) (by rw [(exists_bihomogeneous_coordinates.metric _ _).1]; exact hgd)
  · rcases x with ⟨α | m, j⟩
    · exact absurd ⟨α, rfl⟩ hx
    · rfl

end prime_splitting_condition_3

open prime_splitting_condition_3 in
theorem number_field_independence : core_regularity := by
  intro h_loc_21951 h_loc_12706 h_arg_10365 h_le_3460 h_loc_11661 h_loc_2605 filtered_interpolant A n L hL 𝒜 σ _ _ _ _ σ' _ _ z w w' a k D c h_loc_852 hσ'
    exists_det_difference_representation dif_105 h_loc_8665 hk h_le_8207 Z int_109
  obtain ⟨y, h_arg_10633, h_arg_14142⟩ := h_le_8207 Z int_109
  obtain ⟨-, -, -, -, residue_measure_condition_holds_1, -, -, h_arg_10060, finite_set_condition_holds, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, finite_residue_measure_property, -, h_arg_5052, -, -⟩ := w_arith.E.residue_measure_theorem
  obtain ⟨hε, exists_homogeneous_specialization, htop, hh, h_loc_8214, hκ, hμ⟩ := scale_separation_estimates_1 hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.hundred_le_u_of_scale_separation.1
  have trace_bound_of_entry_bounds : L.S.trdeg_of_independent_coordinate_polynomials ≤ 1 := hL.low.2.2.1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = L.U ^ 14 := ⟨_, rfl⟩
  have lie_103 : 0 < N := hN ▸ pow_pos (by have := hL.hundred_le_u_of_scale_separation.1; omega) _
  have h_loc_19003 : (N : ℝ) = (L.U : ℝ) ^ 14 := by rw [hN]; push_cast; ring
  choose differential_polynomial_set h_integrable_91 using int_109.1
  have h_loc_18991 : ∀ l, DependsOn (Z l) ((Finset.univ.biUnion differential_polynomial_set : Finset prime_measure_index) : Set prime_measure_index) := fun l =>
    (h_integrable_91 l).mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem differential_polynomial_set (Finset.mem_univ l)))
  obtain ⟨V, I', h_le_57, hV⟩ := h_arg_10060 (τ := Fin N × σ') (Finset.univ.biUnion differential_polynomial_set) fun _ => L.x
  have h_loc_16461 : CharZeroCoordinateData (Sum.elim Z V) (Sum.elim z fun _ => L.x) 0 := by
    have h := finite_set_condition_holds Z z 0 0 V 0 (fun _ => L.x) 0 _ I' hV h_le_57 (fun _ _ _ _ => rfl) h_loc_18991 int_109
      (fun _ => le_rfl) (PrimeLocalAnalysis.FiniteMeasureModels.measure_eq_zero_of_forall_not fun ω ⟨β, hβ⟩ => by simp at hβ).le
    have e : (fun β ω => V β ω + (0 : Fin N × σ' → augmented_index_sum) β ω) = V := by
      funext β ω
      simp
    rw [e] at h
    exact h_arg_5052 _ _ _ _ h (by simp)
  have hcard : Fintype.card (𝒜 ⊕ Fin N × σ') ≤ L.N + L.U ^ 15 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hN, pow_succ]
    exact Nat.add_le_add h_loc_852.card (Nat.mul_le_mul_left _ hσ')
  obtain ⟨h_arg_11707, h_loc_10901⟩ := exponential_pair_bounds hL hcard
  have extended_function_family := (h_loc_11661 (Sum.elim Z V) (Sum.elim z fun _ => L.x) L.x h_loc_16461).1 L.S
    (by rintro (l | m); exacts [h_loc_852.exi_138 l, le_rfl])
  choose g hoff using augmented_weight_estimate hL h_loc_11661 residue_measure_condition_holds_1 z k Z V h_loc_16461 hσ' hk
  have hunit := (h_loc_21951 L.S).unit _ (L.J ^ 2) dif_105 h_loc_8665
  have hlo_168 : L.S.hol_101 (c * L.μ₁ + 2 * L.J ^ 2) fun P => projective_direction_relation P (augmented_weight_matrix (ι := Fin N) w w' k) ∧
      ∀ i, L.S.weighted_realization_estimate P (Sum.elim Z V) (augmented_weight_matrix w w' k) (extend_weight_by_zero_1 a i) (g i • y) (c * L.ε)
        (100 * L.π - 2 * (Fintype.card (𝒜 ⊕ Fin N × σ') : ℝ) * Real.exp (-L.x)) := by
    refine (h_loc_21951 L.S).mono ((h_loc_21951 L.S).and h_arg_14142 hunit) le_rfl fun P hP ⟨hrep, hu⟩ =>
      ⟨linear_relation_of_gram_unit P w w' k hrep.1 hu, fun i => ?_⟩
    exact augmented_family_independence h_arg_10365 h_le_3460 hP int_109.1 V w w' k exists_det_difference_representation a y _ _ _ i (g i) hrep hu (hoff i)
  have h_loc_5446 : ∀ i, A.ProbabilityAction L.ρ (D + c * L.h) (g i • y) := fun i =>
    ⟨h_arg_10633.1.aeval_preserves_congruence _, RealScaleEstimates.bounded_filtration_permute h_arg_10633.2.1 _, (A.degree_invariant_of_weight_parity _ h_arg_10633.1).trans_le h_arg_10633.2.2⟩
  have h_loc_14222 : Fintype.card (Fin N) * L.ρ ≤ L.S.ThetaAdditionLaw := by
    rw [Fintype.card_fin, hN]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hL.hundred_le_u_of_scale_separation.1; omega)
      (by norm_num))) hL.low.1
  have exists_square_parameter_configuration : D + c * L.h + L.S.scaled_observable_preserves_invariant_tensors ≤ L.top := by
    have hc : (c : ℝ) ≤ L.U := by exact_mod_cast h_loc_852.lie_102
    have double_le_scaled_pow : 4 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 2 := by nlinarith
    have h_loc_19460 : (L.U : ℝ) ^ 2 ≤ (L.U : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h1 := mul_le_mul_of_nonneg_right hc hh
    have h2 : 2 * ((L.U : ℝ) + 1) * L.h ≤ (L.U : ℝ) ^ 4 * L.h :=
      mul_le_mul_of_nonneg_right (by linarith) hh
    have := h_loc_852.ht
    rw [htop] at this ⊢
    nlinarith
  have h_ne_zero_8 : 0 ≤ L.top := by rw [htop]; positivity
  have h_loc_2216 : ∑ _i : Fin N, (D + c * L.h + L.S.scaled_observable_preserves_invariant_tensors) ≤ L.S.auxiliary_matrix_minor := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_loc_19003]
    have h_loc_1600 : (L.U : ℝ) ^ 14 ≤ (L.U : ℝ) ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (L.U : ℝ) ^ 14 * (D + c * L.h + L.S.scaled_observable_preserves_invariant_tensors) ≤ (L.U : ℝ) ^ 14 * L.top :=
          mul_le_mul_of_nonneg_left exists_square_parameter_configuration (by positivity)
      _ ≤ (L.U : ℝ) ^ 16 * L.top := mul_le_mul_of_nonneg_right h_loc_1600 h_ne_zero_8
      _ ≤ L.S.auxiliary_matrix_minor := hL.low.2.1
  obtain ⟨x, h_arg_385, h_arg_7656⟩ := h_loc_2605 L.S (Sum.elim Z V) (augmented_weight_matrix w w' k) (extend_weight_by_zero_1 a)
    (fun i => g i • y) L.ρ (fun _ => D + c * L.h) (fun _ => c * L.ε) _ _ h_loc_5446 h_loc_14222 h_loc_2216 hlo_168
  have hgd : g_of_lefschetz_and_symmetric_operators L.S (∑ i : Fin N, extend_weight_by_zero_1 a i) (scale_left_extend_zero (ι := Fin N) (N : ℝ≥0) a) ≤
      N * (L.ε / 5) := by
    have h := valued_estimate_sum_extensions L.S h_loc_12706 N a L.U (by exact_mod_cast h_loc_852.sum)
    have h0 : 0 ≤ g_of_lefschetz_and_symmetric_operators L.S (∑ i : Fin N, extend_weight_by_zero_1 a i) (scale_left_extend_zero (ι := Fin N) (N : ℝ≥0) a) :=
      Real.sqrt_nonneg _
    have h1 : (n : ℝ) * L.S.κ * (N * (L.U : ℝ) ^ 2) ≤ (N * (L.ε / 5)) ^ 2 := by
      have e : (N * (L.ε / 5)) ^ 2 = (L.U : ℝ) ^ 18 * (L.S.lam : ℝ) ^ 2 / 25 := by
        rw [h_loc_19003, mul_div_assoc', h_loc_8214]
        ring
      rw [e, h_loc_19003]
      have ArithmeticIntegers : (0 : ℝ) ≤ (L.U : ℝ) ^ 16 := by positivity
      have dedekind_valuation_condition_1 : (L.U : ℝ) ^ 17 ≤ (L.U : ℝ) ^ 18 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hκ ArithmeticIntegers, sq_nonneg (L.S.lam : ℝ)]
    nlinarith [h.trans h1, mul_pos (show (0 : ℝ) < N by exact_mod_cast lie_103)
      (show 0 < L.ε / 5 by linarith)]
  have h_loc_21451 : L.S.PeriodicSubmodule (Sum.elim Z V) (augmented_weight_matrix (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q => a (.inl q.1, q.2)) x ((N : ℝ≥0) * (c * L.ε + L.S.trdeg_of_independent_coordinate_polynomials + L.ε / 5))
      (90 * L.π) (c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.prime_density_constant) := by
    refine (h_loc_21951 L.S).mono h_arg_7656 (by simp) fun P hP hrep => ?_
    have h := weighted_independence_estimate h_arg_10365 finite_residue_measure_property hP _ w w' k a x _ _ _ (90 * L.π) hrep hgd
      (by linarith [h_loc_10901, hL.analytic_component_size.1])
    refine weighted_realization_mono finite_residue_measure_property h (le_of_eq ?_) le_rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_natCast]
    ring
  have hD : A.D x ≤ ((N : ℝ≥0) : ℝ) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    have h1 : A.D x ≤ ∑ _i : Fin N, (D + c * L.h + L.S.scaled_observable_preserves_invariant_tensors) := h_arg_385.2.2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [NNReal.coe_natCast]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    push_cast
    linarith
  have h_loc_23949 : L.S.Inv_100 (Sum.elim Z V) L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := extended_function_family P hP
    exact ⟨E, finite_residue_measure_property _ _ _ _ _ hE h_arg_11707⟩
  have hsum : ∑ q : σ × Fin n, (a (.inl q.1, q.2) : ℝ) ≤ L.U := by
    have := h_loc_852.sum
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type] at this
    rw [Fintype.sum_prod_type]
    have h0 : 0 ≤ ∑ β : σ', ∑ j, (a (.inr β, j) : ℝ) := by positivity
    linarith
  obtain ⟨y', h_arg_1870, h_arg_5880⟩ := filtered_interpolant L hL (Sum.elim Z V) Z (fun v l => v (.inl l))
    (augmented_weight_matrix (ι := Fin N) w w' k ∘ Sum.inl) w (fun q => a (.inl q.1, q.2)) x 1 (N : ℝ≥0)
    (D + ((c + 1 : ℕ) : ℝ) * L.h) (c * L.ε + L.S.trdeg_of_independent_coordinate_polynomials + L.ε / 5)
    (c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.prime_density_constant) (by exact_mod_cast lie_103) h_arg_385.1 hD h_loc_21451 h_loc_23949 h_loc_16461.1
    ((PrimeLocalAnalysis.FiniteMeasureModels.measure_eq_zero_of_forall_not fun ω ⟨α, h⟩ => h rfl).le.trans hL.analytic_component_size.1.le)
    (weight_map_compatible_with_inclusion w w' k) h_loc_852.card hsum
  have hlo_101 : c * L.ε + L.S.trdeg_of_independent_coordinate_polynomials + L.ε / 5 + L.ε / 2 ≤ ((c + 1 : ℕ) : ℝ) * L.ε := by
    push_cast
    linarith
  have hm : c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.prime_density_constant ≤ ((c + 1 : ℕ) : ℝ) * L.μ₁ := by
    rw [h_loc_19003]
    push_cast
    linarith
  exact ⟨y', h_arg_1870, (h_loc_21951 L.S).mono h_arg_5880 hm fun P _ h => weighted_realization_mono finite_residue_measure_property h hlo_101 le_rfl⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
