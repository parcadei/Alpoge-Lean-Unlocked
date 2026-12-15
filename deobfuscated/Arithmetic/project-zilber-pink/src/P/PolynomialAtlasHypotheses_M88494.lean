import P.FgAdjoinAndIsTranscendenceBasis_M72988
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.AlgebraicSpectra
open Matrix Finset

section
variable {F n : Type} [CommRing F] [Fintype n] [DecidableEq n] {d : ℕ} {G c u : Matrix n n F}
def aeval_mem_span_of_quotient_span (c : Matrix (Fin d) (Fin d) F) : Matrix (Fin d) (Fin d) F := of fun k l => ((-c) ^ k.1 * c ^ l.1).trace
def Pol_101 (c : Matrix n n F) (k : ℕ) : Matrix n n F := if Odd k then c ^ k else 0
theorem matrix_pair_compatible_neg (a : matrix_pair_compatibility_1 G c (-c)) (k : ℕ) : matrix_pair_compatibility_1 G (Pol_101 c k) (-Pol_101 c k) := by
  unfold Pol_101
  split_ifs with h
  exacts [h.neg_pow c ▸ a.pow k, by simp [matrix_pair_compatibility_1]]
theorem commute_polynomial_of_commute (e : Commute u c) (k : ℕ) : Commute u (Pol_101 c k) := by
  unfold Pol_101
  split_ifs
  exacts [e.pow_right k, Commute.zero_right u]
end
variable {d : ℕ} [NeZero d] {G c u D M M' : Matrix (Fin d) (Fin d) ℝ} {T : ℝ}
def PermutationTripleEncoding (c : Matrix (Fin d) (Fin d) ℝ) : Prop := ∀ k : Fin d, c ^ k.1 *ᵥ Pi.single 0 1 = Pi.single k 1
def ev (c : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := ∑ k, x k • c ^ k.1
omit [NeZero d] in
theorem commute_eval (e : Commute D c) (x : Fin d → ℝ) : Commute D (ev c x) := Commute.sum_right _ _ _ fun k _ => (e.pow_right _).smul_right _
omit [NeZero d] in
theorem eval_matrix_pair (a : matrix_pair_compatibility_1 G c (-c)) (x : Fin d → ℝ) : matrix_pair_compatibility_1 G (ev c x) (ev (-c) x) := matrix_pair_compatibility_1.pol_100 fun k => (a.pow k).smul _
omit [NeZero d] in
theorem bilinear_eval_eq_trace (x y : Fin d → ℝ) : x ⬝ᵥ aeval_mem_span_of_quotient_span c *ᵥ y = (ev (-c) x * ev c y).trace := by
  rw [ev, ev, Finset.sum_mul_sum]
  simp only [trace_sum, smul_mul_smul_comm, trace_smul, dotProduct, mulVec, aeval_mem_span_of_quotient_span, of_apply, Finset.mul_sum, smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
variable (y : PermutationTripleEncoding c)
include y
theorem PermutationTripleEncoding.aeval_ad_mul_vec_eq_zero_descends (x : Fin d → ℝ) : ev c x *ᵥ Pi.single 0 1 = x := by
  rw [ev, sum_mulVec, sum_congr rfl fun k _ => by rw [smul_mulVec, y k]]
  exact (pi_eq_sum_univ' x).symm
theorem PermutationTripleEncoding.commutant_of_repeated_blocks (e : Commute D c) : D = ev c (D *ᵥ Pi.single 0 1) := Matrix.ext fun i l => by
  have k : ∀ D, Commute D c → D i l = (c ^ l.1 *ᵥ D *ᵥ Pi.single 0 1) i := fun D e => by
    rw [mulVec_mulVec, ← (e.pow_right _).eq, ← mulVec_mulVec, y l]; simp
  rw [k D e, k _ (commute_eval (Commute.refl c) _).symm, y.aeval_ad_mul_vec_eq_zero_descends]
variable (h : BoundedMatrixComparison G) (a : matrix_pair_compatibility_1 G c (-c))
include h a
theorem PermutationTripleEncoding.aeval_mem_span_of_quotient_span : BoundedMatrixComparison (aeval_mem_span_of_quotient_span c) ∧ matrix_pair_compatibility_1 (aeval_mem_span_of_quotient_span c) c (-c) := by
  have e : ∀ x, ev c (c *ᵥ x) = c * ev c x := fun x => by
    rw [y.commutant_of_repeated_blocks ((Commute.refl c).mul_left (commute_eval (Commute.refl c) x).symm), ← mulVec_mulVec, y.aeval_ad_mul_vec_eq_zero_descends]
  refine ⟨⟨Matrix.ext fun k l => h.trace_projective_scaling_mul (((a.symm h.1).pow k).mul (a.pow l)), fun x z => not_le.1 fun k => z ?_⟩, Matrix.ext fun i j => ?_⟩
  · rw [← y.aeval_ad_mul_vec_eq_zero_descends x, h.exists_homogenization (eval_matrix_pair a x) ((bilinear_eval_eq_trace x x).symm.trans_le k), zero_mulVec]
  · rw [exists_uniform_residue_bound (_ * _), exists_uniform_residue_bound (_ * -c), ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, neg_mulVec, mulVec_neg,
      dotProduct_neg, bilinear_eval_eq_trace, bilinear_eval_eq_trace, e, h.compatible_matrix_unique (eval_matrix_pair a _) ((e _).symm ▸ a.mul (eval_matrix_pair a _)), mul_neg, neg_mul, trace_neg, mul_assoc]
theorem PermutationTripleEncoding.exists_real_invertible_intertwiner (e : Commute D c) (t : ∀ k : ℕ, (c ^ k * D).trace = 0) : D = 0 :=
  h.exists_homogenization (M' := ev (-c) (D *ᵥ Pi.single 0 1)) (by have := eval_matrix_pair a (D *ᵥ Pi.single 0 1); rwa [← y.commutant_of_repeated_blocks e] at this) (by
    rw [ev, Finset.sum_mul, trace_sum, sum_eq_zero fun k _ => by
      rw [← neg_one_smul ℝ c, smul_pow, smul_mul_assoc, smul_mul_assoc, trace_smul, trace_smul, t, smul_zero, smul_zero]])
theorem PermutationTripleEncoding.exists_nonzero_unit_weight_parametrization (e : Commute u c) (s : u * u = -1) : matrix_pair_compatibility_1 G u (-u) ∧ ∃ x : Fin d → ℝ, u = ∑ k, x k • Pol_101 c k := by
  obtain ⟨x, rfl⟩ : ∃ x, u = ev c x := ⟨_, y.commutant_of_repeated_blocks e⟩
  have o := h.exists_nonzero_unit_weight_parametrization (eval_matrix_pair a x) (commute_eval e.neg_right x).symm s
  refine ⟨o ▸ eval_matrix_pair a x, x, smul_right_injective _ (two_ne_zero' ℝ) ?_⟩
  show (2 : ℝ) • _ = (2 : ℝ) • _
  rw [two_smul, ← sub_neg_eq_add, ← o, ev, ev, ← sum_sub_distrib, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold Pol_101
  split_ifs with i
  · rw [i.neg_pow]; module
  · rw [(Nat.not_odd_iff_even.1 i).neg_pow]; simp
variable (T1 : 1 ≤ T) (t : -(c * c).trace ≤ T)
include T1 t
omit [NeZero d] y in
theorem patch_action_fixes_power (k : Fin d) : NumberFieldGenerationBounds G (c ^ k.1) (T ^ d) :=
  (((h.power_series_lift_of_generators a).2.mono h (by rwa [neg_mul, trace_neg])).pow (by linarith) k).mono h (pow_le_pow_right₀ T1 k.2.le)
omit [NeZero d] y in
theorem number_field_generation_atlas (k : Fin d) : NumberFieldGenerationBounds G (Pol_101 c k) (T ^ d) := by
  unfold Pol_101
  split_ifs
  exacts [patch_action_fixes_power h a T1 t k, fun x => by simpa [q] using mul_nonneg (by positivity) (h.o153732 x)]
theorem PermutationTripleEncoding.exists_uniform_residue_bound {E s : ℝ} (o : NumberFieldGenerationBounds G M s) (s0 : 0 ≤ s) (l : G 0 0 ≤ E) (i j : Fin d) : |(G * M) i j| ≤ (1 + s) * (T ^ d * E) := by
  have : ∀ k, G k k ≤ T ^ d * E := fun k => by
    have := patch_action_fixes_power h a T1 t k (Pi.single 0 1)
    rw [y k, q, q, ← AlgebraicSpectra.exists_uniform_residue_bound, ← AlgebraicSpectra.exists_uniform_residue_bound] at this
    exact this.trans (by gcongr)
  nlinarith [h.exists_uniform_residue_bound o i j, this i, this j]
theorem PermutationTripleEncoding.matrix_bound_of_compatible_representation (adjoint_translation_formula : 2 ≤ T) (polynomial_bound_transform : d ≤ T) (e : Commute u c) (s : u * u = -1) : ∃ z : Fin d → ℤ,
    BoundedMatrixComparison (-(AlgebraicSpectra.aeval_mem_span_of_quotient_span c * (∑ k, (z k : ℝ) • Pol_101 c k) * u)) ∧ ∀ i j, |(AlgebraicSpectra.aeval_mem_span_of_quotient_span c * ∑ k, (z k : ℝ) • Pol_101 c k) i j| ≤ (T ^ d) ^ 7 := by
  obtain ⟨h, a⟩ := y.aeval_mem_span_of_quotient_span h a
  obtain ⟨o, x, hx⟩ := y.exists_nonzero_unit_weight_parametrization h a e s
  have l : T ≤ T ^ d := le_self_pow₀ T1 (NeZero.ne d)
  have b := number_field_generation_atlas h a T1 t
  have g := fun {M s} o s0 => y.exists_uniform_residue_bound (M := M) (s := s) h a T1 t o s0 ((by simp [AlgebraicSpectra.aeval_mem_span_of_quotient_span] : _ = (d : ℝ)).trans_le (polynomial_bound_transform.trans l))
  generalize T ^ d = E at l b g
  generalize AlgebraicSpectra.aeval_mem_span_of_quotient_span c = G at *
  have E2 := adjoint_translation_formula.trans l
  have f : ∑ k, (⌊E ^ 3 * x k⌋ : ℝ) • Pol_101 c k = E ^ 3 • u - ∑ k, Int.fract (E ^ 3 * x k) • Pol_101 c k := by
    rw [hx, smul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by rw [smul_smul, ← sub_smul, Int.self_sub_fract]
  have cont_diff_at_smul_fderiv_apply : ∀ (w : Fin d → ℝ) B, (∀ k, |w k| ≤ B) → |∑ k, Int.fract (E ^ 3 * x k) * w k| ≤ E * B := fun w B k =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B fun i _ => by
      rw [abs_mul, Int.abs_fract]; exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (k i)).trans (by
        simpa using mul_le_mul_of_nonneg_right (polynomial_bound_transform.trans l) ((abs_nonneg _).trans (k 0))))
  refine ⟨fun k => ⌊E ^ 3 * x k⌋, ⟨?_, fun v z => ?_⟩, fun i j => ?_⟩
  · have := (matrix_pair_compatibility_1.pol_100 fun k : Fin d => (matrix_pair_compatible_neg a k).smul (⌊E ^ 3 * x k⌋ : ℝ)).mul o
    rw [transpose_neg, mul_assoc, transpose_mul G, h.1, this, ← (Commute.sum_right _ _ _ fun (k : Fin d) _ => (commute_polynomial_of_commute e k).smul_right _).eq]
    simp
  · have := cont_diff_at_smul_fderiv_apply (fun k => v ⬝ᵥ (G * (Pol_101 c k * u)) *ᵥ v) ((1 + E) * q G v) fun k => by
      rw [← mulVec_mulVec]
      exact (h.valuation_matrix_aeval _ _).trans (by linarith [(b k).mul (BoundedMatrixComparison.symplectic_similitude_product_transport o s) (by linarith) v])
    have p := h.2 v z
    simp only [f, q, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, s, neg_sub, sub_mulVec,
      sum_mulVec, smul_mulVec, dotProduct_sub, dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_neg, mul_one, neg_mulVec,
      dotProduct_neg, smul_neg] at this p ⊢
    nlinarith [(abs_le.1 this).1, mul_pos p (by nlinarith [mul_pos (by linarith : 0 < E) (by nlinarith : 0 < E * E - (1 + E))] :
      0 < E ^ 3 - E * (1 + E))]
  · have := cont_diff_at_smul_fderiv_apply (fun k => (G * Pol_101 c k) i j) _ fun k => g (b k) (by linarith) i j
    have p := g (BoundedMatrixComparison.symplectic_similitude_product_transport o s) zero_le_one i j
    simp only [f, mul_sub, Finset.mul_sum, mul_smul_comm, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ E ^ 3)]
    calc _ ≤ E ^ 3 * ((1 + 1) * (E * E)) + E * ((E * E + E * E) * (E * E)) := by gcongr; exact this.trans (by gcongr <;> nlinarith)
      _ = 2 * 2 * E ^ 5 := by ring
      _ ≤ E * E * E ^ 5 := by gcongr
      _ = _ := by ring
end finite_scale_index.is_adjoint_weight_basis.AlgebraicSpectra
