import P.PolynomialFiltrationCondition_M73633
import P.MemIffAdVanishes_M03049
import P.PairingRadicalEqZero_M95035
import P.MemHomogeneousSystem_M78420
import P.ScaledMulMemFiltration_M84421

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor.ProjectivePolynomial
open Matrix finite_scale_index.L
open scoped ComplexOrder
open finite_scale_index.fib_100.bounded_integral_flat_relation hiding CutOutInWeight_1
open MatrixSubmoduleGeometry (pairing_condition_of_abs_det_le)
open analytic_matrix_data.MatrixNorms (transfer_lie_bounds)

section
variable {n X : ℕ} {U : RootCorootAxioms n} {μ : ℂ}
def IntegralMatrixHypotheses (B : transform_compatible n ℂ) (μ : ℂ) : Prop := ∃ v ≠ 0, B *ᵥ v = μ • v
theorem mem_eval_image_iff {B : transform_compatible n ℂ} : IntegralMatrixHypotheses B μ ↔ B.charpoly.eval μ = 0 := by
  rw [eval_charpoly, ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [sub_mulVec, sub_eq_zero, eq_comm, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec]
theorem evaluation_via_optional_variable {B : transform_compatible n ℤ} : IntegralMatrixHypotheses (B.map (algebraMap ℤ ℂ)) μ ↔ Polynomial.aeval μ B.charpoly = 0 := by
  rw [mem_eval_image_iff, charpoly_map, Polynomial.eval_map_algebraMap]
theorem absolute_value_comparison_of_extension_tests {B : transform_compatible n ℤ} (b : ∀ i j, |B i j| ≤ X) (h : IntegralMatrixHypotheses (B.map (algebraMap ℤ ℂ)) μ) : ‖μ‖ ≤ (n * X : ℕ) := by
  obtain ⟨v, v0, e⟩ := h
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 v0)
  rw [← norm_smul, ← e]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (X * ‖v‖) fun j _ =>
    (norm_mul_le _ _).trans (mul_le_mul ?_ (norm_le_pi_norm v j) (norm_nonneg _) X.cast_nonneg)).trans_eq (by simp [mul_assoc]))
  exact (Complex.norm_intCast _).trans_le (by exact_mod_cast b i j)
theorem eval_eq_sum_of_degree_cover {e B : transform_compatible n ℂ} (i : e * e = e) (c : e * B = B * e) : ∃ τ : Fin n → ℂ, (e * B).trace = ∑ k, τ k ∧ ∀ k, τ k = 0 ∨ IntegralMatrixHypotheses B (τ k) := by
  classical
  let ε := (Fintype.equivFinOfCardEq ((Multiset.card_coe _).trans (IsAlgClosed.card_roots_eq_natDegree.trans
    ((charpoly_natDegree_eq_dim (e * B)).trans (Fintype.card_fin n))))).symm
  refine ⟨fun k => ε k, by rw [trace_eq_sum_roots_charpoly, Multiset.sum_eq_sum_coe]; exact (ε.sum_comp _).symm, fun k => or_iff_not_imp_left.2 fun z => ?_⟩
  obtain ⟨v, v0, h⟩ := mem_eval_image_iff.2 (Polynomial.isRoot_of_mem_roots (Multiset.coe_mem (x := ε k)))
  have : e *ᵥ v = v := smul_right_injective _ z (by simp only [← mulVec_smul, ← h, mulVec_mulVec, ← mul_assoc, i])
  exact ⟨v, v0, by rw [← h, c, ← mulVec_mulVec, this]⟩
theorem real_part_eigenvalue_eq_zero {Q B : transform_compatible n ℝ} (h : Q.PosDef) (s : Bᵀ * Q = -(Q * B)) (e : IntegralMatrixHypotheses (B.map Complex.ofReal) μ) : μ.re = 0 := by
  obtain ⟨v, v0, e⟩ := e
  have k := congrArg (fun A => star v ⬝ᵥ Complex.ofRealHom.mapMatrix A *ᵥ v) s
  simp only [map_mul, map_neg, neg_mulVec, ← mulVec_mulVec, RingHom.mapMatrix_apply] at k
  rw [dotProduct_mulVec, show Bᵀ.map Complex.ofRealHom = (B.map Complex.ofReal)ᴴ from Matrix.ext fun _ _ => (Complex.conj_ofReal _).symm,
    ← star_mulVec, show B.map Complex.ofRealHom *ᵥ v = _ from e, e, star_smul, smul_dotProduct, mulVec_smul, dotProduct_neg, dotProduct_smul,
    ← neg_smul] at k
  have := congrArg Complex.re (smul_left_injective ℂ ((constant_coeff_pos_of_quadratic h).dotProduct_mulVec_pos v0).ne' k)
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
  linarith
open Polynomial IntermediateField in
theorem rel {ι : Type} [Fintype ι] {N Y : ℕ} (q : Fin n → ℤ[X]) (m : ∀ j, (q j).Monic ∧ (q j).natDegree ≤ N)
    (r : ∀ j (μ : ℂ), aeval μ (q j) = 0 → μ.re = 0 ∧ ‖μ‖ ≤ Y) (τ : Fin n × ι → ℂ) (z : ∀ p, aeval (τ p) (q p.1) = 0) : ∃ G : transform_compatible n ℤ,
      (∀ i j, |G i j| ≤ (N ^ (n * Fintype.card ι) * (Fintype.card ι * Y) ^ 2 : ℕ)) ∧ ∀ s : complex_coordinate_condition n ℚ, ∑ j, s j • ∑ k, τ (j, k) = 0 ↔ s ᵥ* pairing_condition_of_abs_det_le G = 0 := by
  classical
  have it : ∀ p, IsIntegral ℤ (τ p) := fun p => ⟨_, (m _).1, z p⟩
  have := finiteDimensional_adjoin (K := ℚ) (S := Set.range τ) (Set.forall_mem_range.2 fun p => (it p).tower_top)
  let t := fun p => (⟨τ p, subset_adjoin ℚ _ ⟨p, rfl⟩⟩ : adjoin ℚ (Set.range τ))
  have definable_coordinate_bounds : ∀ (σ : _ →ₐ[ℚ] ℂ) p, aeval (σ (t p)) (q p.1) = 0 := fun σ p => (aeval_algHom_apply (σ.restrictScalars ℤ) _ _).trans (by
    rw [show aeval (t p) (q p.1) = 0 from Subtype.ext ((aeval_algHom_apply ((val _).restrictScalars ℤ) _ _).symm.trans (z p)), map_zero])
  have ia : ∀ j, IsIntegral ℤ (∑ k, t (j, k)) := fun j => .sum _ fun k _ => (isIntegral_algebraMap_iff (B := ℂ)).1 (it _)
  choose G g using fun j l => IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) ((ia j).mul (ia l)))
  have nb : ∀ (σ : _ →ₐ[ℚ] ℂ) j, ‖σ (∑ k, t (j, k))‖ ≤ Fintype.card ι * Y := fun σ j => by
    rw [map_sum]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => (r _ _ (definable_coordinate_bounds σ _)).2).trans_eq (nsmul_eq_mul ..))
  have cd : Fintype.card (adjoin ℚ (Set.range τ) →ₐ[ℚ] ℂ) ≤ N ^ (n * Fintype.card ι) :=
    (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun p : Fin n × ι => ((q p.1).aroots ℂ).toFinset) (fun σ p => σ (t p))
      (fun σ _ => Fintype.mem_piFinset.2 fun p => Multiset.mem_toFinset.2 (mem_aroots.2 ⟨(m _).1.ne_zero, definable_coordinate_bounds σ p⟩))
      fun σ _ σ' _ e => adjoin_algHom_ext ℚ (by rintro _ ⟨p, rfl⟩; exact congrFun e p)).trans ((Fintype.card_piFinset _).trans_le
        ((Finset.prod_le_pow_card _ _ N fun p _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
          (natDegree_map_le.trans (m _).2))).trans_eq (by simp)))
  have v : ∀ (s : complex_coordinate_condition n ℚ) l, (s ᵥ* pairing_condition_of_abs_det_le (of G)) l = Algebra.trace ℚ _ ((∑ j, s j • ∑ k, t (j, k)) * ∑ k, t (l, k)) := fun s l => by
    rw [Finset.sum_mul, map_sum, vecMul, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, map_smul, ← g]; rfl
  refine ⟨of G, fun j l => ?_, fun s => ?_⟩
  · have e := trace_eq_sum_embeddings ℂ (K := ℚ) (x := (∑ k, t (j, k)) * ∑ k, t (l, k))
    have := ((congrArg norm e).trans_le (norm_sum_le _ _)).trans ((Finset.sum_le_card_nsmul _ _ _ fun σ _ => by
      rw [map_mul, norm_mul]; exact mul_le_mul (nb σ j) (nb σ l) (norm_nonneg _) (by positivity)).trans (nsmul_le_nsmul_left (by positivity) cd))
    rw [← g, eq_intCast, map_intCast, Complex.norm_intCast, nsmul_eq_mul, ← pow_two] at this
    exact_mod_cast this
  obtain ⟨x, e⟩ : ∃ x, x = ∑ j, s j • ∑ k, t (j, k) := ⟨_, rfl⟩
  rw [show ∑ j, s j • ∑ k, τ (j, k) = val _ x by simp only [e, map_sum, Rat.smul_def, map_mul, map_ratCast]; rfl]
  refine ⟨fun h => funext fun l => by rw [v, ← e, show x = 0 from Subtype.ext h, zero_mul, map_zero]; rfl, fun h => ?_⟩
  have a : ∀ σ : _ →ₐ[ℚ] ℂ, (σ x).re = 0 := fun σ => by simp [e, Rat.smul_def, fun j k => (r _ _ (definable_coordinate_bounds σ (j, k))).1]
  have b := congrArg Complex.re (trace_eq_sum_embeddings ℂ (K := ℚ) (x := x * x))
  rw [congrArg (x * ·) e, Finset.mul_sum, map_sum, Finset.sum_eq_zero fun l _ => by
    rw [mul_smul_comm, map_smul, e, ← v, h]; exact smul_zero _, ← Finset.mul_sum, ← e] at b
  simp only [map_zero, Complex.zero_re, Complex.re_sum, map_mul, Complex.mul_re, a, mul_zero, zero_sub, Finset.sum_neg_distrib, zero_eq_neg] at b
  exact Complex.ext (a _) (mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 b _ (Finset.mem_univ _)))
theorem homogeneous_eval_ne_zero_and_place (s : complex_coordinate_condition n ℚ) (A : transform_compatible n ℤ) : s ᵥ* pairing_condition_of_abs_det_le A = ∑ j, s j • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A j) := funext fun _ => by rw [Finset.sum_apply]; rfl
theorem weighted_sum_decomposition (s : complex_coordinate_condition n ℚ) (A : transform_compatible n ℤ) : cartier_operator_of_perfect_field (s ᵥ* pairing_condition_of_abs_det_le A) = ∑ j, (s j : ℝ) • cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A j)) := funext fun _ => by simp [homogeneous_eval_ne_zero_and_place, cartier_operator_of_perfect_field]
theorem pro_100 (h : fib_100.finite_index_span_condition U X) : ∃ A : transform_compatible n ℤ, (∀ i j, |A i j| ≤ X) ∧ (∀ i, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A i) ∈ U) ∧ ∀ x, x ∈ U ↔ ∃ s, s ᵥ* pairing_condition_of_abs_det_le A = x := by
  obtain ⟨b, s, e, i⟩ := exists_linearIndependent ℚ {x ∈ U | ∃ a, x = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∧ ∀ i, |a i| ≤ X}
  have := i.finite
  have := Fintype.ofFinite b
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (β := Fin n) (i.fintype_card_le_finrank.trans_eq (by simp))
  choose A a1 a2 a3 using fun j : Fin n => show ∃ a : complex_coordinate_condition n ℤ, (∀ i, |a i| ≤ X) ∧ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U ∧ ∀ x, ε x = j → prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a = x by
    by_cases o : ∃ x, ε x = j
    · obtain ⟨x, rfl⟩ := o
      obtain ⟨m, a, r, k⟩ := s x.2
      exact ⟨a, k, r ▸ m, fun y c => ε.injective c ▸ r.symm⟩
    · exact ⟨0, by simp, (show 0 = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero 0 from funext fun _ => Int.cast_zero.symm) ▸ zero_mem U, fun x c => absurd ⟨x, c⟩ o⟩
  refine ⟨of A, a1, a2, fun x => ⟨fun m => ?_, fun ⟨s, r⟩ => r ▸ homogeneous_eval_ne_zero_and_place s _ ▸ sum_mem fun j _ => U.smul_mem _ (a2 j)⟩⟩
  simp only [homogeneous_eval_ne_zero_and_place]
  exact (Submodule.mem_span_range_iff_exists_fun ℚ).1 (Submodule.span_mono (fun y k => (Set.mem_range (f := fun j => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A j))).2 ⟨_, a3 _ ⟨y, k⟩ rfl⟩) (e.ge (h m)))
theorem fg_adjoin_and_is_transcendence_basis {c : ℕ} (h : is_admissible_complex_vector n c) : ∀ (T : RootCorootAxioms n) (A G : transform_compatible n ℤ) (X Y : ℕ), (∀ i j, |A i j| ≤ X) → (∀ i j, |G i j| ≤ Y) → (∀ x ∈ T, ∃ s, s ᵥ* pairing_condition_of_abs_det_le A = x) →
    (∀ s, s ᵥ* pairing_condition_of_abs_det_le A ∈ T ↔ s ᵥ* pairing_condition_of_abs_det_le G = 0) → fib_100.finite_index_span_condition T (n * ((Y + 2) ^ c * X)) := fun T A G X Y a g t e x m => by
  obtain ⟨s, rfl⟩ := t x m
  refine Submodule.mem_comap (f := (pairing_condition_of_abs_det_le A).vecMulLinear).1 (algebraic_independent_of_adjoin_eq_top (h (T.comap (pairing_condition_of_abs_det_le A).vecMulLinear) Y ⟨.range Gᵀ, Set.forall_mem_range.2 fun j i => g i j,
    fun s => (e s).trans ⟨fun k => Set.forall_mem_range.2 (congrFun k), fun k => funext fun j => k _ ⟨j, rfl⟩⟩⟩) (fun b p q => ?_) m)
  exact Submodule.subset_span ⟨p, b ᵥ* A, funext fun i => ((Int.castRingHom ℚ).map_vecMul A b i).symm, fun i => norm_sq_mul_pow_le_sum_of_squares q fun j => a j i⟩
end

variable {D : IsHypersurfacePresentation} {U M : RootCorootAxioms D.n} {y : complex_coordinate_condition D.n ℝ}
theorem proj_comp_smul_add (h : D.lie_subspace_compatible M y) : ∃ e : transform_compatible D.n ℚ, (∀ z, exists_positive_trace_ratio e *ᵥ z ∈ derivation_residue_set M ∧ ∀ x ∈ derivation_residue_set M, (z - exists_positive_trace_ratio e *ᵥ z) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x = 0) ∧ exists_positive_trace_ratio e * exists_positive_trace_ratio e = exists_positive_trace_ratio e ∧
    (∀ x ∈ derivation_residue_set M, exists_positive_trace_ratio e *ᵥ x = x) ∧ (exists_positive_trace_ratio e)ᵀ * scaled_mul_mem_filtration D.L ℝ = scaled_mul_mem_filtration D.L ℝ * exists_positive_trace_ratio e ∧
      ∀ x, (∀ z ∈ derivation_residue_set M, ad D.L ℝ x *ᵥ z ∈ derivation_residue_set M) → exists_positive_trace_ratio e * ad D.L ℝ x = ad D.L ℝ x * exists_positive_trace_ratio e := by
  choose b evr_100 blm_100 using fun i => exists_orthogonal_projection_1 M (fun w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (pairing_radical_eq_zero h _ (rational_cast_mem_real_span a) (real_pairing_zero_of_rat_pairing_zero k)) j)) (Pi.single i 1)
  have k : ∀ z, exists_positive_trace_ratio (of b)ᵀ *ᵥ z ∈ derivation_residue_set M ∧ ∀ x ∈ derivation_residue_set M, (z - exists_positive_trace_ratio (of b)ᵀ *ᵥ z) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x = 0 := fun z => by
    rw [show exists_positive_trace_ratio (of b)ᵀ *ᵥ z = ∑ i, z i • cartier_operator_of_perfect_field (b i) from funext fun j => by simp [exists_positive_trace_ratio, cartier_operator_of_perfect_field, mulVec, dotProduct, mul_comm]]
    refine ⟨sum_mem fun i _ => (derivation_residue_set M).smul_mem _ (rational_cast_mem_real_span (evr_100 i)), fun x a => ?_⟩
    rw [congrArg (· - _) (pi_eq_sum_univ' z), ← Finset.sum_sub_distrib, sum_dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← smul_sub, smul_dotProduct, show Pi.single i 1 - cartier_operator_of_perfect_field (b i) = cartier_operator_of_perfect_field (Pi.single i 1 - b i) from funext fun j => by
      simp [cartier_operator_of_perfect_field, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)], real_pairing_zero_of_rat_pairing_zero (blm_100 i) x a, smul_zero]
  refine ⟨_, k, ?_⟩
  generalize exists_positive_trace_ratio (of b)ᵀ = w at k
  have f : ∀ x ∈ derivation_residue_set M, w *ᵥ x = x := fun x m => (sub_eq_zero.1 (pairing_radical_eq_zero h _ (sub_mem m (k x).1) (k x).2)).symm
  have s : ∀ u v, u ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ w *ᵥ v = (w *ᵥ u) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ w *ᵥ v := fun u v =>
    sub_eq_zero.1 ((sub_dotProduct ..).symm.trans ((k u).2 _ (k v).1))
  refine ⟨ext_iff_mulVec.2 fun z => (mulVec_mulVec ..).symm.trans (f _ (k z).1), f, exists_endomorphism_of_transcendence_basis fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, s u, scaled_pairing_comm, s v, scaled_pairing_comm], fun x c => ext_iff_mulVec.2 fun z => ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine sub_eq_zero.1 (pairing_radical_eq_zero h _ (sub_mem (k _).1 (c _ (k z).1)) fun u m => ?_)
  rw [← sub_sub_sub_cancel_left _ _ (ad D.L ℝ x *ᵥ z), sub_dotProduct, (k _).2 u m, ← mulVec_sub, ad_skew_adjoint, (k z).2 _ (c u m), neg_zero, sub_zero]
theorem valuation_approximation_of_dedekind (h : D.SmallRangeSequence U y) (l : D.dyadic_quadratic_valuation_bound U y ≤ D.sd y) : ∀ x ∈ U, ∀ z ∈ D.subobject_of_weighted_submodule y, ad D.L ℚ x *ᵥ z ∈ D.subobject_of_weighted_submodule y := by
  have m := small_range_sequence_of_det h.1
  have le : D.subobject_of_weighted_submodule y ≤ U := sInf_le h.2
  have e : derivation_residue_set (D.subobject_of_weighted_submodule y) ⊓ D.pp y = derivation_residue_set U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (derivation_residue_set_le_iff.2 le)) (by
    rw [finrank_residue_inf_plane (lie_compatible_of_small_range h), finrank_residue_inf_plane (lie_compatible_of_small_range m)]; exact Nat.mul_le_mul_left 2 l)
  have : D.subobject_of_weighted_submodule y ≤ D.subobject_of_weighted_submodule y ⊓ fib_100.transcendental_div_of_algebraic_independent D U (D.subobject_of_weighted_submodule y) := sInf_le ⟨fun a p b q => ⟨m.2.1 a p.1 b q.1, mem_centralizer_bot_iff.2 fun x u => by
      rw [exists_section_derivative_matrix]; exact add_mem (m.2.1 _ (mem_centralizer_bot_iff.1 p.2 x u) b q.1) (m.2.1 a p.1 _ (mem_centralizer_bot_iff.1 q.2 x u))⟩,
    mem_real_span_of_rational_duals.2 fun φ => ⟨mem_real_span_of_rational_duals.1 m.2.2 φ, mem_centralizer_bot_iff.2 fun x u => by
      rw [ad_mul_vec_eq_neg_swap, ← linear_map_ad_mul_vec]; exact neg_mem (mem_real_span_of_rational_duals.1 (e.ge ⟨(lie_compatible_of_small_range h).2.2 x u, _, rfl⟩).1 φ)⟩⟩
  exact fun x u z k => mem_centralizer_bot_iff.1 (this k).2 x u
theorem triple_iterate_le_of_ack_bound (a b : complex_coordinate_condition D.n ℚ) : cartier_operator_of_perfect_field a ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ cartier_operator_of_perfect_field b = (a ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ b : ℚ) := by simp [cartier_operator_of_perfect_field, scaled_mul_mem_filtration, mulVec, dotProduct]
theorem adjoint_map_complex (a : complex_coordinate_condition D.n ℤ) : (ad D.L ℝ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a))).map Complex.ofReal = (ad D.L ℤ a).map (algebraMap ℤ ℂ) := by
  rw [ad_rat_cast_2, adjoint_int_cast]; ext; simp [exists_positive_trace_ratio, pairing_condition_of_abs_det_le]

open PolynomialMethods.K in
set_option synthInstance.maxSize 9999 in
theorem exists_exponential_counting_parameters {n c κ : ℕ} (b : PolynomialMethods.ContainsSpecialLinear_1 κ) (l : n ≤ κ) (lc : c ≤ PolynomialMethods.A 1 κ) : ((2 + 2) ^ c + n * (n * (n * (κ * κ) * 1) *
    (n * (((1 + (n + n)) ^ (n * (n + n)) * ((n + n) * (n * (n * (n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2) * κ)))) ^ 2 + 2) ^ c *
      (n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2))))) + 2) ^ c ≤ PolynomialMethods.A 9 κ := by
  have k : ScaleDominates (is_term_fintype_sum 0 (mem_iff_ad_vanishes b)) κ 0 := ⟨(lt_ack_right 6 κ).le⟩
  have : ScaleDominates (is_term_fintype_sum 0 (mem_iff_ad_vanishes b)) n 0 := ⟨l.trans k.le⟩
  have : ScaleDominates (is_term_fintype_sum 0 (mem_iff_ad_vanishes b)) c 0 := ⟨lc⟩
  have : ScaleDominates (is_term_fintype_sum 0 (mem_iff_ad_vanishes b)) (n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2)) 20 := ⟨o097893 _ _ 20⟩
  generalize n * ((n * (n * (n * (n * (2 * κ) * (n * (2 * κ))))) + 2) ^ c * 2) = p at *
  exact (o097893 _ _ 99).trans (intertwining_complexity_le b)
open Polynomial in
theorem associated_subspace_eq_span_orbit : PolynomialMethods.G.finite_index_condition := fun D κ definable_vector_combination cont_diff_at_smul_fderiv_apply => by
  obtain ⟨c, lc, hc⟩ := exists_bounded_admissible_vector definable_vector_combination cont_diff_at_smul_fderiv_apply.1
  have ha := fg_adjoin_and_is_transcendence_basis hc
  have hb := hc.mat_100
  have hκ := abs_ad_entry_le_1 cont_diff_at_smul_fderiv_apply
  have hk := abs_scaled_product_entry_le cont_diff_at_smul_fderiv_apply
  generalize hκ' : D.n * (D.n * (κ * κ) * 1) = κ' at hk
  let p₁ : ℕ[X] := C D.n * ((C D.n * (C D.n * (C D.n * (C D.n * (X * C κ) * (C D.n * (X * C κ))))) + C 2) ^ c * X)
  let p₂ : ℕ[X] := C D.n * ((C ((1 + (D.n + D.n)) ^ (D.n * (D.n + D.n))) * (C (D.n + D.n) * (C D.n * (C D.n * (p₁ * C κ)))) ^ 2 + C 2) ^ c * p₁)
  refine fun U y x h l sp => mono ?_ ((Nat.le_of_succ_le (eval_add_one_le_pow_eval_two (((X + C 2) ^ c + C D.n * (C κ' * p₂) + C 2) ^ c) x)).trans
    (Nat.pow_le_pow_right (by omega) (by
      simp only [p₂, p₁, eval_mul, eval_add, eval_pow, eval_C, eval_X, ← hκ']; exact exists_exponential_counting_parameters definable_vector_combination cont_diff_at_smul_fderiv_apply.1 lc)))
  have m := small_range_sequence_of_det h.1
  have le : D.subobject_of_weighted_submodule y ≤ U := sInf_le h.2
  have id := valuation_approximation_of_dedekind h l
  have filtered_coefficient_height_estimate := mem_homogeneous_system_1 h.1
  obtain ⟨e, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩ := proj_comp_smul_add (lie_compatible_of_small_range m)
  have eval_zero_combination_eq_sq := fun x u => integral_polynomial_hypothesis_of_aux_conditions x (ad_mem_of_rational_generators (fun x u z k => rational_cast_mem_real_span (id x u z k)) x u)
  obtain ⟨A, a1, a2, a3⟩ := pro_100 sp
  choose G g1 g2 using fun j l => show ∃ g : ℤ, |g| ≤ (D.n * (D.n * (D.n * (D.n * (x * κ) * (D.n * (x * κ))))) : ℕ) ∧
      (g : ℝ) = (exists_positive_trace_ratio e * (ad D.L ℝ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A j))) * ad D.L ℝ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A l))))).trace by
    obtain ⟨τ, t1, t2⟩ := eval_eq_sum_of_degree_cover (e := Complex.ofRealHom.mapMatrix (exists_positive_trace_ratio e)) (B := Complex.ofRealHom.mapMatrix (ad D.L ℝ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A j))) *
      ad D.L ℝ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A l))))) (by rw [← map_mul, e2]) (Commute.map (Commute.mul_right (eval_zero_combination_eq_sq _ (rational_cast_mem_real_span (a2 j))) (eval_zero_combination_eq_sq _ (rational_cast_mem_real_span (a2 l)))) _)
    rw [map_mul, show Complex.ofRealHom.mapMatrix _ = _ from adjoint_map_complex (A j), show Complex.ofRealHom.mapMatrix _ = _ from adjoint_map_complex (A l), ← Matrix.map_mul] at t2
    rw [← map_mul, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace] at t1
    rw [ad_rat_cast_2, ad_rat_cast_2, ← matrix_transform_mul_1, ← matrix_transform_mul_1, show (exists_positive_trace_ratio _).trace = _ from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm] at t1 ⊢
    obtain ⟨g, r⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ)).1 (t1.symm ▸ IsIntegral.sum _ fun k _ =>
      (t2 k).elim (· ▸ isIntegral_zero) fun v => ⟨_, charpoly_monic _, evaluation_via_optional_variable.1 v⟩ : IsIntegral ℤ (Complex.ofRealHom (Rat.castHom ℝ _))))
    rw [← r, eq_intCast, map_intCast] at t1 ⊢
    have := ((congrArg norm t1).trans_le (norm_sum_le _ _)).trans (Finset.sum_le_card_nsmul _ _ _ fun k _ => (t2 k).elim
      (fun z => by rw [z, norm_zero]; exact Nat.cast_nonneg _) (absolute_value_comparison_of_extension_tests fun i i' => norm_sq_mul_pow_le_sum_of_squares (hκ _ _ (a1 j) i) fun k => hκ _ _ (a1 l) k i'))
    rw [map_intCast, Complex.norm_intCast, Finset.card_fin, nsmul_eq_mul] at this
    exact ⟨g, by exact_mod_cast this, rfl⟩
  have s1 : fib_100.finite_index_span_condition (U ⊓ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y)) (p₁.eval x) := by
    simp only [p₁, eval_mul, eval_add, eval_pow, eval_C, eval_X]
    refine ha _ A (of G) _ _ a1 g1 (fun z k => (a3 z).1 k.1) fun s => ?_
    have u := (a3 _).2 ⟨s, rfl⟩
    have v : ∀ l, (s ᵥ* pairing_condition_of_abs_det_le (of G)) l = (exists_positive_trace_ratio e * ad D.L ℝ (cartier_operator_of_perfect_field (s ᵥ* pairing_condition_of_abs_det_le A)) * ad D.L ℝ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A l)))).trace := fun l => by
      simp only [weighted_sum_decomposition, ad_sum_1, ad_smul_of_comm_ring, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul, mul_assoc, ← g2]
      simp [homogeneous_eval_ne_zero_and_place, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
    generalize s ᵥ* pairing_condition_of_abs_det_le A = z at *
    refine ⟨fun k => funext fun l => Rat.cast_eq_zero.1 ((v l).trans ?_), fun k => ⟨u, mem_residue_set_iff.1 (mem_centralizer_iff_ad_mul_vec_eq_zero.2 fun t w => ?_)⟩⟩
    · rw [eval_zero_combination_eq_sq _ (rational_cast_mem_real_span u), show ad D.L ℝ (cartier_operator_of_perfect_field z) * exists_positive_trace_ratio e = 0 from ext_iff_mulVec.2 fun t => by
        rw [← mulVec_mulVec, ad_mul_vec_eq_neg_swap, mem_centralizer_iff_ad_mul_vec_eq_zero.1 (rational_cast_mem_real_span k.2) _ (e1 t).1, neg_zero, zero_mulVec], zero_mul, trace_zero]
    have o : affine_map_intertwines D.L y *ᵥ cartier_operator_of_perfect_field z ∈ derivation_residue_set U := by
      rw [affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
      exact add_mem (rational_cast_mem_real_span u) ((derivation_residue_set U).smul_mem _ (lie_sub_of_sub h.2.1 _ h.2.2 _ (lie_sub_of_sub h.2.1 _ h.2.2 _ (rational_cast_mem_real_span u))))
    have t0 : (exists_positive_trace_ratio e * ad D.L ℝ (cartier_operator_of_perfect_field z) * ad D.L ℝ (affine_map_intertwines D.L y *ᵥ cartier_operator_of_perfect_field z)).trace = 0 := (mul_vec_mem_of_generators (W := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ
      LinearMap.mulLeft ℝ (exists_positive_trace_ratio e * ad D.L ℝ (cartier_operator_of_perfect_field z)) ∘ₗ matrix_to_derivation_polynomial D.L ℝ))).2 (fun t w => by
        obtain ⟨s, rfl⟩ := (a3 t).1 w
        exact weighted_sum_decomposition s A ▸ sum_mem fun l _ => Submodule.smul_mem _ _ ((v l).symm.trans (Rat.cast_eq_zero.2 (congrFun k l)))) o
    have c1 : Commute (exists_positive_trace_ratio e) (affine_map_intertwines D.L y) := (Commute.one_right _).add_right ((Commute.pow_right (eval_zero_combination_eq_sq y h.2.2) 2).smul_right _)
    have c2 := parabolic_lie_automorphism_affine filtered_coefficient_height_estimate.1 (affine_map_intertwines D.L y *ᵥ cartier_operator_of_perfect_field z)
    rw [hom_200 filtered_coefficient_height_estimate] at c2
    have := transfer_lie_bounds (m := exists_positive_trace_ratio e * ad D.L ℝ (cartier_operator_of_perfect_field z)) (m' := -(ad D.L ℝ (affine_map_intertwines D.L y *ᵥ cartier_operator_of_perfect_field z) * exists_positive_trace_ratio e)) (fiber_matrix_pos_def filtered_coefficient_height_estimate) (by
      rw [transpose_mul, finite_type_of_open_fiber_point]
      linear_combination (norm := noncomm_ring) -((ad D.L ℝ (cartier_operator_of_perfect_field z))ᵀ * finite_prime_condition_of_max_valuation_diff * affine_map_intertwines D.L y) - transpose_ad_mul_eq_neg_mul_ad (L := D.L) (cartier_operator_of_perfect_field z) * exists_positive_trace_ratio e * affine_map_intertwines D.L y +
        scaled_mul_mem_filtration D.L ℝ * ad D.L ℝ (cartier_operator_of_perfect_field z) * c1.eq - scaled_mul_mem_filtration D.L ℝ * c2 * exists_positive_trace_ratio e) (by
      rw [mul_neg, trace_neg, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, e2, t0, neg_zero])
    rw [ad_mul_vec_eq_neg_swap, ← spe_100 t w, mulVec_mulVec, ← eval_zero_combination_eq_sq _ (rational_cast_mem_real_span u), this, zero_mulVec, neg_zero]
  clear g1 g2 a1 a2 a3
  obtain ⟨A, a1, a2, a3⟩ := pro_100 s1
  have cm : ∀ j, Commute (ad D.L ℝ y) (ad D.L ℝ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A j)))) := fun j => sub_eq_zero.1 (by
    rw [← ad_mul_vec_eq_commutator, mem_centralizer_iff_ad_mul_vec_eq_zero.1 (rational_cast_mem_real_span (a2 j).2) y m.2.2, ad_zero_2])
  have cc' : ∀ j, Commute (D.complex_structure_intertwine y) ((ad D.L ℤ (A j)).map (algebraMap ℤ ℂ)) := fun j => by
    rw [← adjoint_map_complex, IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification]; exact (cm j).map Complex.ofRealHom.mapMatrix
  have polynomial_family_relation_of_det_bound : ∀ B : transform_compatible D.n ℤ, (-B).map (algebraMap ℤ ℂ) = -B.map (algebraMap ℤ ℂ) := map_neg (algebraMap ℤ ℂ).mapMatrix
  choose τ t1 t2 using fun j => eval_eq_sum_of_degree_cover (bounded_annihilator_idempotent h.1).1 ((((cc' j).smul_left Complex.I).sub_left ((cc' j).pow_left 2)).smul_left _)
  choose τ' u1 mem_subfield_of_algebraic_sequence using fun j => eval_eq_sum_of_degree_cover (bounded_annihilator_idempotent h.1).2 ((((cc' j).smul_left Complex.I).add_left ((cc' j).pow_left 2)).smul_left _).neg_left.neg_right
  have r : ∀ j μ, IntegralMatrixHypotheses ((ad D.L ℤ (A j)).map (algebraMap ℤ ℂ)) μ → μ.re = 0 ∧ ‖μ‖ ≤ (D.n * (D.n * (p₁.eval x * κ)) : ℕ) := fun j μ v =>
    ⟨real_part_eigenvalue_eq_zero (fiber_matrix_pos_def filtered_coefficient_height_estimate) (by
      have : Commute (affine_map_intertwines D.L y) _ := (Commute.one_left _).add_left (((cm j).pow_left 2).smul_left _)
      rw [finite_type_of_open_fiber_point]
      linear_combination (norm := noncomm_ring) -(transpose_ad_mul_eq_neg_mul_ad (L := D.L) (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A j))) * affine_map_intertwines D.L y) - scaled_mul_mem_filtration D.L ℝ * this.eq) (adjoint_map_complex _ ▸ v),
      absolute_value_comparison_of_extension_tests (hκ _ _ (a1 j)) v⟩
  obtain ⟨G, g1, g2⟩ := rel (N := 1 + (D.n + D.n)) (Y := D.n * (D.n * (p₁.eval x * κ))) (fun j => X * ((ad D.L ℤ (A j)).charpoly * (-ad D.L ℤ (A j)).charpoly))
    (fun j => ⟨monic_X.mul ((charpoly_monic _).mul (charpoly_monic _)), natDegree_mul_le.trans (add_le_add natDegree_X_le
      (natDegree_mul_le.trans (by simp)))⟩) (fun j μ z => by
      simp only [map_mul, aeval_X, mul_eq_zero, ← evaluation_via_optional_variable, polynomial_family_relation_of_det_bound] at z
      rcases z with rfl | z | ⟨v, v0, z⟩
      exacts [⟨rfl, norm_zero.trans_le (Nat.cast_nonneg _)⟩, r j μ z, by
        simpa only [Complex.neg_re, neg_eq_zero, norm_neg] using r j (-μ) ⟨v, v0, by rw [neg_smul, ← z, neg_mulVec, neg_neg]⟩])
    (fun p => Sum.elim (τ p.1) (τ' p.1) p.2) (by
      simp only [map_mul, aeval_X, mul_eq_zero, ← evaluation_via_optional_variable, polynomial_family_relation_of_det_bound]
      rintro ⟨j, k | k⟩
      exacts [(t2 j k).imp_right .inl, (mem_subfield_of_algebraic_sequence j k).imp_right .inr])
  let I : RootCorootAxioms D.n := U ⊓ ⨅ t ∈ D.subobject_of_weighted_submodule y, (dot_singleton_coordinate t).comap (scaled_mul_mem_filtration D.L ℚ).mulVecLin
  have ist_101 : ∀ z, z ∈ I ↔ z ∈ U ∧ ∀ t ∈ D.subobject_of_weighted_submodule y, t ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ z = 0 := fun z => by simp only [I, Submodule.mem_inf, Submodule.mem_iInf]; rfl
  have nd : ∀ {V}, D.lie_subspace_compatible V y → ∀ w ∈ V, (∀ t ∈ V, t ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ w = 0) → w = 0 := fun n w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (pairing_radical_eq_zero n _ (rational_cast_mem_real_span a) (real_pairing_zero_of_rat_pairing_zero fun t b => (scaled_pairing_comm ..).trans (k t b))) j)
  have s2 : fib_100.finite_index_span_condition I (p₂.eval x) := by
    simp only [p₂, eval_mul, eval_add, eval_pow, eval_C]
    rw [Fintype.card_sum, Fintype.card_fin] at g1
    refine ha _ A G _ _ a1 g1 (fun z k => (a3 z).1 ⟨k.1, mem_matrix_centralizer_iff.2 fun t w => nd (lie_compatible_of_small_range m) _ (ad_mul_vec_eq_neg_swap t z ▸ neg_mem (id z k.1 t w)) fun t' w' =>
      neg_eq_zero.1 ((ad_skew_adjoint ..).symm.trans (((ist_101 z).1 k).2 _ (m.2.1 t w t' w')))⟩) fun s => Iff.trans ?_ (g2 s)
    have u := (a3 _).2 ⟨s, rfl⟩
    rw [show ∑ j, s j • ∑ k, Sum.elim (τ j) (τ' j) k = Complex.I * (y ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ cartier_operator_of_perfect_field (s ᵥ* pairing_condition_of_abs_det_le A) : ℝ) by
      simp only [weighted_sum_decomposition, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, Complex.ofReal_sum, Finset.mul_sum, dot_killing_mul_vec_eq_trace_2, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, ← t1, ← u1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← trace_add, mul_neg, ← sub_eq_add_neg, ← sub_mul, show D.pm y - D.exi_101 y = Complex.I • D.complex_structure_intertwine y by rw [IsHypersurfacePresentation.pm, IsHypersurfacePresentation.exi_101]; module,
        smul_mul_assoc, trace_smul, ← adjoint_map_complex, IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification]
      simp [Rat.smul_def, trace, mul_apply, mul_left_comm], mul_eq_zero_iff_left Complex.I_ne_zero, Complex.ofReal_eq_zero, ist_101, and_iff_right (show _ ∈ U from u.1)]
    generalize s ᵥ* pairing_condition_of_abs_det_le A = z at *
    refine ⟨fun k => (scaled_pairing_comm ..).trans (real_pairing_zero_of_rat_pairing_zero (fun t w => (scaled_pairing_comm ..).trans (k t w)) y m.2.2), fun k t w => (dotProduct_comm ..).trans ?_⟩
    refine (show D.subobject_of_weighted_submodule y ≤ D.subobject_of_weighted_submodule y ⊓ dot_singleton_coordinate (scaled_mul_mem_filtration D.L ℚ *ᵥ z) from sInf_le ⟨fun a p b q => ⟨m.2.1 a p.1 b q.1, (dotProduct_comm (scaled_mul_mem_filtration D.L ℚ *ᵥ z) _).trans ?_⟩,
      mem_real_span_of_rational_duals.2 fun φ => ⟨mem_real_span_of_rational_duals.1 m.2.2 φ, ?_⟩⟩) w |>.2
    · rw [ad_skew_adjoint, mem_matrix_centralizer_iff.1 u.2 a p.1, mulVec_zero, dotProduct_zero, neg_zero]
    · have := congrArg φ k
      rw [show scaled_mul_mem_filtration D.L ℝ = exists_positive_trace_ratio (scaled_mul_mem_filtration D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, lifted_matrix_mul_vec, dotProduct, map_sum, map_zero] at this
      exact Eq.trans (a := ∑ i, (scaled_mul_mem_filtration D.L ℚ *ᵥ z) i • φ (y i)) (Finset.sum_congr rfl fun i _ => ((φ.map_smul _ _).symm.trans (congrArg φ ((Rat.smul_def ..).trans (mul_comm ..))))) this
  obtain ⟨S, c1, c2⟩ := hb U x sp
  simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X]
  have exists_unimodular_congr_lower_bound_of_diag : ∀ z, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (scaled_mul_mem_filtration D.L ℤ *ᵥ z) = scaled_mul_mem_filtration D.L ℚ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z := fun z => funext fun i => (Int.castRingHom ℚ).map_mulVec _ z i
  refine hc _ _ ⟨S ∪ (scaled_mul_mem_filtration D.L ℤ *ᵥ ·) '' {z | prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z ∈ I ∧ ∀ i, |z i| ≤ (p₂.eval x : ℕ)}, ?_, fun t => ⟨fun w => ?_, fun k => ?_⟩⟩
  · rintro _ (w | ⟨z, w, rfl⟩) i
    · exact (c1 _ w i).trans (Int.ofNat_le.2 (Nat.le_add_right ..))
    · exact (norm_sq_mul_pow_le_sum_of_squares (hk i) w.2).trans (Int.ofNat_le.2 (Nat.le_add_left ..))
  · rintro _ (u | ⟨z, u, rfl⟩)
    exacts [(c2 t).1 (le w) _ u, exists_unimodular_congr_lower_bound_of_diag z ▸ ((ist_101 _).1 u.1).2 t w]
  have bounded_polynomial_projection : ∀ t ∈ U, ∃ b ∈ D.subobject_of_weighted_submodule y, t - b ∈ I := fun t u => (exists_orthogonal_projection_1 _ (fun w a k => nd (lie_compatible_of_small_range m) w a fun t b => (scaled_pairing_comm ..).trans (k t b)) t).imp
    fun b v => ⟨v.1, (ist_101 _).2 ⟨sub_mem u (le v.1), fun t w => (scaled_pairing_comm ..).trans (v.2 t w)⟩⟩
  obtain ⟨b, w, v⟩ := bounded_polynomial_projection t ((c2 t).2 fun s w => k s (.inl w))
  have o := algebraic_independent_of_adjoin_eq_top (W := (dot_singleton_coordinate t).comap (scaled_mul_mem_filtration D.L ℚ).mulVecLin) s2 fun z p q => (congrArg _ (exists_unimodular_congr_lower_bound_of_diag z)).symm.trans (k _ (.inr ⟨z, ⟨p, q⟩, rfl⟩))
  refine sub_eq_zero.1 (nd (lie_compatible_of_small_range h) _ v.1 fun s u => ?_) ▸ w
  obtain ⟨b', w', v'⟩ := bounded_polynomial_projection s u
  rw [← sub_add_cancel s b', add_dotProduct, ((ist_101 _).1 v).2 b' w', add_zero, scaled_pairing_comm, sub_dotProduct, ((ist_101 _).1 v').2 b w, sub_zero]
  exact o v'

end finite_scale_index.WeightedAutomorphyFactor.ProjectivePolynomial
