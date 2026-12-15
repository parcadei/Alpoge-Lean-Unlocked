import P.AffineRatioCoverBounds_M31453

noncomputable section
namespace w_arith.UniformTestBounds.ValuedPolynomialExtensions_3
open has_bounded_polynomial_representation.V Polynomial IntermediateField IsLocalRing

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

def witt_polynomial_eval (W : ValuationSubring K) (f : L) : W[X] →+* L :=
  (aeval f : K[X] →ₐ[K] L).toRingHom.comp (mapRingHom (algebraMap W K))

theorem witt_polynomial_eval_eq_aeval (f : L) (P : W[X]) : witt_polynomial_eval W f P = aeval f (P.map (algebraMap W K)) := rfl

def eval_bind_1 (W : ValuationSubring K) (f : L) : W[X] →+* K⟮f⟯ :=
  (aeval (AdjoinSimple.gen K f) : K[X] →ₐ[K] K⟮f⟯).toRingHom.comp (mapRingHom (algebraMap W K))

theorem witt_eval_base_change_2 (f : L) (P : W[X]) : (eval_bind_1 W f P : L) = witt_polynomial_eval W f P :=
  (aeval_algHom_apply K⟮f⟯.val (AdjoinSimple.gen K f) (P.map (algebraMap W K))).symm

theorem residue_witt_polynomial_eval (V : ValuationExtensionWithFrame L W) {f : L} (hf : f ∈ V.V) (P : W[X]) :
    witt_polynomial_eval W f P ∈ V.V ∧ V.dist_le_of_rare_residue_error (witt_polynomial_eval W f P) = aeval (V.dist_le_of_rare_residue_error f) (P.map (residue W)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.map_add, map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [V.residue_reduction_add hp.1 hq.1, hp.2, hq.2]⟩
  | monomial n a =>
    have h1 : witt_polynomial_eval W f (monomial n a) = algebraMap K L a * f ^ n := by
      rw [witt_polynomial_eval_eq_aeval, Polynomial.map_monomial, aeval_monomial]; rfl
    have ha : algebraMap K L a ∈ V.V := (V.above a).2 a.2
    rw [h1, Polynomial.map_monomial, aeval_monomial]
    refine ⟨mul_mem ha (pow_mem hf n), ?_⟩
    rw [V.reduce_prime_pow_mul ha (pow_mem hf n), V.reduction_pow hf, V.map_algebra_map_eq_algebra_map_residue]

theorem residue_sum_smul_2 (V : ValuationExtensionWithFrame L W) {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, g i ∈ V.V) :
    (∑ i ∈ s, g i) ∈ V.V ∧ V.dist_le_of_rare_residue_error (∑ i ∈ s, g i) = ∑ i ∈ s, V.dist_le_of_rare_residue_error (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨zero_mem _, by simp [V.ad_mul_vec_eq_zero_map]⟩
  | insert i s hi ih =>
    have h1 := hg i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨add_mem h1 h2.1, by rw [V.residue_reduction_add h1 h2.1, h2.2]⟩

theorem witt_evaluation_ne_zero_of_residue (V : ValuationExtensionWithFrame L W) {f : L} (hf : f ∈ V.V) (hT : Transcendental (ResidueField W) (V.dist_le_of_rare_residue_error f))
    {P : W[X]} (hP : P.map (residue W) ≠ 0) : V.dist_le_of_rare_residue_error (witt_polynomial_eval W f P) ≠ 0 := by
  rw [(residue_witt_polynomial_eval V hf P).2]; exact fun h => hT ⟨_, hP, h⟩

theorem valuation_of_transcendental_residue {f : L} {d : ℕ} (β : Module.Basis (Fin d) K⟮f⟯ L) (p : Matrix (Fin d) (Fin d) W[X])
    (hp : ∀ a a', polynomial_valuation_condition_at_pair f (β a * β a') ((p a a').map (algebraMap W K)))
    (V : ValuationExtensionWithFrame L W) (hf : f ∈ V.V) (hT : Transcendental (ResidueField W) (V.dist_le_of_rare_residue_error f))
    (hD : p.det.map (residue W) ≠ 0) (hβ : ∀ a, β a ∈ V.V) {w : L} (hw : w ∈ V.V) (q : Fin d → W[X])
    (hq : ∀ a, polynomial_valuation_condition_at_pair f (w * β a) ((q a).map (algebraMap W K))) (tan_101 : ∀ a, (q a).map (residue W) = 0) :
    V.dist_le_of_rare_residue_error w = 0 := by
  classical
  set ι := eval_bind_1 W f with hι
  have trace_bound_of_entry_bounds : ∀ a a', Algebra.trace K⟮f⟯ L (β a * β a') = ι (p a a') := fun a a' =>
    Subtype.ext ((hp a a').trans (witt_eval_base_change_2 f _).symm)
  have even_theta_relations_of_arithmetic_data : ∀ a, Algebra.trace K⟮f⟯ L (w * β a) = ι (q a) := fun a =>
    Subtype.ext ((hq a).trans (witt_eval_base_change_2 f _).symm)
  set c := β.repr w with hc
  have hw' : w = ∑ a, c a • β a := (β.sum_repr w).symm
  have h1 : ∀ a', ι (q a') = ∑ a, ι (p a a') * c a := fun a' => by
    rw [← even_theta_relations_of_arithmetic_data, hw', Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_mul_assoc, LinearMap.map_smul, trace_bound_of_entry_bounds, smul_eq_mul, mul_comm]
  set M : Matrix (Fin d) (Fin d) K⟮f⟯ := (p.map ι).transpose with hM
  have h_loc_10337 : M.mulVec (fun a => c a) = fun a' => ι (q a') := funext fun a' => by
    rw [h1]; rfl
  have h2 : (ι p.det) • (fun a => c a) = fun a => ι (∑ a', p.transpose.adjugate a a' * q a') := by
    have e1 : M.adjugate.mulVec (M.mulVec (fun a => c a)) = M.det • (fun a => c a) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have e2 : M.det = ι p.det := by
      rw [hM, Matrix.det_transpose, RingHom.map_det]; rfl
    have spe_100 : M.adjugate = p.transpose.adjugate.map ι := by
      rw [hM, ← Matrix.transpose_map, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; rfl
    rw [← e2, ← e1, h_loc_10337, spe_100]
    funext a
    simp [Matrix.mulVec, dotProduct, map_sum]
  set R : Fin d → W[X] := fun a => ∑ a', p.transpose.adjugate a a' * q a' with hR
  have h3 : witt_polynomial_eval W f p.det * w = ∑ a, witt_polynomial_eval W f (R a) * β a := by
    conv_lhs => rw [hw', Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := congrFun h2 a
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [Algebra.smul_def, ← mul_assoc, ← witt_eval_base_change_2, ← witt_eval_base_change_2]
    change ((ι p.det : K⟮f⟯) : L) * ((c a : K⟮f⟯) : L) * β a = _
    rw [← IntermediateField.coe_mul, this]
  have hlo_118 : ∀ a, (R a).map (residue W) = 0 := fun a => by
    simp [hR, Polynomial.map_sum, Polynomial.map_mul, tan_101]
  have hD' := residue_witt_polynomial_eval V hf p.det
  have hlhs := V.reduce_prime_pow_mul hD'.1 hw
  rw [h3] at hlhs
  have h_loc_5629 : ∀ a, witt_polynomial_eval W f (R a) * β a ∈ V.V ∧ V.dist_le_of_rare_residue_error (witt_polynomial_eval W f (R a) * β a) = 0 := fun a => by
    have hr := residue_witt_polynomial_eval V hf (R a)
    refine ⟨mul_mem hr.1 (hβ a), ?_⟩
    rw [V.reduce_prime_pow_mul hr.1 (hβ a), hr.2, hlo_118, map_zero, zero_mul]
  rw [(residue_sum_smul_2 V _ _ fun a _ => (h_loc_5629 a).1).2, Finset.sum_eq_zero fun a _ => (h_loc_5629 a).2] at hlhs
  exact (mul_eq_zero.1 hlhs.symm).resolve_left (witt_evaluation_ne_zero_of_residue V hf hT hD)

end w_arith.UniformTestBounds.ValuedPolynomialExtensions_3
