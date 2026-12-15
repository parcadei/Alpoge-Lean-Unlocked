import P.ExistsRingModelOfGaloisRatFunc_M70898
import P.PowMulMemOfSpanMulLe_M64728
import P.LieNormBound_M15518

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT.M
open Matrix Complex finite_scale_index.Lie finite_scale_index.L finite_scale_index.Top finite_scale_index.Top.U
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n r : ℕ} {L : IntegralLieBracket n} {J : complex_coordinate_condition n ℝ} {E : BoundedLieFiltration} {ι : Type} [Fintype ι] [DecidableEq ι] {x y : complex_coordinate_condition n ℂ}

theorem height_bound_of_valuation_bounds {Q A B : transform_compatible n ℝ} (h : Q.PosDef) (e : Aᵀ * Q = -(Q * B)) (z : A ≠ 0) : (A * B).trace < 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := exists_quadratic_lie_separator h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have t : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have b : P' * B * P = -(P' * A * P)ᵀ := by
    rw [transpose_mul, transpose_mul, ← mul_one (Aᵀ * _), ← i', ← mul_assoc _ P', mul_assoc Aᵀ, e, neg_mul, mul_neg, neg_neg,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, t, one_mul]
  have m0 : P' * A * P ≠ 0 := fun e => z (by
    rw [← one_mul A, ← mul_one A, ← i, mul_assoc, ← mul_assoc A, ← mul_assoc P', ← mul_assoc P', e, zero_mul, mul_zero])
  rw [← mul_one (A * B), ← mul_one A, ← i, ← mul_assoc _ P P', trace_mul_comm,
    show P' * (A * (P * P') * B * P) = P' * A * P * (P' * B * P) by simp only [mul_assoc], b, mul_neg, trace_neg, neg_lt_zero]
  exact (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun e =>
    m0 (trace_mul_conjTranspose_self_eq_zero_iff.1 e)
theorem adjoint_positivity_criterion (c : ad L ℝ J ^ 3 = -ad L ℝ J) (β : LinearMap.BilinForm ℝ (complex_coordinate_condition n ℝ)) (s : ∀ u v, β u v = β v u)
    (i : ∀ x u v, β (ad L ℝ x *ᵥ u) v = -β u (ad L ℝ x *ᵥ v)) (p : ∀ u ≠ 0, 0 < -β u (affine_map_intertwines L J *ᵥ u))
    (z : ∀ x, ad L ℝ x = 0 → x = 0) : J ∈ homogeneous_system_of_integral_extension L := by
  obtain ⟨B, rfl⟩ := toBilin'.surjective β
  simp only [toBilin'_apply'] at s i p
  have a : ∀ x, (ad L ℝ x)ᵀ * B = -(B * ad L ℝ x) := fun x => exists_endomorphism_of_transcendence_basis fun u v => by
    rw [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, i, neg_mulVec, dotProduct_neg, mulVec_mulVec]
  have k : ∀ B : transform_compatible n ℝ, Bᵀ = B → (ad L ℝ J)ᵀ * B = -(B * ad L ℝ J) → (-(B * affine_map_intertwines L J)).IsHermitian := fun B s a => by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_mul, s, affine_map_intertwines, two_smul, pow_two]
    simp only [transpose_add, transpose_mul, transpose_one]
    linear_combination (norm := noncomm_ring) a * ad L ℝ J + a * ad L ℝ J - (ad L ℝ J)ᵀ * a - (ad L ℝ J)ᵀ * a
  have q : (-(B * affine_map_intertwines L J)).PosDef := .of_dotProduct_mulVec_pos (k B (exists_endomorphism_of_transcendence_basis fun u v => by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, s]) (a J)) fun u d => by
      rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec]; exact p u d
  refine ⟨c, .of_dotProduct_mulVec_pos (k _ scaled_mul_mem_filtration_transpose (transpose_ad_mul_eq_neg_mul_ad J)) fun u d => ?_⟩
  rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dot_killing_mul_vec_eq_trace_2, neg_pos]
  refine height_bound_of_valuation_bounds (B := ad L ℝ (affine_map_intertwines L J *ᵥ u)) q ?_ (mt (z u) d)
  rw [mul_neg, ← mul_assoc, a, neg_mul, neg_mul, mul_assoc, mul_assoc, parabolic_lie_automorphism_affine c, mulVec_mulVec, intertwiner_mul_self c, one_mulVec]

namespace SubmoduleLimitModel
variable (R : SubmoduleLimitModel L J E ι) (σ : ℂ ≃+* ℂ)
def exi_101 : complex_coordinate_condition n ℂ →ₗ[ℂ] Matrix ι ι ℂ := Fintype.linearCombination ℂ fun k => (R.ρ (Pi.single k 1)).map σ
theorem residue_entry_eq_scaled_transpose (x) : R.exi_101 σ x = (R.ρ (σ.symm ∘ x)).map σ := by
  simp only [map_binary_specialization R.ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply]; rfl
theorem representation_lie_bracket (x y) : R.exi_101 σ (ad L ℂ x *ᵥ y) = R.exi_101 σ x * R.exi_101 σ y - R.exi_101 σ y * R.exi_101 σ x := by
  simp only [residue_entry_eq_scaled_transpose, map_ad_mul_vec, R.lie, Matrix.map_sub _ (map_sub σ), Matrix.map_mul]
theorem zero_of_all_embeddings_zero (K : NormalLevelSubgroup E) (z : ∀ t, R.exi_101 (K.s t) x = 0) : x = 0 := R.inj x fun σ => Matrix.ext fun p q => by
  obtain ⟨t, a⟩ := K.local_orbit_comparison σ.symm
  have : R.exi_101 σ.symm = R.exi_101 (K.s t) := by
    rw [exi_101, exi_101]; congr; ext k p q; exact a _ (R.exists_uniform_residue_bound k p q)
  exact σ.symm.map_eq_zero_iff.1 (congrFun₂ ((R.residue_entry_eq_scaled_transpose σ.symm x).symm.trans ((LinearMap.congr_fun this x).trans (z t))) p q)
theorem is_term_fintype_sum (x p q) : R.h p * R.ρ (star x) p q = -star (R.ρ x q p) * R.h q := by
  have := congrFun₂ (R.ad_kernel_stable x) p q
  rw [Matrix.add_apply, mul_diagonal, diagonal_mul, conjTranspose_apply, Matrix.zero_apply] at this
  linear_combination this
theorem embedded_matrix_entry_relation (cm : complex_matrix_function_condition E) (u : complex_coordinate_condition n ℝ) (p q) : σ (R.h p) * R.exi_101 σ (block_mem_lie_algebra_iff u) p q = -star (R.exi_101 σ (block_mem_lie_algebra_iff u) q p) * σ (R.h q) := by
  have a := fun k => congrArg σ (R.is_term_fintype_sum (Pi.single k 1) p q)
  simp only [Pi.star_single, star_one, map_mul, map_neg, (cm.2.2 σ _ (R.exists_uniform_residue_bound _ _ _)).2] at a
  simp only [exi_101, Fintype.linearCombination_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, star_sum, star_mul',
    Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul, show ∀ k, star (block_mem_lie_algebra_iff u k) = block_mem_lie_algebra_iff u k from congrFun (star_complexification_real u)]
  exact Finset.sum_congr rfl fun k _ => by linear_combination block_mem_lie_algebra_iff u k * a k
variable {σ} in
theorem exists_bounded_annihilating_polynomials {d : ι → ℂ} (a : (2 : ℂ) • (R.ρ (σ.symm ∘ block_mem_lie_algebra_iff J)).map σ = diagonal d) : R.exi_101 σ (block_mem_lie_algebra_iff J) = diagonal (fun p => d p / 2) ∧
    R.ρ (σ.symm ∘ block_mem_lie_algebra_iff J) = diagonal fun p => σ.symm (d p / 2) := by
  have : (R.ρ (σ.symm ∘ block_mem_lie_algebra_iff J)).map σ = diagonal fun p => d p / 2 := by
    rw [← inv_smul_smul₀ (two_ne_zero' ℂ) (Matrix.map _ _), a, ← diagonal_smul]
    exact congrArg _ (funext fun p => (div_eq_inv_mul _ _).symm)
  exact ⟨(R.residue_entry_eq_scaled_transpose σ _).trans this, by
    rw [← diagonal_map (map_zero σ.symm), ← this]; exact Matrix.ext fun p q => (σ.symm_apply_apply _).symm⟩
theorem lie_residual_commutes (p) : R.h p ≠ 0 := fun z => by
  obtain ⟨_, _, _, -, a, -⟩ := R.con_105 (RingEquiv.refl ℂ)
  simpa [z] using (a p).2
include R in
theorem field_range_le_of_ratios_generate (cm : complex_matrix_function_condition E) (z : ∀ x, ad L ℝ x = 0 → x = 0) : J ∈ homogeneous_system_of_integral_extension L := by
  have := cm.1
  obtain ⟨K⟩ := nonempty_normal_level_subgroup E
  choose a η ε _ b c using fun t => R.con_105 (K.s t)
  obtain ⟨T, hT⟩ : ∃ T : Fin K.d → complex_coordinate_condition n ℝ →ₗ[ℝ] Matrix ι ι ℂ, ∀ t u, T t u = R.exi_101 (K.s t) (block_mem_lie_algebra_iff u) :=
    ⟨fun t => (R.exi_101 (K.s t)).restrictScalars ℝ ∘ₗ ofRealAm.toLinearMap.compLeft _, fun _ _ => rfl⟩
  have l : ∀ t u v, T t (ad L ℝ u *ᵥ v) = T t u * T t v - T t v * T t u := fun t u v => by
    rw [hT, hT, hT, complexify_mul_vec_1, ← ad_complexification, representation_lie_bracket]
  have j : ∀ t u p q, T t (ad L ℝ J *ᵥ u) p q = I * (ε t p - ε t q) / 2 * T t u p q := fun t u p q => by
    rw [l, hT t J, (R.exists_bounded_annihilating_polynomials (c t)).1, Matrix.sub_apply, diagonal_mul, mul_diagonal]; ring
  have i : ∀ u, (∀ t, T t u = 0) → u = 0 := fun u k => funext fun l =>
    ofReal_eq_zero.1 (congrFun (R.zero_of_all_embeddings_zero K fun t => (hT t u).symm.trans (k t)) l)
  have s : ∀ t p, (ε t p : ℂ) ^ 2 = 1 := fun t p => by rcases (b t p).1 with q | q <;> simp [q]
  refine adjoint_positivity_criterion (ext_iff_mulVec.2 fun u => sub_eq_zero.1 (i _ fun t => Matrix.ext fun p q => ?_))
    (∑ t, ((LinearMap.mul ℝ _).compl₁₂ (T t) (T t)).compr₂ (reLm ∘ₗ traceLinearMap ι ℝ ℂ)) ?_ ?_ (fun u d => ?_) z
  · simp only [pow_three, ← mulVec_mulVec, neg_mulVec, sub_neg_eq_add, map_add, Matrix.add_apply, j, Matrix.zero_apply]
    linear_combination T t u p q * I * ((ε t p - ε t q : ℂ) ^ 3 * I_mul_I - (ε t p - 3 * ε t q : ℂ) * s t p +
      (ε t q - 3 * ε t p : ℂ) * s t q) / 8
  all_goals simp only [LinearMap.sum_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    LinearMap.comp_apply, traceLinearMap_apply, reLm_coe, ← Finset.sum_neg_distrib]
  · exact fun u v => Finset.sum_congr rfl fun t _ => by rw [trace_mul_comm]
  · exact fun w u v => Finset.sum_congr rfl fun t _ => by
      rw [l, l, ← neg_re, sub_mul, mul_sub, trace_sub, trace_sub, neg_sub, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc]
  have k := fun t => neg_trace_pos_of_weighted_adjoint (X := T t u) (Y := T t (affine_map_intertwines L J *ᵥ u)) (fun p => (b t p).2) fun p q => by
    have w := R.embedded_matrix_entry_relation (K.s t) cm u p q
    have v : ∀ p, ((K.s t (R.h p)).re : ℂ) = K.s t (R.h p) := fun p =>
      conj_eq_iff_re.1 ((cm.2.2 _ _ (R.hm p).1).2.symm.trans (congrArg _ (R.hm p).2))
    simp only [affine_map_intertwines, two_smul, pow_two, add_mulVec, one_mulVec, ← mulVec_mulVec, map_add, Matrix.add_apply, j, ofReal_mul, v]
    rw [← hT] at w
    linear_combination η t * ε t q * w + η t * K.s t (R.h p) * T t u p q * (ε t p * (ε t p - ε t q : ℂ) ^ 2 * I_mul_I -
      (ε t p - 2 * ε t q : ℂ) * s t p - ε t p * s t q) / 2
  obtain ⟨t, m⟩ := not_forall.1 (mt (i u) d)
  exact Finset.sum_pos' (fun t _ => (k t).1) ⟨t, Finset.mem_univ t, (k t).2 m⟩

def power_series_evaluation_condition : Submodule ℂ (complex_coordinate_condition n ℂ) where
  carrier := {x | ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ E, star a = a → σ a = a) ∨ R.ρ (σ ∘ x) = 0}
  add_mem' {x y} a b σ := (a σ).elim .inl fun u => (b σ).imp_right fun v => by
    rw [show σ ∘ (x + y) = σ ∘ x + σ ∘ y from funext fun _ => map_add σ _ _, map_add, u, v, add_zero]
  zero_mem' σ := .inr (by rw [dependent_of_analytic_membership, map_zero])
  smul_mem' c x a σ := (a σ).imp_right fun u => by rw [comp_smul_1, map_smul, u, smul_zero]
variable {R}
theorem ad_mul_vec_mem_evaluation (a : x ∈ R.power_series_evaluation_condition) (y) : ad L ℂ y *ᵥ x ∈ R.power_series_evaluation_condition := fun σ => (a σ).imp_right fun u => by
  rw [map_ad_mul_vec, R.lie, u, mul_zero, zero_mul, sub_zero]
theorem star_mem_evaluation_ring (a : x ∈ R.power_series_evaluation_condition) : star x ∈ R.power_series_evaluation_condition := fun σ => (a (starRingAut.trans σ)).imp_left fun u b m s =>
  (congrArg σ s).symm.trans (u b m s)
theorem injective_on_series_domain (cm : complex_matrix_function_condition E) (a : x ∈ R.power_series_evaluation_condition) (b : y ∈ R.power_series_evaluation_condition) (e : R.ρ x = R.ρ y) : x = y := by
  have k : ∀ (σ : ℂ ≃+* ℂ) w, (∀ a ∈ E, σ a = a) → R.ρ w = 0 → R.ρ (σ ∘ w) = 0 := fun σ w f z => by
    rw [← Matrix.map_zero σ (map_zero σ), ← z, map_binary_specialization, galois_action_sum_smul]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (Matrix.ext fun p q => (f _ (R.exists_uniform_residue_bound k p q)).symm)
  have s := fun a m => (cm.2.2 starRingAut a m).1
  rw [← sub_eq_zero, ← map_sub] at e
  refine sub_eq_zero.1 (R.inj _ fun σ => (sub_mem a b σ).elim (fun f => (eval_zero_or_eventually_ne_zero s f).elim (fun f => k σ _ f e) fun f => ?_) id)
  refine (congrArg R.ρ (funext fun _ => congrArg σ (star_star _).symm)).trans (k (starRingAut.trans σ) (star (x - y))
    (fun a m => (f _ (s a m)).trans (star_star a)) (Matrix.ext fun p q => mul_left_cancel₀ (R.lie_residual_commutes p) ?_))
  rw [R.is_term_fintype_sum, e]; simp
theorem embedding_trichotomy (cm : complex_matrix_function_condition E) (a : x ∈ R.power_series_evaluation_condition) (m : ∀ k, x k ∈ E) : σ ∘ x = x ∨ σ ∘ x = star x ∨ R.ρ (σ ∘ x) = 0 :=
  or_assoc.1 ((a σ).imp_left fun f => (eval_zero_or_eventually_ne_zero (fun a m => (cm.2.2 starRingAut a m).1) f).imp (fun f => funext fun k => f _ (m k))
    fun f => funext fun k => f _ (m k))
end SubmoduleLimitModel
open finite_scale_index.LT.M.SubmoduleLimitModel

theorem bracket_mem_product_eigenspace_1 (a : ∀ k, x k ∈ E) (b : ∀ k, y k ∈ E) (i) : (ad L ℂ x *ᵥ y) i ∈ E :=
  show ∑ k, ad L ℂ x i k * y k ∈ E from sum_mem fun l _ => mul_mem (by
    rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (a k) (intCast_mem E _)) (b l)
theorem cartan_type_a_relations : PairedAnticommutationRelations (CartanMatrix.A r) := ⟨fun i => by simp [CartanMatrix.A], fun i j d => by
  simp only [CartanMatrix.A, of_apply, if_neg d]; split_ifs <;> omega, ⟨1, fun _ => one_pos, by simpa using cartan_matrix_a_pos_def⟩, cartan_closed_nonempty_eq_univ⟩
theorem SubmoduleLimitModel.block_perturbation_estimate (R : SubmoduleLimitModel L J E (Fin (r + 1))) (cm : complex_matrix_function_condition E) (tendsto_inv_pow_at_top_zero : 0 < r)
    (lie_bracket_intertwining : ∀ p q, p ≠ q → ∃ x : complex_coordinate_condition n ℂ, (∀ k, x k ∈ E) ∧ R.ρ x = single p q 1 ∧ x ∈ R.power_series_evaluation_condition)
    (frobenius_semilinear_generation : ∀ W : Submodule ℂ (complex_coordinate_condition n ℂ), (∀ σ : ℂ ≃+* ℂ, ∀ x ∈ R.power_series_evaluation_condition, σ ∘ x ∈ W) → ∀ x, x ∈ W) :
    ∃ P : ComplexVectorPairData L J E (CartanMatrix.A r) ⊤, P.Full_1 ∧ ∀ i, R.ρ (P.e i) = single i.castSucc i.succ 1 ∧ P.e i ∈ R.power_series_evaluation_condition := by
  choose e e1 e2 spe_100 using fun i : Fin r => lie_bracket_intertwining _ _ i.castSucc_lt_succ.ne
  choose f f1 f2 map_ring_bifiltration_exp_mul_exp using fun i : Fin r => lie_bracket_intertwining _ _ i.castSucc_lt_succ.ne'
  choose a η ε _ b c using R.con_105
  have : ∀ σ (i : Fin r), ∃ m : ℤ, (ε σ i.castSucc - ε σ i.succ : ℂ) = 2 * m := fun σ i => by
    rcases (b σ i.castSucc).1 with u | u <;> rcases (b σ i.succ).1 with v | v <;> rw [u, v]
    exacts [⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨0, by norm_num⟩]
  choose μ hμ using this
  have h : ∀ i, R.ρ (ad L ℂ (e i) *ᵥ f i) = _ := fun i => by rw [R.lie, e2, f2, adjacent_matrix_unit_commutator]
  have s : ∀ i, star (e i) = (-R.h i.castSucc / R.h i.succ) • f i := fun i => injective_on_series_domain cm (star_mem_evaluation_ring (spe_100 i)) (R.power_series_evaluation_condition.smul_mem _ (map_ring_bifiltration_exp_mul_exp i))
    (Matrix.ext fun p q => mul_left_cancel₀ (R.lie_residual_commutes p) (by
      rw [R.is_term_fintype_sum, map_smul, e2, f2, Matrix.smul_apply, single_apply, single_apply, if_congr and_comm rfl rfl]
      split_ifs with d
      · rw [← d.1, ← d.2, smul_eq_mul, mul_one, mul_div_cancel₀ _ (R.lie_residual_commutes _), star_one, neg_one_mul]
      · simp))
  have z : ∀ {w y}, R.ρ w = 0 → y ∈ R.power_series_evaluation_condition → ad L ℂ w *ᵥ y = 0 := fun u v =>
    injective_on_series_domain cm (ad_mul_vec_mem_evaluation v _) (zero_mem _) (by rw [R.lie, u, mul_zero, zero_mul, sub_zero, map_zero])
  refine ⟨⟨e, f, _, μ, ⟨cartan_type_a_relations, tendsto_inv_pow_at_top_zero⟩, fun i => ⟨fun q => ?_, fun k => ⟨e1 i k, f1 i k⟩, s i⟩, fun i j => ⟨injective_on_series_domain cm (ad_mul_vec_mem_evaluation (spe_100 i) _)
    (zsmul_mem (spe_100 i) _) ?_, fun d => injective_on_series_domain cm (ad_mul_vec_mem_evaluation (map_ring_bifiltration_exp_mul_exp j) _) (zero_mem _) ?_⟩, fun σ i => ?_, fun σ i j =>
    injective_on_series_domain cm (ad_mul_vec_mem_evaluation (ad_mul_vec_mem_evaluation (map_ring_bifiltration_exp_mul_exp j) _) _) (zero_mem _) ?_, ⟨⟨fun _ _ _ _ => mem_rat_span_iff_forall_linear.2 fun _ => trivial, fun _ _ =>
    mem_rat_span_iff_forall_linear.2 fun _ => trivial⟩, fun W ⟨w, w'⟩ x _ => frobenius_semilinear_generation W (fun σ x m => ?_) x⟩, fun W w w' σ i j => ?_⟩, fun σ =>
    or_iff_not_imp_left.2 fun q i j => ⟨z ((spe_100 i σ).resolve_left q) (spe_100 j), z ((spe_100 i σ).resolve_left q) (map_ring_bifiltration_exp_mul_exp j)⟩,
    fun i => ⟨e2 i, spe_100 i⟩⟩
  · simpa [q] using congrFun₂ (e2 i) i.castSucc i.succ
  · rw [exists_integral_commutator_expansion, exists_integral_commutator_expansion, R.lie, h, map_zsmul, e2, diagonal_commutator_single, ← Int.cast_sub, simple_root_difference_eq_cartan, Int.cast_smul_eq_zsmul]
  · rw [exists_integral_commutator_expansion, R.lie, e2, f2, single_mul_single_of_ne _ _ _ _ ((Fin.succ_injective _).ne d),
      single_mul_single_of_ne _ _ _ _ ((Fin.castSucc_injective _).ne d.symm), sub_zero, map_zero]
  · have := injective_on_series_domain cm (ad_mul_vec_mem_evaluation (spe_100 i) (σ.symm ∘ block_mem_lie_algebra_iff J)) (R.power_series_evaluation_condition.smul_mem (σ.symm (I * μ σ i)) (spe_100 i)) (by
      rw [R.lie, (R.exists_bounded_annihilating_polynomials (c σ)).2, map_smul, e2, diagonal_commutator_single, ← map_sub]
      congr 2; linear_combination I / 2 * hμ σ i)
    simpa only [map_ad_mul_vec, comp_symm_comp, comp_smul_1, RingEquiv.apply_symm_apply, exists_integral_commutator_expansion] using congrArg (σ ∘ ·) this
  · rw [exists_integral_commutator_expansion, exists_integral_commutator_expansion, exists_integral_commutator_expansion, R.lie, h, map_zero]
    ext p q
    rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, mul_comm, ← sub_mul, Matrix.zero_apply]
    refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun d => ?_)
    replace d : p ≠ q := fun u => d (by rw [u, sub_self])
    rcases embedding_trichotomy σ cm (ad_mul_vec_mem_evaluation (map_ring_bifiltration_exp_mul_exp i) (e i)) (bracket_mem_product_eigenspace_1 (e1 i) (f1 i)) with u | u | u
    · rw [u, h, diagonal_apply_ne _ d]
    · exact mul_left_cancel₀ (R.lie_residual_commutes p) (by rw [u, R.is_term_fintype_sum, h, diagonal_apply_ne _ d.symm, star_zero, neg_zero, zero_mul, mul_zero])
    · rw [u, Matrix.zero_apply]
  · let V : Submodule ℂ (complex_coordinate_condition n ℂ) := ⟨⟨⟨{x | σ ∘ x ∈ W}, fun u v => (congrArg (· ∈ W) (funext fun _ => map_add σ _ _)).mpr
      (add_mem u v)⟩, (congrArg (· ∈ W) (dependent_of_analytic_membership σ)).mpr (zero_mem W)⟩, fun c x u => (congrArg (· ∈ W) (comp_smul_1 σ x c)).mpr (W.smul_mem _ u)⟩
    obtain ⟨y, u, v⟩ := trace_zero_mem_of_generators ((V ⊓ R.power_series_evaluation_condition).map R.ρ) (by
      rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
      exact ⟨_, ⟨(congrArg (· ∈ W) (map_ad_mul_vec σ x y)).mpr (w _ u.1 _ v.1), ad_mul_vec_mem_evaluation v.2 x⟩, R.lie x y⟩) (fun i => ⟨⟨_, ⟨w' σ i, spe_100 i⟩, e2 i⟩,
      _, ⟨(V.smul_mem_iff (div_ne_zero (neg_ne_zero.2 (R.lie_residual_commutes _)) (R.lie_residual_commutes _))).1 ((congrArg (· ∈ V) (s i)).mp
        (w' (starRingAut.trans σ) i)), map_ring_bifiltration_exp_mul_exp i⟩, f2 i⟩) (R.tr x)
    exact injective_on_series_domain cm u.2 m v ▸ u.1
  · rcases embedding_trichotomy σ cm (spe_100 i) (e1 i) with u | u | u
    exacts [u.symm ▸ w _ (w' i).1 _ (w' j).1, (u.trans (s i)).symm ▸ w _ (W.smul_mem _ (w' i).2) _ (w' j).1,
      (congrArg (· ∈ W) (z u (spe_100 j))).mpr (zero_mem W)]

theorem SubmoduleLimitModel.nonempty_limit_model_reindex (R : SubmoduleLimitModel L J E ι) {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Nonempty κ]
    (o : τ ≃ ι × κ) : Nonempty (SubmoduleLimitModel L J E τ) := by
  obtain ⟨Φ, a, b, c⟩ := weighted_product_bound_2 (E := E) o
  refine ⟨⟨Φ.toLinearMap ∘ₗ R.ρ, fun j => R.h (o j).1, fun x y => (congrArg Φ (R.lie x y)).trans (by
    rw [map_sub, map_mul, map_mul]; rfl), fun x => (c _).1 (R.tr x), fun k => (c _).2.2.2 (R.exists_uniform_residue_bound k), fun p => R.hm _, fun x => ?_,
    fun x z => R.inj x fun σ => a _ (z σ), fun σ => ?_⟩⟩
  · have := congrArg Φ (R.ad_kernel_stable x)
    rwa [map_add, map_mul, map_mul, map_zero, b, (c _).2.1] at this
  · obtain ⟨a, η, ε, u, v, w⟩ := R.con_105 σ
    have := congrArg Φ w
    rw [map_smul, b, (c _).2.2.1] at this
    exact ⟨a, η, fun j => ε (o j).1, u, fun j => v _, this⟩

theorem SubmoduleLimitModel.exists_injective_matrix_extension {D : IsHypersurfacePresentation} (R : SubmoduleLimitModel D.L D.y₀ E (Fin (r + 1))) (cm : complex_matrix_function_condition E) (tendsto_inv_pow_at_top_zero : 0 < r) (z : D.y₀ ≠ 0) :
    ∃ (D' : IsHypersurfacePresentation) (α : Matrix (Fin D'.n) (Fin D.n) ℚ), AffineLieMorphism D D' α 0 ∧ D'.y₀ = exists_positive_trace_ratio α *ᵥ D.y₀ ∧ Function.Injective α.mulVec ∧
      ∃ P : ComplexVectorPairData D'.L D'.y₀ E (CartanMatrix.A r) ⊤, (P.Full_1 ∧ ∃ σ, P.μ σ ≠ 0) ∧ ∃ R' : SubmoduleLimitModel D'.L D'.y₀ E (Fin (r + 1)),
        R'.h = R.h ∧ (∀ x, R'.ρ (minpoly_eq_of_monic_irreducible ℂ α *ᵥ x) = R.ρ x) ∧ (∀ N ∈ M.exists_injective_matrix_extension E R.h, ∃ x, R'.ρ (exists_homogeneous_polynomial_over_algebra ℂ x) = N) ∧
          ∀ i, R'.ρ (P.e i) = single i.castSucc i.succ 1 ∧ P.e i ∈ R'.power_series_evaluation_condition := by
  have := cm.1
  obtain ⟨K⟩ := nonempty_normal_level_subgroup E
  obtain ⟨n, L, e, he⟩ := exists_kernel_vector_or_bounded_multiplier (M.exists_injective_matrix_extension E R.h)
  have v1 : ∀ {n} (k : Fin n), exists_homogeneous_polynomial_over_algebra ℂ (Pi.single k 1) = Pi.single k 1 := fun k => funext fun j => by
    simp [exists_homogeneous_polynomial_over_algebra, Pi.single_apply, apply_ite]
  let g : complex_coordinate_condition D.n ℚ →ₗ[ℚ] M.exists_injective_matrix_extension E R.h := (R.ρ.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℂ).compLeft _).codRestrict
    (M.exists_injective_matrix_extension E R.h).toSubmodule fun x => show R.ρ (exists_homogeneous_polynomial_over_algebra ℂ x) ∈ M.exists_injective_matrix_extension E R.h from ⟨fun p q => by
      rw [galois_action_sum_smul, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem E _) (R.exists_uniform_residue_bound k p q), R.tr _,
      (congrArg (fun w => _ + _ * R.ρ w) (funext fun k => (star_ratCast (x k)).symm)).trans (R.ad_kernel_stable (exists_homogeneous_polynomial_over_algebra ℂ x))⟩
  have g1 : ∀ x, (g x).1 = R.ρ (exists_homogeneous_polynomial_over_algebra ℂ x) := fun _ => rfl
  obtain ⟨α, a⟩ : ∃ α : Matrix (Fin n) (Fin D.n) ℚ, ∀ x, α *ᵥ x = e (g x) :=
    ⟨LinearMap.toMatrix' (e.toLinearMap ∘ₗ g), LinearMap.toMatrix'_mulVec _⟩
  have lie_hom_of_commutator : rectangular_matrix_condition D.L L α := fun x => ext_iff_mulVec.2 fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, a, a, a, ← he]
    refine congrArg e (Subtype.ext ?_)
    rw [LieSubalgebra.coe_bracket, g1, g1, g1, ← rat_matrix_mul_vec_scalar_extension, ← ad_base_change_1, R.lie, Ring.lie_def]
  have k : ∀ x, projective_family_weight_2 e (minpoly_eq_of_monic_irreducible ℂ α *ᵥ x) = R.ρ x := fun x => by
    rw [galois_action_sum_smul R.ρ]
    refine (galois_action_sum_smul (projective_family_weight_2 e ∘ₗ (minpoly_eq_of_monic_irreducible ℂ α).mulVecLin) x).trans (Finset.sum_congr rfl fun k _ => congrArg _ ?_)
    rw [← v1, LinearMap.comp_apply, mulVecLin_apply, rat_matrix_mul_vec_scalar_extension, a]
    exact (projective_weight_rat_cast e _).trans (congrArg _ (e.symm_apply_apply _))
  have j : block_mem_lie_algebra_iff (exists_positive_trace_ratio α *ᵥ D.y₀) = minpoly_eq_of_monic_irreducible ℂ α *ᵥ block_mem_lie_algebra_iff D.y₀ := (complexify_mul_vec_1 _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => ofReal_ratCast _))
  let R' : SubmoduleLimitModel L (exists_positive_trace_ratio α *ᵥ D.y₀) E (Fin (r + 1)) := ⟨projective_family_weight_2 e, R.h, ad_sum_eq_commutator _ fun i j => by
      have := projective_weight_rat_cast e (e ⁅e.symm (Pi.single i 1), e.symm (Pi.single j 1)⁆)
      rw [e.symm_apply_apply, he, e.apply_symm_apply, e.apply_symm_apply] at this
      exact this.symm.trans ((Fintype.linearCombination_apply _ _ _).trans (Finset.sum_congr rfl fun k _ => by
        rw [Function.comp, ad_single_mul_vec_single_apply, Rat.cast_intCast])),
    fun x => (weighted_adjoint_identity e x).1, fun l p q => by
      rw [projective_family_weight_2, Fintype.linearCombination_apply_single, one_smul]; exact (e.symm _).2.1 p q, R.hm, fun x => (weighted_adjoint_identity e x).2,
    eq_zero_of_galois_weight_zero e K, fun σ => by rw [j, exists_combined_theta_data, k]; exact R.con_105 σ⟩
  have s := fun M => exists_coordinates_of_trace_zero e K cm.2.1 (fun a m => (cm.2.2 starRingAut a m).1) R.hm R.lie_residual_commutes (M := M)
  have lie_bracket_intertwining : ∀ p q, p ≠ q → ∃ x : complex_coordinate_condition n ℂ, (∀ k, x k ∈ E) ∧ R'.ρ x = single p q 1 ∧ x ∈ R'.power_series_evaluation_condition := fun p q d =>
    (s _ (fun a b => by rw [single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (trace_single_eq_of_ne _ _ _ d)).imp
      fun x h => ⟨h.1, h.2.1, h.2.2.1⟩
  have pt := R'.field_range_le_of_ratios_generate cm fun x u => funext fun l => ofReal_eq_zero.1 (congrFun (R'.inj (block_mem_lie_algebra_iff x) fun σ => scalar_of_preserves_annihilator (R'.tr _) fun p q d => by
    obtain ⟨w, -, b, -⟩ := lie_bracket_intertwining p q d
    rw [← b, ← R'.lie, ← comp_symm_comp σ w, ← map_ad_mul_vec, ad_complexification, u, Matrix.map_zero _ ofReal_zero, zero_mulVec, dependent_of_analytic_membership, map_zero]) l)
  obtain ⟨P, hP⟩ := R'.block_perturbation_estimate cm tendsto_inv_pow_at_top_zero lie_bracket_intertwining fun W w x => by
    rw [pi_eq_sum_univ' x]
    refine sum_mem fun l _ => W.smul_mem _ ((W.smul_mem_iff (two_ne_zero' ℂ)).1 ?_)
    obtain ⟨y, -, -, b, c⟩ := s _ (e.symm (Pi.single l 1)).2.1 (e.symm (Pi.single l 1)).2.2.1
    have := c (e.symm _).2
    rw [Subtype.coe_eta, e.apply_symm_apply] at this
    exact (congrArg (· ∈ W) (this.trans (congrArg _ (v1 l)))).mp (sum_mem fun t _ => w _ _ b)
  have i : Function.Injective α.mulVec := (injective_iff_map_eq_zero α.mulVecLin).2 fun x u =>
    R.eq_zero_of_representation_eq_zero_1 ((g1 x).symm.trans (congrArg _ (e.map_eq_zero_iff.1 ((a x).symm.trans u))))
  refine ⟨⟨n, L, _, pt⟩, α, affine_lie_morphism_of_linear_action lie_norm_bound lie_hom_of_commutator i (mem_connectedComponentIn D.mem) pt (mem_connectedComponentIn pt), rfl, i, P,
    ⟨hP.1, exists_nonzero_weight_of_nonzero_ideal P pt fun u => z (funext fun l => ofReal_eq_zero.1 (congrFun (R.inj (block_mem_lie_algebra_iff D.y₀) fun σ => ?_) l))⟩, R', rfl, k,
    fun M m => ⟨e ⟨M, m⟩, (projective_weight_rat_cast e _).trans (congrArg _ (e.symm_apply_apply _))⟩, hP.2⟩
  rw [← k, ← exists_combined_theta_data, ← j, u, show block_mem_lie_algebra_iff (0 : complex_coordinate_condition n ℝ) = 0 from funext fun _ => ofReal_zero, dependent_of_analytic_membership, map_zero]

def matrix_submodule_condition_19 : Prop := ∀ (D : IsHypersurfacePresentation) E r A (P : ComplexVectorPairData D.L D.y₀ E (r := r) A ⊤), complex_matrix_function_condition E → D.y₀ ≠ 0 → Ab A (Set.range P.μ) →
  ∃ (D' : IsHypersurfacePresentation) (α : Matrix (Fin D'.n) (Fin D.n) ℚ), AffineLieMorphism D D' α 0 ∧ D'.y₀ = exists_positive_trace_ratio α *ᵥ D.y₀ ∧ Function.Injective α.mulVec ∧
    ∃ r', 2 ≤ r' ∧ ∃ P' : ComplexVectorPairData D'.L D'.y₀ E (CartanMatrix.A r') ⊤, P'.Full_1 ∧ ∃ σ, P'.μ σ ≠ 0
theorem exists_small_nonzero_ideal_element_1 : matrix_submodule_condition_19 := fun D E _ _ P cm z norm_bound_operator_action => by
  obtain ⟨s, a, ⟨R⟩⟩ := rep P D.mem cm norm_bound_operator_action
  have := a.card_pos
  obtain ⟨R⟩ := R.nonempty_limit_model_reindex (Fintype.equivFinOfCardEq (α := s × Fin 3) (n := s.card * 3 - 1 + 1) (by simp; omega)).symm
  obtain ⟨D', α, b, c, d, P', e, -⟩ := R.exists_injective_matrix_extension cm (by omega) z
  exact ⟨D', α, b, c, d, _, by omega, P', e⟩
theorem hypersurface_size_bound : hypersurface_size_condition_2 := fun D E r A P cm _ z norm_bound_operator_action => by
  obtain ⟨D', α, a, -, -, r', b, P', c, d⟩ := exists_small_nonzero_ideal_element_1 D E r A P cm z norm_bound_operator_action
  exact ⟨D', α, 0, a, ⟨⟨1, fun _ => r', fun _ => _, fun _ => ⊤, fun _ => P', cm, ⟨iSup_const, fun i j d =>
    (d (Subsingleton.elim i j)).elim⟩, fun _ => ⟨c, cartan_matrix_a_pos_def.1, b, d⟩⟩⟩⟩
end finite_scale_index.LT.M
