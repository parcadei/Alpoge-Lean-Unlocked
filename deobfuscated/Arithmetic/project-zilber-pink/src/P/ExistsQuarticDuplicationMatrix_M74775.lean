import P.GradedFractionGenerators_M58596
import P.FgAdjoinAndIsTranscendenceBasis_M94744
import P.HomogeneousIdealVanishesSmul_M49144
import P.FgAdjoinAndIsTranscendenceBasis_M53587

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.ContinuousAnalyticMaps_1
open Matrix Complex MvPolynomial Filter Topology
open SiegelGeometry (HomogeneousEliminationData)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
section
variable {A ι n : Type} [Fintype n] [DecidableEq n] {X : Set A}

def padic_matrix_polynomial_condition (X : Set A) (F : ι → A → ℂ) (P : MvPolynomial ι ℂ) : Prop := ∀ x ∈ X, ∀ s : ℂ, eval (fun o => s * F o x) P = 0

theorem jacobian_power_relation_specialization {F : ι → A → ℂ} {y : A} (hy : y ∈ X) (h : ∀ P, padic_matrix_polynomial_condition X F P → ∀ i, padic_matrix_polynomial_condition X F (pderiv i P)) {P : MvPolynomial ι ℂ}
    (v : padic_matrix_polynomial_condition X F P) : P = 0 := by
  classical
  refine MvPolynomial.ext _ _ fun d => ?_
  change P.coeff d = 0
  induction d using WellFoundedLT.induction generalizing P with
  | ind d ih =>
  rcases eq_or_ne d 0 with rfl | d0
  · have := v y hy 0
    simp only [zero_mul, eval_zero'] at this
    exact this
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 d0
  obtain ⟨e, rfl⟩ : ∃ e, d = e + Finsupp.single i 1 :=
    ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm⟩
  have := ih e (lt_of_le_of_ne le_self_add fun z => by simpa using DFunLike.congr_fun z i) (h P v i)
  rw [coeff_pderiv] at this
  exact (mul_eq_zero.1 this).resolve_right (Nat.cast_add_one_ne_zero _)

theorem eval_mem_weight_filtration {𝓜 : Subalgebra ℂ (A → ℂ)} {F : ι → A → ℂ} (h : ∀ i, F i ∈ 𝓜) (P : MvPolynomial ι ℂ) :
    (fun x => eval (fun o => F o x) P) ∈ 𝓜 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact 𝓜.algebraMap_mem a
  | add p q a b => simp only [map_add]; exact add_mem a b
  | mul_X p i a => simp only [map_mul, eval_X]; exact mul_mem a (h i)

theorem eval_frobenius_scaling (σ : ℂ ≃+* ℂ) (z : ι → ℂ) (P : MvPolynomial ι ℂ) :
    σ (eval z P) = eval (fun o => σ (z o)) (map (σ : ℂ →+* ℂ) P) := by
  induction P using MvPolynomial.induction_on <;> simp [*]

theorem determinant_relation_of_linear_system {R S : n → n → ℂ} {a : n → Option n → ℂ} (h : ∀ i, ∑ o, a i o • o.elim (R i) S = 0) :
    (∏ i, a i none) * (of R).det = (of fun i j => -a i (some j)).det * (of S).det := by
  rw [← det_diagonal, ← det_mul, ← det_mul]
  refine congrArg det (Matrix.ext fun i k => ?_)
  have := congrFun (h i) k
  rw [Fintype.sum_option] at this
  rw [diagonal_mul]
  simp only [Matrix.mul_apply, of_apply, neg_mul, Finset.sum_neg_distrib]
  simpa [eq_neg_iff_add_eq_zero] using this

theorem exists_quartic_duplication_matrix {𝓜 : Subalgebra ℂ (A → ℂ)}
    (ir : ∀ f ∈ 𝓜, ∀ f' ∈ 𝓜, (∀ x ∈ X, f x * f' x = 0) → (∀ x ∈ X, f x = 0) ∨ ∀ x ∈ X, f' x = 0)
    (tendsto_diagonal_of_uniform : (A → ℂ) → A → n → ℂ) (ch : ∀ (F : Option n → A → ℂ) P, (∀ o, F o ∈ 𝓜) → padic_matrix_polynomial_condition X F P → ∀ x ∈ X, ∀ s,
      ∑ o, eval (fun o => s * F o x) (pderiv o P) • tendsto_diagonal_of_uniform (F o) x = 0)
    (σ : ℂ ≃+* ℂ) (R : A → A → Prop) (r1 : ∀ x ∈ X, ∃ x' ∈ X, R x x') (r2 : ∀ x' ∈ X, ∃ x ∈ X, R x x')
    {F F' : ι → A → ℂ} (m : ∀ i, F i ∈ 𝓜 ∧ F' i ∈ 𝓜) (p : ∀ x x', R x x' → HomogeneousEliminationData (fun i => σ (F i x)) fun i => F' i x')
    (rel : ∀ e : Option n → ι, ∃ P ≠ 0, padic_matrix_polynomial_condition X (F ∘ e) P) (W : (n → A → ℂ) → A → ℂ)
    (hW : ∀ f x, W f x = (of fun i => tendsto_diagonal_of_uniform (f i) x).det) (I J : n → ι) (h_mem_952 : W (F ∘ J) ∈ 𝓜) {y : A} (hy : y ∈ X)
    (h0 : W (F ∘ J) y ≠ 0) : ∃ b ∈ 𝓜, (∃ x' ∈ X, b x' ≠ 0) ∧ ∀ x ∈ X, ∀ x' ∈ X, R x x' →
      b x' * (σ (W (F ∘ I) x) * W (F' ∘ J) x' - σ (W (F ∘ J) x) * W (F' ∘ I) x') = 0 := by
  let e : n → Option n → ι := fun i o => o.elim (I i) J
  have tr : ∀ x x', R x x' → ∃ t : ℂ, t ≠ 0 ∧ ∀ s i Q, eval (fun o => s * (F' ∘ e i) o x') (map (σ : ℂ →+* ℂ) Q) =
      σ (eval (fun o => σ.symm (s * t) * (F ∘ e i) o x) Q) := fun x x' h => by
    obtain ⟨t, t0, ht⟩ := p x x' h
    refine ⟨t, t0, fun s i Q => ?_⟩
    rw [eval_frobenius_scaling]
    refine congrArg (eval · _) (funext fun o => ?_)
    rw [map_mul, σ.apply_symm_apply, mul_assoc]
    exact congrArg (s * ·) (congrFun ht (e i o))
  have cont_diff_at_smul_fderiv_apply : ∀ s i o, (fun x => s * (F ∘ e i) o x) ∈ 𝓜 ∧ (fun x => s * (F' ∘ e i) o x) ∈ 𝓜 := fun s i o =>
    ⟨𝓜.smul_mem (m _).1 s, 𝓜.smul_mem (m _).2 s⟩
  have ex : ∀ i, ∃ P, padic_matrix_polynomial_condition X (F ∘ e i) P ∧ ∃ s, ∃ x' ∈ X,
      eval (fun o => s * (F' ∘ e i) o x') (map (σ : ℂ →+* ℂ) (pderiv none P)) ≠ 0 := fun i => by
    by_contra H
    obtain ⟨P, P0, v⟩ := rel (e i)
    have z : ∀ P, padic_matrix_polynomial_condition X (F ∘ e i) P → padic_matrix_polynomial_condition X (F ∘ e i) (pderiv none P) := fun P v x hx s => by
      obtain ⟨x', hx', r⟩ := r1 x hx
      obtain ⟨t, t0, ht⟩ := tr x x' r
      by_contra q
      refine H ⟨P, v, σ s / t, x', hx', ?_⟩
      rwa [ht, div_mul_cancel₀ _ t0, σ.symm_apply_apply, map_ne_zero]
    refine P0 (jacobian_power_relation_specialization hy (fun P v o => ?_) v)
    rcases o with _ | j
    · exact z P v
    refine fun x hx s => (ir _ (eval_mem_weight_filtration (fun o => (cont_diff_at_smul_fderiv_apply s i o).1) _) _ h_mem_952 fun x hx => ?_).resolve_right (fun q => h0 (q y hy)) x hx
    have := ch (F ∘ e i) P (fun o => (m _).1) v x hx s
    rw [Fintype.sum_option, z P v x hx s, zero_smul, zero_add] at this
    rw [hW, mul_eq_zero, or_iff_not_imp_right]
    exact fun q => congrFun (eq_zero_of_vecMul_eq_zero q (v := fun j => eval (fun o => s * (F ∘ e i) o x) (pderiv (some j) P))
      ((vecMul_eq_sum _ _).trans this)) j
  choose P v s ne using ex
  have v' : ∀ i, padic_matrix_polynomial_condition X (F' ∘ e i) (map (σ : ℂ →+* ℂ) (P i)) := fun i x' hx' s => by
    obtain ⟨x, hx, r⟩ := r2 x' hx'
    obtain ⟨t, -, ht⟩ := tr x x' r
    rw [ht, v i x hx, map_zero]
  let b : n → A → ℂ := fun i x' => eval (fun o => s i * (F' ∘ e i) o x') (map (σ : ℂ →+* ℂ) (pderiv none (P i)))
  have combine_algebra_blocks : ∀ i, b i ∈ 𝓜 := fun i => eval_mem_weight_filtration (fun o => (cont_diff_at_smul_fderiv_apply _ i o).2) _
  refine ⟨∏ i, b i, prod_mem fun i _ => combine_algebra_blocks i, (Finset.prod_induction b (fun f => f ∈ 𝓜 ∧ ∃ x ∈ X, f x ≠ 0)
    (fun f g ⟨a, x, hx, a'⟩ ⟨c, z, hz, c'⟩ => ⟨mul_mem a c, by_contra fun q => (ir f a g c fun w hw => by_contra fun k =>
      q ⟨w, hw, k⟩).elim (fun k => a' (k x hx)) fun k => c' (k z hz)⟩) ⟨one_mem _, y, hy, one_ne_zero⟩
        fun i _ => ⟨combine_algebra_blocks i, ne i⟩).2, fun x hx x' hx' r => ?_⟩
  obtain ⟨t, -, ht⟩ := tr x x' r
  let a : n → Option n → ℂ := fun i o => eval (fun o => σ.symm (s i * t) * (F ∘ e i) o x) (pderiv o (P i))
  have d1 := determinant_relation_of_linear_system (R := fun i => tendsto_diagonal_of_uniform ((F ∘ I) i) x) (S := fun i => tendsto_diagonal_of_uniform ((F ∘ J) i) x) (a := a) fun i =>
    (Finset.sum_congr rfl fun o _ => by cases o <;> rfl).trans (ch (F ∘ e i) _ (fun o => (m _).1) (v i) x hx _)
  have d2 := determinant_relation_of_linear_system (R := fun i => tendsto_diagonal_of_uniform ((F' ∘ I) i) x') (S := fun i => tendsto_diagonal_of_uniform ((F' ∘ J) i) x') (a := fun i o => σ (a i o)) fun i =>
    (Finset.sum_congr rfl fun o _ => by rw [pderiv_map, ht]; cases o <;> rfl).trans 
      (ch (F' ∘ e i) _ (fun o => (m _).2) (v' i) x' hx' (s i))
  have d3 := congrArg σ d1
  have analytic_complexity_bound : σ (of fun i j => -a i (some j)).det = (of fun i j => -σ (a i (some j))).det :=
    ((σ : ℂ →+* ℂ).map_det _).trans (congrArg det (Matrix.ext fun i j => map_neg σ _))
  rw [map_mul, map_mul, map_prod, analytic_complexity_bound, ← hW, ← hW] at d3
  rw [← hW, ← hW] at d2
  rw [Finset.prod_apply, Finset.prod_congr rfl fun i _ => show b i x' = σ (a i none) from ht _ _ _]
  linear_combination W (F' ∘ J) x' * d3 - σ (W (F ∘ J) x) * d2
end

variable {D : IsHypersurfacePresentation}
def tendsto_diagonal_of_uniform (c : HomogeneousConePresentation D) (f : complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) : Fin (c.N + 1) → ℂ :=
  Fin.cons (f y) fun p => fderiv ℂ (fun v => f (c.pt v)) (c.cd y) (Pi.single p 1)

theorem value_direct_sum_ge_log_card (c : HomogeneousConePresentation D) {ι : Type} [Fintype ι] {F : ι → complex_coordinate_condition D.n ℝ → ℂ} {P : MvPolynomial ι ℂ}
    (a : ∀ o, AnalyticOnNhd ℂ (fun v => F o (c.pt v)) c.Ω) (v : padic_matrix_polynomial_condition D.X F P) {x : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X) (s : ℂ) :
    ∑ o, eval (fun o => s * F o x) (pderiv o P) • tendsto_diagonal_of_uniform c (F o) x = 0 := by
  obtain ⟨m1, dot_product_singleton_words, -⟩ := c.bij.2 x hx
  funext q
  rw [Finset.sum_apply]
  refine Fin.cases ?_ (fun q => ?_) q
  · have := ((SiegelGeometry.ValuedEmbeddingAgreement.has_strict_fderiv_at_eval P _).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.2 fun o => hasDerivAt_mul_const (x := s) (F o x))).unique
        ((hasDerivAt_const s 0).congr_of_eventuallyEq (.of_forall (v x hx)))
    exact (SiegelGeometry.ValuedEmbeddingAgreement.directional_derivative_eq_sum_2 _ _ _).symm.trans this
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (f := fun s => ∑ o, eval (fun o => s * F o x) (pderiv o P) *
    fderiv ℂ (fun v => F o (c.pt v)) (c.cd x) (Pi.single q 1)) (g := fun _ => 0) (continuous_finset_sum _ fun o _ =>
      ((MvPolynomial.continuous_eval _).comp (by fun_prop)).mul continuous_const) continuous_const fun s s0 => ?_) s
  have := ((SiegelGeometry.ValuedEmbeddingAgreement.has_strict_fderiv_at_eval P _).hasFDerivAt.comp (c.cd x)
    (hasFDerivAt_pi.2 fun o => (a o _ m1).differentiableAt.hasFDerivAt.const_mul s)).unique
      ((hasFDerivAt_const 0 _).congr_of_eventuallyEq ((c.op.1.eventually_mem m1).mono fun w h => v _ (c.bij.1 w h).1 s))
  have := (SiegelGeometry.ValuedEmbeddingAgreement.directional_derivative_eq_sum_2 _ _ _).symm.trans (DFunLike.congr_fun this (Pi.single q 1))
  rw [dot_product_singleton_words] at this
  refine mul_left_cancel₀ (show s ≠ 0 from s0) ?_
  rw [Finset.mul_sum, mul_zero]
  exact (Finset.sum_congr rfl fun o _ => mul_left_comm _ _ _).trans this

theorem rel (sl : analytic_on_complex_ball.analytic_matrix_hypothesis) (h : F.differentiability_continuity_condition_3) {M w m : ℕ} (m0 : 0 < M) (ad_cube_apply_eq_ad_apply : 3 ∣ M) (hm : D.dyadic_quadratic_valuation_bound ⊤ D.y₀ = m)
    {G : Option (Fin (m + 1)) → complex_coordinate_condition D.n ℝ → ℂ} (g : ∀ o, D.OrthogonalTripotentDecomposition M w (G o)) : ∃ P ≠ 0, padic_matrix_polynomial_condition D.X G P := by
  obtain ⟨C, hC⟩ := h D M ⊤ D.y₀ m0 ad_cube_apply_eq_ad_apply analytic_on_complex_ball.complex_intermediate_field_bound.exists_spanning_field_generators
  obtain ⟨𝓜, h_arg_14705⟩ := (sl D).1
  rw [hm] at hC
  obtain ⟨d, hd⟩ : ∃ d, d = C * (w * (m + 1) + 1) ^ m := ⟨_, rfl⟩
  let t : (Fin (m + 1) → Fin (d + 1)) → Option (Fin (m + 1)) →₀ ℕ := fun α =>
    Finsupp.equivFunOnFinite.symm fun o => o.elim ((m + 1) * d - ∑ i, (α i : ℕ)) fun i => α i
  have inu_100 : Function.Injective t := fun α β h => funext fun i =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) (some i))
  have residue_approximation_of_discrete_norm : ∀ α, ∑ o, t α o = (m + 1) * d := fun α => (Fintype.sum_option _).trans (Nat.sub_add_cancel
    ((Finset.sum_le_card_nsmul _ _ d fun i _ => Nat.lt_succ_iff.1 (α i).2).trans (by simp)))
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ α (s : ℂ) x, ∏ o, (s * G o x) ^ t α o = s ^ ((m + 1) * d) * ∏ o, G o x ^ t α o := fun α s x => by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, residue_approximation_of_discrete_norm]
  have dep : ¬LinearIndependent ℂ fun α (x : D.analytic_sequence_of_auxiliary_hypotheses ⊤ D.y₀) => (∏ o, G o ^ t α o) x := fun li => by
    have := hC (w * ((m + 1) * d)) _ (fun α => ∏ o, G o ^ t α o) (fun α => ⟨(h_arg_14705 _).1 (prod_mem fun o _ =>
      _root_.pow_mem ((h_arg_14705 _).2 (g o).1) _), fun γ a y b => by
        simp only [Finset.prod_apply, Pi.pow_apply, (g _).2 γ a y b, exists_uniform_valuation_bound_of_is_algebraic, pow_mul]⟩) li
    have a : w * ((m + 1) * d) + 1 ≤ (w * (m + 1) + 1) * (d + 1) := by nlinarith [Nat.zero_le (w * (m + 1))]
    have c := this.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left a m))
    rw [mul_pow, ← mul_assoc, ← hd, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ'] at c
    exact absurd (Nat.le_of_mul_le_mul_right c (by positivity)) (by omega)
  obtain ⟨c, hc, α₀, h0⟩ := Fintype.not_linearIndependent_iff.1 dep
  refine ⟨∑ α, monomial (t α) (c α), fun z => h0 ?_, fun x hx s => ?_⟩
  · have := congrArg (fun P => P.coeff (t α₀)) z
    simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, inu_100.eq_iff] using this
  · have := congrFun hc ⟨x, hx, analytic_on_complex_ball.complex_intermediate_field_bound.mem_derivation_residue_set_top.ge trivial⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finset.prod_apply, Pi.pow_apply] at this
    rw [map_sum, ← mul_zero (s ^ ((m + 1) * d)), ← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), exists_uniform_valuation_bound_of_is_algebraic, mul_left_comm]

theorem analytic_comparison_of_trace (ch : N.analytic_matrix_condition_17) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (sl : analytic_on_complex_ball.analytic_matrix_hypothesis) (differential_system_pairing : F.differentiability_continuity_condition_3) (local_congruence_of_intertwining : holds_after_finite_extension.uniform_valuative_condition) (wo : holds_after_finite_extension.analytic_regularity_3) (m0 : integer_exponent_data) : analytic_condition_on_polynomials := by
  intro D C c σ y y' u M w ι F F' M0 lie_word_functional_list h exists_valuation_comparison_family p
  obtain ⟨hy, hy', -⟩ := C.wf _ _ _ _ h
  suffices key : ∀ I J : Fin (c.N + 1) → ι, exists_auxiliary_polynomial_degree_bound c (F ∘ J) y ≠ 0 →
      σ (exists_auxiliary_polynomial_degree_bound c (F ∘ I) y) * exists_auxiliary_polynomial_degree_bound c (F' ∘ J) y' = σ (exists_auxiliary_polynomial_degree_bound c (F ∘ J) y) * exists_auxiliary_polynomial_degree_bound c (F' ∘ I) y' from fun I J => by
    by_cases a : exists_auxiliary_polynomial_degree_bound c (F ∘ J) y = 0
    · by_cases b : exists_auxiliary_polynomial_degree_bound c (F ∘ I) y = 0
      · rw [a, b, map_zero, zero_mul, zero_mul]
      · exact (key J I b).symm
    · exact key I J a
  intro I J h0
  obtain ⟨𝓜, h_arg_14705⟩ := (sl D).1
  obtain ⟨-, -, -, -, ana_103⟩ := local_congruence_of_intertwining D c
  have ir := (count_le_succ_height_mul_pi D ⊤ _ analytic_on_complex_ball.complex_intermediate_field_bound.exists_spanning_field_generators).2.2.2.2.2.2.2.1
  rw [show D.analytic_sequence_of_auxiliary_hypotheses ⊤ D.y₀ = D.X from Set.ext fun y => and_iff_left (analytic_on_complex_ball.complex_intermediate_field_bound.mem_derivation_residue_set_top.ge trivial)] at ir
  replace ir := fun f a f' b => ir f f' ((h_arg_14705 f).1 a).1 ((h_arg_14705 f').1 b).1
  obtain ⟨A, -, hA⟩ := C.lin M σ y y' u M0 lie_word_functional_list h
  obtain ⟨⟨u', -, h', e⟩, -⟩ := m0 D (graded_matrix_ring C) σ y y' u h
  have r2 : ∀ x' ∈ D.X, ∃ x ∈ D.X, C.conjugate_orbit_condition σ u M x x' := fun x' hx' =>
    let ⟨x, v, a, b⟩ := (graded_matrix_ring C).tot M _ _ _ _ M0 lie_word_functional_list h' x' hx'
    ⟨x, (C.wf _ _ _ _ a).2.1, (e M M0 x x').2 ⟨v, a, b⟩⟩
  have tez_100 : ∀ I, D.OrthogonalTripotentDecomposition M ((c.N + 1) * w + 1) (exists_auxiliary_polynomial_degree_bound c (F ∘ I)) := fun I => wo D c M w _ fun i => (exists_valuation_comparison_family _).1
  have twm_100 : ∀ I, exists_auxiliary_polynomial_degree_bound c (F' ∘ I) ∈ 𝓜 := fun I => (h_arg_14705 _).2 (wo D c M w _ fun i => (exists_valuation_comparison_family _).2).1
  obtain ⟨b, combine_algebra_blocks, ⟨x₀, hx₀, exi_122⟩, hb⟩ := exists_quartic_duplication_matrix ir (tendsto_diagonal_of_uniform c) (fun G P g v x hx s => value_direct_sum_ge_log_card c (fun o => (ana_103 _).1 ((h_arg_14705 _).1 (g o)).1) v hx s)
    σ (C.conjugate_orbit_condition σ u M) (fun x hx => let ⟨x', v, a, b⟩ := (hA x hx).1; ⟨x', (C.wf _ _ _ _ a).2.1, v, a, b⟩) r2
    (fun i => ⟨(h_arg_14705 _).2 (exists_valuation_comparison_family i).1.1, (h_arg_14705 _).2 (exists_valuation_comparison_family i).2.1⟩) p
    (fun e => rel sl differential_system_pairing M0 lie_word_functional_list (analytic_on_complex_ball.complex_intermediate_field_bound.base_dimension_eq_cone_dimension ch count_le_succ_height_mul_pi c) fun o => (exists_valuation_comparison_family _).1) (exists_auxiliary_polynomial_degree_bound c) (fun _ _ => rfl) I J ((h_arg_14705 _).2 (tez_100 J).1) hy h0
  obtain ⟨k, com_109, transform_polynomial_pair⟩ := (C.base M M0 lie_word_functional_list).1.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero com_109.ne'
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays using fun I => (transform_polynomial_pair ((c.N + 1) * w + 1) _).1
    (add_one_mul k ((c.N + 1) * w + 1) ▸ analytic_on_complex_ball.complex_intermediate_field_bound.tripotent_decomposition_mul sl (analytic_on_complex_ball.complex_intermediate_field_bound.orthogonal_decomposition_pow sl (tez_100 J) k) (tez_100 I))
  let E : (Fin (c.N + 1) → ι) → complex_coordinate_condition D.n ℝ → ℂ := fun I x' => eval (fun i => (A *ᵥ C.θ M x') i) (map (σ : ℂ →+* ℂ) (Q I))
  have analytic_condition_on_extension : ∀ I, E I ∈ 𝓜 := fun I => eval_mem_weight_filtration (fun i => by
    have := sum_mem (S := 𝓜) (t := Finset.univ) fun j _ => 𝓜.smul_mem ((h_arg_14705 _).2 ((C.base M M0 lie_word_functional_list).1.integral_of_derivation_valuation_bounds j)) (A i j)
    rwa [Finset.sum_fn] at this) _
  have eigenspace_inf_finrank_bound : ∀ x ∈ D.X, ∀ x', C.conjugate_orbit_condition σ u M x x' → ∃ t : ℂ, (exists_auxiliary_polynomial_degree_bound c (F ∘ J) x ≠ 0 → t ≠ 0) ∧ ∀ I, E I x' = t * σ (exists_auxiliary_polynomial_degree_bound c (F ∘ I) x) :=
    fun x hx x' ⟨v, a, b⟩ => by
      obtain ⟨t, t0, ht⟩ := (hA x hx).2 x' v a b
      refine ⟨t ^ ((c.N + 1) * w + 1) * σ (exists_auxiliary_polynomial_degree_bound c (F ∘ J) x ^ k), fun z => mul_ne_zero (pow_ne_zero _ t0)
        ((map_ne_zero σ).2 (pow_ne_zero _ z)), fun I => ?_⟩
      rw [mul_assoc, ← map_mul, show exists_auxiliary_polynomial_degree_bound c (F ∘ J) x ^ k * exists_auxiliary_polynomial_degree_bound c (F ∘ I) x = _ from definable_formula_exists_arrays I x hx, eval_frobenius_scaling,
        ← BoundedIntegralSolution.homogeneous_ideal_vanishes_smul ((bracket_quadratic_form_le I).map _), ← ht]
  have z := (ir b combine_algebra_blocks _ (sub_mem (mul_mem (analytic_condition_on_extension I) (twm_100 J)) (mul_mem (analytic_condition_on_extension J) (twm_100 I))) fun x' hx' => by
    obtain ⟨x, hx, r⟩ := r2 x' hx'
    obtain ⟨t, -, ht⟩ := eigenspace_inf_finrank_bound x hx x' r
    simp only [Pi.sub_apply, Pi.mul_apply, ht]
    linear_combination t * hb x hx x' hx' r).resolve_left (fun z => exi_122 (z x₀ hx₀)) y' hy'
  obtain ⟨t, t0, ht⟩ := eigenspace_inf_finrank_bound y hy y' ⟨u, h, fun i j => by simp⟩
  simp only [Pi.sub_apply, Pi.mul_apply, ht] at z
  exact mul_left_cancel₀ (t0 h0) (by linear_combination z)

end finite_scale_index.fib_100.ContinuousAnalyticMaps_1
