import P.AdjointOrbitDenominatorBound_M40408
import P.FlatGradedFrame_M65233

namespace NumberFieldEmbeddings_1

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {N t k g : ℕ}

private theorem exponential_translation_compatibility {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : V → ℂ} (hc : Continuous c)
    (h0 : ∀ a, c a ≠ 0) {β β' : V → ℂ} (hβ : Continuous β) (hβ' : Continuous β') {l l' : V}
    (h : ∀ a, c (a + l) = Complex.exp (β a) * c a) (h' : ∀ a, c (a + l') = Complex.exp (β' a) * c a) :
    β l' - β 0 = β' l - β' 0 := by
  obtain ⟨φ, -, hφ⟩ := (Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun a => ⟨c a, h0 a⟩, hc.subtype_mk _⟩ : C(V, {z : ℂ // z ≠ 0})) 0 _
    (Subtype.ext (Complex.exp_log (h0 0)))).exists
  have e : ∀ a, Complex.exp (φ a) = c a := fun a => congrArg Subtype.val (congrFun hφ a)
  have key : ∀ {β : V → ℂ} {l : V}, Continuous β → (∀ a, c (a + l) = Complex.exp (β a) * c a) →
      ∀ a, φ (a + l) - φ a - β a = φ (0 + l) - φ 0 - β 0 := fun {β l} hβ h a => by
    have one : ∀ a, Complex.exp (φ (a + l) - φ a - β a) = 1 := fun a => by
      rw [Complex.exp_sub, Complex.exp_sub, e, e, h, mul_div_cancel_right₀ _ (h0 a), div_self (Complex.exp_ne_zero _)]
    exact Complex.isCoveringMap_exp.const_of_comp (g := fun a => φ (a + l) - φ a - β a) (by fun_prop)
      (fun a a' => Subtype.ext ((one a).trans (one a').symm)) a 0
  have e₁ := key hβ h l'
  have e₂ := key hβ' h' l
  rw [zero_add] at e₁ e₂
  rw [add_comm] at e₂
  linear_combination e₂ - e₁

private theorem continuous_scalar_of_smul_eq {X ι : Type} [TopologicalSpace X] {f f' : X → ι → ℂ} {c : X → ℂ}
    (hf : Continuous f) (hf' : Continuous f') (h0 : ∀ a, f' a ≠ 0) (h : ∀ a, f a = c a • f' a) : Continuous c := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h0 a)
  have h1 : Continuous fun x => f' x i := (continuous_apply i).comp hf'
  refine (((continuous_apply i).comp hf).continuousAt.div h1.continuousAt hi).congr ?_
  filter_upwards [h1.continuousAt.eventually_ne hi] with x hx
  simp only [Pi.div_apply, Function.comp_apply, h, Pi.smul_apply, smul_eq_mul]
  exact mul_div_cancel_right₀ _ hx

open ComplexArithmetic.K in
private theorem the_103 {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) (h' : Adj_101 Ω') (S : V (Fin g) →L[ℝ] V (Fin g))
    (hS : ∀ l, ∃ u, S (exists_kernel_vector_or_bounded_multiplier l) = exists_kernel_vector_or_bounded_multiplier u) (k : ∀ a, ∃ c : ℂ, exi_110 2 Ω a = c • exi_110 2 Ω' (S a))
    (l l' : (Fin g → ℤ) × (Fin g → ℤ)) : sym (S (exists_kernel_vector_or_bounded_multiplier l)) (S (exists_kernel_vector_or_bounded_multiplier l')) = sym (exists_kernel_vector_or_bounded_multiplier l) (exists_kernel_vector_or_bounded_multiplier l') := by
  choose c hc using k
  have cont : ∀ {W : Matrix (Fin g) (Fin g) ℂ}, Adj_101 W → Continuous (exi_110 2 W) := fun hW =>
    continuous_pi fun b => (DifferentiablePointGerm.trdeg_of_independent_coordinate_polynomials hW hW.integral_of_derivation_valuation_bounds (field_range_le_of_ratios_generate b)).continuous_of_power_perturbation_bound.comp (continuous_const_smul _)
  have ne := h'.reduction_ne_zero_of_even even_two two_ne_zero
  have h0 : ∀ a, c a ≠ 0 := fun a e => h.reduction_ne_zero_of_even even_two two_ne_zero a (by rw [hc, e, zero_smul])
  let β : (Fin g → ℤ) × (Fin g → ℤ) → V (Fin g) → ℂ := fun l a =>
    Real.pi * Complex.I * ((2 : ℕ) ^ 2 * sym a (exists_kernel_vector_or_bounded_multiplier l) - (2 : ℕ) ^ 2 * sym (S a) (S (exists_kernel_vector_or_bounded_multiplier l)))
  have hβ : ∀ l, Continuous (β l) := fun l => by
    simp only [β, sym]
    fun_prop
  have mult : ∀ l a, c (a + exists_kernel_vector_or_bounded_multiplier l) = Complex.exp (β l a) * c a := fun l a => by
    obtain ⟨u, hu⟩ := hS l
    have e := hc (a + exists_kernel_vector_or_bounded_multiplier l)
    rw [map_add, hu, h.even_theta_lattice_translate even_two, h'.even_theta_lattice_translate even_two, hc, smul_smul, smul_smul] at e
    have e' := smul_left_injective ℂ (ne _) e
    simp only [β, hu, mul_sub, Complex.exp_sub]
    rw [div_mul_eq_mul_div, eq_div_iff (Complex.exp_ne_zero _)]
    exact e'.symm
  have key := exponential_translation_compatibility (continuous_scalar_of_smul_eq (cont h) ((cont h').comp S.continuous) (fun a => ne _) hc) h0
    (hβ l) (hβ l') (mult l) (mult l')
  have zero : ∀ a : V (Fin g), sym 0 a = 0 := fun a => by simp [sym]
  simp only [β, map_zero, zero, sym_swap (exists_kernel_vector_or_bounded_multiplier l) (exists_kernel_vector_or_bounded_multiplier l'), sym_swap (S (exists_kernel_vector_or_bounded_multiplier l)) (S (exists_kernel_vector_or_bounded_multiplier l'))] at key
  have p : (Real.pi : ℂ) * Complex.I * 8 ≠ 0 := by simp [Real.pi_ne_zero]
  refine Complex.ofReal_injective (mul_left_cancel₀ p ?_)
  push_cast at key
  linear_combination key

open ComplexArithmetic.K in
private theorem period_matrix_mul_vec_int (Ω : Matrix (Fin g) (Fin g) ℂ) (v : Fin g ⊕ Fin g → ℤ) :
    period_matrix_1 Ω *ᵥ (fun i => (v i : ℂ)) = eve_101 Ω (exists_kernel_vector_or_bounded_multiplier (v ∘ Sum.inl, v ∘ Sum.inr)) := by
  funext i
  simp [eve_101, exists_kernel_vector_or_bounded_multiplier, complex_of_rooted_direction_system, mulVec, dotProduct, one_apply]

open ComplexArithmetic.K in
private theorem lattice_pairing_eq_neg_symplectic (v w : Fin g ⊕ Fin g → ℤ) :
    sym (exists_kernel_vector_or_bounded_multiplier (v ∘ Sum.inl, v ∘ Sum.inr)) (exists_kernel_vector_or_bounded_multiplier (w ∘ Sum.inl, w ∘ Sum.inr)) = (-(v ⬝ᵥ J (Fin g) ℤ *ᵥ w) : ℤ) := by
  rw [lattice_embedding_pairing, J, fromBlocks_mulVec]
  simp [dotProduct, neg_mulVec, sub_eq_neg_add]

open ComplexArithmetic.K in
theorem exists_matrix_of_proportional_theta {M : ℕ} {L : Type} [Field L] [NumberField L] (z : AlgebraicPeriodData g M L) (M₀ : M ≠ 0)
    (hM : differential_dimension_bound g ∣ M) {Ω' : Matrix (Fin g) (Fin g) ℂ} (h : ComplexArithmetic.K.Adj_101 Ω') {c : ℂ}
    (k : theta_coefficient M z.Ω = c • theta_coefficient M Ω') : ∃ (T : Matrix (Fin g) (Fin g) ℂ) (U : Matrix _ _ ℤ),
      T * period_matrix_1 z.Ω = period_matrix_1 Ω' * U.map ((↑) : ℤ → ℂ) ∧ Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ := by
  obtain ⟨T, hT, wed_100⟩ := exists_period_preserving_linear_equiv z M₀ hM h k
  obtain ⟨P, hP⟩ := z.exi_130.exists_continuous_linear_equiv_uniformization
  obtain ⟨P', hP'⟩ := h.exists_continuous_linear_equiv_uniformization
  let S : V (Fin g) →L[ℝ] V (Fin g) := P'.symm.toContinuousLinearMap ∘L
    (T.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ) ∘L P.toContinuousLinearMap
  have hS : ∀ a, eve_101 Ω' (S a) = T (eve_101 z.Ω a) := fun a => by
    rw [← hP, ← hP']
    exact P'.apply_symm_apply _
  have image : ∀ v : Fin g ⊕ Fin g → ℤ, ∃ u : Fin g ⊕ Fin g → ℤ,
      S (exists_kernel_vector_or_bounded_multiplier (v ∘ Sum.inl, v ∘ Sum.inr)) = exists_kernel_vector_or_bounded_multiplier (u ∘ Sum.inl, u ∘ Sum.inr) := fun v => by
    obtain ⟨u, hu⟩ := (hT (period_matrix_1 z.Ω *ᵥ fun i => (v i : ℂ))).2 ⟨v, rfl⟩
    refine ⟨u, P'.injective ?_⟩
    rw [hP', hS, ← period_matrix_mul_vec_int, ← period_matrix_mul_vec_int]
    exact hu.symm
  have form := the_103 z.exi_130 h S (fun l => (image (Sum.elim l.1 l.2)).elim fun u hu => ⟨_, hu⟩) fun a => by
    obtain ⟨c, hc⟩ := wed_100 (eve_101 z.Ω a)
    rw [z.exi_130.four_tuple_congr, h.four_tuple_congr, hS, hc, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (ex_ne_zero_2 _)]⟩
  choose u hu using fun k => image (Pi.single k 1)
  refine ⟨LinearMap.toMatrix' T.toLinearMap, of fun i k => u k i, ?_, ?_⟩
  · ext i k
    have e := hS (exists_kernel_vector_or_bounded_multiplier (Pi.single k 1 ∘ Sum.inl, Pi.single k 1 ∘ Sum.inr))
    rw [hu, ← period_matrix_mul_vec_int, ← period_matrix_mul_vec_int, ← LinearEquiv.coe_coe, ← LinearMap.toMatrix'_mulVec,
      mulVec_mulVec] at e
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using (congrFun e i).symm
  · ext k k'
    have e := form (Pi.single k 1 ∘ Sum.inl, Pi.single k 1 ∘ Sum.inr) (Pi.single k' 1 ∘ Sum.inl, Pi.single k' 1 ∘ Sum.inr)
    rw [hu, hu, lattice_pairing_eq_neg_symplectic, lattice_pairing_eq_neg_symplectic, Int.cast_inj, neg_inj, mulVec_single_one,
      single_one_dotProduct] at e
    rw [Matrix.mul_assoc]
    exact e

end NumberFieldEmbeddings_1
