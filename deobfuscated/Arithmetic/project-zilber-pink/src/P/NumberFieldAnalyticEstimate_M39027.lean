module
public import P.SmoothHomogeneousPresentation_M58529
public import P.IntermediateFieldPolynomialConditionHo_M60496
public import P.IntermediateFieldLinearIndependence_M45742
public import P.PolynomialSubfieldConditionHolds_M30491

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory Filter Topology IntermediateFieldDifferential

private theorem alternating_map_matrix_smul {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {n : ℕ} (f : M [⋀^Fin n]→ₗ[R] N)
    (A : Matrix (Fin n) (Fin n) R) (w : Fin n → M) :
    f (fun j => ∑ k, A j k • w k) = A.det • f w := by
  classical
  have h1 : f (fun j => ∑ k, A j k • w k) =
      ∑ p : Fin n → Fin n, (∏ j, A j (p j)) • f (fun j => w (p j)) := by
    have := (f : MultilinearMap R (fun _ : Fin n => M) N).map_sum (fun j k => A j k • w k)
    rw [AlternatingMap.coe_multilinearMap] at this
    rw [this]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (f : MultilinearMap R (fun _ : Fin n => M) N).map_smul_univ (fun j => A j (p j))
      (fun j => w (p j))
  have h2 : ∑ p : Fin n → Fin n, (∏ j, A j (p j)) • f (fun j => w (p j)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n → Fin n => Function.Bijective p),
        (∏ j, A j (p j)) • f (fun j => w (p j)) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_).symm
    have hnb : ¬ Function.Injective p := fun hi =>
      hp (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finite.injective_iff_bijective.1 hi⟩)
    rw [f.map_eq_zero_of_not_injective (fun j => w (p j))
      (fun hi => hnb (Function.Injective.of_comp (f := w) hi)), smul_zero]
  have h3 : ∑ p ∈ Finset.univ.filter (fun p : Fin n → Fin n => Function.Bijective p),
        (∏ j, A j (p j)) • f (fun j => w (p j)) =
      ∑ σ : Equiv.Perm (Fin n), (∏ j, A j (σ j)) • f (fun j => w (σ j)) :=
    Finset.sum_bij (fun p h => Equiv.ofBijective p (Finset.mem_filter.1 h).2)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => by injection h)
      (fun b _ => ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.bijective⟩,
        Equiv.coe_fn_injective rfl⟩) fun _ _ => rfl
  rw [h1, h2, h3, ← Matrix.det_transpose, Matrix.det_apply', Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hp : f (fun j => w (σ j)) = Equiv.Perm.sign σ • f w := f.map_perm w σ
  rw [hp]
  simp only [Matrix.transpose_apply, Units.smul_def]
  rw [← Int.cast_smul_eq_zsmul R, smul_smul, mul_comm]

private theorem kaehler_differentials_basis {L K : Type} [Field L] [Field K] [Algebra L K]
    [CharZero L] {g : ℕ} (x : Fin g → K) (hx : IsTranscendenceBasis L x) :
    LinearIndependent K (fun j => KaehlerDifferential.D L K (x j)) ∧
      Submodule.span K (Set.range fun j => KaehlerDifferential.D L K (x j)) = ⊤ := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have := hx.isAlgebraic_field
  have : Algebra.IsSeparable (IntermediateField.adjoin L (Set.range x)) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact intermediate_field_polynomial_condition_holds_4 intermediate_field_linear_independence polynomial_subfield_condition_holds_1 L K g x
    ⟨hx, inferInstance⟩

private theorem exists_dual_coordinate_derivations_1 {L K : Type} [Field L] [Field K] [Algebra L K] [CharZero L]
    {g : ℕ} (x : Fin g → K) (hx : IsTranscendenceBasis L x) :
    ∃ δ : Fin g → Derivation L K K, (∀ k l, δ k (x l) = if l = k then 1 else 0) ∧
      ∀ a, KaehlerDifferential.D L K a = ∑ k, δ k a • KaehlerDifferential.D L K (x k) := by
  classical
  obtain ⟨hli, commuting_matrix_polynomial_relation⟩ := kaehler_differentials_basis x hx
  let b := Module.Basis.mk hli commuting_matrix_polynomial_relation.ge
  have hb : ∀ k, b k = KaehlerDifferential.D L K (x k) := fun k => by
    simp [b, Module.Basis.mk_apply]
  refine ⟨fun k => (b.coord k).compDer (KaehlerDifferential.D L K), fun k l => ?_, fun a => ?_⟩
  · change b.coord k (KaehlerDifferential.D L K (x l)) = _
    rw [← hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  · change _ = ∑ k, b.coord k (KaehlerDifferential.D L K a) • _
    conv_lhs => rw [← b.sum_repr (KaehlerDifferential.D L K a)]
    simp only [Module.Basis.coord_apply, hb]

private theorem coordinate_differential_expansion {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}
    (m : AffineFunctionFieldModel L K g) (δ : Fin g → Derivation L K K)
    (hδ : ∀ a, KaehlerDifferential.D L K a =
      ∑ k, δ k a • KaehlerDifferential.D L K (m.coord k : K)) (r : Fin g → K) :
    exteriorPower.ιMulti K g (fun j => KaehlerDifferential.D L K (r j)) =
      ((Matrix.of fun j k => δ k (r j)).det / (m.coeff : K)) • m.base_change_volume_form L K := by
  have hc : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have height_bihomogeneous_le : (fun j => KaehlerDifferential.D L K (r j)) = fun j =>
      ∑ k, (Matrix.of fun j k => δ k (r j)) j k • KaehlerDifferential.D L K (m.coord k : K) := by
    funext j
    rw [hδ (r j)]
    simp only [Matrix.of_apply]
  rw [height_bihomogeneous_le, alternating_map_matrix_smul, AffineFunctionFieldModel.base_change_volume_form, smul_smul, Algebra.algebraMap_self,
    RingHom.id_apply, div_mul_cancel₀ _ hc]
  simp only [RingHom.id_apply]

section Analytic

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F}
  {hM : 0 < M}

private def period_derivation_condition (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (δ : Fin g → Derivation L (evaluation_field hM ρ) (evaluation_field hM ρ))
    (x : Fin g → evaluation_field hM ρ) (a : evaluation_field hM ρ) : Prop :=
  ∀ᶠ z in complex_vector_filter g, HasFDerivAt (evaluation_field_function i τ a)
    (∑ k, evaluation_field_function i τ (δ k a) z • fderiv ℂ (evaluation_field_function i τ (x k)) z) z

private theorem period_derivation_coordinate (hS : SmoothHomogeneousPresentation i τ ρ)
    {δ : Fin g → Derivation L (evaluation_field hM ρ) (evaluation_field hM ρ)}
    {x : Fin g → evaluation_field hM ρ}
    (h_loc_5722 : ∀ k l, δ k (x l) = if l = k then 1 else 0) (l : Fin g) : period_derivation_condition i τ δ x (x l) := by
  filter_upwards [evaluation_extends_embedding (hM := hM) hS (1 : L),
    evaluation_extends_embedding (hM := hM) hS (0 : L), eventually_differentiable_evaluation hS (x l)]
    with z coordinate_height_bound_one h_loc_8439 hd
  simp only [map_one, map_zero] at coordinate_height_bound_one h_loc_8439
  have h_loc_5629 : ∀ k, evaluation_field_function i τ (δ k (x l)) z • fderiv ℂ (evaluation_field_function i τ (x k)) z =
      if l = k then fderiv ℂ (evaluation_field_function i τ (x k)) z else 0 := by
    intro k
    rw [h_loc_5722 k l]
    split_ifs <;> simp [coordinate_height_bound_one, h_loc_8439]
  simp_rw [h_loc_5629]
  simpa using hd.hasFDerivAt

private theorem period_derivation_algebra_map_1 (hS : SmoothHomogeneousPresentation i τ ρ)
    {δ : Fin g → Derivation L (evaluation_field hM ρ) (evaluation_field hM ρ)}
    {x : Fin g → evaluation_field hM ρ} (l : L) :
    period_derivation_condition i τ δ x (algebraMap L (evaluation_field hM ρ) l) := by
  filter_upwards [evaluation_extends_embedding (hM := hM) hS (0 : L),
    eventually_nhds_of_eventually_vector_filter (evaluation_extends_embedding (hM := hM) hS l)] with z h_loc_8439 hn
  simp only [map_zero] at h_loc_8439
  simp only [Derivation.map_algebraMap, h_loc_8439, zero_smul, Finset.sum_const_zero]
  exact (hasFDerivAt_const (i l) z).congr_of_eventuallyEq hn

private theorem period_derivation_add (hS : SmoothHomogeneousPresentation i τ ρ)
    {δ : Fin g → Derivation L (evaluation_field hM ρ) (evaluation_field hM ρ)}
    {x : Fin g → evaluation_field hM ρ} {a b : evaluation_field hM ρ}
    (ha : period_derivation_condition i τ δ x a) (hb : period_derivation_condition i τ δ x b) : period_derivation_condition i τ δ x (a + b) := by
  filter_upwards [ha, hb, eventually_nhds_of_eventually_vector_filter (evaluation_field_function_add hS a b),
    Filter.eventually_all.2 fun k => evaluation_field_function_add hS (δ k a) (δ k b)] with z hza hzb hn hk
  have h := (hza.add hzb).congr_of_eventuallyEq hn
  convert h using 1
  simp only [map_add, hk, add_smul, Finset.sum_add_distrib]

private theorem period_derivation_mul (hS : SmoothHomogeneousPresentation i τ ρ)
    {δ : Fin g → Derivation L (evaluation_field hM ρ) (evaluation_field hM ρ)}
    {x : Fin g → evaluation_field hM ρ} {a b : evaluation_field hM ρ}
    (ha : period_derivation_condition i τ δ x a) (hb : period_derivation_condition i τ δ x b) : period_derivation_condition i τ δ x (a * b) := by
  have hk : ∀ᶠ z in complex_vector_filter g, ∀ k, evaluation_field_function i τ (δ k (a * b)) z =
      evaluation_field_function i τ a z * evaluation_field_function i τ (δ k b) z + evaluation_field_function i τ b z * evaluation_field_function i τ (δ k a) z := by
    refine Filter.eventually_all.2 fun k => ?_
    filter_upwards [evaluation_field_function_add hS (a * δ k b) (b * δ k a), evaluation_field_mul hS a (δ k b),
      evaluation_field_mul hS b (δ k a)] with z h1 h2 h3
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h1, h2, h3]
  filter_upwards [ha, hb, eventually_nhds_of_eventually_vector_filter (evaluation_field_mul hS a b), hk] with z hza hzb hn hk
  have h := (hza.mul hzb).congr_of_eventuallyEq hn
  convert h using 1
  simp only [hk, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]

private theorem period_derivation_inv (hS : SmoothHomogeneousPresentation i τ ρ)
    {δ : Fin g → Derivation L (evaluation_field hM ρ) (evaluation_field hM ρ)}
    {x : Fin g → evaluation_field hM ρ} {a : evaluation_field hM ρ}
    (ha : period_derivation_condition i τ δ x a) : period_derivation_condition i τ δ x a⁻¹ := by
  by_cases ha0 : a = 0
  · subst ha0
    have h := period_derivation_algebra_map_1 (δ := δ) (x := x) hS (0 : L)
    rw [map_zero] at h
    rwa [inv_zero]
  have hk : ∀ᶠ z in complex_vector_filter g, ∀ k, evaluation_field_function i τ (δ k a⁻¹) z =
      -((evaluation_field_function i τ a z)⁻¹ ^ 2 * evaluation_field_function i τ (δ k a) z) := by
    refine Filter.eventually_all.2 fun k => ?_
    filter_upwards [eventually_eval_neg hS (a⁻¹ ^ 2 * δ k a), evaluation_field_mul hS (a⁻¹ ^ 2) (δ k a),
      eventually_evaluation_pow hS a⁻¹ 2, evaluation_field_function_inv hS a] with z h1 h2 h3 h4
    rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul, h1, h2, h3, h4]
  filter_upwards [ha, eventually_evaluation_ne_zero hS ha0, eventually_nhds_of_eventually_vector_filter (evaluation_field_function_inv hS a), hk]
    with z hza eva_108 hn hk
  have h := ((hasFDerivAt_inv eva_108).comp z hza).congr_of_eventuallyEq hn
  convert h using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, hk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem period_derivation_simple_root (hS : SmoothHomogeneousPresentation i τ ρ)
    {δ : Fin g → Derivation L (evaluation_field hM ρ) (evaluation_field hM ρ)}
    {x : Fin g → evaluation_field hM ρ} {a : evaluation_field hM ρ}
    (q : Polynomial (evaluation_field hM ρ)) (hq : ∀ n, period_derivation_condition i τ δ x (q.coeff n))
    (h0 : q.eval a = 0) (h1 : q.derivative.eval a ≠ 0) : period_derivation_condition i τ δ x a := by
  classical
  set s := Finset.range (q.natDegree + 1) with hs
  have exi_115 : q.eval a = ∑ n ∈ s, q.coeff n * a ^ n := Polynomial.eval_eq_sum_range a
  have has_deriv_at_radial_eval : q.derivative.eval a =
      ∑ n ∈ s, q.coeff n * (n : evaluation_field hM ρ) * a ^ (n - 1) := by
    rw [Polynomial.derivative_eval, Polynomial.sum_over_range]
    intro n
    simp
  set D := ∑ n ∈ s, q.coeff n * (n : evaluation_field hM ρ) * a ^ (n - 1) with h_arg_1973
  have hD : D ≠ 0 := by rwa [has_deriv_at_radial_eval] at h1
  set u : Fin g → evaluation_field hM ρ := fun k => ∑ n ∈ s, a ^ n * δ k (q.coeff n)
    with h_arg_9824
  have h_ne_zero_1125 : ∀ k, δ k a = -u k * D⁻¹ := by
    intro k
    have h := congrArg (δ k) h0
    rw [exi_115, map_sum, map_zero] at h
    have h_loc_5629 : ∀ n ∈ s, δ k (q.coeff n * a ^ n) = a ^ n * δ k (q.coeff n) +
        q.coeff n * (n : evaluation_field hM ρ) * a ^ (n - 1) * δ k a := by
      intro n _
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl h_loc_5629, Finset.sum_add_distrib, ← Finset.sum_mul] at h
    rw [← div_eq_mul_inv, eq_div_iff hD]
    simp only [h_arg_9824]
    linear_combination h
  have e1 : ∀ᶠ w in complex_vector_filter g,
      (∑ n ∈ s, evaluation_field_function i τ (q.coeff n) w * evaluation_field_function i τ a w ^ n) = 0 := by
    filter_upwards [evaluation_extends_embedding (hM := hM) hS 0, evaluation_field_function_sum hS s (fun n => q.coeff n * a ^ n),
      (eventually_all_finset s).2 fun n _ => evaluation_field_mul hS (q.coeff n) (a ^ n),
      (eventually_all_finset s).2 fun n _ => eventually_evaluation_pow hS a n] with w hw0 h_loc_8016 h_arg_13607 h_mem_1583
    simp only [map_zero] at hw0
    rw [← h0, exi_115, h_loc_8016] at hw0
    rw [← hw0]
    exact Finset.sum_congr rfl fun n hn => by rw [h_arg_13607 n hn, h_mem_1583 n hn]
  have h_loc_19995 := eventually_nhds_of_eventually_vector_filter e1
  have lie_derivation_defects : ∀ᶠ w in complex_vector_filter g, evaluation_field_function i τ D w =
      ∑ n ∈ s, evaluation_field_function i τ (q.coeff n) w * (n : ℂ) * evaluation_field_function i τ a w ^ (n - 1) := by
    filter_upwards [evaluation_field_function_sum hS s (fun n => q.coeff n * (n : evaluation_field hM ρ) * a ^ (n - 1)),
      (eventually_all_finset s).2 fun n _ => evaluation_field_mul hS (q.coeff n * (n : evaluation_field hM ρ)) (a ^ (n - 1)),
      (eventually_all_finset s).2 fun n _ => evaluation_field_mul hS (q.coeff n) (n : evaluation_field hM ρ),
      (eventually_all_finset s).2 fun n _ => evaluation_extends_embedding (hM := hM) hS (n : L),
      (eventually_all_finset s).2 fun n _ => eventually_evaluation_pow hS a (n - 1)] with w hsum hm1 par_101 hc hp
    rw [h_arg_1973, hsum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := hc n hn
    rw [map_natCast, map_natCast] at hn'
    rw [hm1 n hn, par_101 n hn, hn', hp n hn]
  have map_partial_sum : ∀ᶠ w in complex_vector_filter g, ∀ k, evaluation_field_function i τ (u k) w =
      ∑ n ∈ s, evaluation_field_function i τ a w ^ n * evaluation_field_function i τ (δ k (q.coeff n)) w := by
    refine eventually_all.2 fun k => ?_
    filter_upwards [evaluation_field_function_sum hS s (fun n => a ^ n * δ k (q.coeff n)),
      (eventually_all_finset s).2 fun n _ => evaluation_field_mul hS (a ^ n) (δ k (q.coeff n)),
      (eventually_all_finset s).2 fun n _ => eventually_evaluation_pow hS a n] with w hsum hm hp
    rw [h_arg_9824]
    simp only
    rw [hsum]
    exact Finset.sum_congr rfl fun n hn => by rw [hm n hn, hp n hn]
  have h_loc_8447 : ∀ᶠ w in complex_vector_filter g, ∀ k,
      evaluation_field_function i τ (δ k a) w = -evaluation_field_function i τ (u k) w * (evaluation_field_function i τ D w)⁻¹ := by
    refine eventually_all.2 fun k => ?_
    filter_upwards [evaluation_field_mul hS (-u k) D⁻¹, eventually_eval_neg hS (u k), evaluation_field_function_inv hS D]
      with w hm hn hi
    rw [h_ne_zero_1125 k, hm, hn, hi]
  filter_upwards [h_loc_19995, lie_derivation_defects, map_partial_sum, h_loc_8447, eventually_evaluation_ne_zero hS hD, eventually_differentiable_evaluation hS a,
    (eventually_all_finset s).2 fun n _ => hq n] with z h_loc_8439 h_loc_5154 hzu h_loc_19274 h_loc_6599 h_diff_64 h_loc_22856
  set dX : Fin g → (Fin g → ℂ) →L[ℂ] ℂ := fun k => fderiv ℂ (evaluation_field_function i τ (x k)) z with h_mem_828
  set adjoin_bound_of_polynomial_relation := fderiv ℂ (evaluation_field_function i τ a) z with hda
  have hderiv : HasFDerivAt (fun w => ∑ n ∈ s, evaluation_field_function i τ (q.coeff n) w * evaluation_field_function i τ a w ^ n)
      (∑ n ∈ s, (evaluation_field_function i τ (q.coeff n) z • ((n • evaluation_field_function i τ a z ^ (n - 1)) • adjoin_bound_of_polynomial_relation) +
        evaluation_field_function i τ a z ^ n • ∑ k, evaluation_field_function i τ (δ k (q.coeff n)) z • dX k)) z := by
    refine HasFDerivAt.fun_sum fun n hn => ?_
    exact (h_loc_22856 n hn).mul (h_diff_64.hasFDerivAt.pow n)
  have house_zero_2 : HasFDerivAt (fun w => ∑ n ∈ s, evaluation_field_function i τ (q.coeff n) w * evaluation_field_function i τ a w ^ n)
      (0 : (Fin g → ℂ) →L[ℂ] ℂ) z :=
    (hasFDerivAt_const (0 : ℂ) z).congr_of_eventuallyEq h_loc_8439
  have hf' := hderiv.unique house_zero_2
  have hgoal : (∑ k, evaluation_field_function i τ (δ k a) z • dX k) = adjoin_bound_of_polynomial_relation := by
    ext v
    have wed_100 := congrArg (fun f : (Fin g → ℂ) →L[ℂ] ℂ => f v) hf'
    simp only [FunLike.coe_sum, FunLike.coe_add,
      FunLike.coe_smul, FunLike.coe_zero, Finset.sum_apply,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, nsmul_eq_mul] at wed_100
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, h_loc_19274, hzu, h_loc_5154]
    rw [h_loc_5154] at h_loc_6599
    set D' := ∑ n ∈ s, evaluation_field_function i τ (q.coeff n) z * (n : ℂ) * evaluation_field_function i τ a z ^ (n - 1)
    have hW : (∑ k, -(∑ n ∈ s, evaluation_field_function i τ a z ^ n * evaluation_field_function i τ (δ k (q.coeff n)) z) * D'⁻¹ *
        dX k v) = -(∑ n ∈ s, evaluation_field_function i τ a z ^ n *
          ∑ k, evaluation_field_function i τ (δ k (q.coeff n)) z * dX k v) * D'⁻¹ := by
      simp only [Finset.mul_sum, Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_)
      ring
    have hV : D' * adjoin_bound_of_polynomial_relation v + ∑ n ∈ s, evaluation_field_function i τ a z ^ n *
        ∑ k, evaluation_field_function i τ (δ k (q.coeff n)) z * dX k v = 0 := by
      rw [← wed_100, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [hW]
    field_simp
    linear_combination -hV
  rw [hgoal]
  exact h_diff_64.hasFDerivAt

private theorem period_derivation_of_transcendence_basis [CharZero L] (hS : SmoothHomogeneousPresentation i τ ρ)
    {δ : Fin g → Derivation L (evaluation_field hM ρ) (evaluation_field hM ρ)}
    {x : Fin g → evaluation_field hM ρ}
    (h_loc_5722 : ∀ k l, δ k (x l) = if l = k then 1 else 0) (hx : IsTranscendenceBasis L x)
    (a : evaluation_field hM ρ) : period_derivation_condition i τ δ x a := by
  set E := IntermediateField.adjoin L (Set.range x)
  have hE : ∀ e ∈ E, period_derivation_condition i τ δ x e := by
    intro e he
    induction he using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      exact period_derivation_coordinate hS h_loc_5722 l
    | algebraMap l => exact period_derivation_algebra_map_1 hS l
    | add y z _ _ hy hz => exact period_derivation_add hS hy hz
    | inv y _ hy => exact period_derivation_inv hS hy
    | mul y z _ _ hy hz => exact period_derivation_mul hS hy hz
  have : Algebra.IsAlgebraic E (evaluation_field hM ρ) := hx.isAlgebraic_field
  have : CharZero (evaluation_field hM ρ) :=
    charZero_of_injective_algebraMap (algebraMap L (evaluation_field hM ρ)).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  have : Algebra.IsSeparable E (evaluation_field hM ρ) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hsep : (minpoly E a).Separable := Algebra.IsSeparable.isSeparable E a
  refine period_derivation_simple_root hS ((minpoly E a).map (algebraMap E _)) (fun n => ?_) ?_ ?_
  · rw [Polynomial.coeff_map]
    exact hE _ (minpoly E a |>.coeff n).2
  · rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval E a
  · rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval E a)

end Analytic

theorem number_field_analytic_estimate : analytic_embedding_condition := by
  intro hAn h_loc_2886 g M hM τ hτ L _ i F _ _ ρ hρ m r
  have hS : SmoothHomogeneousPresentation i τ ρ := ⟨hρ, fun c => differentiableOn_univ.1 (hAn g M τ hτ c).differentiableOn,
    fun Q hQ => h_loc_2886 g M τ hτ L i Q hQ⟩
  have : CharZero L := RingHom.charZero i
  obtain ⟨δ, h_loc_5722, hδ⟩ := exists_dual_coordinate_derivations_1 (fun j => (m.coord j : evaluation_field hM ρ))
    m.isTranscendenceBasis
  set A : Matrix (Fin g) (Fin g) (evaluation_field hM ρ) := Matrix.of fun j k => δ k (r j) with hA
  have hc : (m.coeff : evaluation_field hM ρ) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  refine ⟨A.det / (m.coeff : evaluation_field hM ρ), coordinate_differential_expansion m δ hδ r, ?_⟩
  apply ae_of_eventually
  have hT : ∀ᶠ z in complex_vector_filter g, ∀ j, HasFDerivAt (evaluation_field_function i τ (r j))
      (∑ k, evaluation_field_function i τ (δ k (r j)) z •
        fderiv ℂ (evaluation_field_function i τ (m.coord k : evaluation_field hM ρ)) z) z :=
    eventually_all.2 fun j => period_derivation_of_transcendence_basis hS h_loc_5722 m.isTranscendenceBasis (r j)
  filter_upwards [hT, evaluation_field_function_det hS A,
    evaluation_field_mul hS (A.det / (m.coeff : evaluation_field hM ρ)) (m.coeff : _)]
    with z hz dif_105 hmul
  rw [div_mul_cancel₀ _ hc] at hmul
  have h_loc_21243 : (Matrix.of fun j k : Fin g => fderiv ℂ (evaluation_field_function i τ (r j)) z (Pi.single k 1)) =
      (Matrix.of fun j k => evaluation_field_function i τ (A j k) z) *
        (Matrix.of fun j k : Fin g =>
          fderiv ℂ (evaluation_field_function i τ (m.coord j : evaluation_field hM ρ)) z (Pi.single k 1)) := by
    ext j k
    simp only [Matrix.of_apply]
    rw [(hz j).fderiv]
    simp [Matrix.mul_apply, hA]
  change evaluation_field_function i τ (A.det / (m.coeff : evaluation_field hM ρ)) z *
      (evaluation_field_function i τ (m.coeff : evaluation_field hM ρ) z *
        (Matrix.of fun j k : Fin g =>
          fderiv ℂ (evaluation_field_function i τ (m.coord j : evaluation_field hM ρ)) z (Pi.single k 1)).det) =
      (Matrix.of fun j k : Fin g => fderiv ℂ (evaluation_field_function i τ (r j)) z (Pi.single k 1)).det
  rw [h_loc_21243, Matrix.det_mul, ← mul_assoc, ← hmul, dif_105]

end w_arith.AbelianHeights_1
