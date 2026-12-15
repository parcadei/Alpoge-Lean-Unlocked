module
public import P.ScaledFromColsWeightLe_M81871
public import P.LocalSqErrorCutoffEstimate_M62496

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialSLRepresentation
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] in
theorem polynomial_ext_of_eval [Infinite K] {P Q : Pol_101 K dep} (h : ∀ y : WittCoordinateLift p ι K, ev K dep y P = ev K dep y Q) :
    P = Q := by
  refine MvPolynomial.funext fun x => ?_
  let y : WittCoordinateLift p ι K := fun l => WittVector.mk p fun j => if hj : j < dep l then x ⟨(l, j), hj⟩ else 0
  have hx : (fun v : RelationTerm dep => (y v.1.1).coeff v.1.2) = x := funext fun v => by
    simp only [y, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have hy := h y
  rw [ev, hx] at hy
  exact hy

section rep
variable {E : Type} [Ring E] [Algebra K E] {t : Mat_100 dep →₀ E}

def cont_diff_and_polynomial_of_linear_generators (t : Mat_100 dep →₀ E) (φ : Module.Dual K E) : Pol_101 K dep := ∑ I ∈ t.support, monomial I (φ (t I))

theorem coeff_truncated_bivariate (φ : Module.Dual K E) (I : Mat_100 dep) : (cont_diff_and_polynomial_of_linear_generators t φ).coeff I = φ (t I) := by
  classical
  rw [cont_diff_and_polynomial_of_linear_generators, coeff_sum, Finset.sum_eq_single I (fun J _ blo_104 => by rw [coeff_monomial, if_neg blo_104])
    fun hI => by rw [coeff_monomial, if_pos rfl, Finsupp.notMem_support_iff.mp hI, map_zero],
    coeff_monomial, if_pos rfl]

theorem support_transform_subset (φ : Module.Dual K E) : (cont_diff_and_polynomial_of_linear_generators t φ).support ⊆ t.support := fun I hI => by
  by_contra h
  rw [mem_support_iff, coeff_truncated_bivariate, Finsupp.notMem_support_iff.mp h, map_zero] at hI
  exact hI rfl

omit [Fact p.Prime] in
theorem exists_monic_polynomial_lift (φ : Module.Dual K E) (y : WittCoordinateLift p ι K) : ev K dep y (cont_diff_and_polynomial_of_linear_generators t φ) = φ (val t y) := by
  rw [cont_diff_and_polynomial_of_linear_generators, map_sum, val, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hm : monomial I (φ (t I)) = φ (t I) • monomial I (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem witt_coordinate_lift_map_self (y : WittCoordinateLift p ι K) : WittCoordinateLift.map (algebraMap K K) y = y := by
  funext l
  simp only [WittCoordinateLift.map, Algebra.algebraMap_self, WittVector.map_id, RingHom.id_apply]

theorem exists_common_number_field {A : Type} [CommRing A] (t : Mat_100 dep →₀ E) (f : A →+* E)
    (hf : Function.Injective f) (h : ∀ I, ∃ a, f a = t I) :
    ∃ T : Pol_101 A dep, T.support ⊆ t.support ∧ ∀ I, f (T.coeff I) = t I := by
  classical
  choose a ha using h
  refine ⟨∑ L ∈ t.support, monomial L (a L), support_sum.trans (Finset.biUnion_subset.mpr
    fun L hL => support_monomial_subset.trans (Finset.singleton_subset_iff.mpr hL)), fun I => ?_⟩
  rw [coeff_sum, Finset.sum_eq_single I (fun J _ blo_104 => by rw [coeff_monomial, if_neg blo_104])
    fun hI => by rw [coeff_monomial, if_pos rfl]; exact hf (by
      rw [ha, map_zero, Finsupp.notMem_support_iff.mp hI]), coeff_monomial, if_pos rfl, ha]

variable [Infinite K]

theorem linear_generators_comp_mul_left (h : PeriodicSubmodule p K t) (φ : Module.Dual K E) (y : WittCoordinateLift p ι K) :
    trdeg_of_independent_coordinate_polynomials dep K y (cont_diff_and_polynomial_of_linear_generators t φ) = cont_diff_and_polynomial_of_linear_generators t (φ ∘ₗ LinearMap.mulLeft K (val t y)) :=
  polynomial_ext_of_eval (p := p) fun x => by
    simp only [eval_translate_witt, witt_coordinate_lift_map_self, exists_monic_polynomial_lift, h.add, LinearMap.comp_apply,
      LinearMap.mulLeft_apply]

theorem linear_generators_comp_mul_right (h : PeriodicSubmodule p K t) (φ : Module.Dual K E) (J : Mat_100 dep) :
    D p K J (cont_diff_and_polynomial_of_linear_generators t φ) = cont_diff_and_polynomial_of_linear_generators t (φ ∘ₗ LinearMap.mulRight K (t J)) :=
  polynomial_ext_of_eval (p := p) fun y => by
    simp only [← coeff_eq_eval_derivative, linear_generators_comp_mul_left h, coeff_truncated_bivariate, exists_monic_polynomial_lift, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]

theorem mul_eq_sum_support_product (h : PeriodicSubmodule p K t) (I J : Mat_100 dep) :
    t I * t J = ∑ L ∈ t.support, scaled_from_cols_weight_le p I J L • t L := by
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff K _).mp fun φ => ?_)
  have hc := coeff_operator_eq_sum (p := p) I J (cont_diff_and_polynomial_of_linear_generators t φ) (support_transform_subset φ)
  simp only [linear_generators_comp_mul_right h, coeff_truncated_bivariate, LinearMap.comp_apply, LinearMap.mulRight_apply] at hc
  rw [map_sub, hc, map_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun L _ => (map_zsmul φ _ _).symm

end rep

section regular
variable [Fintype ι] [DecidableEq ι]

theorem derivative_mem_weight_filtration {γ : ℝ} {Q : Pol_101 K dep} (I : Mat_100 dep) (h : Q ∈ weight_filtration p dep K 1 γ) :
    D p K I Q ∈ weight_filtration p dep K 1 (γ - finrank_adjoin_le_card_of_galois_labels p 1 I) := mem_weighted_submodule_iff_support.mpr fun a ha => by
  obtain ⟨b, hb, hw⟩ := exists_support_of_derivative_support ha
  have hd : finrank_adjoin_le_card_of_galois_labels p 1 b = finrank_adjoin_le_card_of_galois_labels p 1 a + finrank_adjoin_le_card_of_galois_labels p 1 I := by
    rw [adjoint_weight_one_eq_sum, adjoint_weight_one_eq_sum, adjoint_weight_one_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hw, Pi.add_apply, Nat.cast_add]
    ring
  linarith [mem_weighted_submodule_iff_support.mp h b hb]

theorem derivation_mem_uniform_projective {N : ℝ} (I : Mat_100 dep) (Q : Pol_101 K dep) (h : Q ∈ uniform_projective_property p dep K N) :
    D p K I Q ∈ uniform_projective_property p dep K N := mem_weighted_submodule_iff_support.mpr fun a ha =>
  (mem_weighted_submodule_iff_support.mp (derivative_mem_weight_filtration I h) a ha).trans_le (sub_le_self _ (degree_nonneg_of_effective (fun _ => zero_le_one) I))

theorem derivation_eq_zero_of_uniform_bound {N : ℝ} {I : Mat_100 dep} (hI : N < finrank_adjoin_le_card_of_galois_labels p 1 I) {Q : Pol_101 K dep}
    (h : Q ∈ uniform_projective_property p dep K N) : D p K I Q = 0 := by
  by_contra eva_108
  obtain ⟨a, ha⟩ := ne_zero_iff.mp eva_108
  have h1 := mem_weighted_submodule_iff_support.mp (derivative_mem_weight_filtration I h) a (mem_support_iff.mpr ha)
  linarith [degree_nonneg_of_effective (p := p) (ω := 1) (fun _ => zero_le_one) a]

variable (p dep K) in
def derivation_frame_base_change (N : ℝ) : Mat_100 dep →₀ Module.End K (uniform_projective_property p dep K N) :=
  Finsupp.ofSupportFinite (fun I => (D p K I).restrict (derivation_mem_uniform_projective I)) <|
    (finite_bounded_adjoint_span (p := p) N).subset fun I hI => not_lt.mp fun hlt =>
      hI (LinearMap.ext fun Q => Subtype.ext (derivation_eq_zero_of_uniform_bound hlt Q.2))

theorem derivation_frame_base_change_eq {N : ℝ} (I : Mat_100 dep) (Q : uniform_projective_property p dep K N) :
    (derivation_frame_base_change p dep K N I Q : Pol_101 K dep) = D p K I Q := rfl

theorem derivation_frame_pow_apply {N : ℝ} (I : Mat_100 dep) (k : ℕ) (Q : uniform_projective_property p dep K N) :
    ((derivation_frame_base_change p dep K N I ^ k) Q : Pol_101 K dep) = (D p K I ^ k) Q := by
  induction k generalizing Q with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, derivation_frame_base_change_eq]

theorem atlas_hypotheses_base_change {N : ℝ} (y : WittCoordinateLift p ι K) (Q : uniform_projective_property p dep K N) :
    (val (derivation_frame_base_change p dep K N) y Q : Pol_101 K dep) = trdeg_of_independent_coordinate_polynomials dep K y Q := by
  have hs : (eventually_distance_bound_of_rationality p dep K (Q : Pol_101 K dep)).support ⊆ (derivation_frame_base_change p dep K N).support := fun I hI =>
    Finsupp.mem_support_iff.mpr fun h0 => mem_support_iff.mp hI (by
      rw [← derivation_eq_sum_pderiv_1, ← derivation_frame_base_change_eq, h0]
      rfl)
  rw [trdeg_of_independent_coordinate_polynomials, add_comm, exists_eval_sub_eq_sum _ _ _ hs, val, Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, derivation_frame_base_change_eq, Algebra.smul_def, eval_elimination_coordinate,
    ← algebraMap_eq, eval_monomial_base_change, mul_comm]

theorem periodic_derivation_frame (N : ℝ) : PeriodicSubmodule p K (derivation_frame_base_change p dep K N) where
  zero := LinearMap.ext fun Q => Subtype.ext ((derivation_frame_base_change_eq 0 Q).trans (by rw [degree_zero_1]; rfl))
  add y y' := LinearMap.ext fun Q => Subtype.ext (by
    simp only [Module.End.mul_apply, atlas_hypotheses_base_change, period_uniformization_add])

omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] in
theorem exists_uniform_projective_bound (Q : Pol_101 K dep) : ∃ N : ℝ, Q ∈ uniform_projective_property p dep K N := by
  exact ⟨∑ a ∈ Q.support, |finrank_adjoin_le_card_of_galois_labels p 1 a| + 1, fun a ha => show finrank_adjoin_le_card_of_galois_labels p 1 a < _ by
    linarith [Finset.single_le_sum (s := Q.support) (f := (|finrank_adjoin_le_card_of_galois_labels p 1 ·|))
      (fun b _ => abs_nonneg _) ha, le_abs_self (finrank_adjoin_le_card_of_galois_labels p 1 a)]⟩

end regular

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialSLRepresentation
