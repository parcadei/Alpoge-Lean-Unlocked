module
public import P.ScaledFromColsWeightLe_M81871
public import P.LocalSqErrorCutoffEstimate_M62496

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialSLRepresentation
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] in
theorem polynomial_ext_of_eval [Infinite K] {P Q : Pol_101 K dep} (h : ∀ y : WittCoordinateLift p ι K, ev K dep y P = ev K dep y Q) : P = Q := by
  refine MvPolynomial.funext fun x => ?_
  let y : WittCoordinateLift p ι K := fun l => WittVector.mk p fun j => if h : j < dep l then x ⟨(l, j), h⟩ else 0
  have hy : ev K dep y = aeval x := by
    refine algHom_ext fun v => ?_
    rw [ev_variable, aeval_X]
    simp only [y, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have := h y
  rwa [hy] at this

section rep
variable {E : Type} [Ring E] [Algebra K E] {t : Mat_100 dep →₀ E}

def cont_diff_and_polynomial_of_linear_generators (t : Mat_100 dep →₀ E) (φ : Module.Dual K E) : Pol_101 K dep := ∑ I ∈ t.support, monomial I (φ (t I))

theorem coeff_truncated_bivariate (φ : Module.Dual K E) (I : Mat_100 dep) : (cont_diff_and_polynomial_of_linear_generators t φ).coeff I = φ (t I) := by
  classical
  rw [cont_diff_and_polynomial_of_linear_generators, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, map_zero]

theorem support_transform_subset (φ : Module.Dual K E) : (cont_diff_and_polynomial_of_linear_generators t φ).support ⊆ t.support := fun I hI => by
  rw [mem_support_iff, coeff_truncated_bivariate] at hI
  exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h, map_zero])

omit [Fact p.Prime] in
theorem exists_monic_polynomial_lift (φ : Module.Dual K E) (y : WittCoordinateLift p ι K) : ev K dep y (cont_diff_and_polynomial_of_linear_generators t φ) = φ (val t y) := by
  rw [coeff_eq_sum_support y _ (support_transform_subset φ), val, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun I _ => by rw [coeff_truncated_bivariate, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem witt_coordinate_lift_map_self (y : WittCoordinateLift p ι K) : WittCoordinateLift.map (algebraMap K K) y = y := by
  funext l
  ext j
  simp [WittCoordinateLift.map]

theorem exists_common_number_field {A : Type} [CommRing A] (t : Mat_100 dep →₀ E) (f : A →+* E) (hf : Function.Injective f)
    (h : ∀ I, ∃ a, f a = t I) : ∃ T : Pol_101 A dep, T.support ⊆ t.support ∧ ∀ I, f (T.coeff I) = t I := by
  classical
  choose a ha using h
  have hT : ∀ I, f ((∑ L ∈ t.support, monomial L (a L) : Pol_101 A dep).coeff I) = t I := fun I => by
    rw [coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hI
    · exact ha I
    · rw [Finsupp.notMem_support_iff.mp hI, map_zero]
  refine ⟨_, fun I hI => Finsupp.mem_support_iff.mpr fun h0 => mem_support_iff.mp hI (hf ?_), hT⟩
  rw [hT, h0, map_zero]

variable [Infinite K]

theorem linear_generators_comp_mul_left (h : PeriodicSubmodule p K t) (φ : Module.Dual K E) (y : WittCoordinateLift p ι K) :
    trdeg_of_independent_coordinate_polynomials dep K y (cont_diff_and_polynomial_of_linear_generators t φ) = cont_diff_and_polynomial_of_linear_generators t (φ ∘ₗ LinearMap.mulLeft K (val t y)) :=
  polynomial_ext_of_eval (p := p) fun x => by
    rw [eval_translate_witt, witt_coordinate_lift_map_self, exists_monic_polynomial_lift, exists_monic_polynomial_lift, h.add]
    rfl

theorem linear_generators_comp_mul_right (h : PeriodicSubmodule p K t) (φ : Module.Dual K E) (J : Mat_100 dep) :
    D p K J (cont_diff_and_polynomial_of_linear_generators t φ) = cont_diff_and_polynomial_of_linear_generators t (φ ∘ₗ LinearMap.mulRight K (t J)) :=
  polynomial_ext_of_eval (p := p) fun y => by
    rw [← coeff_eq_eval_derivative, linear_generators_comp_mul_left h, coeff_truncated_bivariate, exists_monic_polynomial_lift]
    rfl

theorem mul_eq_sum_support_product (h : PeriodicSubmodule p K t) (I J : Mat_100 dep) : t I * t J = ∑ L ∈ t.support, scaled_from_cols_weight_le p I J L • t L := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  have h1 := coeff_operator_eq_sum (p := p) I J (cont_diff_and_polynomial_of_linear_generators t φ) (support_transform_subset φ)
  rw [linear_generators_comp_mul_right h, coeff_truncated_bivariate] at h1
  rw [map_sub, map_sum, sub_eq_zero]
  refine h1.trans (Finset.sum_congr rfl fun L _ => ?_)
  rw [coeff_truncated_bivariate, map_zsmul]

end rep

section regular
variable [Fintype ι] [DecidableEq ι]

theorem derivative_mem_weight_filtration {γ : ℝ} {Q : Pol_101 K dep} (I : Mat_100 dep) (h : Q ∈ weight_filtration p dep K 1 γ) :
    D p K I Q ∈ weight_filtration p dep K 1 (γ - finrank_adjoin_le_card_of_galois_labels p 1 I) := by
  refine mem_weighted_submodule_iff_support.mpr fun a ha => ?_
  obtain ⟨b, hb, hw⟩ := exists_support_of_derivative_support ha
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 b = finrank_adjoin_le_card_of_galois_labels p 1 a + finrank_adjoin_le_card_of_galois_labels p 1 I := by
    rw [← support_partial_degree_add, adjoint_weight_one_eq_sum, adjoint_weight_one_eq_sum, hw]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [exists_ring_maps_with_nilpotent_images, map_add, Pi.add_apply]
  have := mem_weighted_submodule_iff_support.mp h b hb
  linarith

theorem derivation_mem_uniform_projective {N : ℝ} (I : Mat_100 dep) (Q : Pol_101 K dep) (h : Q ∈ uniform_projective_property p dep K N) : D p K I Q ∈ uniform_projective_property p dep K N := by
  refine mem_weighted_submodule_iff_support.mpr fun a ha => ?_
  have h1 := mem_weighted_submodule_iff_support.mp (derivative_mem_weight_filtration I h) a ha
  have h2 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I := degree_nonneg_of_effective (fun _ => zero_le_one) I
  linarith

theorem derivation_eq_zero_of_uniform_bound {N : ℝ} {I : Mat_100 dep} (hI : N < finrank_adjoin_le_card_of_galois_labels p 1 I) {Q : Pol_101 K dep} (h : Q ∈ uniform_projective_property p dep K N) :
    D p K I Q = 0 := by
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  have h1 := mem_weighted_submodule_iff_support.mp (derivative_mem_weight_filtration I h) a ha
  have h2 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 a := degree_nonneg_of_effective (fun _ => zero_le_one) a
  linarith

variable (p dep K) in
def derivation_frame_base_change (N : ℝ) : Mat_100 dep →₀ Module.End K (uniform_projective_property p dep K N) :=
  Finsupp.ofSupportFinite (fun I => (D p K I).restrict (derivation_mem_uniform_projective I)) <|
    (finite_bounded_adjoint_span (p := p) N).subset fun I hI => by
      by_contra hlt
      exact hI (LinearMap.ext fun Q => Subtype.ext (derivation_eq_zero_of_uniform_bound (not_le.mp hlt) Q.2))

theorem derivation_frame_base_change_eq {N : ℝ} (I : Mat_100 dep) (Q : uniform_projective_property p dep K N) : (derivation_frame_base_change p dep K N I Q : Pol_101 K dep) = D p K I Q := rfl

theorem derivation_frame_pow_apply {N : ℝ} (I : Mat_100 dep) (k : ℕ) (Q : uniform_projective_property p dep K N) :
    ((derivation_frame_base_change p dep K N I ^ k) Q : Pol_101 K dep) = (D p K I ^ k) Q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, derivation_frame_base_change_eq, ih]

theorem atlas_hypotheses_base_change {N : ℝ} (y : WittCoordinateLift p ι K) (Q : uniform_projective_property p dep K N) :
    (val (derivation_frame_base_change p dep K N) y Q : Pol_101 K dep) = trdeg_of_independent_coordinate_polynomials dep K y Q := by
  have hs : (eventually_distance_bound_of_rationality p dep K (Q : Pol_101 K dep)).support ⊆ (derivation_frame_base_change p dep K N).support := fun I hI => by
    rw [mem_support_iff, ← derivation_eq_sum_pderiv_1, ← derivation_frame_base_change_eq] at hI
    exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h]; rfl)
  rw [trdeg_of_independent_coordinate_polynomials, add_comm, exists_eval_sub_eq_sum _ _ _ hs, val, Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [eval_elimination_coordinate, ← algebraMap_eq, eval_monomial_base_change, LinearMap.smul_apply, Submodule.coe_smul, derivation_frame_base_change_eq, mul_comm,
    Algebra.smul_def]

theorem periodic_derivation_frame (N : ℝ) : PeriodicSubmodule p K (derivation_frame_base_change p dep K N) where
  zero := LinearMap.ext fun Q => Subtype.ext (by rw [derivation_frame_base_change_eq, degree_zero_1]; rfl)
  add y y' := LinearMap.ext fun Q => Subtype.ext (by rw [Module.End.mul_apply, atlas_hypotheses_base_change, atlas_hypotheses_base_change, atlas_hypotheses_base_change, period_uniformization_add])

omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] in
theorem exists_uniform_projective_bound (Q : Pol_101 K dep) : ∃ N : ℝ, Q ∈ uniform_projective_property p dep K N := by
  obtain ⟨M, hM⟩ := (Q.support.image (finrank_adjoin_le_card_of_galois_labels p 1)).bddAbove
  refine ⟨M + 1, fun a ha => ?_⟩
  have : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ M := hM (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
  exact lt_of_le_of_lt this (lt_add_one M)

end regular

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialSLRepresentation
