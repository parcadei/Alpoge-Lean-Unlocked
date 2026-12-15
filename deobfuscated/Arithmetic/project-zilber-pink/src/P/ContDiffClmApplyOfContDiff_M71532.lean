import P.ExistsMultipleOfEigenvalueMem_M57127
import P.TendstoOfFlatValuationTransfer_M00576
import P.DistLeOfRareResidueError_M21189
import P.ExistsGluedResidueData_M38800

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.block_matrix_data
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A RankedValueSpace.BoundedLieFiltration IsHypersurfacePresentation
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses permutation_support_condition FiniteComparisonData PolynomialListBounds)

theorem addition_formula_derivatives {n l m : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {μ} {A : Type} [CommRing A] (G : RankedValueSpace.BoundedLieFiltration.PairedRepresentationBounds H μ A) {Γ c Γ' c' X : transform_compatible n A} {q r t : A} {u v : Fin m → A}
    {Y : Fin m → complex_coordinate_condition n A} (lw : Fin m → Fin n) (hl : ∀ j, H.wt (lw j) ⬝ᵥ μ < 0) (translated_coordinate_estimate : IsUnit (of fun i j => Y i (lw j)).det)
    (h1 : Γ' + Γ * X = ad H.L A (∑ j, u j • Y j) * Γ) (h2 : c' + c * t • X = ad H.L A (∑ j, v j • Y j) * c) (h : q • Γ = r • c)
    (f : RingBifiltration H μ Γ) (f1 : RingBifiltration H μ Γ') (f2 : RingBifiltration H μ c') (un : IsUnit (q • Γ).det) : t • u = v ∧ q • t • Γ' = r • c' := by
  have E : ad H.L A (∑ j, (t • u - v) j • Y j) * q • Γ = q • t • Γ' - r • c' := by
    have : ∑ j, (t • u - v) j • Y j = t • ∑ j, u j • Y j - ∑ j, v j • Y j := by
      simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_assoc]
    rw [this, L.ad_sub_1, L.ad_smul_of_comm_ring, sub_mul, smul_mul_assoc, mul_smul_comm, ← h1, h, mul_smul_comm, ← h2, smul_add r, ← smul_mul_assoc, ← h]
    simp only [smul_add, smul_mul_assoc, mul_smul_comm, smul_comm t q]
    abel
  have F : RingBifiltration H μ (q • t • Γ' - r • c') := fun i j k => by simp [f1 i j k, f2 i j k]
  rw [← E] at F
  have s := G.sum_mul_map_sub_sum (complex_eigenspace_factorization.1 (ring_bifiltration_of_mul_right (fun i j k => by simp [f i j k]) un.isRegular F))
  have z : t • u - v = 0 := vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 translated_coordinate_estimate) (Eq.trans (funext fun j => by_contra fun k =>
    (hl j).not_ge (s (lw j) fun z => k ((Finset.sum_apply _ _ _).symm.trans z))) (zero_vecMul _).symm)
  rw [z] at E
  exact ⟨sub_eq_zero.1 z, sub_eq_zero.1 (E.symm.trans (by simp [L.ad_zero_2]))⟩
def dual_basis_of_derivation {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (d : Derivation R A A) : DualDerivationBasis A :=
  .mk' d.toLinearMap.toAddMonoidHom.toIntLinearMap d.leibniz
theorem valuation_bound_of_canonical_data {n l m : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R] (s : A →+* B) (x : R →+* A) (u : Fin m → A)
    (Y : Fin m → complex_coordinate_condition n R) : (ad H.L A (∑ j, u j • fun r => x (Y j r))).map s = ad H.L B (∑ j, s (u j) • fun r => s.comp x (Y j r)) :=
  (map_matrix_ad s _).symm.trans (congrArg _ (funext fun r => by simp [Finset.sum_apply]))
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L N k : ℕ} {a a' : OrthogonalParitySystem e L}
  {S B A : Type} [CommRing S] [CommRing B] [CommRing A] {𝓗 : Set (transform_compatible D.n ℚ)} (ι : a.R →+* B) (ι' : a'.R →+* B) {ω : B} {ζ : e.w.V} (c : transform_compatible e.s.N B)
  (x : a.R →+* S) (x' : a'.R →+* S) (Γ : transform_compatible e.s.N S)
theorem image_kernel_factorizations {g : transform_compatible e.s.N A} : integral_matrix_polynomial_bound.RingBifiltration g ↔ RingBifiltration e.H e.μ g := forall₂_congr fun i j => imp_congr_left (by
  have := e.hH.2.2 i
  have := e.hH.2.2 j
  rw [Fin.lt_def]
  omega)
theorem value_direct_sum_ge_log_card (m : a ∈ e.𝒜 L) (h : comm_ring_condition p S) (δ : DualDerivationBasis S) (f) : δ (x f) = ∑ j, δ (x (a.t j)) * x (a.d j f) :=
  have := h.2
  let ⟨_, l⟩ := MonotoneOrbitBounds.exists_lift_of_mem e m
  SelfAdjointLieProjection.SplitInvariantFrame.value_direct_sum_ge_log_card (MonotoneOrbitBounds.affine_relations_of_lift e m l).exists_unique_adic_variable_lift (Ideal.mem_span_singleton_self (p : S)) (δ := δ.toLinearMap.toAddMonoidHom.comp x)
    (fun f g => (congrArg δ (map_mul x f g)).trans (δ.leibniz _ _)) a.dt f
variable (N k) in
def valuation_two_family_condition (s : S →+* A) (β : B →+* A) : Prop := s.comp x = β.comp ι ∧ s.comp x' = β.comp ι' ∧
  (p : A) ^ k • Γ.map s = (p : A) ^ N • c.map β ∧ IsUnit (p : A) ∧ IsUnit (s Γ.det)
variable {ι ι' c x x' Γ}
theorem con_101 (T : FiniteComparisonData a a' 𝓗 B ι ι' ω ζ k c) (G : RankedValueSpace.BoundedLieFiltration.PairedRepresentationBounds e.H e.μ a.R) (m : a ∈ e.𝒜 L) (m' : a' ∈ e.𝒜 L) (h : comm_ring_condition p S) (f : RingBifiltration e.H e.μ Γ)
    (g : BoundedLieFiltration a a' x x' Γ) (δ : DualDerivationBasis S) (i) (t : ∀ j, δ (x (a.t j)) = if i = j then 1 else 0) {s : S →+* A} {β}
    (o : valuation_two_family_condition N k ι ι' c x x' Γ s β) : ∃ (j : ℕ) (d : DualDerivationBasis B), valuation_two_family_condition N k ι ι' c x x' Γ (exists_dual_coordinate_expansion s (p ^ j) δ) (exists_dual_coordinate_expansion β 1 d) := by
  obtain ⟨j, d, d1, d2, d3⟩ := T.aev_100 i
  obtain ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction, parameter_product_le_1, cubic_threshold_le⟩ := o
  have h1 := congrArg s.mapMatrix (g (.id _) (.id _) δ)
  have h2 := congrArg β.mapMatrix d3
  rw [← e.hH.2.1, finite_scale_index.L.ad_smul_of_comm_ring] at h2
  simp only [RationalMatrixAlgebraConditions.exi_103, t, map_add, map_mul, RingHom.mapMatrix_apply, valuation_bound_of_canonical_data, exists_map_of_cone_preserving, ← ist_100] at h1 h2
  simp only [apply_ite s, map_one, map_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, def_101] at h1
  rw [← map_matrix_ad] at h2
  have translated_coordinate_estimate := a'.translated_coordinate_estimate.map (s.comp x')
  rw [RingHom.map_det] at translated_coordinate_estimate
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := addition_formula_derivatives (G.map (β.comp ι)) (Y := fun j r => s.comp x' (a'.A j r)) (fun j => (e.s.low j).1) (fun j => by
      have := e.hH.2.2 (e.s.low j).1
      rw [(e.s.low j).2] at this
      simp at this
      omega) translated_coordinate_estimate h1 h2 matrix_criterion_of_valuation_reduction (induced_homology_map f s) (fun i j l => by simp [f i j l])
    (fun i j l => by simp [image_kernel_factorizations.1 T.lie.1 i j l]) (by
      rw [det_smul]
      rw [RingHom.map_det] at cubic_threshold_le
      exact ((parameter_product_le_1.pow _).pow _).mul cubic_threshold_le)
  have bracket_quadratic_form_le := RingHom.congr_fun def_101
  have definable_formula_exists_arrays := RingHom.congr_fun ist_100
  have eva_104 := congrFun shifted_commutator_sandwich_eq_zero
  simp only [RingHom.comp_apply, Pi.smul_apply, smul_eq_mul] at bracket_quadratic_form_le definable_formula_exists_arrays eva_104
  refine ⟨j, d, RingHom.ext fun r => TrivSqZeroExt.ext ?_ ?_, RingHom.ext fun r => TrivSqZeroExt.ext ?_ ?_,
    Matrix.ext fun u v => TrivSqZeroExt.ext ?_ ?_, TrivSqZeroExt.isUnit_iff_isUnit_fst.2 parameter_product_le_1,
    TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by rwa [derivation_lift_fst])⟩
  · simp [derivation_lift_fst, bracket_quadratic_form_le]
  · simp [dual_expansion_snd, value_direct_sum_ge_log_card x m h δ r, t, d1, bracket_quadratic_form_le]
  · simp [derivation_lift_fst, definable_formula_exists_arrays]
  · simp only [RingHom.comp_apply, dual_expansion_snd, value_direct_sum_ge_log_card x' m' h δ r, d2 r, map_sum, map_mul, Finset.mul_sum, ← mul_assoc, definable_formula_exists_arrays, eva_104, one_mul, mul_comm]
  · simpa [derivation_lift_fst] using congrFun₂ matrix_criterion_of_valuation_reduction u v
  · simpa [derivation_lift_fst, dual_expansion_snd] using congrFun₂ mul_106 u v
open MvPowerSeries in
theorem analytic_simple_root_family (exists_bounded_degree_coefficients : automorphic_norm_condition_1) : polynomial_valuation_test_1 := fun D 𝒞 g _ => (lie_word_functional_of_index_bounds g.hH.1).imp fun c h => ⟨h.1, by
  rintro p _ e rfl l M scaled_observable_family a m a' m' N κ
  have := (e.integral_matrix_bound_data.phi _ a m).1
  have := a.tendsto_of_completion_fixed
  have := prime_quotient_substitution_relations a.aeval_mem_span_of_quotient_span
  have := (e.w.V.subtype.comp e.ι).charZero
  by_cases n : ∃ α₀, matrix_congruent_at_level (3 * M) (skew_adjoint_of_hermitian_contraction p α₀) κ
  swap
  · exact ⟨1, one_ne_zero, fun α _ _ _ _ _ _ _ t => (n ⟨α, t.2.1⟩).elim⟩
  obtain ⟨α₀, g⟩ := n
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ := e.integral_matrix_bound_data.tg M scaled_observable_family a m a' m' (2 * N) False α₀
  obtain ⟨P, P0, hP⟩ := map_pow_and_aeval_of_map_mul_right ι (Sum.elim (ι' ∘ a'.t) fun l : _ × _ => c l.1 l.2) (Sum.elim 1 fun _ => p ^ k) (Sum.elim 1 fun _ => p ^ (2 * N))
    (Sum.rec (fun _ => one_ne_zero) fun _ => (a.aeval_mem_span_of_quotient_span.pow k).ne_zero)
    (Sum.rec (fun l => (T.alg _ (.inl ⟨l, rfl⟩)).1) fun l => (T.alg _ (.inr ⟨l.1, l.2, rfl⟩)).1)
  refine ⟨P, P0, fun α y x x' Γ ht f fl ⟨t1, t2, E, E', o, o', t⟩ => ?_⟩
  obtain ⟨c', c1, c2⟩ := exists_scaled_common_factor (k := k) t
  obtain ⟨z, -, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, rfl⟩ := (T.homogeneous_system_of_integral_extension _ _ c').2 ⟨α, (exists_multiple_of_eigenvalue_mem (height_constant_parameter_rank_nonneg scaled_observable_family) g).2 ⟨t1, t2, False.elim⟩, y, E, E', o, o', c1⟩
  have b : valuation_two_family_condition (2 * N) k ι ι' c x x' Γ (e.w.V.subtype.comp (e.ι.comp constantCoeff)) (e.w.V.subtype.comp z) :=
    ⟨congrArg e.w.V.subtype.comp map_zeta_ratio_inv_action.symm, congrArg e.w.V.subtype.comp determinant_product_equations_of_fintype.symm, c2.symm, (Nat.cast_ne_zero.2 prod_vars_is_homogeneous.ne_zero).isUnit,
      by rw [RingHom.map_det]; exact abs_val_eq_one_of_valuation_eq_one o' t1 t⟩
  have v := @exists_computable_phase_bound e.W _ (Fin e.s.m) _ _ (fun u => ∀ (A : Type) [CommRing A] (s : _ →+* A) β, valuation_two_family_condition (2 * N) k ι ι' c x x' Γ s β → s u = 0)
    (fun u h => Subtype.ext (Subtype.ext (h ℂ _ _ b))) fun u i hu A _ s β o => by
    obtain ⟨j, d, o'⟩ := con_101 T ((h.2 p _ prod_vars_is_homogeneous l (MonotoneOrbitBounds.finsupp_weight_bound e.toHomogeneousMonomialCircuit)).2 _ _ a.tendsto_of_completion_fixed (Ideal.mem_span_singleton_self _)) m m'
      (analytic_slice_decomposition.generic_point_degree_comparison (exists_bounded_degree_coefficients.2 p e.toLoc).2.1) f fl (dual_basis_of_derivation (pderiv i)) i (fun j => by
        obtain ⟨c, h⟩ := ht j
        show pderiv i _ = _
        simp [h, pderiv_X, Pi.single_apply, eq_comm]) o
    exact (o.2.2.2.1.pow j).mul_right_eq_zero.1 ((dual_expansion_snd s _ (dual_basis_of_derivation (pderiv i)) u).symm.trans (congrArg TrivSqZeroExt.snd (hu _ _ _ o')))
  refine ⟨fun i => v fun A _ s β o => ?_, fun i j => v fun A _ s β o => ?_⟩ <;> rw [Polynomial.hom_eval₂, o.1]
  · exact hP (.inl i) A β _ (congrArg _ (RingHom.congr_fun o.2.1 _))
  · exact hP (.inr (i, j)) A β _ (by simpa using congrFun₂ o.2.2.1 i j)⟩

end finite_scale_index.period_coordinate_list.block_matrix_data
