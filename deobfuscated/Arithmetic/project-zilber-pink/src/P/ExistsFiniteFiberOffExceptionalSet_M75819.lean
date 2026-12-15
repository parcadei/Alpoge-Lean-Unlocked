import P.PowerBasisDifferentBound_M63508
import P.TensorMapOfPureTensorFormula_M63722
import P.LiftUniqueOfJacobian_M76406

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralExtensions.M
open Matrix finite_scale_index.fib_100 finite_scale_index.Z.Ari_100 Filter Topology
open MvPolynomial (eval X zeroLocus vanishingIdeal eval_X eval_C aeval)
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators Alg_100 FilteredMatrixExpansion)

section
variable {ι A : Type} [Fintype ι]
lemma hypersurface_subset_closure {E : Set (ι → ℂ)} (h : ∀ e ∈ E, ∃ h, eval e h ≠ 0 ∧ ∀ z, hypersurface_coefficient_family E z → eval z h ≠ 0 → z ∈ E) {z : ι → ℂ} (hz : hypersurface_coefficient_family E z) :
    z ∈ closure E := by
  have pr : ∀ y : ι → ℂ, (RingHom.ker (eval y)).IsPrime := fun y => RingHom.ker_isPrime _
  obtain ⟨P, p1, p2⟩ := Ideal.exists_minimalPrimes_le (I := vanishingIdeal ℂ E) (J := RingHom.ker (eval z)) fun p u => hz p u
  obtain ⟨g, g1, g2⟩ := Z.A.exists_separator_of_minimal_prime p1
  obtain ⟨e, e1, e2⟩ : ∃ e ∈ E, eval e g ≠ 0 := by
    by_contra! w
    exact g1 (p1.1.2 w)
  obtain ⟨f, f1, f2⟩ := h e e1
  exact closure_mono (fun y u => f2 y (fun Q q => u.1 Q (p1.1.2 q)) u.2)
    (Z.A.denominator_eq_one_of_valuation p1.1.1 (fun w => f1 (g2 _ (pr e) (fun _ u => u e e1) e2 w)) fun _ u => p2 u)
omit [Fintype ι] in
lemma tendsto_abs_eval_sub {K : Type} [Field K] (ν : AbsoluteValue K ℝ) {l : Filter A} {e : A → ι → K} {z : ι → K}
    (h : ∀ i, Tendsto (fun a => ν (e a i - z i)) l (𝓝 0)) (P : MvPolynomial ι K) :
    Tendsto (fun a => ν (eval (e a) P - eval z P)) l (𝓝 0) := by
  letI := ν.toNormedField
  exact tendsto_iff_norm_sub_tendsto_zero.1 ((P.continuous_eval.tendsto z).comp
    (tendsto_pi_nhds.2 fun i => tendsto_iff_norm_sub_tendsto_zero.2 (h i)))
lemma uniform_bound_of_projective_generators (ν : AbsoluteValue ℂ ℝ) (𝒰 : Ultrafilter A) {e : A → ι → ℂ} (b : ∀ i, ∃ B, ∀ᶠ a in (𝒰 : Filter A), ν (e a i) ≤ B)
    {F : Set (ι → ℂ)} (f : F.Finite) (h : ∀ z, (∀ P, Tendsto (fun a => ν (eval (e a) P)) 𝒰 (𝓝 0) → eval z P = 0) → z ∈ F) :
    ∃ z ∈ F, ∀ i, Tendsto (fun a => ν (e a i - z i)) 𝒰 (𝓝 0) := by
  have norm_sq_mul_pow_le_sum_of_squares : ∀ P, ∃ B, ∀ᶠ a in (𝒰 : Filter A), ν (eval (e a) P) ≤ B := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨ν c, .of_forall fun a => by rw [eval_C]⟩
    | add P Q p q =>
      obtain ⟨⟨B, p⟩, B', q⟩ := p, q
      exact ⟨B + B', (p.and q).mono fun a k => by rw [map_add]; exact (ν.add_le _ _).trans (add_le_add k.1 k.2)⟩
    | mul_X P i p =>
      obtain ⟨⟨B, p⟩, B', q⟩ := p, b i
      exact ⟨B * B', (p.and q).mono fun a k => by
        rw [map_mul (eval _), eval_X, map_mul]; exact mul_le_mul k.1 k.2 (ν.nonneg _) ((ν.nonneg _).trans k.1)⟩
  have sq : ∀ P Q (B : ℝ), (∀ᶠ a in (𝒰 : Filter A), ν (eval (e a) P) ≤ B * ν (eval (e a) Q)) →
      Tendsto (fun a => ν (eval (e a) Q)) 𝒰 (𝓝 0) → Tendsto (fun a => ν (eval (e a) P)) 𝒰 (𝓝 0) := fun P Q B k t =>
    squeeze_zero' (.of_forall fun _ => ν.nonneg _) k (mul_zero B ▸ t.const_mul B)
  let J : Ideal (MvPolynomial ι ℂ) := ⟨⟨⟨{P | Tendsto (fun a => ν (eval (e a) P)) 𝒰 (𝓝 0)}, fun p q => squeeze_zero
    (fun _ => ν.nonneg _) (fun _ => by rw [map_add]; exact ν.add_le _ _) (add_zero (0 : ℝ) ▸ Tendsto.add p q)⟩, by simp⟩,
    fun P Q => (norm_sq_mul_pow_le_sum_of_squares P).elim fun B k => sq _ Q B (k.mono fun a k => by
      rw [smul_eq_mul, map_mul (eval _), map_mul]; exact mul_le_mul_of_nonneg_right k (ν.nonneg _))⟩
  have o : 1 ∉ J := fun k : Tendsto _ _ _ => by simp at k
  have pr : J.IsPrime := ⟨(Ideal.ne_top_iff_one J).2 o, fun {P Q} k => or_iff_not_imp_left.2 fun n => by
    obtain ⟨δ, d, n⟩ : ∃ δ > 0, ¬ ∀ᶠ a in (𝒰 : Filter A), ν (eval (e a) P) < δ := by
      by_contra! w
      exact n (tendsto_order.2 ⟨fun _ c => .of_forall fun _ => c.trans_le (ν.nonneg _), w⟩)
    exact sq Q _ δ⁻¹ ((Ultrafilter.eventually_not.2 n).mono fun a c => by
      rw [map_mul (eval _), map_mul, le_inv_mul_iff₀ d]; exact mul_le_mul_of_nonneg_right (not_lt.1 c) (ν.nonneg _)) k⟩
  obtain ⟨z, m, le⟩ := (pr.inf_le' (s := f.toFinset) (f := fun z => RingHom.ker (eval z))).1 fun P k => Z.A.aeval_eq_zero_of_vanishing pr o fun y hy _ =>
    Finset.inf_le (f := fun z => RingHom.ker (eval z)) (f.mem_toFinset.2 (h y hy)) k
  refine ⟨z, f.mem_toFinset.1 m, fun i => ?_⟩
  have : Tendsto _ _ _ := le (show X i - MvPolynomial.C (z i) ∈ RingHom.ker (eval z) by simp)
  simpa only [map_sub, eval_X, eval_C] using this
lemma algebraic_relation_of_cofinite_specializations {B : Type} (𝒰 : Ultrafilter A) {f : A → B} {S : Set B} (h : S.Finite) (m : ∀ a, f a ∈ S) :
    ∃ a₀, ∀ᶠ a in (𝒰 : Filter A), f a = f a₀ := by
  obtain ⟨b, -, k⟩ := (𝒰.eventually_exists_mem_iff (P := fun b a => f a = b) h).1 (.of_forall fun a => ⟨_, m a, rfl⟩)
  obtain ⟨a, rfl⟩ := k.exists
  exact ⟨a, k⟩
lemma algebraic_mem_valuation_subring {V : ValuationSubring ℂ} (h : ∀ q : ℚ, (q : ℂ) ∈ V) {a : ℂ} (m : IsAlgebraic ℚ a) : a ∈ V :=
  (IsIntegrallyClosed.isIntegral_iff.1 (m.isIntegral.map_of_comp_eq (T := V) ((algebraMap ℚ ℂ).codRestrict V h) (RingHom.id ℂ)
    rfl)).elim fun b e => (show b.1 = a from e) ▸ b.2
lemma mem_of_same_polynomial_relations {V : ValuationSubring ℂ} {s : V.toSubring →+* ℂ} (f : valuation_specialization_1 s) (h : ∀ q : ℚ, (q : ℂ) ∈ V) (ξ : ι → V.toSubring) {P}
    (k : ∀ τ : InvariantTensorStabilizer, (∀ a ∈ Alg_100, τ a = a) → eval (fun j => τ (ξ j)) P = 0) : eval (fun j => s (ξ j)) P = 0 := by
  refine Z.mem_algebraic_locus_iff_1.2 (fun Q q => ?_) P (Z.A.tensor_map_valuation_extension_condition_holds ι _ P k)
  let φ : Alg_100 →+* V.toSubring := (algebraMap Alg_100 ℂ).codRestrict _ fun a => algebraic_mem_valuation_subring h (Z.A.algebraic_number_map_is_algebraic a)
  have e := MvPolynomial.eval₂_comp_left s φ ξ Q
  rw [show MvPolynomial.eval₂ φ ξ Q = 0 from Subtype.ext ((MvPolynomial.eval₂_comp_left V.toSubring.subtype φ ξ Q).trans q), map_zero,
    show s.comp φ = algebraMap Alg_100 ℂ from RingHom.ext fun a => f _ (Z.A.algebraic_number_map_is_algebraic a)] at e
  exact e.symm
end

variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {σ τ : InvariantTensorStabilizer} {x x' y y' : complex_coordinate_condition D.n ℝ} {u w : ℕ → transform_compatible D.n ℤ} {M : ℕ} {c₀ : Fin (C.r M)} {c₁ : Fin (C.r 3)}
variable (c₀ c₁) in
def decode_assignment : Set (Fin (C.r M) ⊕ Fin (C.r 3) → ℂ) :=
  {e | ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ C.θ 3 x c₁ ≠ 0 ∧ e = Sum.elim (exists_intermediate_field_with_indep_generators (C.θ M) c₀ x) (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ x)}
section
variable (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M)
include M0 lie_word_functional_list
lemma sta_101 (m : C.GaloisLevelCompatibility σ y y' u) (c₀ : Fin (C.r M)) : ∃ P : Fin (C.r M) → MvPolynomial (Fin (C.r M) ⊕ Fin (C.r M)) ℂ,
    ∀ τ : InvariantTensorStabilizer, τ (C.ζ M) = σ (C.ζ M) → ∀ x ∈ D.X, C.θ M x c₀ ≠ 0 → ((∀ k, eval (Sum.elim (fun i => τ (exists_intermediate_field_with_indep_generators (C.θ M) c₀ x i))
      (exists_intermediate_field_with_indep_generators (C.θ M) c₀ x)) (P k) = 0) ↔ (graded_matrix_ring C).conjugate_orbit_condition τ u M x x) := by
  obtain ⟨A, a, h⟩ := C.lin M σ y y' u M0 lie_word_functional_list m
  obtain ⟨u', -, i⟩ := C.inv _ _ _ _ m
  refine ⟨fun k => ∑ l, MvPolynomial.C (A k l) * X (.inr l) - (∑ l, MvPolynomial.C (A c₀ l) * X (.inr l)) * X (.inl k),
    fun τ z x hx n => ?_⟩
  have ex := C.ex M (τ.trans σ.symm) M0 lie_word_functional_list (σ.symm_apply_eq.2 z)
  obtain ⟨x₂, t, m₁, t1⟩ := ex.1 x hx
  obtain ⟨-, h₂, s, s0, e₂⟩ := ex.2 _ _ _ m₁ t1
  obtain ⟨x₃, v, m₂, v1⟩ := (h x₂ h₂).1
  obtain ⟨s', s1, e₃⟩ := (h x₂ h₂).2 _ _ m₂ v1
  have m₃ := C.mul _ _ _ _ _ _ _ m₁ m₂
  rw [show (τ.trans σ.symm).trans σ = τ from RingEquiv.ext fun _ => σ.apply_symm_apply _] at m₃
  have c₃ : ConjugatePeriodLattice M (v M * t M) (u M) := mul_one (u M) ▸ conjugate_period_lattice_mul v1 t1
  have h₃ := (C.wf _ _ _ _ m₃).2.1
  have n' := (map_ne_zero τ).2 n
  obtain ⟨r, tendsto_inv_pow_at_top_zero, e⟩ : ∃ r : ℂ, r ≠ 0 ∧ A *ᵥ C.θ M x₃ = r • fun i => τ (exists_intermediate_field_with_indep_generators (C.θ M) c₀ x i) :=
    ⟨s' * σ s * τ (C.θ M x c₀), mul_ne_zero (mul_ne_zero s1 ((map_ne_zero σ).2 s0)) n', e₃.trans (funext fun i => by
      simp only [e₂, Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.trans_apply, RingEquiv.apply_symm_apply, exists_intermediate_field_with_indep_generators, map_div₀]
      field_simp)⟩
  simp only [map_sub, map_sum, map_mul, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr, sub_eq_zero]
  refine Iff.trans (b := HomogeneousEliminationData (C.θ M x₃) (C.θ M x)) ⟨fun k => ?_, fun ⟨q, _, k⟩ => ?_⟩ (((C.base M M0 lie_word_functional_list).1.sep _ h₃ _ hx).trans
    ⟨fun ⟨β, g, k⟩ => ⟨_, by simpa only [← k] using ((local_matrix_mul_vec_mem D (graded_matrix_ring C) _ _ _ _ m₃).2.2.1 β (generated_le_of_subset lie_word_functional_list g)).1,
      one_mul (u M) ▸ conjugate_period_lattice_mul (exists_entry_sub_one_eq_mul g) c₃⟩, fun k => ?_⟩)
  · have q : exists_intermediate_field_with_indep_generators (C.θ M) c₀ x = ((A *ᵥ exists_intermediate_field_with_indep_generators (C.θ M) c₀ x) c₀ / r) • C.θ M x₃ :=
      mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det A).2 a.isUnit) (by
        rw [mulVec_smul, e, smul_smul, div_mul_cancel₀ _ tendsto_inv_pow_at_top_zero]; exact funext k)
    generalize (A *ᵥ exists_intermediate_field_with_indep_generators (C.θ M) c₀ x) c₀ / r = b at q
    rw [div_eq_of_sub_lt_inv_sq, inv_smul_eq_iff₀ n, smul_smul] at q
    exact ⟨_, left_ne_zero_of_mul ((congrFun q c₀).symm.trans_ne n), q⟩
  · have q : A *ᵥ exists_intermediate_field_with_indep_generators (C.θ M) c₀ x = ((C.θ M x c₀)⁻¹ * q * r) • fun i => τ (exists_intermediate_field_with_indep_generators (C.θ M) c₀ x i) := by
      rw [mul_smul, mul_smul, ← e, ← mulVec_smul, ← k, ← mulVec_smul, div_eq_of_sub_lt_inv_sq]
    exact fun l => (congrFun q l).trans (congrArg (· * _) ((congrFun q c₀).trans (by
      rw [Pi.smul_apply, exists_intermediate_field_with_indep_generators, div_self n, map_one, smul_eq_mul, mul_one])).symm)
  obtain ⟨β, g, _, rfl, k⟩ := (graded_matrix_ring C).iterate_relation_mem_of_map M0 lie_word_functional_list (reverse_mul_congruent_one (i M M0)) ⟨_, m₃, c₃⟩ k ⟨1, one_mem _, x, rfl, (analytic_on_complex_ball.P.one_matrix_action x).symm⟩
  exact ⟨β, g, k⟩
lemma exists_alg_equiv_of_fixed_values (h : ∀ a ∈ Alg_100, τ a = a) (m : x ∈ D.X) :
    ∃ x' t, C.GaloisLevelCompatibility τ x x' t ∧ ConjugatePeriodLattice M (t M) 1 ∧ FilteredMatrixExpansion D.X (C.θ M) τ x x' ∧ FilteredMatrixExpansion D.X (C.θ 3) τ x x' := by
  have ex := C.ex M τ M0 lie_word_functional_list (h _ (zeta_mem_algebraic_numbers C M0 lie_word_functional_list))
  obtain ⟨x', t, shifted_commutator_sandwich_eq_zero, mul_106⟩ := ex.1 x m
  exact ⟨x', t, shifted_commutator_sandwich_eq_zero, mul_106, ex.2 _ _ _ shifted_commutator_sandwich_eq_zero mul_106,
    (C.ex 3 τ three_pos dvd_rfl (h _ (zeta_mem_algebraic_numbers C three_pos dvd_rfl))).2 _ _ _ shifted_commutator_sandwich_eq_zero (C.wf _ _ _ _ shifted_commutator_sandwich_eq_zero).2.2.1⟩
lemma exi_113 (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) {z} (h : hypersurface_coefficient_family (decode_assignment c₀ c₁) z) (m : y ∈ D.X) (n : C.θ 3 y c₁ ≠ 0) (e : z ∘ .inr = exists_intermediate_field_with_indep_generators (C.θ 3) c₁ y) :
    ∃ γ ∈ D.norm_kronecker_eq_mul 3, C.θ M (arithmeticAction_1 γ y) c₀ ≠ 0 ∧ exists_intermediate_field_with_indep_generators (C.θ M) c₀ (arithmeticAction_1 γ y) = z ∘ .inl := by
  obtain ⟨c, -⟩ := matrix_reduction_of_auxiliary_bounds D
  have B := (C.base M M0 lie_word_functional_list).1
  obtain ⟨𝒰, hE, le⟩ := mem_closure_iff_ultrafilter.1 (hypersurface_subset_closure (by
    rintro _ ⟨x, m, n, n', rfl⟩
    obtain ⟨S, s1, s2⟩ := B.model.exists_bounded_eliminant_of_invariant_family x m
    refine ⟨(∏ i ∈ S, X (.inl i)) * X (.inr c₁), ?_, fun z hz h => ?_⟩
    · simp only [map_mul, map_prod, eval_X]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i w => div_ne_zero (Finset.prod_ne_zero_iff.1 s2 i w) n) (div_ne_zero n' n')
    simp only [map_mul, map_prod, eval_X] at h
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := exists_point_of_nonvanishing_product B (hz.map .inl (by rintro _ ⟨x, m, n, -, rfl⟩; exact ⟨x, m, n, rfl⟩)) ⟨_, s1, left_ne_zero_of_mul h⟩
    have distinguished_value_2 := (exists_extension_of_frame cn c ordered_family_iso_one (fun γ g => ⟨γ, generated_le_of_subset lie_word_functional_list g, (one_mul _).trans (mul_one _).symm⟩) C M0 lie_word_functional_list (a := c₁)
      (hz.map id (by rintro _ ⟨x, m, n, -, rfl⟩; exact ⟨x, m, n, rfl, congrArg (exists_intermediate_field_with_indep_generators (C.θ 3) c₁) (one_action_eq x).symm⟩)) mixed_anticommutator_eq_scaled_delta y2 h_le_4472).trans
      (congrArg _ (one_action_eq y))
    exact ⟨y, mixed_anticommutator_eq_scaled_delta, y2, (div_ne_zero_iff.1 ((congrFun distinguished_value_2 c₁).symm.trans_ne (right_ne_zero_of_mul h))).1, by
      rw [← h_le_4472, ← distinguished_value_2]; exact (Sum.elim_comp_inl_inr z).symm⟩) h)
  obtain ⟨q, hq⟩ := Eventually.choice (l := 𝒰.toFilter) (r := fun e x => x ∈ D.X ∧ C.θ M x c₀ ≠ 0 ∧ C.θ 3 x c₁ ≠ 0 ∧
    e = Sum.elim (exists_intermediate_field_with_indep_generators (C.θ M) c₀ x) (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ x)) hE
  have t := tendsto_pi_nhds.1 (tendsto_id'.2 le)
  obtain ⟨T, t1, t2⟩ := (def_100 C).model.exists_bounded_eliminant_of_invariant_family y m
  obtain ⟨g, x, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2, h_loc_9460⟩ := exists_matrix_family_of_nonzero_product c (def_100 C) three_pos 𝒰 (z := q) (u := z ∘ .inr) (hq.mono fun _ a => ⟨a.1, a.2.2.1⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inr i)).congr' (hq.mono fun _ a => congrArg (· ∘ Sum.inr) a.2.2.2)) t1
    (e ▸ Finset.prod_ne_zero_iff.2 fun i w => div_ne_zero (Finset.prod_ne_zero_iff.1 t2 i w) n)
  obtain ⟨δ, d, rfl⟩ := ((def_100 C).sep _ m _ mixed_anticommutator_eq_scaled_delta).1 (homogeneous_elimination_of_weighted_matrix n distinguished_value_2 (congrFun (h_loc_9460.trans e)))
  obtain ⟨β, evr_100, blm_100⟩ := exists_multiple_of_eigenvalue_mem M0 𝒰 (g := fun e => (g e)⁻¹) (y2.mono fun _ => inv_mem)
  refine ⟨β * δ, mul_mem evr_100 d, ?_⟩
  rw [analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply]
  refine hypersurface_function_comparison c B (rescaled_vector_mem evr_100 mixed_anticommutator_eq_scaled_delta) (tendsto_arithmetic_action evr_100 h_le_4472) (x := q) ((hq.and blm_100).mono fun e a => ⟨a.1.2.1, ?_⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inl i)).congr' (hq.mono fun _ a => congrArg (· ∘ Sum.inl) a.2.2.2))
  have := elimination_data_of_arithmetic_action B a.2 a.1.1
  rwa [inv_inv, analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply] at this
lemma weight_parity_transform (m : y ∈ D.X) : ((fun γ => exists_intermediate_field_with_indep_generators (C.θ M) c₀ (arithmeticAction_1 γ y)) '' D.norm_kronecker_eq_mul 3).Finite := by
  have := NeZero.mk M0.ne'
  refine (Set.finite_range fun B => exists_intermediate_field_with_indep_generators (C.θ M) c₀ (arithmeticAction_1 (Classical.epsilon fun γ => γ ∈ D.norm_kronecker_eq_mul 3 ∧ sum_mul_vec_smul M γ.1 = B) y)).subset ?_
  rintro _ ⟨γ, g, rfl⟩
  obtain ⟨b, e⟩ := Classical.epsilon_spec (p := fun β => β ∈ D.norm_kronecker_eq_mul 3 ∧ sum_mul_vec_smul M β.1 = sum_mul_vec_smul M γ.1) ⟨γ, g, rfl⟩
  have := projective_ratio_map (c₀ := c₀) (elimination_data_of_arithmetic_action (C.base M M0 lie_word_functional_list).1 ((mem_congruence_image_iff b g).2 (local_conjugacy_of_period_lattice.2 e)) (rescaled_vector_mem g m))
  rw [← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, inv_mul_cancel_right] at this
  exact ⟨_, this⟩
end

lemma different_bound_of_generator {p n : ℕ} [Fact p.Prime] (g : ℕ → Fin n → Fin n → ℤ_[p]) : ∃ G : transform_compatible n ℤ_[p], ∀ j, ∃ i ≥ j, pow_100 j (of (g i)) = pow_100 j G := by
  obtain ⟨G, -, φ, m, t⟩ := isCompact_univ.tendsto_subseq fun i => Set.mem_univ (g i)
  refine ⟨G, fun j => ?_⟩
  obtain ⟨i, a, b⟩ := ((eventually_ge_atTop j).and ((tendsto_iff_norm_sub_tendsto_zero.1 t).eventually_le_const
    (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-j : ℤ)))).exists
  exact ⟨φ i, a.trans (m.id_le i), congruent_iff_norm_sub_le.2 fun k k' => ((norm_le_pi_norm _ k').trans (norm_le_pi_norm (g (φ i) - G) k)).trans b⟩

theorem submodule_bound_of_analytic_estimates (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) : theta_intermediate_polynomial_condition := fun D C p _ V s y y' i r f q m m' h => by
  suffices H : ∀ j, ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∀ (σ σ' : InvariantTensorStabilizer) (a a' : transform_compatible D.n ℤ_[p]), (∀ z, σ z ∈ V ↔ z ∈ V) →
      (∀ z z' : V.toSubring, σ z = z' → σ' (s z) = s z') → CompatibleLevelCorrespondences C σ y y a → CompatibleLevelCorrespondences C σ' y' y' a' → pow_100 j (a' * residue_factors_through_zmod γ.1) = pow_100 j (residue_factors_through_zmod γ.1 * a) by
    choose γ g H using H
    obtain ⟨G, k⟩ := different_bound_of_generator fun j => residue_factors_through_zmod (p := p) (γ j).1
    refine ⟨G, fun j => (k j).elim fun i e => ⟨γ i, g i, entry_congruence_iff_reduction_eq.2 e.2.symm⟩, fun σ σ' a a' a1 a2 a3 le_one_sub_inv_mul => matrix_eq_of_mul_vec_eq_2 fun j => ?_⟩
    obtain ⟨i, l, e⟩ := k j
    rw [map_mul, map_mul, ← e, ← map_mul, ← map_mul]
    exact different_bound_eq_of_congruence l (H i σ σ' a a' a1 a2 a3 le_one_sub_inv_mul)
  intro j
  have M0 := exists_uniform_theta_exponent (p := p) (j := j)
  have lie_word_functional_list := dvd_mul_right 3 (p ^ j)
  have n : C.θ 3 y i ≠ 0 := fun z => (def_100 C).model.ne y m (funext fun k => by rw [(h k).1, z, mul_zero]; rfl)
  have n' : C.θ 3 y' i ≠ 0 := fun z => (def_100 C).model.ne y' m' (funext fun k => by rw [(h k).2, z, mul_zero]; rfl)
  obtain ⟨c₀, n0, b⟩ := valuation_le_of_norm_identity V ((C.base _ M0 lie_word_functional_list).1.model.ne y m)
  obtain ⟨γ, g, n1, e⟩ := exi_113 (c₀ := c₀) M0 lie_word_functional_list cn matrix_reduction_of_auxiliary_bounds (z := fun l => s (Sum.elim (fun k => ⟨_, b k⟩) r l)) (fun P k => mem_of_same_polynomial_relations f q _ fun τ t => by
    obtain ⟨x, _, -, -, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := exists_alg_equiv_of_fixed_values (C := C) M0 lie_word_functional_list t m
    exact k _ ⟨x, derivation_coordinate_eq_sum.2.1, (eq_zero_of_all_conjugates_killed derivation_coordinate_eq_sum _).2 n0, (eq_zero_of_all_conjugates_killed deriv_eq_sub_base_value _).2 n, funext (Sum.rec (filtered_expansion_entries derivation_coordinate_eq_sum c₀) fun l =>
      (congrArg τ (eq_div_of_mul_eq n (h l).1.symm)).trans (filtered_expansion_entries deriv_eq_sub_base_value i l))⟩) m' n' (funext fun l => eq_div_of_mul_eq n' (h l).2.symm)
  refine ⟨γ⁻¹, inv_mem g, fun σ σ' a a' a1 a2 a3 le_one_sub_inv_mul => ?_⟩
  obtain ⟨u, k, -⟩ := id a3
  obtain ⟨P, hP⟩ := sta_101 M0 lie_word_functional_list k c₀
  have z0 := (C.base _ M0 lie_word_functional_list).2
  have map_zeta_ratio_inv_action : IsAlgebraic ℚ (σ (C.ζ (3 * p ^ j))) := z0.algHom σ.toRingHom.toRatAlgHom
  obtain ⟨v, v1, v2⟩ := (hP σ' ((congrArg σ' (f ⟨_, algebraic_mem_valuation_subring q z0⟩ z0).symm).trans ((a2 _ ⟨_, algebraic_mem_valuation_subring q map_zeta_ratio_inv_action⟩ rfl).trans (f _ map_zeta_ratio_inv_action))) _
    (rescaled_vector_mem g m') n1).1 fun l => by
      refine Eq.trans (congrArg (eval · _) (funext ?_)) (mem_of_same_polynomial_relations f q (Sum.elim (fun k => ⟨_, (a1 _).2 (b k)⟩) fun k => ⟨_, b k⟩) fun τ t => ?_)
      · exact Sum.rec (fun k => (congrArg σ' (congrFun e k)).trans (a2 _ _ rfl)) (congrFun e)
      obtain ⟨x, w, tez_100, twm_100, derivation_coordinate_eq_sum, -⟩ := exists_alg_equiv_of_fixed_values (C := C) M0 lie_word_functional_list t m
      obtain ⟨w', analytic_tensor_entry, invariant_period_coefficient⟩ := C.inv _ _ _ _ tez_100
      refine Eq.trans (congrArg (eval · _) (funext ?_)) ((hP ((τ.symm.trans σ).trans τ) ((congrArg (fun z => τ (σ z))
        (τ.symm_apply_eq.2 (t _ (zeta_mem_algebraic_numbers C M0 lie_word_functional_list)).symm)).trans (t _ (mem_algebraicClosure_iff.2 map_zeta_ratio_inv_action))) x derivation_coordinate_eq_sum.2.1 ((eq_zero_of_all_conjugates_killed derivation_coordinate_eq_sum _).2 n0)).2
        ⟨_, C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ analytic_tensor_entry k) tez_100, ?_⟩ l)
      · exact Sum.rec (fun k => congrArg (fun z => τ (σ z)) (τ.symm_apply_eq.2 (filtered_expansion_entries derivation_coordinate_eq_sum c₀ k).symm).symm) (filtered_expansion_entries derivation_coordinate_eq_sum c₀)
      have := conjugate_period_lattice_trans (is_symm_congr (conjugate_period_lattice_mul conjugate_period_lattice_refl twm_100)) (invariant_period_coefficient _ M0)
      rw [mul_one] at this
      simpa only [one_mul, mul_one] using conjugate_period_lattice_mul twm_100 (conjugate_period_lattice_mul (conjugate_period_lattice_refl (A := u (3 * p ^ j))) this)
  have iterate_two_pow_le_ack := level_correspondence_conjugate g le_one_sub_inv_mul
  rw [map_mul _ _ a, level_reduction_eq_of_congruence a3 k M0 (dvd_mul_left _ _) conjugate_period_lattice_refl, ← level_reduction_eq_of_congruence iterate_two_pow_le_ack v1 M0 (dvd_mul_left _ _) v2, ← map_mul, ← mul_assoc,
    ← map_mul, γ.inv_mul, map_one, one_mul]

theorem polynomial_valuation_of_continuity (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) : valuative_polynomial_condition_1 := fun D C p _ v y i η m n eta_pos => by
  by_contra! H
  choose x x1 deformed_anticommutator H using fun k : ℕ => H _ (Nat.one_div_pos_of_nat (n := k))
  obtain ⟨j, hj⟩ := exists_level_controlling_entry_distances (p := p) (n := D.n) eta_pos
  have M0 := exists_uniform_theta_exponent (p := p) (j := j)
  have lie_word_functional_list := dvd_mul_right 3 (p ^ j)
  have d := dvd_mul_left (p ^ j) 3
  generalize 3 * p ^ j = M at M0 lie_word_functional_list d
  have := NeZero.mk M0.ne'
  have B := C.base M M0 lie_word_functional_list
  have homogeneous_relation_matrix : ∀ k, ∃ c, C.θ M (x k) c ≠ 0 ∧ ∀ l, v.ν (exists_intermediate_field_with_indep_generators (C.θ M) c (x k) l) ≤ 1 := fun k => by
    obtain ⟨c', n'⟩ := Function.ne_iff.1 (B.1.model.ne _ (x1 k))
    have : Nonempty (Fin (C.r M)) := ⟨c'⟩
    obtain ⟨c, h⟩ := Finite.exists_max fun c => v.ν (C.θ M (x k) c)
    exact ⟨c, v.ν.pos_iff.1 ((v.ν.pos n').trans_le (h c')), fun l => (map_div₀ v.ν _ _).trans_le (div_le_one_of_le₀ (h l) (v.ν.nonneg _))⟩
  obtain ⟨c₀, h0⟩ := (hyperfilter ℕ).eventually_exists_iff.1 (.of_forall homogeneous_relation_matrix)
  have o : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => div_le_one_of_le₀ (le_add_of_nonneg_left k.cast_nonneg) (by positivity)
  have n' : ∀ k, C.θ 3 (x k) i ≠ 0 := fun k z => ((deformed_anticommutator k i).trans_le (o k)).ne (by rw [z, div_self n]; simp)
  obtain ⟨_, ⟨_, ⟨γ, g, rfl⟩, rfl⟩, t⟩ := uniform_bound_of_projective_generators v.ν (hyperfilter ℕ) (e := fun k => Sum.elim (exists_intermediate_field_with_indep_generators (C.θ M) c₀ (x k)) (exists_intermediate_field_with_indep_generators (C.θ 3) i (x k)))
    (Sum.rec (fun l => ⟨1, h0.mono fun k a => a.2 l⟩) fun l => ⟨_, .of_forall fun k => sub_le_iff_le_add.1
      ((v.ν.le_sub _ _).trans ((deformed_anticommutator k l).le.trans (o k)))⟩) ((weight_parity_transform (c₀ := c₀) M0 lie_word_functional_list m).image (Sum.elim · (exists_intermediate_field_with_indep_generators (C.θ 3) i y))) fun z hz => by
      have e : z ∘ .inr = exists_intermediate_field_with_indep_generators (C.θ 3) i y := funext fun l => sub_eq_zero.1 (by
        have := hz (X (.inr l) - MvPolynomial.C (exists_intermediate_field_with_indep_generators (C.θ 3) i y l))
        simp only [map_sub, eval_X, eval_C] at this
        exact this (squeeze_zero (fun _ => v.ν.nonneg _) (fun k => (deformed_anticommutator k l).le)
          (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)))
      obtain ⟨γ, g, -, e'⟩ := exi_113 (c₀ := c₀) M0 lie_word_functional_list cn matrix_reduction_of_auxiliary_bounds (fun P k => hz P (tendsto_const_nhds.congr' (h0.mono fun l a =>
        (v.ν.eq_zero.2 (k _ ⟨_, x1 l, a.1, n' l, rfl⟩)).symm))) m n e
      exact ⟨_, ⟨γ, g, e'⟩, e ▸ Sum.elim_comp_inl_inr z⟩
  have n1 : C.θ M (arithmeticAction_1 γ y) c₀ ≠ 0 := fun z => one_ne_zero (tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (t (.inl c₀))
    (h0.mono fun k a => by simp [exists_intermediate_field_with_indep_generators, z, a.1]))
  choose σ a a' s1 s2 mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos using fun k => H k _ (inv_mem g)
  have det_102 := fun k => level_correspondence_conjugate g (s2 k)
  have dominates_ackermann_of_graded_generators := fun k => level_correspondence_conjugate g (mul_vec_eq_zero_of_det_ne_zero k)
  simp only [← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, mul_inv_cancel, analytic_on_complex_ball.P.one_matrix_action] at dominates_ackermann_of_graded_generators
  choose u u1 _ using id det_102
  choose w tez_100 _ using id dominates_ackermann_of_graded_generators
  obtain ⟨k₀, hk⟩ := algebraic_relation_of_cofinite_specializations (hyperfilter ℕ) (f := fun k => (σ k (C.ζ M), sum_mul_vec_smul M (u k M), sum_mul_vec_smul M (w k M)))
    (((minpoly ℚ (C.ζ M)).rootSet_finite ℂ).prod Set.finite_univ) fun k => ⟨Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero B.2.isIntegral,
      (Polynomial.aeval_algHom_apply (σ k).toRingHom.toRatAlgHom _ _).trans (by rw [minpoly.aeval, map_zero])⟩, trivial⟩
  simp only [Prod.mk.injEq] at hk
  obtain ⟨P, hP⟩ := sta_101 M0 lie_word_functional_list (tez_100 k₀) c₀
  obtain ⟨u', mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := C.inv _ _ _ _ (u1 k₀)
  obtain ⟨v', v1, v2⟩ := (hP (σ k₀) rfl _ (rescaled_vector_mem g m) n1).1 fun l => v.ν.eq_zero.1 (tendsto_nhds_unique_of_eventuallyEq
    tendsto_const_nhds (tendsto_abs_eval_sub v.ν (l := hyperfilter ℕ) (e := fun k => Sum.elim (fun l => σ k (exists_intermediate_field_with_indep_generators (C.θ M) c₀ (x k) l)) (exists_intermediate_field_with_indep_generators (C.θ M) c₀ (x k)))
      (z := Sum.elim (fun l => σ k₀ (exists_intermediate_field_with_indep_generators (C.θ M) c₀ (arithmeticAction_1 γ y) l)) (exists_intermediate_field_with_indep_generators (C.θ M) c₀ (arithmeticAction_1 γ y))) (Sum.rec (fun l => (t (.inl l)).congr'
        (hk.mono fun k e => (s1 k _).symm.trans (congrArg v.ν ((map_sub _ _ _).trans (congrArg (_ - ·) ((σ k₀).symm_apply_eq.1
          (filtered_expansion_entries ((C.ex M ((σ k).trans (σ k₀).symm) M0 lie_word_functional_list ((σ k₀).symm_apply_eq.2 e.1)).2 _ _ _ (C.mul _ _ _ _ _ _ _ (u1 k) mem_subfield_of_algebraic_sequence)
            (conjugate_period_lattice_trans (conjugate_period_lattice_mul conjugate_period_lattice_refl (local_conjugacy_of_period_lattice.2 e.2.1)) (triple_sub_one_mul_eq_zero M M0))) c₀ l))))))) fun l => t (.inl l)) (P l))
    ((hk.and h0).mono fun k e => by
      simp only [(hP (σ k) e.1.1 _ (x1 k) e.2.1).2 ⟨_, tez_100 k, local_conjugacy_of_period_lattice.2 e.1.2.2⟩ l, zero_sub, v.ν.map_neg]))
  have e := (level_reduction_eq_of_congruence (dominates_ackermann_of_graded_generators k₀) (tez_100 k₀) M0 d conjugate_period_lattice_refl).trans (level_reduction_eq_of_congruence (det_102 k₀) v1 M0 d v2).symm
  rw [map_mul, map_mul, map_mul, map_mul, ((γ.isUnit.map residue_factors_through_zmod).map (pow_100 j)).mul_right_inj, ((γ⁻¹.isUnit.map residue_factors_through_zmod).map (pow_100 j)).mul_left_inj] at e
  obtain ⟨k, k', l⟩ := determinant_product_equations_of_pos k₀
  exact (hj _ _ e k k').not_ge l

end finite_scale_index.IntegralExtensions.M
