import P.OrthogonalMatrixSplitting_M54230
import P.ScaledMulMemFiltration_M32929
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.PolynomialMatrixEvaluation_1
open Matrix Filter Topology finite_scale_index.L Polynomial

theorem linear_coeff_smul_expansion {F A ι : Type} [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A] (f : ι → A) (T : Set ι) {a : A}
    (h : a ∈ Algebra.adjoin F (f '' T)) : a ∈ Submodule.span F
      {b | ∃ w : List ι, (∀ x ∈ w, x ∈ T) ∧ w.length ≤ Module.finrank F A ∧ b = (w.map f).prod} := by
  let W := fun m => Submodule.span F {b | ∃ w : List ι, (∀ x ∈ w, x ∈ T) ∧ w.length ≤ m ∧ b = (w.map f).prod}
  have local_congruence_of_intertwining : ∀ m, W m ≤ W (m + 1) := fun m => Submodule.span_mono fun _ ⟨w, a, b, c⟩ => ⟨w, a, b.trans m.le_succ, c⟩
  have st : ∀ m, ∀ x ∈ T, ∀ b ∈ W m, f x * b ∈ W (m + 1) := fun m x hx =>
    (Submodule.span_le (p := (W (m + 1)).comap (LinearMap.mulLeft F (f x)))).2 fun _ ⟨w, a, b, c⟩ =>
      Submodule.subset_span ⟨x :: w, List.forall_mem_cons.2 ⟨hx, a⟩, Nat.succ_le_succ b, by rw [c]; simp⟩
  have o : ∀ m, 1 ∈ W m := fun m => Submodule.subset_span ⟨[], by simp, m.zero_le, rfl⟩
  have all : ∀ m, W (m + 1) ≤ W m → ∀ w : List ι, (∀ x ∈ w, x ∈ T) → (w.map f).prod ∈ W m := fun m s w => by
    induction w with
    | nil => exact fun _ => o m
    | cons x w ih => exact fun a => s (st m x (a x List.mem_cons_self) _ (ih fun y hy => a y (List.mem_cons_of_mem _ hy)))
  have P : ∀ m, W (m + 1) ≤ W m ∨ m < Module.finrank F (W (m + 1)) := fun m => by
    induction m with
    | zero => exact (em _).imp_right fun n => (Nat.zero_le _).trans_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (local_congruence_of_intertwining 0) n))
    | succ m ih =>
      rcases ih with s | s
      · exact .inl (Submodule.span_le.2 fun _ ⟨w, a, _, c⟩ => c ▸ local_congruence_of_intertwining m (all m s w a))
      · exact (em _).imp_right fun n => (Nat.succ_le_of_lt s).trans_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (local_congruence_of_intertwining _) n))
  have s := (P _).resolve_right (Submodule.finrank_le _).not_gt
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at h
  refine Submodule.span_le.2 (fun b hb => ?_) h
  induction hb using Submonoid.closure_induction_left with
  | one => exact o _
  | mul_left _ hx _ _ ih => obtain ⟨x, hx, rfl⟩ := hx; exact s (st _ x hx _ ih)

variable {D : IsHypersurfacePresentation} {R S : Type} [CommRing R] [CommRing S]
theorem map_matrix_ad (f : R →+* S) (x : complex_coordinate_condition D.n R) : f.mapMatrix (ad D.L R x) = ad D.L S (f ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem map_matrix_mul_vec_1 {n : ℕ} (f : R →+* S) (A : transform_compatible n R) (x : complex_coordinate_condition n R) : f.mapMatrix A *ᵥ (f ∘ x) = f ∘ (A *ᵥ x) :=
  funext fun i => (f.map_mulVec A x i).symm
theorem map_combined_theta_data {n : ℕ} (f : R →+* S) (i : Fin n) : f ∘ (Pi.single i 1 : complex_coordinate_condition n R) = Pi.single i 1 :=
  funext fun k => by by_cases e : k = i <;> simp [e]
theorem top {n : ℕ} (W : Submodule S (complex_coordinate_condition n S)) (f : R →+* S) (h : ∀ x, f ∘ x ∈ W) (x : complex_coordinate_condition n S) : x ∈ W := by
  rw [pi_eq_sum_univ' x]
  exact sum_mem fun i _ => W.smul_mem _ (map_combined_theta_data f i ▸ h _)
theorem ad_injective [Algebra ℚ R] : Function.Injective (ad D.L R) := (injective_iff_map_eq_zero (matrix_to_derivation_polynomial D.L R)).2 fun x e => by
  have u : IsUnit (scaled_mul_mem_filtration D.L R) := by
    rw [show scaled_mul_mem_filtration D.L R = (algebraMap ℚ R).mapMatrix (scaled_mul_mem_filtration D.L ℚ) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ R) _).symm]
    exact ((isUnit_iff_isUnit_det _).2 (killing_det_ne_zero D.mem).isUnit).map _
  obtain ⟨v, wed_100⟩ := u.exists_left_inv
  rw [← one_mulVec x, ← wed_100, ← mulVec_mulVec, show scaled_mul_mem_filtration D.L R *ᵥ x = 0 from funext fun i => by
    rw [← single_one_dotProduct i (_ *ᵥ x), dot_killing_mul_vec_eq_trace_2, show ad D.L R x = 0 from e, mul_zero, trace_zero]; rfl, mulVec_zero]
variable (D R) in
abbrev matrix_analytic_at : Subalgebra R (transform_compatible D.n R) := Algebra.adjoin R (Set.range (ad D.L R))
theorem lie_submodule_of_normalizer_reduction (x : complex_coordinate_condition D.n R) : ad D.L R x ∈ matrix_analytic_at D R := Algebra.subset_adjoin ⟨x, rfl⟩
abbrev minpoly_eq_of_monic_irreducible (R : Type) [CommRing R] [Algebra ℚ R] {n : ℕ} : transform_compatible n ℚ →ₐ[ℚ] transform_compatible n R := (Algebra.ofId ℚ R).mapMatrix
theorem adjoint_base_change [Algebra ℚ R] (x : complex_coordinate_condition D.n ℚ) : minpoly_eq_of_monic_irreducible R (ad D.L ℚ x) = ad D.L R (algebraMap ℚ R ∘ x) := map_matrix_ad (algebraMap ℚ R) x
theorem map_mem_of_mem_adjoin_2 [Algebra ℚ R] {T : Set (transform_compatible D.n ℚ)} (B : Subalgebra R (transform_compatible D.n R)) (h : ∀ a ∈ T, minpoly_eq_of_monic_irreducible R a ∈ B) {a}
    (ha : a ∈ Algebra.adjoin ℚ T) : minpoly_eq_of_monic_irreducible R a ∈ B := Algebra.adjoin_le (S := (B.restrictScalars ℚ).comap (minpoly_eq_of_monic_irreducible R)) h ha
structure ind_102 (p : transform_compatible D.n R) : Prop where
  id : p * p = p
  l : ∀ x, p * ad D.L R x = ad D.L R (p *ᵥ x)
  r : ∀ x, ad D.L R x * p = ad D.L R (p *ᵥ x)
variable {p : transform_compatible D.n R}
theorem ind_102.map (h : ind_102 p) (f : R →+* S) : ind_102 (f.mapMatrix p) := ⟨by rw [← map_mul, h.id],
  top (LinearMap.eqLocus (LinearMap.mulLeft S _ ∘ₗ matrix_to_derivation_polynomial D.L S) (matrix_to_derivation_polynomial D.L S ∘ₗ mulVecLin _)) f fun x => by
    show f.mapMatrix p * ad D.L S (f ∘ x) = ad D.L S (f.mapMatrix p *ᵥ (f ∘ x))
    rw [map_matrix_mul_vec_1, ← map_matrix_ad, ← map_matrix_ad, ← map_mul, h.l],
  top (LinearMap.eqLocus (LinearMap.mulRight S _ ∘ₗ matrix_to_derivation_polynomial D.L S) (matrix_to_derivation_polynomial D.L S ∘ₗ mulVecLin _)) f fun x => by
    show ad D.L S (f ∘ x) * f.mapMatrix p = ad D.L S (f.mapMatrix p *ᵥ (f ∘ x))
    rw [map_matrix_mul_vec_1, ← map_matrix_ad, ← map_matrix_ad, ← map_mul, h.r]⟩
theorem ind_102.adjoint_commutator_estimate (h : ind_102 p) {c} (hc : c ∈ matrix_analytic_at D R) : p * c = c * p :=
  Algebra.commute_of_mem_adjoin_of_forall_mem_commute hc (by rintro _ ⟨x, rfl⟩; exact (h.l x).trans (h.r x).symm)
theorem ind_102.mul (h : ind_102 p) {c} (hc : c ∈ matrix_analytic_at D R) (d) : p * (c * d) = p * c * (p * d) := by
  rw [← mul_assoc (p * c), mul_assoc p c p, ← h.adjoint_commutator_estimate hc, ← mul_assoc p p, h.id, mul_assoc]
theorem ind_102.exists_integral_commutator_expansion (h : ind_102 p) (x y) : p *ᵥ ad D.L R x *ᵥ y = ad D.L R (p *ᵥ x) *ᵥ p *ᵥ y := by
  rw [mulVec_mulVec, mulVec_mulVec, h.r, mulVec_mulVec, h.id, h.l]
theorem ind_102.algebraic_independent_of_adjoin_eq_top (h : ind_102 p) (W : Submodule R (transform_compatible D.n R)) (h1 : p ∈ W) (h2 : ∀ x, p * ad D.L R x ∈ W)
    (h3 : ∀ c ∈ matrix_analytic_at D R, ∀ d ∈ matrix_analytic_at D R, p * c ∈ W → p * d ∈ W → p * c * (p * d) ∈ W) {c} (hc : c ∈ matrix_analytic_at D R) : p * c ∈ W := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨x, rfl⟩ := hx; exact h2 x
  | algebraMap q => rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]; exact W.smul_mem _ h1
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | mul x y a b hx hy => rw [h.mul a]; exact h3 x a y b hx hy

theorem algebraic_adjoin_of_dimension_gap [Algebra ℚ R] (h : ind_102 p) (ψ : transform_compatible D.n R ≃ₗ[R] transform_compatible D.n R) (h1 : ψ p = p)
    (h2 : ∀ c ∈ matrix_analytic_at D R, ∀ d ∈ matrix_analytic_at D R, ψ (p * c * (p * d)) = ψ (p * c) * ψ (p * d))
    (h3 : ∀ x, ∃ x', ψ (ad D.L R (p *ᵥ x)) = ad D.L R (p *ᵥ x')) :
    ∃ u, N.ProductFieldAutomorphism D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧ ∀ c ∈ matrix_analytic_at D R, ψ (p * c) * u = u * (p * c) := by
  choose v wed_100 using h3
  obtain ⟨m, hm⟩ : ∃ m : transform_compatible D.n R, ∀ i, m *ᵥ Pi.single i 1 = v (Pi.single i 1) :=
    ⟨(of fun i => v (Pi.single i 1))ᵀ, fun i => mulVec_single_one _ i⟩
  obtain ⟨w, tez_100, twm_100⟩ : ∃ w : transform_compatible D.n R, p * w = w ∧ ∀ x, ψ (ad D.L R (p *ᵥ x)) = ad D.L R (w *ᵥ x) :=
    ⟨p * m, by rw [← mul_assoc, h.id], fun x => by
      rw [pi_eq_sum_univ' x]
      simp only [mulVec_sum, mulVec_smul, ad_sum_1, ad_smul_of_comm_ring, map_sum, map_smul, wed_100, ← mulVec_mulVec, hm]⟩
  have analytic_tensor_entry : w * p = w := mulVec_injective (funext fun x => ad_injective (by
    rw [← mulVec_mulVec, ← twm_100, ← twm_100, mulVec_mulVec, h.id]))
  have invariant_period_coefficient : ∀ x, w * ad D.L R x = ad D.L R (w *ᵥ x) * w := fun x => mulVec_injective (funext fun y => ad_injective (by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_eq_commutator, ← twm_100, ← twm_100, ← twm_100, h.exists_integral_commutator_expansion, ad_mul_vec_eq_commutator, map_sub, ← h.l, ← h.l,
      h2 _ (lie_submodule_of_normalizer_reduction x) _ (lie_submodule_of_normalizer_reduction y), h2 _ (lie_submodule_of_normalizer_reduction y) _ (lie_submodule_of_normalizer_reduction x)]))
  have u1 : (w + (1 - p)) * p = w := by rw [add_mul, sub_mul, analytic_tensor_entry, one_mul, h.id, sub_self, add_zero]
  have mem_subfield_of_algebraic_sequence : p * (w + (1 - p)) = w := by rw [mul_add, mul_sub, tez_100, mul_one, h.id, sub_self, add_zero]
  have triple_sub_one_mul_eq_zero : (w + (1 - p)) * (1 - p) = 1 - p := by rw [mul_sub, u1, mul_one, add_sub_cancel_left]
  have h_le_6298 : ∀ x, ad D.L R (w *ᵥ x) * (w + (1 - p)) = w * ad D.L R x := fun x => by
    rw [invariant_period_coefficient, ← tez_100, ← mulVec_mulVec, ← h.r, tez_100, mul_assoc, mem_subfield_of_algebraic_sequence, mul_assoc, tez_100]
  refine ⟨w + (1 - p), ⟨(isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 fun x => ?_), fun x => ?_⟩,
    u1.trans mem_subfield_of_algebraic_sequence.symm, triple_sub_one_mul_eq_zero, fun c hc => ?_⟩
  · let W := LinearMap.range (matrix_to_derivation_polynomial D.L R ∘ₗ mulVecLin p)
    have a : W ≤ W.comap ψ.toLinearMap := by rintro _ ⟨x, rfl⟩; exact ⟨_, (wed_100 x).symm⟩
    have b := OrzechProperty.injective_of_surjective_endomorphism (W.mapQ W _ a) fun z => by
      obtain ⟨z, rfl⟩ := W.mkQ_surjective z
      exact ⟨W.mkQ (ψ.symm z), congrArg W.mkQ (ψ.apply_symm_apply z)⟩
    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero W).1 ((injective_iff_map_eq_zero _).1 b
      (W.mkQ (ψ.symm (ad D.L R (p *ᵥ x)))) ((Submodule.Quotient.mk_eq_zero W).2 ⟨x, (ψ.apply_symm_apply _).symm⟩))
    have c := ad_injective ((twm_100 z).symm.trans (ψ.eq_symm_apply.1 hz))
    exact ⟨p *ᵥ z + (1 - p) *ᵥ x, by
      rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, u1, triple_sub_one_mul_eq_zero, c, sub_mulVec, one_mulVec, add_sub_cancel]⟩
  · rw [add_mulVec, ad_add_3, add_mul (ad _ _ _), h_le_6298, add_mul, sub_mulVec, one_mulVec, ad_sub_1, ← h.r, ← mul_one_sub, mul_assoc,
      one_sub_mul p (w + _), mem_subfield_of_algebraic_sequence, add_sub_cancel_left, mul_one_sub, one_sub_mul, h.l, h.r]
  · refine h.algebraic_independent_of_adjoin_eq_top (LinearMap.eqLocus (LinearMap.mulRight R _ ∘ₗ ψ.toLinearMap) (LinearMap.mulLeft R _)) ?_ (fun x => ?_)
      (fun c a d b e f => ?_) hc
    · show ψ p * _ = _ * p
      rw [h1, u1, mem_subfield_of_algebraic_sequence]
    · show ψ _ * _ = _ * (p * _)
      rw [← mul_assoc, u1, h.l, twm_100, h_le_6298]
    · have e : ψ _ * _ = _ * _ := e
      have f : ψ _ * _ = _ * _ := f
      show ψ _ * _ = _ * _
      rw [h2 c a d b, mul_assoc, f, ← mul_assoc, e, mul_assoc]

theorem gen (el : orthogonal_splitting_polynomial_estimate) [Algebra ℚ R] {U c S O} (t : D.ultrafilter_bounded U D.y₀) (s : D.analytic_sequence_of_auxiliary_hypotheses U D.y₀ = D.X) (hc : c ∈ D.X) (hS : S ∈ 𝓝[D.X] c)
    (hO : O ∈ 𝓝 (1 : transform_compatible D.n ℝ)) (W : Submodule R (complex_coordinate_condition D.n R)) (b : ∀ x ∈ W, ∀ y ∈ W, ad D.L R x *ᵥ y ∈ W)
    (h : ∀ α, ∀ y ∈ S, ∀ x, HasComplexityBound D α y x → exists_positive_trace_ratio α ∈ O → algebraMap ℚ R ∘ x ∈ W) : ∀ x ∈ U, algebraMap ℚ R ∘ x ∈ W :=
  ((el D).2.2.2.2 U t s c hc).2 S hS ((W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ R).compLeft _))
    (fun x hx y hy => by
      have := b _ hx _ hy
      rwa [show ((Algebra.linearMap ℚ R).compLeft _) x = algebraMap ℚ R ∘ x from rfl, ← map_matrix_ad,
        show ((Algebra.linearMap ℚ R).compLeft _) y = algebraMap ℚ R ∘ y from rfl, map_matrix_mul_vec_1] at this)
    fun y hy cm x hx => (((el D).1 y cm).2.1 x hx O hO).elim fun α a => h α y hy x a.1 a.2

end finite_scale_index.analytic_matrix_data.PolynomialMatrixEvaluation_1
