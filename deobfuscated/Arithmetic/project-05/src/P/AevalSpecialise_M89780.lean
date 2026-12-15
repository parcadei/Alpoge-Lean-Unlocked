module
public import P.RationalEvalOfProjectiveValuation_M45519
public import P.OneMatrixAction_M60378

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.nonarchimedean_place_bound
open MvPolynomial w_arith.V.EffectiveForm_1

theorem specialization_of_bounded_relations {E Ω ι : Type} [Field E] [IsAlgClosed E] [CharZero E] [Field Ω] [Algebra E Ω]
    (W : ι → Ω) (SiegelGeometryCoreHypotheses : ι → E) (hspec : is_specialization_over E W SiegelGeometryCoreHypotheses) {M : ℕ}
    (hrel : ∀ h : MvPolynomial ι ℤ, Bounded_1 M h → aeval SiegelGeometryCoreHypotheses h = 0 → aeval W h = 0) (j : ι)
    (hj : Exceptional_1 M fun _ : Unit => SiegelGeometryCoreHypotheses j) : W j = algebraMap E Ω (SiegelGeometryCoreHypotheses j) := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩ := hj
  have h1 : aeval W (rename (fun _ : Unit => j) H) = 0 :=
    hrel _ (h_loc_24104.rename _) (by rw [aeval_rename]; exact h_loc_9833)
  rw [aeval_rename] at h1
  have hint : IsIntegral E (W j) := by
    refine IsAlgebraic.isIntegral (not_not.1 fun trace_bound_of_entry_bounds => h_ne_zero_173 ?_)
    have hind : AlgebraicIndependent E fun _ : Unit => W j := algebraicIndependent_unique_type_iff.2 trace_bound_of_entry_bounds
    have h2 : aeval (fun _ : Unit => W j) (MvPolynomial.map (algebraMap ℤ E) H) = 0 := by
      rw [aeval_map_algebraMap]; exact h1
    have h3 := algebraicIndependent_iff.1 hind _ h2
    exact MvPolynomial.map_injective _ (RingHom.injective_int _) (by rw [h3, map_zero])
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one E _
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint))
  have h2 := hspec (X j - C c) (by rw [map_sub, aeval_X, aeval_C, hc, sub_self])
  rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at h2
  rw [← hc, h2]
  rfl

theorem aeval_specialise {k L : Type} [Field k] [CommRing L] [Algebra k L] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (y : Fin (r + 1) → L) :
    aeval y (GeneratedCotangent_1.specialise_1 θ q) = aeval (fun o : Option (Fin (r + 1)) => o.elim (algebraMap k L θ) y) q := by
  rw [GeneratedCotangent_1.specialise_1]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

theorem chart_condition_of_specialization (S : SmoothHomogeneousPresentation) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {w : Fin (S.r + 1) → S.E}
    (ho : S.ω.projective_chart_condition_1 o ξ) (h : is_specialization_over S.E ξ w) : S.ω.projective_chart_condition_1 o w := by
  refine ⟨ho.1, ?_, fun i => ?_⟩
  · have := h (X o - 1) (by rw [map_sub, aeval_X, map_one, ho.2.1, sub_self])
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
  · have e : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (x : Fin (S.r + 1) → L),
        aeval x (MvPolynomial.map (algebraMap S.k S.E) (S.ρ i)) = aeval x (S.ρ i) := fun x =>
      aeval_map_algebraMap _ _ _
    have := h _ (by rw [e, ho.2.2 i])
    rwa [e] at this

theorem tensor_action_pow (S : SmoothHomogeneousPresentation) (σ : S.E ≃ₐ[S.k] S.E) (j : ℕ) : S.arithmeticAction_1 σ ^ j = S.arithmeticAction_1 (σ ^ j) := by
  induction j with
  | zero => rw [pow_zero, pow_zero, S.one_matrix_action]
  | succ j ih => rw [pow_succ, ih, pow_succ, S.matrix_mul_action_eq_comp_apply]

theorem base_change_arithmetic_action (S : SmoothHomogeneousPresentation) (σ : S.E ≃ₐ[S.k] S.E) {x : S.G.FieldValuedPoint S.E} {w : Fin (S.r + 1) → S.E} (h : x.BaseChangeCompatibility w) :
    (S.arithmeticAction_1 σ x).BaseChangeCompatibility fun l => σ (w l) :=
  S.G.base_change_compatibility_map S.homogeneous (σ : S.E →ₐ[S.k] S.E) h

theorem projective_chart_map (S : SmoothHomogeneousPresentation) (σ : S.E ≃ₐ[S.k] S.E) {o : Fin (S.r + 1)} {w : Fin (S.r + 1) → S.E}
    (ho : S.ω.projective_chart_condition_1 o w) : S.ω.projective_chart_condition_1 o fun l => σ (w l) := by
  refine ⟨ho.1, show σ (w o) = 1 by rw [ho.2.1, map_one], fun i => ?_⟩
  rw [← AlgHom.coe_ofClass σ, ← MvPolynomial.comp_aeval_apply]
  exact (congrArg σ (ho.2.2 i)).trans (map_zero σ)

theorem transfer_bounded_polynomial_relations (S : SmoothHomogeneousPresentation) {g : ℕ} {θ : S.k} (hS : S.homogeneous_chart_data g θ) {Ω₁ ι : Type} [Field Ω₁]
    [Algebra S.k Ω₁] (W : ι → Ω₁) (SiegelGeometryCoreHypotheses : ι → S.E) {M : ℕ} (h_le_8841 : 2 + g ≤ M)
    (hrel : ∀ h : MvPolynomial ι ℤ, Bounded_1 M h → aeval SiegelGeometryCoreHypotheses h = 0 → aeval W h = 0) (h_arg_796 : ι)
    (h_loc_7050 : W h_arg_796 = algebraMap S.k Ω₁ θ) (h_arg_11486 : SiegelGeometryCoreHypotheses h_arg_796 = algebraMap S.k S.E θ) (slice_intersection_dimension_bound : Fin (S.r + 1) → ι)
    {o : Fin (S.r + 1)} (ho : S.ω.projective_chart_condition_1 o fun l => SiegelGeometryCoreHypotheses (slice_intersection_dimension_bound l)) : S.ω.projective_chart_condition_1 o fun l => W (slice_intersection_dimension_bound l) := by
  obtain ⟨_, ⟨-, -, -, -, -, -, h_le_6177, -⟩, -⟩ := hS
  refine ⟨ho.1, ?_, fun i => ?_⟩
  · have h1 : SiegelGeometryCoreHypotheses (slice_intersection_dimension_bound o) = 1 := ho.2.1
    have h := hrel (X (slice_intersection_dimension_bound o) - 1) (((degree_coeff_bound_variable _).fg_adjoin_and_is_transcendence_basis (bounded_of_variable_or_constant _)).mono (by omega))
      (by rw [map_sub, aeval_X, map_one, h1, sub_self])
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  · obtain ⟨q, hq, h_loc_5649⟩ := h_le_6177 i
    let f : Option (Fin (S.r + 1)) → ι := fun o' => o'.elim h_arg_796 slice_intersection_dimension_bound
    have e : ∀ {L : Type} [Field L] [Algebra S.k L] (v : ι → L), v h_arg_796 = algebraMap S.k L θ →
        aeval v (rename f q) = aeval (fun l => v (slice_intersection_dimension_bound l)) (S.ρ i) := by
      intro L _ _ v wed_100
      rw [aeval_rename, ← h_loc_5649, aeval_specialise]
      refine congrArg (fun y => aeval y q) (funext fun o' => ?_)
      cases o' <;> simp [f, wed_100]
    have h := hrel (rename f q) ((hq.rename f).mono (by omega)) (by rw [e SiegelGeometryCoreHypotheses h_arg_11486, ho.2.2 i])
    rwa [e W h_loc_7050] at h

end Corollaries_1.LogCotangent_1.nonarchimedean_place_bound
