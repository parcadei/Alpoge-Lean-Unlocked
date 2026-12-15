import P.ExistsUniformBoundOfSmallSqIntegral_M83250
import P.ExistsIntermediateFieldWithIndepGenera_M77238
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P
open CategoryTheory AlgebraicGeometry int_106 DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap Matrix

theorem sc_parameter_condition.polynomial_expression_bound_map_of_monomials (binary_quadratic_form : CanonicalHeights_1.linear_lift_of_pushforward) {K : Ground_1} [NumberField K] {A : w_arith.AbelianHeights_1.AbelianVariety_1 K} {m : ℕ} {c : ProjectiveCoordinateCover A m} (s : AbelianUniformizationData_1 c) (f : period_endomorphism_algebra A) (hf : IsMonHom f) :
    push f 0 = 0 ∧ ∃ a : SeparatingLevelCoordinates A.dim A.dim, period_matrix_compatibility s.X.Ω s.X.Ω a ∧ ∀ b, push f (s.π b) = s.π (a b) := by
  have := s.exists_extension_matrix_data
  obtain ⟨add, -, -, N, hN⟩ := binary_quadratic_form K A m c s f hf
  have z : push f 0 = 0 := left_eq_add.1 ((congrArg (push f) (add_zero 0)).symm.trans (add 0 0))
  have u : ∀ b, (eve_101 s.X.Ω (chain_of_injective_reindexing b), s.π b) ∈ s.u := fun b => (s.emb.transfer_invariant_valuation_predicate.2 _ _).2 (s.ana_103 b).symm
  obtain ⟨n, n0, hn⟩ := s.un.definable_vector_combination.ker.2
  obtain ⟨a, ha⟩ := sc_parameter_condition.exists_intermediate_field_with_indep_generators s.emb.tr.sg N n0 fun b o x e => by
    have := hN _ _ (u (n • b))
    rw [hn b o, z, ← e] at this
    exact sc_parameter_condition.homogeneous_gluing_base_change (s.emb.tr.ker.1 ((s.emb.transfer_invariant_valuation_predicate.1 x).1 ((s.emb.base.ker.1 _).1 this)))
  refine ⟨z, a, ⟨N, ha⟩, fun b => sub_eq_zero.1 (s.emb.base.ker.2 _ ?_)⟩
  have := sub_mem (hN _ _ (u b)) (u (a b))
  rwa [Prod.mk_sub_mk, ha, sub_self] at this

theorem sc_parameter_condition.finite_polynomial_system_estimate {g : ℕ} {L : AddSubgroup (auxiliary_index_type (Fin g))} {φ : Fin 8 → SeparatingLevelCoordinates (8 * g) g} (h : w_arith.AbelianHeights_1.Dual.polynomial_linear_map_condition L φ) {b : auxiliary_index_type (Fin (8 * g))} {a : auxiliary_index_type (Fin g)}
    (k : ∀ q, φ q b = (Pi.single 4 a : Fin 8 → auxiliary_index_type (Fin g)) q) (m : b ∈ NondegenerateAdjointRepresentation _) : a ∈ L := by
  obtain ⟨t, ht⟩ := h
  have := ((ht b).1 m 0).2
  have z : ∀ j : Fin 4, φ (j.castAdd 4) b = 0 := fun j => (k _).trans (Pi.single_eq_of_ne (M := fun _ : Fin 8 => auxiliary_index_type (Fin g)) (i := 4) (i' := j.castAdd 4) (Fin.ne_of_val_ne j.2.ne) a)
  have w : φ (Fin.natAdd 4 (0 : Fin 4)) b = a := (k 4).trans (by rw [Pi.single_eq_same])
  simpa only [z, w, smul_zero, Finset.sum_const_zero, sub_zero] using this
theorem sc_parameter_condition.exists_quartic_duplication_matrix {g h : ℕ} {G : Type} [AddCommGroup G] {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} (o : Adj_101 Ω) (o' : Adj_101 W) {φ : Fin 8 → SeparatingLevelCoordinates h g} {l : ℕ}
    (iso : OrderedFamilyIso W Ω φ l) (on : ∀ x : Fin 8 → auxiliary_index_type (Fin g), ∃ a, ∀ i, φ i a = x i) {π : auxiliary_index_type (Fin g) →+ G} (low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ NondegenerateAdjointRepresentation (Fin h))
    (up : ∀ a ∈ NondegenerateAdjointRepresentation (Fin h), ∀ i, π (l • φ i a) = 0) : ∃ ψ : Fin 8 → SeparatingLevelCoordinates g h, (∀ i k a, φ k (ψ i a) = (Pi.single i a : Fin 8 → auxiliary_index_type (Fin g)) k) ∧
      (∀ i, (period_matrix_compatibility Ω W (ψ i) ∧ ∀ a, π a = 0 → ψ i a ∈ NondegenerateAdjointRepresentation (Fin h)) ∧ RelativelyClosedPullbackField Ω W 1 (ψ i)) ∧ (∀ b, b = ∑ i, ψ i (φ i b)) ∧ (∀ C y, RelativelyClosedPullbackField W W C y → RelativelyClosedPullbackField Ω W C (y ∘ₗ ψ 4)) ∧
      ∀ i (a : SeparatingLevelCoordinates g g), period_matrix_compatibility Ω Ω a → (∀ b, π b = 0 → π (a b) = 0) → ∃ y : SeparatingLevelCoordinates h h, period_matrix_compatibility W W y ∧ (∀ b ∈ NondegenerateAdjointRepresentation (Fin h), y b ∈ NondegenerateAdjointRepresentation (Fin h)) ∧ y ∘ₗ ψ 4 = l • (ψ i ∘ₗ a) := by
  obtain ⟨ψ, k, cont_diff_at_smul_fderiv_apply, li⟩ := sc_parameter_condition.exi_104 o o' iso on
  have la : ∀ i a, π a = 0 → ψ i a ∈ NondegenerateAdjointRepresentation (Fin h) := fun i a z => low _ fun q => by
    rw [k]
    obtain rfl | n := eq_or_ne q i
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne n, map_zero]
  refine ⟨ψ, k, fun i => ⟨⟨(li i).1, la i⟩, ?_⟩, cont_diff_at_smul_fderiv_apply, fun C y => sc_parameter_condition.analytic_bound_of_arithmetic_data o o' (li 4).1 (li 4).2, fun i a p e =>
    ⟨ψ i ∘ₗ a ∘ₗ (l • φ 4), sc_parameter_condition.period_matrix_compatibility_transport o o' l (li i).1 p (iso.lin 4), fun b q => la i (a (l • φ 4 b)) (e _ (up b q 4)), LinearMap.ext fun b => ?_⟩⟩
  · have := sc_parameter_condition.analytic_bound_of_arithmetic_data o o' (li i).1 (li i).2 (sc_parameter_condition.tendsto_of_flat_valuation_transfer o')
    rwa [LinearMap.id_comp] at this
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, k, Pi.single_eq_same, map_nsmul]

theorem isolate_weight_component (binary_quadratic_form : CanonicalHeights_1.linear_lift_of_pushforward) : CanonicalHeights_1.prime_ideal_condition_9 := by
  intro K _ A m c s
  have := s.exists_extension_matrix_data
  obtain ⟨ψ, k, h1, h2, h3, h4⟩ := sc_parameter_condition.exists_quartic_duplication_matrix s.emb.tr.sg s.un.sg s.un.iso s.un.exists_theta_mem_mul_with_smul_identity s.un.low s.un.up
  refine ⟨ψ, h1, h2, fun a q => AddMonoidHom.mem_ker.1 (sc_parameter_condition.finite_polynomial_system_estimate s.finite_polynomial_system_estimate (fun r => k 4 r a) q), h3, fun f i hf => ?_⟩
  obtain ⟨z, a, l, e⟩ := sc_parameter_condition.polynomial_expression_bound_map_of_monomials binary_quadratic_form s f hf
  obtain ⟨y, hy⟩ := h4 i a l fun b q => (e b).symm.trans ((congrArg (push f) q).trans z)
  exact ⟨a, y, l, e, hy⟩
end CanonicalHeights_1.P
