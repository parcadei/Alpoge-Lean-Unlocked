import P.DerivationEmbeddingInvariance_M42459
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P.sc_parameter_condition
open int_106 DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap Matrix Module
variable {g h : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}
theorem linear_map_ext_on_chain {Z : Type} [AddCommGroup Z] [Module ℝ Z] {f f' : V (Fin g) →ₗ[ℝ] Z} (e : ∀ a, f (chain_of_injective_reindexing a) = f' (chain_of_injective_reindexing a)) : f = f' :=
  LinearMap.ext (coordinate_span_induction (p := fun x => f x = f' x) (by rw [map_zero, map_zero]) (fun x y a b => by rw [map_add, map_add, a, b]) fun t a => by rw [map_smul, map_smul, e])
theorem linear_map_ext_on_multiples {Z : Type} [AddCommGroup Z] [Module ℚ Z] {f f' : auxiliary_index_type (Fin g) →ₗ[ℚ] Z} {m : ℕ} (m0 : m ≠ 0) (e : ∀ a ∈ NondegenerateAdjointRepresentation (Fin g), f (m • a) = f' (m • a)) : f = f' := by
  have e' : ∀ a ∈ NondegenerateAdjointRepresentation (Fin g), f a = f' a := fun a q => smul_right_injective Z (Nat.cast_ne_zero (R := ℚ).2 m0) (by
    simpa only [map_nsmul, Nat.cast_smul_eq_nsmul] using e a q)
  have u : ∀ i : Fin g, Pi.single i (1 : ℚ) ∈ AddSubgroup.pi Set.univ fun _ : Fin g => AddSubgroup.zmultiples (1 : ℚ) := fun i k _ => by
    rw [Pi.single_apply]
    split_ifs
    exacts [AddSubgroup.mem_zmultiples 1, (AddSubgroup.zmultiples (1 : ℚ)).zero_mem]
  exact LinearMap.prod_ext (LinearMap.pi_ext' fun i => LinearMap.ext_ring (e' (Pi.single i 1, 0) (AddSubgroup.mem_prod.2 ⟨u i, AddSubgroup.zero_mem _⟩)))
    (LinearMap.pi_ext' fun i => LinearMap.ext_ring (e' (0, Pi.single i 1) (AddSubgroup.mem_prod.2 ⟨AddSubgroup.zero_mem _, u i⟩)))
def smooth_bilinear_compact_bound (g : ℕ) : V (Fin g) →ₗ[ℝ] V (Fin g) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ sym (fun _ _ _ => by simp [sym]; ring) (fun _ _ _ => by simp [sym]; ring) (fun _ _ _ => by simp [sym]; ring) fun _ _ _ => by simp [sym]; ring
theorem tendsto_of_flat_valuation_transfer (hW : Adj_101 W) : RelativelyClosedPullbackField W W 1 .id := by
  obtain ⟨P, J, j, t⟩ := exists_period_complex_structure hW
  refine ⟨1, fun a => (one_mulVec _).symm, fun a a' b b' _ p q => ?_⟩
  rw [one_mulVec, ← t.p, ← t.p] at p q
  rw [P.injective p, P.injective q, Nat.cast_one, one_mul]
theorem analytic_bound_of_arithmetic_data (h_mem_2487 : Adj_101 Ω) (hW : Adj_101 W) {ψ : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin h)} (l : period_matrix_compatibility Ω W ψ) (i : ∀ a b, auxiliary_polynomial_substitution_1 (ψ a) (ψ b) = auxiliary_polynomial_substitution_1 a b) {C : ℕ} {y : auxiliary_index_type (Fin h) →ₗ[ℚ] auxiliary_index_type (Fin h)}
    (s : RelativelyClosedPullbackField W W C y) : RelativelyClosedPullbackField Ω W C (y ∘ₗ ψ) := by
  obtain ⟨P, J, j, t⟩ := exists_period_complex_structure h_mem_2487
  obtain ⟨P', J', j', t'⟩ := exists_period_complex_structure hW
  obtain ⟨N, hN⟩ := l
  obtain ⟨M, hM, s⟩ := s
  obtain ⟨ψ', e, -⟩ := exists_compatible_linear_lift ψ
  have e1 : ∀ x, eve_101 W (ψ' x) = N *ᵥ eve_101 Ω x := fun x => by
    rw [← t.p, ← t'.p]
    exact LinearMap.congr_fun (linear_map_ext_on_chain (f := P'.toLinearMap ∘ₗ ψ') (f' := N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) fun a =>
      show P' (ψ' (chain_of_injective_reindexing a)) = N *ᵥ P (chain_of_injective_reindexing a) by rw [e, t.p, t'.p, hN]) x
  have e2 : ∀ x z, sym (ψ' x) (ψ' z) = sym x z := fun x z => LinearMap.congr_fun₂ (linear_map_ext_on_chain (f := (smooth_bilinear_compact_bound h).compl₁₂ ψ' ψ') (f' := smooth_bilinear_compact_bound g) fun a => linear_map_ext_on_chain fun b =>
    show sym (ψ' (chain_of_injective_reindexing a)) (ψ' (chain_of_injective_reindexing b)) = sym (chain_of_injective_reindexing a) (chain_of_injective_reindexing b) by rw [e, e, substitution_reindex, substitution_reindex, i]) x z
  refine ⟨M * N, fun a => by rw [LinearMap.comp_apply, hM, hN, mulVec_mulVec], fun a a' b b' o p q => ?_⟩
  rw [← e2 a' a]
  exact s _ _ b b' (by rw [e1, e1, o, mulVec_smul]) (by rw [e1, p, mulVec_mulVec]) (by rw [e1, q, mulVec_mulVec])
theorem exi_104 {ι : Type} [Fintype ι] [DecidableEq ι] (h_mem_2487 : Adj_101 Ω) (hW : Adj_101 W) {φ : ι → auxiliary_index_type (Fin h) →ₗ[ℚ] auxiliary_index_type (Fin g)} {l : ℕ} (iso : OrderedFamilyIso W Ω φ l) (on : ∀ x : ι → auxiliary_index_type (Fin g), ∃ a, ∀ i, φ i a = x i) :
    ∃ ψ : ι → auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin h), (∀ i k a, φ k (ψ i a) = (Pi.single i a : ι → auxiliary_index_type (Fin g)) k) ∧ (∀ b, b = ∑ i, ψ i (φ i b)) ∧
      ∀ i, period_matrix_compatibility Ω W (ψ i) ∧ ∀ a b, auxiliary_polynomial_substitution_1 (ψ i a) (ψ i b) = auxiliary_polynomial_substitution_1 a b := by
  obtain ⟨P, J, j, t⟩ := exists_period_complex_structure h_mem_2487
  obtain ⟨P', J', j', t'⟩ := exists_period_complex_structure hW
  have inj : Function.Injective (LinearMap.pi φ) := (injective_iff_map_eq_zero _).2 fun a z => by
    have u : ∀ b, auxiliary_polynomial_substitution_1 a b = 0 := fun b => (iso.sum a b).symm.trans (Finset.sum_eq_zero fun i _ => by rw [show φ i a = 0 from congrFun z i]; simp [auxiliary_polynomial_substitution_1])
    exact Prod.ext (dotProduct_self_eq_zero.1 (by simpa [auxiliary_polynomial_substitution_1] using u (0, a.1))) (dotProduct_self_eq_zero.1 (by simpa [auxiliary_polynomial_substitution_1] using u (a.2, 0)))
  obtain ⟨E, hE⟩ : ∃ E : auxiliary_index_type (Fin h) ≃ₗ[ℚ] (ι → auxiliary_index_type (Fin g)), ∀ a i, E a i = φ i a :=
    ⟨.ofBijective (LinearMap.pi φ) ⟨inj, fun x => (on x).imp fun _ => funext⟩, fun _ _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ι → auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin h), ∀ i a, E (ψ i a) = Pi.single i a :=
    ⟨fun i => E.symm.toLinearMap ∘ₗ LinearMap.single ℚ (fun _ => auxiliary_index_type (Fin g)) i, fun i a => E.apply_symm_apply _⟩
  have k : ∀ i k a, φ k (ψ i a) = (Pi.single i a : ι → auxiliary_index_type (Fin g)) k := fun i k a => by rw [← hE, hψ]
  refine ⟨ψ, k, fun b => E.injective ?_, fun i => ⟨(t.polynomial_expression_bound_map_of_monomials t').2 fun r a => E.injective (funext fun q => ?_), fun a b => ?_⟩⟩
  · simp only [map_sum, hψ, ← hE, Finset.univ_sum_single]
  · rw [hE, hE, (t'.polynomial_expression_bound_map_of_monomials t).1 (iso.lin q), k, k]
    exact (Pi.apply_single (fun _ => j r) (fun _ => map_zero _) i a q).symm
  · rw [← iso.sum, Finset.sum_eq_single i (fun q _ n => by rw [k, k, Pi.single_eq_of_ne n, Pi.single_eq_of_ne n]; simp [auxiliary_polynomial_substitution_1]) (by simp), k, k, Pi.single_eq_same, Pi.single_eq_same]
theorem period_matrix_compatibility_transport {ψ : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin h)} {a : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin g)} {φ : auxiliary_index_type (Fin h) →ₗ[ℚ] auxiliary_index_type (Fin g)} (h_mem_2487 : Adj_101 Ω) (hW : Adj_101 W) (l : ℕ)
    (p : period_matrix_compatibility Ω W ψ) (q : period_matrix_compatibility Ω Ω a) (r : period_matrix_compatibility W Ω φ) : period_matrix_compatibility W W (ψ ∘ₗ a ∘ₗ (l • φ)) := by
  obtain ⟨P, J, j, t⟩ := exists_period_complex_structure h_mem_2487
  obtain ⟨P', J', j', t'⟩ := exists_period_complex_structure hW
  refine (t'.polynomial_expression_bound_map_of_monomials t').2 fun s b => ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_nsmul, (t'.polynomial_expression_bound_map_of_monomials t).1 r, (t.polynomial_expression_bound_map_of_monomials t).1 q, (t.polynomial_expression_bound_map_of_monomials t').1 p]
theorem exists_intermediate_field_with_indep_generators (h_mem_2487 : Adj_101 Ω) (N : Matrix (Fin g) (Fin g) ℂ) {m : ℕ} (m0 : m ≠ 0) (e : ∀ b ∈ NondegenerateAdjointRepresentation (Fin g), ∀ x, eve_101 Ω x = N *ᵥ eve_101 Ω (chain_of_injective_reindexing (m • b)) → ∃ c, x = chain_of_injective_reindexing c) :
    ∃ a : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin g), ∀ b, eve_101 Ω (chain_of_injective_reindexing (a b)) = N *ᵥ eve_101 Ω (chain_of_injective_reindexing b) := by
  obtain ⟨P, J, j, t⟩ := exists_period_complex_structure h_mem_2487
  obtain ⟨r, hr⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  have r1 : r 1 = 1 := by simpa using LinearMap.congr_fun hr 1
  obtain ⟨T, hT⟩ : ∃ T : auxiliary_index_type (Fin g) →ₗ[ℚ] V (Fin g), ∀ b, eve_101 Ω (T b) = N *ᵥ eve_101 Ω (chain_of_injective_reindexing b) :=
    ⟨(P.symm.toLinearMap ∘ₗ N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap).restrictScalars ℚ ∘ₗ polynomial_vector_map, fun b => by
      rw [← t.p, ← t.p]
      exact P.apply_symm_apply _⟩
  have q : polynomial_vector_map ∘ₗ rational_coordinate_projection r ∘ₗ T = T := linear_map_ext_on_multiples m0 fun b o => by
    obtain ⟨c, u⟩ := e b o _ (hT _)
    have := retract_smul_chain r 1 c
    rw [one_smul, r1, one_smul] at this
    rw [LinearMap.comp_apply, LinearMap.comp_apply, u, this]
    rfl
  exact ⟨rational_coordinate_projection r ∘ₗ T, fun b => (congrArg (eve_101 Ω) (LinearMap.congr_fun q b)).trans (hT b)⟩
theorem homogeneous_gluing_base_change {x : V (Fin g)} (m : x ∈ BranchedFiberData g) : ∃ c, x = chain_of_injective_reindexing c := by
  have : BranchedFiberData g ≤ (polynomial_vector_map (n := Fin g)).toAddMonoidHom.range := (AddSubgroup.closure_le _).2 (Set.range_subset_iff.2 fun z =>
    ⟨(fun i => z.1 i, fun i => z.2 i), Prod.ext (funext fun i => Rat.cast_intCast (z.1 i)) (funext fun i => Rat.cast_intCast (z.2 i))⟩)
  exact (this m).imp fun _ => Eq.symm
end CanonicalHeights_1.P.sc_parameter_condition
