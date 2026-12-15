import P.DerivationEmbeddingInvariance_M42459
import P.ScaledBallMeanLeIntegral_M52004
import P.ExistsLatticeReprOfMem_M83603
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P.compatible_level_coordinates
open int_106 DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module

section
variable {n n' : Type} [Fintype n] [DecidableEq n]
def partial_derivative_relations (n : Type) : auxiliary_index_type n →ₗ[ℚ] V n := (AddMonoidHom.mk' (chain_of_injective_reindexing : auxiliary_index_type n → V n) fun a b =>
  Prod.ext (funext fun i => Rat.cast_add (a.1 i) (b.1 i)) (funext fun i => Rat.cast_add (a.2 i) (b.2 i))).toRatLinearMap
theorem rat_cast_single_one (i k : n) : (((Pi.single i 1 : n → ℚ) k : ℚ) : ℝ) = (Pi.single i 1 : n → ℝ) k := by
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs
  exacts [Rat.cast_one, Rat.cast_zero]
theorem hb (i : n ⊕ n) : chain_of_injective_reindexing (((Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)) i) = ((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)) i := by
  rw [Basis.prod_apply, Basis.prod_apply]
  rcases i with i | i
  · simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, Pi.basisFun_apply]
    exact Prod.ext (funext (rat_cast_single_one i)) (funext fun _ => Rat.cast_zero)
  · simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply, Pi.basisFun_apply]
    exact Prod.ext (funext fun _ => Rat.cast_zero) (funext (rat_cast_single_one i))
theorem den {M : Type} [AddCommGroup M] [Module ℝ M] (L L' : V n →ₗ[ℝ] M) (h : ∀ a, L (chain_of_injective_reindexing a) = L' (chain_of_injective_reindexing a)) (v : V n) : L v = L' v :=
  LinearMap.congr_fun (((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)).ext fun i => by rw [← hb, h]) v
theorem exists_linear_reindexing (f : auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n') : ∃ L : V n →ₗ[ℝ] V n', ∀ a, L (chain_of_injective_reindexing a) = chain_of_injective_reindexing (f a) := by
  obtain ⟨L, hL⟩ : ∃ L : V n →ₗ[ℝ] V n', ∀ i, L (((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)) i) = chain_of_injective_reindexing (f (((Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)) i)) :=
    ⟨((Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)).constr ℝ _, Basis.constr_basis _ ℝ _⟩
  exact ⟨L, fun a => LinearMap.congr_fun (f := L.restrictScalars ℚ ∘ₗ partial_derivative_relations n) (g := partial_derivative_relations n' ∘ₗ f)
    (((Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)).ext fun i => (congrArg L (hb i)).trans (hL i)) a⟩
theorem exi_101 {Ω : Matrix n n ℂ} (h : Adj_101 Ω) : ∃ P : V n ≃ₗ[ℝ] (n → ℂ), ∀ a, eve_101 Ω a = P a :=
  h.exists_continuous_linear_equiv_uniformization.elim fun P e => ⟨P.toLinearEquiv, fun a => (congrFun e a).symm⟩
theorem paired_splitting_comparison {Ω : Matrix n n ℂ} (h : Adj_101 Ω) {N N' : Matrix n' n ℂ} (e : ∀ a, N *ᵥ eve_101 Ω (chain_of_injective_reindexing a) = N' *ᵥ eve_101 Ω (chain_of_injective_reindexing a)) (z : n → ℂ) : N *ᵥ z = N' *ᵥ z := by
  obtain ⟨P, hP⟩ := exi_101 h
  obtain ⟨v, rfl⟩ := P.surjective z
  simp only [hP] at e
  exact den (N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) (N'.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) e v
end

variable {g h : ℕ}
theorem homogeneous_gluing_base_change {a : auxiliary_index_type (Fin g)} : chain_of_injective_reindexing a ∈ BranchedFiberData g ↔ a ∈ NondegenerateAdjointRepresentation (Fin g) := SchemeDifferentials.exists_lattice_repr_of_mem.trans IntegralPolynomials_4.mem_adjoint_representation_iff.symm
theorem subadditive_iteration_bound {b : V (Fin g)} (m : b ∈ BranchedFiberData g) : ∃ a, chain_of_injective_reindexing a = b := by
  obtain ⟨l, rfl⟩ := SchemeDifferentials.exists_lattice_repr_of_mem.1 m
  exact ⟨(fun i => l.1 i, fun i => l.2 i), Prod.ext (funext fun i => Rat.cast_intCast _) (funext fun i => Rat.cast_intCast _)⟩
theorem eq_zero_of_rat_mul_integral {r : ℚ} (m : ∀ q : ℚ, q * r ∈ AddSubgroup.zmultiples (1 : ℚ)) : r = 0 := by
  by_contra n
  obtain ⟨k, e⟩ := AddSubgroup.mem_zmultiples_iff.1 (m (2⁻¹ * r⁻¹))
  rw [mul_assoc, inv_mul_cancel₀ n, zsmul_one, mul_one] at e
  have : (2 * k : ℤ) = 1 := by
    have e' : ((2 * k : ℤ) : ℚ) = (1 : ℤ) := by push_cast; rw [e]; norm_num
    exact Int.cast_injective e'
  omega
theorem exists_residue_relation {a : auxiliary_index_type (Fin g)} (m : ∀ q : ℚ, q • a ∈ NondegenerateAdjointRepresentation (Fin g)) : a = 0 :=
  Prod.ext (funext fun i => eq_zero_of_rat_mul_integral fun q => (m q).1 i trivial) (funext fun i => eq_zero_of_rat_mul_integral fun q => (m q).2 i trivial)

variable {G T : Type} [AddCommGroup G] [AddCommGroup T] {Λ : AddSubgroup (Fin g → ℂ)} (u : AddSubgroup ((Fin g → ℂ) × G))
  (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (ρ : T →+ V (Fin h) ⧸ BranchedFiberData h)
def PeriodIsogenyData (N : Matrix (Fin h) (Fin g) ℂ) (f : G → T) : Prop := ∀ z p (b : V (Fin h)), (z, p) ∈ u → eve_101 W b = N *ᵥ z → ρ (f p) = b
variable {u Ω W ρ} {e : Q →+* ℂ} {x : T → FiniteRelationWitnesses (Fin h) 4 → Q} {τ : auxiliary_index_type (Fin h) →+ T} {π : auxiliary_index_type (Fin g) →+ G} {ψ : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin h)} {N : Matrix (Fin h) (Fin g) ℂ}

theorem tendsto_of_flat_valuation_transfer (B : Base Λ u) {z : Fin g → ℂ} {p p' : G} (a : (z, p) ∈ u) (b : (z, p') ∈ u) : p = p' :=
  sub_eq_zero.1 (B.ker.2 _ (by rw [← sub_self z]; exact u.sub_mem a b))

theorem exists_quartic_duplication_matrix (analytic_estimate_of_local_identity : infinite_place_condition) (alg : alg_of_size_of_invariant_siegel_quot) (canonical_height_estimate : even_theta_number_field_differential_condition) (B : Base Λ u) (s : Adj_101 Ω) (s' : Adj_101 W) (homogeneous_system_of_integral_extension : TorusCoordinateRealization e W x τ ρ) (hπ : ∀ a, (eve_101 Ω (chain_of_injective_reindexing a), π a) ∈ u)
    (hΛ : ∀ a, eve_101 Ω a ∈ Λ → a ∈ BranchedFiberData g) {I : Type} [Fintype I] {y : G → I → Q} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ} (t0 : ThetaTransformationLaw Λ H ϑ)
    (t1 : ∀ z, ϑ z ≠ 0) (t2 : ∀ z p, (z, p) ∈ u → ∃ κ : ℂ, ϑ z = κ • (e ∘ y p)) (matrix_submodule_bound_combined : ∀ z w (κ : ℂ), ϑ z = κ • ϑ w → z - w ∈ Λ)
    (integral_base_of_positive_level : ∀ z (κ : ℂ) η, ϑ z = κ • (e ∘ η) → ∃ p, (z, p) ∈ u) (hN : ∀ a, eve_101 W (chain_of_injective_reindexing (ψ a)) = N *ᵥ eve_101 Ω (chain_of_injective_reindexing a)) (hk : ∀ a, π a = 0 → ψ a ∈ NondegenerateAdjointRepresentation _) :
    ∃ F : G →+ T, PeriodIsogenyData u W ρ N F ∧ EquivariantDomainMap y (x ∘ F) := by
  obtain ⟨P, hP⟩ := exi_101 s
  obtain ⟨P', hP'⟩ := exi_101 s'
  have lie_bracket_intertwining : ∀ z, ∃ b, eve_101 W b = z := fun z => ⟨P'.symm z, (hP' _).trans (P'.apply_symm_apply z)⟩
  have lt : ∀ l ∈ Λ, ∃ b ∈ BranchedFiberData h, eve_101 W b = N *ᵥ l := fun l m => by
    obtain ⟨v, rfl⟩ := P.surjective l
    rw [← hP] at m ⊢
    obtain ⟨a, rfl⟩ := subadditive_iteration_bound (hΛ v m)
    exact ⟨_, homogeneous_gluing_base_change.2 (hk a (tendsto_of_flat_valuation_transfer B (hπ a) ((B.ker.1 _).2 m))), hN a⟩
  obtain ⟨H', h_loc_19482, tendsto_inv_pow_at_top_zero, -, r1⟩ := analytic_estimate_of_local_identity g h Λ W N s' lt
  have nz : ∀ z, h_loc_19482 z ≠ 0 := fun z => by
    obtain ⟨b, hb⟩ := lie_bracket_intertwining (N *ᵥ z)
    obtain ⟨κ, com_109, shifted_commutator_sandwich_eq_zero⟩ := r1 z b hb
    rw [shifted_commutator_sandwich_eq_zero]
    exact smul_ne_zero com_109 (s'.reduction_ne_zero_of_even (by decide) (by decide) b)
  have eigenvalue_valuation_eq_of_integral_left_mul : ∀ z b t, eve_101 W b = N *ᵥ z → ρ t = b → ∃ c : ℂ, h_loc_19482 z = c • (e ∘ x t) := fun z b t hb a => by
    obtain ⟨κ, -, shifted_commutator_sandwich_eq_zero⟩ := r1 z b hb
    obtain ⟨c, hc⟩ := homogeneous_system_of_integral_extension.val t b a
    exact ⟨κ * c, by rw [shifted_commutator_sandwich_eq_zero, hc, smul_smul]⟩
  have al := alg g G e Λ u B I _ H H' ϑ h_loc_19482 y t0 tendsto_inv_pow_at_top_zero (fun z => ⟨t1 z, nz z⟩) t2 matrix_submodule_bound_combined fun z k com_109 m => by
    obtain ⟨v, rfl⟩ := P.surjective z
    rw [← map_nsmul, ← hP] at m
    obtain ⟨a, ha⟩ := subadditive_iteration_bound (hΛ _ m)
    have e1 : chain_of_injective_reindexing ((k : ℚ)⁻¹ • a) = v := ((partial_derivative_relations _).map_smul _ a).trans (by
      show (k : ℚ)⁻¹ • chain_of_injective_reindexing a = v
      rw [ha, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 com_109)])
    rw [← hP, ← e1]
    exact (eigenvalue_valuation_eq_of_integral_left_mul _ _ _ (hN _) (homogeneous_system_of_integral_extension.tor _)).imp fun c hc => ⟨_, hc⟩
  have ex : ∀ p, ∃ t, ∀ z (b : V (Fin h)), (z, p) ∈ u → eve_101 W b = N *ᵥ z → ρ t = b := fun p => by
    obtain ⟨z₀, m₀⟩ := B.exists_theta_mem_mul_with_smul_identity p
    obtain ⟨b₀, h₀⟩ := lie_bracket_intertwining (N *ᵥ z₀)
    obtain ⟨κ, com_109, shifted_commutator_sandwich_eq_zero⟩ := r1 z₀ b₀ h₀
    obtain ⟨c, η, hc⟩ := al z₀ p m₀
    obtain ⟨t, ht⟩ := homogeneous_system_of_integral_extension.all b₀ (κ⁻¹ * c) η (by rw [← smul_smul, ← hc, shifted_commutator_sandwich_eq_zero, inv_smul_smul₀ com_109])
    refine ⟨t, fun z b m hb => ht.trans (QuotientAddGroup.eq.2 ?_)⟩
    obtain ⟨b', m', e'⟩ := lt (z - z₀) ((B.ker.1 _).1 (by rw [← sub_self p]; exact u.sub_mem m m₀))
    rw [mulVec_sub, ← hb, ← h₀, hP', hP', hP', ← map_sub] at e'
    rwa [neg_add_eq_sub, ← P'.injective e']
  choose F hF using ex
  have ad : ∀ p q, F (p + q) = F p + F q := fun p q => homogeneous_system_of_integral_extension.inj (by
    obtain ⟨z, m⟩ := B.exists_theta_mem_mul_with_smul_identity p
    obtain ⟨w, m'⟩ := B.exists_theta_mem_mul_with_smul_identity q
    obtain ⟨b, hb⟩ := lie_bracket_intertwining (N *ᵥ z)
    obtain ⟨b', hb'⟩ := lie_bracket_intertwining (N *ᵥ w)
    rw [map_add, hF p z b m hb, hF q w b' m' hb', hF (p + q) (z + w) (b + b') (u.add_mem m m') (by rw [mulVec_add, ← hb, ← hb', hP', hP', hP', map_add]),
      QuotientAddGroup.mk_add])
  refine ⟨AddMonoidHom.mk' F ad, fun z p b => hF p z b, canonical_height_estimate g G e Λ u B I _ H H' ϑ y _ t0 t1 t2 integral_base_of_positive_level ⟨h_loc_19482, tendsto_inv_pow_at_top_zero, nz, fun z p m => ?_⟩⟩
  obtain ⟨b, hb⟩ := lie_bracket_intertwining (N *ᵥ z)
  exact eigenvalue_valuation_eq_of_integral_left_mul z b _ hb (hF p z b m hb)

theorem inj (B : Base Λ u) (s : Adj_101 Ω) (s' : Adj_101 W) (hπ : ∀ a, (eve_101 Ω (chain_of_injective_reindexing a), π a) ∈ u) (hΛ : ∀ a, eve_101 Ω a ∈ Λ → a ∈ BranchedFiberData g)
    (hN : ∀ a, eve_101 W (chain_of_injective_reindexing (ψ a)) = N *ᵥ eve_101 Ω (chain_of_injective_reindexing a)) (hk : ∀ a, ψ a ∈ NondegenerateAdjointRepresentation _ → π a = 0) {F : G →+ T} (hF : PeriodIsogenyData u W ρ N F) : Function.Injective F := by
  obtain ⟨P, hP⟩ := exi_101 s
  obtain ⟨P', hP'⟩ := exi_101 s'
  obtain ⟨χ, hχ⟩ := ψ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a z => exists_residue_relation fun q => homogeneous_gluing_base_change.1 (hΛ _ ((B.ker.1 _).1 (by
    rw [← hk (q • a) (by rw [map_smul, z, smul_zero]; exact zero_mem _)]
    exact hπ _))))
  obtain ⟨L, hL⟩ := exists_linear_reindexing ψ
  obtain ⟨M, hM⟩ := exists_linear_reindexing χ
  refine (injective_iff_map_eq_zero F).2 fun p z => ?_
  obtain ⟨w, m⟩ := B.exists_theta_mem_mul_with_smul_identity p
  obtain ⟨v, rfl⟩ := P.surjective w
  have e1 : eve_101 W (L v) = N *ᵥ P v := (hP' _).trans (den (P'.toLinearMap ∘ₗ L) (N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) (fun a => by
    show P' (L (chain_of_injective_reindexing a)) = N *ᵥ P (chain_of_injective_reindexing a)
    rw [hL, ← hP', hN, hP]) v)
  have e2 : M (L v) = v := den (M ∘ₗ L) LinearMap.id (fun a => by
    show M (L (chain_of_injective_reindexing a)) = chain_of_injective_reindexing a
    rw [hL, hM]
    exact congrArg chain_of_injective_reindexing (LinearMap.congr_fun hχ a)) v
  have spe_100 := hF _ p _ m e1
  rw [z, map_zero] at spe_100
  have finite_prime_condition_of_max_valuation_diff := (QuotientAddGroup.eq_zero_iff _).1 spe_100.symm
  obtain ⟨a, ha⟩ := subadditive_iteration_bound finite_prime_condition_of_max_valuation_diff
  rw [← ha, hM] at e2
  subst e2
  rw [hL] at finite_prime_condition_of_max_valuation_diff
  rw [← hP] at m
  exact (tendsto_of_flat_valuation_transfer B m (hπ _)).trans (hk _ (homogeneous_gluing_base_change.1 finite_prime_condition_of_max_valuation_diff))

theorem exists_rescaled_parameter_bounds (B : Base Λ u) (s : Adj_101 Ω) (hπ : ∀ a, (eve_101 Ω (chain_of_injective_reindexing a), π a) ∈ u) (hΛ : ∀ a, eve_101 Ω a ∈ Λ → a ∈ BranchedFiberData g) {M : Matrix (Fin g) (Fin g) ℂ}
    {a : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin g)} (h : ∀ b, (M *ᵥ eve_101 Ω (chain_of_injective_reindexing b), π (a b)) ∈ u) (b : auxiliary_index_type (Fin g)) : eve_101 Ω (chain_of_injective_reindexing (a b)) = M *ᵥ eve_101 Ω (chain_of_injective_reindexing b) := by
  obtain ⟨P, hP⟩ := exi_101 s
  obtain ⟨D, hD⟩ : ∃ D : auxiliary_index_type (Fin g) →ₗ[ℚ] V (Fin g), ∀ b, P (D b) = M *ᵥ eve_101 Ω (chain_of_injective_reindexing b) - eve_101 Ω (chain_of_injective_reindexing (a b)) :=
    ⟨(P.symm.toLinearMap ∘ₗ M.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap).restrictScalars ℚ ∘ₗ partial_derivative_relations _ - partial_derivative_relations _ ∘ₗ a, fun b => by
      show P (P.symm (M *ᵥ P (chain_of_injective_reindexing b)) - chain_of_injective_reindexing (a b)) = _
      rw [map_sub, P.apply_symm_apply, hP, hP]⟩
  have m : ∀ b, D b ∈ BranchedFiberData g := fun b => hΛ _ ((B.ker.1 _).1 (by rw [hP, hD, ← sub_self (π (a b))]; exact u.sub_mem (h b) (hπ _)))
  obtain ⟨c, hc⟩ := subadditive_iteration_bound (m b)
  have c0 : c = 0 := exists_residue_relation fun q => homogeneous_gluing_base_change.1 (by
    have e1 : chain_of_injective_reindexing (q • c) = D (q • b) := ((partial_derivative_relations _).map_smul q c).trans (by rw [map_smul, ← hc]; rfl)
    rw [e1]
    exact m _)
  have d0 : D b = 0 := by rw [← hc, c0]; exact (partial_derivative_relations _).map_zero
  exact (sub_eq_zero.1 (by rw [← hD, d0, map_zero])).symm

end CanonicalHeights_1.P.compatible_level_coordinates
