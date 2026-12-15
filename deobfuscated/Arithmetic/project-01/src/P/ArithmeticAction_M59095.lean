import P.Core_M97261
import P.ParameterIdentities_M80337
import P.ExistsLocalIntegralOfValuationMem_M03451
import P.FiniteGaloisOrbit_M30304
import P.PolynomialExpressionBoundMapOfMonomial_M35008
import P.ValuationBoundOfDerivationStability_M72755
import P.HypersurfaceBoundOfJacobian_M01389
import P.PolynomialExpressionBoundMapOfMonomial_M11443
import P.IntegralLieBracketBasis_M57815

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module
noncomputable section
namespace finite_place_sum.ControlledFiberMap

variable {K M : Equ_100} {A B C : Abe_100 K} {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A}

def period_endomorphism_algebra (Ω : Matrix (Fin g) (Fin g) ℂ) : Subalgebra ℚ (End ℚ (auxiliary_index_type (Fin g))) :=
  Subalgebra.centralizer ℚ {y | period_linear_map_condition Ω y}

theorem mem_period_endomorphism_algebra_iff {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) {u} : u ∈ period_endomorphism_algebra Ω ↔ ParameterIdentities Ω u := by
  exact ⟨fun k => parameter_identities_of_commute h fun y c => (k y c).symm, fun k y c => (c u k).symm⟩

theorem TorsionUniformization_1.weight_lt_of_boundary_bound (h : TorsionUniformization_1 A X π) {G : AddSubgroup (PairedCoreHypotheses.TranslatedThresholdFamily A)} [Finite G] : ControlledLocalParameters.IntegralLieBracketBasis (G.comap π) := by
  obtain ⟨k, m, m₀, l⟩ := h.ker
  refine ⟨?_, fun a => ?_⟩
  · obtain ⟨-, b, -, hb⟩ := exists_basis_integral_repr (n := Fin g)
    have c : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    refine (Submodule.fg_iff_addSubgroup_fg (AddSubgroup.toIntSubmodule (G.comap π))).1
      ((Submodule.fg_span (Set.finite_range fun i => (Nat.card G : ℚ)⁻¹ • b i)).of_le fun a p => ?_)
    choose z hz using hb (Nat.card G • a) (k (by
      rw [AddMonoidHom.mem_ker, map_nsmul]
      exact congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨π a, p⟩ : G)))))
    rw [← inv_smul_smul₀ c a, Nat.cast_smul_eq_nsmul, ← b.sum_repr (_ • a), Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    rw [hz, smul_comm, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨n, n₀, q⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
    refine ⟨n * m, mul_ne_zero n₀ m₀, ?_⟩
    rw [AddSubgroup.mem_comap, mul_nsmul, l _ q]
    exact zero_mem G

def compatible_endomorphism_pair (π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A) (σ : compatible_group_actions K) (u u' : End ℚ (auxiliary_index_type (Fin g))) (N : ℕ) : Prop :=
  ∀ a a', σ • π a = π a' → σ • π (N • u a) = π (N • u' a')

section
variable {σ τ : compatible_group_actions K} {u u' u'' v v' : End ℚ (auxiliary_index_type (Fin g))} {N N' : ℕ}

theorem compatible_endomorphism_pair.left (h : compatible_endomorphism_pair π σ u u' N) (n : ℕ) : compatible_endomorphism_pair π σ u u' (N * n) := fun a a' e => by
  rw [mul_nsmul, mul_nsmul, map_nsmul, map_nsmul π n, smul_comm, h a a' e]

theorem compatible_endomorphism_pair.right (h : compatible_endomorphism_pair π σ u u' N) (n : ℕ) : compatible_endomorphism_pair π σ u u' (n * N) := mul_comm N n ▸ h.left n

theorem compatible_endomorphism_pair.add (h : compatible_endomorphism_pair π σ u u' N) (k : compatible_endomorphism_pair π σ v v' N) : compatible_endomorphism_pair π σ (u + v) (u' + v') N := fun a a' e => by
  simp only [LinearMap.add_apply, map_add, smul_add, h a a' e, k a a' e]

theorem compatible_endomorphism_pair.mul (h : compatible_endomorphism_pair π σ u u' N) (k : compatible_endomorphism_pair π σ v v' N') : compatible_endomorphism_pair π σ (u * v) (u' * v') (N' * N) :=
  fun a a' e => by simpa only [End.mul_apply, mul_nsmul, map_nsmul u, map_nsmul u'] using h _ _ (k a a' e)

theorem TorsionUniformization_1.action_mem_uniformization_range (h : TorsionUniformization_1 A X π) (σ : compatible_group_actions K) (a : auxiliary_index_type (Fin g)) : ∃ a', σ • π a = π a' := by
  obtain ⟨m, m₀, k⟩ := (h.weight_lt_of_boundary_bound (G := ⊥)).full a
  refine (h.exists_theta_mem_mul_with_smul_identity _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m₀.bot_lt, ?_⟩)).imp fun _ => Eq.symm
  rw [smul_comm, ← map_nsmul, show π (m • a) = 0 from k, smul_zero]

theorem TorsionUniformization_1.torsion_transport_trans (h : TorsionUniformization_1 A X π) (p : compatible_endomorphism_pair π σ u u' N) (q : compatible_endomorphism_pair π τ u' u'' N) : compatible_endomorphism_pair π (τ * σ) u u'' N :=
  fun a a' e => by
    obtain ⟨b, f⟩ := h.action_mem_uniformization_range σ a
    rw [mul_smul, p a b f, q b a' (by rw [← f, ← mul_smul, e])]

theorem TorsionUniformization_1.matrix_lift_unique (h : TorsionUniformization_1 A X π) (n : N ≠ 0) (n' : N' ≠ 0) (p : compatible_endomorphism_pair π σ u u' N) (q : compatible_endomorphism_pair π σ u u'' N') :
    u' = u'' := by
  have k (a) : (N * N') • (u' - u'') a ∈ NondegenerateAdjointRepresentation (Fin g) := h.ker.1 (by
    obtain ⟨b, f⟩ := h.action_mem_uniformization_range σ⁻¹ a
    have f : σ • π b = π a := by rw [← f, smul_inv_smul]
    rw [AddMonoidHom.mem_ker, LinearMap.sub_apply, nsmul_sub, map_sub, ← p.left N' b a f, q.right N b a f,
      sub_self])
  obtain ⟨-, b, -, hb⟩ := exists_basis_integral_repr (n := Fin g)
  refine sub_eq_zero.1 (LinearMap.ext fun a => b.ext_elem fun i => by_contra fun z => ?_)
  rw [LinearMap.zero_apply, map_zero, Finsupp.zero_apply] at z
  obtain ⟨w, e⟩ := hb _ (k ((2 * (N * N' : ℕ) * b.repr ((u' - u'') a) i : ℚ)⁻¹ • a)) i
  have c : ((N * N' : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero n n')
  rw [map_nsmul, map_smul (u' - u''), map_smul b.repr, Finsupp.smul_apply, Finsupp.smul_apply, nsmul_eq_mul, smul_eq_mul] at e
  have : (2 * w : ℚ) = 1 := by
    rw [← e]
    field_simp
  have : 2 * w = 1 := by exact_mod_cast this
  omega

theorem TorsionUniformization_1.exists_nonzero_multiple_preserving_kernel (h : TorsionUniformization_1 A X π) (u : End ℚ (auxiliary_index_type (Fin g))) : ∃ N : ℕ, N ≠ 0 ∧ ∀ a, π a = 0 → π (N • u a) = 0 := by
  obtain ⟨k, m, m₀, l⟩ := h.ker
  obtain ⟨n, n₀, q⟩ := exists_local_integral_of_valuation_mem u
  exact ⟨n * m, mul_ne_zero n₀ m₀, fun a e => by rw [mul_nsmul, l _ (q a (k e))]⟩

theorem TorsionUniformization_1.exists_finite_stabilizer_condition (h : TorsionUniformization_1 A X π) (l : u ∈ period_endomorphism_algebra X.Ω) (n : N ≠ 0) (k : ∀ a, π a = 0 → π (N • u a) = 0) :
    (∀ σ, ∃ u' ∈ period_endomorphism_algebra X.Ω, compatible_endomorphism_pair π σ u u' N) ∧ ∃ S : Finset Alg_100, ∀ σ : compatible_group_actions K, (∀ z ∈ S, σ.1 z = z) →
      compatible_endomorphism_pair π σ u u N := by
  obtain ⟨φ, p, q⟩ := h.hypersurface_bound_of_jacobian h (ψ := N • u) ((mem_period_endomorphism_algebra_iff X.dyadic_quadratic_valuation_bound.sg).1 (nsmul_mem l N)) k
  refine ⟨fun σ => ?_, (arithmetic_polynomial_condition_5.exists_finite_equivariance_support p).imp fun S r σ f a a' e => ?_⟩
  · obtain ⟨ψ, r, t⟩ := h.polynomial_expression_bound_map_of_monomials h (arithmetic_polynomial_condition_5.commuting_lefschetz_conjugate p σ)
    refine ⟨(N : ℚ)⁻¹ • ψ, (period_endomorphism_algebra X.Ω).smul_mem ((mem_period_endomorphism_algebra_iff X.dyadic_quadratic_valuation_bound.sg).2 r) _, fun a a' e => ?_⟩
    rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ N (_ • _), smul_inv_smul₀ (Nat.cast_ne_zero.2 n), ← t,
      ← e]
    change _ = σ • φ (σ⁻¹ • σ • π a)
    rw [inv_smul_smul, q]
    rfl
  · change σ • π ((N • u) a) = π ((N • u) a')
    rw [← q, ← q, ← e, r σ f]

end

theorem TorsionUniformization_1.arithmeticAction_1 (h : TorsionUniformization_1 A X π) : ∃ α : compatible_group_actions K →* (period_endomorphism_algebra X.Ω ≃ₐ[ℚ] period_endomorphism_algebra X.Ω), Finite α.range ∧
    ∀ σ (u : period_endomorphism_algebra X.Ω), (∀ a, π a = 0 → π (u.1 a) = 0) →
      ∀ a a', σ • π a = π a' → σ • π (u.1 a) = π ((α σ u).1 a') := by
  choose N n k using fun u : period_endomorphism_algebra X.Ω => h.exists_nonzero_multiple_preserving_kernel u.1
  choose f m r using fun σ (u : period_endomorphism_algebra X.Ω) => (h.exists_finite_stabilizer_condition u.2 (n u) (k u)).1 σ
  have eq {σ} {u u' : period_endomorphism_algebra X.Ω} {N'} (n' : N' ≠ 0) (p : compatible_endomorphism_pair π σ u.1 u'.1 N') : (⟨f σ u, m σ u⟩ : period_endomorphism_algebra X.Ω) = u' :=
    Subtype.ext (h.matrix_lift_unique (n u) n' (r σ u) p)
  let F (σ) : period_endomorphism_algebra X.Ω →+* period_endomorphism_algebra X.Ω :=
    { toFun := fun u => ⟨f σ u, m σ u⟩
      map_one' := eq one_ne_zero fun a a' e => by simpa using e
      map_zero' := eq one_ne_zero fun a a' _ => by simp
      map_mul' := fun u v => eq (mul_ne_zero (n v) (n u)) ((r σ u).mul (r σ v))
      map_add' := fun u v => eq (mul_ne_zero (n u) (n v)) (((r σ u).left _).add ((r σ v).right _)) }
  let F' : compatible_group_actions K →* period_endomorphism_algebra X.Ω →ₐ[ℚ] period_endomorphism_algebra X.Ω :=
    { toFun := fun σ => (F σ).toRatAlgHom
      map_one' := AlgHom.ext fun u => eq (n u) fun a a' e => by
        have := k u (a - a') (by rw [map_sub, ← e, one_smul, sub_self])
        rwa [map_sub, nsmul_sub, map_sub, sub_eq_zero, ← one_smul (compatible_group_actions K) (π _)] at this
      map_mul' := fun σ τ => AlgHom.ext fun u => eq (mul_ne_zero (n u) (n (F τ u)))
        (h.torsion_transport_trans ((r τ u).left _) ((r σ (F τ u)).right _)) }
  let α := (AlgEquiv.algHomUnitsEquiv ℚ (period_endomorphism_algebra X.Ω)).toMonoidHom.comp F'.toHomUnits
  refine ⟨α, ?_, fun σ u i a a' e => ?_⟩
  · classical
    let b := Module.finBasis ℚ (period_endomorphism_algebra X.Ω)
    choose S hS using fun i => (h.exists_finite_stabilizer_condition (b i).2 (n _) (k _)).2
    let T := Finset.univ.biUnion S
    let ρ (σ : compatible_group_actions K) (z : T) : Alg_100 := σ.1 z
    have exists_common_period_mod_ideal : Function.FactorsThrough α ρ := fun σ τ e => by
      rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
      refine AlgEquiv.toLinearMap_injective (b.ext fun i => eq (n _) (hS i _ fun z p => ?_))
      exact σ.1.symm_apply_eq.2 (congrFun e ⟨z, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, p⟩⟩).symm
    refine (((Set.Finite.pi' fun z : T => ChainMatrixConditions.W.eval_optional_coordinate.finite_galois_orbit (K := K) z).image (Function.extend ρ α 1)).subset ?_).to_subtype
    rintro _ ⟨σ, rfl⟩
    exact ⟨ρ σ, fun z => ⟨σ, rfl⟩, exists_common_period_mod_ideal.extend_apply _ σ⟩
  · obtain ⟨u', p, q⟩ := (h.exists_finite_stabilizer_condition (N := 1) u.2 one_ne_zero (by simpa using i)).1 σ
    rw [show α σ u = ⟨u', p⟩ from eq one_ne_zero q]
    simpa using q a a' e

end finite_place_sum.ControlledFiberMap

end
