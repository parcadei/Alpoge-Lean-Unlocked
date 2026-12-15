import P.ExistsLiftedGroupAction_M49641
import P.MemLatticeIffExistsEmbedding_M39338
import P.PadicComplexRealization_M04784
import P.IntegralFieldRealization_M66335

namespace PlaneCurveParametrizationData.J

open Matrix int_106 DualLieFrames DualLieFrames.T is_dependent_over_set ComplexArithmetic.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : Equ_100}
  {e : Alg_100 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}

theorem exists_finite_period_values {j : V (Fin g) →+ A} {φ : int_106.bou_100 (e '' M) →* Module.End ℤ A} (h : EquivariantPeriodMap Ω j φ)
    {n : ℕ} (hn : n ≠ 0) : ∃ S : Finset Alg_100, ∀ σ : int_106.bou_100 (e '' M), (∀ z ∈ S, σ.1 (e z) = e z) →
      ∀ a : auxiliary_index_type (Fin g), n • a ∈ NondegenerateAdjointRepresentation _ → φ σ (j (chain_of_injective_reindexing a)) = j (chain_of_injective_reindexing a) := by
  classical
  obtain ⟨-, m, m0, k₂⟩ := h.ker
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  let f : ((Fin g → ℤ) × (Fin g → ℤ)) →+ A := AddMonoidHom.mk' (fun l => j ((n : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier l))
    fun a b => by
      rw [← map_add, ← smul_add]
      congr 2
      ext <;> simp [exists_kernel_vector_or_bounded_multiplier]
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  choose S hS using fun l => h.tor (m * n) (f l) (mul_ne_zero m0 hn) (by
    change (m * n) • j _ = 0
    rw [← map_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ n, smul_inv_smul₀ n0]
    exact k₂ _ (mem_lattice_iff_exists_embedding.2 ⟨l, rfl⟩))
  refine ⟨s.biUnion S, fun σ hσ a ha => ?_⟩
  obtain ⟨l, hl⟩ := mem_lattice_iff_exists_embedding.1 (mem_branched_fiber_iff.2 ha)
  have e₁ : (φ σ).comp f.toIntLinearMap = f.toIntLinearMap := LinearMap.ext_on hs fun x hx =>
    hS x σ fun z hz => hσ z (Finset.mem_biUnion.2 ⟨x, hx, hz⟩)
  have e₂ : f l = j (chain_of_injective_reindexing a) := by
    change j _ = _
    rw [← hl, ← Nat.cast_smul_eq_nsmul ℝ n, inv_smul_smul₀ n0]
  rw [← e₂]
  exact LinearMap.congr_fun e₁ l

theorem EquivariantPeriodMap.exists_equivariant_coordinate_algebra [NumberField M] {j : V (Fin g) →+ A} {φ : int_106.bou_100 (e '' M) →* Module.End ℤ A}
    (h : EquivariantPeriodMap Ω j φ) : ∃ (c : ℂ) (E θ : _) (M' : Equ_100) (_ : NumberField M')
      (Φ : compatible_group_actions M' →* AddMonoid.End (auxiliary_index_type (Fin g) ⧸ NondegenerateAdjointRepresentation (Fin g))), M ≤ M' ∧ c ≠ 0 ∧ PadicComplexRealization e Ω c E θ ∧
      CompatibleTorsionAction E θ Φ ∧ ∀ (γ : compatible_group_actions M') (σ : int_106.bou_100 (e '' M)), (∀ z, σ.1 (e z) = e (γ.1 z)) →
        ∀ a a' : auxiliary_index_type (Fin g), φ σ (j (chain_of_injective_reindexing a)) = j (chain_of_injective_reindexing a') → Φ γ a = a' := by
  classical
  have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨S₀, law⟩ := h.exists_computable_theta_level
  have k₁ := h.ker.1
  let π : auxiliary_index_type (Fin g) →+ A := j.comp (index_to_vector g)
  have hπ : ∀ a, π a = j (chain_of_injective_reindexing a) := fun _ => rfl
  have h_loc_2054 : ∀ a b : auxiliary_index_type (Fin g), (sym (chain_of_injective_reindexing a) (chain_of_injective_reindexing b) : ℂ) = (auxiliary_polynomial_substitution_1 a b : ℚ) := fun a b => by
    simp [sym, auxiliary_polynomial_substitution_1, chain_of_injective_reindexing, dotProduct]
  have key : ∀ σ : int_106.bou_100 (e '' M), (∀ z ∈ S₀, σ.1 (e z) = e z) →
      ∀ K n : ℕ, K ≠ 0 → n ≠ 0 → (∀ b, (2 * K ^ 2) • b ∈ NondegenerateAdjointRepresentation _ → φ σ (π b) = π b) →
      ∃ (U : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin g)) (d : ℂ), (∀ l ∈ NondegenerateAdjointRepresentation _, U l ∈ NondegenerateAdjointRepresentation _) ∧
        (∀ a, K • a ∈ NondegenerateAdjointRepresentation _ → σ.1 (EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing a)) = d * EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing a)) ∧ ∀ a, n • a ∈ NondegenerateAdjointRepresentation _ →
          φ σ (π a) = π (U a) ∧ σ.1 (EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing a)) = d * EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (U a)) ∧
            ∀ b, n • b ∈ NondegenerateAdjointRepresentation _ → σ.1 (ex (auxiliary_polynomial_substitution_1 a b)) = ex (auxiliary_polynomial_substitution_1 (U a) (U b)) := fun σ h₁ K n K0 n0 h₃ => by
    obtain ⟨U, d, u₁, finite_index_system_data⟩ := law σ h₁ (n * (2 * K ^ 2)) (by positivity)
    obtain ⟨U', v₁, v₂⟩ := exists_compatible_representation_maps u₁
    have u₃ : ∀ a, (n * (2 * K ^ 2)) • a ∈ NondegenerateAdjointRepresentation _ → φ σ (π a) = π (U' a) := fun a ha => by
      rw [hπ, hπ, v₁, (finite_index_system_data _ (mem_branched_fiber_iff.2 ha)).1]
    have up : ∀ {c : ℕ} {a : auxiliary_index_type (Fin g)}, c ∣ n * (2 * K ^ 2) → c • a ∈ NondegenerateAdjointRepresentation _ →
        (n * (2 * K ^ 2)) • a ∈ NondegenerateAdjointRepresentation _ := fun ⟨x, hx⟩ ha => by
      rw [hx, mul_comm, mul_smul]
      exact nsmul_mem ha _
    refine ⟨U', d, v₂, fun a ha => ?_, fun a ha => ⟨u₃ a (up (dvd_mul_right _ _) ha),
      v₁ a ▸ (finite_index_system_data _ (mem_branched_fiber_iff.2 (up (dvd_mul_right _ _) ha))).2.1, fun b hb => ?_⟩⟩
    · rw [(finite_index_system_data _ (mem_branched_fiber_iff.2 (up ⟨n * 2 * K, by ring⟩ ha))).2.1, ← v₁,
        norm_identity_of_congruent_action h.sg K0 (fun b hb => ?_) ha]
      refine mem_branched_fiber_iff_1.1 (k₁ (AddMonoidHom.mem_ker.2 ?_))
      rw [← hπ, map_sub, ← u₃ b (up (dvd_mul_left _ _) hb), h₃ b hb, sub_self]
    · rw [← h_loc_2054, ← h_loc_2054, v₁, v₁]
      exact (finite_index_system_data _ (mem_branched_fiber_iff.2 (up (dvd_mul_right _ _) ha))).2.2 _
        (mem_branched_fiber_iff.2 (up (dvd_mul_right _ _) hb))
  have triv : ∀ σ : int_106.bou_100 (e '' M), (∀ z, σ.1 (e z) = e z) → ∀ a, φ σ (π a) = π a :=
    fun σ hσ a => by
      obtain ⟨n, n0, hn⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
      obtain ⟨S, hS⟩ := exists_finite_period_values h n0
      exact hS σ (fun z _ => hσ z) a hn
  obtain ⟨x₀, x1, deformed_anticommutator⟩ := dense_rat.exists_mem_open (isOpen_ne_fun h.sg.integral_of_derivation_valuation_bounds.continuous_of_power_perturbation_bound
    continuous_const) (Function.ne_iff.1 h.sg.automorphic_norm_ne_zero)
  obtain ⟨a₀, rfl⟩ := IntegralPolynomials_4.exists_preimage_of_is_rat x1
  replace deformed_anticommutator : EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing a₀) ≠ 0 := deformed_anticommutator
  obtain ⟨n₀, n0, hn⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a₀
  choose θ hθ using fun a : auxiliary_index_type (Fin g) => mem_range_of_fixed_by_aut e (x := EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing a) / EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing a₀)) fun σ hσ => by
    obtain ⟨k, com_109, hk⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
    let σ' : int_106.bou_100 (e '' M) := ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ z⟩
    obtain ⟨U, d, -, u, -⟩ := key σ' (fun z _ => hσ z) (k * n₀) 1 (mul_ne_zero com_109 n0) one_ne_zero
      fun b _ => triv σ' hσ b
    have shifted_commutator_sandwich_eq_zero : σ _ = _ := u a (by rw [mul_comm, mul_smul]; exact nsmul_mem hk _)
    have mul_106 : σ _ = _ := u a₀ (by rw [mul_smul]; exact nsmul_mem hn _)
    have d0 : d ≠ 0 := fun c => (map_ne_zero σ).2 deformed_anticommutator (by rw [mul_106, c, zero_mul])
    rw [map_div₀, shifted_commutator_sandwich_eq_zero, mul_106, mul_div_mul_left _ _ d0]
  choose E hE using fun t : ℚ => mem_range_of_is_algebraic_1 e (x := ex t)
    (let _ := e.toAlgebra; (AdjointGeneratingTriple.algebraic_ex_rational t).tower_top Alg_100)
  obtain ⟨S, hS⟩ := exists_finite_period_values h (n := 2 * n₀ ^ 2) (by positivity)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ((S₀ ∪ S : Finset Alg_100) : Set Alg_100)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨M', _, le, hM⟩ : ∃ (M' : Equ_100) (_ : NumberField M'), M ≤ M' ∧ ∀ z ∈ S₀ ∪ S, z ∈ M' :=
    ⟨M ⊔ IntermediateField.adjoin ℚ ((S₀ ∪ S : Finset Alg_100) : Set Alg_100), ⟨⟩, le_sup_left, fun z hz =>
      (le_sup_right : _ ≤ M ⊔ _) (IntermediateField.subset_adjoin _ _ hz)⟩
  choose s hs using fun γ : compatible_group_actions M' => show ∃ σ : int_106.bou_100 (e '' M), ∀ z, σ.1 (e z) = e (γ.1 z) by
    obtain ⟨σ, hσ⟩ := exists_complex_aut_extension e γ.1
    exact ⟨⟨σ, by rintro _ ⟨z, hz, rfl⟩; rw [hσ, γ.2 z (le hz)]⟩, hσ⟩
  have ind : ∀ (σ σ' : int_106.bou_100 (e '' M)), (∀ z, σ.1 (e z) = σ'.1 (e z)) →
      ∀ a, φ σ (π a) = φ σ' (π a) := fun σ σ' q a => by
    have := triv (σ'⁻¹ * σ) (fun z => by
      change σ'.1.symm (σ.1 (e z)) = _
      rw [q, RingEquiv.symm_apply_apply]) a
    conv_rhs => rw [← this, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  have lw : ∀ (γ : compatible_group_actions M') (N : ℕ), N ≠ 0 → ∃ U, ContinuousAutomorphismLift E θ γ.1 N U ∧
      ∀ a : auxiliary_index_type (Fin g), N • a ∈ NondegenerateAdjointRepresentation _ → φ (s γ) (π a) = π (U a) := fun γ N is_compatible_lie_extension => by
    obtain ⟨U, d, u₁, finite_index_system_data, u₃⟩ := key (s γ)
      (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_left _ hz))]) n₀ N n0 is_compatible_lie_extension
      fun b hb => hS _ (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_right _ hz))]) b hb
    have d0 : d ≠ 0 := fun c => (map_ne_zero (s γ).1).2 deformed_anticommutator (by rw [finite_index_system_data a₀ hn, c, zero_mul])
    refine ⟨U, ⟨u₁, fun a ha => ⟨e.injective ?_, fun b hb => e.injective ?_⟩⟩,
      fun a ha => (u₃ a ha).1⟩
    · rw [← hs, hθ, hθ, map_div₀, (u₃ a ha).2.1, finite_index_system_data a₀ hn, mul_div_mul_left _ _ d0]
    · rw [← hs, hE, hE]
      exact (u₃ a ha).2.2 b hb
  have ex' : ∀ (γ : compatible_group_actions M') a, ∃ a', φ (s γ) (π a) = π a' ∧ (a ∈ NondegenerateAdjointRepresentation _ → a' ∈ NondegenerateAdjointRepresentation _) := fun γ a => by
    obtain ⟨N, is_compatible_lie_extension, hN⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
    obtain ⟨U, u1, mem_subfield_of_algebraic_sequence⟩ := lw γ N is_compatible_lie_extension
    exact ⟨U a, mem_subfield_of_algebraic_sequence a hN, u1.1 a⟩
  let α : compatible_group_actions M' → π.range →+ π.range := fun γ =>
    ((φ (s γ)).toAddMonoidHom.comp π.range.subtype).codRestrict _ (by
      rintro ⟨_, a, rfl⟩
      obtain ⟨a', q, -⟩ := ex' γ a
      exact ⟨a', q.symm⟩)
  obtain ⟨Φ, hΦ⟩ := exists_lifted_group_action (L := NondegenerateAdjointRepresentation (Fin g)) π.rangeRestrict
    (fun a ha => mem_branched_fiber_iff_1.1 (k₁ (congrArg Subtype.val ha :))) α
    (by
      rintro ⟨_, a, rfl⟩
      exact Subtype.ext (triv _ (hs 1) a))
    (by
      rintro γ γ' ⟨_, a, rfl⟩
      refine Subtype.ext ((ind _ (s γ * s γ') (fun z => ?_) a).trans (by rw [map_mul]; rfl))
      change _ = (s γ).1 ((s γ').1 _)
      rw [hs, hs, hs]
      rfl)
    fun γ a => (ex' γ a).imp fun a' q => ⟨Subtype.ext q.1, q.2⟩
  replace hΦ : ∀ γ (a a' : auxiliary_index_type (Fin g)), φ (s γ) (π a) = π a' → Φ γ a = a' :=
    fun γ a a' q => hΦ γ a a' (Subtype.ext q)
  refine ⟨_, E, θ, M', inferInstance, Φ, le, deformed_anticommutator, ⟨h.sg, hE, fun a => by
    rw [hθ, mul_div_cancel₀ _ deformed_anticommutator]⟩, ⟨fun γ N is_compatible_lie_extension => (lw γ N is_compatible_lie_extension).imp fun U u =>
      ⟨u.1, fun a ha => hΦ γ a _ (u.2 a ha)⟩, fun N is_compatible_lie_extension => ?_⟩, fun γ σ q a a' c =>
      hΦ γ a a' ((ind _ σ (fun z => by rw [hs, q]) a).trans c)⟩
  obtain ⟨Z, int_109⟩ := exists_finite_period_values h is_compatible_lie_extension
  refine ⟨Z, fun γ q y hy => ?_⟩
  induction y using QuotientAddGroup.induction_on with | H a => ?_
  exact hΦ γ a a (int_109 _ (fun z hz => by rw [hs, q z hz]) a
    ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy))

end PlaneCurveParametrizationData.J
