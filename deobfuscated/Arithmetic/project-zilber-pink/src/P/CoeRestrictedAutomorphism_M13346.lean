import Mathlib
import P.ExistsBoundedIntegerKernelGenerators_M39599
import P.EventualLinearChangeHeightCriterion_M46262

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis
open NumberField Module
open E (Equ_100 analytic_matrix_condition_17)
open Cardinal

theorem exists_field_equiv_extending_hom {R K L : Type} [Field R] [Countable R] [Field K] [Field L] [Algebra R K]
    [IsAlgClosed K] [IsAlgClosed L] (hK : ℵ₀ < #K) (hKL : #K = #L) (f : R →+* L) :
    ∃ σ : K ≃+* L, ∀ x, σ (algebraMap R K x) = f x := by
  let _ : Algebra R L := f.toAlgebra
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 (algebraMap R K).injective
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2 (algebraMap R L).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
  have h1 : #K = #s := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    Cardinal.mk_le_aleph0 hK
  have h2 : #L = #t := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
    Cardinal.mk_le_aleph0 (hKL ▸ hK)
  obtain ⟨e⟩ := Cardinal.eq.1 (h1.symm.trans (hKL.trans h2))
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let g : Algebra.adjoin R (Set.range ((↑) : s → K)) ≃ₐ[R] Algebra.adjoin R (Set.range ((↑) : t → L)) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv R e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv K L g.toRingEquiv, fun x => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap K L g.toRingEquiv (algebraMap R _ x)
  rw [← IsScalarTower.algebraMap_apply] at h
  rw [h]
  show algebraMap _ L (g (algebraMap R _ x)) = f x
  rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  rfl

theorem number_field_countable_1 (k : Equ_100) [NumberField k] : Countable k :=
  (Module.finBasis ℚ k).equivFun.injective.countable

theorem chart_index_eq_finrank (k : Equ_100) [NumberField k] : (BoundedAnalyticChart k).index = finrank ℚ k := by
  have := number_field_countable_1 k
  let F : InvariantTensorStabilizer → (k →ₐ[ℚ] ℂ) := fun σ => ((σ : ℂ →+* ℂ).toRatAlgHom).comp (IsScalarTower.toAlgHom ℚ k ℂ)
  have hF : ∀ a b : InvariantTensorStabilizer, F a = F b ↔ a⁻¹ * b ∈ BoundedAnalyticChart k := by
    intro a b
    show F a = F b ↔ a⁻¹ * b ∈ fixingSubgroup InvariantTensorStabilizer (k : Set ℂ)
    rw [mem_fixingSubgroup_iff]
    constructor
    · intro h y hy
      have h' : a y = b y := AlgHom.congr_fun h ⟨y, hy⟩
      show a.symm (b y) = y
      rw [← h', a.symm_apply_apply]
    · intro h
      ext y
      have h' : a.symm (b y) = y := h y y.2
      show a y = b y
      exact (congrArg a h').symm.trans (a.apply_symm_apply _)
  have hsurj : Function.Surjective F := by
    intro φ
    obtain ⟨σ, hσ⟩ := exists_field_equiv_extending_hom (R := k) (K := ℂ) (L := ℂ)
      (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum) rfl φ.toRingHom
    exact ⟨σ, AlgHom.ext fun y => hσ y⟩
  let e : InvariantTensorStabilizer ⧸ BoundedAnalyticChart k ≃ (k →ₐ[ℚ] ℂ) :=
    Equiv.ofBijective (Quotient.lift F fun a b h => (hF a b).2 (QuotientGroup.leftRel_apply.1 h))
      ⟨fun x y => Quotient.inductionOn₂ x y fun a b h => QuotientGroup.eq.2 ((hF a b).1 h),
       fun φ => let ⟨σ, h⟩ := hsurj φ; ⟨QuotientGroup.mk σ, h⟩⟩
  rw [Subgroup.index, Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]

def stabilizer_to_field_aut : InvariantTensorStabilizer →* (ℂ ≃ₐ[ℚ] ℂ) where
  toFun σ := RingEquiv.toRatAlgEquiv σ
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

abbrev induced_coordinate_algebra (k : Equ_100) : Equ_100 := IntermediateField.normalClosure ℚ k ℂ

instance normal_intermediate_field (k : Equ_100) [FiniteDimensional ℚ k] : Normal ℚ (induced_coordinate_algebra k) :=
  (Algebra.IsAlgebraic.isNormalClosure_normalClosure (F := ℚ) (K := k) (L := ℂ)
    fun _ => IsAlgClosed.splits _).normal

def stabilizer_action_hom (k : Equ_100) [FiniteDimensional ℚ k] : InvariantTensorStabilizer →* (induced_coordinate_algebra k ≃ₐ[ℚ] induced_coordinate_algebra k) :=
  (AlgEquiv.restrictNormalHom (induced_coordinate_algebra k)).comp stabilizer_to_field_aut

theorem coe_restricted_automorphism (k : Equ_100) [FiniteDimensional ℚ k] (σ : InvariantTensorStabilizer) (x : induced_coordinate_algebra k) :
    ((stabilizer_action_hom k σ x : induced_coordinate_algebra k) : ℂ) = σ x :=
  AlgEquiv.restrictNormalHom_apply (induced_coordinate_algebra k) (stabilizer_to_field_aut σ) x

theorem exists_power_absorbing_constant (c₁ e : ℕ) : ∃ C : ℕ, 5 ≤ C ∧ ∀ A : ℝ, 2 ≤ A → ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ e ≤ A ^ C := by
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * c₁ + e + 3 := ⟨_, rfl⟩
  have h2 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  have h4 : (4 : ℕ) ^ t = 2 ^ t * 2 ^ t := by rw [← mul_pow]; norm_num
  have h_loc_5346 := Nat.mul_le_mul h2 h2
  have hC : (2 * t + 1) * c₁ + e ≤ 4 ^ t := by rw [h4]; nlinarith
  have h_le_83 : 64 ≤ 4 ^ t := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 3 ≤ t by omega))
  have h5 : 5 + 4 ^ t ≤ 2 ^ (2 * t + 1) := by
    have : 2 ^ (2 * t + 1) = 2 * 4 ^ t := by rw [pow_succ, pow_mul]; norm_num; ring
    omega
  refine ⟨4 ^ t, by omega, fun A hA => ?_⟩
  have hA1 : (1 : ℝ) ≤ A := by linarith
  calc ((5 + 4 ^ t : ℕ) : ℝ) ^ c₁ * A ^ e ≤ ((2 : ℝ) ^ (2 * t + 1)) ^ c₁ * A ^ e := by
        gcongr; exact_mod_cast h5
    _ ≤ (A ^ (2 * t + 1)) ^ c₁ * A ^ e := by gcongr
    _ = A ^ ((2 * t + 1) * c₁ + e) := by rw [← pow_mul, ← pow_add]
    _ ≤ A ^ (4 ^ t) := pow_le_pow_right₀ hA1 hC

theorem exists_fixed_subfield (k : Equ_100) [FiniteDimensional ℚ k] (N : Subgroup InvariantTensorStabilizer) :
    ∃ L : Equ_100, ∀ x, x ∈ L ↔ x ∈ induced_coordinate_algebra k ∧ ∀ σ ∈ N, σ x = x := by
  refine ⟨(IntermediateField.fixedField (N.map (stabilizer_action_hom k))).map (induced_coordinate_algebra k).val, fun x => ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map _).1 h
    rw [IntermediateField.mem_fixedField_iff] at hy
    exact ⟨y.2, fun σ hσ => (coe_restricted_automorphism k σ y).symm.trans (congrArg Subtype.val (hy _ ⟨σ, hσ, rfl⟩))⟩
  · rintro ⟨hx, hfix⟩
    refine (IntermediateField.mem_map _).2 ⟨⟨x, hx⟩, ?_, rfl⟩
    rw [IntermediateField.mem_fixedField_iff]
    rintro f ⟨σ, hσ, rfl⟩
    exact Subtype.ext ((coe_restricted_automorphism k σ _).trans (hfix σ hσ))

theorem mem_subgroup_of_fixes_invariants (k : Equ_100) [FiniteDimensional ℚ k] (N : Subgroup InvariantTensorStabilizer) (h_loc_21313 : BoundedAnalyticChart k ≤ N) (ρ : InvariantTensorStabilizer)
    (hρ : ∀ x ∈ induced_coordinate_algebra k, (∀ σ ∈ N, σ x = x) → ρ x = x) : ρ ∈ N := by
  have h1 : stabilizer_action_hom k ρ ∈ IntermediateField.fixingSubgroup
      (IntermediateField.fixedField (N.map (stabilizer_action_hom k))) := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    apply Subtype.ext
    rw [coe_restricted_automorphism]
    exact hρ x x.2 fun σ hσ => (coe_restricted_automorphism k σ x).symm.trans (congrArg Subtype.val (hx _ ⟨σ, hσ, rfl⟩))
  rw [IntermediateField.fixingSubgroup_fixedField] at h1
  obtain ⟨n, hn, h_mem_980⟩ := Subgroup.mem_map.1 h1
  have h2 : n⁻¹ * ρ ∈ N := h_loc_21313 ((mem_fixingSubgroup_iff InvariantTensorStabilizer).2 fun y hy => by
    have h_mem_436 : y ∈ induced_coordinate_algebra k := IntermediateField.le_normalClosure k hy
    have e1 := coe_restricted_automorphism k n ⟨y, h_mem_436⟩
    have e2 := coe_restricted_automorphism k ρ ⟨y, h_mem_436⟩
    rw [h_mem_980] at e1
    show n.symm (ρ y) = y
    rw [← e2, e1, n.symm_apply_apply])
  simpa using N.mul_mem hn h2

theorem is_galois_fixed_field {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (H : Subgroup (E ≃ₐ[F] E)) : IsGalois (IntermediateField.fixedField H) E := by
  apply IsGalois.of_card_aut_eq_finrank
  rw [← Nat.card_congr (IntermediateField.fixingSubgroupEquiv (IntermediateField.fixedField H)).toEquiv,
    IntermediateField.fixingSubgroup_fixedField, IntermediateField.finrank_fixedField_eq_card]

def aut_over_cyclic_fixed_field {F E : Type} [Field F] [Field E] [Algebra F E] (g : E ≃ₐ[F] E) :
    E ≃ₐ[IntermediateField.fixedField (Subgroup.zpowers g)] E :=
  AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun x => by
    have := x.2
    rw [IntermediateField.mem_fixedField_iff] at this
    exact this g (Subgroup.mem_zpowers g)

theorem automorphism_map_apply {F E : Type} [Field F] [Field E] [Algebra F E] (g : E ≃ₐ[F] E) (x : E) :
    aut_over_cyclic_fixed_field g x = g x := rfl

theorem absolute_value_bound_of_valuation_property (h_loc_15655 : analytic_matrix_condition_17) (h_arg_9902 : IntegralValuations_3.valuation_conditions_comap_iff) (hD : _root_.SiegelGeometry.weighted_degree_sequence_condition.scalar_extension_hypothesis) (hR : _root_.SiegelGeometry.weighted_degree_sequence_condition.number_field_valuation_property) : absolute_value_bound_statement := by
  classical
  obtain ⟨c₁, hc₁⟩ := h_loc_15655
  obtain ⟨c₂, hc₂⟩ := hD
  obtain ⟨C, submodule_geometry, hCA⟩ := exists_power_absorbing_constant c₁ ((c₂ + 2) * c₁)
  refine ⟨C, fun N τ r 𝓑 hO hτ hr hU => ?_⟩
  obtain ⟨k, hkf, h_loc_21313⟩ := hO
  have analytic_bound_of_normalizer_reduction : NumberField k := ⟨⟩
  obtain ⟨L, pair_entry_mem_adjoin⟩ := exists_fixed_subfield k N
  have h_loc_21568 : ∀ σ ∈ N, ∀ y ∈ L, σ y = y := fun σ hσ y hy => ((pair_entry_mem_adjoin y).1 hy).2 σ hσ
  have h_loc_23854 : L ≤ induced_coordinate_algebra k := fun y hy => ((pair_entry_mem_adjoin y).1 hy).1
  have h_finite_79 : FiniteDimensional ℚ L :=
    Module.Finite.of_injective (IntermediateField.inclusion h_loc_23854).toLinearMap
      fun a b h => (IntermediateField.inclusion h_loc_23854).toRingHom.injective h
  have h_le_4045 : NumberField L := ⟨⟩
  have h_loc_4797 : N ≤ BoundedAnalyticChart L := fun σ hσ => (mem_fixingSubgroup_iff InvariantTensorStabilizer).2 fun y hy => h_loc_21568 σ hσ y hy
  have lie_103 : N.index ≠ 0 := by
    intro h
    have := Subgroup.index_dvd_of_le h_loc_21313
    rw [chart_index_eq_finrank k, h] at this
    exact (Module.finrank_pos (R := ℚ) (M := k)).ne' (Nat.eq_zero_of_zero_dvd this)
  have hidx : finrank ℚ L ≤ N.index := by
    have := Subgroup.index_dvd_of_le h_loc_4797
    rw [chart_index_eq_finrank L] at this
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero lie_103) this
  have h_loc_21741 : ∀ (σ : InvariantTensorStabilizer) (x : ℂ), x ∈ induced_coordinate_algebra k → σ x ∈ induced_coordinate_algebra k := fun σ x hx =>
    (coe_restricted_automorphism k σ ⟨x, hx⟩) ▸ (stabilizer_action_hom k σ ⟨x, hx⟩).2
  have h_mem_1985 : ∀ x ∈ L, τ⁻¹ x ∈ L := by
    intro x hx
    obtain ⟨h_loc_19113, hfix⟩ := (pair_entry_mem_adjoin x).1 hx
    refine (pair_entry_mem_adjoin _).2 ⟨h_loc_21741 _ _ h_loc_19113, fun σ hσ => ?_⟩
    have h1 : τ (σ (τ⁻¹ x)) = x := hfix _ (hτ σ hσ)
    calc σ (τ⁻¹ x) = τ⁻¹ (τ (σ (τ⁻¹ x))) := (τ.symm_apply_apply _).symm
      _ = τ⁻¹ x := by rw [h1]
  let mem_range_iff_exists_quotient : L →+* L :=
    { toFun := fun x => ⟨τ⁻¹ x, h_mem_1985 x x.2⟩
      map_one' := Subtype.ext (map_one (τ⁻¹ : InvariantTensorStabilizer))
      map_mul' := fun x y => Subtype.ext (map_mul (τ⁻¹ : InvariantTensorStabilizer) (x : ℂ) (y : ℂ))
      map_zero' := Subtype.ext (map_zero (τ⁻¹ : InvariantTensorStabilizer))
      map_add' := fun x y => Subtype.ext (map_add (τ⁻¹ : InvariantTensorStabilizer) (x : ℂ) (y : ℂ)) }
  let φ : L →ₐ[ℚ] L := mem_range_iff_exists_quotient.toRatAlgHom
  let u : L ≃ₐ[ℚ] L := AlgEquiv.ofBijective φ (AlgHom.bijective φ)
  let σ₀ : L ≃ₐ[ℚ] L := u.symm
  have h_ne_zero_819 : ∀ y : L, ((σ₀ y : L) : ℂ) = τ y := by
    intro y
    have e1 : τ⁻¹ ((σ₀ y : L) : ℂ) = y := congrArg Subtype.val (u.apply_symm_apply y)
    calc ((σ₀ y : L) : ℂ) = τ (τ⁻¹ ((σ₀ y : L) : ℂ)) := (τ.apply_symm_apply _).symm
      _ = τ y := by rw [e1]
  let CyclotomicBaseField := IntermediateField.fixedField (Subgroup.zpowers σ₀)
  have h_loc_14623 : NumberField CyclotomicBaseField := ⟨⟩
  have h_loc_22745 : IsGalois CyclotomicBaseField L := is_galois_fixed_field _
  let σ : L ≃ₐ[CyclotomicBaseField] L := aut_over_cyclic_fixed_field σ₀
  set A : ℝ := (N.index : ℝ) + Real.log r + 𝓑.card + 2 with hA
  set X : ℝ := A ^ C with hX
  obtain ⟨h_arg_6813, h_arg_1581⟩ : ∃ s : Finset ℕ, s = 𝓑.filter (fun b : ℕ => 0 < b ∧ (b : ℝ) ≤ X) := ⟨_, rfl⟩
  have h_iff_3 : ∀ b, b ∈ h_arg_6813 ↔ b ∈ 𝓑 ∧ 0 < b ∧ (b : ℝ) ≤ X := fun b => by rw [h_arg_1581, Finset.mem_filter]
  obtain ⟨r', hr'⟩ : ∃ m : ℕ, m = r * (discr L).natAbs * ∏ b ∈ h_arg_6813, b := ⟨_, rfl⟩
  have has_matrix_derivative_at_ratio : 0 < (discr L).natAbs := Int.natAbs_pos.2 (discr_ne_zero L)
  have hP : 0 < ∏ b ∈ h_arg_6813, b := Finset.prod_pos fun b hb => ((h_iff_3 b).1 hb).2.1
  have h_ne_zero_529 : (0 : ℕ) < r' := hr' ▸ Nat.mul_pos (Nat.mul_pos hr has_matrix_derivative_at_ratio) hP
  obtain ⟨p, Q, hp, hpr, hQ, hnorm, h_loc_15541, noe_100⟩ := hc₁ CyclotomicBaseField L σ r' h_ne_zero_529
  have h_loc_20017 : (discr L).natAbs ∣ r' := ⟨r * ∏ b ∈ h_arg_6813, b, by rw [hr']; ring⟩
  have hpd : ¬ (p : ℤ) ∣ discr L := fun h => hpr ((Int.natCast_dvd.1 h).trans h_loc_20017)
  obtain ⟨v, h_loc_5678, wed_100, -, -⟩ := h_arg_9902 CyclotomicBaseField L (algebraMap L ℂ) σ p Q hp hpd hQ hnorm h_loc_15541
  have hρ : τ⁻¹ * v.σ ∈ N := mem_subgroup_of_fixes_invariants k N h_loc_21313 _ fun x h_loc_19113 hfix => by
    have hxL : x ∈ L := (pair_entry_mem_adjoin x).2 ⟨h_loc_19113, hfix⟩
    have e' : v.σ x = τ x := (wed_100 ⟨x, hxL⟩).trans (h_ne_zero_819 ⟨x, hxL⟩)
    change τ.symm (v.σ x) = x
    rw [e', τ.symm_apply_apply]
  have h_loc_2301 : ∀ ℓ ∈ (discr L).natAbs.primeFactors, ℓ ∈ r.primeFactors := by
    intro ℓ hℓ
    rw [Nat.mem_primeFactors] at hℓ ⊢
    obtain ⟨h_mem_964, h_loc_20164, -⟩ := hℓ
    refine ⟨h_mem_964, ?_, hr.ne'⟩
    by_contra hnd
    obtain ⟨O, σ', h0, hI, a, ha, eva_108⟩ := hR L ℓ h_mem_964 (Int.natCast_dvd.2 h_loc_20164)
    exact eva_108 (h_loc_21568 σ' (hU ℓ O σ' h_mem_964 hnd h0 hI) a ha)
  have hS : ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ ≤ Real.log r := by
    have hne_102 : ∀ ℓ ∈ r.primeFactors, ℓ ≠ 0 := fun ℓ hℓ => (Nat.prime_of_mem_primeFactors hℓ).ne_zero
    calc _ ≤ ∑ ℓ ∈ r.primeFactors, Real.log ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg h_loc_2301 fun ℓ _ _ => Real.log_natCast_nonneg ℓ
      _ = Real.log ((∏ ℓ ∈ r.primeFactors, ℓ : ℕ) : ℝ) := by
          rw [Nat.cast_prod, Real.log_prod]
          intro ℓ hℓ
          exact Nat.cast_ne_zero.2 (hne_102 ℓ hℓ)
      _ ≤ Real.log r := Real.log_le_log
          (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 hne_102)))
          (Nat.cast_le.2 (Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r)))
  have hS0 : 0 ≤ ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ :=
    Finset.sum_nonneg fun ℓ _ => Real.log_natCast_nonneg ℓ
  have h_le_5905 : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have h_lt_733 : (0 : ℝ) ≤ N.index := Nat.cast_nonneg _
  have hcard0 : (0 : ℝ) ≤ 𝓑.card := Nat.cast_nonneg _
  have hA2 : 2 ≤ A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have h_le_6861 : Real.log r ≤ A := by linarith
  have hcard : (𝓑.card : ℝ) ≤ A := by linarith
  have hnA : (finrank ℚ L : ℝ) ≤ A := by
    have : (finrank ℚ L : ℝ) ≤ N.index := by exact_mod_cast hidx
    linarith
  have h_le_5632 : 0 ≤ Real.log A := Real.log_nonneg hA1
  have h_le_7367 : Real.log A ≤ A := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_diff_61 : Real.log |(discr L : ℝ)| ≤ A ^ (c₂ + 1) := by
    refine (hc₂ L).trans ?_
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hnA _) (hS.trans h_le_6861) hS0 (by positivity)
  have h_le_6173 : 0 ≤ Real.log |(discr L : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    exact_mod_cast this
  have h_loc_13968 : Real.log r' = Real.log r + Real.log |(discr L : ℝ)| + ∑ b ∈ h_arg_6813, Real.log b := by
    have e1 : ((r' : ℕ) : ℝ) = (r : ℝ) * |(discr L : ℝ)| * ∏ b ∈ h_arg_6813, (b : ℝ) := by
      rw [hr']; push_cast [Nat.cast_natAbs, Int.cast_abs]; ring
    have n1 : (r : ℝ) ≠ 0 := (Nat.cast_pos.2 hr).ne'
    have power_growth_estimate_of_le_pow : |(discr L : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 (discr_ne_zero L))
    have polynomial_bound_by_sixth_power : ∀ b ∈ h_arg_6813, (b : ℝ) ≠ 0 := fun b hb => Nat.cast_ne_zero.2 ((h_iff_3 b).1 hb).2.1.ne'
    rw [e1, Real.log_mul (mul_ne_zero n1 power_growth_estimate_of_le_pow) (Finset.prod_ne_zero_iff.2 polynomial_bound_by_sixth_power), Real.log_mul n1 power_growth_estimate_of_le_pow,
      Real.log_prod polynomial_bound_by_sixth_power]
  have h_loc_16756 : ∑ b ∈ h_arg_6813, Real.log b ≤ 𝓑.card * (C * Real.log A) := by
    calc ∑ b ∈ h_arg_6813, Real.log b ≤ ∑ b ∈ h_arg_6813, Real.log X := Finset.sum_le_sum fun b hb =>
          Real.log_le_log (Nat.cast_pos.2 ((h_iff_3 b).1 hb).2.1) ((h_iff_3 b).1 hb).2.2
      _ = h_arg_6813.card * Real.log X := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 𝓑.card * (C * Real.log A) := by
          rw [hX, Real.log_pow]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_arg_1581 ▸ Finset.card_filter_le _ _)
            (mul_nonneg (Nat.cast_nonneg _) h_le_5632)
  have h_loc_6647 : A ≤ A ^ (c₂ + 2) := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have h_le_2824 : A ^ (c₂ + 1) ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have h_loc_22627 : A ^ 2 ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have hSig : (𝓑.card : ℝ) * (C * Real.log A) ≤ C * A ^ (c₂ + 2) := by
    calc (𝓑.card : ℝ) * (C * Real.log A) ≤ A * (C * A) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left h_le_7367 (Nat.cast_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) h_le_5632) (by linarith)
      _ = C * A ^ 2 := by ring
      _ ≤ C * A ^ (c₂ + 2) := mul_le_mul_of_nonneg_left h_loc_22627 (Nat.cast_nonneg _)
  have h_loc_19016 : (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 ≤
      ((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2) := by
    rw [h_loc_13968]
    push_cast
    nlinarith
  have h_lt_888 : 0 ≤ (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 := by
    have := Real.log_natCast_nonneg r'
    positivity
  have hpX : (p : ℝ) ≤ X := by
    calc (p : ℝ) ≤ ((finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2) ^ c₁ := noe_100
      _ ≤ (((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2)) ^ c₁ := pow_le_pow_left₀ h_lt_888 h_loc_19016 _
      _ = ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ ((c₂ + 2) * c₁) := by rw [mul_pow, ← pow_mul]
      _ ≤ A ^ C := hCA A hA2
  refine ⟨p, v, h_loc_5678, fun h => hpr (h.trans ⟨(discr L).natAbs * ∏ b ∈ h_arg_6813, b, by rw [hr']; ring⟩),
    fun hb => hpr ((Finset.dvd_prod_of_mem (fun b : ℕ => b) ((h_iff_3 p).2 ⟨hb, hp.pos, hpX⟩)).trans
      ⟨r * (discr L).natAbs, by rw [hr']; ring⟩), hρ, hpX⟩

end finite_scale_index.integral_polynomial_hypothesis
