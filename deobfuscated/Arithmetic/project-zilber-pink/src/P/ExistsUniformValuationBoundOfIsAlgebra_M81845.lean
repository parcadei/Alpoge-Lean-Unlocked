import Mathlib
import P.ExistsBoundedIntegerKernelGenerators_M39599

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis
open Matrix LieModule LieAlgebra finite_scale_index.L
open finitary_prime_condition (WeightedIrreducibilityBounds EquivariantProjection)
open indexed_polynomial_row (polynomial_base exists_spanning_field_generators)
open LieAlgebra.IsKilling

section h_arg_2928
variable {n : ℕ} (L : IntegralLieBracket n)

def lie_bracket_space (_L : IntegralLieBracket n) : Type := Fin n → ℂ
instance lie_bracket_space.lie_carrier_add_comm_group : AddCommGroup (lie_bracket_space L) := inferInstanceAs (AddCommGroup (Fin n → ℂ))
instance lie_bracket_space.is_integral_quotient_of_prime_tests : Module ℂ (lie_bracket_space L) := inferInstanceAs (Module ℂ (Fin n → ℂ))
instance lie_bracket_space.fderiv_block_component : FiniteDimensional ℂ (lie_bracket_space L) := inferInstanceAs (FiniteDimensional ℂ (Fin n → ℂ))
def lie_bracket_space.v : lie_bracket_space L ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.refl ℂ (Fin n → ℂ)
instance lie_bracket_space.mul_mem_both : LieRing (lie_bracket_space L) :=
  { lie_bracket_space.lie_carrier_add_comm_group L with
    bracket := fun x y => (lie_bracket_space.v L).symm (ad L ℂ (lie_bracket_space.v L x) *ᵥ lie_bracket_space.v L y)
    add_lie := fun x y z => by
      apply (lie_bracket_space.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, ad_add_3, add_mulVec]
    lie_add := fun x y z => by
      apply (lie_bracket_space.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, mulVec_add]
    lie_self := fun x => by
      apply (lie_bracket_space.v L).injective
      simp only [map_zero, ad_mul_vec_self_1]
    leibniz_lie := fun x y z => by
      apply (lie_bracket_space.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply]
      exact exists_section_derivative_matrix (L := L) _ _ _ }
instance lie_bracket_space.la : LieAlgebra ℂ (lie_bracket_space L) :=
  { lie_bracket_space.is_integral_quotient_of_prime_tests L with
    lie_smul := fun c x y => by
      apply (lie_bracket_space.v L).injective
      show lie_bracket_space.v L ((lie_bracket_space.v L).symm (ad L ℂ (lie_bracket_space.v L x) *ᵥ lie_bracket_space.v L (c • y))) =
        lie_bracket_space.v L (c • (lie_bracket_space.v L).symm (ad L ℂ (lie_bracket_space.v L x) *ᵥ lie_bracket_space.v L y))
      simp only [map_smul, LinearEquiv.apply_symm_apply, mulVec_smul] }

theorem lie_bracket_space.exists_integral_commutator_expansion (x y : lie_bracket_space L) : lie_bracket_space.v L ⁅x, y⁆ = ad L ℂ (lie_bracket_space.v L x) *ᵥ lie_bracket_space.v L y :=
  LinearEquiv.apply_symm_apply _ _

variable {L}
def fixed_lie_subalgebra (e : transform_compatible n ℂ) (he : ∀ a, e *ᵥ a = a → ad L ℂ a * e = e * ad L ℂ a) : LieSubalgebra ℂ (lie_bracket_space L) where
  carrier := {x | e *ᵥ lie_bracket_space.v L x = lie_bracket_space.v L x}
  add_mem' := fun {a b} ha hb => by
    show e *ᵥ lie_bracket_space.v L (a + b) = lie_bracket_space.v L (a + b)
    rw [map_add, mulVec_add, ha, hb]
  zero_mem' := by
    show e *ᵥ lie_bracket_space.v L 0 = lie_bracket_space.v L 0
    rw [map_zero, mulVec_zero]
  smul_mem' := fun c x hx => by
    show e *ᵥ lie_bracket_space.v L (c • x) = lie_bracket_space.v L (c • x)
    rw [map_smul, mulVec_smul, hx]
  lie_mem' := fun {a b} ha hb => by
    show e *ᵥ lie_bracket_space.v L ⁅a, b⁆ = lie_bracket_space.v L ⁅a, b⁆
    rw [lie_bracket_space.exists_integral_commutator_expansion, mulVec_mulVec, ← he _ ha, ← mulVec_mulVec, hb]

theorem fixed_lie_subalgebra.pow_mul_mem_of_span_mul_le {e : transform_compatible n ℂ} (he : ∀ a, e *ᵥ a = a → ad L ℂ a * e = e * ad L ℂ a) (x : lie_bracket_space L) :
    x ∈ fixed_lie_subalgebra e he ↔ e *ᵥ lie_bracket_space.v L x = lie_bracket_space.v L x := Iff.rfl

theorem AdmissibleHeightParameters.idempotent_mul_vec_of_mem_range {e : transform_compatible n ℂ} (h2 : e * e = e) {x : Fin n → ℂ} (hx : x ∈ LinearMap.range e.mulVecLin) :
    e *ᵥ x = x := by
  obtain ⟨y, rfl⟩ := hx
  simp only [Matrix.mulVecLin_apply, mulVec_mulVec, h2]

theorem AdmissibleHeightParameters.fixed_vector_mem_range {e : transform_compatible n ℂ} {x : Fin n → ℂ} (hx : e *ᵥ x = x) : x ∈ LinearMap.range e.mulVecLin :=
  ⟨x, hx⟩

theorem fixed_lie_subalgebra.exists_integral_polynomial_simple_root {e : transform_compatible n ℂ} (hs : WeightedIrreducibilityBounds L e) : LieAlgebra.IsSimple ℂ (fixed_lie_subalgebra e hs.2.2.1) := by
  obtain ⟨h1, -, h3, ⟨a, ha⟩, h5⟩ := hs
  refine ⟨fun I => ?_, ?_⟩
  · let V : Submodule ℂ (Fin n → ℂ) := (I : Submodule ℂ (fixed_lie_subalgebra e h3)).map ((lie_bracket_space.v L).toLinearMap ∘ₗ (fixed_lie_subalgebra e h3).toSubmodule.subtype)
    have hV : V ≤ LinearMap.range e.mulVecLin := by
      rintro _ ⟨x, -, rfl⟩
      exact AdmissibleHeightParameters.fixed_vector_mem_range x.2
    have hinv : ∀ b, ∀ y ∈ V, ad L ℂ (e *ᵥ b) *ᵥ y ∈ V := by
      rintro b _ ⟨x, hx, rfl⟩
      have hb : (lie_bracket_space.v L).symm (e *ᵥ b) ∈ fixed_lie_subalgebra e h3 := by
        show e *ᵥ lie_bracket_space.v L ((lie_bracket_space.v L).symm (e *ᵥ b)) = lie_bracket_space.v L ((lie_bracket_space.v L).symm (e *ᵥ b))
        rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, h1]
      refine ⟨⁅(⟨_, hb⟩ : fixed_lie_subalgebra e h3), x⁆, I.lie_mem hx, ?_⟩
      show lie_bracket_space.v L ⁅(lie_bracket_space.v L).symm (e *ᵥ b), (x : lie_bracket_space L)⁆ = _
      rw [lie_bracket_space.exists_integral_commutator_expansion, LinearEquiv.apply_symm_apply]
      rfl
    rcases h5 V hV hinv with h | h
    · left
      rw [eq_bot_iff]
      intro x hx
      have : lie_bracket_space.v L x.1 ∈ V := ⟨x, hx, rfl⟩
      rw [h, Submodule.mem_bot] at this
      rw [LieSubmodule.mem_bot]
      exact Subtype.ext ((lie_bracket_space.v L).injective (by simpa using this))
    · right
      rw [eq_top_iff]
      intro x _
      have : lie_bracket_space.v L x.1 ∈ V := by rw [h]; exact AdmissibleHeightParameters.fixed_vector_mem_range x.2
      obtain ⟨y, hy, hxy⟩ := this
      have : y = x := Subtype.ext ((lie_bracket_space.v L).injective hxy)
      exact this ▸ hy
  · intro hab
    apply ha
    have key : ∀ u : Fin n → ℂ, ad L ℂ (e *ᵥ a) *ᵥ (e *ᵥ u) = 0 := by
      intro u
      have hx : (lie_bracket_space.v L).symm (e *ᵥ a) ∈ fixed_lie_subalgebra e h3 := by
        show e *ᵥ lie_bracket_space.v L ((lie_bracket_space.v L).symm (e *ᵥ a)) = _
        rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, h1]
      have hy : (lie_bracket_space.v L).symm (e *ᵥ u) ∈ fixed_lie_subalgebra e h3 := by
        show e *ᵥ lie_bracket_space.v L ((lie_bracket_space.v L).symm (e *ᵥ u)) = _
        rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, h1]
      have := congrArg (fun z : fixed_lie_subalgebra e h3 => lie_bracket_space.v L z.1) (hab.trivial ⟨_, hx⟩ ⟨_, hy⟩)
      simp only [LieSubalgebra.coe_bracket, lie_bracket_space.exists_integral_commutator_expansion, LinearEquiv.apply_symm_apply] at this
      simpa using this
    refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, key u, zero_mulVec]

theorem AdmissibleHeightParameters.is_semisimple_ad_of_commuting {A : transform_compatible n ℂ} (hA : (minpoly ℂ A).Separable) {x : Fin n → ℂ} (h : A *ᵥ (A *ᵥ x) = 0) :
    A *ᵥ x = 0 := by
  have hf : Module.End.IsSemisimple (Matrix.toLin' A) := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hA.squarefree
    have := minpoly.aeval ℂ (Matrix.toLin' A)
    rwa [Matrix.minpoly_toLin'] at this
  have hx : x ∈ Module.End.genEigenspace (Matrix.toLin' A) 0 ((2 : ℕ) : ℕ∞) := by
    rw [Module.End.mem_genEigenspace_nat]
    simpa [pow_two, Matrix.toLin'_apply] using h
  rw [hf.isFinitelySemisimple.genEigenspace_eq_eigenspace 0 (by exact_mod_cast (two_pos : 0 < 2)), Module.End.mem_eigenspace_iff] at hx
  simpa [Matrix.toLin'_apply] using hx

end h_arg_2928

section h_arg_8012
variable {n : ℕ} {L : IntegralLieBracket n} {e : transform_compatible n ℂ} {𝔰 : polynomial_base n ℂ}

abbrev associated_lie_subalgebra_1 (hs : WeightedIrreducibilityBounds L e) : LieSubalgebra ℂ (lie_bracket_space L) := fixed_lie_subalgebra e hs.2.2.1

theorem AdmissibleHeightParameters.projection_fixes_subspace (hc : PairedAnticommutationRelations L e 𝔰) {b : Fin n → ℂ} (hb : b ∈ 𝔰) : e *ᵥ b = b := ((hc.1 b).1 hb).1

def irreducible_lie_subalgebra (hs : WeightedIrreducibilityBounds L e) (hc : PairedAnticommutationRelations L e 𝔰) : LieSubalgebra ℂ (associated_lie_subalgebra_1 hs) where
  carrier := {x | lie_bracket_space.v L x.1 ∈ 𝔰}
  add_mem' := fun {a b} ha hb => by
    change lie_bracket_space.v L (a.1 + b.1) ∈ 𝔰
    rw [map_add]; exact 𝔰.add_mem ha hb
  zero_mem' := by
    change lie_bracket_space.v L (0 : lie_bracket_space L) ∈ 𝔰
    rw [map_zero]; exact 𝔰.zero_mem
  smul_mem' := fun c x hx => by
    change lie_bracket_space.v L (c • x.1) ∈ 𝔰
    rw [map_smul]; exact 𝔰.smul_mem c hx
  lie_mem' := fun {a b} ha hb => by
    change lie_bracket_space.v L ⁅a.1, b.1⁆ ∈ 𝔰
    rw [lie_bracket_space.exists_integral_commutator_expansion, ((hc.1 _).1 hb).2 _ ha]; exact 𝔰.zero_mem

theorem irreducible_lie_subalgebra.pow_mul_mem_of_span_mul_le (hs : WeightedIrreducibilityBounds L e) (hc : PairedAnticommutationRelations L e 𝔰) (x : associated_lie_subalgebra_1 hs) : x ∈ irreducible_lie_subalgebra hs hc ↔ lie_bracket_space.v L x.1 ∈ 𝔰 := Iff.rfl

instance irreducible_lie_subalgebra.norm_bound_operator_action (hs : WeightedIrreducibilityBounds L e) (hc : PairedAnticommutationRelations L e 𝔰) : IsLieAbelian (irreducible_lie_subalgebra hs hc) :=
  ⟨fun a b => by
    apply Subtype.ext; apply Subtype.ext
    change ⁅a.1.1, b.1.1⁆ = (0 : lie_bracket_space L)
    apply (lie_bracket_space.v L).injective
    rw [lie_bracket_space.exists_integral_commutator_expansion, ((hc.1 _).1 (show lie_bracket_space.v L b.1.1 ∈ 𝔰 from b.2)).2 _ (show lie_bracket_space.v L a.1.1 ∈ 𝔰 from a.2), map_zero]⟩

theorem irreducible_lie_subalgebra.is_cartan_of_double_bracket (hs : WeightedIrreducibilityBounds L e) (hc : PairedAnticommutationRelations L e 𝔰) : (irreducible_lie_subalgebra hs hc).IsCartanSubalgebra := by
  refine ⟨inferInstance, le_antisymm ?_ (LieSubalgebra.le_normalizer _)⟩
  intro x hx
  rw [LieSubalgebra.mem_normalizer_iff] at hx
  change lie_bracket_space.v L x.1 ∈ 𝔰
  have hxf : e *ᵥ lie_bracket_space.v L x.1 = lie_bracket_space.v L x.1 := x.2
  refine (hc.1 _).2 ⟨hxf, fun s hs' => ?_⟩
  have finite_place_sum_of_projective_image : e *ᵥ s = s := AdmissibleHeightParameters.projection_fixes_subspace hc hs'
  let y : associated_lie_subalgebra_1 hs := ⟨(lie_bracket_space.v L).symm s, by
    change e *ᵥ lie_bracket_space.v L ((lie_bracket_space.v L).symm s) = lie_bracket_space.v L ((lie_bracket_space.v L).symm s)
    rw [LinearEquiv.apply_symm_apply]; exact finite_place_sum_of_projective_image⟩
  have hy : y ∈ irreducible_lie_subalgebra hs hc := by
    change lie_bracket_space.v L ((lie_bracket_space.v L).symm s) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hs'
  have h1 : ad L ℂ s *ᵥ lie_bracket_space.v L x.1 ∈ 𝔰 := by
    have := hx y hy
    change lie_bracket_space.v L ⁅x.1, (lie_bracket_space.v L).symm s⁆ ∈ 𝔰 at this
    rw [lie_bracket_space.exists_integral_commutator_expansion, LinearEquiv.apply_symm_apply, ad_mul_vec_eq_neg_swap] at this
    simpa using 𝔰.neg_mem this
  have hA : ∀ v, (ad L ℂ s * e) *ᵥ v = ad L ℂ s *ᵥ (e *ᵥ v) := fun v => (mulVec_mulVec _ _ _).symm
  have h2 : (ad L ℂ s * e) *ᵥ ((ad L ℂ s * e) *ᵥ lie_bracket_space.v L x.1) = 0 := by
    rw [hA, hA, hxf, AdmissibleHeightParameters.projection_fixes_subspace hc h1, ((hc.1 _).1 h1).2 s hs']
  have h3 := AdmissibleHeightParameters.is_semisimple_ad_of_commuting (hc.2 s hs') h2
  rwa [hA, hxf] at h3

theorem AdmissibleHeightParameters.isolate_weight_component (hs : WeightedIrreducibilityBounds L e) (hc : PairedAnticommutationRelations L e 𝔰) (h : irreducible_lie_subalgebra hs hc) (z : ℂ) (W : associated_lie_subalgebra_1 hs) (hW : W ≠ 0)
    (hz : ⁅(h : associated_lie_subalgebra_1 hs), W⁆ = z • W) : ∃ χ : Weight ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs), χ h = z := by
  haveI := fixed_lie_subalgebra.exists_integral_polynomial_simple_root hs
  haveI := irreducible_lie_subalgebra.is_cartan_of_double_bracket hs hc
  by_contra eva_108
  push Not at eva_108
  have hmem : W ∈ genWeightSpaceOf (associated_lie_subalgebra_1 hs) z h := by
    rw [mem_genWeightSpaceOf]
    refine ⟨1, ?_⟩
    rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply, LinearMap.smul_apply, Module.End.one_apply,
      LieSubalgebra.coe_bracket_of_module, hz, sub_self]
  have htop : (⊤ : LieSubmodule ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs)) ≤
      ⨆ μ, ⨆ (_ : μ ≠ z), genWeightSpaceOf (associated_lie_subalgebra_1 hs) μ h := by
    rw [← iSup_genWeightSpace_eq_top']
    exact iSup_le fun χ => le_trans (genWeightSpace_le_genWeightSpaceOf (associated_lie_subalgebra_1 hs) h χ)
      (le_iSup₂_of_le (χ h) (eva_108 χ) le_rfl)
  have hd := iSupIndep_genWeightSpaceOf (R := ℂ) (L := irreducible_lie_subalgebra hs hc) (M := associated_lie_subalgebra_1 hs) h z
  have h0 : W ∈ (⊥ : LieSubmodule ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs)) :=
    hd.le_bot ((LieSubmodule.mem_inf _ _ _).2 ⟨hmem, htop (LieSubmodule.mem_top W)⟩)
  exact hW ((LieSubmodule.mem_bot W).1 h0)

theorem AdmissibleHeightParameters.irreducible_lie_subalgebra_membership (hs : WeightedIrreducibilityBounds L e) (hc : PairedAnticommutationRelations L e 𝔰) [LieAlgebra.IsSimple ℂ (associated_lie_subalgebra_1 hs)] [(irreducible_lie_subalgebra hs hc).IsCartanSubalgebra]
    (α : Weight ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs)) :
    lie_bracket_space.v L ((coroot α : irreducible_lie_subalgebra hs hc) : associated_lie_subalgebra_1 hs).1 ∈ sq_le_sum_norm_pow_sq L e 𝔰 := by
  refine ⟨(coroot α).2, fun z hz => ?_⟩
  have hcf : e *ᵥ lie_bracket_space.v L ((coroot α : irreducible_lie_subalgebra hs hc) : associated_lie_subalgebra_1 hs).1 = lie_bracket_space.v L ((coroot α : irreducible_lie_subalgebra hs hc) : associated_lie_subalgebra_1 hs).1 :=
    ((coroot α : irreducible_lie_subalgebra hs hc) : associated_lie_subalgebra_1 hs).2
  set c := lie_bracket_space.v L ((coroot α : irreducible_lie_subalgebra hs hc) : associated_lie_subalgebra_1 hs).1 with h_arg_12545
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
  have hw1 : (ad L ℂ c * e) *ᵥ w = z • w := by simpa [Matrix.toLin'_apply] using hw.apply_eq_smul
  by_cases h_loc_8439 : z = 0
  · exact ⟨0, by simp [h_loc_8439]⟩
  have hwe : e *ᵥ w = w := by
    have hww : w = z⁻¹ • ((ad L ℂ c * e) *ᵥ w) := by rw [hw1, smul_smul, inv_mul_cancel₀ h_loc_8439, one_smul]
    rw [hww, mulVec_smul, mulVec_mulVec, ← mul_assoc, ← hs.2.2.1 c hcf, mul_assoc, hs.1]
  let W : associated_lie_subalgebra_1 hs := ⟨(lie_bracket_space.v L).symm w, by
    change e *ᵥ lie_bracket_space.v L ((lie_bracket_space.v L).symm w) = lie_bracket_space.v L ((lie_bracket_space.v L).symm w)
    rw [LinearEquiv.apply_symm_apply]; exact hwe⟩
  have hW : W ≠ 0 := by
    intro h0
    apply hw.2
    have := congrArg (fun x : associated_lie_subalgebra_1 hs => lie_bracket_space.v L x.1) h0
    simpa [W] using this
  have hb : ⁅((coroot α : irreducible_lie_subalgebra hs hc) : associated_lie_subalgebra_1 hs), W⁆ = z • W := by
    apply Subtype.ext
    apply (lie_bracket_space.v L).injective
    change lie_bracket_space.v L ⁅((coroot α : irreducible_lie_subalgebra hs hc) : associated_lie_subalgebra_1 hs).1, (lie_bracket_space.v L).symm w⁆ = lie_bracket_space.v L (z • (lie_bracket_space.v L).symm w)
    rw [lie_bracket_space.exists_integral_commutator_expansion, map_smul, LinearEquiv.apply_symm_apply, ← h_arg_12545, ← hw1, ← mulVec_mulVec, hwe]
  obtain ⟨χ, hχ⟩ := AdmissibleHeightParameters.isolate_weight_component hs hc (coroot α) z W hW hb
  refine ⟨(chainLength α χ - 2 * chainTopCoeff α χ : ℤ), ?_⟩
  rw [← hχ, apply_coroot_eq_cast']
  push_cast; rfl

theorem AdmissibleHeightParameters.is_unit_of_specialized_block_matrix (hs : WeightedIrreducibilityBounds L e) (hc : PairedAnticommutationRelations L e 𝔰) : 𝔰 ≤ Submodule.span ℂ (sq_le_sum_norm_pow_sq L e 𝔰) := by
  haveI := fixed_lie_subalgebra.exists_integral_polynomial_simple_root hs
  haveI := irreducible_lie_subalgebra.is_cartan_of_double_bracket hs hc
  intro t ht
  have htf : e *ᵥ t = t := AdmissibleHeightParameters.projection_fixes_subspace hc ht
  let t' : irreducible_lie_subalgebra hs hc := ⟨⟨(lie_bracket_space.v L).symm t, by
    change e *ᵥ lie_bracket_space.v L ((lie_bracket_space.v L).symm t) = lie_bracket_space.v L ((lie_bracket_space.v L).symm t)
    rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
    change lie_bracket_space.v L ((lie_bracket_space.v L).symm t) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact ht⟩
  have h1 : t' ∈ Submodule.span ℂ (Set.range (rootSystem (irreducible_lie_subalgebra hs hc)).coroot) := by
    rw [RootPairing.IsRootSystem.span_coroot_eq_top]; exact Submodule.mem_top
  let f : irreducible_lie_subalgebra hs hc →ₗ[ℂ] Fin n → ℂ :=
    (lie_bracket_space.v L).toLinearMap ∘ₗ (associated_lie_subalgebra_1 hs).toSubmodule.subtype ∘ₗ (irreducible_lie_subalgebra hs hc).toSubmodule.subtype
  have h2 := Submodule.apply_mem_span_image_of_mem_span f h1
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨_, ⟨α, rfl⟩, rfl⟩
  exact AdmissibleHeightParameters.irreducible_lie_subalgebra_membership hs hc α.1

end h_arg_8012

section h_arg_3930
variable {n : ℕ} {L : IntegralLieBracket n} {e : transform_compatible n ℂ} {𝔰 : polynomial_base n ℂ}

def lie_matrix_pair_condition (L : IntegralLieBracket n) (e g : transform_compatible n ℂ) : Prop := IsUnit g ∧ g * e = e * g ∧
  ∀ a b : Fin n → ℂ, e *ᵥ a = a → e *ᵥ b = b → g *ᵥ (ad L ℂ a *ᵥ b) = ad L ℂ (g *ᵥ a) *ᵥ (g *ᵥ b)

theorem lie_matrix_pair_condition.compatibility_of_complex_transform {g : transform_compatible n ℂ} (hg : complex_transform_condition L e g) : lie_matrix_pair_condition L e g := by
  refine ⟨hg.1, hg.2.1, fun a b ha hb => ?_⟩
  have := congrArg (· *ᵥ b) (hg.2.2 a)
  simp only [← mulVec_mulVec] at this
  rwa [ha, hb] at this

theorem lie_matrix_pair_condition.tendsto_of_flat_valuation_transfer : lie_matrix_pair_condition L e 1 := ⟨isUnit_one, by rw [one_mul, mul_one], fun a b _ _ => by simp only [one_mulVec]⟩

theorem lie_matrix_pair_condition.mul {g g' : transform_compatible n ℂ} (h : lie_matrix_pair_condition L e g) (h' : lie_matrix_pair_condition L e g') : lie_matrix_pair_condition L e (g * g') := by
  refine ⟨h.1.mul h'.1, by rw [mul_assoc, h'.2.1, ← mul_assoc, h.2.1, mul_assoc], fun a b ha hb => ?_⟩
  have ha' : e *ᵥ (g' *ᵥ a) = g' *ᵥ a := by rw [mulVec_mulVec, ← h'.2.1, ← mulVec_mulVec, ha]
  have hb' : e *ᵥ (g' *ᵥ b) = g' *ᵥ b := by rw [mulVec_mulVec, ← h'.2.1, ← mulVec_mulVec, hb]
  calc (g * g') *ᵥ (ad L ℂ a *ᵥ b) = g *ᵥ (g' *ᵥ (ad L ℂ a *ᵥ b)) := (mulVec_mulVec _ _ _).symm
    _ = g *ᵥ (ad L ℂ (g' *ᵥ a) *ᵥ (g' *ᵥ b)) := by rw [h'.2.2 a b ha hb]
    _ = ad L ℂ (g *ᵥ (g' *ᵥ a)) *ᵥ (g *ᵥ (g' *ᵥ b)) := h.2.2 _ _ ha' hb'
    _ = ad L ℂ ((g * g') *ᵥ a) *ᵥ ((g * g') *ᵥ b) := by
      rw [← mulVec_mulVec (M := g) (N := g') a, ← mulVec_mulVec (M := g) (N := g') b]

theorem lie_matrix_pair_condition.compatibility_of_lie_endomorphism {g : transform_compatible n ℂ} (hg : g ∈ LieEndomorphismCompatibility L e) : lie_matrix_pair_condition L e g := by
  induction hg using Submonoid.closure_induction with
  | mem x hx => exact lie_matrix_pair_condition.compatibility_of_complex_transform hx.1
  | one => exact lie_matrix_pair_condition.tendsto_of_flat_valuation_transfer
  | mul x y _ _ hx hy => exact hx.mul hy

theorem lie_matrix_pair_condition.exi_104 {g : transform_compatible n ℂ} (h : lie_matrix_pair_condition L e g) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧ g⁻¹ * e = e * g⁻¹ := by
  have hd := (Matrix.isUnit_iff_isUnit_det g).1 h.1
  have h1 : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hd
  have h2 : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hd
  refine ⟨h1, h2, ?_⟩
  calc g⁻¹ * e = g⁻¹ * e * (g * g⁻¹) := by rw [h1, mul_one]
    _ = g⁻¹ * (g * e) * g⁻¹ := by rw [h.2.1]; simp only [mul_assoc]
    _ = e * g⁻¹ := by rw [← mul_assoc g⁻¹ g e, h2, one_mul]

theorem AdmissibleHeightParameters.addition_formula_derivatives {g : transform_compatible n ℂ} (hp : lie_matrix_pair_condition L e g) {a b : Fin n → ℂ} (ha : e *ᵥ a = a) (hb : e *ᵥ b = b) :
    ad L ℂ a *ᵥ (g⁻¹ *ᵥ b) = g⁻¹ *ᵥ (ad L ℂ (g *ᵥ a) *ᵥ b) := by
  obtain ⟨h1, h2, h3⟩ := hp.exi_104
  have hb' : e *ᵥ (g⁻¹ *ᵥ b) = g⁻¹ *ᵥ b := by rw [mulVec_mulVec, ← h3, ← mulVec_mulVec, hb]
  have := hp.2.2 a _ ha hb'
  rw [mulVec_mulVec (M := g) (N := g⁻¹), h1, one_mulVec] at this
  rw [← this, mulVec_mulVec (M := g⁻¹) (N := g), h2, one_mulVec]

def AdmissibleHeightParameters.rational_matrix_bound_base (hs : WeightedIrreducibilityBounds L e) (hc : PairedAnticommutationRelations L e 𝔰) (ω : transform_compatible n ℂ) (hω : ∀ t ∈ 𝔰, ω *ᵥ t ∈ 𝔰) (h : irreducible_lie_subalgebra hs hc) : irreducible_lie_subalgebra hs hc :=
  ⟨⟨(lie_bracket_space.v L).symm (ω *ᵥ lie_bracket_space.v L h.1.1), by
    change e *ᵥ lie_bracket_space.v L ((lie_bracket_space.v L).symm (ω *ᵥ lie_bracket_space.v L h.1.1)) = lie_bracket_space.v L ((lie_bracket_space.v L).symm (ω *ᵥ lie_bracket_space.v L h.1.1))
    rw [LinearEquiv.apply_symm_apply]; exact AdmissibleHeightParameters.projection_fixes_subspace hc (hω _ h.2)⟩, by
    change lie_bracket_space.v L ((lie_bracket_space.v L).symm (ω *ᵥ lie_bracket_space.v L h.1.1)) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hω _ h.2⟩

theorem AdmissibleHeightParameters.induced_lie_map_apply (hs : WeightedIrreducibilityBounds L e) (hc : PairedAnticommutationRelations L e 𝔰) (ω : transform_compatible n ℂ) (hω : ∀ t ∈ 𝔰, ω *ᵥ t ∈ 𝔰) (h : irreducible_lie_subalgebra hs hc) :
    lie_bracket_space.v L (AdmissibleHeightParameters.rational_matrix_bound_base hs hc ω hω h).1.1 = ω *ᵥ lie_bracket_space.v L h.1.1 := LinearEquiv.apply_symm_apply _ _

def AdmissibleHeightParameters.period_embedding_of_projective_criterion (hs : WeightedIrreducibilityBounds L e) (g : transform_compatible n ℂ) (hg : g * e = e * g) : associated_lie_subalgebra_1 hs →ₗ[ℂ] associated_lie_subalgebra_1 hs where
  toFun x := ⟨(lie_bracket_space.v L).symm (g *ᵥ lie_bracket_space.v L x.1), by
    change e *ᵥ lie_bracket_space.v L ((lie_bracket_space.v L).symm (g *ᵥ lie_bracket_space.v L x.1)) = lie_bracket_space.v L ((lie_bracket_space.v L).symm (g *ᵥ lie_bracket_space.v L x.1))
    rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, ← hg, ← mulVec_mulVec,
      (show e *ᵥ lie_bracket_space.v L x.1 = lie_bracket_space.v L x.1 from x.2)]⟩
  map_add' x y := by
    apply Subtype.ext
    change (lie_bracket_space.v L).symm (g *ᵥ lie_bracket_space.v L (x.1 + y.1)) =
      (lie_bracket_space.v L).symm (g *ᵥ lie_bracket_space.v L x.1) + (lie_bracket_space.v L).symm (g *ᵥ lie_bracket_space.v L y.1)
    rw [map_add, mulVec_add, map_add]
  map_smul' c x := by
    apply Subtype.ext
    change (lie_bracket_space.v L).symm (g *ᵥ lie_bracket_space.v L (c • x.1)) = c • (lie_bracket_space.v L).symm (g *ᵥ lie_bracket_space.v L x.1)
    rw [map_smul, mulVec_smul, map_smul]

theorem AdmissibleHeightParameters.projective_action_apply (hs : WeightedIrreducibilityBounds L e) (g : transform_compatible n ℂ) (hg : g * e = e * g) (x : associated_lie_subalgebra_1 hs) :
    lie_bracket_space.v L (AdmissibleHeightParameters.period_embedding_of_projective_criterion hs g hg x).1 = g *ᵥ lie_bracket_space.v L x.1 := LinearEquiv.apply_symm_apply _ _

def AdmissibleHeightParameters.transport_cartan_weight (hs : WeightedIrreducibilityBounds L e) (hc : PairedAnticommutationRelations L e 𝔰) [(irreducible_lie_subalgebra hs hc).IsCartanSubalgebra] (g : transform_compatible n ℂ) (hp : lie_matrix_pair_condition L e g)
    (hω : ∀ t ∈ 𝔰, g *ᵥ t ∈ 𝔰) (χ : Weight ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs)) : Weight ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs) where
  toFun h := χ (AdmissibleHeightParameters.rational_matrix_bound_base hs hc g hω h)
  genWeightSpace_ne_bot' := by
    obtain ⟨v, wed_100, height_cons_one_le_sum⟩ := χ.exists_ne_zero
    obtain ⟨h1, h2, h3⟩ := hp.exi_104
    intro hbot
    have hmem : AdmissibleHeightParameters.period_embedding_of_projective_criterion hs g⁻¹ h3 v ∈ genWeightSpace (associated_lie_subalgebra_1 hs) (fun h => χ (AdmissibleHeightParameters.rational_matrix_bound_base hs hc g hω h)) := by
      rw [mem_genWeightSpace]
      intro h
      obtain ⟨k, hk⟩ := (mem_genWeightSpace _ _ _).1 wed_100 (AdmissibleHeightParameters.rational_matrix_bound_base hs hc g hω h)
      refine ⟨k, ?_⟩
      have hcomm : (toEnd ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs) h - χ (AdmissibleHeightParameters.rational_matrix_bound_base hs hc g hω h) • 1) ∘ₗ AdmissibleHeightParameters.period_embedding_of_projective_criterion hs g⁻¹ h3 =
          AdmissibleHeightParameters.period_embedding_of_projective_criterion hs g⁻¹ h3 ∘ₗ (toEnd ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs) (AdmissibleHeightParameters.rational_matrix_bound_base hs hc g hω h) - χ (AdmissibleHeightParameters.rational_matrix_bound_base hs hc g hω h) • 1) := by
        refine LinearMap.ext fun x => Subtype.ext ?_
        change ad L ℂ (lie_bracket_space.v L h.1.1) *ᵥ (g⁻¹ *ᵥ lie_bracket_space.v L x.1) - χ (AdmissibleHeightParameters.rational_matrix_bound_base hs hc g hω h) • (g⁻¹ *ᵥ lie_bracket_space.v L x.1) =
          g⁻¹ *ᵥ (ad L ℂ (g *ᵥ lie_bracket_space.v L h.1.1) *ᵥ lie_bracket_space.v L x.1 - χ (AdmissibleHeightParameters.rational_matrix_bound_base hs hc g hω h) • lie_bracket_space.v L x.1)
        rw [mulVec_sub, mulVec_smul, AdmissibleHeightParameters.addition_formula_derivatives hp (show e *ᵥ lie_bracket_space.v L h.1.1 = lie_bracket_space.v L h.1.1 from h.1.2)
          (show e *ᵥ lie_bracket_space.v L x.1 = lie_bracket_space.v L x.1 from x.2)]
      have := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hcomm k) v
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hk, map_zero] at this
      exact this
    rw [hbot, LieSubmodule.mem_bot] at hmem
    apply height_cons_one_le_sum
    have hh : g *ᵥ lie_bracket_space.v L (AdmissibleHeightParameters.period_embedding_of_projective_criterion hs g⁻¹ h3 v).1 = g *ᵥ lie_bracket_space.v L (0 : associated_lie_subalgebra_1 hs).1 := by rw [hmem]
    rw [AdmissibleHeightParameters.projective_action_apply, mulVec_mulVec, h1, one_mulVec] at hh
    apply Subtype.ext
    apply (lie_bracket_space.v L).injective
    rw [hh]
    change g *ᵥ lie_bracket_space.v L (0 : lie_bracket_space L) = lie_bracket_space.v L (0 : lie_bracket_space L)
    rw [map_zero, mulVec_zero]

theorem AdmissibleHeightParameters.det (hs : WeightedIrreducibilityBounds L e) (hc : PairedAnticommutationRelations L e 𝔰) [LieAlgebra.IsSimple ℂ (associated_lie_subalgebra_1 hs)] [(irreducible_lie_subalgebra hs hc).IsCartanSubalgebra]
    (ω₁ ω₂ : transform_compatible n ℂ) (h₁ : ∀ t ∈ 𝔰, ω₁ *ᵥ t ∈ 𝔰) (h₂ : ∀ t ∈ 𝔰, ω₂ *ᵥ t ∈ 𝔰)
    (h : ∀ (χ : Weight ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs)) (t : irreducible_lie_subalgebra hs hc), χ (AdmissibleHeightParameters.rational_matrix_bound_base hs hc ω₁ h₁ t) = χ (AdmissibleHeightParameters.rational_matrix_bound_base hs hc ω₂ h₂ t)) :
    ∀ b ∈ 𝔰, ω₁ *ᵥ b = ω₂ *ᵥ b := by
  intro b hb
  have hbf : e *ᵥ b = b := AdmissibleHeightParameters.projection_fixes_subspace hc hb
  let t : irreducible_lie_subalgebra hs hc := ⟨⟨(lie_bracket_space.v L).symm b, by
    change e *ᵥ lie_bracket_space.v L ((lie_bracket_space.v L).symm b) = lie_bracket_space.v L ((lie_bracket_space.v L).symm b)
    rw [LinearEquiv.apply_symm_apply]; exact hbf⟩, by
    change lie_bracket_space.v L ((lie_bracket_space.v L).symm b) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hb⟩
  have szp_100 : ∀ f : Module.Dual ℂ (irreducible_lie_subalgebra hs hc), f (AdmissibleHeightParameters.rational_matrix_bound_base hs hc ω₁ h₁ t - AdmissibleHeightParameters.rational_matrix_bound_base hs hc ω₂ h₂ t) = 0 := by
    intro f
    have hf : f ∈ Submodule.span ℂ (Set.range (Weight.toLinear ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs))) := by
      rw [span_weight_eq_top]; exact Submodule.mem_top
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨χ, rfl⟩ := hx
      rw [map_sub, Weight.toLinear_apply, Weight.toLinear_apply, h χ t, sub_self]
    | zero => exact LinearMap.zero_apply _
    | add x y _ _ hx hy => rw [LinearMap.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [LinearMap.smul_apply, hx, smul_zero]
  have hd := (Module.forall_dual_apply_eq_zero_iff ℂ _).1 szp_100
  have := congrArg (fun x : irreducible_lie_subalgebra hs hc => lie_bracket_space.v L x.1.1) (sub_eq_zero.1 hd)
  simp only [AdmissibleHeightParameters.induced_lie_map_apply] at this
  rwa [show lie_bracket_space.v L t.1.1 = b from LinearEquiv.apply_symm_apply _ _] at this

theorem AdmissibleHeightParameters.self_pow_mono_1 {k m : ℕ} (h : k ≤ m) : k ^ k ≤ m ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Nat.le_zero.1 h]
  · exact (Nat.pow_le_pow_left h k).trans (Nat.pow_le_pow_right hm h)

theorem AdmissibleHeightParameters.card (hs : WeightedIrreducibilityBounds L e) (hc : PairedAnticommutationRelations L e 𝔰) [LieAlgebra.IsSimple ℂ (associated_lie_subalgebra_1 hs)] [(irreducible_lie_subalgebra hs hc).IsCartanSubalgebra] :
    Fintype.card (Weight ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs)) ≤ n := by
  classical
  have hind : iSupIndep fun χ : Weight ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs) =>
      (genWeightSpace (associated_lie_subalgebra_1 hs) χ : Submodule ℂ (associated_lie_subalgebra_1 hs)) :=
    LieSubmodule.iSupIndep_toSubmodule.2 (iSupIndep_genWeightSpace' ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs))
  have h1 := hind.subtype_ne_bot_le_finrank
  have h2 : Fintype.card (Weight ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs)) ≤
      Fintype.card {χ : Weight ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs) // (genWeightSpace (associated_lie_subalgebra_1 hs) χ : Submodule ℂ (associated_lie_subalgebra_1 hs)) ≠ ⊥} :=
    Fintype.card_le_of_injective (fun χ => ⟨χ, by simpa using χ.genWeightSpace_ne_bot⟩)
      (fun a b hab => by simpa using congrArg Subtype.val hab)
  have h3 : Module.finrank ℂ (associated_lie_subalgebra_1 hs) ≤ n :=
    calc Module.finrank ℂ (associated_lie_subalgebra_1 hs) ≤ Module.finrank ℂ (lie_bracket_space L) := Submodule.finrank_le (associated_lie_subalgebra_1 hs).toSubmodule
      _ = n := Module.finrank_fin_fun ℂ
  omega

theorem AdmissibleHeightParameters.fin (hs : WeightedIrreducibilityBounds L e) (hc : PairedAnticommutationRelations L e 𝔰) : ∃ s : Finset (transform_compatible n ℂ), s.card ≤ n ^ n ∧ ↑s ⊆ iterated_twisted_derivation L e 𝔰 ∧
    ∀ ω ∈ iterated_twisted_derivation L e 𝔰, ∃ ω' ∈ s, ∀ b ∈ 𝔰, ω *ᵥ b = ω' *ᵥ b := by
  classical
  haveI := fixed_lie_subalgebra.exists_integral_polynomial_simple_root hs
  haveI := irreducible_lie_subalgebra.is_cartan_of_double_bracket hs hc
  have hmaps : ∀ ω ∈ iterated_twisted_derivation L e 𝔰, ∀ t ∈ 𝔰, ω *ᵥ t ∈ 𝔰 := fun ω hω t ht => by
    rw [← hω.2]; exact Submodule.mem_map_of_mem ht
  let R : {ω // ω ∈ iterated_twisted_derivation L e 𝔰} → (Weight ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs) → Weight ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs)) := fun ω =>
    AdmissibleHeightParameters.transport_cartan_weight hs hc ω.1 (lie_matrix_pair_condition.compatibility_of_lie_endomorphism ω.2.1) (hmaps ω.1 ω.2)
  let pick : (Weight ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs) → Weight ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs)) → transform_compatible n ℂ := fun τ =>
    if hτ : ∃ ω, R ω = τ then hτ.choose.1 else 1
  have h1 : (1 : transform_compatible n ℂ) ∈ iterated_twisted_derivation L e 𝔰 := ⟨(LieEndomorphismCompatibility L e).one_mem, by rw [Matrix.mulVecLin_one, Submodule.map_id]⟩
  have h_mem_2091 : ∀ τ, pick τ ∈ iterated_twisted_derivation L e 𝔰 := fun τ => by
    simp only [pick]
    split_ifs with hτ
    exacts [hτ.choose.2, h1]
  refine ⟨Finset.univ.image pick, ?_, ?_, ?_⟩
  · calc (Finset.univ.image pick).card
        ≤ (Finset.univ : Finset (Weight ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs) → Weight ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs))).card :=
          Finset.card_image_le
      _ = Fintype.card (Weight ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs)) ^ Fintype.card (Weight ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs)) := by
          rw [Finset.card_univ, Fintype.card_fun]
      _ ≤ n ^ n := AdmissibleHeightParameters.self_pow_mono_1 (AdmissibleHeightParameters.card hs hc)
  · intro ω hω
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hω
    exact h_mem_2091 τ
  · intro ω hω
    refine ⟨pick (R ⟨ω, hω⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have hex : ∃ ω', R ω' = R ⟨ω, hω⟩ := ⟨⟨ω, hω⟩, rfl⟩
    have hp : pick (R ⟨ω, hω⟩) = hex.choose.1 := by
      simp only [pick]
      rw [dif_pos hex]
    have hR : R hex.choose = R ⟨ω, hω⟩ := hex.choose_spec
    rw [hp]
    exact AdmissibleHeightParameters.det hs hc ω hex.choose.1 (hmaps ω hω) (hmaps _ hex.choose.2)
      (fun χ t => (congrArg (fun f => (f χ : Weight ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs)) t) hR).symm)

end h_arg_3930

section h_arg_1294
variable {n : ℕ} {L : IntegralLieBracket n} {e : transform_compatible n ℂ}

instance lie_bracket_space.derivation_decomposition_bound (L : IntegralLieBracket n) : Module ℚ (lie_bracket_space L) := inferInstanceAs (Module ℚ (Fin n → ℂ))
instance lie_bracket_space.tow (L : IntegralLieBracket n) : IsScalarTower ℚ ℂ (lie_bracket_space L) := inferInstanceAs (IsScalarTower ℚ ℂ (Fin n → ℂ))

theorem AdmissibleHeightParameters.nilpotent_exp_action {N : transform_compatible n ℂ} {k j : ℕ} (hN : N ^ k = 0) {v : Fin n → ℂ} (wed_100 : (N ^ j) *ᵥ v = 0) :
    IsNilpotent.exp N *ᵥ v = ∑ i ∈ Finset.range j, ((i.factorial : ℚ)⁻¹ • (N ^ i *ᵥ v)) := by
  have hK : N ^ (k + j) = 0 := by rw [pow_add, hN, zero_mul]
  rw [IsNilpotent.exp_eq_sum hK, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.le_add_left j k)) fun i _ hi => ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [← Nat.sub_add_cancel hi, pow_add, ← mulVec_mulVec, wed_100, mulVec_zero, smul_zero]

theorem AdmissibleHeightParameters.derivation_aeval_of_algebra_map_compat {N : transform_compatible n ℂ} {k : ℕ} (hN : N ^ k = 0) {v : Fin n → ℂ} (wed_100 : N *ᵥ (N *ᵥ v) = 0) :
    IsNilpotent.exp N *ᵥ v = v + N *ᵥ v := by
  rw [AdmissibleHeightParameters.nilpotent_exp_action hN (j := 2) (by rw [pow_two, ← mulVec_mulVec, wed_100])]
  simp [Finset.sum_range_succ]

theorem AdmissibleHeightParameters.mat_110 (x : Fin n → ℂ) : ((2 : ℚ)⁻¹) • x = (1 / 2 : ℂ) • x := by
  rw [← Rat.cast_smul_eq_qsmul ℂ]; norm_num

theorem AdmissibleHeightParameters.exp_mul_vec_of_cube_zero {N : transform_compatible n ℂ} {k : ℕ} (hN : N ^ k = 0) {v : Fin n → ℂ} (wed_100 : N *ᵥ (N *ᵥ (N *ᵥ v)) = 0) :
    IsNilpotent.exp N *ᵥ v = v + N *ᵥ v + (1 / 2 : ℂ) • (N *ᵥ (N *ᵥ v)) := by
  rw [AdmissibleHeightParameters.nilpotent_exp_action hN (j := 3) (by rw [pow_succ, pow_two, ← mulVec_mulVec, ← mulVec_mulVec, wed_100])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, one_mulVec, pow_two,
    ← mulVec_mulVec]
  rw [← AdmissibleHeightParameters.mat_110]
  norm_num [Nat.factorial]

theorem AdmissibleHeightParameters.exp_commutes_of_commutes {N : transform_compatible n ℂ} (h : N * e = e * N) : IsNilpotent.exp N * e = e * IsNilpotent.exp N := by
  unfold IsNilpotent.exp
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, (Commute.pow_left h i).eq]

theorem AdmissibleHeightParameters.nilpotent_exp_admissible {N : transform_compatible n ℂ} (hN : IsNilpotent N) : transform_valuation_condition (IsNilpotent.exp N) := by
  have commuting_matrix_polynomial_relation : ∀ z ∈ spectrum ℂ (IsNilpotent.exp N), z = 1 := by
    intro z hz
    by_contra h1
    rw [spectrum.mem_iff] at hz
    apply hz
    have hn : IsNilpotent (-(IsNilpotent.exp N - 1)) := (IsNilpotent.isNilpotent_exp_sub_one hN).neg
    have heq : algebraMap ℂ (transform_compatible n ℂ) z - IsNilpotent.exp N =
        algebraMap ℂ (transform_compatible n ℂ) (z - 1) + -(IsNilpotent.exp N - 1) := by
      rw [map_sub, map_one]; abel
    rw [heq]
    exact hn.isUnit_add_left_of_commute ((isUnit_iff_ne_zero.2 (sub_ne_zero.2 h1)).map _)
      (Algebra.commutes (z - 1) _).symm
  intro z hz _
  have hle : Subgroup.closure {u : ℂˣ | u.1 ∈ spectrum ℂ (IsNilpotent.exp N)} ≤ ⊥ := by
    rw [Subgroup.closure_le]
    intro u hu
    rw [SetLike.mem_coe, Subgroup.mem_bot]
    exact Units.ext (by simpa using commuting_matrix_polynomial_relation _ hu)
  exact Subgroup.mem_bot.1 (hle hz)

theorem AdmissibleHeightParameters.projected_condition_implies_compatibility {g : transform_compatible n ℂ} (he : e * e = e) (hp : lie_matrix_pair_condition L e g) : complex_transform_condition L e g := by
  refine ⟨hp.1, hp.2.1, fun x => ?_⟩
  refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
  simp only [Matrix.toLin'_apply, ← mulVec_mulVec]
  have h1 : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
  have h2 : e *ᵥ (e *ᵥ u) = e *ᵥ u := by rw [mulVec_mulVec, he]
  exact hp.2.2 _ _ h1 h2

end h_arg_1294

section h_arg_14567
variable {n : ℕ} {L : IntegralLieBracket n} {e : transform_compatible n ℂ}

def AdmissibleHeightParameters.aev_100 (hs : WeightedIrreducibilityBounds L e) (x : associated_lie_subalgebra_1 hs) : LieDerivation ℂ (associated_lie_subalgebra_1 hs) (associated_lie_subalgebra_1 hs) :=
  { toLinearMap := LieAlgebra.ad ℂ (associated_lie_subalgebra_1 hs) x
    leibniz' := fun a b => by
      simp only [LieAlgebra.ad_apply]
      rw [leibniz_lie, ← lie_skew ⁅x, a⁆ b]
      abel }

theorem AdmissibleHeightParameters.exists_uniform_valuation_bound_of_is_algebraic (hs : WeightedIrreducibilityBounds L e) (x w : associated_lie_subalgebra_1 hs) (i : ℕ) :
    (ad L ℂ (lie_bracket_space.v L x.1) * e) ^ i *ᵥ lie_bracket_space.v L w.1 = lie_bracket_space.v L (((LieAlgebra.ad ℂ (associated_lie_subalgebra_1 hs) x) ^ i) w).1 := by
  induction i generalizing w with
  | zero => simp
  | succ i ih =>
    have h1 : (ad L ℂ (lie_bracket_space.v L x.1) * e) *ᵥ lie_bracket_space.v L w.1 = lie_bracket_space.v L ((LieAlgebra.ad ℂ (associated_lie_subalgebra_1 hs) x) w).1 := by
      rw [← mulVec_mulVec, (show e *ᵥ lie_bracket_space.v L w.1 = lie_bracket_space.v L w.1 from w.2), LieAlgebra.ad_apply]
      exact (lie_bracket_space.exists_integral_commutator_expansion L x.1 w.1).symm
    rw [pow_succ, ← mulVec_mulVec, h1, ih, pow_succ, Module.End.mul_apply]

theorem AdmissibleHeightParameters.nilpotent_ad_mul (hs : WeightedIrreducibilityBounds L e) (x : associated_lie_subalgebra_1 hs) (hx : IsNilpotent (LieAlgebra.ad ℂ (associated_lie_subalgebra_1 hs) x)) :
    IsNilpotent (ad L ℂ (lie_bracket_space.v L x.1) * e) := by
  obtain ⟨k, hk⟩ := hx
  refine ⟨k + 1, Matrix.toLin'.injective (LinearMap.ext fun u => ?_)⟩
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, zero_mulVec, pow_succ, ← mulVec_mulVec]
  have hmem : e *ᵥ ((ad L ℂ (lie_bracket_space.v L x.1) * e) *ᵥ u) = (ad L ℂ (lie_bracket_space.v L x.1) * e) *ᵥ u := by
    rw [mulVec_mulVec, ← mul_assoc, ← hs.2.2.1 _ x.2, mul_assoc, hs.1]
  let w : associated_lie_subalgebra_1 hs := ⟨(lie_bracket_space.v L).symm ((ad L ℂ (lie_bracket_space.v L x.1) * e) *ᵥ u), by
    change e *ᵥ lie_bracket_space.v L ((lie_bracket_space.v L).symm _) = lie_bracket_space.v L ((lie_bracket_space.v L).symm _)
    rw [LinearEquiv.apply_symm_apply]; exact hmem⟩
  have := AdmissibleHeightParameters.exists_uniform_valuation_bound_of_is_algebraic hs x w k
  rw [hk, LinearMap.zero_apply,
    show lie_bracket_space.v L w.1 = (ad L ℂ (lie_bracket_space.v L x.1) * e) *ᵥ u from LinearEquiv.apply_symm_apply _ _] at this
  rw [this]
  change lie_bracket_space.v L (0 : lie_bracket_space L) = 0
  exact map_zero _

theorem AdmissibleHeightParameters.exp_ad_mul_vec (hs : WeightedIrreducibilityBounds L e) (x w : associated_lie_subalgebra_1 hs) (hx : IsNilpotent (LieAlgebra.ad ℂ (associated_lie_subalgebra_1 hs) x)) :
    IsNilpotent.exp (ad L ℂ (lie_bracket_space.v L x.1) * e) *ᵥ lie_bracket_space.v L w.1 =
      lie_bracket_space.v L ((IsNilpotent.exp (LieAlgebra.ad ℂ (associated_lie_subalgebra_1 hs) x)) w).1 := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨m, hm⟩ := AdmissibleHeightParameters.nilpotent_ad_mul hs x ⟨k, hk⟩
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_left m k) hm),
    IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_right m k) hk), Matrix.sum_mulVec, LinearMap.sum_apply]
  let ι : associated_lie_subalgebra_1 hs →ₗ[ℂ] Fin n → ℂ := (lie_bracket_space.v L).toLinearMap ∘ₗ (associated_lie_subalgebra_1 hs).toSubmodule.subtype
  change _ = ι _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mulVec, AdmissibleHeightParameters.exists_uniform_valuation_bound_of_is_algebraic, LinearMap.smul_apply, map_rat_smul]
  rfl

theorem AdmissibleHeightParameters.projected_exp_preserves_bracket (hs : WeightedIrreducibilityBounds L e) (x : associated_lie_subalgebra_1 hs) (hx : IsNilpotent (LieAlgebra.ad ℂ (associated_lie_subalgebra_1 hs) x)) :
    lie_matrix_pair_condition L e (IsNilpotent.exp (ad L ℂ (lie_bracket_space.v L x.1) * e)) := by
  have hN := AdmissibleHeightParameters.nilpotent_ad_mul hs x hx
  have hc : (ad L ℂ (lie_bracket_space.v L x.1) * e) * e = e * (ad L ℂ (lie_bracket_space.v L x.1) * e) := by
    rw [mul_assoc, hs.1, ← mul_assoc, ← hs.2.2.1 _ x.2, mul_assoc, hs.1]
  refine ⟨IsNilpotent.isUnit_exp hN, AdmissibleHeightParameters.exp_commutes_of_commutes hc, fun a b ha hb => ?_⟩
  let a' : associated_lie_subalgebra_1 hs := ⟨(lie_bracket_space.v L).symm a, by
    change e *ᵥ lie_bracket_space.v L ((lie_bracket_space.v L).symm a) = lie_bracket_space.v L ((lie_bracket_space.v L).symm a)
    rw [LinearEquiv.apply_symm_apply]; exact ha⟩
  let b' : associated_lie_subalgebra_1 hs := ⟨(lie_bracket_space.v L).symm b, by
    change e *ᵥ lie_bracket_space.v L ((lie_bracket_space.v L).symm b) = lie_bracket_space.v L ((lie_bracket_space.v L).symm b)
    rw [LinearEquiv.apply_symm_apply]; exact hb⟩
  have complex_linear_part_basis : lie_bracket_space.v L a'.1 = a := LinearEquiv.apply_symm_apply _ _
  have antilinear_part_eq : lie_bracket_space.v L b'.1 = b := LinearEquiv.apply_symm_apply _ _
  have e1 : ad L ℂ a *ᵥ b = lie_bracket_space.v L ⁅a', b'⁆.1 := by
    rw [← complex_linear_part_basis, ← antilinear_part_eq]; exact (lie_bracket_space.exists_integral_commutator_expansion L a'.1 b'.1).symm
  have key : IsNilpotent.exp (LieAlgebra.ad ℂ (associated_lie_subalgebra_1 hs) x) ⁅a', b'⁆ =
      ⁅IsNilpotent.exp (LieAlgebra.ad ℂ (associated_lie_subalgebra_1 hs) x) a', IsNilpotent.exp (LieAlgebra.ad ℂ (associated_lie_subalgebra_1 hs) x) b'⁆ := by
    have := (LieDerivation.exp (AdmissibleHeightParameters.aev_100 hs x) hx).map_lie a' b'
    exact this
  rw [e1, AdmissibleHeightParameters.exp_ad_mul_vec hs x _ hx, key]
  conv_rhs => rw [← complex_linear_part_basis, ← antilinear_part_eq, AdmissibleHeightParameters.exp_ad_mul_vec hs x _ hx, AdmissibleHeightParameters.exp_ad_mul_vec hs x _ hx]
  exact lie_bracket_space.exists_integral_commutator_expansion L _ _

end h_arg_14567

section h_arg_13905
variable {n : ℕ} {L : IntegralLieBracket n} {e : transform_compatible n ℂ} {𝔰 : polynomial_base n ℂ}

theorem AdmissibleHeightParameters.nilpotent_root_action_identity {N₁ N₂ : transform_compatible n ℂ} {k₁ k₂ : ℕ} (h₁ : N₁ ^ k₁ = 0) (h₂ : N₂ ^ k₂ = 0) {t E F h : Fin n → ℂ} (a : ℂ)
    (p₁ : N₁ *ᵥ t = -(a • E)) (p₂ : N₁ *ᵥ E = 0) (p₃ : N₁ *ᵥ h = -(2 • E))
    (q₁ : N₂ *ᵥ t = -(a • F)) (q₂ : N₂ *ᵥ F = 0) (q₃ : N₂ *ᵥ E = h) (h_loc_24714 : N₂ *ᵥ h = -(2 • F)) :
    (IsNilpotent.exp N₁ * IsNilpotent.exp N₂ * IsNilpotent.exp N₁) *ᵥ t = t - a • h := by
  rw [two_nsmul] at p₃ h_loc_24714
  have h_loc_4866 : IsNilpotent.exp N₁ *ᵥ t = t - a • E := by
    rw [AdmissibleHeightParameters.derivation_aeval_of_algebra_map_compat h₁ (by rw [p₁, mulVec_neg, mulVec_smul, p₂, smul_zero, neg_zero]), p₁]; module
  have h_loc_8887 : IsNilpotent.exp N₁ *ᵥ E = E := by
    rw [AdmissibleHeightParameters.derivation_aeval_of_algebra_map_compat h₁ (by rw [p₂, mulVec_zero]), p₂, add_zero]
  have h_loc_11006 : IsNilpotent.exp N₁ *ᵥ h = h - 2 • E := by
    rw [AdmissibleHeightParameters.derivation_aeval_of_algebra_map_compat h₁ (by rw [p₃, mulVec_neg, mulVec_add, p₂, add_zero, neg_zero]), p₃]; module
  have h_loc_24417 : IsNilpotent.exp N₂ *ᵥ t = t - a • F := by
    rw [AdmissibleHeightParameters.derivation_aeval_of_algebra_map_compat h₂ (by rw [q₁, mulVec_neg, mulVec_smul, q₂, smul_zero, neg_zero]), q₁]; module
  have h_loc_24162 : IsNilpotent.exp N₂ *ᵥ E = E + h - F := by
    rw [AdmissibleHeightParameters.exp_mul_vec_of_cube_zero h₂ (by rw [q₃, h_loc_24714, mulVec_neg, mulVec_add, q₂, add_zero, neg_zero]), q₃, h_loc_24714]; module
  rw [← mulVec_mulVec, ← mulVec_mulVec, h_loc_4866, mulVec_sub, mulVec_smul, h_loc_24417, h_loc_24162]
  have : t - a • F - a • (E + h - F) = t - a • E - a • h := by module
  rw [this, mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul, h_loc_4866, h_loc_8887, h_loc_11006]
  module

theorem AdmissibleHeightParameters.exists_root_reflection_matrix (hs : WeightedIrreducibilityBounds L e) (hc : PairedAnticommutationRelations L e 𝔰) [LieAlgebra.IsSimple ℂ (associated_lie_subalgebra_1 hs)] [(irreducible_lie_subalgebra hs hc).IsCartanSubalgebra]
    (α : Weight ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs)) (hα : α.IsNonZero) :
    ∃ g ∈ iterated_twisted_derivation L e 𝔰, ∀ t' : irreducible_lie_subalgebra hs hc, g *ᵥ lie_bracket_space.v L t'.1.1 =
      lie_bracket_space.v L (t' - α t' • coroot α : irreducible_lie_subalgebra hs hc).1.1 := by
  obtain ⟨h, E, F, ht, hE, hF⟩ := exists_isSl2Triple_of_weight_isNonZero hα
  have h_loc_6867 : h = ((coroot α : irreducible_lie_subalgebra hs hc) : associated_lie_subalgebra_1 hs) := ht.h_eq_coroot hα hE hF
  have hα0 : (α : irreducible_lie_subalgebra hs hc → ℂ) ≠ 0 := hα
  have hα1 : ((-α : Weight ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs)) : irreducible_lie_subalgebra hs hc → ℂ) ≠ 0 := by
    intro h0; apply hα0; funext x; have := congrFun h0 x; simpa using this
  have h_loc_10796 : IsNilpotent (LieAlgebra.ad ℂ (associated_lie_subalgebra_1 hs) E) := isNilpotent_ad_of_mem_rootSpace (irreducible_lie_subalgebra hs hc) hα0 hE
  have hF' : -F ∈ rootSpace (irreducible_lie_subalgebra hs hc) (-α : Weight ℂ (irreducible_lie_subalgebra hs hc) (associated_lie_subalgebra_1 hs)) := neg_mem hF
  have h_loc_12245 : IsNilpotent (LieAlgebra.ad ℂ (associated_lie_subalgebra_1 hs) (-F)) := isNilpotent_ad_of_mem_rootSpace (irreducible_lie_subalgebra hs hc) hα1 hF'
  let ι : associated_lie_subalgebra_1 hs →ₗ[ℂ] Fin n → ℂ := (lie_bracket_space.v L).toLinearMap ∘ₗ (associated_lie_subalgebra_1 hs).toSubmodule.subtype
  have hN : ∀ x y : associated_lie_subalgebra_1 hs, (ad L ℂ (lie_bracket_space.v L x.1) * e) *ᵥ ι y = ι ⁅x, y⁆ := fun x y => by
    have := AdmissibleHeightParameters.exists_uniform_valuation_bound_of_is_algebraic hs x y 1
    rw [pow_one, pow_one, LieAlgebra.ad_apply] at this
    exact this
  have hg₁ : IsNilpotent.exp (ad L ℂ (lie_bracket_space.v L E.1) * e) ∈ LieEndomorphismCompatibility L e :=
    Submonoid.subset_closure ⟨AdmissibleHeightParameters.projected_condition_implies_compatibility hs.1 (AdmissibleHeightParameters.projected_exp_preserves_bracket hs E h_loc_10796), AdmissibleHeightParameters.nilpotent_exp_admissible (AdmissibleHeightParameters.nilpotent_ad_mul hs E h_loc_10796)⟩
  have hg₂ : IsNilpotent.exp (ad L ℂ (lie_bracket_space.v L (-F).1) * e) ∈ LieEndomorphismCompatibility L e :=
    Submonoid.subset_closure ⟨AdmissibleHeightParameters.projected_condition_implies_compatibility hs.1 (AdmissibleHeightParameters.projected_exp_preserves_bracket hs (-F) h_loc_12245), AdmissibleHeightParameters.nilpotent_exp_admissible (AdmissibleHeightParameters.nilpotent_ad_mul hs (-F) h_loc_12245)⟩
  obtain ⟨k₁, hk₁⟩ := AdmissibleHeightParameters.nilpotent_ad_mul hs E h_loc_10796
  obtain ⟨k₂, hk₂⟩ := AdmissibleHeightParameters.nilpotent_ad_mul hs (-F) h_loc_12245
  have hact : ∀ t' : irreducible_lie_subalgebra hs hc, (IsNilpotent.exp (ad L ℂ (lie_bracket_space.v L E.1) * e) *
      IsNilpotent.exp (ad L ℂ (lie_bracket_space.v L (-F).1) * e) * IsNilpotent.exp (ad L ℂ (lie_bracket_space.v L E.1) * e)) *ᵥ
        lie_bracket_space.v L t'.1.1 = lie_bracket_space.v L (t' - α t' • coroot α : irreducible_lie_subalgebra hs hc).1.1 := by
    intro t'
    have hres := AdmissibleHeightParameters.nilpotent_root_action_identity hk₁ hk₂ (t := ι (t' : associated_lie_subalgebra_1 hs)) (E := ι E) (F := ι F) (h := ι h) (α t')
      (by rw [hN, ← lie_skew, ← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace hE t',
        map_neg, map_smul])
      (by rw [hN, lie_self, map_zero])
      (by rw [hN, ← lie_skew, ht.lie_h_e_nsmul, map_neg, map_nsmul])
      (by
        rw [hN]
        have : ⁅-F, (t' : associated_lie_subalgebra_1 hs)⁆ = -(α t' • F) := by
          rw [neg_lie, ← lie_skew, ← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace hF t']
          simp
        rw [this, map_neg, map_smul])
      (by rw [hN, neg_lie, lie_self, neg_zero, map_zero])
      (by rw [hN, neg_lie, lie_skew, ht.lie_e_f])
      (by rw [hN, neg_lie, lie_skew, ht.lie_h_f_nsmul, map_neg, map_nsmul])
    refine hres.trans ?_
    rw [h_loc_6867]
    rfl
  refine ⟨_, ⟨mul_mem (mul_mem hg₁ hg₂) hg₁, ?_⟩, hact⟩
  have rea_104 : (α : irreducible_lie_subalgebra hs hc → ℂ) (coroot α) = 2 := root_apply_coroot hα
  have hmem : ∀ t' : irreducible_lie_subalgebra hs hc, lie_bracket_space.v L t'.1.1 ∈ 𝔰 := fun t' => t'.2
  apply le_antisymm
  · rintro _ ⟨t, ht, rfl⟩
    have htf : e *ᵥ t = t := AdmissibleHeightParameters.projection_fixes_subspace hc ht
    let t' : irreducible_lie_subalgebra hs hc := ⟨⟨(lie_bracket_space.v L).symm t, by
      change e *ᵥ lie_bracket_space.v L ((lie_bracket_space.v L).symm t) = lie_bracket_space.v L ((lie_bracket_space.v L).symm t)
      rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
      change lie_bracket_space.v L ((lie_bracket_space.v L).symm t) ∈ 𝔰
      rw [LinearEquiv.apply_symm_apply]; exact ht⟩
    have := hact t'
    rw [show lie_bracket_space.v L t'.1.1 = t from LinearEquiv.apply_symm_apply _ _] at this
    change _ *ᵥ t ∈ 𝔰
    rw [this]
    exact hmem _
  · intro t ht
    have htf : e *ᵥ t = t := AdmissibleHeightParameters.projection_fixes_subspace hc ht
    let t' : irreducible_lie_subalgebra hs hc := ⟨⟨(lie_bracket_space.v L).symm t, by
      change e *ᵥ lie_bracket_space.v L ((lie_bracket_space.v L).symm t) = lie_bracket_space.v L ((lie_bracket_space.v L).symm t)
      rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
      change lie_bracket_space.v L ((lie_bracket_space.v L).symm t) ∈ 𝔰
      rw [LinearEquiv.apply_symm_apply]; exact ht⟩
    let t₂ : irreducible_lie_subalgebra hs hc := t' - α t' • coroot α
    refine ⟨lie_bracket_space.v L t₂.1.1, hmem t₂, ?_⟩
    change _ *ᵥ lie_bracket_space.v L t₂.1.1 = t
    rw [hact t₂]
    have h2 : t₂ - α t₂ • coroot α = t' := by
      have : α t₂ = -(α t') := by
        simp only [t₂, map_sub, map_smul, rea_104, smul_eq_mul]
        ring
      rw [this]
      simp only [t₂]
      module
    rw [h2]
    exact LinearEquiv.apply_symm_apply _ _

theorem AdmissibleHeightParameters.minimal_relation_of_independent_eval (hs : WeightedIrreducibilityBounds L e) (hc : PairedAnticommutationRelations L e 𝔰) : ∀ ν ∈ 𝔰, ν ≠ 0 →
    𝔰 ≤ Submodule.span ℂ ((· *ᵥ ν) '' iterated_twisted_derivation L e 𝔰) := by
  haveI := fixed_lie_subalgebra.exists_integral_polynomial_simple_root hs
  haveI := irreducible_lie_subalgebra.is_cartan_of_double_bracket hs hc
  intro ν hν h_loc_5653
  set Q := Submodule.span ℂ ((· *ᵥ ν) '' iterated_twisted_derivation L e 𝔰) with h_loc_22225
  let h_loc_8204 : irreducible_lie_subalgebra hs hc →ₗ[ℂ] Fin n → ℂ :=
    (lie_bracket_space.v L).toLinearMap ∘ₗ (associated_lie_subalgebra_1 hs).toSubmodule.subtype ∘ₗ (irreducible_lie_subalgebra hs hc).toSubmodule.subtype
  let q : Submodule ℂ (irreducible_lie_subalgebra hs hc) := Q.comap h_loc_8204
  have h1 : (1 : transform_compatible n ℂ) ∈ iterated_twisted_derivation L e 𝔰 := ⟨(LieEndomorphismCompatibility L e).one_mem, by rw [Matrix.mulVecLin_one, Submodule.map_id]⟩
  have hmul : ∀ g ∈ iterated_twisted_derivation L e 𝔰, ∀ ω ∈ iterated_twisted_derivation L e 𝔰, g * ω ∈ iterated_twisted_derivation L e 𝔰 := fun g hg ω hω =>
    ⟨mul_mem hg.1 hω.1, by rw [Matrix.mulVecLin_mul, Submodule.map_comp, hω.2, hg.2]⟩
  have hQ : ∀ g ∈ iterated_twisted_derivation L e 𝔰, ∀ y ∈ Q, g *ᵥ y ∈ Q := by
    intro g hg y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ω, hω, rfl⟩ := hx
      exact Submodule.subset_span ⟨g * ω, hmul g hg ω hω, (mulVec_mulVec _ _ _).symm⟩
    | zero => rw [mulVec_zero]; exact Q.zero_mem
    | add x y _ _ hx hy => rw [mulVec_add]; exact Q.add_mem hx hy
    | smul a x _ hx => rw [mulVec_smul]; exact Q.smul_mem a hx
  have hνf : e *ᵥ ν = ν := AdmissibleHeightParameters.projection_fixes_subspace hc hν
  let ν' : irreducible_lie_subalgebra hs hc := ⟨⟨(lie_bracket_space.v L).symm ν, by
    change e *ᵥ lie_bracket_space.v L ((lie_bracket_space.v L).symm ν) = lie_bracket_space.v L ((lie_bracket_space.v L).symm ν)
    rw [LinearEquiv.apply_symm_apply]; exact hνf⟩, by
    change lie_bracket_space.v L ((lie_bracket_space.v L).symm ν) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hν⟩
  have hq : q = ⊤ := by
    refine RootPairing.IsIrreducible.eq_top_of_invtSubmodule_coreflection (P := rootSystem (irreducible_lie_subalgebra hs hc)) q
      (fun i => ?_) ?_
    · rw [Module.End.mem_invtSubmodule]
      intro t' ht'
      obtain ⟨g, hg, hact⟩ := AdmissibleHeightParameters.exists_root_reflection_matrix hs hc i.1 (LieSubalgebra.isNonZero_coe_root i)
      change h_loc_8204 (t' - i.1 t' • coroot i.1) ∈ Q
      have := hact t'
      change g *ᵥ h_loc_8204 t' = h_loc_8204 (t' - i.1 t' • coroot i.1) at this
      rw [← this]
      exact hQ g hg _ ht'
    · intro hbot
      have h_loc_14326 : ν' ∈ q := by
        change h_loc_8204 ν' ∈ Q
        rw [show h_loc_8204 ν' = ν from LinearEquiv.apply_symm_apply (lie_bracket_space.v L) ν]
        exact Submodule.subset_span ⟨1, h1, one_mulVec ν⟩
      rw [hbot, Submodule.mem_bot] at h_loc_14326
      apply h_loc_5653
      have := congrArg h_loc_8204 h_loc_14326
      rwa [map_zero, show h_loc_8204 ν' = ν from LinearEquiv.apply_symm_apply (lie_bracket_space.v L) ν] at this
  intro t ht
  have htf : e *ᵥ t = t := AdmissibleHeightParameters.projection_fixes_subspace hc ht
  let t' : irreducible_lie_subalgebra hs hc := ⟨⟨(lie_bracket_space.v L).symm t, by
    change e *ᵥ lie_bracket_space.v L ((lie_bracket_space.v L).symm t) = lie_bracket_space.v L ((lie_bracket_space.v L).symm t)
    rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
    change lie_bracket_space.v L ((lie_bracket_space.v L).symm t) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact ht⟩
  have : t' ∈ q := hq ▸ Submodule.mem_top
  have h2 : h_loc_8204 t' ∈ Q := this
  rwa [show h_loc_8204 t' = t from LinearEquiv.apply_symm_apply (lie_bracket_space.v L) t] at h2

end h_arg_13905

theorem admissible_height_parameters_1 : AdmissibleHeightParameters := by
  intro n
  exact ⟨n ^ n, fun L e 𝔰 _ hs hc => ⟨AdmissibleHeightParameters.fin hs hc, AdmissibleHeightParameters.minimal_relation_of_independent_eval hs hc, AdmissibleHeightParameters.is_unit_of_specialized_block_matrix hs hc⟩⟩

end finite_scale_index.integral_polynomial_hypothesis
