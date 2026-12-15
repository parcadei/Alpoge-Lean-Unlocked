import Mathlib
import P.ExistsBoundedIntegerKernelGenerators_M39599

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis
open Matrix finite_scale_index.L Module
open finite_scale_index.indexed_polynomial_row (polynomial_base exists_spanning_field_generators is_lie_invariant satisfies_hypersurface_equations)

section
variable {n : ℕ}

theorem form_eq_map_rat {L : IntegralLieBracket n} (K : Type) [Field K] [CharZero K] :
    scaled_mul_mem_filtration L K = (scaled_mul_mem_filtration L ℚ).map (Rat.castHom K) := by
  ext i j
  simp [scaled_mul_mem_filtration]

theorem killing_matrix_det_ne_zero (D : IsHypersurfacePresentation) (K : Type) [Field K] [CharZero K] : (scaled_mul_mem_filtration D.L K).det ≠ 0 := by
  have hR : (scaled_mul_mem_filtration D.L ℚ).det ≠ 0 := by
    intro h0
    have h1 : (scaled_mul_mem_filtration D.L ℝ).det = 0 := by
      rw [form_eq_map_rat (L := D.L) ℝ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    have := D.mem.2.det_pos
    rw [det_neg, det_mul, h1] at this
    simp at this
  rw [form_eq_map_rat (L := D.L) K, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero _).2 hR

theorem eq_zero_of_trace_ad_mul_eq_zero (D : IsHypersurfacePresentation) {K : Type} [Field K] [CharZero K] (u : complex_coordinate_condition D.n K)
    (h : ∀ y, (ad D.L K u * ad D.L K y).trace = 0) : u = 0 := by
  have wed_100 : u ᵥ* scaled_mul_mem_filtration D.L K = 0 := by
    ext j
    have := h (Pi.single j 1)
    rw [← dot_killing_mul_vec_eq_trace_2, dotProduct_mulVec, dotProduct_single, mul_one] at this
    simpa using this
  exact eq_zero_of_vecMul_eq_zero (killing_matrix_det_ne_zero D K) wed_100

theorem ad_mul_vec_of_commuting {L : IntegralLieBracket n} {K : Type} [Field K] (μ : transform_compatible n K) (hμ : ∀ z, μ * ad L K z = ad L K z * μ)
    (x : complex_coordinate_condition n K) : ad L K (μ *ᵥ x) = μ * ad L K x := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro z
  simp only [Matrix.toLin'_apply]
  rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, ← hμ z, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap x z, mulVec_neg]

theorem rational_matrix_commutes_with_centroid (D : IsHypersurfacePresentation) (𝔱 : RootCorootAxioms D.n) (δ : transform_compatible D.n ℚ) (hc : D.exists_common_valuation_denominator 𝔱 = 𝔱) (hδ : Lie.ProductFieldAutomorphism D.L δ)
    (hf : ∀ a ∈ 𝔱, δ *ᵥ a = a) (ω : transform_compatible D.n ℚ) (hω : ω ∈ W.matrix_sequence_congruence D) : δ * ω = ω * δ := by
  have h_mem_1208 : ∀ t, t ∈ 𝔱 ↔ ∀ x ∈ 𝔱, ad D.L ℚ x *ᵥ t = 0 := by
    intro t
    conv_lhs => rw [← hc]
    simp [IsHypersurfacePresentation.exists_common_valuation_denominator, Submodule.mem_iInf]
  obtain ⟨δ', e⟩ := hδ.1.exists_right_inv
  have e' : δ' * δ = 1 := mul_eq_one_comm.1 e
  have hm : SurjectiveParabolicLieEndomorphism D.L δ := hδ.2
  have hm' : SurjectiveParabolicLieEndomorphism D.L δ' := hm.exi_104 e
  have h_loc_10146 : ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω := hω
  set μ := δ * ω * δ' - ω with hμ
  have period_growth : ∀ z, μ * ad D.L ℚ z = ad D.L ℚ z * μ := by
    intro z
    have h1 : δ * ω * δ' * ad D.L ℚ z = ad D.L ℚ z * (δ * ω * δ') := by
      rw [mul_assoc, hm' z, ← mul_assoc, mul_assoc δ, h_loc_10146, ← mul_assoc, hm, mulVec_mulVec, e, one_mulVec]
      simp only [mul_assoc]
    rw [hμ, sub_mul, mul_sub, h1, h_loc_10146]
  have kt : ∀ t ∈ 𝔱, μ *ᵥ t = 0 := by
    intro t ht
    have h1 : ω *ᵥ t ∈ 𝔱 := (h_mem_1208 _).2 fun x hx => by
      rw [mulVec_mulVec, ← h_loc_10146, ← mulVec_mulVec, (h_mem_1208 t).1 ht x hx, mulVec_zero]
    have h2 : δ' *ᵥ t = t := by rw [← hf t ht, mulVec_mulVec, e', one_mulVec, hf t ht]
    rw [hμ, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h2, hf _ h1, sub_self]
  have sq : ∀ y, μ *ᵥ μ *ᵥ y = 0 := by
    intro y
    apply kt
    refine (h_mem_1208 _).2 fun x hx => ?_
    rw [mulVec_mulVec, ← period_growth, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap, mulVec_neg, mulVec_mulVec, period_growth, ← mulVec_mulVec, kt x hx,
      mulVec_zero, neg_zero]
  have mm : μ * μ = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro y
    simp only [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply, ← mulVec_mulVec]
    exact sq y
  have zero : ∀ x, μ *ᵥ x = 0 := by
    intro x
    apply eq_zero_of_trace_ad_mul_eq_zero D
    intro y
    rw [ad_mul_vec_of_commuting μ period_growth, mul_assoc]
    have c2 : μ * (ad D.L ℚ x * ad D.L ℚ y) = ad D.L ℚ x * ad D.L ℚ y * μ := by
      rw [← mul_assoc, period_growth, mul_assoc, period_growth, mul_assoc]
    have hn : IsNilpotent (μ * (ad D.L ℚ x * ad D.L ℚ y)) := by
      obtain ⟨B, hB⟩ : ∃ B, B = ad D.L ℚ x * ad D.L ℚ y := ⟨_, rfl⟩
      rw [← hB] at c2 ⊢
      refine ⟨2, ?_⟩
      calc (μ * B) ^ 2 = μ * (B * μ) * B := by rw [pow_two]; simp only [mul_assoc]
        _ = μ * (μ * B) * B := by rw [← c2]
        _ = 0 := by rw [← mul_assoc, mm, zero_mul, zero_mul]
    exact (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
  have mu_ne_zero : μ = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro y
    simpa using zero y
  have h3 : δ * ω * δ' = ω := sub_eq_zero.1 (hμ ▸ mu_ne_zero)
  calc δ * ω = δ * ω * δ' * δ := by rw [mul_assoc (δ * ω), e', mul_one]
    _ = ω * δ := by rw [h3]

end

def lie_polynomial_space {n : ℕ} (_L : IntegralLieBracket n) : Type := Fin n → ℂ

section
variable {n : ℕ} (L : IntegralLieBracket n)

theorem ad_add_mul_vec_2 (x y z : Fin n → ℂ) : ad L ℂ (x + y) *ᵥ z = ad L ℂ x *ᵥ z + ad L ℂ y *ᵥ z := by
  rw [ad_eq_structure_matrix, map_add, add_mulVec]
  rfl

theorem ad_jacobi_mul_vec (x y z : Fin n → ℂ) :
    ad L ℂ x *ᵥ ad L ℂ y *ᵥ z = ad L ℂ (ad L ℂ x *ᵥ y) *ᵥ z + ad L ℂ y *ᵥ ad L ℂ x *ᵥ z := by
  rw [ad_mul_vec_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  abel

instance complex_lie_add_comm_group : AddCommGroup (lie_polynomial_space L) := inferInstanceAs (AddCommGroup (Fin n → ℂ))
instance complex_lie_ring : LieRing (lie_polynomial_space L) :=
  { (inferInstance : AddCommGroup (lie_polynomial_space L)) with
    bracket := fun x y => (ad L ℂ x *ᵥ y : Fin n → ℂ)
    add_lie := fun x y z => ad_add_mul_vec_2 L x y z
    lie_add := fun x y z => mulVec_add (ad L ℂ x) y z
    lie_self := fun x => ad_mul_vec_self_1 (L := L) (R := ℂ) x
    leibniz_lie := fun x y z => ad_jacobi_mul_vec L x y z }
instance complex_lie_module : Module ℂ (lie_polynomial_space L) := inferInstanceAs (Module ℂ (Fin n → ℂ))
instance complex_lie_algebra : LieAlgebra ℂ (lie_polynomial_space L) where
  lie_smul := fun c x y => mulVec_smul (ad L ℂ x) c y
instance complex_lie_finite_dimensional : FiniteDimensional ℂ (lie_polynomial_space L) := inferInstanceAs (FiniteDimensional ℂ (Fin n → ℂ))

def coordinate_linear_equiv_1 : (Fin n → ℂ) ≃ₗ[ℂ] lie_polynomial_space L where
  toFun := id
  invFun := id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem coordinate_lie_bracket (x y : Fin n → ℂ) : ⁅coordinate_linear_equiv_1 L x, coordinate_linear_equiv_1 L y⁆ = coordinate_linear_equiv_1 L (ad L ℂ x *ᵥ y) := rfl

theorem killing_form_eq_trace_ad_mul (x y : Fin n → ℂ) :
    killingForm ℂ (lie_polynomial_space L) (coordinate_linear_equiv_1 L x) (coordinate_linear_equiv_1 L y) = (ad L ℂ x * ad L ℂ y).trace := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ ((Pi.basisFun ℂ (Fin n)).map (coordinate_linear_equiv_1 L))]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, Basis.map_apply, Basis.map_repr]
  simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, Pi.basisFun_apply]
  rw [coordinate_lie_bracket, coordinate_lie_bracket, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, Pi.basisFun_repr, mulVec_mulVec,
    mulVec_single_one]
  rfl
end

theorem coordinate_lie_algebra_is_killing (D : IsHypersurfacePresentation) : LieAlgebra.IsKilling ℂ (lie_polynomial_space D.L) := by
  refine ⟨?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [LieSubmodule.mem_bot]
  rw [LieIdeal.mem_killingCompl] at hx
  have h0 : (coordinate_linear_equiv_1 D.L).symm x = 0 := by
    apply eq_zero_of_trace_ad_mul_eq_zero D (K := ℂ)
    intro y
    have := hx (coordinate_linear_equiv_1 D.L y) (LieSubmodule.mem_top _)
    rw [← (coordinate_linear_equiv_1 D.L).apply_symm_apply x, killing_form_eq_trace_ad_mul, Matrix.trace_mul_comm] at this
    exact this
  simpa using congrArg (coordinate_linear_equiv_1 D.L) h0

instance complex_lie_is_killing (D : IsHypersurfacePresentation) : LieAlgebra.IsKilling ℂ (lie_polynomial_space D.L) := coordinate_lie_algebra_is_killing D

section
variable (D : IsHypersurfacePresentation)
local notation "𝕍" => lie_polynomial_space D.L

def lie_ideal_locus : Set (LieIdeal ℂ 𝕍) := {I | IsAtom I}

theorem finite_lie_ideal_locus : (lie_ideal_locus D).Finite :=
  WellFoundedGT.finite_of_sSupIndep LieAlgebra.IsSemisimple.sSupIndep_isAtom

theorem supremum_simple_ideals_eq_top : sSup (lie_ideal_locus D) = ⊤ := LieAlgebra.IsSemisimple.sSup_atoms_eq_top

theorem ideal_is_compl_killing_compl (I : LieIdeal ℂ 𝕍) : IsCompl (I : Submodule ℂ 𝕍) (I.killingCompl : Submodule ℂ 𝕍) :=
  (LieSubmodule.isCompl_toSubmodule).2 I.isCompl_killingCompl

def lie_ideal_endomorphism (I : LieIdeal ℂ 𝕍) : 𝕍 →ₗ[ℂ] 𝕍 := Submodule.projection _ _ (ideal_is_compl_killing_compl D I)

variable {D}

theorem lie_ideal_endomorphism_apply_mem {I : LieIdeal ℂ 𝕍} {x : 𝕍} (h : x ∈ I) : lie_ideal_endomorphism D I x = x :=
  Submodule.projection_apply_of_mem_left _ h

theorem lie_endomorphism_eq_zero_of_killing_compl {I : LieIdeal ℂ 𝕍} {x : 𝕍} (h : x ∈ I.killingCompl) : lie_ideal_endomorphism D I x = 0 :=
  Submodule.projection_apply_of_mem_right _ h

theorem lie_ideal_endomorphism_mem (I : LieIdeal ℂ 𝕍) (x : 𝕍) : lie_ideal_endomorphism D I x ∈ I := Submodule.projection_apply_mem _ x

theorem sub_projection_mem_killing_compl (I : LieIdeal ℂ 𝕍) (x : 𝕍) : x - lie_ideal_endomorphism D I x ∈ I.killingCompl := Submodule.sub_projection_mem _ x

theorem ideal_projection_map_bracket (I : LieIdeal ℂ 𝕍) (a x : 𝕍) : lie_ideal_endomorphism D I ⁅a, x⁆ = ⁅a, lie_ideal_endomorphism D I x⁆ := by
  have e : x = lie_ideal_endomorphism D I x + (x - lie_ideal_endomorphism D I x) := by abel
  conv_lhs => rw [e, lie_add, map_add]
  rw [lie_ideal_endomorphism_apply_mem (I.lie_mem (lie_ideal_endomorphism_mem I x)), lie_endomorphism_eq_zero_of_killing_compl (I.killingCompl.lie_mem (sub_projection_mem_killing_compl I x)), add_zero]

theorem eq_zero_of_central {y : 𝕍} (h : ∀ z : 𝕍, ⁅y, z⁆ = 0) : y = 0 := by
  have : y ∈ LieIdeal.killingCompl ℂ 𝕍 ⊤ := by
    rw [LieIdeal.mem_killingCompl]
    intro z _
    rw [killingForm_apply_apply]
    have : LieAlgebra.ad ℂ 𝕍 y = 0 := LinearMap.ext fun w => by rw [LieAlgebra.ad_apply, h]; rfl
    rw [this, LinearMap.comp_zero, map_zero]
  rw [LieAlgebra.IsKilling.killingCompl_top_eq_bot] at this
  exact (LieSubmodule.mem_bot y).1 this

theorem distinct_ideals_killing_orthogonal {I J : LieIdeal ℂ 𝕍} (hI : I ∈ lie_ideal_locus D) (blo_104 : J ∈ lie_ideal_locus D) (h : I ≠ J) :
    J ≤ I.killingCompl := by
  have hd : I ⊓ J = ⊥ := disjoint_iff.1 (IsAtom.disjoint_of_ne hI blo_104 h)
  intro y hy
  rw [LieIdeal.mem_killingCompl]
  intro x hx
  rw [killingForm_apply_apply]
  have : LieAlgebra.ad ℂ 𝕍 x ∘ₗ LieAlgebra.ad ℂ 𝕍 y = 0 := LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, LinearMap.zero_apply]
    have l1 : ⁅y, z⁆ ∈ J := by rw [← lie_skew]; exact J.neg_mem (J.lie_mem hy)
    have exists_square_decomposition_of_quartic : ⁅x, ⁅y, z⁆⁆ ∈ I := by rw [← lie_skew]; exact I.neg_mem (I.lie_mem hx)
    have h1 : ⁅x, ⁅y, z⁆⁆ ∈ I ⊓ J := ⟨exists_square_decomposition_of_quartic, J.lie_mem l1⟩
    rw [hd] at h1
    exact (LieSubmodule.mem_bot _).1 h1
  rw [this, map_zero]

theorem ext_on_lie_ideals {g h : 𝕍 →ₗ[ℂ] 𝕍} (e : ∀ K ∈ lie_ideal_locus D, ∀ x ∈ K, g x = h x) : g = h := by
  have : (⊤ : Submodule ℂ 𝕍) ≤ LinearMap.eqLocus g h := by
    rw [← LieSubmodule.top_toSubmodule (R := ℂ) (L := 𝕍) (M := 𝕍), ← supremum_simple_ideals_eq_top D, LieSubmodule.sSup_toSubmodule]
    refine sSup_le ?_
    rintro _ ⟨K, hK, rfl⟩ x hx
    exact e K hK x hx
  exact LinearMap.ext fun x => this (Submodule.mem_top (x := x))

theorem sum_ideal_endomorphisms_eq_id : ∑ I ∈ (finite_lie_ideal_locus D).toFinset, lie_ideal_endomorphism D I = LinearMap.id := by
  apply ext_on_lie_ideals
  intro K hK x hx
  rw [LinearMap.sum_apply, Finset.sum_eq_single K, lie_ideal_endomorphism_apply_mem hx, LinearMap.id_apply]
  · intro I hI hIK
    exact lie_endomorphism_eq_zero_of_killing_compl (distinct_ideals_killing_orthogonal ((finite_lie_ideal_locus D).mem_toFinset.1 hI) hK hIK hx)
  · intro h
    exact absurd ((finite_lie_ideal_locus D).mem_toFinset.2 hK) h

theorem distinct_ideal_projections_comp_zero {I J : LieIdeal ℂ 𝕍} (hI : I ∈ lie_ideal_locus D) (blo_104 : J ∈ lie_ideal_locus D) (h : I ≠ J) :
    lie_ideal_endomorphism D I ∘ₗ lie_ideal_endomorphism D J = 0 :=
  LinearMap.ext fun x => lie_endomorphism_eq_zero_of_killing_compl (distinct_ideals_killing_orthogonal hI blo_104 h (lie_ideal_endomorphism_mem J x))
end

section
variable {D : IsHypersurfacePresentation}
local notation "𝕍" => lie_polynomial_space D.L
local notation "𝕛" => coordinate_linear_equiv_1 D.L

theorem complex_matrix_ext_mul_vec {A B : transform_compatible D.n ℂ} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun x => by simpa using h x)

theorem bracket_coordinates_eq_ad_mul_vec (a : complex_coordinate_condition D.n ℂ) (v : 𝕍) : (𝕛).symm ⁅𝕛 a, v⁆ = ad D.L ℂ a *ᵥ (𝕛).symm v := rfl

def lie_ideal_matrix (I : LieIdeal ℂ 𝕍) : transform_compatible D.n ℂ :=
  LinearMap.toMatrix' ((𝕛).symm.toLinearMap ∘ₗ lie_ideal_endomorphism D I ∘ₗ (𝕛).toLinearMap)

theorem ideal_matrix_mul_vec (I : LieIdeal ℂ 𝕍) (x : complex_coordinate_condition D.n ℂ) : lie_ideal_matrix I *ᵥ x = (𝕛).symm (lie_ideal_endomorphism D I (𝕛 x)) := by
  rw [lie_ideal_matrix, LinearMap.toMatrix'_mulVec]
  rfl

def lie_ideal_polynomial (I : LieIdeal ℂ 𝕍) : polynomial_base D.n ℂ := (I : Submodule ℂ 𝕍).comap (𝕛).toLinearMap

theorem mem_ideal_submodule_iff {I : LieIdeal ℂ 𝕍} {x : complex_coordinate_condition D.n ℂ} : x ∈ lie_ideal_polynomial I ↔ 𝕛 x ∈ I := Iff.rfl

theorem stabilizer_eq_top_iff_ad_mem (W : polynomial_base D.n ℂ) : exists_spanning_field_generators D.L W = ⊤ ↔ ∀ b ∈ W, ∀ x, ad D.L ℂ b *ᵥ x ∈ W := by
  rw [Submodule.eq_top_iff']
  simp only [exists_spanning_field_generators, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply]
  exact ⟨fun h b hb x => h x b hb, fun h x b hb => h b hb x⟩

theorem ideal_stabilizer_eq_top (I : LieIdeal ℂ 𝕍) : exists_spanning_field_generators D.L (lie_ideal_polynomial I) = ⊤ := by
  rw [stabilizer_eq_top_iff_ad_mem]
  intro b hb x
  rw [mem_ideal_submodule_iff]
  show ⁅𝕛 b, 𝕛 x⁆ ∈ I
  rw [← lie_skew]
  exact I.neg_mem (I.lie_mem hb)

def lie_ideal_of_spanning_polynomials (W : polynomial_base D.n ℂ) (hW : exists_spanning_field_generators D.L W = ⊤) : LieIdeal ℂ 𝕍 :=
  { (W.map (𝕛).toLinearMap) with
    lie_mem := fun {x m} hm => by
      obtain ⟨w, hw, rfl⟩ := hm
      refine ⟨ad D.L ℂ ((𝕛).symm x) *ᵥ w, ?_, rfl⟩
      rw [ad_mul_vec_eq_neg_swap]
      exact W.neg_mem ((stabilizer_eq_top_iff_ad_mem W).1 hW w hw _) }

theorem mem_transported_ideal {W : polynomial_base D.n ℂ} {hW : exists_spanning_field_generators D.L W = ⊤} {v : 𝕍} : v ∈ lie_ideal_of_spanning_polynomials W hW ↔ (𝕛).symm v ∈ W := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro h
    exact ⟨_, h, (𝕛).apply_symm_apply v⟩

theorem ideal_of_subspace_eq_self (W : polynomial_base D.n ℂ) (hW : exists_spanning_field_generators D.L W = ⊤) : lie_ideal_polynomial (lie_ideal_of_spanning_polynomials W hW) = W := by
  ext x
  rw [mem_ideal_submodule_iff, mem_transported_ideal, LinearEquiv.symm_apply_apply]

theorem ideal_submodule_eq_bot_iff {I : LieIdeal ℂ 𝕍} : lie_ideal_polynomial I = ⊥ ↔ I = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro v wed_100
    have : (𝕛).symm v ∈ lie_ideal_polynomial I := by rw [mem_ideal_submodule_iff, LinearEquiv.apply_symm_apply]; exact wed_100
    rw [h, Submodule.mem_bot] at this
    rw [LieSubmodule.mem_bot, ← (𝕛).apply_symm_apply v, this, map_zero]
  · rintro rfl
    ext x
    simp [mem_ideal_submodule_iff]

theorem ideal_submodule_le_iff {I J : LieIdeal ℂ 𝕍} : lie_ideal_polynomial I ≤ lie_ideal_polynomial J ↔ I ≤ J := by
  constructor
  · intro h v wed_100
    have := h (show (𝕛).symm v ∈ lie_ideal_polynomial I by rw [mem_ideal_submodule_iff, LinearEquiv.apply_symm_apply]; exact wed_100)
    rwa [mem_ideal_submodule_iff, LinearEquiv.apply_symm_apply] at this
  · intro h x hx
    exact h hx

theorem invariant_subspace_ideal_relation (I : LieIdeal ℂ 𝕍) : IsAtom I ↔ Minimal (fun W => W ≠ ⊥ ∧ exists_spanning_field_generators D.L W = ⊤) (lie_ideal_polynomial I) := by
  constructor
  · intro hI
    refine ⟨⟨fun h => hI.1 (ideal_submodule_eq_bot_iff.1 h), ideal_stabilizer_eq_top I⟩, fun W hW hle => ?_⟩
    have blo_104 : lie_ideal_of_spanning_polynomials W hW.2 ≤ I := by rw [← ideal_submodule_le_iff, ideal_of_subspace_eq_self]; exact hle
    rcases hI.le_iff.1 blo_104 with h | h
    · exact absurd (by rw [← ideal_of_subspace_eq_self W hW.2, h, ideal_submodule_eq_bot_iff]) hW.1
    · rw [← h, ideal_of_subspace_eq_self]
  · intro hm
    refine ⟨fun h => hm.1.1 (ideal_submodule_eq_bot_iff.2 h), fun J blo_104 => ?_⟩
    by_contra h
    have := hm.2 ⟨fun h' => h (ideal_submodule_eq_bot_iff.1 h'), ideal_stabilizer_eq_top J⟩ (ideal_submodule_le_iff.2 blo_104.le)
    exact blo_104.not_ge (ideal_submodule_le_iff.1 this)

theorem range_ideal_matrix (I : LieIdeal ℂ 𝕍) : LinearMap.range (lie_ideal_matrix I).mulVecLin = lie_ideal_polynomial I := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, ideal_matrix_mul_vec, mem_ideal_submodule_iff, LinearEquiv.apply_symm_apply]
    exact lie_ideal_endomorphism_mem I _
  · intro x hx
    refine ⟨x, ?_⟩
    rw [Matrix.mulVecLin_apply, ideal_matrix_mul_vec, lie_ideal_endomorphism_apply_mem (x := 𝕛 x) hx, LinearEquiv.symm_apply_apply]

theorem ideal_matrix_satisfies_equations {I : LieIdeal ℂ 𝕍} (hI : I ∈ lie_ideal_locus D) : satisfies_hypersurface_equations D (lie_ideal_matrix I) := by
  refine ⟨complex_matrix_ext_mul_vec fun x => ?_, fun a => complex_matrix_ext_mul_vec fun x => ?_, ?_⟩
  · rw [← mulVec_mulVec, ideal_matrix_mul_vec, ideal_matrix_mul_vec, LinearEquiv.apply_symm_apply, lie_ideal_endomorphism_apply_mem (lie_ideal_endomorphism_mem I _)]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, ideal_matrix_mul_vec, ideal_matrix_mul_vec, ← bracket_coordinates_eq_ad_mul_vec]
    congr 1
    rw [← ideal_projection_map_bracket]
    rfl
  · rw [is_lie_invariant, range_ideal_matrix]
    exact (invariant_subspace_ideal_relation I).1 hI
end

section
variable {D : IsHypersurfacePresentation}
local notation "𝕍" => lie_polynomial_space D.L
local notation "𝕛" => coordinate_linear_equiv_1 D.L

theorem exists_ideal_projection_matrix {ε : transform_compatible D.n ℂ} (h : satisfies_hypersurface_equations D ε) : ∃ I ∈ lie_ideal_locus D, ε = lie_ideal_matrix I := by
  obtain ⟨local_valuation_transfer_of_variable_family, hc, hm⟩ := h
  have hm' : Minimal (fun V => V ≠ ⊥ ∧ exists_spanning_field_generators D.L V = ⊤) (LinearMap.range ε.mulVecLin) := hm
  have hW : exists_spanning_field_generators D.L (LinearMap.range ε.mulVecLin) = ⊤ := hm'.1.2
  have hI : lie_ideal_of_spanning_polynomials _ hW ∈ lie_ideal_locus D := (invariant_subspace_ideal_relation _).2 (by rw [ideal_of_subspace_eq_self]; exact hm')
  refine ⟨_, hI, ?_⟩
  let f : 𝕍 →ₗ[ℂ] 𝕍 := (𝕛).toLinearMap ∘ₗ Matrix.toLin' ε ∘ₗ (𝕛).symm.toLinearMap
  have subspace_discrepancy : ∀ v, f v = 𝕛 (ε *ᵥ (𝕛).symm v) := fun v => rfl
  have fb : ∀ a v : 𝕍, f ⁅a, v⁆ = ⁅a, f v⁆ := by
    intro a v
    show 𝕛 (ε *ᵥ (ad D.L ℂ ((𝕛).symm a) *ᵥ (𝕛).symm v)) = 𝕛 (ad D.L ℂ ((𝕛).symm a) *ᵥ (ε *ᵥ (𝕛).symm v))
    rw [mulVec_mulVec, hc, ← mulVec_mulVec]
  have h_loc_14024 : ∀ u v : 𝕍, f ⁅u, v⁆ = ⁅f u, v⁆ := by
    intro u v
    rw [← lie_skew, map_neg, fb, lie_skew]
  have h_loc_6440 : ∀ v, f v ∈ lie_ideal_of_spanning_polynomials _ hW := fun v => by
    rw [mem_transported_ideal, subspace_discrepancy, LinearEquiv.symm_apply_apply]
    exact ⟨_, rfl⟩
  have admissible_weight_valuation_bound_1 : ∀ v, f (f v) = f v := fun v => by
    rw [subspace_discrepancy, subspace_discrepancy, LinearEquiv.symm_apply_apply, mulVec_mulVec, local_valuation_transfer_of_variable_family]
  have fix : ∀ v ∈ lie_ideal_of_spanning_polynomials _ hW, f v = v := by
    intro v wed_100
    rw [mem_transported_ideal] at wed_100
    obtain ⟨w, hw⟩ := wed_100
    have e1 : (𝕛).symm v = ε *ᵥ w := hw.symm
    rw [subspace_discrepancy, e1, mulVec_mulVec, local_valuation_transfer_of_variable_family, ← e1, LinearEquiv.apply_symm_apply]
  have key : f = lie_ideal_endomorphism D (lie_ideal_of_spanning_polynomials _ hW) := by
    apply ext_on_lie_ideals
    intro K hK x hx
    by_cases hKI : K = lie_ideal_of_spanning_polynomials _ hW
    · subst hKI
      rw [fix x hx, lie_ideal_endomorphism_apply_mem hx]
    · rw [lie_endomorphism_eq_zero_of_killing_compl (distinct_ideals_killing_orthogonal hI hK (Ne.symm hKI) hx)]
      apply eq_zero_of_central
      intro z
      have specialize_integer_variables : z = f z + (z - f z) := by abel
      rw [specialize_integer_variables, lie_add]
      have h1 : ⁅f x, f z⁆ = 0 := by
        rw [← h_loc_14024]
        have m : ⁅x, f z⁆ ∈ K ⊓ lie_ideal_of_spanning_polynomials _ hW :=
          ⟨by rw [← lie_skew]; exact K.neg_mem (K.lie_mem hx), (lie_ideal_of_spanning_polynomials _ hW).lie_mem (h_loc_6440 z)⟩
        rw [disjoint_iff.1 (IsAtom.disjoint_of_ne hK hI hKI)] at m
        rw [(LieSubmodule.mem_bot _).1 m, map_zero]
      have h2 : ⁅f x, z - f z⁆ = 0 := by
        rw [← h_loc_14024, fb, map_sub, admissible_weight_valuation_bound_1, sub_self, lie_zero]
      rw [h1, h2, add_zero]
  apply complex_matrix_ext_mul_vec
  intro x
  rw [ideal_matrix_mul_vec, ← key, subspace_discrepancy, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

theorem ideal_projection_matrix_injective {I J : LieIdeal ℂ 𝕍} (h : lie_ideal_matrix I = lie_ideal_matrix J) : I = J := by
  have := congrArg (fun A : transform_compatible D.n ℂ => LinearMap.range A.mulVecLin) h
  simp only [range_ideal_matrix] at this
  exact le_antisymm (ideal_submodule_le_iff.1 this.le) (ideal_submodule_le_iff.1 this.ge)

theorem sum_ideal_projection_matrices : ∑ I ∈ (finite_lie_ideal_locus D).toFinset, lie_ideal_matrix I = 1 := by
  apply complex_matrix_ext_mul_vec
  intro x
  rw [← Matrix.toLin'_apply, map_sum, LinearMap.sum_apply]
  simp only [Matrix.toLin'_apply, ideal_matrix_mul_vec]
  rw [← map_sum, ← LinearMap.sum_apply, sum_ideal_endomorphisms_eq_id, LinearMap.id_apply, LinearEquiv.symm_apply_apply, one_mulVec]

theorem distinct_ideal_matrices_mul_zero {I J : LieIdeal ℂ 𝕍} (hI : I ∈ lie_ideal_locus D) (blo_104 : J ∈ lie_ideal_locus D) (h : I ≠ J) :
    lie_ideal_matrix I * lie_ideal_matrix J = 0 := by
  apply complex_matrix_ext_mul_vec
  intro x
  rw [← mulVec_mulVec, ideal_matrix_mul_vec, ideal_matrix_mul_vec, LinearEquiv.apply_symm_apply, zero_mulVec]
  have := LinearMap.congr_fun (distinct_ideal_projections_comp_zero hI blo_104 h) (𝕛 x)
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at this
  rw [this, map_zero]
end

section
variable {D : IsHypersurfacePresentation}
local notation "𝕍" => lie_polynomial_space D.L
local notation "𝕛" => coordinate_linear_equiv_1 D.L

theorem map_ad_5 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : complex_coordinate_condition D.n R) :
    (ad D.L R x).map φ = ad D.L S (fun i => φ (x i)) := by
  ext i j
  simp [ad, Matrix.sum_apply, map_sum, map_mul, Matrix.map_apply]

theorem complexification_commutes_with_ad {ω : transform_compatible D.n ℚ} (hω : ω ∈ W.matrix_sequence_congruence D) (a : complex_coordinate_condition D.n ℂ) :
    polynomial_differentiation_condition_1.com_124 ω * ad D.L ℂ a = ad D.L ℂ a * polynomial_differentiation_condition_1.com_124 ω := by
  have hb : ∀ z : complex_coordinate_condition D.n ℚ, polynomial_differentiation_condition_1.com_124 ω * ad D.L ℂ (fun i => (z i : ℂ)) = ad D.L ℂ (fun i => (z i : ℂ)) * polynomial_differentiation_condition_1.com_124 ω := by
    intro z
    have e : ad D.L ℂ (fun i => (z i : ℂ)) = (ad D.L ℚ z).map (Rat.castHom ℂ) := by rw [map_ad_5]; rfl
    have em : polynomial_differentiation_condition_1.com_124 ω = ω.map (Rat.castHom ℂ) := rfl
    rw [e, em, ← Matrix.map_mul, ← Matrix.map_mul, hω z]
  rw [pi_eq_sum_univ a]
  simp only [ad_eq_structure_matrix, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have := hb (fun j => if i = j then 1 else 0)
  simp only [apply_ite, Rat.cast_one, Rat.cast_zero, ad_eq_structure_matrix] at this
  exact this

def induced_linear_operator (X : transform_compatible D.n ℂ) : 𝕍 →ₗ[ℂ] 𝕍 := (𝕛).toLinearMap ∘ₗ Matrix.toLin' X ∘ₗ (𝕛).symm.toLinearMap

theorem matrix_action_apply (X : transform_compatible D.n ℂ) (v : 𝕍) : induced_linear_operator X v = 𝕛 (X *ᵥ (𝕛).symm v) := rfl

theorem map_lie_bracket_right {X : transform_compatible D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) (a v : 𝕍) :
    induced_linear_operator X ⁅a, v⁆ = ⁅a, induced_linear_operator X v⁆ := by
  show 𝕛 (X *ᵥ (ad D.L ℂ ((𝕛).symm a) *ᵥ (𝕛).symm v)) = 𝕛 (ad D.L ℂ ((𝕛).symm a) *ᵥ (X *ᵥ (𝕛).symm v))
  rw [mulVec_mulVec, hX, ← mulVec_mulVec]

theorem centroid_map_bracket_left {X : transform_compatible D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) (u v : 𝕍) :
    induced_linear_operator X ⁅u, v⁆ = ⁅induced_linear_operator X u, v⁆ := by
  rw [← lie_skew, map_neg, map_lie_bracket_right hX, lie_skew]

theorem ideal_projection_zero_of_centralizes {K : LieIdeal ℂ 𝕍} {u : 𝕍} (h : ∀ w ∈ K, ⁅u, w⁆ = 0) : lie_ideal_endomorphism D K u = 0 := by
  apply eq_zero_of_central
  intro z
  have specialize_integer_variables : z = lie_ideal_endomorphism D K z + (z - lie_ideal_endomorphism D K z) := by abel
  rw [specialize_integer_variables, lie_add]
  have h1 : ⁅lie_ideal_endomorphism D K u, lie_ideal_endomorphism D K z⁆ = 0 := by
    have map_partial_sum : lie_ideal_endomorphism D K u = u - (u - lie_ideal_endomorphism D K u) := by abel
    rw [map_partial_sum, sub_lie, h _ (lie_ideal_endomorphism_mem K z)]
    have m : ⁅u - lie_ideal_endomorphism D K u, lie_ideal_endomorphism D K z⁆ ∈ K ⊓ K.killingCompl :=
      ⟨K.lie_mem (lie_ideal_endomorphism_mem K z), by rw [← lie_skew]; exact K.killingCompl.neg_mem (K.killingCompl.lie_mem (sub_projection_mem_killing_compl K u))⟩
    rw [disjoint_iff.1 K.isCompl_killingCompl.disjoint] at m
    rw [(LieSubmodule.mem_bot _).1 m, sub_zero]
  have h2 : ⁅lie_ideal_endomorphism D K u, z - lie_ideal_endomorphism D K z⁆ = 0 := by
    have m : ⁅lie_ideal_endomorphism D K u, z - lie_ideal_endomorphism D K z⁆ ∈ K ⊓ K.killingCompl :=
      ⟨by rw [← lie_skew]; exact K.neg_mem (K.lie_mem (lie_ideal_endomorphism_mem K u)), K.killingCompl.lie_mem (sub_projection_mem_killing_compl K z)⟩
    rw [disjoint_iff.1 K.isCompl_killingCompl.disjoint] at m
    exact (LieSubmodule.mem_bot _).1 m
  rw [h1, h2, add_zero]

theorem centroid_preserves_simple_ideal {X : transform_compatible D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) {I : LieIdeal ℂ 𝕍} (hI : I ∈ lie_ideal_locus D)
    {x : 𝕍} (hx : x ∈ I) : induced_linear_operator X x ∈ I := by
  have e : induced_linear_operator X x = ∑ K ∈ (finite_lie_ideal_locus D).toFinset, lie_ideal_endomorphism D K (induced_linear_operator X x) := by
    rw [← LinearMap.sum_apply, sum_ideal_endomorphisms_eq_id, LinearMap.id_apply]
  rw [e, Finset.sum_eq_single I]
  · exact lie_ideal_endomorphism_mem I _
  · intro K hK hKI
    apply ideal_projection_zero_of_centralizes
    intro w hw
    rw [← centroid_map_bracket_left hX]
    have m : ⁅x, w⁆ ∈ I ⊓ K := ⟨by rw [← lie_skew]; exact I.neg_mem (I.lie_mem hx), K.lie_mem hw⟩
    rw [disjoint_iff.1 (IsAtom.disjoint_of_ne hI ((finite_lie_ideal_locus D).mem_toFinset.1 hK) (Ne.symm hKI))] at m
    rw [(LieSubmodule.mem_bot _).1 m, map_zero]
  · intro h
    exact absurd ((finite_lie_ideal_locus D).mem_toFinset.2 hI) h

theorem centroid_scalar_on_simple_ideal {X : transform_compatible D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) {I : LieIdeal ℂ 𝕍}
    (hI : I ∈ lie_ideal_locus D) : ∃ c : ℂ, ∀ x ∈ I, induced_linear_operator X x = c • x := by
  have hinv : ∀ x ∈ LieSubmodule.toSubmodule I, induced_linear_operator X x ∈ LieSubmodule.toSubmodule I := fun x hx => centroid_preserves_simple_ideal hX hI hx
  have hnt : Nontrivial (LieSubmodule.toSubmodule I) := by
    rw [Submodule.nontrivial_iff_ne_bot, ne_eq, LieSubmodule.toSubmodule_eq_bot]
    exact hI.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((induced_linear_operator X).restrict hinv)
  obtain ⟨v, wed_100⟩ := hc.exists_hasEigenvector
  let E : LieIdeal ℂ 𝕍 :=
    { toSubmodule := LieSubmodule.toSubmodule I ⊓ LinearMap.ker (induced_linear_operator X - c • LinearMap.id)
      lie_mem := fun {a m} hm => by
        obtain ⟨h1, h2⟩ := hm
        refine ⟨I.lie_mem h1, ?_⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero] at h2 ⊢
        rw [map_lie_bracket_right hX, h2, lie_smul] }
  have hE : E ≤ I := fun x hx => hx.1
  have h_loc_1940 : E ≠ ⊥ := by
    intro h
    have hm : (v : 𝕍) ∈ E := by
      refine ⟨v.2, ?_⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero]
      exact congrArg Subtype.val wed_100.apply_eq_smul
    rw [h, LieSubmodule.mem_bot] at hm
    exact wed_100.2 (Subtype.ext hm)
  have h_loc_16511 : E = I := (hI.le_iff.1 hE).resolve_left h_loc_1940
  refine ⟨c, fun x hx => ?_⟩
  have : x ∈ E := h_loc_16511 ▸ hx
  have h2 := this.2
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at h2
  exact h2
end

section
variable {D : IsHypersurfacePresentation}
local notation "𝕍" => lie_polynomial_space D.L
local notation "𝕛" => coordinate_linear_equiv_1 D.L

def lie_ideal_scalar_condition (I : LieIdeal ℂ 𝕍) (X : transform_compatible D.n ℂ) (c : ℂ) : Prop := ∀ x ∈ lie_ideal_polynomial I, X *ᵥ x = c • x

theorem exists_scalar_on_lie_ideal {X : transform_compatible D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) {I : LieIdeal ℂ 𝕍}
    (hI : I ∈ lie_ideal_locus D) : ∃ c, lie_ideal_scalar_condition I X c := by
  obtain ⟨c, hc⟩ := centroid_scalar_on_simple_ideal hX hI
  refine ⟨c, fun x hx => ?_⟩
  have h1 := congrArg (𝕛).symm (hc _ (mem_ideal_submodule_iff.1 hx))
  rw [matrix_action_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, map_smul,
    LinearEquiv.symm_apply_apply] at h1
  exact h1

theorem matrix_ext_on_ideal_spaces {X Y : transform_compatible D.n ℂ} (h : ∀ K ∈ lie_ideal_locus D, ∀ x ∈ lie_ideal_polynomial K, X *ᵥ x = Y *ᵥ x) : X = Y := by
  have e : induced_linear_operator X = induced_linear_operator Y := ext_on_lie_ideals fun K hK v wed_100 => by
    rw [matrix_action_apply, matrix_action_apply, h K hK _ (by rw [mem_ideal_submodule_iff, LinearEquiv.apply_symm_apply]; exact wed_100)]
  apply complex_matrix_ext_mul_vec
  intro x
  have := LinearMap.congr_fun e (𝕛 x)
  rw [matrix_action_apply, matrix_action_apply, LinearEquiv.symm_apply_apply] at this
  exact (𝕛).injective this

theorem projection_scalar_self (I : LieIdeal ℂ 𝕍) : lie_ideal_scalar_condition I (lie_ideal_matrix I) 1 := fun x hx => by
  rw [ideal_matrix_mul_vec, lie_ideal_endomorphism_apply_mem (x := 𝕛 x) hx, LinearEquiv.symm_apply_apply, one_smul]

theorem projection_scalar_other {I K : LieIdeal ℂ 𝕍} (hI : I ∈ lie_ideal_locus D) (hK : K ∈ lie_ideal_locus D) (h : K ≠ I) : lie_ideal_scalar_condition K (lie_ideal_matrix I) 0 :=
  fun x hx => by
    rw [ideal_matrix_mul_vec, lie_endomorphism_eq_zero_of_killing_compl (distinct_ideals_killing_orthogonal hI hK (Ne.symm h) (mem_ideal_submodule_iff.1 hx)), map_zero, zero_smul]

theorem sum_matrix_mul_vec {ι : Type} (s : Finset ι) (A : ι → transform_compatible D.n ℂ) (x : complex_coordinate_condition D.n ℂ) :
    (∑ i ∈ s, A i) *ᵥ x = ∑ i ∈ s, A i *ᵥ x := by
  rw [← Matrix.toLin'_apply, map_sum, LinearMap.sum_apply]
  rfl

theorem complexification_mem_projection_span {ω : transform_compatible D.n ℚ} (hω : ω ∈ W.matrix_sequence_congruence D) :
    polynomial_differentiation_condition_1.com_124 ω ∈ Submodule.span ℂ (((finite_lie_ideal_locus D).toFinset.image lie_ideal_matrix : Finset (transform_compatible D.n ℂ)) : Set (transform_compatible D.n ℂ)) := by
  classical
  have hX := complexification_commutes_with_ad hω
  have ex : ∀ I : LieIdeal ℂ 𝕍, ∃ c, I ∈ lie_ideal_locus D → lie_ideal_scalar_condition I (polynomial_differentiation_condition_1.com_124 ω) c := by
    intro I
    by_cases hI : I ∈ lie_ideal_locus D
    · obtain ⟨c, hc⟩ := exists_scalar_on_lie_ideal hX hI
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hI⟩
  choose c hc using ex
  have e : polynomial_differentiation_condition_1.com_124 ω = ∑ I ∈ (finite_lie_ideal_locus D).toFinset, c I • lie_ideal_matrix I := by
    apply matrix_ext_on_ideal_spaces
    intro K hK x hx
    rw [sum_matrix_mul_vec, hc K hK x hx, Finset.sum_eq_single K]
    · rw [smul_mulVec, projection_scalar_self K x hx, one_smul]
    · intro I hI hIK
      rw [smul_mulVec, projection_scalar_other ((finite_lie_ideal_locus D).mem_toFinset.1 hI) hK (Ne.symm hIK) x hx, zero_smul, smul_zero]
    · intro h
      exact absurd ((finite_lie_ideal_locus D).mem_toFinset.2 hK) h
  rw [e]
  refine Submodule.sum_mem _ fun I hI => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  rw [Finset.coe_image]
  exact ⟨I, hI, rfl⟩

theorem commutant_mem_complexified_span {X : transform_compatible D.n ℂ}
    (hX : ∀ z : complex_coordinate_condition D.n ℚ, X * (ad D.L ℚ z).map (Rat.castHom ℂ) = (ad D.L ℚ z).map (Rat.castHom ℂ) * X) :
    X ∈ Submodule.span ℂ (polynomial_differentiation_condition_1.com_124 '' W.matrix_sequence_congruence D) := by
  classical
  let b := Basis.ofVectorSpace ℚ ℂ
  let MatrixModules : Basis.ofVectorSpaceIndex ℚ ℂ → transform_compatible D.n ℚ := fun α => Matrix.of fun i j => b.repr (X i j) α
  let S := Finset.univ.biUnion (fun p : Fin D.n × Fin D.n => (b.repr (X p.1 p.2)).support)
  have hS : ∀ i j, (b.repr (X i j)).support ⊆ S := fun i j =>
    Finset.subset_biUnion_of_mem (fun p : Fin D.n × Fin D.n => (b.repr (X p.1 p.2)).support) (Finset.mem_univ (i, j))
  have hXe : X = ∑ α ∈ S, b α • polynomial_differentiation_condition_1.com_124 (MatrixModules α) := by
    ext i j
    rw [Matrix.sum_apply]
    conv_lhs => rw [← b.linearCombination_repr (X i j)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (hS i j)]
    · refine Finset.sum_congr rfl fun α _ => ?_
      simp only [Matrix.smul_apply, polynomial_differentiation_condition_1.com_124, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, MatrixModules, Rat.smul_def]
      ring
    · intro α _
      exact zero_smul _ _
  rw [hXe]
  refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨MatrixModules α, ?_, rfl⟩)
  intro z
  ext i j
  have h1 := congrArg (fun M : transform_compatible D.n ℂ => b.repr (M i j) α) (hX z)
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at h1
  simp only [Matrix.mul_apply, Matrix.of_apply, MatrixModules]
  have r1 : ∀ (q : ℚ) (w : ℂ), b.repr (w * Rat.castHom ℂ q) α = q * b.repr w α := fun q w => by
    rw [Rat.coe_castHom, mul_comm, ← Rat.smul_def, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  have r2 : ∀ (q : ℚ) (w : ℂ), b.repr (Rat.castHom ℂ q * w) α = q * b.repr w α := fun q w => by
    rw [Rat.coe_castHom, ← Rat.smul_def, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  simp only [r1, r2] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _
end

section
variable {D : IsHypersurfacePresentation}
local notation "𝕍" => lie_polynomial_space D.L
local notation "𝕛" => coordinate_linear_equiv_1 D.L
local notation "𝔽" => algebraicClosure ℚ ℂ

theorem ideal_matrix_mem_span {I : LieIdeal ℂ 𝕍} (hI : I ∈ lie_ideal_locus D) : lie_ideal_matrix I ∈ Submodule.span ℂ (polynomial_differentiation_condition_1.com_124 '' W.matrix_sequence_congruence D) := by
  apply commutant_mem_complexified_span
  intro z
  rw [map_ad_5]
  exact (ideal_matrix_satisfies_equations hI).2.1 _

theorem lie_ideal_scalar_add {I : LieIdeal ℂ 𝕍} {X Y : transform_compatible D.n ℂ} {c d : ℂ} (h : lie_ideal_scalar_condition I X c) (h' : lie_ideal_scalar_condition I Y d) :
    lie_ideal_scalar_condition I (X + Y) (c + d) := fun x hx => by rw [add_mulVec, h x hx, h' x hx, add_smul]

theorem lie_ideal_scalar_smul {I : LieIdeal ℂ 𝕍} {X : transform_compatible D.n ℂ} {c : ℂ} (a : ℂ) (h : lie_ideal_scalar_condition I X c) :
    lie_ideal_scalar_condition I (a • X) (a * c) := fun x hx => by rw [smul_mulVec, h x hx, smul_smul]

theorem lie_ideal_scalar_mul {I : LieIdeal ℂ 𝕍} {X Y : transform_compatible D.n ℂ} {c d : ℂ} (h : lie_ideal_scalar_condition I X c) (h' : lie_ideal_scalar_condition I Y d) :
    lie_ideal_scalar_condition I (X * Y) (c * d) := fun x hx => by
  rw [← mulVec_mulVec, h' x hx, mulVec_smul, h x hx, smul_smul, mul_comm]

theorem lie_ideal_scalar_one (I : LieIdeal ℂ 𝕍) : lie_ideal_scalar_condition I 1 1 := fun x _ => by rw [one_mulVec, one_smul]

theorem ideal_scalar_zero (I : LieIdeal ℂ 𝕍) : lie_ideal_scalar_condition I 0 0 := fun x _ => by rw [zero_mulVec, zero_smul]

theorem lie_ideal_scalar_congr {I : LieIdeal ℂ 𝕍} {X : transform_compatible D.n ℂ} {c c' : ℂ} (h : lie_ideal_scalar_condition I X c) (e : c = c') : lie_ideal_scalar_condition I X c' :=
  e ▸ h

theorem exists_nonzero_ideal_vector {I : LieIdeal ℂ 𝕍} (hI : I ∈ lie_ideal_locus D) : ∃ x ∈ lie_ideal_polynomial I, x ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot fun h => hI.1 (ideal_submodule_eq_bot_iff.1 h)

theorem ideal_scalar_unique {I : LieIdeal ℂ 𝕍} {X : transform_compatible D.n ℂ} {c c' : ℂ} (hI : I ∈ lie_ideal_locus D) (h : lie_ideal_scalar_condition I X c)
    (h' : lie_ideal_scalar_condition I X c') : c = c' := by
  obtain ⟨x, hx, x0⟩ := exists_nonzero_ideal_vector hI
  exact smul_left_injective ℂ x0 ((h x hx).symm.trans (h' x hx))

theorem aeval_mul_vec_of_eigenvector_5 {A : transform_compatible D.n ℂ} {x : complex_coordinate_condition D.n ℂ} {c : ℂ} (h : A *ᵥ x = c • x) (p : Polynomial ℚ) :
    Polynomial.aeval A p *ᵥ x = Polynomial.aeval c p • x := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a hk => ?_)
  · rw [Polynomial.aeval_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, one_mulVec,
      algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, hp, hq, add_smul]
  · have e1 : Polynomial.C a * Polynomial.X ^ (k + 1) = (Polynomial.C a * Polynomial.X ^ k) * Polynomial.X := by
      rw [pow_succ, mul_assoc]
    rw [e1, map_mul (Polynomial.aeval A), map_mul (Polynomial.aeval c), Polynomial.aeval_X, Polynomial.aeval_X,
      ← mulVec_mulVec, h, mulVec_smul, hk, smul_smul, mul_comm]

theorem ideal_scalar_algebraic {ω : transform_compatible D.n ℚ} {I : LieIdeal ℂ 𝕍} (hI : I ∈ lie_ideal_locus D) {c : ℂ} (h : lie_ideal_scalar_condition I (polynomial_differentiation_condition_1.com_124 ω) c) :
    IsAlgebraic ℚ c := by
  obtain ⟨x, hx, x0⟩ := exists_nonzero_ideal_vector hI
  have hcp : Polynomial.aeval (polynomial_differentiation_condition_1.com_124 ω) ω.charpoly = 0 := by
    have e : polynomial_differentiation_condition_1.com_124 ω = (Algebra.ofId ℚ ℂ).mapMatrix ω := rfl
    rw [e, Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]
  refine ⟨ω.charpoly, (Matrix.charpoly_monic ω).ne_zero, ?_⟩
  have := aeval_mul_vec_of_eigenvector_5 (h x hx) ω.charpoly
  rw [hcp, zero_mulVec] at this
  exact (smul_eq_zero.1 this.symm).resolve_right x0

def matrix_invariance_condition (X : transform_compatible D.n ℂ) : Prop := ∀ i j, X i j ∈ 𝔽

theorem algebraic_matrix_mul {X Y : transform_compatible D.n ℂ} (hX : matrix_invariance_condition X) (hY : matrix_invariance_condition Y) : matrix_invariance_condition (X * Y) := fun i j => by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hX i k) (hY k j)

theorem algebraic_matrix_add {X Y : transform_compatible D.n ℂ} (hX : matrix_invariance_condition X) (hY : matrix_invariance_condition Y) : matrix_invariance_condition (X + Y) := fun i j => by
  rw [Matrix.add_apply]
  exact add_mem (hX i j) (hY i j)

theorem ideal_condition_smul {X : transform_compatible D.n ℂ} {c : ℂ} (hc : c ∈ 𝔽) (hX : matrix_invariance_condition X) : matrix_invariance_condition (c • X) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mul_mem hc (hX i j)

theorem ideal_condition_one_2 : matrix_invariance_condition (1 : transform_compatible D.n ℂ) := fun i j => by
  rw [one_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem rational_complexification_algebraic (ω : transform_compatible D.n ℚ) : matrix_invariance_condition (polynomial_differentiation_condition_1.com_124 ω) := fun i j => by
  show ((ω i j : ℚ) : ℂ) ∈ 𝔽
  rw [← eq_ratCast (algebraMap ℚ ℂ)]
  exact (algebraicClosure ℚ ℂ).algebraMap_mem _

theorem exists_centroid_separating_ideals {I J : LieIdeal ℂ 𝕍} (hI : I ∈ lie_ideal_locus D) (blo_104 : J ∈ lie_ideal_locus D) (h : I ≠ J) :
    ∃ ω ∈ W.matrix_sequence_congruence D, ∃ c d, lie_ideal_scalar_condition I (polynomial_differentiation_condition_1.com_124 ω) c ∧ lie_ideal_scalar_condition J (polynomial_differentiation_condition_1.com_124 ω) d ∧ c ≠ d := by
  by_contra hcon
  push Not at hcon
  have key : ∀ X ∈ Submodule.span ℂ (polynomial_differentiation_condition_1.com_124 '' W.matrix_sequence_congruence D), ∃ c, lie_ideal_scalar_condition I X c ∧ lie_ideal_scalar_condition J X c := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ω, hω, rfl⟩ := hx
      obtain ⟨c, hc⟩ := exists_scalar_on_lie_ideal (complexification_commutes_with_ad hω) hI
      obtain ⟨d, hd⟩ := exists_scalar_on_lie_ideal (complexification_commutes_with_ad hω) blo_104
      exact ⟨c, hc, lie_ideal_scalar_congr hd (hcon ω hω c d hc hd).symm⟩
    | zero => exact ⟨0, ideal_scalar_zero I, ideal_scalar_zero J⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, h1, h2⟩ := hx
      obtain ⟨d, h3, h4⟩ := hy
      exact ⟨c + d, lie_ideal_scalar_add h1 h3, lie_ideal_scalar_add h2 h4⟩
    | smul a x _ hx =>
      obtain ⟨c, h1, h2⟩ := hx
      exact ⟨a * c, lie_ideal_scalar_smul a h1, lie_ideal_scalar_smul a h2⟩
  obtain ⟨c, h1, h2⟩ := key _ (ideal_matrix_mem_span hI)
  have e1 := ideal_scalar_unique hI h1 (projection_scalar_self I)
  have e2 := ideal_scalar_unique blo_104 h2 (projection_scalar_other hI blo_104 (Ne.symm h))
  exact one_ne_zero (e1.symm.trans e2)

theorem ideal_scalar_list_prod {K : LieIdeal ℂ 𝕍} (l : List (transform_compatible D.n ℂ)) (h : ∀ X ∈ l, ∃ c, lie_ideal_scalar_condition K X c) :
    ∃ c, lie_ideal_scalar_condition K l.prod c := by
  induction l with
  | nil => exact ⟨1, lie_ideal_scalar_one K⟩
  | cons X l ih =>
    obtain ⟨c, hc⟩ := h X (List.mem_cons_self ..)
    obtain ⟨d, hd⟩ := ih fun Y hY => h Y (List.mem_cons_of_mem _ hY)
    rw [List.prod_cons]
    exact ⟨c * d, lie_ideal_scalar_mul hc hd⟩

theorem ideal_identity_list_prod {K : LieIdeal ℂ 𝕍} (l : List (transform_compatible D.n ℂ)) (h : ∀ X ∈ l, lie_ideal_scalar_condition K X 1) : lie_ideal_scalar_condition K l.prod 1 := by
  induction l with
  | nil => exact lie_ideal_scalar_one K
  | cons X l ih =>
    rw [List.prod_cons]
    exact lie_ideal_scalar_congr (lie_ideal_scalar_mul (h X (List.mem_cons_self ..)) (ih fun Y hY => h Y (List.mem_cons_of_mem _ hY)))
      (mul_one 1)

theorem ideal_zero_list_prod {K : LieIdeal ℂ 𝕍} (l : List (transform_compatible D.n ℂ)) (h : ∀ X ∈ l, ∃ c, lie_ideal_scalar_condition K X c)
    (h0 : ∃ X ∈ l, lie_ideal_scalar_condition K X 0) : lie_ideal_scalar_condition K l.prod 0 := by
  induction l with
  | nil =>
    obtain ⟨X, hX, -⟩ := h0
    simp at hX
  | cons X l ih =>
    rw [List.prod_cons]
    obtain ⟨Y, hY, h_mem_1528⟩ := h0
    rcases List.mem_cons.1 hY with rfl | hY'
    · obtain ⟨d, hd⟩ := ideal_scalar_list_prod l fun Z int_109 => h Z (List.mem_cons_of_mem _ int_109)
      exact lie_ideal_scalar_congr (lie_ideal_scalar_mul h_mem_1528 hd) (zero_mul d)
    · obtain ⟨c, hc⟩ := h X (List.mem_cons_self ..)
      exact lie_ideal_scalar_congr (lie_ideal_scalar_mul hc (ih (fun Z int_109 => h Z (List.mem_cons_of_mem _ int_109)) ⟨Y, hY', h_mem_1528⟩)) (mul_zero c)

theorem algebraic_matrix_list_prod (l : List (transform_compatible D.n ℂ)) (h : ∀ X ∈ l, matrix_invariance_condition X) : matrix_invariance_condition l.prod := by
  induction l with
  | nil => exact ideal_condition_one_2
  | cons X l ih =>
    rw [List.prod_cons]
    exact algebraic_matrix_mul (h X (List.mem_cons_self ..)) (ih fun Y hY => h Y (List.mem_cons_of_mem _ hY))

theorem ideal_projection_entries_algebraic {I : LieIdeal ℂ 𝕍} (hI : I ∈ lie_ideal_locus D) : ∀ i j, IsAlgebraic ℚ (lie_ideal_matrix I i j) := by
  classical
  have ex : ∀ J : LieIdeal ℂ 𝕍, ∃ e : transform_compatible D.n ℂ, J ∈ lie_ideal_locus D → J ≠ I →
      lie_ideal_scalar_condition I e 1 ∧ lie_ideal_scalar_condition J e 0 ∧ (∀ K ∈ lie_ideal_locus D, ∃ c, lie_ideal_scalar_condition K e c) ∧ matrix_invariance_condition e := by
    intro J
    by_cases blo_104 : J ∈ lie_ideal_locus D ∧ J ≠ I
    · obtain ⟨ω, hω, c, d, hc, hd, hcd⟩ := exists_centroid_separating_ideals hI blo_104.1 (Ne.symm blo_104.2)
      have cd : c - d ≠ 0 := sub_ne_zero.2 hcd
      have mk : ∀ K, ∀ c', lie_ideal_scalar_condition K (polynomial_differentiation_condition_1.com_124 ω) c' →
          lie_ideal_scalar_condition K ((c - d)⁻¹ • (polynomial_differentiation_condition_1.com_124 ω + (-d) • 1)) ((c - d)⁻¹ * (c' + -d * 1)) :=
        fun K c' h' => lie_ideal_scalar_smul _ (lie_ideal_scalar_add h' (lie_ideal_scalar_smul (-d) (lie_ideal_scalar_one K)))
      refine ⟨(c - d)⁻¹ • (polynomial_differentiation_condition_1.com_124 ω + (-d) • 1), fun _ _ => ⟨?_, ?_, ?_, ?_⟩⟩
      · exact lie_ideal_scalar_congr (mk I c hc) (by rw [mul_one, ← sub_eq_add_neg, inv_mul_cancel₀ cd])
      · exact lie_ideal_scalar_congr (mk J d hd) (by rw [mul_one, add_neg_cancel, mul_zero])
      · intro K hK
        obtain ⟨c', hc'⟩ := exists_scalar_on_lie_ideal (complexification_commutes_with_ad hω) hK
        exact ⟨_, mk K c' hc'⟩
      · have ac : c ∈ 𝔽 := mem_algebraicClosure_iff.2 (ideal_scalar_algebraic hI hc)
        have add_lt_of_lt_1 : d ∈ 𝔽 := mem_algebraicClosure_iff.2 (ideal_scalar_algebraic blo_104.1 hd)
        exact ideal_condition_smul (inv_mem (sub_mem ac add_lt_of_lt_1)) (algebraic_matrix_add (rational_complexification_algebraic ω) (ideal_condition_smul (neg_mem add_lt_of_lt_1) ideal_condition_one_2))
    · exact ⟨1, fun h1 h2 => absurd ⟨h1, h2⟩ blo_104⟩
  choose e he using ex
  have pair_entry_mem_adjoin : ∀ X ∈ ((finite_lie_ideal_locus D).toFinset.erase I).toList.map e, ∃ J, J ∈ lie_ideal_locus D ∧ J ≠ I ∧ e J = X := by
    intro X hX
    obtain ⟨J, blo_104, rfl⟩ := List.mem_map.1 hX
    rw [Finset.mem_toList, Finset.mem_erase] at blo_104
    exact ⟨J, (finite_lie_ideal_locus D).mem_toFinset.1 blo_104.2, blo_104.1, rfl⟩
  have hP : lie_ideal_matrix I = (((finite_lie_ideal_locus D).toFinset.erase I).toList.map e).prod := by
    apply matrix_ext_on_ideal_spaces
    intro K hK x hx
    by_cases hKI : K = I
    · subst hKI
      rw [projection_scalar_self K x hx]
      refine ((ideal_identity_list_prod _ fun X hX => ?_) x hx).symm
      obtain ⟨J, blo_104, hJI, rfl⟩ := pair_entry_mem_adjoin X hX
      exact (he J blo_104 hJI).1
    · rw [projection_scalar_other hI hK hKI x hx]
      refine ((ideal_zero_list_prod _ (fun X hX => ?_) ⟨e K, ?_, (he K hK hKI).2.1⟩) x hx).symm
      · obtain ⟨J, blo_104, hJI, rfl⟩ := pair_entry_mem_adjoin X hX
        exact (he J blo_104 hJI).2.2.1 K hK
      · refine List.mem_map_of_mem ?_
        rw [Finset.mem_toList, Finset.mem_erase]
        exact ⟨hKI, (finite_lie_ideal_locus D).mem_toFinset.2 hK⟩
  have hF : matrix_invariance_condition (lie_ideal_matrix I) := by
    rw [hP]
    refine algebraic_matrix_list_prod _ fun X hX => ?_
    obtain ⟨J, blo_104, hJI, rfl⟩ := pair_entry_mem_adjoin X hX
    exact (he J blo_104 hJI).2.2.2
  exact fun i j => mem_algebraicClosure_iff.1 (hF i j)
end

theorem commutation_and_orthogonal_matrix_decomposition : valuation_condition_over_number_fields_1 := by
  intro D
  refine ⟨fun 𝔱 δ hc hδ hf ω hω => rational_matrix_commutes_with_centroid D 𝔱 δ hc hδ hf ω hω, (finite_lie_ideal_locus D).toFinset.image lie_ideal_matrix, ?_, ?_, ?_, ?_⟩
  · intro ε
    rw [Finset.mem_image]
    constructor
    · rintro ⟨I, hI, rfl⟩
      exact ideal_matrix_satisfies_equations ((finite_lie_ideal_locus D).mem_toFinset.1 hI)
    · intro h
      obtain ⟨I, hI, rfl⟩ := exists_ideal_projection_matrix h
      exact ⟨I, (finite_lie_ideal_locus D).mem_toFinset.2 hI, rfl⟩
  · rw [Finset.sum_image fun I _ J _ h => ideal_projection_matrix_injective h]
    exact sum_ideal_projection_matrices
  · apply le_antisymm
    · rw [Submodule.span_le]
      intro ε hε
      rw [Finset.coe_image] at hε
      obtain ⟨I, hI, rfl⟩ := hε
      exact ideal_matrix_mem_span ((finite_lie_ideal_locus D).mem_toFinset.1 hI)
    · rw [Submodule.span_le]
      rintro _ ⟨ω, hω, rfl⟩
      exact complexification_mem_projection_span hω
  · intro ε hε
    rw [Finset.mem_image] at hε
    obtain ⟨I, hI, rfl⟩ := hε
    refine ⟨ideal_projection_entries_algebraic ((finite_lie_ideal_locus D).mem_toFinset.1 hI), fun ε' hε' eva_108 => ?_⟩
    rw [Finset.mem_image] at hε'
    obtain ⟨J, blo_104, rfl⟩ := hε'
    exact distinct_ideal_matrices_mul_zero ((finite_lie_ideal_locus D).mem_toFinset.1 hI) ((finite_lie_ideal_locus D).mem_toFinset.1 blo_104) fun h => eva_108 (h ▸ rfl)

end finite_scale_index.integral_polynomial_hypothesis
