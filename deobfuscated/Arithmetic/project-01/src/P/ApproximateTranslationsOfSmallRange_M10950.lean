module
public import P.ExistsBoundAfterMatrixMap_M08993

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition.SquareZeroPolynomials

open Polynomial TrivSqZeroExt

variable {B R B' R' : Type} [CommRing B] [CommRing R] [CharP R 2] [CommRing B'] [CommRing R']
  [CharP R' 2]

noncomputable def log_jacobian_coordinate_derivation (R : Type) [CommRing R] [CharP R 2] :
    Derivation R (DualNumber R) (DualNumber R) :=
  Derivation.mk' ((Algebra.linearMap R (DualNumber R)).comp (sndHom R R)) fun a b => by
    ext
    · simp [algebraMap_eq_inl, add_comm, mul_comm]
    · have h : (2 : R) = 0 := CharTwo.two_eq_zero
      simp only [LinearMap.comp_apply, Algebra.linearMap_apply, sndHom_apply, algebraMap_eq_inl,
        snd_inl, smul_eq_mul, snd_add, DualNumber.snd_mul, fst_inl, mul_zero, zero_add]
      linear_combination (-(a.snd * b.snd)) * h

theorem dual_number_snd_formula (z : DualNumber R) : log_jacobian_coordinate_derivation R z = inl z.snd := rfl

noncomputable def dual_number_eval (π : B →+* R) : B[X] →+* DualNumber R :=
  eval₂RingHom ((algebraMap R (DualNumber R)).comp π) DualNumber.eps

theorem kaehler_derivative_eq_smul (v : B[X]) :
    KaehlerDifferential.D B B[X] v = derivative' v • KaehlerDifferential.D B B[X] X := by
  simpa using (KaehlerDifferential.D B B[X]).map_aeval v X

noncomputable def approximate_translations_of_small_range (π : B →+* R) : ApproximateRootTranslations 1 0 1 Unit B B[X] R (DualNumber R) where
  base := π
  red := dual_number_eval π
  residue_expansion_of_constant b := by simp [dual_number_eval]
  injective := inl_injective
  adjoin_range_red_eq_top := by
    refine top_unique fun z _ => ?_
    have hz : z = algebraMap R _ z.fst + z.snd • dual_number_eval π X := by
      ext <;> simp [dual_number_eval, algebraMap_eq_inl]
    rw [hz]
    exact add_mem (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self X)) _)
  lt := one_pos
  local_ideal_lift _ := ⊤
  exists_chart_for_parameter_fiber _ := ⊤
  overlap _ _ := ⊤
  pole _ := 1
  origin := ()
  homogeneous_coordinate_mem _ := trivial
  pole_origin := rfl
  reduction_mem_chart _ _ _ := trivial
  chart_le_overlap _ _ := le_rfl
  chart_le_overlap_1 _ _ := le_rfl
  exists_unit _ _ := ⟨1, trivial, isUnit_one, trivial⟩
  exists_mul_mem _ _ _ _ := ⟨1, trivial, trivial, 1, trivial, by simp⟩
  smooth _ := .of_equiv Subalgebra.topEquiv.symm
  coordinate_derivations_1 _ := derivative'
  field _ := log_jacobian_coordinate_derivation R
  action_red _ v := by
    induction v using Polynomial.induction_on with
    | C a => simp [dual_number_eval, dual_number_snd_formula, algebraMap_eq_inl]
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial m a h =>
      have hX : log_jacobian_coordinate_derivation R (dual_number_eval π X) = dual_number_eval π (derivative' X) := by
        simp [dual_number_eval, dual_number_snd_formula]
      rw [pow_succ, ← mul_assoc, map_mul, Derivation.leibniz, Derivation.leibniz, h, hX]
      simp
  field_mem_fiber _ _ _ _ := trivial
  coframe _ := KaehlerDifferential.D B B[X] X
  expand v := by simpa using kaehler_derivative_eq_smul v
  dual _ a := ⟨1, fun _ => 1, fun _ => X, fun _ => ⟨trivial, trivial⟩, fun b => by
    simp [Subsingleton.elim a b]⟩
  cech h _ := ⟨0, fun _ => trivial⟩

def dual_number_map {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') :
    DualNumber A →+* DualNumber A' where
  toFun z := inl (φ z.fst) + inr (φ z.snd)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

noncomputable def translation_morphism_of_commutative_square (π : B →+* R) (π' : B' →+* R') (ψ : B →+* B') (φ : R →+* R')
    (h : ∀ b, π' (ψ b) = φ (π b)) : (approximate_translations_of_small_range π).RootTranslationMorphism (approximate_translations_of_small_range π') where
  onBase := ψ
  ring_hom := mapRingHom ψ
  map_additive_coeffs := φ
  onFun := dual_number_map φ
  matrix := 1
  map_algebra_map b := by simp
  on_fun_algebra_map r := by ext <;> simp [algebraMap_eq_inl, dual_number_map]
  reduction_commutes v := by
    have : (dual_number_eval π').comp (mapRingHom ψ) = (dual_number_map φ).comp (dual_number_eval π) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;>
        ext <;> simp [dual_number_eval, dual_number_map, algebraMap_eq_inl, h]
    exact DFunLike.congr_fun this v
  map_mem_of_mem _ _ _ := trivial
  maps_to_parameter_fiber _ _ _ := trivial
  map_pole _ := map_one _
  field_on_fun b z := by
    obtain rfl : b = 0 := Subsingleton.elim b 0
    ext <;> simp [approximate_translations_of_small_range, dual_number_snd_formula, dual_number_map]

theorem mem_closure_union_monomials (v : B[X]) :
    v ∈ AddSubgroup.closure
      (⋃ d : ℤ, {w : B[X] | ∃ (m : ℕ) (b : B), d = m ∧ w = monomial m b}) := by
  induction v using Polynomial.induction_on' with
  | add a b ha hb => exact add_mem ha hb
  | monomial m b => exact AddSubgroup.subset_closure (Set.mem_iUnion.2 ⟨m, m, b, rfl, rfl⟩)

noncomputable def augmented_atlas_filtration (π : B →+* R) : (approximate_translations_of_small_range π).CompatibleDegreeFamilies where
  graded_pieces d := {_b | d = 0}
  degree d := {w | ∃ (m : ℕ) (b : B), d = m ∧ w = monomial m b}
  algebraMap_mem _ b hb := ⟨0, b, hb, rfl⟩
  closure_union_eq_top := top_unique fun _ _ => AddSubgroup.subset_closure (Set.mem_iUnion.2 ⟨0, rfl⟩)
  degree_closure_eq_top := top_unique fun v _ => mem_closure_union_monomials v
  local_member_condition _ v _ := by simpa [approximate_translations_of_small_range] using mem_closure_union_monomials v
  twist V _ ξ τ := ⟨eval₂RingHom (ξ.comp C) (τ * ξ X), by
    rintro _ _ ⟨m, b, rfl, rfl⟩
    rw [coe_eval₂RingHom, eval₂_monomial, ← C_mul_X_pow_eq_monomial]
    simp only [RingHom.comp_apply, map_mul, map_pow, zpow_natCast, Units.val_pow_eq_pow_val]
    ring⟩

noncomputable def binary_polynomial_map_1 (π : B →+* R) : (approximate_translations_of_small_range π).TranslationTestFamily Unit Bool where
  func _ := ⟨DualNumber.eps, fun _ => trivial⟩
  form l := (cond l (fstHom R R R).toLinearMap (sndHom R R)) ∘ₗ
    (LinearMap.proj 0) ∘ₗ (approximate_translations_of_small_range π).filtered_piece_le_homogeneous_image.subtype

theorem binary_polynomial_adjoint_spectral_condition (π : B →+* R) : (binary_polynomial_map_1 π).MatrixSplittingConditions := by
  refine ⟨fun l => ⟨fun _ => cond l 1 DualNumber.eps, fun _ _ _ => trivial⟩, fun η => ?_⟩
  ext a <;> simp [binary_polynomial_map_1, Subsingleton.elim a 0]

noncomputable def univariate_coordinate_grading (O : Type) [CommRing O] :
    ScaledCoordinateDerivations O (fun _ : Unit => (X : O[X])) 1 where
  part _ := derivative'
  part_eq_delta _ _ := by simp
  expand b := by simpa using kaehler_derivative_eq_smul b

end w_arith.AbelianHeights_1.valuation_level_condition.SquareZeroPolynomials
