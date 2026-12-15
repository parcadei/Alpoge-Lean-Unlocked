module
public import P.ProjectiveImageCriterion_M60333
public import P.ExistsMultipleOfEigenvalueMem_M82910

@[expose] public section

noncomputable section
namespace w_arith.V.AffineRatioCover.SubfieldPolynomial_1
open MvPolynomial Module AbcStatement_1

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

variable (K) in
def exists_nonzero_coeff_expansion : ℕ → K
  | 0 => 1
  | k + 1 => if h : k < finrank ℚ K then finBasis ℚ K ⟨k, h⟩ else 1

theorem expansion_coefficient_ne_zero (k : ℕ) : exists_nonzero_coeff_expansion K k ≠ 0 := by
  cases k with
  | zero => exact one_ne_zero
  | succ k =>
    simp only [exists_nonzero_coeff_expansion]
    split_ifs
    · exact (finBasis ℚ K).ne_zero _
    · exact one_ne_zero

variable (K n) in
def top : ℕ := finrank ℚ K * (n + 2) + (n + 1)

def homogeneous_gradient_estimate (n b : ℕ) : Fin (n + 2) := ⟨b % (n + 2), Nat.mod_lt _ (by omega)⟩

theorem mod_mul_add_fin (j : Fin (n + 2)) (k : ℕ) : homogeneous_gradient_estimate n (k * (n + 2) + j) = j :=
  Fin.ext (show (k * (n + 2) + (j : ℕ)) % (n + 2) = j by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt])

theorem div_mul_add_fin (j : Fin (n + 2)) (k : ℕ) : (k * (n + 2) + j) / (n + 2) = k := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt j.isLt, Nat.zero_add]

theorem block_index_lt_top_succ {k : ℕ} (hk : k ≤ finrank ℚ K) (j : Fin (n + 2)) : k * (n + 2) + j < top K n + 1 :=
  calc k * (n + 2) + j < k * (n + 2) + (n + 2) := Nat.add_lt_add_left j.isLt _
    _ ≤ finrank ℚ K * (n + 2) + (n + 2) := Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _
    _ = top K n + 1 := by unfold top; ring

section Field

variable (F : MvPolynomial (Fin (n + 2)) K) [(Ideal.span {F}).IsPrime]

def gen (b : ℕ) : polynomial_family F := polynomial_constant_hom F (exists_nonzero_coeff_expansion K (b / (n + 2))) * vanishing_of_homogeneous_saturation F (homogeneous_gradient_estimate n b)

theorem polynomial_constant_expansion_mul (j : Fin (n + 2)) (k : ℕ) : gen F (k * (n + 2) + j) = polynomial_constant_hom F (exists_nonzero_coeff_expansion K k) * vanishing_of_homogeneous_saturation F j := by
  rw [gen, div_mul_add_fin, mod_mul_add_fin]

def exists_bounded_conjugate_fields : Subfield (polynomial_family F) := Subfield.closure (Set.range fun b : Fin (top K n + 1) => gen F b)

instance : CharZero (exists_bounded_conjugate_fields F) := (exists_bounded_conjugate_fields F).subtype.charZero

theorem frame_generator_lift_property {k : ℕ} (hk : k ≤ finrank ℚ K) (j : Fin (n + 2)) : polynomial_constant_hom F (exists_nonzero_coeff_expansion K k) * vanishing_of_homogeneous_saturation F j ∈ exists_bounded_conjugate_fields F := by
  rw [← polynomial_constant_expansion_mul]
  exact Subfield.subset_closure ⟨⟨_, block_index_lt_top_succ hk j⟩, rfl⟩

theorem homogeneous_coordinate_mem_conjugate_field (i : Fin (n + 2)) : vanishing_of_homogeneous_saturation F i ∈ exists_bounded_conjugate_fields F := by
  simpa [exists_nonzero_coeff_expansion] using frame_generator_lift_property F (Nat.zero_le _) i

theorem constant_mem_coefficient_field (hc : ∀ i, exists_multiple_of_eigenvalue_mem F i ≠ 0) (c : K) : polynomial_constant_hom F c ∈ exists_bounded_conjugate_fields F := by
  have hb : ∀ k : Fin (finrank ℚ K), polynomial_constant_hom F (finBasis ℚ K k) ∈ exists_bounded_conjugate_fields F := fun k => by
    have h := frame_generator_lift_property F (Nat.succ_le_of_lt k.isLt) 0
    simpa [exists_nonzero_coeff_expansion, k.isLt, vanishing_of_homogeneous_saturation, div_self (hc 0)] using h
  rw [← (finBasis ℚ K).sum_repr c, map_sum]
  refine sum_mem fun k _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast]
  exact mul_mem (SubfieldClass.ratCast_mem _ _) (hb k)

def bounded_complexity_polynomial_locus (i : Fin (n + 2)) : exists_bounded_conjugate_fields F := ⟨vanishing_of_homogeneous_saturation F i, homogeneous_coordinate_mem_conjugate_field F i⟩

def coefficient_ring_hom (hc : ∀ i, exists_multiple_of_eigenvalue_mem F i ≠ 0) : K →+* exists_bounded_conjugate_fields F := (polynomial_constant_hom F).codRestrict (exists_bounded_conjugate_fields F) (constant_mem_coefficient_field F hc)

def exists_real_separating_element (b : Fin (top K n + 1)) : exists_bounded_conjugate_fields F := ⟨gen F b, Subfield.subset_closure ⟨b, rfl⟩⟩

variable (hc : ∀ i, exists_multiple_of_eigenvalue_mem F i ≠ 0)
include hc

theorem separating_element_eq_of_bounds (b : Fin (top K n + 1)) : exists_real_separating_element F b = coefficient_ring_hom F hc (exists_nonzero_coeff_expansion K (b / (n + 2))) * bounded_complexity_polynomial_locus F (homogeneous_gradient_estimate n b) := rfl

theorem coefficient_hom_expansion_mul {k : ℕ} (hk : k ≤ finrank ℚ K) (j : Fin (n + 2)) :
    exists_real_separating_element F ⟨k * (n + 2) + j, block_index_lt_top_succ hk j⟩ = coefficient_ring_hom F hc (exists_nonzero_coeff_expansion K k) * bounded_complexity_polynomial_locus F j :=
  Subtype.ext (polynomial_constant_expansion_mul F j k)

theorem integral_matrix_candidates_zero : bounded_complexity_polynomial_locus F 0 = 1 := Subtype.ext (div_self (hc 0))

theorem polynomial_locus_ne_zero (i : Fin (n + 2)) : bounded_complexity_polynomial_locus F i ≠ 0 := fun h =>
  div_ne_zero (hc i) (hc 0) (congrArg Subtype.val h)

theorem generator_zero_eq_one : exists_real_separating_element F 0 = 1 := by
  have h := coefficient_hom_expansion_mul F hc (Nat.zero_le (finrank ℚ K)) 0
  simp only [zero_mul, Fin.val_zero, add_zero, integral_matrix_candidates_zero F hc, mul_one] at h
  rw [show (0 : Fin (top K n + 1)) = ⟨0, _⟩ from rfl, h]
  simp [exists_nonzero_coeff_expansion]

theorem generator_ne_zero_3 (b : Fin (top K n + 1)) : exists_real_separating_element F b ≠ 0 := by
  rw [separating_element_eq_of_bounds F hc]
  exact mul_ne_zero ((map_ne_zero _).2 (expansion_coefficient_ne_zero _)) (polynomial_locus_ne_zero F hc _)

omit hc in
theorem closure_generators_eq_top : Subfield.closure (Set.range (exists_real_separating_element F)) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  have hy : (y : polynomial_family F) ∈ (Subfield.closure (Set.range (exists_real_separating_element F))).map (exists_bounded_conjugate_fields F).subtype := by
    rw [RingHom.map_field_closure, ← Set.range_comp]
    exact y.2
  obtain ⟨y', hy', h⟩ := Subfield.mem_map.1 hy
  rwa [show y' = y from Subtype.ext h] at hy'

theorem adjoin_generator_ratios (b : Fin (top K n + 1)) (c : K) :
    coefficient_ring_hom F hc c ∈ Algebra.adjoin ℚ (Set.range fun i => exists_real_separating_element F i / exists_real_separating_element F b) := by
  have hγ : exists_nonzero_coeff_expansion K (b / (n + 2)) ≠ 0 := expansion_coefficient_ne_zero _
  have hmem : ∀ k : Fin (finrank ℚ K), coefficient_ring_hom F hc (finBasis ℚ K k) / coefficient_ring_hom F hc (exists_nonzero_coeff_expansion K (b / (n + 2))) ∈
      Algebra.adjoin ℚ (Set.range fun i => exists_real_separating_element F i / exists_real_separating_element F b) := fun k => by
    refine Algebra.subset_adjoin ⟨⟨_, block_index_lt_top_succ (k := (k : ℕ) + 1) (Nat.succ_le_of_lt k.isLt) (homogeneous_gradient_estimate n b)⟩, ?_⟩
    simp only
    rw [coefficient_hom_expansion_mul F hc (Nat.succ_le_of_lt k.isLt), separating_element_eq_of_bounds F hc b, mul_div_mul_right _ _ (polynomial_locus_ne_zero F hc _)]
    simp [exists_nonzero_coeff_expansion, k.isLt]
  have key : coefficient_ring_hom F hc c = ∑ k, (finBasis ℚ K).repr (c * exists_nonzero_coeff_expansion K (b / (n + 2))) k •
      (coefficient_ring_hom F hc (finBasis ℚ K k) / coefficient_ring_hom F hc (exists_nonzero_coeff_expansion K (b / (n + 2)))) := by
    rw [show ∑ k, (finBasis ℚ K).repr (c * exists_nonzero_coeff_expansion K (b / (n + 2))) k •
        (coefficient_ring_hom F hc (finBasis ℚ K k) / coefficient_ring_hom F hc (exists_nonzero_coeff_expansion K (b / (n + 2)))) =
        coefficient_ring_hom F hc (∑ k, (finBasis ℚ K).repr (c * exists_nonzero_coeff_expansion K (b / (n + 2))) k • finBasis ℚ K k) /
          coefficient_ring_hom F hc (exists_nonzero_coeff_expansion K (b / (n + 2))) by
      rw [map_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by rw [map_rat_smul, smul_div_assoc],
      (finBasis ℚ K).sum_repr, map_mul, mul_div_assoc, div_self ((map_ne_zero _).2 hγ), mul_one]
  rw [key]
  exact Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ (hmem k) _

theorem eval_projective_coordinates (p : MvPolynomial (Fin (n + 2)) K) :
    ((eval₂ (coefficient_ring_hom F hc) (bounded_complexity_polynomial_locus F) p : exists_bounded_conjugate_fields F) : polynomial_family F) = eval₂ (polynomial_constant_hom F) (vanishing_of_homogeneous_saturation F) p := by
  rw [show ((eval₂ (coefficient_ring_hom F hc) (bounded_complexity_polynomial_locus F) p : exists_bounded_conjugate_fields F) : polynomial_family F) = (exists_bounded_conjugate_fields F).subtype (eval₂ (coefficient_ring_hom F hc) (bounded_complexity_polynomial_locus F) p) from rfl,
    eval₂_comp_left]
  congr 1

theorem eval_eq_zero_iff_dvd_1 {d : ℕ} {p : MvPolynomial (Fin (n + 2)) K} (hp : p.IsHomogeneous d) :
    eval₂ (coefficient_ring_hom F hc) (bounded_complexity_polynomial_locus F) p = 0 ↔ F ∣ p := by
  rw [← eval_eq_zero_iff_dvd_2 F (hc 0) hp, ← eval_projective_coordinates F hc, ZeroMemClass.coe_eq_zero]

theorem eval_intermediate_coordinates (hl : pderiv (Fin.last _) F ≠ 0) :
    Function.Injective (eval₂Hom (coefficient_ring_hom F hc) (bounded_complexity_polynomial_locus F ∘ mid)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h1 : eval₂ (coefficient_ring_hom F hc) (bounded_complexity_polynomial_locus F) (exists_homogeneous_substitution p) = 0 := by
    rw [eval_homogeneous_substitution_1 _ _ (integral_matrix_candidates_zero F hc)]
    exact hp
  have h2 := eq_zero_of_dvd_of_last_not_mem_vars hl (last_not_mem_substitution_vars p)
    ((eval_eq_zero_iff_dvd_1 F hc (homogeneous_substitution_is_homogeneous_1 p)).1 h1)
  rw [← aeval_homogeneous_substitution_1 p, h2, map_zero]

theorem last_coordinate_is_root {N : ℕ} (hF : F.IsHomogeneous N) :
    Polynomial.eval₂ (eval₂Hom (coefficient_ring_hom F hc) (bounded_complexity_polynomial_locus F ∘ mid)) (bounded_complexity_polynomial_locus F (Fin.last _)) (aeval (polynomial_coordinate_family K n) F) = 0 := by
  rw [eval_cons_snoc_substitution]
  have h1 : (eval₂Hom (coefficient_ring_hom F hc) (bounded_complexity_polynomial_locus F ∘ mid)).comp C = coefficient_ring_hom F hc := RingHom.ext fun c => by simp
  have h2 : (Fin.cons 1 (Fin.snoc (fun j => eval₂Hom (coefficient_ring_hom F hc) (bounded_complexity_polynomial_locus F ∘ mid) (X j)) (bounded_complexity_polynomial_locus F (Fin.last _))) :
      Fin (n + 2) → exists_bounded_conjugate_fields F) = bounded_complexity_polynomial_locus F := by
    conv_rhs => rw [← cons_snoc_reconstruct (bounded_complexity_polynomial_locus F)]
    simp [integral_matrix_candidates_zero F hc, mid]
  rw [h1, h2]
  exact (eval_eq_zero_iff_dvd_1 F hc hF).2 dvd_rfl

end Field

theorem adjoin_rat_eq_top_of_closure {E : Type} [Field E] {_ : Algebra ℚ E} {s : Set E}
    (h : Subfield.closure s = ⊤) : IntermediateField.adjoin ℚ s = ⊤ :=
  eq_top_iff.2 fun y _ => (Subfield.closure_le (t := (IntermediateField.adjoin ℚ s).toSubfield)).2
    (IntermediateField.subset_adjoin ℚ s) (h ▸ Subfield.mem_top y)

section arithmetic_dedekind_polynomial_condition

variable (F : MvPolynomial (Fin (n + 2)) K) [(Ideal.span {F}).IsPrime]

def intermediate_field_data : Type := exists_bounded_conjugate_fields F

instance : Field (intermediate_field_data F) := inferInstanceAs (Field (exists_bounded_conjugate_fields F))

instance : CharZero (intermediate_field_data F) := inferInstanceAs (CharZero (exists_bounded_conjugate_fields F))

def valuation_subring_coordinate_criterion (i : Fin (n + 2)) : intermediate_field_data F := bounded_complexity_polynomial_locus F i

def indexed_field_element (b : Fin (top K n + 1)) : intermediate_field_data F := exists_real_separating_element F b

def coefficient_field_hom (hc : ∀ i, exists_multiple_of_eigenvalue_mem F i ≠ 0) : K →+* intermediate_field_data F := coefficient_ring_hom F hc

theorem closure_indexed_field_eq_top : Subfield.closure (Set.range (indexed_field_element F)) = ⊤ := closure_generators_eq_top F

theorem sum_smul_derivation_apply_1 {ι : Type} [Fintype ι] (g : ι → intermediate_field_data F) (D : ι → Derivation ℚ (intermediate_field_data F) (intermediate_field_data F))
    (y : intermediate_field_data F) : (∑ j, g j • D j) y = ∑ j, g j * D j y := by
  rw [← Derivation.coeFnAddMonoidHom_apply (∑ j, g j • D j), map_sum, Finset.sum_apply]
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul]

variable (hc : ∀ i, exists_multiple_of_eigenvalue_mem F i ≠ 0)
include hc

theorem valuation_coordinate_zero : valuation_subring_coordinate_criterion F 0 = 1 := integral_matrix_candidates_zero F hc

theorem valuation_coordinate_expansion (b : Fin (top K n + 1)) : indexed_field_element F b = coefficient_field_hom F hc (exists_nonzero_coeff_expansion K (b / (n + 2))) * valuation_subring_coordinate_criterion F (homogeneous_gradient_estimate n b) := rfl

theorem derivation_coefficient_eq_zero (d : Derivation ℚ (intermediate_field_data F) (intermediate_field_data F)) (c : K) : d (coefficient_field_hom F hc c) = 0 := by
  have hy : IsIntegral ℚ (coefficient_field_hom F hc c) := (Algebra.IsIntegral.isIntegral c).map (coefficient_field_hom F hc).toRatAlgHom
  have hsep : (minpoly ℚ (coefficient_field_hom F hc c)).Separable := (minpoly.irreducible hy).separable
  have h0 := d.map_aeval (minpoly ℚ (coefficient_field_hom F hc c)) (coefficient_field_hom F hc c)
  rw [minpoly.aeval, map_zero] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ _))

theorem exists_coordinate_derivation_basis_1 {N : ℕ} (hF : F.IsHomogeneous N) (hF0 : F ≠ 0) (hl : pderiv (Fin.last _) F ≠ 0) :
    ∃ aev_100 : Basis (Fin n) (intermediate_field_data F) (Derivation ℚ (intermediate_field_data F) (intermediate_field_data F)),
      ∀ i j : Fin n, aev_100 j (valuation_subring_coordinate_criterion F (mid i)) = if i = j then 1 else 0 := by
  letI : Algebra K (intermediate_field_data F) := (coefficient_field_hom F hc).toAlgebra
  letI : Algebra (MvPolynomial (Fin n) K) (intermediate_field_data F) := (eval₂Hom (coefficient_field_hom F hc) (valuation_subring_coordinate_criterion F ∘ mid)).toAlgebra
  have is_unit_of_matrix_base_change : ∀ p, algebraMap (MvPolynomial (Fin n) K) (intermediate_field_data F) p = eval₂ (coefficient_field_hom F hc) (valuation_subring_coordinate_criterion F ∘ mid) p :=
    fun _ => rfl
  haveI : IsScalarTower K (MvPolynomial (Fin n) K) (intermediate_field_data F) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [is_unit_of_matrix_base_change, MvPolynomial.algebraMap_eq, eval₂_C]
    rfl
  haveI : IsScalarTower ℚ K (intermediate_field_data F) := IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ (intermediate_field_data F)), eq_ratCast (algebraMap ℚ K), RingHom.algebraMap_toAlgebra,
      map_ratCast]
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) K) (intermediate_field_data F)) := eval_intermediate_coordinates F hc hl
  haveI : FaithfulSMul (MvPolynomial (Fin n) K) (intermediate_field_data F) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  letI : Algebra (FractionRing (MvPolynomial (Fin n) K)) (intermediate_field_data F) := FractionRing.liftAlgebra _ _
  haveI : IsScalarTower (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (intermediate_field_data F) :=
    FractionRing.isScalarTower_liftAlgebra _ _
  haveI : CharZero (FractionRing (MvPolynomial (Fin n) K)) :=
    (algebraMap (FractionRing (MvPolynomial (Fin n) K)) (intermediate_field_data F)).charZero
  have hQ : ∀ p, algebraMap (FractionRing (MvPolynomial (Fin n) K)) (intermediate_field_data F)
      (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) p) = eval₂ (coefficient_field_hom F hc) (valuation_subring_coordinate_criterion F ∘ mid) p := fun p =>
    (IsScalarTower.algebraMap_apply _ (FractionRing (MvPolynomial (Fin n) K)) (intermediate_field_data F) p).symm
  have hι : ∀ c, IsIntegral (FractionRing (MvPolynomial (Fin n) K)) (coefficient_field_hom F hc c) := fun c => by
    rw [show coefficient_field_hom F hc c = algebraMap (FractionRing (MvPolynomial (Fin n) K)) (intermediate_field_data F)
      (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) (C c)) by rw [hQ, eval₂_C]]
    exact isIntegral_algebraMap
  have hz : ∀ i, IsIntegral (FractionRing (MvPolynomial (Fin n) K)) (valuation_subring_coordinate_criterion F i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [valuation_coordinate_zero F hc]
      exact isIntegral_one
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.succ_last]
        have halg : IsAlgebraic (MvPolynomial (Fin n) K) (valuation_subring_coordinate_criterion F (Fin.last _)) :=
          ⟨_, homogeneous_dehomogenization_ne_zero hF hF0, by rw [Polynomial.aeval_def]; exact last_coordinate_is_root F hc hF⟩
        exact (halg.extendScalars (IsFractionRing.injective _ _)).isIntegral
      · rw [Fin.succ_castSucc, show valuation_subring_coordinate_criterion F j.succ.castSucc = algebraMap (FractionRing (MvPolynomial (Fin n) K))
          (intermediate_field_data F) (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) (X j)) by rw [hQ, eval₂_X]; rfl]
        exact isIntegral_algebraMap
  haveI : Algebra.IsAlgebraic (FractionRing (MvPolynomial (Fin n) K)) (intermediate_field_data F) := ⟨fun y => by
    have hS : ∀ x ∈ Set.range (indexed_field_element F), IsIntegral (FractionRing (MvPolynomial (Fin n) K)) x := by
      rintro _ ⟨b, rfl⟩
      rw [valuation_coordinate_expansion F hc]
      exact (hι _).mul (hz _)
    have hy : y ∈ IntermediateField.adjoin (FractionRing (MvPolynomial (Fin n) K)) (Set.range (indexed_field_element F)) :=
      (Subfield.closure_le (t := (IntermediateField.adjoin (FractionRing (MvPolynomial (Fin n) K))
        (Set.range (indexed_field_element F))).toSubfield)).2 (IntermediateField.subset_adjoin _ _)
        (closure_indexed_field_eq_top F ▸ Subfield.mem_top y)
    exact ((IntermediateField.isAlgebraic_adjoin hS).isAlgebraic ⟨y, hy⟩).algHom (IntermediateField.val _)⟩
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  haveI : Algebra.FormallyEtale (FractionRing (MvPolynomial (Fin n) K)) (intermediate_field_data F) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) K) (intermediate_field_data F) :=
    Algebra.FormallyEtale.comp (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (intermediate_field_data F)
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale K (MvPolynomial (Fin n) K) (intermediate_field_data F)
  let b := hb.basis (KaehlerDifferential.mvPolynomialBasis K (Fin n))
  have h_loc_2699 : ∀ j, b j = KaehlerDifferential.D K (intermediate_field_data F) (valuation_subring_coordinate_criterion F (mid j)) := fun j => by
    rw [IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D, is_unit_of_matrix_base_change,
      eval₂_X]
    rfl
  let D : Fin n → Derivation ℚ (intermediate_field_data F) (intermediate_field_data F) := fun i =>
    Derivation.restrictScalars ℚ ((b.coord i).compDer (KaehlerDifferential.D K (intermediate_field_data F)))
  have hD : ∀ i j, D j (valuation_subring_coordinate_criterion F (mid i)) = if i = j then 1 else 0 := fun i j => by
    change b.coord j (KaehlerDifferential.D K (intermediate_field_data F) (valuation_subring_coordinate_criterion F (mid i))) = _
    rw [← h_loc_2699, b.coord_apply, b.repr_self, Finsupp.single_apply]
  have hli : LinearIndependent (intermediate_field_data F) D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun d : Derivation ℚ (intermediate_field_data F) (intermediate_field_data F) => d (valuation_subring_coordinate_criterion F (mid i))) hg
    simpa [sum_smul_derivation_apply_1, hD] using h
  have commuting_matrix_polynomial_relation : ⊤ ≤ Submodule.span (intermediate_field_data F) (Set.range D) := by
    intro d _
    have hd' : ∀ i, (d - ∑ j, d (valuation_subring_coordinate_criterion F (mid j)) • D j) (valuation_subring_coordinate_criterion F (mid i)) = 0 := fun i => by
      simp [sum_smul_derivation_apply_1, hD]
    let d' : Derivation ℚ (intermediate_field_data F) (intermediate_field_data F) := d - ∑ j, d (valuation_subring_coordinate_criterion F (mid j)) • D j
    let transform_generated_degree : Derivation K (intermediate_field_data F) (intermediate_field_data F) := Derivation.mk'
      { toFun := d'
        map_add' := fun a a' => map_add d' a a'
        map_smul' := fun c y => by
          change d' (algebraMap K (intermediate_field_data F) c * y) = algebraMap K (intermediate_field_data F) c * d' y
          rw [Derivation.leibniz, RingHom.algebraMap_toAlgebra, derivation_coefficient_eq_zero F hc, smul_zero, add_zero,
            smul_eq_mul] }
      (fun a a' => d'.leibniz a a')
    have hK : transform_generated_degree.liftKaehlerDifferential = 0 := b.ext fun j => by
      rw [h_loc_2699, Derivation.liftKaehlerDifferential_comp_D, LinearMap.zero_apply]
      exact hd' j
    have h0 : d - ∑ j, d (valuation_subring_coordinate_criterion F (mid j)) • D j = 0 := Derivation.ext fun y => by
      have h := LinearMap.congr_fun hK (KaehlerDifferential.D K (intermediate_field_data F) y)
      rw [Derivation.liftKaehlerDifferential_comp_D, LinearMap.zero_apply] at h
      exact h
    rw [sub_eq_zero.1 h0]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact ⟨Basis.mk hli commuting_matrix_polynomial_relation, fun i j => by rw [Basis.mk_apply]; exact hD i j⟩

def exi_114 (aev_100 : Basis (Fin n) (intermediate_field_data F) (Derivation ℚ (intermediate_field_data F) (intermediate_field_data F))) : Pair where
  K := intermediate_field_data F
  M := top K n
  x := indexed_field_element F
  x_zero := generator_zero_eq_one F hc
  x_ne := generator_ne_zero_3 F hc
  integral_comparison_eq := adjoin_rat_eq_top_of_closure (closure_indexed_field_eq_top F)
  n := n
  aev_100 := aev_100
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def lifted_constraint_subspace (aev_100 : Basis (Fin n) (intermediate_field_data F) (Derivation ℚ (intermediate_field_data F) (intermediate_field_data F)))
    (has_deriv_at_radial_eval : ∀ i j : Fin n, aev_100 j (valuation_subring_coordinate_criterion F (mid i)) = if i = j then 1 else 0) : ProjectiveImageCriterion (exi_114 F hc aev_100) F where
  ι := coefficient_field_hom F hc
  z := valuation_subring_coordinate_criterion F
  z_zero := valuation_coordinate_zero F hc
  e := fun b => homogeneous_gradient_estimate n b
  γ := fun b => exists_nonzero_coeff_expansion K (b / (n + 2))
  aeval_sum_eq_zero_iff_coeff := Fin.ext (by simp [homogeneous_gradient_estimate])
  coordinate_inl_eq_ratio := valuation_coordinate_expansion F hc
  exists_theta_mem_mul_with_smul_identity := fun i => ⟨⟨i, (by simpa using block_index_lt_top_succ (K := K) (n := n) (Nat.zero_le _) i : (i : ℕ) < top K n + 1)⟩,
    Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩
  algebra_map_mem_of_abs_le_one := fun b c => adjoin_generator_ratios F hc b c
  empty := fun _ => rfl
  tangent_finrank_eq_trdeg_of_adjoin_eq_top := fun _ _ hp => eval_eq_zero_iff_dvd_1 F hc hp
  dual := has_deriv_at_radial_eval

end arithmetic_dedekind_polynomial_condition

end w_arith.V.AffineRatioCover.SubfieldPolynomial_1

namespace w_arith.V.AffineRatioCover
open SubfieldPolynomial_1 MvPolynomial

theorem polynomial_coordinate_condition_holds_1 : polynomial_coordinate_condition_1 := by
  intro K _ _ n N F hN hF hP hl
  haveI : (Ideal.span {F}).IsPrime := (Ideal.span_singleton_prime hP.ne_zero).2 hP
  have hc : ∀ i, exists_multiple_of_eigenvalue_mem F i ≠ 0 := coordinate_ne_zero F hN hF hP.ne_zero
  obtain ⟨aev_100, has_deriv_at_radial_eval⟩ := exists_coordinate_derivation_basis_1 F hc hF hP.ne_zero hl
  refine ⟨exi_114 F hc aev_100, rfl, ?_⟩
  have hcast : ∀ h : n + 2 = n + 2, rename (Fin.cast h) F = F := fun h => by
    rw [show (Fin.cast h : Fin (n + 2) → Fin (n + 2)) = id from funext fun i => Fin.ext rfl, rename_id]
    rfl
  show Nonempty (ProjectiveImageCriterion (exi_114 F hc aev_100) (rename (Fin.cast (rfl : n + 2 = n + 2)) F))
  rw [hcast]
  exact ⟨lifted_constraint_subspace F hc aev_100 has_deriv_at_radial_eval⟩

end w_arith.V.AffineRatioCover
