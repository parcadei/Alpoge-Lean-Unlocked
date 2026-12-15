module

public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

noncomputable section

namespace w_arith.Deduction_1.RationalValues_1

open Polynomial
open scoped Differential

namespace is_packing_polynomial

abbrev polynomial_ideal_space : Type := FractionRing ℚ[X]

def dual_number_map : ℚ[X] →+* TrivSqZeroExt polynomial_ideal_space polynomial_ideal_space where
  toFun p := TrivSqZeroExt.inl (algebraMap ℚ[X] polynomial_ideal_space p) +
    TrivSqZeroExt.inr (algebraMap ℚ[X] polynomial_ideal_space (derivative p))
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' p q := TrivSqZeroExt.ext
    (by simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, add_zero, map_mul])
    (by simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      add_zero, zero_add, derivative_mul, map_add, map_mul, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ring)
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' p q := TrivSqZeroExt.ext
    (by simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, map_add,
      add_zero])
    (by simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      map_add, zero_add])

theorem polynomial_embedding_fst (p : ℚ[X]) : (dual_number_map p).fst = algebraMap ℚ[X] polynomial_ideal_space p := by
  change (TrivSqZeroExt.inl _ + TrivSqZeroExt.inr _ : TrivSqZeroExt polynomial_ideal_space polynomial_ideal_space).fst = _
  rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]

theorem snd_polynomial_map_eq_derivative (p : ℚ[X]) : (dual_number_map p).snd = algebraMap ℚ[X] polynomial_ideal_space (derivative p) := by
  change (TrivSqZeroExt.inl _ + TrivSqZeroExt.inr _ : TrivSqZeroExt polynomial_ideal_space polynomial_ideal_space).snd = _
  rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

theorem is_unit_map_non_zero_divisor (y : nonZeroDivisors ℚ[X]) : IsUnit (dual_number_map y) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, polynomial_embedding_fst]
  exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.2).isUnit

def polynomial_square_zero_map : polynomial_ideal_space →+* TrivSqZeroExt polynomial_ideal_space polynomial_ideal_space := IsLocalization.lift is_unit_map_non_zero_divisor

theorem ideal_map_algebra_map (p : ℚ[X]) : polynomial_square_zero_map (algebraMap ℚ[X] polynomial_ideal_space p) = dual_number_map p :=
  IsLocalization.lift_eq _ p

theorem fst_ideal_section (z : polynomial_ideal_space) : (polynomial_square_zero_map z).fst = z := by
  let fst : TrivSqZeroExt polynomial_ideal_space polynomial_ideal_space →+* polynomial_ideal_space :=
    { toFun := fun w => w.fst
      map_one' := rfl
      map_mul' := fun v w => TrivSqZeroExt.fst_mul v w
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h : fst.comp polynomial_square_zero_map = RingHom.id _ :=
    IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X]) (RingHom.ext fun p => by
      change (polynomial_square_zero_map (algebraMap ℚ[X] polynomial_ideal_space p)).fst = algebraMap ℚ[X] polynomial_ideal_space p
      rw [ideal_map_algebra_map, polynomial_embedding_fst])
  exact RingHom.congr_fun h z

@[instance_reducible]
def polynomial_ideal_differential : Differential polynomial_ideal_space :=
  letI : Algebra ℤ polynomial_ideal_space := Ring.toIntAlgebra polynomial_ideal_space
  { deriv :=
    { toFun := fun z => (polynomial_square_zero_map z).snd
      map_add' := fun a b => by simp
      map_smul' := fun n z => by
        simp [Algebra.smul_def, TrivSqZeroExt.snd_mul, fst_ideal_section]
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by
        change (polynomial_square_zero_map (a * b)).snd = a * (polynomial_square_zero_map b).snd + b * (polynomial_square_zero_map a).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, fst_ideal_section, fst_ideal_section, smul_eq_mul,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        ring } }

theorem derivation_map_polynomial (p : ℚ[X]) :
    polynomial_ideal_differential.deriv (algebraMap ℚ[X] polynomial_ideal_space p) = algebraMap ℚ[X] polynomial_ideal_space (derivative p) := by
  change (polynomial_square_zero_map (algebraMap ℚ[X] polynomial_ideal_space p)).snd = _
  rw [ideal_map_algebra_map, snd_polynomial_map_eq_derivative]

def distinguished_polynomial_ideal : polynomial_ideal_space := algebraMap ℚ[X] polynomial_ideal_space X

theorem deriv_coordinate_eq_one_1 : polynomial_ideal_differential.deriv distinguished_polynomial_ideal = 1 := by
  rw [distinguished_polynomial_ideal, derivation_map_polynomial, derivative_X, map_one]

theorem deriv_rational_eq_zero (q : ℚ) : polynomial_ideal_differential.deriv (algebraMap ℚ polynomial_ideal_space q) = 0 := by
  rw [RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ polynomial_ideal_space) ((algebraMap ℚ[X] polynomial_ideal_space).comp C)) q,
    RingHom.comp_apply, derivation_map_polynomial, derivative_C, map_zero]

def derivation_of_additive_leibniz {K : Type*} [CommRing K] [Algebra ℚ K] (D : Derivation ℤ K K)
    (hD : ∀ q : ℚ, D (algebraMap ℚ K q) = 0) : Derivation ℚ K K :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun q z => by simp [Algebra.smul_def, D.leibniz, hD] }
    fun a b => D.leibniz a b

theorem rational_derivation_apply {K : Type*} [CommRing K] [Algebra ℚ K] (D : Derivation ℤ K K)
    (hD : ∀ q : ℚ, D (algebraMap ℚ K q) = 0) (z : K) : derivation_of_additive_leibniz D hD z = D z := rfl

theorem coeff_derivative_inner (g : BinaryPolynomial_1) (n : ℕ) : (deriv_coordinate_ratio g).coeff n = derivative (g.coeff n) := by
  classical
  simp only [deriv_coordinate_ratio, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · simp [not_not.mp h]

theorem deriv_coordinate_ratio_add (g h : BinaryPolynomial_1) : deriv_coordinate_ratio (g + h) = deriv_coordinate_ratio g + deriv_coordinate_ratio h := by
  ext1 n; simp [coeff_derivative_inner]

theorem deriv_coordinate_ratio_sub (g h : BinaryPolynomial_1) : deriv_coordinate_ratio (g - h) = deriv_coordinate_ratio g - deriv_coordinate_ratio h := by
  ext1 n; simp [coeff_derivative_inner]

theorem deriv_coordinate_ratio_monomial (n : ℕ) (p : ℚ[X]) : deriv_coordinate_ratio (monomial n p) = monomial n (derivative p) := by
  ext1 m; simp only [coeff_derivative_inner, coeff_monomial]; split_ifs <;> simp

theorem deriv_coordinate_ratio_constant (a : ℚ) : deriv_coordinate_ratio (C (C a)) = 0 := by
  ext1 n; simp only [coeff_derivative_inner, coeff_C]; split_ifs <;> simp

theorem deriv_aeval_aeval {K : Type*} [CommRing K] [Algebra ℚ K] (D : Derivation ℚ K K)
    (x y : K) (g : BinaryPolynomial_1) :
    D (aevalAeval x y g) = aevalAeval x y (deriv_coordinate_ratio g) * D x + aevalAeval x y (derivative g) * D y := by
  have mono : ∀ (m : ℕ) (q : ℚ[X]), aevalAeval x y (monomial m q) = aeval x q * y ^ m := by
    intro m q; simp
  induction g using Polynomial.induction_on' with
  | add g h hg hh => simp only [map_add, deriv_coordinate_ratio_add, hg, hh]; ring
  | monomial n p =>
    rw [deriv_coordinate_ratio_monomial, derivative_monomial, mono, mono, mono, D.leibniz, D.leibniz_pow, D.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

def binary_polynomial_lift (g : BinaryPolynomial_1) : polynomial_ideal_space[X][X] := g.map (mapRingHom (algebraMap ℚ polynomial_ideal_space))

theorem map_binary_eq_aeval {K : Type*} [CommRing K] [Algebra ℚ K] (φ : polynomial_ideal_space[X][X] →+* K) (g : BinaryPolynomial_1) :
    φ (binary_polynomial_lift g) = aevalAeval (φ (C X)) (φ X) g := by
  set F := φ.comp (mapRingHom (mapRingHom (algebraMap ℚ polynomial_ideal_space)))
  set G := (aevalAeval (R := ℚ) (φ (C X)) (φ X)).toRingHom
  have h₀ : (F.comp C).comp C = (G.comp C).comp C := RingHom.ext_rat _ _
  have h₁ : F.comp C = G.comp C :=
    Polynomial.ringHom_ext (fun c => RingHom.congr_fun h₀ c) (by simp [F, G])
  have h₂ : F = G := Polynomial.ringHom_ext (fun p => RingHom.congr_fun h₁ p) (by simp [F, G])
  exact RingHom.congr_fun h₂ g

theorem independent_derivation_frame (f : BinaryPolynomial_1) :
    Ideal.span {binary_polynomial_lift (deriv_coordinate_ratio f), binary_polynomial_lift (derivative f), binary_polynomial_lift f - C (C distinguished_polynomial_ideal)} = ⊤ := by
  by_contra hI
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hI
  let : Field (polynomial_ideal_space[X][X] ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType polynomial_ideal_space (polynomial_ideal_space[X][X] ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ polynomial_ideal_space m)
      (Ideal.Quotient.mkₐ_surjective polynomial_ideal_space m)
  have : FiniteDimensional polynomial_ideal_space (polynomial_ideal_space[X][X] ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing polynomial_ideal_space _
  let : Differential polynomial_ideal_space := polynomial_ideal_differential
  let := Differential.differentialFiniteDimensional polynomial_ideal_space (polynomial_ideal_space[X][X] ⧸ m)
  have := Differential.differentialAlgebraFiniteDimensional (F := polynomial_ideal_space) (K := polynomial_ideal_space[X][X] ⧸ m)
  have hL : ∀ l : polynomial_ideal_space, (algebraMap polynomial_ideal_space (polynomial_ideal_space[X][X] ⧸ m) l)′ = algebraMap polynomial_ideal_space _ l′ :=
    fun l => DifferentialAlgebra.deriv_algebraMap l
  have hQ : ∀ q : ℚ, (algebraMap ℚ (polynomial_ideal_space[X][X] ⧸ m) q)′ = 0 := by
    intro q
    rw [show algebraMap ℚ (polynomial_ideal_space[X][X] ⧸ m) q = algebraMap polynomial_ideal_space _ (algebraMap ℚ polynomial_ideal_space q) from
      RingHom.congr_fun (RingHom.ext_rat _ ((algebraMap polynomial_ideal_space _).comp (algebraMap ℚ polynomial_ideal_space))) q,
      hL, deriv_rational_eq_zero, map_zero]
  have mem : ∀ g ∈ ({binary_polynomial_lift (deriv_coordinate_ratio f), binary_polynomial_lift (derivative f), binary_polynomial_lift f - C (C distinguished_polynomial_ideal)} : Set _),
      Ideal.Quotient.mk m g = 0 :=
    fun g hg => Ideal.Quotient.eq_zero_iff_mem.mpr (hIm (Ideal.subset_span hg))
  have h1 := mem _ (Set.mem_insert _ _)
  have h2 := mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have h3 := mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  rw [map_sub, sub_eq_zero] at h3
  have key := deriv_aeval_aeval (derivation_of_additive_leibniz _ hQ) (Ideal.Quotient.mk m (C X))
    (Ideal.Quotient.mk m X) f
  rw [← map_binary_eq_aeval, ← map_binary_eq_aeval, ← map_binary_eq_aeval, h1, h2, h3] at key
  have ht : Ideal.Quotient.mk m (C (C distinguished_polynomial_ideal)) = algebraMap polynomial_ideal_space _ distinguished_polynomial_ideal := rfl
  rw [ht, rational_derivation_apply] at key
  rw [hL, deriv_coordinate_eq_one_1, map_one] at key
  simp at key

def shadow_coordinates (g : BinaryPolynomial_1) : ℚ[X][X][X] := g.map (mapRingHom C)

section
attribute [local instance] Polynomial.algebra

theorem shadow_coordinate_ideal_relation (f : BinaryPolynomial_1) : ∃ w : ℚ[X], w ≠ 0 ∧
    C (C w) ∈ Ideal.span {shadow_coordinates (deriv_coordinate_ratio f), shadow_coordinates (derivative f), shadow_coordinates f - C (C X)} := by
  have : IsLocalization ((nonZeroDivisors ℚ[X]).map C) polynomial_ideal_space[X] := Polynomial.isLocalization _ _
  have : IsLocalization (((nonZeroDivisors ℚ[X]).map C).map C) polynomial_ideal_space[X][X] :=
    Polynomial.isLocalization _ _
  have is_unit_of_matrix_base_change : ∀ g, algebraMap ℚ[X][X][X] polynomial_ideal_space[X][X] (shadow_coordinates g) = binary_polynomial_lift g := by
    intro g
    rw [Polynomial.algebraMap_def, Polynomial.algebraMap_def, coe_mapRingHom, shadow_coordinates, binary_polynomial_lift,
      Polynomial.map_map, mapRingHom_comp, RingHom.ext_rat ((algebraMap ℚ[X] polynomial_ideal_space).comp C)]
  have hX : algebraMap ℚ[X][X][X] polynomial_ideal_space[X][X] (C (C X)) = C (C distinguished_polynomial_ideal) := by
    simp [Polynomial.algebraMap_def, distinguished_polynomial_ideal]
  have htop : Ideal.map (algebraMap ℚ[X][X][X] polynomial_ideal_space[X][X])
      (Ideal.span {shadow_coordinates (deriv_coordinate_ratio f), shadow_coordinates (derivative f), shadow_coordinates f - C (C X)}) = ⊤ := by
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, is_unit_of_matrix_base_change, is_unit_of_matrix_base_change,
      map_sub, is_unit_of_matrix_base_change, hX]
    exact independent_derivation_frame f
  have h1 : (1 : polynomial_ideal_space[X][X]) ∈ Ideal.map (algebraMap ℚ[X][X][X] polynomial_ideal_space[X][X])
      (Ideal.span {shadow_coordinates (deriv_coordinate_ratio f), shadow_coordinates (derivative f), shadow_coordinates f - C (C X)}) := by
    rw [htop]; exact Submodule.mem_top
  obtain ⟨⟨⟨j, hj⟩, ⟨s, hs⟩⟩, h⟩ := (IsLocalization.mem_map_algebraMap_iff
    (((nonZeroDivisors ℚ[X]).map C).map C) polynomial_ideal_space[X][X]).mp h1
  have inj : Function.Injective (algebraMap ℚ[X][X][X] polynomial_ideal_space[X][X]) := by
    rw [Polynomial.algebraMap_def, Polynomial.algebraMap_def, coe_mapRingHom]
    exact map_injective _ (by
      rw [coe_mapRingHom]; exact map_injective _ (IsFractionRing.injective ℚ[X] polynomial_ideal_space))
  rw [one_mul] at h
  obtain ⟨s', hs', rfl⟩ := Submonoid.mem_map.mp hs
  obtain ⟨w, hw, rfl⟩ := Submonoid.mem_map.mp hs'
  refine ⟨w, nonZeroDivisors.ne_zero hw, ?_⟩
  have hsj : C (C w) = j := inj h
  rw [hsj]
  exact hj

end

end is_packing_polynomial

open is_packing_polynomial in
theorem ideal_polynomial_criterion : is_packing_polynomial := by
  intro f
  obtain ⟨w, hw, hmem⟩ := shadow_coordinate_ideal_relation f
  refine (Polynomial.finite_setOfPred_isRoot hw).subset fun a ha => ?_
  by_contra scaled_root_bound
  apply ha
  obtain ⟨p, z, hz, hsum⟩ := Ideal.mem_span_insert.mp hmem
  obtain ⟨q, z', hz', rfl⟩ := Ideal.mem_span_insert.mp hz
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz'
  let σ : ℚ[X][X][X] →+* BinaryPolynomial_1 := mapRingHom (mapRingHom (evalRingHom a))
  have h0 : (evalRingHom a).comp C = RingHom.id ℚ := RingHom.ext_rat _ _
  have hσ : ∀ g : BinaryPolynomial_1, σ (shadow_coordinates g) = g := by
    intro g
    rw [shadow_coordinates, RingHom.coe_mk]
    simp [Polynomial.map_map, mapRingHom_comp, h0]
  have h_loc_23703 : σ (C (C X)) = C (C a) := by simp [σ]
  have h_loc_17423 : σ (C (C w)) = C (C (w.eval a)) := by simp [σ]
  have e := congrArg σ hsum
  rw [map_add, map_add, map_mul, map_mul, map_mul, map_sub, hσ, hσ, hσ, h_loc_23703, h_loc_17423] at e
  have eva_108 : w.eval a ≠ 0 := scaled_root_bound
  refine ⟨C (C (w.eval a)⁻¹) * σ p, C (C (w.eval a)⁻¹) * σ q, C (C (w.eval a)⁻¹) * σ r, ?_⟩
  rw [deriv_coordinate_ratio_sub, deriv_coordinate_ratio_constant, sub_zero, derivative_sub, derivative_C, sub_zero]
  calc _ = C (C (w.eval a)⁻¹) * (σ p * deriv_coordinate_ratio f + (σ q * derivative f + σ r * (f - C (C a)))) := by
          ring
    _ = 1 := by rw [← e, ← map_mul, ← map_mul, inv_mul_cancel₀ eva_108, map_one, map_one]

end w_arith.Deduction_1.RationalValues_1
