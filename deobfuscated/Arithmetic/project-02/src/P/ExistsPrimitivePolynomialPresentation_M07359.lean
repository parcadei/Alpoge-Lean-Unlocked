import P.ModelLiftingPrinciples_M31198

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance

open OppositeUnipotentFactorization

section Series

variable {R S : Type} [CommRing R] [CommRing S]

private def laurent_series_map_add_hom (f : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun x := x.map f
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := by
    ext n
    exact congrArg (fun z => HahnSeries.coeff z n) (HahnSeries.map_mul (f : R →ₙ+* S) (x := x) (y := y))
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private lemma laurent_map_apply (f : R →+* S) (x : R⸨X⸩) : laurent_series_map_add_hom f x = x.map f := rfl

private lemma laurent_embedding_smul (f : R →+* S) (c : R) (x : R⸨X⸩) : (c • x).map f = f c • x.map f := by
  ext n
  simp [HahnSeries.coeff_smul]

private lemma laurent_map_injective (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (fun x : R⸨X⸩ => x.map f) := by
  intro x y h
  ext n
  apply hf
  simpa using congrArg (fun z : S⸨X⸩ => z.coeff n) h

private lemma algebra_map_laurent_series (c : R) : algebraMap R R⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply']
  simp

private lemma laurent_map_algebra_map (f : R →+* S) (c : R) :
    (algebraMap R R⸨X⸩ c).map f = algebraMap S S⸨X⸩ (f c) := by
  rw [algebra_map_laurent_series, algebra_map_laurent_series, HahnSeries.map_C]

private lemma exists_finite_gap_basis_expansion (hS : BoundedPolynomialPresentation) {g : ℕ} (C : FixedPairDecomposition R g) (hC : C.theta_value_entry_nonvanishing) {y : R⸨X⸩}
    (hy : y ∈ C.ring) : ∃ N : ℕ, (∀ l ≥ N, y.coeff (-(l : ℤ)) = 0) ∧
      y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) • C.f l := by
  have hN : ∃ N : ℕ, ∀ l ≥ N, y.coeff (-(l : ℤ)) = 0 := by
    refine ⟨(-y.order).toNat + 1, fun l hl => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
    omega
  obtain ⟨N, hN⟩ := hN
  refine ⟨N, hN, ?_⟩
  conv_lhs => rw [((hS.core_identity_2 R g C hC).1 y).1 hy]
  apply finsum_eq_sum_of_support_subset
  intro l hl
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hl (by show y.coeff _ • C.f l = 0; rw [hN l (not_lt.mp h), zero_smul])

end Series

variable {L : Type} [Field L] {O : ValuationSubring L} {g : ℕ}

private lemma exists_primitive_polynomial_presentation (hS : BoundedPolynomialPresentation) (D : FixedPairDecomposition O g) (hD : D.theta_value_entry_nonvanishing) {y : L⸨X⸩}
    (hy : y ∈ (D.map O.subtype).ring) (hy0 : y ≠ 0) :
    ∃ (a : L) (y₀ : O⸨X⸩), y₀ ∈ D.ring ∧ y₀.map (residue O) ≠ 0 ∧ y = a • y₀.map O.subtype ∧
      ∃ n, y.coeff n = a := by
  have hV := ((hS.core_identity_2 O g D hD).2.2.2.2.2.1 L O.subtype).1
  obtain ⟨N, hN, hsum⟩ := exists_finite_gap_basis_expansion hS (D.map O.subtype) hV hy
  have eva_108 : (Finset.range N).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at hsum
    exact hy0 hsum
  obtain ⟨l₀, -, hmax⟩ :=
    Finset.exists_max_image (Finset.range N) (fun l => O.valuation (y.coeff (-(l : ℤ)))) eva_108
  have hle : ∀ l : ℕ, O.valuation (y.coeff (-(l : ℤ))) ≤ O.valuation (y.coeff (-(l₀ : ℤ))) := by
    intro l
    by_cases hl : l ∈ Finset.range N
    · exact hmax l hl
    · rw [hN l (by simpa using hl), map_zero]
      exact zero_le
  have ha0 : y.coeff (-(l₀ : ℤ)) ≠ 0 := by
    intro ha
    apply hy0
    rw [hsum]
    refine Finset.sum_eq_zero fun l _ => ?_
    have h := hle l
    rw [ha, map_zero, le_zero_iff, Valuation.zero_iff] at h
    rw [h, zero_smul]
  have hb : ∀ l : ℕ, y.coeff (-(l : ℤ)) / y.coeff (-(l₀ : ℤ)) ∈ O := by
    intro l
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hle l) zero_le
  set a := y.coeff (-(l₀ : ℤ)) with ha
  set Y : O⸨X⸩ := ∑ l ∈ Finset.range N, (⟨y.coeff (-(l : ℤ)) / a, hb l⟩ : O) • D.f l with hY
  have h_loc_22978 : Y.map O.subtype = a⁻¹ • y := by
    rw [← laurent_map_apply, hY, map_sum]
    conv_rhs => arg 2; rw [hsum]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [laurent_map_apply, laurent_embedding_smul, smul_smul]
    show ((y.coeff (-(l : ℤ)) / a) • (D.f l).map O.subtype) = _
    rw [div_eq_inv_mul]
    rfl
  refine ⟨a, Y, ?_, ?_, ?_, ⟨_, rfl⟩⟩
  · refine Subalgebra.sum_mem _ fun l _ => ?_
    have hf : D.f l ∈ D.ring := Algebra.subset_adjoin (Set.mem_range_self l)
    rw [← HahnSeries.C_mul_eq_smul]
    convert D.ring.mul_mem (D.ring.algebraMap_mem (⟨y.coeff (-(l : ℤ)) / a, hb l⟩ : O)) hf using 2
    simp [HahnSeries.algebraMap_apply']
  · intro h0
    have h1 := congrArg (fun z : L⸨X⸩ => z.coeff (-(l₀ : ℤ))) h_loc_22978
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_smul, smul_eq_mul] at h1
    rw [← ha, inv_mul_cancel₀ ha0] at h1
    have h3 : Y.coeff (-(l₀ : ℤ)) = 1 := Subtype.ext h1
    have h2 := congrArg (fun z : (ResidueField O)⸨X⸩ => z.coeff (-(l₀ : ℤ))) h0
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_zero, h3, map_one] at h2
    exact one_ne_zero h2
  · rw [h_loc_22978, smul_smul, mul_inv_cancel₀ ha0, one_smul]

private lemma mem_mapped_gap_ring (hS : BoundedPolynomialPresentation) (D : FixedPairDecomposition O g) (hD : D.theta_value_entry_nonvanishing) :
    ∀ y ∈ D.ring, y.map O.subtype ∈ (D.map O.subtype).ring :=
  ((hS.core_identity_2 O g D hD).2.2.2.2.2.1 L O.subtype).2.2.2.1


section Valuation

variable (D : FixedPairDecomposition O g) (K : Type) [Field K] [Algebra (D.map O.subtype).ring K]
  (is_unit_of_matrix_base_change : ∀ y ∈ D.ring, y.map O.subtype ∈ (D.map O.subtype).ring)

private def right_tensor_fraction_embedding : D.ring →+* K :=
  (algebraMap (D.map O.subtype).ring K).comp
    (((laurent_series_map_add_hom O.subtype).comp (D.ring.val : D.ring →+* O⸨X⸩)).codRestrict (D.map O.subtype).ring
      fun y => is_unit_of_matrix_base_change y.1 y.2)

private def reduce : D.ring →+* (ResidueField O)⸨X⸩ :=
  (laurent_series_map_add_hom (residue O)).comp (D.ring.val : D.ring →+* O⸨X⸩)

private def residue_ring_hom : L →+* K :=
  (algebraMap (D.map O.subtype).ring K).comp (algebraMap L (D.map O.subtype).ring)

private lemma root_extension_valuation_comparison (c : O) :
    reduce D (algebraMap O D.ring c) = HahnSeries.C (residue O c) := by
  show (algebraMap O O⸨X⸩ c).map (residue O) = _
  rw [algebra_map_laurent_series, HahnSeries.map_C]

private lemma algebra_map_eq_mul_tensor_embedding (t : (D.map O.subtype).ring) (a : L) (y₀ : D.ring)
    (h : t.1 = a • y₀.1.map O.subtype) :
    algebraMap (D.map O.subtype).ring K t = residue_ring_hom D K a * right_tensor_fraction_embedding D K is_unit_of_matrix_base_change y₀ := by
  have ht : t = algebraMap L (D.map O.subtype).ring a * ⟨y₀.1.map O.subtype, is_unit_of_matrix_base_change _ y₀.2⟩ := by
    apply Subtype.ext
    rw [h, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, algebra_map_laurent_series, HahnSeries.C_mul_eq_smul]
  rw [ht, map_mul]
  rfl

private lemma tensor_embedding_algebra_map (c : O) :
    right_tensor_fraction_embedding D K is_unit_of_matrix_base_change (algebraMap O D.ring c) = residue_ring_hom D K (c : L) := by
  show algebraMap _ K (⟨(algebraMap O O⸨X⸩ c).map O.subtype, is_unit_of_matrix_base_change _ (algebraMap O D.ring c).2⟩ :
      (D.map O.subtype).ring) =
    algebraMap _ K (algebraMap L (D.map O.subtype).ring (c : L))
  congr 1
  apply Subtype.ext
  rw [Subalgebra.coe_algebraMap]
  exact laurent_map_algebra_map O.subtype c

variable [IsFractionRing (D.map O.subtype).ring K]

private lemma right_tensor_fraction_embedding_injective : Function.Injective (right_tensor_fraction_embedding D K is_unit_of_matrix_base_change) := by
  intro x y h
  have h1 := IsFractionRing.injective (D.map O.subtype).ring K h
  have h2 : x.1.map O.subtype = y.1.map O.subtype := congrArg Subtype.val h1
  exact Subtype.ext (laurent_map_injective O.subtype (fun a b hab => Subtype.ext hab) h2)

private lemma reduce_div_eq {x : K} {u s u' s' : D.ring} (hs : reduce D s ≠ 0)
    (hs' : reduce D s' ≠ 0) (h : x * right_tensor_fraction_embedding D K is_unit_of_matrix_base_change s = right_tensor_fraction_embedding D K is_unit_of_matrix_base_change u)
    (h' : x * right_tensor_fraction_embedding D K is_unit_of_matrix_base_change s' = right_tensor_fraction_embedding D K is_unit_of_matrix_base_change u') :
    reduce D u / reduce D s = reduce D u' / reduce D s' := by
  have key : right_tensor_fraction_embedding D K is_unit_of_matrix_base_change (u * s') = right_tensor_fraction_embedding D K is_unit_of_matrix_base_change (u' * s) := by
    rw [map_mul, map_mul, ← h, ← h']
    ring
  have := congrArg (reduce D) (right_tensor_fraction_embedding_injective D K is_unit_of_matrix_base_change key)
  rw [map_mul, map_mul] at this
  rw [div_eq_div_iff hs hs']
  exact this

private def normalized_basis_valuation_subring (hS : BoundedPolynomialPresentation) (hD : D.theta_value_entry_nonvanishing) : ValuationSubring K where
  carrier := {x | ∃ u s : D.ring, reduce D s ≠ 0 ∧ x * right_tensor_fraction_embedding D K is_unit_of_matrix_base_change s = right_tensor_fraction_embedding D K is_unit_of_matrix_base_change u}
  mul_mem' := by
    rintro x y ⟨u, s, hs, h⟩ ⟨u', s', hs', h'⟩
    refine ⟨u * u', s * s', by rw [map_mul]; exact mul_ne_zero hs hs', ?_⟩
    rw [map_mul, map_mul, ← h, ← h']
    ring
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by rw [one_mul]⟩
  add_mem' := by
    rintro x y ⟨u, s, hs, h⟩ ⟨u', s', hs', h'⟩
    refine ⟨u * s' + u' * s, s * s', by rw [map_mul]; exact mul_ne_zero hs hs', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']
    ring
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [zero_mul, map_zero]⟩
  neg_mem' := by
    rintro x ⟨u, s, hs, h⟩
    exact ⟨-u, s, hs, by rw [map_neg, ← h, neg_mul]⟩
  mem_or_inv_mem' := by
    intro x
    obtain ⟨⟨y, z, hz⟩, hxz⟩ := IsLocalization.surj (nonZeroDivisors (D.map O.subtype).ring) x
    simp only at hxz
    have h_loc_8439 : (z : L⸨X⸩) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hz (Subtype.ext h0)
    have int_109 : algebraMap _ K z ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hz
    by_cases hy0 : (y : L⸨X⸩) = 0
    · left
      have hx : x = 0 := by
        have : y = 0 := Subtype.ext hy0
        rw [this, map_zero] at hxz
        exact (mul_eq_zero.1 hxz).resolve_right int_109
      rw [hx]
      exact ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [zero_mul, map_zero]⟩
    obtain ⟨a, y₀, hy₀, h_loc_23522, hya, -⟩ := exists_primitive_polynomial_presentation hS D hD y.2 hy0
    obtain ⟨b, z₀, hz₀, h_ne_zero_640, hzb, -⟩ := exists_primitive_polynomial_presentation hS D hD z.2 h_loc_8439
    rw [algebra_map_eq_mul_tensor_embedding D K is_unit_of_matrix_base_change y a ⟨y₀, hy₀⟩ hya,
      algebra_map_eq_mul_tensor_embedding D K is_unit_of_matrix_base_change z b ⟨z₀, hz₀⟩ hzb] at hxz
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hy0 (by rw [hya, zero_smul])
    have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
      rintro rfl
      exact h_loc_8439 (by rw [hzb, zero_smul])
    rcases O.mem_or_inv_mem (a / b) with hc | hc
    · left
      refine ⟨algebraMap O D.ring ⟨a / b, hc⟩ * ⟨y₀, hy₀⟩, ⟨z₀, hz₀⟩, h_ne_zero_640, ?_⟩
      rw [map_mul, tensor_embedding_algebra_map]
      apply mul_left_cancel₀ ((map_ne_zero (residue_ring_hom D K)).2 analytic_polynomial_condition_of_special_linear)
      have e : b * (a / b) = a := by field_simp
      calc residue_ring_hom D K b * (x * right_tensor_fraction_embedding D K is_unit_of_matrix_base_change ⟨z₀, hz₀⟩)
          = x * (residue_ring_hom D K b * right_tensor_fraction_embedding D K is_unit_of_matrix_base_change ⟨z₀, hz₀⟩) := by ring
        _ = residue_ring_hom D K a * right_tensor_fraction_embedding D K is_unit_of_matrix_base_change ⟨y₀, hy₀⟩ := hxz
        _ = residue_ring_hom D K b * (residue_ring_hom D K (a / b) * right_tensor_fraction_embedding D K is_unit_of_matrix_base_change ⟨y₀, hy₀⟩) := by
          rw [← mul_assoc, ← map_mul, e]
    · right
      have blo_104 : right_tensor_fraction_embedding D K is_unit_of_matrix_base_change ⟨y₀, hy₀⟩ ≠ 0 := by
        intro h0
        rw [← map_zero (right_tensor_fraction_embedding D K is_unit_of_matrix_base_change)] at h0
        have := right_tensor_fraction_embedding_injective D K is_unit_of_matrix_base_change h0
        exact h_loc_23522 (by rw [← map_zero (reduce D), ← this]; rfl)
      have hx : x ≠ 0 := by
        rintro rfl
        rw [zero_mul] at hxz
        exact mul_ne_zero ((map_ne_zero (residue_ring_hom D K)).2 ha0) blo_104 hxz.symm
      refine ⟨algebraMap O D.ring ⟨(a / b)⁻¹, hc⟩ * ⟨z₀, hz₀⟩, ⟨y₀, hy₀⟩, h_loc_23522, ?_⟩
      rw [map_mul, tensor_embedding_algebra_map]
      apply mul_left_cancel₀ ((map_ne_zero (residue_ring_hom D K)).2 ha0)
      have e : a * (a / b)⁻¹ = b := by field_simp
      calc residue_ring_hom D K a * (x⁻¹ * right_tensor_fraction_embedding D K is_unit_of_matrix_base_change ⟨y₀, hy₀⟩)
          = x⁻¹ * (residue_ring_hom D K a * right_tensor_fraction_embedding D K is_unit_of_matrix_base_change ⟨y₀, hy₀⟩) := by ring
        _ = x⁻¹ * (x * (residue_ring_hom D K b * right_tensor_fraction_embedding D K is_unit_of_matrix_base_change ⟨z₀, hz₀⟩)) := by rw [hxz]
        _ = residue_ring_hom D K b * right_tensor_fraction_embedding D K is_unit_of_matrix_base_change ⟨z₀, hz₀⟩ := by
          rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
        _ = residue_ring_hom D K a * (residue_ring_hom D K ((a / b)⁻¹) * right_tensor_fraction_embedding D K is_unit_of_matrix_base_change ⟨z₀, hz₀⟩) := by
          rw [← mul_assoc, ← map_mul, e]

variable (hS : BoundedPolynomialPresentation) (hD : D.theta_value_entry_nonvanishing)

private lemma mem_iff_tensor_fraction_eq {x : K} : x ∈ normalized_basis_valuation_subring D K is_unit_of_matrix_base_change hS hD ↔
    ∃ u s : D.ring, reduce D s ≠ 0 ∧ x * right_tensor_fraction_embedding D K is_unit_of_matrix_base_change s = right_tensor_fraction_embedding D K is_unit_of_matrix_base_change u := Iff.rfl

private def valuation_residue_expansion (x : normalized_basis_valuation_subring D K is_unit_of_matrix_base_change hS hD) : (ResidueField O)⸨X⸩ :=
  reduce D (Classical.choose ((mem_iff_tensor_fraction_eq D K is_unit_of_matrix_base_change hS hD).1 x.2)) /
    reduce D (Classical.choose (Classical.choose_spec ((mem_iff_tensor_fraction_eq D K is_unit_of_matrix_base_change hS hD).1 x.2)))

private lemma reduction_eq_quotient (x : normalized_basis_valuation_subring D K is_unit_of_matrix_base_change hS hD) {u s : D.ring} (hs : reduce D s ≠ 0)
    (h : (x : K) * right_tensor_fraction_embedding D K is_unit_of_matrix_base_change s = right_tensor_fraction_embedding D K is_unit_of_matrix_base_change u) :
    valuation_residue_expansion D K is_unit_of_matrix_base_change hS hD x = reduce D u / reduce D s := by
  obtain ⟨hs₀, h₀⟩ := Classical.choose_spec (Classical.choose_spec ((mem_iff_tensor_fraction_eq D K is_unit_of_matrix_base_change hS hD).1 x.2))
  exact reduce_div_eq D K is_unit_of_matrix_base_change hs₀ hs h₀ h

private def valuation_residue_expansion_hom : normalized_basis_valuation_subring D K is_unit_of_matrix_base_change hS hD →+* (ResidueField O)⸨X⸩ where
  toFun := valuation_residue_expansion D K is_unit_of_matrix_base_change hS hD
  map_one' := by
    have h1 : reduce D 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
    rw [reduction_eq_quotient D K is_unit_of_matrix_base_change hS hD 1 h1 (by rw [map_one, mul_one]; rfl), div_self h1]
  map_mul' x y := by
    obtain ⟨u, s, hs, h⟩ := (mem_iff_tensor_fraction_eq D K is_unit_of_matrix_base_change hS hD).1 x.2
    obtain ⟨u', s', hs', h'⟩ := (mem_iff_tensor_fraction_eq D K is_unit_of_matrix_base_change hS hD).1 y.2
    have hss : reduce D (s * s') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hs hs'
    rw [reduction_eq_quotient D K is_unit_of_matrix_base_change hS hD (x * y) hss (u := u * u') (by
        show (x : K) * y * _ = _
        rw [map_mul, map_mul, ← h, ← h']
        ring),
      reduction_eq_quotient D K is_unit_of_matrix_base_change hS hD x hs h, reduction_eq_quotient D K is_unit_of_matrix_base_change hS hD y hs' h', map_mul, map_mul,
      div_mul_div_comm]
  map_zero' := by
    have h1 : reduce D 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
    rw [reduction_eq_quotient D K is_unit_of_matrix_base_change hS hD 0 h1 (u := 0) (by
        show (0 : K) * _ = _
        rw [zero_mul, map_zero]), map_zero, zero_div]
  map_add' x y := by
    obtain ⟨u, s, hs, h⟩ := (mem_iff_tensor_fraction_eq D K is_unit_of_matrix_base_change hS hD).1 x.2
    obtain ⟨u', s', hs', h'⟩ := (mem_iff_tensor_fraction_eq D K is_unit_of_matrix_base_change hS hD).1 y.2
    have hss : reduce D (s * s') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hs hs'
    rw [reduction_eq_quotient D K is_unit_of_matrix_base_change hS hD (x + y) hss (u := u * s' + u' * s) (by
        show ((x : K) + y) * _ = _
        rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']
        ring),
      reduction_eq_quotient D K is_unit_of_matrix_base_change hS hD x hs h, reduction_eq_quotient D K is_unit_of_matrix_base_change hS hD y hs' h',
      div_add_div _ _ hs hs', map_add, map_mul, map_mul, map_mul]
    ring

private lemma valuation_residue_expansion_eq_div (x : normalized_basis_valuation_subring D K is_unit_of_matrix_base_change hS hD) {u s : D.ring} (hs : reduce D s ≠ 0)
    (h : (x : K) * right_tensor_fraction_embedding D K is_unit_of_matrix_base_change s = right_tensor_fraction_embedding D K is_unit_of_matrix_base_change u) :
    valuation_residue_expansion_hom D K is_unit_of_matrix_base_change hS hD x = reduce D u / reduce D s :=
  reduction_eq_quotient D K is_unit_of_matrix_base_change hS hD x hs h

end Valuation

theorem core_valuation_condition_3 : core_residue_condition := by
  intro hC L K _ _ O g D _ _ hD
  have hS := hC.specializes_to_endomorphism_polynomial
  have is_unit_of_matrix_base_change := mem_mapped_gap_ring hS D hD
  have hr1 : reduce D 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
  refine ⟨normalized_basis_valuation_subring D K is_unit_of_matrix_base_change hS hD, valuation_residue_expansion_hom D K is_unit_of_matrix_base_change hS hD, ?_, fun y => ⟨?_, ?_, ?_⟩⟩
  · intro h
    rw [← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    obtain ⟨u, s, hs, hus⟩ := h.2
    rw [valuation_residue_expansion_eq_div D K is_unit_of_matrix_base_change hS hD h hs hus, div_eq_zero_iff, or_iff_left hs]
    constructor
    · intro hu hunit
      obtain ⟨h', hh'⟩ := hunit.exists_right_inv
      obtain ⟨u', s', hs', hlo_161⟩ := h'.2
      have e1 : (h : K) * (h' : K) = 1 := congrArg Subtype.val hh'
      have key : right_tensor_fraction_embedding D K is_unit_of_matrix_base_change (u * u') = right_tensor_fraction_embedding D K is_unit_of_matrix_base_change (s * s') := by
        rw [map_mul, map_mul, ← hus, ← hlo_161]
        calc (h : K) * right_tensor_fraction_embedding D K is_unit_of_matrix_base_change s * ((h' : K) * right_tensor_fraction_embedding D K is_unit_of_matrix_base_change s')
            = ((h : K) * (h' : K)) * (right_tensor_fraction_embedding D K is_unit_of_matrix_base_change s * right_tensor_fraction_embedding D K is_unit_of_matrix_base_change s') := by ring
          _ = _ := by rw [e1, one_mul]
      have := congrArg (reduce D) (right_tensor_fraction_embedding_injective D K is_unit_of_matrix_base_change key)
      rw [map_mul, map_mul, hu, zero_mul] at this
      exact mul_ne_zero hs hs' this.symm
    · intro hnot
      by_contra hu
      apply hnot
      have hx : (h : K) ≠ 0 := by
        intro h0
        rw [h0, zero_mul, ← map_zero (right_tensor_fraction_embedding D K is_unit_of_matrix_base_change)] at hus
        exact hu (by rw [right_tensor_fraction_embedding_injective D K is_unit_of_matrix_base_change hus.symm, map_zero])
      have hmem : (h : K)⁻¹ ∈ normalized_basis_valuation_subring D K is_unit_of_matrix_base_change hS hD :=
        ⟨s, u, hu, by rw [← hus, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]⟩
      exact isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext (mul_inv_cancel₀ hx)⟩
  · constructor
    · rintro ⟨u, s, hs, hus⟩
      by_cases hy0 : y.1 = 0
      · intro n
        rw [hy0, HahnSeries.coeff_zero]
        exact zero_mem O
      obtain ⟨a, y₀, hy₀, hr, hya, -⟩ := exists_primitive_polynomial_presentation hS D hD y.2 hy0
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact hy0 (by rw [hya, zero_smul])
      by_cases ha : a ∈ O
      · intro n
        rw [hya, HahnSeries.coeff_smul, smul_eq_mul]
        exact mul_mem ha (by simp)
      exfalso
      have hinv : a⁻¹ ∈ O := (O.mem_or_inv_mem a).resolve_left ha
      have hres : residue O ⟨a⁻¹, hinv⟩ = 0 := by
        rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hunit
        obtain ⟨w, hw⟩ := hunit.exists_right_inv
        have hw' : a⁻¹ * (w : L) = 1 := congrArg Subtype.val hw
        exact ha ((inv_mul_eq_one₀ ha0).1 hw' ▸ w.2)
      have e1 := algebra_map_eq_mul_tensor_embedding D K is_unit_of_matrix_base_change y a ⟨y₀, hy₀⟩ hya
      rw [e1] at hus
      have key : right_tensor_fraction_embedding D K is_unit_of_matrix_base_change (⟨y₀, hy₀⟩ * s) = right_tensor_fraction_embedding D K is_unit_of_matrix_base_change (algebraMap O D.ring ⟨a⁻¹, hinv⟩ * u) := by
        rw [map_mul, map_mul, tensor_embedding_algebra_map, ← hus]
        have : residue_ring_hom D K (a⁻¹) * residue_ring_hom D K a = 1 := by
          rw [← map_mul, inv_mul_cancel₀ ha0, map_one]
        calc right_tensor_fraction_embedding D K is_unit_of_matrix_base_change ⟨y₀, hy₀⟩ * right_tensor_fraction_embedding D K is_unit_of_matrix_base_change s
            = (residue_ring_hom D K (a⁻¹) * residue_ring_hom D K a) * (right_tensor_fraction_embedding D K is_unit_of_matrix_base_change ⟨y₀, hy₀⟩ * right_tensor_fraction_embedding D K is_unit_of_matrix_base_change s) := by
              rw [this, one_mul]
          _ = _ := by ring
      have := congrArg (reduce D) (right_tensor_fraction_embedding_injective D K is_unit_of_matrix_base_change key)
      rw [map_mul, map_mul, root_extension_valuation_comparison, hres, map_zero, zero_mul] at this
      exact mul_ne_zero hr hs this
    · intro hW
      by_cases hy0 : y.1 = 0
      · have : y = 0 := Subtype.ext hy0
        rw [this, map_zero]
        exact zero_mem _
      obtain ⟨a, y₀, hy₀, -, hya, n, hn⟩ := exists_primitive_polynomial_presentation hS D hD y.2 hy0
      have ha : a ∈ O := hn ▸ hW n
      refine ⟨algebraMap O D.ring ⟨a, ha⟩ * ⟨y₀, hy₀⟩, 1, hr1, ?_⟩
      rw [map_one, mul_one, map_mul, tensor_embedding_algebra_map, algebra_map_eq_mul_tensor_embedding D K is_unit_of_matrix_base_change y a ⟨y₀, hy₀⟩ hya]
  · intro y₀ hy₀ h_loc_12911
    have hm : right_tensor_fraction_embedding D K is_unit_of_matrix_base_change ⟨y₀, hy₀⟩ * right_tensor_fraction_embedding D K is_unit_of_matrix_base_change 1 = right_tensor_fraction_embedding D K is_unit_of_matrix_base_change ⟨y₀, hy₀⟩ := by
      rw [map_one, mul_one]
    refine ⟨⟨right_tensor_fraction_embedding D K is_unit_of_matrix_base_change ⟨y₀, hy₀⟩, (mem_iff_tensor_fraction_eq D K is_unit_of_matrix_base_change hS hD).2 ⟨_, 1, hr1, hm⟩⟩, ?_, ?_⟩
    · show algebraMap _ K _ = _
      congr 1
      exact Subtype.ext h_loc_12911
    · rw [valuation_residue_expansion_eq_div D K is_unit_of_matrix_base_change hS hD _ hr1 hm, map_one, div_one]
      rfl
  · intro hy
    obtain ⟨a, y₀, h1, h2, h3, -⟩ := exists_primitive_polynomial_presentation hS D hD y.2 (fun h => hy (Subtype.ext h))
    exact ⟨a, y₀, h1, h2, h3⟩

end w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance
