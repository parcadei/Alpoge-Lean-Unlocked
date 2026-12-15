module
public import P.StableUnderBaseChangedEndomorphism_M52789
public import Mathlib.Algebra.MonoidAlgebra.Grading

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.curve_open_pair_data.MvPolynomialDegree

open MvPolynomial

variable {ι B : Type*} [CommRing B]

section Laurent

theorem exponent_to_int_injective : Function.Injective (exponent_to_int ι) :=
  fun _ _ h => Finsupp.ext fun i => by simpa [exponent_to_int] using congrFun h i

theorem support_exponent_nonneg {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (polynomial_ring_hom ι B p).coeff.support) (i : ι) : 0 ≤ a i := by
  classical
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  exact Int.natCast_nonneg (d i)

theorem exists_polynomial_of_nonneg_support [Finite ι] (f : polynomial_algebra_2 ι B)
    (hf : ∀ a ∈ f.coeff.support, ∀ i, 0 ≤ a i) : ∃ p, polynomial_ring_hom ι B p = f := by
  refine ⟨AddMonoidAlgebra.comapDomain _ exponent_to_int_injective f,
    AddMonoidAlgebra.mapDomain_comapDomain (fun a ha => ?_) _⟩
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [exponent_to_int, hf a ha i]

theorem neg_add_mem_support_of_shift {b a : ι → ℤ} {f : polynomial_algebra_2 ι B}
    (ha : a ∈ (AddMonoidAlgebra.single b 1 * f).coeff.support) : -b + a ∈ f.coeff.support := by
  simpa [Finsupp.mem_support_iff] using ha

theorem polynomial_ring_hom_monomial (d : ι →₀ ℕ) (r : B) :
    polynomial_ring_hom ι B (monomial d r) = AddMonoidAlgebra.single (exponent_to_int ι d) r := by
  simp only [polynomial_ring_hom, AddMonoidAlgebra.mapDomainRingHom_apply]
  exact AddMonoidAlgebra.mapDomain_single

def chart_polynomial_submodule_1 (J : Finset ι) : Submodule B (polynomial_algebra_2 ι B) :=
  AddMonoidAlgebra.supported B B {a | ∀ i ∉ J, 0 ≤ a i}

theorem mem_submodule_iff_supported {J : Finset ι} {f : polynomial_algebra_2 ι B} :
    f ∈ chart_polynomial_submodule_1 J ↔ supported_on_variables J f := by
  simp [chart_polynomial_submodule_1, AddMonoidAlgebra.mem_supported, Set.subset_def, supported_on_variables]

theorem polynomial_image_supported (J : Finset ι) (p : MvPolynomial ι B) :
    supported_on_variables J (polynomial_ring_hom ι B p) :=
  fun _ ha i _ => support_exponent_nonneg ha i

theorem supported_single {J : Finset ι} {b : ι → ℤ} (hb : ∀ i ∉ J, 0 ≤ b i) (r : B) :
    supported_on_variables J (AddMonoidAlgebra.single b r) := fun a ha i hi => by
  rw [AddMonoidAlgebra.coeff_single] at ha
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset ha)]
  exact hb i hi

theorem supported_single_mul {J : Finset ι} {b : ι → ℤ} (hb : ∀ i ∉ J, 0 ≤ b i)
    {f : polynomial_algebra_2 ι B} (hf : supported_on_variables J f) : supported_on_variables J (AddMonoidAlgebra.single b 1 * f) :=
  fun a ha i hi => by
    have h1 := hf _ (neg_add_mem_support_of_shift ha) i hi
    have h2 := hb i hi
    simp only [Pi.add_apply, Pi.neg_apply] at h1
    omega

variable [DecidableEq ι]

def supported_integer_weights (J : Finset ι) (N : ℤ) : ι → ℤ := fun i => if i ∈ J then N else 0

theorem neg_index_nonneg_outside {J : Finset ι} (N : ℤ) : ∀ i ∉ J, 0 ≤ (-supported_integer_weights J N) i :=
  fun i hi => by simp [supported_integer_weights, hi]

omit [DecidableEq ι] in
theorem exists_negative_exponent_bound [Finite ι] (f : polynomial_algebra_2 ι B) :
    ∃ N : ℕ, ∀ a ∈ f.coeff.support, ∀ i, -a i ≤ N := by
  have := Fintype.ofFinite ι
  exact ⟨f.coeff.support.sup fun a => Finset.univ.sup fun i => (-a i).toNat, fun a ha i => by
    have h1 : (-a i).toNat ≤ Finset.univ.sup fun i => (-a i).toNat :=
      Finset.le_sup (f := fun i => (-a i).toNat) (Finset.mem_univ i)
    have h2 := Finset.le_sup (f := fun a : ι → ℤ => Finset.univ.sup fun i => (-a i).toNat) ha
    omega⟩

theorem exists_laurent_monomial_factor [Finite ι] {J : Finset ι} {f : polynomial_algebra_2 ι B}
    (hf : supported_on_variables J f) {N : ℕ} (hN : ∀ a ∈ f.coeff.support, ∀ i, -a i ≤ N) :
    ∃ p, f = AddMonoidAlgebra.single (-supported_integer_weights J N) 1 * polynomial_ring_hom ι B p := by
  have house_nonneg_1 : ∀ a ∈ (AddMonoidAlgebra.single (supported_integer_weights J N) 1 * f).coeff.support, ∀ i,
      0 ≤ a i := by
    intro a ha i
    have ha' := neg_add_mem_support_of_shift ha
    by_cases hi : i ∈ J
    · have := hN _ ha' i
      simp only [Pi.add_apply, Pi.neg_apply, supported_integer_weights, hi, ite_true] at this
      omega
    · have := hf _ ha' i hi
      simpa [supported_integer_weights, hi] using this
  obtain ⟨p, hp⟩ := exists_polynomial_of_nonneg_support _ house_nonneg_1
  refine ⟨p, ?_⟩
  rw [hp, ← mul_assoc, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one,
    ← AddMonoidAlgebra.one_def, one_mul]

theorem exists_common_monomial_denominator [Finite ι] {n : ℕ} {J : Finset ι} (v : Fin n → polynomial_algebra_2 ι B)
    (wed_100 : ∀ l, supported_on_variables J (v l)) : ∃ (N : ℕ) (p : Fin n → MvPolynomial ι B),
      v = AddMonoidAlgebra.single (-supported_integer_weights J N) (1 : B) • (polynomial_ring_hom ι B ∘ p) := by
  choose N hN using fun l => exists_negative_exponent_bound (v l)
  have hle : ∀ l, ∀ a ∈ (v l).coeff.support, ∀ i, -a i ≤ ((∑ l, N l : ℕ) : ℤ) :=
    fun l a ha i => (hN l a ha i).trans (by
      exact_mod_cast Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  choose p hp using fun l => exists_laurent_monomial_factor (wed_100 l) (hle l)
  exact ⟨_, p, funext hp⟩

end Laurent

section Grading

variable [Fintype ι]

def sum_coordinates_hom : (ι → ℤ) →+ ℤ where
  toFun a := ∑ i, a i
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

abbrev filtered_polynomial_piece (m : ℤ) : Submodule B (polynomial_algebra_2 ι B) :=
  AddMonoidAlgebra.gradeBy B (sum_coordinates_hom (ι := ι)) m

theorem homogeneous_iff_mem_submodule {m : ℤ} {f : polynomial_algebra_2 ι B} :
    is_homogeneous_degree m f ↔ f ∈ filtered_polynomial_piece m := by
  simp [is_homogeneous_degree, AddMonoidAlgebra.mem_gradeBy_iff, Set.subset_def, sum_coordinates_hom]

def graded_polynomial_operator (m : ℤ) : polynomial_algebra_2 ι B →ₗ[B] polynomial_algebra_2 ι B :=
  (filtered_polynomial_piece m).subtype ∘ₗ DirectSum.component B ℤ (fun i => filtered_polynomial_piece (B := B) i) m ∘ₗ
    (DirectSum.decomposeLinearEquiv (filtered_polynomial_piece (ι := ι) (B := B))).toLinearMap

theorem graded_component_eq_decompose (m : ℤ) (f : polynomial_algebra_2 ι B) :
    graded_polynomial_operator m f =
      (DirectSum.decompose (filtered_polynomial_piece (ι := ι) (B := B)) f m : polynomial_algebra_2 ι B) :=
  rfl

theorem degree_projection_mem_grade (m : ℤ) (f : polynomial_algebra_2 ι B) : graded_polynomial_operator m f ∈ filtered_polynomial_piece m := by
  rw [graded_component_eq_decompose]
  exact SetLike.coe_mem _

theorem homogeneous_projection_eq_self {m : ℤ} {f : polynomial_algebra_2 ι B} (h : f ∈ filtered_polynomial_piece m) :
    graded_polynomial_operator m f = f := by
  rw [graded_component_eq_decompose, DirectSum.decompose_of_mem_same _ h]

theorem degree_projection_mul_homogeneous {n m : ℤ} {a : polynomial_algebra_2 ι B} (f : polynomial_algebra_2 ι B)
    (ha : a ∈ filtered_polynomial_piece n) : graded_polynomial_operator (n + m) (a * f) = a * graded_polynomial_operator m f := by
  rw [graded_component_eq_decompose, graded_component_eq_decompose,
    DirectSum.coe_decompose_mul_add_of_left_mem _ ha]

theorem supported_degree_projection {J : Finset ι} (m : ℤ) {f : polynomial_algebra_2 ι B} (hf : supported_on_variables J f) :
    supported_on_variables J (graded_polynomial_operator m f) := by
  have key : chart_polynomial_submodule_1 J ≤ (chart_polynomial_submodule_1 J).comap (graded_polynomial_operator (B := B) m) := by
    conv_lhs => rw [chart_polynomial_submodule_1, AddMonoidAlgebra.supported_eq_span_single]
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    have hs : AddMonoidAlgebra.single a (1 : B) ∈ filtered_polynomial_piece (sum_coordinates_hom a) :=
      AddMonoidAlgebra.single_mem_gradeBy _ _ _
    rw [SetLike.mem_coe, Submodule.mem_comap]
    by_cases h : sum_coordinates_hom a = m
    · subst h
      rw [homogeneous_projection_eq_self hs]
      exact mem_submodule_iff_supported.2 (supported_single ha 1)
    · rw [graded_component_eq_decompose, DirectSum.decompose_of_mem_ne _ hs h]
      exact zero_mem _
  exact mem_submodule_iff_supported.1 (key (mem_submodule_iff_supported.2 hf))

theorem map_homogeneous_mem_grade {p : MvPolynomial ι B} {n : ℕ}
    (h : p.IsHomogeneous n) : polynomial_ring_hom ι B p ∈ filtered_polynomial_piece n := by
  classical
  rw [← homogeneous_iff_mem_submodule]
  intro a ha
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  have hw : Finsupp.degree d = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact h (Finsupp.mem_support_iff.1 hd)
  rw [← hw, Finsupp.degree_eq_sum]
  simp [exponent_to_int]

end Grading

end w_arith.AbelianHeights_1.curve_open_pair_data.MvPolynomialDegree
