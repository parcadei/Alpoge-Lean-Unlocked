import P.FinitePadicDifferentialData_M98757

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.EquivariantVectorCovectorFamily

open SmoothCurve_1 AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

namespace valuation_extension_result

section Adjoin
variable {k : Type} [Field k] (A : k[X])

abbrev inv_height_bound_iff_mul_mem : k[X][X] := Polynomial.X ^ 2 - C A

lemma monic_x_sq_sub_constant : (inv_height_bound_iff_mul_mem A).Monic := monic_X_pow_sub_C A (by norm_num)

lemma quadratic_polynomial_nat_degree : (inv_height_bound_iff_mul_mem A).natDegree = 2 := natDegree_X_pow_sub_C

lemma exists_adjoin_root_linear (z : AdjoinRoot (inv_height_bound_iff_mul_mem A)) :
    ∃ P Q : k[X], z = AdjoinRoot.of _ P + AdjoinRoot.of _ Q * AdjoinRoot.root _ := by
  obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective z
  have hd : (h %ₘ inv_height_bound_iff_mul_mem A).degree ≤ 1 := by
    have := degree_modByMonic_lt h (monic_x_sq_sub_constant A)
    rw [degree_eq_natDegree (monic_x_sq_sub_constant A).ne_zero, quadratic_polynomial_nat_degree] at this
    exact Order.le_of_lt_succ this
  refine ⟨(h %ₘ inv_height_bound_iff_mul_mem A).coeff 0, (h %ₘ inv_height_bound_iff_mul_mem A).coeff 1, ?_⟩
  have e1 : AdjoinRoot.mk (inv_height_bound_iff_mul_mem A) h = AdjoinRoot.mk (inv_height_bound_iff_mul_mem A) (h %ₘ inv_height_bound_iff_mul_mem A) := by
    conv_lhs => rw [← modByMonic_add_div h (inv_height_bound_iff_mul_mem A)]
    simp [AdjoinRoot.mk_self]
  rw [e1]
  conv_lhs => rw [eq_X_add_C_of_degree_le_one hd]
  simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  ring

lemma coeff_eq_zero_of_linear_root_eq_zero {P Q : k[X]}
    (h : AdjoinRoot.of (inv_height_bound_iff_mul_mem A) P + AdjoinRoot.of _ Q * AdjoinRoot.root _ = 0) : P = 0 ∧ Q = 0 := by
  have e : AdjoinRoot.mk (inv_height_bound_iff_mul_mem A) (C P + C Q * Polynomial.X) = 0 := by
    simpa only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X] using h
  rw [AdjoinRoot.mk_eq_zero] at e
  have h0 : C P + C Q * Polynomial.X = 0 := by
    refine eq_zero_of_dvd_of_degree_lt e ?_
    rw [degree_eq_natDegree (monic_x_sq_sub_constant A).ne_zero, quadratic_polynomial_nat_degree]
    rw [add_comm]; exact degree_linear_lt
  constructor
  · simpa using congrArg (coeff · 0) h0
  · simpa using congrArg (coeff · 1) h0

lemma adjoin_root_sq_eq_coeff : AdjoinRoot.root (inv_height_bound_iff_mul_mem A) ^ 2 = AdjoinRoot.of _ A := by
  have := AdjoinRoot.mk_self (f := inv_height_bound_iff_mul_mem A)
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at this
  exact this

lemma is_reduced_quadratic_adjoin_root (hA : A ≠ 0) (h2 : (2 : k) ≠ 0) : IsReduced (AdjoinRoot (inv_height_bound_iff_mul_mem A)) := by
  rw [isReduced_iff_pow_one_lt 2 (by norm_num)]
  intro z hz
  obtain ⟨P, Q, rfl⟩ := exists_adjoin_root_linear A z
  have e : (AdjoinRoot.of (inv_height_bound_iff_mul_mem A) P + AdjoinRoot.of _ Q * AdjoinRoot.root _) ^ 2 =
      AdjoinRoot.of (inv_height_bound_iff_mul_mem A) (P ^ 2 + Q ^ 2 * A) +
        AdjoinRoot.of _ (2 * P * Q) * AdjoinRoot.root _ := by
    have := adjoin_root_sq_eq_coeff A
    simp only [map_add, map_mul, map_pow, map_ofNat]
    linear_combination (AdjoinRoot.of (inv_height_bound_iff_mul_mem A) Q) ^ 2 * this
  rw [e] at hz
  obtain ⟨h1, h2'⟩ := coeff_eq_zero_of_linear_root_eq_zero A hz
  have h_loc_4741 : (2 : k[X]) ≠ 0 := by
    intro h; apply h2; simpa using congrArg (coeff · 0) h
  have hPQ : P = 0 ∨ Q = 0 := by
    rcases mul_eq_zero.mp h2' with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h h_loc_4741
      · exact Or.inl h
    · exact Or.inr h
  rcases hPQ with rfl | rfl
  · have : Q ^ 2 * A = 0 := by simpa using h1
    rcases mul_eq_zero.mp this with h | h
    · simp [pow_eq_zero_iff two_ne_zero |>.mp h]
    · exact absurd h hA
  · have : P ^ 2 = 0 := by simpa using h1
    simp [pow_eq_zero_iff two_ne_zero |>.mp this]

end Adjoin

end valuation_extension_result

namespace valuation_extension_result

section Basic
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}

lemma aeval_map_subtype (p : O[X]) : aeval x (p.map O.subtype) = aeval x p :=
  aeval_map_algebraMap F x p

lemma aeval_mem_simple_adjoin (p : O[X]) : aeval x p ∈ F⟮x⟯ := by
  rw [← aeval_map_subtype]
  exact algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _)

lemma eq_zero_of_aeval_transcendental (hx : Transcendental F x) {p : O[X]} (h : aeval x p = 0) : p = 0 := by
  have h0 : p.map O.subtype = 0 := by
    by_contra eva_108
    exact hx ⟨_, eva_108, by rw [aeval_map_subtype]; exact h⟩
  exact Polynomial.map_injective _ Subtype.val_injective (by simpa using h0)

lemma lift_unique_of_jacobian (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) {p q : O[X]}
    (h : aeval x p + aeval x q * y = 0) : p = 0 ∧ q = 0 := by
  have hq : q = 0 := by
    by_contra hq
    have hq' : aeval x q ≠ 0 := fun h0 => hq (eq_zero_of_aeval_transcendental hx h0)
    apply hy
    have : y = -(aeval x p) / aeval x q := by
      field_simp
      linear_combination h
    rw [this]
    exact div_mem (neg_mem (aeval_mem_simple_adjoin p)) (aeval_mem_simple_adjoin q)
  subst hq
  simp only [map_zero, zero_mul, add_zero] at h
  exact ⟨eq_zero_of_aeval_transcendental hx h, rfl⟩

end Basic

end valuation_extension_result

namespace valuation_extension_result

section AnalyticLocalSection
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}

def generator_of_polynomial_representation (hrep : ∀ z : K, z ∈ exists_seq_lift_with_algebraic_extension O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y) :
    exists_seq_lift_with_algebraic_extension O x := ⟨x, (hrep x).2 ⟨Polynomial.X, 0, by simp⟩⟩

def element_of_quadratic_representation (hrep : ∀ z : K, z ∈ exists_seq_lift_with_algebraic_extension O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y) :
    exists_seq_lift_with_algebraic_extension O x := ⟨y, (hrep y).2 ⟨0, 1, by simp⟩⟩

variable (hrep : ∀ z : K, z ∈ exists_seq_lift_with_algebraic_extension O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)

lemma coe_aeval_intermediate_field (p : O[X]) : ((aeval (generator_of_polynomial_representation hrep) p : exists_seq_lift_with_algebraic_extension O x) : K) = aeval x p :=
  aeval_subalgebra_coe p _ _

lemma rep (b : exists_seq_lift_with_algebraic_extension O x) :
    ∃ p q : O[X], b = aeval (generator_of_polynomial_representation hrep) p + aeval (generator_of_polynomial_representation hrep) q * element_of_quadratic_representation hrep := by
  obtain ⟨p, q, h⟩ := (hrep b).1 b.2
  exact ⟨p, q, Subtype.ext (by simp [coe_aeval_intermediate_field, h, element_of_quadratic_representation])⟩

lemma quadratic_coefficients_eq_zero (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) {p q : O[X]}
    (h : aeval (generator_of_polynomial_representation hrep) p + aeval (generator_of_polynomial_representation hrep) q * element_of_quadratic_representation hrep = 0) : p = 0 ∧ q = 0 := by
  refine lift_unique_of_jacobian hx hy ?_
  have := congrArg Subtype.val h
  simpa [coe_aeval_intermediate_field, element_of_quadratic_representation] using this

lemma quadratic_generator_sq {a : O[X]} (h : y ^ 2 = aeval x (a.map O.subtype)) : element_of_quadratic_representation hrep ^ 2 = aeval (generator_of_polynomial_representation hrep) a := by
  apply Subtype.ext
  simp [coe_aeval_intermediate_field, element_of_quadratic_representation, h, aeval_map_subtype]

def val : Fin 2 → exists_seq_lift_with_algebraic_extension O x := ![element_of_quadratic_representation hrep, generator_of_polynomial_representation hrep]

def rel (a : O[X]) : MvPolynomial (Fin 2) O := MvPolynomial.X 0 ^ 2 - aeval (MvPolynomial.X 1) a

lemma aeval_generator_eq (p : O[X]) :
    MvPolynomial.aeval (val hrep) (aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) O) p) =
      aeval (generator_of_polynomial_representation hrep) p := by
  rw [← Polynomial.aeval_algHom_apply]; simp [val]

lemma surjective_aeval_of_presentation_equiv : Function.Surjective (MvPolynomial.aeval (R := O) (val hrep)) := by
  intro b
  obtain ⟨p, q, rfl⟩ := rep hrep b
  refine ⟨aeval (MvPolynomial.X 1) p + aeval (MvPolynomial.X 1) q * MvPolynomial.X 0, ?_⟩
  simp only [map_add, map_mul, aeval_generator_eq]
  simp [val]

lemma reduce (a : O[X]) (f : MvPolynomial (Fin 2) O) : ∃ p q : O[X],
    f - (aeval (MvPolynomial.X 1) p + aeval (MvPolynomial.X 1) q * MvPolynomial.X 0) ∈
      Ideal.span {rel a} := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 0, by simp⟩
  | add f g hf hg =>
    obtain ⟨p, q, h⟩ := hf
    obtain ⟨p', q', h'⟩ := hg
    refine ⟨p + p', q + q', ?_⟩
    convert add_mem h h' using 1
    simp only [map_add]; ring
  | mul_X f n hf =>
    obtain ⟨p, q, h⟩ := hf
    fin_cases n
    · refine ⟨q * a, p, ?_⟩
      have hr : rel a ∈ Ideal.span {rel a} := Ideal.subset_span rfl
      convert add_mem (Ideal.mul_mem_right (MvPolynomial.X 0) _ h)
        (Ideal.mul_mem_left _ (aeval (MvPolynomial.X 1) q) hr) using 1
      simp only [rel, map_mul]; simp; ring
    · refine ⟨p * Polynomial.X, q * Polynomial.X, ?_⟩
      convert Ideal.mul_mem_right (MvPolynomial.X 1) _ h using 1
      simp only [map_mul]; simp; ring

end AnalyticLocalSection

end valuation_extension_result

namespace valuation_extension_result

section FiniteMatrixPresentation
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ exists_seq_lift_with_algebraic_extension O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)

lemma inf_binary_row_kernel (hx : Transcendental F x) (hy : y ∉ F⟮x⟯)
    (h2 : y ^ 2 = aeval x (a.map O.subtype)) :
    RingHom.ker (MvPolynomial.aeval (R := O) (val hrep)) = Ideal.span {rel a} := by
  have hrel : MvPolynomial.aeval (val hrep) (rel a) = 0 := by
    simp only [rel, map_sub, map_pow, aeval_generator_eq]
    simp [val, quadratic_generator_sq hrep h2]
  apply le_antisymm
  · intro f hf
    obtain ⟨p, q, h⟩ := reduce a f
    have hk : Ideal.span {rel a} ≤ RingHom.ker (MvPolynomial.aeval (R := O) (val hrep)) := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hrel
    have h0 := hk h
    rw [RingHom.mem_ker] at hf h0
    rw [map_sub, hf, zero_sub, neg_eq_zero] at h0
    simp only [map_add, map_mul, aeval_generator_eq] at h0
    obtain ⟨rfl, rfl⟩ := quadratic_coefficients_eq_zero hrep hx hy (by simpa [val] using h0)
    simpa using h
  · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hrel

def mem_valuation_subring_of_monic (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype)) :
    Algebra.Presentation O (exists_seq_lift_with_algebraic_extension O x) (Fin 2) (Fin 1) where
  toGenerators := Algebra.Generators.ofSurjective (val hrep) (surjective_aeval_of_presentation_equiv hrep)
  relation := fun _ => rel a
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_eq_ker_aeval_val, Set.range_const]
    exact (inf_binary_row_kernel hrep hx hy h2).symm

lemma exists_section_derivative_matrix (p : MvPolynomial (Fin 2) O) :
    w_arith.SmoothCurve_1.auxiliary_polynomial_transform (fun _ : Fin 1 => rel a) p =
      -(MvPolynomial.pderiv 0 p * aeval (MvPolynomial.X 1) (derivative a)) -
        MvPolynomial.pderiv 1 p * (2 * MvPolynomial.X 0) := by
  unfold w_arith.SmoothCurve_1.auxiliary_polynomial_transform
  rw [Matrix.det_fin_two]
  simp [rel, Derivation.map_aeval, MvPolynomial.pderiv_X]

end FiniteMatrixPresentation

end valuation_extension_result

namespace valuation_extension_result

section residue_derivation_compatible
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ exists_seq_lift_with_algebraic_extension O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable {δ : Derivation O (exists_seq_lift_with_algebraic_extension O x) (exists_seq_lift_with_algebraic_extension O x)}
variable (hδ : ∀ p, δ (MvPolynomial.aeval (val hrep) p) =
  MvPolynomial.aeval (val hrep) (w_arith.SmoothCurve_1.auxiliary_polynomial_transform (fun _ : Fin 1 => rel a) p))
include hδ

lemma quadratic_derivation_formula : δ (element_of_quadratic_representation hrep) = -aeval (generator_of_polynomial_representation hrep) (derivative a) := by
  have := hδ (MvPolynomial.X 0)
  rw [exists_section_derivative_matrix, map_sub, map_neg, map_mul, aeval_generator_eq] at this
  simpa [val, MvPolynomial.pderiv_X] using this

lemma delta_eq_neg_twice : δ (generator_of_polynomial_representation hrep) = -(2 * element_of_quadratic_representation hrep) := by
  have := hδ (MvPolynomial.X 1)
  rw [exists_section_derivative_matrix] at this
  simpa [val, aeval_generator_eq, MvPolynomial.pderiv_X] using this

lemma quadratic_derivative_ideal (b : exists_seq_lift_with_algebraic_extension O x) : δ b ∈ Ideal.span {element_of_quadratic_representation hrep, aeval (generator_of_polynomial_representation hrep) (derivative a)} := by
  obtain ⟨q, rfl⟩ := surjective_aeval_of_presentation_equiv hrep b
  rw [hδ, exists_section_derivative_matrix, Ideal.mem_span_pair]
  refine ⟨-(2 * MvPolynomial.aeval (val hrep) (MvPolynomial.pderiv 1 q)),
    -MvPolynomial.aeval (val hrep) (MvPolynomial.pderiv 0 q), ?_⟩
  simp only [map_sub, map_neg, map_mul, aeval_generator_eq, map_ofNat]
  simp only [val, Matrix.cons_val_zero, MvPolynomial.aeval_X]
  ring

lemma filtration_eq_span (h2 : IsUnit (2 : O)) :
    Ideal.span (Set.range δ) = Ideal.span {element_of_quadratic_representation hrep, aeval (generator_of_polynomial_representation hrep) (derivative a)} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨b, rfl⟩
    exact quadratic_derivative_ideal hrep hδ b
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    obtain ⟨u, hu⟩ := h2
    constructor
    · have e : element_of_quadratic_representation hrep = -(algebraMap O (exists_seq_lift_with_algebraic_extension O x) (u⁻¹ : Oˣ)) * δ (generator_of_polynomial_representation hrep) := by
        rw [delta_eq_neg_twice hrep hδ]
        have : algebraMap O (exists_seq_lift_with_algebraic_extension O x) (u⁻¹ : Oˣ) * 2 = 1 := by
          rw [← map_ofNat (algebraMap O (exists_seq_lift_with_algebraic_extension O x)) 2, ← map_mul, ← hu, Units.inv_mul,
            map_one]
        linear_combination (-(element_of_quadratic_representation hrep)) * this
      rw [e]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
    · have e : aeval (generator_of_polynomial_representation hrep) (derivative a) = -δ (element_of_quadratic_representation hrep) := by rw [quadratic_derivation_formula hrep hδ, neg_neg]
      rw [e]
      exact neg_mem (Ideal.subset_span ⟨_, rfl⟩)

end residue_derivation_compatible

end valuation_extension_result

namespace valuation_extension_result

section indexed_field_extension_principle
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
variable (hrep : ∀ z : K, z ∈ exists_seq_lift_with_algebraic_extension O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
include hrep

lemma fin : Module.Finite (Algebra.adjoin O {x}) (integralClosure (Algebra.adjoin O {x}) K) := by
  let self_adjoint_projection_of_coordinates : integralClosure (Algebra.adjoin O {x}) K := ⟨y, (element_of_quadratic_representation hrep).2⟩
  classical
  refine ⟨⟨{1, self_adjoint_projection_of_coordinates}, ?_⟩⟩
  rw [Submodule.eq_top_iff']
  intro z
  obtain ⟨p, q, hz⟩ := (hrep z).1 z.2
  rw [Finset.coe_insert, Finset.coe_singleton, Submodule.mem_span_pair]
  refine ⟨⟨aeval x p, aeval_mem_adjoin_singleton O x⟩,
    ⟨aeval x q, aeval_mem_adjoin_singleton O x⟩, ?_⟩
  apply Subtype.ext
  simp [Algebra.smul_def, hz, self_adjoint_projection_of_coordinates]

lemma exists_valuation_extension_adjoin (hd : adjoin F {x, y} = ⊤) : IsFractionRing (exists_seq_lift_with_algebraic_extension O x) K := by
  have key : ∀ z : K, z ∈ Subfield.closure (exists_seq_lift_with_algebraic_extension O x : Set K) := by
    have hF : ∀ f : F, algebraMap F K f ∈ Subfield.closure (exists_seq_lift_with_algebraic_extension O x : Set K) := by
      intro f
      rcases O.mem_or_inv_mem f with h | h
      · apply Subfield.subset_closure
        exact (exists_seq_lift_with_algebraic_extension O x).algebraMap_mem (⟨f, h⟩ : O)
      · have : algebraMap F K f = (algebraMap F K f⁻¹)⁻¹ := by simp
        rw [this]
        apply inv_mem
        apply Subfield.subset_closure
        exact (exists_seq_lift_with_algebraic_extension O x).algebraMap_mem (⟨f⁻¹, h⟩ : O)
    let S := (Subfield.closure (exists_seq_lift_with_algebraic_extension O x : Set K)).toIntermediateField hF
    have hle : adjoin F {x, y} ≤ S := by
      rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Subfield.subset_closure (generator_of_polynomial_representation hrep).2, Subfield.subset_closure (element_of_quadratic_representation hrep).2⟩
    intro z
    have : z ∈ S := hle (hd ▸ IntermediateField.mem_top)
    exact this
  apply IsFractionRing.of_field
  intro z
  obtain ⟨b, hb, c, hc, e⟩ := Subfield.mem_closure_iff.1 (key z)
  have hB : ∀ w ∈ Subring.closure (exists_seq_lift_with_algebraic_extension O x : Set K), w ∈ exists_seq_lift_with_algebraic_extension O x := by
    intro w hw
    exact (Subring.closure_le (t := (exists_seq_lift_with_algebraic_extension O x).toSubring)).2 (fun _ h => h) hw
  exact ⟨⟨b, hB b hb⟩, ⟨c, hB c hc⟩, e.symm⟩

end indexed_field_extension_principle

end valuation_extension_result

namespace valuation_extension_result

section Lift
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ exists_seq_lift_with_algebraic_extension O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype))

def polynomial_bounds_mono {T : Type} [CommRing T] [Algebra O T] (φ : MvPolynomial (Fin 2) O →ₐ[O] T)
    (hφ : φ (rel a) = 0) : exists_seq_lift_with_algebraic_extension O x →ₐ[O] T :=
  (Ideal.Quotient.liftₐ (RingHom.ker (MvPolynomial.aeval (R := O) (val hrep))) φ (by
    intro q hq
    rw [inf_binary_row_kernel hrep hx hy h2] at hq
    have : Ideal.span {rel a} ≤ RingHom.ker φ := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hφ
    exact this hq)).comp (Ideal.quotientKerAlgEquivOfSurjective (surjective_aeval_of_presentation_equiv hrep)).symm.toAlgHom

lemma lift_aeval_eq {T : Type} [CommRing T] [Algebra O T] (φ : MvPolynomial (Fin 2) O →ₐ[O] T)
    (hφ : φ (rel a) = 0) (q : MvPolynomial (Fin 2) O) :
    polynomial_bounds_mono hrep hx hy h2 φ hφ (MvPolynomial.aeval (val hrep) q) = φ q := by
  have e : MvPolynomial.aeval (val hrep) q =
      Ideal.quotientKerAlgEquivOfSurjective (surjective_aeval_of_presentation_equiv hrep) (Ideal.Quotient.mk _ q) := rfl
  simp only [polynomial_bounds_mono, AlgHom.comp_apply, e]
  erw [AlgEquiv.symm_apply_apply]
  rfl

omit hx hy h2 in
lemma hom_ext_on_generator {T : Type} [CommRing T] [Algebra O T] (f g : exists_seq_lift_with_algebraic_extension O x →ₐ[O] T)
    (h0 : f (element_of_quadratic_representation hrep) = g (element_of_quadratic_representation hrep)) (h1 : f (generator_of_polynomial_representation hrep) = g (generator_of_polynomial_representation hrep)) : f = g := by
  have e : f.comp (MvPolynomial.aeval (val hrep)) = g.comp (MvPolynomial.aeval (val hrep)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [val, h0, h1]
  ext b
  obtain ⟨q, rfl⟩ := surjective_aeval_of_presentation_equiv hrep b
  exact AlgHom.congr_fun e q

omit hx hy h2 in
lemma quadratic_representation_eq_aeval : element_of_quadratic_representation hrep = MvPolynomial.aeval (R := O) (val hrep) (MvPolynomial.X 0) := by simp [val]

omit hx hy h2 in
lemma generator_representation_eq_aeval : generator_of_polynomial_representation hrep = MvPolynomial.aeval (R := O) (val hrep) (MvPolynomial.X 1) := by simp [val]

end Lift

end valuation_extension_result

namespace valuation_extension_result

section Final
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ exists_seq_lift_with_algebraic_extension O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype))

include hx hy h2 in
lemma exists_local_derivation (hU : Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, derivative a})) :
    Algebra.FormallyUnramified O
      (exists_seq_lift_with_algebraic_extension O x ⧸ Ideal.span {element_of_quadratic_representation hrep, aeval (generator_of_polynomial_representation hrep) (derivative a)}) := by
  set J := Ideal.span {element_of_quadratic_representation hrep, aeval (generator_of_polynomial_representation hrep) (derivative a)} with blo_104
  let φ : O[X] →ₐ[O] exists_seq_lift_with_algebraic_extension O x ⧸ J := (Ideal.Quotient.mkₐ O J).comp (aeval (generator_of_polynomial_representation hrep))
  have h_le_870 : element_of_quadratic_representation hrep ∈ J := Ideal.subset_span (by simp)
  have h_loc_5449 : aeval (generator_of_polynomial_representation hrep) (derivative a) ∈ J := Ideal.subset_span (by simp)
  have hs : Function.Surjective φ := by
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, q, rfl⟩ := rep hrep b
    refine ⟨p, ?_⟩
    have hy0 : Ideal.Quotient.mk J (element_of_quadratic_representation hrep) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h_le_870
    simp [φ, hy0]
  have hk : RingHom.ker φ = Ideal.span {a, derivative a} := by
    apply le_antisymm
    · intro p hp
      rw [RingHom.mem_ker] at hp
      have hm : aeval (generator_of_polynomial_representation hrep) p ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 hp
      obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hm
      obtain ⟨c1, c2, rfl⟩ := rep hrep c
      obtain ⟨d1, d2, rfl⟩ := rep hrep d
      have hsq := quadratic_generator_sq hrep h2
      obtain ⟨h0, -⟩ := quadratic_coefficients_eq_zero hrep hx hy (p := p - c2 * a - d1 * derivative a)
        (q := -(c1 + d2 * derivative a)) (by
          simp only [map_sub, map_mul, map_add, map_neg]
          linear_combination (-1 : exists_seq_lift_with_algebraic_extension O x) * hcd + aeval (generator_of_polynomial_representation hrep) c2 * hsq)
      rw [Ideal.mem_span_pair]
      exact ⟨c2, d1, by linear_combination -h0⟩
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      constructor
      · show φ a = 0
        simp only [φ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        rw [← quadratic_generator_sq hrep h2]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_of_mem J h_le_870 2 (by norm_num))
      · show φ (derivative a) = 0
        simp only [φ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        exact Ideal.Quotient.eq_zero_iff_mem.2 h_loc_5449
  exact Algebra.FormallyUnramified.of_equiv
    ((Ideal.quotientEquivAlgOfEq O hk.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hs))

variable {δ : Derivation O (exists_seq_lift_with_algebraic_extension O x) (exists_seq_lift_with_algebraic_extension O x)}
variable (hδ : ∀ p, δ (MvPolynomial.aeval (val hrep) p) =
  MvPolynomial.aeval (val hrep) (w_arith.SmoothCurve_1.auxiliary_polynomial_transform (fun _ : Fin 1 => rel a) p))

include hδ in
lemma quadratic_element_maps_to_zero (h2u : IsUnit (2 : O)) {k : Type} [Field k] [Algebra O k] (p : exists_seq_lift_with_algebraic_extension O x →ₐ[O] k)
    (hp : ∀ b, p (δ b) = 0) : p (element_of_quadratic_representation hrep) = 0 := by
  have := hp (generator_of_polynomial_representation hrep)
  rw [delta_eq_neg_twice hrep hδ, map_neg, map_mul, map_ofNat, neg_eq_zero] at this
  have h_loc_4741 : (2 : k) ≠ 0 := by
    have := h2u.map (algebraMap O k)
    rw [map_ofNat] at this
    exact this.ne_zero
  exact (mul_eq_zero.1 this).resolve_left h_loc_4741

include hx hy h2 hδ in
lemma poi_100 (h2u : IsUnit (2 : O)) (k : Type) [Field k] [Algebra O k] :
    Nonempty ({p : exists_seq_lift_with_algebraic_extension O x →ₐ[O] k // ∀ b, p (δ b) = 0} ≃
      {c : k // aeval c a = 0 ∧ aeval c a.derivative = 0}) := by
  have hc : ∀ c : {c : k // aeval c a = 0 ∧ aeval c a.derivative = 0},
      (MvPolynomial.aeval ![0, c.1] : MvPolynomial (Fin 2) O →ₐ[O] k) (rel a) = 0 := by
    intro c
    rw [rel, map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
    simp [c.2.1]
  have hcx : ∀ c, polynomial_bounds_mono hrep hx hy h2 _ (hc c) (generator_of_polynomial_representation hrep) = c.1 := by
    intro c; rw [generator_representation_eq_aeval hrep, lift_aeval_eq]; simp
  have h_mem_2362 : ∀ c, polynomial_bounds_mono hrep hx hy h2 _ (hc c) (element_of_quadratic_representation hrep) = 0 := by
    intro c; rw [quadratic_representation_eq_aeval hrep, lift_aeval_eq]; simp
  refine ⟨{
    toFun := fun p => ⟨p.1 (generator_of_polynomial_representation hrep), ?_, ?_⟩
    invFun := fun c => ⟨polynomial_bounds_mono hrep hx hy h2 _ (hc c), ?_⟩
    left_inv := ?_
    right_inv := ?_ }⟩
  · rw [Polynomial.aeval_algHom_apply, ← quadratic_generator_sq hrep h2, map_pow, quadratic_element_maps_to_zero hrep hδ h2u p.1 p.2,
      zero_pow two_ne_zero]
  · rw [Polynomial.aeval_algHom_apply]
    have := p.2 (element_of_quadratic_representation hrep)
    rwa [quadratic_derivation_formula hrep hδ, map_neg, neg_eq_zero] at this
  · have hle : Ideal.span {element_of_quadratic_representation hrep, aeval (generator_of_polynomial_representation hrep) (derivative a)} ≤
        RingHom.ker (polynomial_bounds_mono hrep hx hy h2 _ (hc c)) := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨h_mem_2362 c, ?_⟩
      show _ = _
      rw [← Polynomial.aeval_algHom_apply, hcx c]
      exact c.2.2
    exact fun b => hle (quadratic_derivative_ideal hrep hδ b)
  · intro p
    apply Subtype.ext
    apply hom_ext_on_generator hrep
    · rw [h_mem_2362, quadratic_element_maps_to_zero hrep hδ h2u p.1 p.2]
    · rw [hcx]
  · intro c
    apply Subtype.ext
    exact hcx c

end Final

end valuation_extension_result

namespace valuation_extension_result

section Red
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ exists_seq_lift_with_algebraic_extension O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype))

include hrep hx hy h2 in
lemma dist_le_of_rare_residue_error (h2u : IsUnit (2 : O)) (hn : ∃ n, IsUnit (a.coeff n)) (k : Type) [Field k]
    [Algebra O k] :
    _root_.IsReduced (k ⊗[O] exists_seq_lift_with_algebraic_extension O x) := by
  set A : k[X] := a.map (algebraMap O k) with h_arg_14139
  have hA : A ≠ 0 := by
    obtain ⟨n, hn⟩ := hn
    intro h
    have := congrArg (coeff · n) h
    simp only [h_arg_14139, coeff_map, coeff_zero] at this
    exact (hn.map (algebraMap O k)).ne_zero this
  have h_loc_4741 : (2 : k) ≠ 0 := by
    have := h2u.map (algebraMap O k)
    rw [map_ofNat] at this
    exact this.ne_zero
  have := is_reduced_quadratic_adjoin_root A hA h_loc_4741
  have h_loc_12507 : ∀ {T : Type} [CommRing T] [Algebra O T] [Algebra k T] [IsScalarTower O k T] (t : T),
      aeval t A = aeval t a := fun t => aeval_map_algebraMap k t a
  have h_le_6884 : aeval (AdjoinRoot.of (inv_height_bound_iff_mul_mem A) Polynomial.X) a = AdjoinRoot.of (inv_height_bound_iff_mul_mem A) A := by
    rw [← AdjoinRoot.algebraMap_eq, Polynomial.aeval_algebraMap_apply, ← h_loc_12507,
      aeval_X_left_apply]
  have hψ : (MvPolynomial.aeval ![AdjoinRoot.root (inv_height_bound_iff_mul_mem A), AdjoinRoot.of (inv_height_bound_iff_mul_mem A) Polynomial.X] :
      MvPolynomial (Fin 2) O →ₐ[O] AdjoinRoot (inv_height_bound_iff_mul_mem A)) (rel a) = 0 := by
    rw [rel, map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
    simp [h_le_6884, adjoin_root_sq_eq_coeff]
  let h_loc_17119 := polynomial_bounds_mono hrep hx hy h2 _ hψ
  let Ψ : k ⊗[O] exists_seq_lift_with_algebraic_extension O x →ₐ[k] AdjoinRoot (inv_height_bound_iff_mul_mem A) :=
    Algebra.TensorProduct.lift (Algebra.ofId k _) h_loc_17119 (fun _ _ => Commute.all _ _)
  have h_loc_20096 : (inv_height_bound_iff_mul_mem A).eval₂
      (aeval ((1 : k) ⊗ₜ[O] generator_of_polynomial_representation hrep) : k[X] →ₐ[k] k ⊗[O] exists_seq_lift_with_algebraic_extension O x)
      ((1 : k) ⊗ₜ[O] element_of_quadratic_representation hrep) = 0 := by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
    simp only [AlgHom.coe_toRingHom]
    rw [h_loc_12507,
      show ((1 : k) ⊗ₜ[O] generator_of_polynomial_representation hrep) = Algebra.TensorProduct.includeRight (generator_of_polynomial_representation hrep) from rfl,
      Polynomial.aeval_algHom_apply, ← quadratic_generator_sq hrep h2, map_pow]
    rfl
  let h_loc_7724 : AdjoinRoot (inv_height_bound_iff_mul_mem A) →ₐ[k] k ⊗[O] exists_seq_lift_with_algebraic_extension O x :=
    AdjoinRoot.liftAlgHom (inv_height_bound_iff_mul_mem A) (aeval ((1 : k) ⊗ₜ[O] generator_of_polynomial_representation hrep)) ((1 : k) ⊗ₜ[O] element_of_quadratic_representation hrep)
      h_loc_20096
  have e : h_loc_7724.comp Ψ = AlgHom.id k _ := by
    apply Algebra.TensorProduct.ext (Subsingleton.elim _ _)
    apply hom_ext_on_generator hrep
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply]
      rw [show Ψ ((1 : k) ⊗ₜ[O] element_of_quadratic_representation hrep) = h_loc_17119 (element_of_quadratic_representation hrep) by simp [Ψ]]
      rw [show h_loc_17119 (element_of_quadratic_representation hrep) = AdjoinRoot.root (inv_height_bound_iff_mul_mem A) by
        simp only [h_loc_17119]; rw [quadratic_representation_eq_aeval hrep, lift_aeval_eq]; simp]
      simp [h_loc_7724]
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply]
      rw [show Ψ ((1 : k) ⊗ₜ[O] generator_of_polynomial_representation hrep) = h_loc_17119 (generator_of_polynomial_representation hrep) by simp [Ψ]]
      rw [show h_loc_17119 (generator_of_polynomial_representation hrep) = AdjoinRoot.of (inv_height_bound_iff_mul_mem A) Polynomial.X by
        simp only [h_loc_17119]; rw [generator_representation_eq_aeval hrep, lift_aeval_eq]; simp]
      simp [h_loc_7724]
  refine isReduced_of_injective Ψ (fun s t h => ?_)
  have := congrArg h_loc_7724 h
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, e] at this

end Red

end valuation_extension_result

theorem valuation_extension_result : valued_subfield_condition_18 := by
  intro blo_104 h_le_487 F K _ _ _ O _ x y a h2u hd hsq hn hU
  have hrep := fun z => h_le_487 F K O x y a h2u hd hsq z
  obtain ⟨hx, hadj, hy2, hy⟩ := hd
  obtain ⟨δ, hδ⟩ := blo_104 O (exists_seq_lift_with_algebraic_extension O x) 1 (valuation_extension_result.mem_valuation_subring_of_monic hrep hx hy hy2)
  have prime_measure_eq_3 : ∀ p, δ (MvPolynomial.aeval (valuation_extension_result.val hrep) p) =
      MvPolynomial.aeval (valuation_extension_result.val hrep)
        (w_arith.SmoothCurve_1.auxiliary_polynomial_transform (fun _ : Fin 1 => valuation_extension_result.rel a) p) := hδ
  refine ⟨valuation_extension_result.fin hrep, valuation_extension_result.exists_valuation_extension_adjoin hrep hadj,
    fun k _ _ => valuation_extension_result.dist_le_of_rare_residue_error hrep hx hy hy2 h2u hn k, δ, ?_, ⟨1, _, hδ⟩, ?_,
    fun k _ _ => valuation_extension_result.poi_100 hrep hx hy hy2 prime_measure_eq_3 h2u k⟩
  · intro h
    obtain ⟨u, hu⟩ := h2u
    have h0 : (2 : exists_seq_lift_with_algebraic_extension O x) * valuation_extension_result.element_of_quadratic_representation hrep = 0 := by
      have := valuation_extension_result.delta_eq_neg_twice hrep prime_measure_eq_3
      rw [h, Derivation.zero_apply] at this
      simpa using this.symm
    have hinv : algebraMap O (exists_seq_lift_with_algebraic_extension O x) (u⁻¹ : Oˣ) * 2 = 1 := by
      rw [← map_ofNat (algebraMap O (exists_seq_lift_with_algebraic_extension O x)) 2, ← map_mul, ← hu, Units.inv_mul, map_one]
    have hz : valuation_extension_result.element_of_quadratic_representation hrep = 0 := by
      calc valuation_extension_result.element_of_quadratic_representation hrep
          = (algebraMap O (exists_seq_lift_with_algebraic_extension O x) (u⁻¹ : Oˣ) * 2) * valuation_extension_result.element_of_quadratic_representation hrep := by
            rw [hinv, one_mul]
        _ = algebraMap O (exists_seq_lift_with_algebraic_extension O x) (u⁻¹ : Oˣ) * (2 * valuation_extension_result.element_of_quadratic_representation hrep) := by ring
        _ = 0 := by rw [h0, mul_zero]
    apply hy
    have : y = 0 := congrArg Subtype.val hz
    rw [this]
    exact zero_mem _
  · unfold w_arith.SmoothCurve_1.mordell_derivation_hypothesis
    rw [valuation_extension_result.filtration_eq_span hrep prime_measure_eq_3 h2u]
    exact valuation_extension_result.exists_local_derivation hrep hx hy hy2 hU

end w_arith.ValuedFieldExtensions_5.EquivariantVectorCovectorFamily
