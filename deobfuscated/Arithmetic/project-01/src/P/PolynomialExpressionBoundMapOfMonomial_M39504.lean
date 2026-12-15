import P.AnalyticLocalSection_M94713
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

noncomputable section
namespace ProjectiveVarieties_1.F.PolynomialValuation_3
open MvPolynomial
open Matrix hiding map
variable {N : ℕ}

section
variable {A B : Type} [CommRing A] [CommRing B]
def polynomial_expression_bound_map_of_monomials (a : Fin N → A) : is_polynomial_map N A := ∑ j, C (a j) * X j
theorem padic_approximation_bound (i : Fin N) : (1 : Matrix (Fin N) (Fin N) A) i = Pi.single i 1 := _root_.funext fun j => by rw [one_apply, Pi.single_apply, if_congr eq_comm rfl rfl]
theorem linear_generator_homogeneous (a : Fin N → A) : (polynomial_expression_bound_map_of_monomials a).IsHomogeneous 1 := .sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ j
theorem generators_add_eq_box (a b : Fin N → A) : polynomial_expression_bound_map_of_monomials (a + b) = polynomial_expression_bound_map_of_monomials a + polynomial_expression_bound_map_of_monomials b := by simp [polynomial_expression_bound_map_of_monomials, add_mul, Finset.sum_add_distrib]
theorem linear_fraction_generators_smul (c : A) (a : Fin N → A) : polynomial_expression_bound_map_of_monomials (c • a) = C c * polynomial_expression_bound_map_of_monomials a := by simp [polynomial_expression_bound_map_of_monomials, Finset.mul_sum, mul_assoc]
theorem eval_even_forms_eq_residue_family (l : Fin N) : polynomial_expression_bound_map_of_monomials (Pi.single l (1 : A)) = X l := by simp [polynomial_expression_bound_map_of_monomials, Pi.single_apply, apply_ite C]
theorem map_linear_fraction_generators_1 (φ : A →+* B) (a : Fin N → A) : map φ (polynomial_expression_bound_map_of_monomials a) = polynomial_expression_bound_map_of_monomials fun i => φ (a i) := by simp [polynomial_expression_bound_map_of_monomials]
theorem linear_form_coeff_single (a : Fin N → A) (i : Fin N) : eval (Pi.single i 1) (polynomial_expression_bound_map_of_monomials a) = a i := by simp [polynomial_expression_bound_map_of_monomials, Pi.single_apply]
theorem linear_generators_vec_mul (H : Matrix (Fin N) (Fin N) A) (a : Fin N → A) : aeval (fun i => polynomial_expression_bound_map_of_monomials (H i)) (polynomial_expression_bound_map_of_monomials a) = polynomial_expression_bound_map_of_monomials (a ᵥ* H) := by
  simp only [polynomial_expression_bound_map_of_monomials, map_sum, map_mul, algHom_C, algebraMap_eq, aeval_X, vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem commute_adjoin_of_commute_pow {a : is_polynomial_map N A} {e : ℕ} (h : a.IsHomogeneous e) (m : ℕ) (f : is_polynomial_map N A) : homogeneousComponent (e + m) (a * f) = a * homogeneousComponent m f := by
  induction f using induction_on' with
  | monomial d c =>
    rw [homogeneousComponent_of_mem (h.mul (isHomogeneous_monomial c rfl)), homogeneousComponent_of_mem (isHomogeneous_monomial c rfl)]
    simp only [add_right_inj, mul_ite, mul_zero]
  | add p q u v => rw [mul_add, map_add, map_add, mul_add, u, v]
theorem is_unit_of_matrix_base_change (φ : A →+* B) (m : ℕ) (f : is_polynomial_map N A) : map φ (homogeneousComponent m f) = homogeneousComponent m (map φ f) := MvPolynomial.ext _ _ fun d => by
  simp only [coeff_map, coeff_homogeneousComponent, apply_ite φ, map_zero]
theorem homogeneous_component_eq_self_1 {f : is_polynomial_map N A} {m : ℕ} (h : f.IsHomogeneous m) : homogeneousComponent m f = f := (homogeneousComponent_of_mem h).trans (if_pos rfl)
theorem adjoin_generator_comparison (g : GL (Fin N) A) {I : Ideal (is_polynomial_map N A)} {f : is_polynomial_map N A} (h : f ∈ move g I) : aeval (fun i => polynomial_expression_bound_map_of_monomials ((g⁻¹).val i)) f ∈ I := by
  rw [move] at h
  refine Ideal.mem_comap.1 ((Ideal.span_le (I := I.comap (aeval fun i => polynomial_expression_bound_map_of_monomials ((g⁻¹).val i) : is_polynomial_map N A →ₐ[A] is_polynomial_map N A))).2 ?_ h)
  rintro _ ⟨p, m, rfl⟩
  have e : (aeval fun i => polynomial_expression_bound_map_of_monomials ((g⁻¹).val i) : is_polynomial_map N A →ₐ[A] is_polynomial_map N A).comp (aeval fun i => polynomial_expression_bound_map_of_monomials (g.val i)) = AlgHom.id A _ := algHom_ext fun i => by
    rw [AlgHom.comp_apply, aeval_X, linear_generators_vec_mul, show g.val i ᵥ* (g⁻¹).val = Pi.single i 1 from (congrFun g.mul_inv i).trans (padic_approximation_bound i), eval_even_forms_eq_residue_family, AlgHom.id_apply]
  have e2 := DFunLike.congr_fun e p
  rw [AlgHom.comp_apply, AlgHom.id_apply] at e2
  rw [SetLike.mem_coe, Ideal.mem_comap, show SmoothHypersurfaces_1.subst g.val p = aeval (fun i => polynomial_expression_bound_map_of_monomials (g.val i)) p by simp only [SmoothHypersurfaces_1.subst, polynomial_expression_bound_map_of_monomials], e2]
  exact m
end

variable {K : Type} [Field K] (O : ValuationSubring K) (I : Ideal (is_polynomial_map N K))
def BoundedProductRing (m : ℕ) (F : is_polynomial_map N K) : Prop := ∀ l, ∃ (e : ℕ) (f : is_polynomial_map N O), f.IsHomogeneous (e + m) ∧ X l ^ e * F - map O.subtype f ∈ I
variable {O I}
theorem BoundedProductRing.reindex_bounded_family {m : ℕ} {f : is_polynomial_map N O} (h : f.IsHomogeneous m) : BoundedProductRing O I m (map O.subtype f) := fun _ => ⟨0, f, by rwa [zero_add], by simp⟩
theorem BoundedProductRing.add {m : ℕ} {F G : is_polynomial_map N K} (a : BoundedProductRing O I m F) (b : BoundedProductRing O I m G) : BoundedProductRing O I m (F + G) := fun l => by
  obtain ⟨e, f, p, q⟩ := a l
  obtain ⟨e', f', p', q'⟩ := b l
  refine ⟨e + e', X l ^ e' * f + X l ^ e * f', .add (by convert (isHomogeneous_X_pow l e').mul p using 1; ring) (by convert (isHomogeneous_X_pow l e).mul p' using 1; ring), ?_⟩
  convert I.add_mem (I.mul_mem_left (X l ^ e') q) (I.mul_mem_left (X l ^ e) q') using 1
  simp only [map_add, map_mul, map_pow, map_X]
  ring
theorem BoundedProductRing.mul {m m' : ℕ} {F G : is_polynomial_map N K} (a : BoundedProductRing O I m F) (b : BoundedProductRing O I m' G) : BoundedProductRing O I (m + m') (F * G) := fun l => by
  obtain ⟨e, f, p, q⟩ := a l
  obtain ⟨e', f', p', q'⟩ := b l
  refine ⟨e + e', f * f', by convert p.mul p' using 1; ring, ?_⟩
  convert I.add_mem (I.mul_mem_left (X l ^ e' * G) q) (I.mul_mem_left (map O.subtype f) q') using 1
  rw [map_mul]
  ring
theorem BoundedProductRing.C (c : O) : BoundedProductRing O I 0 (C c.1) := (map_C O.subtype c : map O.subtype (MvPolynomial.C c : is_polynomial_map N O) = _) ▸ BoundedProductRing.reindex_bounded_family (isHomogeneous_C _ c)
theorem BoundedProductRing.exists_bounded_local_ideal_expansion (m : ℕ) : BoundedProductRing O I m 0 := by simpa using BoundedProductRing.reindex_bounded_family (I := I) (isHomogeneous_zero (Fin N) O m)
theorem BoundedProductRing.comp {y : Fin N → is_polynomial_map N K} (h : ∀ i, (y i).IsHomogeneous 1 ∧ BoundedProductRing O I 1 (y i)) (m : ℕ) (f : is_polynomial_map N O) : BoundedProductRing O I m (homogeneousComponent m (aeval y (map O.subtype f))) := by
  let S : Submonoid (is_polynomial_map N K) := ⟨⟨{F | ∃ m, F.IsHomogeneous m ∧ BoundedProductRing O I m F}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.mul c, b.mul d⟩⟩, 0, isHomogeneous_one _ _, BoundedProductRing.C 1⟩
  induction f using induction_on' with
  | monomial d c =>
    obtain ⟨k, a, b⟩ : aeval y (map O.subtype (monomial d c)) ∈ S := by
      rw [map_monomial, aeval_monomial]
      exact S.mul_mem ⟨0, isHomogeneous_C _ _, BoundedProductRing.C c⟩ (S.prod_mem fun i _ => S.pow_mem ⟨1, h i⟩ _)
    rw [homogeneousComponent_of_mem a]
    split_ifs with z
    exacts [z ▸ b, .exists_bounded_local_ideal_expansion m]
  | add p q u v => rw [map_add, map_add, map_add]; exact u.add v

theorem weighted_sum_on_count_fibre {π : O} (hom : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) {f : is_polynomial_map N O} (h : f ∈ I.comap (map O.subtype) ⊔ Ideal.span {C π}) (m : ℕ) :
    ∃ j c, map O.subtype j ∈ I ∧ j.IsHomogeneous m ∧ homogeneousComponent m f = j + C π * c := by
  obtain ⟨j, a, _, b, rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 b
  exact ⟨_, _, by rw [is_unit_of_matrix_base_change]; exact hom _ a m, homogeneousComponent_isHomogeneous m j, by rw [map_add, homogeneousComponent_C_mul]⟩

theorem bound [IsDiscreteValuationRing O] {π : O} (pi : Irreducible π) (hom : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) (padic_value_prime_zpow : ∀ f ∈ I, f.IsHomogeneous 1 → f = 0) {l : Fin N} {j₀ : ℕ}
    (polynomial_index_of_pair : ∀ (f : is_polynomial_map N O) (e j : ℕ), f.IsHomogeneous 1 → f ∉ I.comap (map O.subtype) ⊔ Ideal.span {C π} → X l ^ e * f ∈ I.comap (map O.subtype) ⊔ Ideal.span {C π ^ j} → j ≤ j₀)
    {a : Fin N → K} (h : BoundedProductRing O I 1 (polynomial_expression_bound_map_of_monomials a)) (i : Fin N) : π.1 ^ j₀ * a i ∈ O := by
  haveI : Nonempty (Fin N) := ⟨i⟩
  obtain ⟨k, homogeneous_relation_matrix⟩ := Finite.exists_max fun i => O.valuation (a i)
  choose b hb using fun i => (O.valuation_le_iff _ _).1 (homogeneous_relation_matrix i)
  by_cases z : a k ∈ O
  · exact mul_mem (pow_mem π.2 _) (hb i ▸ mul_mem (b i).2 z)
  have a0 : a k ≠ 0 := fun q => z (q ▸ zero_mem O)
  obtain ⟨c, aeval_tower_eq_eval_map⟩ : ∃ c : O, c.1 * a k = 1 := ⟨⟨_, (O.mem_or_inv_mem _).resolve_left z⟩, inv_mul_cancel₀ a0⟩
  obtain ⟨j, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := c) (fun q => by simp [q] at aeval_tower_eq_eval_map) pi
  obtain ⟨e, f, -, q⟩ := h l
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (polynomial_index_of_pair (polynomial_expression_bound_map_of_monomials b) e j (linear_generator_homogeneous b) (fun m => by
    obtain ⟨t, s, p1, p2, projection_eq_of_bracket_eq_zero⟩ := weighted_sum_on_count_fibre hom m 1
    rw [homogeneous_component_eq_self_1 (linear_generator_homogeneous b), map_injective _ O.subtype_injective ((padic_value_prime_zpow _ p1 (p2.map _)).trans (map_zero _).symm), zero_add] at projection_eq_of_bracket_eq_zero
    have := congrArg (eval (Pi.single k 1)) projection_eq_of_bracket_eq_zero
    rw [linear_form_coeff_single, map_mul, eval_C, show b k = 1 from Subtype.ext ((mul_eq_right₀ a0).1 (hb k))] at this
    exact pi.not_isUnit (IsUnit.of_mul_eq_one _ this.symm))
    (Submodule.mem_sup.2 ⟨X l ^ e * polynomial_expression_bound_map_of_monomials b - C (u.1 * π ^ j) * f, by
      rw [Ideal.mem_comap, map_sub, map_mul, map_mul, map_pow, map_X, map_C, map_linear_fraction_generators_1, show (fun i => O.subtype (b i)) = (u.1 * π ^ j).1 • a from _root_.funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, ← hb i, mul_left_comm, aeval_tower_eq_eval_map, mul_one]; rfl, linear_fraction_generators_smul, mul_left_comm]
      exact (mul_sub _ _ _ : C (u.1 * π ^ j).1 * (_ - _) = _) ▸ I.mul_mem_left _ q,
      _, Ideal.mul_mem_right f _ (Ideal.mem_span_singleton'.2 ⟨C u.1, by rw [map_mul, map_pow]⟩), sub_add_cancel _ _⟩))
  have w : (u⁻¹.1.1 : K) * u.1.1 = 1 := congrArg Subtype.val u.inv_mul
  rw [show π.1 ^ (j + r) * a i = π.1 ^ r * (b i * u⁻¹.1.1) by
    push_cast at aeval_tower_eq_eval_map
    rw [← hb i]
    linear_combination (π.1 ^ r * b i * u⁻¹.1.1) * aeval_tower_eq_eval_map - (π.1 ^ (j + r) * b i * a k) * w]
  exact mul_mem (pow_mem π.2 _) (mul_mem (b i).2 u⁻¹.1.2)

theorem exists_integer_basis_of_coeff_bound [IsDiscreteValuationRing O] {t : K} (t0 : t ≠ 0) (h : ∀ a, BoundedProductRing O I 1 (polynomial_expression_bound_map_of_monomials a) → ∀ i, t * a i ∈ O) : ∃ g : GL (Fin N) K, (∀ i j, g.val i j ∈ O) ∧ (∀ i, BoundedProductRing O I 1 (polynomial_expression_bound_map_of_monomials ((g⁻¹).val i))) ∧
    ∀ a, BoundedProductRing O I 1 (polynomial_expression_bound_map_of_monomials (a ᵥ* (g⁻¹).val)) → ∀ i, a i ∈ O := by
  let Λ : Submodule O (Fin N → K) := ⟨⟨⟨{a | BoundedProductRing O I 1 (polynomial_expression_bound_map_of_monomials a)}, fun {x y} a b => (congrArg (BoundedProductRing O I 1) (generators_add_eq_box x y)).mpr (BoundedProductRing.add a b)⟩, by simpa [polynomial_expression_bound_map_of_monomials] using BoundedProductRing.exists_bounded_local_ideal_expansion 1⟩,
    fun c a p => (congrArg (BoundedProductRing O I 1) (linear_fraction_generators_smul c.1 a)).mpr ((BoundedProductRing.C c).mul p)⟩
  have e : ∀ i, Pi.single i 1 ∈ Λ := fun i => (congrArg (BoundedProductRing O I 1) ((eval_even_forms_eq_residue_family i).trans (map_X O.subtype i).symm)).mpr (.reindex_bounded_family (isHomogeneous_X _ i))
  haveI : Submodule.IsLattice K Λ := ⟨(Submodule.fg_span (Set.finite_range fun i => (Pi.single i t⁻¹ : Fin N → K))).of_le fun a p =>
      (Submodule.mem_span_range_iff_exists_fun O).2 ⟨fun i => ⟨_, h a p i⟩, _root_.funext fun j => by
        simpa [Finset.sum_apply, Pi.single_apply, Algebra.smul_def] using (mul_right_comm t (a j) t⁻¹).trans (by rw [mul_inv_cancel₀ t0, one_mul])⟩,
    top_unique ((Pi.basisFun K _).span_eq.ge.trans (Submodule.span_mono (Set.range_subset_iff.2 fun i => (Pi.basisFun_apply K _ i).symm ▸ e i)))⟩
  let b := Module.finBasisOfFinrankEq O Λ ((Submodule.IsLattice.finrank_of_pi K Λ).trans (Fintype.card_fin N))
  have r : ∀ a : Λ, (fun i => (b.repr a i).1) ᵥ* (of fun i => (b i).1) = a.1 := fun a => by
    rw [vecMul_eq_sum, ← congrArg Subtype.val (b.sum_repr a), Submodule.coe_sum]
    rfl
  have o : (of fun i j => (b.repr ⟨_, e i⟩ j).1) * (of fun i => (b i).1) = 1 := _root_.funext fun i => (r ⟨_, e i⟩).trans (padic_approximation_bound i).symm
  refine ⟨⟨_, _, o, mul_eq_one_comm.1 o⟩, fun i j => Subtype.prop _, fun i => (b i).2, fun a p i => ?_⟩
  have := congrArg (· ᵥ* of fun i j => (b.repr ⟨_, e i⟩ j).1) (r ⟨a ᵥ* of fun i => (b i).1, p⟩)
  simp only [vecMul_vecMul, mul_eq_one_comm.1 o, vecMul_one] at this
  exact congrFun this i ▸ Subtype.prop _

theorem exists_prime_le_of_derivative_det_not_mem {π : O} (h_loc_21154 : π.1 ≠ 0) (hom : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) {g : GL (Fin N) K} (gi : ∀ i j, g.val i j ∈ O) (transfer_invariant_valuation_predicate : ∀ i, BoundedProductRing O I 1 (polynomial_expression_bound_map_of_monomials ((g⁻¹).val i)))
    {a : Fin N → O} (h : IsSaturated_1 ((move g I).comap (map O.subtype) ⊔ Ideal.span {C π}) (polynomial_expression_bound_map_of_monomials a)) : BoundedProductRing O I 1 (polynomial_expression_bound_map_of_monomials ((π.1⁻¹ • fun i => (a i).1) ᵥ* (g⁻¹).val)) := fun l => by
  obtain ⟨r, m⟩ : polynomial_expression_bound_map_of_monomials (fun j => (⟨_, gi l j⟩ : O)) ∈ (((move g I).comap (map O.subtype) ⊔ Ideal.span {C π}).colon {polynomial_expression_bound_map_of_monomials a}).radical :=
    sum_mem fun j _ => Ideal.mul_mem_left _ _ ((h j).imp fun e q => Submodule.mem_colon_singleton.2 q)
  obtain ⟨j, p, _, q, s⟩ := Submodule.mem_sup.1 (Submodule.mem_colon_singleton.1 m)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 q
  have k := hom _ (adjoin_generator_comparison g p) (r + 1)
  rw [eq_sub_of_add_eq s, smul_eq_mul] at k
  simp only [map_sub, map_mul, map_pow, map_linear_fraction_generators_1, linear_generators_vec_mul, map_C, algHom_C, algebraMap_eq, homogeneousComponent_C_mul] at k
  rw [show (fun j => O.subtype ⟨_, gi l j⟩) ᵥ* (g⁻¹).val = Pi.single l 1 from (congrFun g.mul_inv l).trans (padic_approximation_bound l), eval_even_forms_eq_residue_family, homogeneous_component_eq_self_1 ((isHomogeneous_X_pow l r).mul (linear_generator_homogeneous _))] at k
  obtain ⟨e, f, u, v⟩ := BoundedProductRing.comp (fun i => ⟨linear_generator_homogeneous _, transfer_invariant_valuation_predicate i⟩) (r + 1) c l
  refine ⟨e + r, f, u, ?_⟩
  have w : (C π.1⁻¹ : is_polynomial_map N K) * C (O.subtype π) = 1 := by rw [← map_mul]; exact (congrArg C (inv_mul_cancel₀ h_loc_21154)).trans C_1
  convert I.add_mem (I.mul_mem_left (C π.1⁻¹ * X l ^ e) k) v using 1
  rw [smul_vecMul, linear_fraction_generators_smul, show (fun i => O.subtype (a i)) = fun i => (a i).1 from rfl]
  linear_combination (X l ^ e * homogeneousComponent (r + 1) (aeval (fun i => polynomial_expression_bound_map_of_monomials ((g⁻¹).val i)) (map O.subtype c))) * w

end ProjectiveVarieties_1.F.PolynomialValuation_3
