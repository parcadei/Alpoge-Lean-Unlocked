import P.ExistsResidueSpecialization_M00740
import P.MatrixComparisonOfLocalData_M50368
import P.HomogeneousIffEvalSmul_M68850
import P.ArithmeticAction_M89826
import P.ParameterIdentities_M61594

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring.differential_independence_3
open Set Function finite_scale_index.valuation_matrix_subring.P finite_scale_index.exists_large_orbit_image_subset
open MvPolynomial (aeval X)
open valuation_polynomial_data_1 (Alg_100 CompatibleLevelOperators ProjectiveRealization Is)
open Algebra (adjoin)
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {n : ℕ} {x : T.X} {f g : T.R} {ι κ : Type}

scoped instance : Algebra Alg_100 T.F := (algebraic_numbers_map T).toAlgebra
scoped instance : CharZero T.F := charZero_of_injective_algebraMap (algebraMap Alg_100 T.F).injective
theorem inclusion_ne_zero (h : f ≠ 0) : T.ι f ≠ 0 := (map_ne_zero_iff _ local_inclusion_injective).2 h
def evaluation_hom_condition (z : T.R) (δ : T.R →ₐ[Alg_100] T.F) : Prop := ∀ j f, T.ideal_tuple_condition j f → T.φ (δ f) = T.ι f / T.ι z ^ j
theorem is_homogeneous_det_1 (h : T.ideal_tuple_condition 1 g) : ∃ δ, evaluation_hom_condition g δ := by
  have e : ∀ j f, T.ideal_tuple_condition j f → (Polynomial.eval₂RingHom T.ι (T.ι g)⁻¹).comp T.recursive_weight_bound.toRingHom f = T.ι f / T.ι g ^ j := fun j f a =>
    (congrArg (Polynomial.eval₂ _ _) (CompatibleLevelOperators.weight_eq_monomial a)).trans (by rw [Polynomial.eval₂_monomial, inv_pow, div_eq_mul_inv])
  obtain ⟨δ, p⟩ := factorial_mem_prime_of_log_norm_bound T.φ.injective ((Polynomial.eval₂RingHom T.ι (T.ι g)⁻¹).comp T.recursive_weight_bound.toRingHom) fun f => by
    obtain ⟨N, a, b, rfl⟩ := T.transfer_invariant_valuation_predicate f
    rw [map_sum]
    exact sum_mem fun j _ => (T.mem_range_iff_exists_quotient _).2 ⟨j, _, _, b j, one_mul j ▸ CompatibleLevelOperators.total_degree_pow_le_of_mul_le h j, by rw [e j _ (b j), map_pow]⟩
  exact ⟨⟨δ, fun q => T.φ.injective (((p _).trans (e 0 _ (algebra_map_mem_level_zero q))).trans
    (Eq.trans (by rw [pow_zero, div_one]) (map_algebraic_numbers q).symm))⟩,
    fun j f a => (p f).trans (e j f a)⟩
theorem eval_weighted_constraint (A : Subgroup T.G) (x : T.X) (q : Alg_100) : Val A x (algebraMap Alg_100 T.F q) q :=
  ⟨0, _, fun g _ => (T.ρ g).commutes q, 1, one_mem_fixed, algebra_map_mem_level_zero _, ideal_tuple_one_1, by simp, by
    rw [map_one, mul_one]; exact map_algebraic_numbers q, by simp⟩
theorem exists_integral_fraction_of_valuation_le_one {A : Subgroup T.G} {a z} (s : ℂˣ) : Val A x a z → Val A (s • x) a z := fun ⟨j, f, a, g, b, c, d, e, p, q⟩ =>
  ⟨j, f, a, g, b, c, d, (d s x).trans_ne (mul_ne_zero (pow_ne_zero _ s.ne_zero) e), p, by
    rw [homogeneous_iff_eval_smul.1 c, homogeneous_iff_eval_smul.1 d, ← q, mul_left_comm]⟩
theorem eval_denominator_ne_zero {a z} (h : Val ⊥ x a z) (symmetric_shear_conjugation : g ≠ 0) (e : T.φ a = T.ι f / T.ι g) (p : T.ev x f ≠ 0) : T.ev x g ≠ 0 := by
  obtain ⟨j, f', -, g', -, -, -, q, r, -⟩ := h
  rw [e, div_mul_eq_mul_div, div_eq_iff (inclusion_ne_zero symmetric_shear_conjugation), ← map_mul, ← map_mul] at r
  exact right_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne (local_inclusion_injective r ▸ (map_mul _ _ _).trans_ne (mul_ne_zero p q)))

variable (m) in
def Isr_100 (f g : T.R) : Prop := ∃ k, ∃ q ∈ adjoin Alg_100 (range m.z), g ^ k = f * q
theorem finite_type_countable_fibre_relations (i : m.κ) : m.z i ∈ adjoin Alg_100 (range m.z) := Algebra.subset_adjoin ⟨i, rfl⟩
theorem Isr_100.witt_filtration_finset_prod {s : Finset ι} {f : ι → T.R} (h : ∀ i ∈ s, Isr_100 m (f i) g) : Isr_100 m (∏ i ∈ s, f i) g :=
  Finset.prod_induction f (Isr_100 m · g) (fun _ _ ⟨k, q, a, b⟩ ⟨k', q', a', b'⟩ =>
    ⟨k + k', _, mul_mem a a', by rw [pow_add, b, b', mul_mul_mul_comm]⟩) ⟨0, 1, one_mem _, by simp⟩ h
theorem Isr_100.trans {u : T.R} : Isr_100 m f g → Isr_100 m g u → Isr_100 m f u := fun ⟨k, _, a, b⟩ ⟨k', _, a', b'⟩ =>
  ⟨k' * k, _, mul_mem a (pow_mem a' k), by rw [pow_mul, b', mul_pow, b, mul_assoc]⟩
theorem relative_derivation_prod_factor {s : Finset ι} {f : ι → T.R} (h : ∀ i, f i ∈ adjoin Alg_100 (range m.z)) {i : ι} (p : i ∈ s) :
    Isr_100 m (f i) (∏ i ∈ s, f i) := by
  classical
  exact ⟨1, _, prod_mem fun i _ => h i, by rw [pow_one, Finset.mul_prod_erase _ _ p]⟩

theorem exists_bounded_eliminant_of_invariant_family {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {o : ProjectiveRealization T D} {ε : m.κ ≃ Fin (C.r 3)} (is : Is o 1 C 3 m) (li : scaled_measure_family.ParameterIdentities C o m ε) :
    (∀ c ∈ m.χ, ∃ A ∈ C.𝒯 3, ∀ l ∈ A, Isr_100 m (m.z (ε.symm l)) (m.compare_compatible_matrix_images c)) ∧
      ∀ A ∈ C.𝒯 3, ∀ i, ∃ c ∈ m.χ, Isr_100 m (m.compare_compatible_matrix_images c) (∏ l ∈ insert i A, m.z (ε.symm l)) := by
  classical
  obtain ⟨a, e, v1, v2, v3⟩ := is.exists_veronese_factorization
  obtain ⟨-, b, hb⟩ := li
  have rel : ∀ i, m.z i ^ (a + 2) = m.z (e.symm fun _ => ε i) * ∏ j, m.z (ε.symm (e i j)) := fun i => CompatibleLevelOperators.eq_of_agree_on_eigenvectors fun x => by
    obtain ⟨s, p⟩ := v1 x
    obtain ⟨t, q⟩ := (o.im.2 _ _).1 (o.sc _ (projection_mem o x)).1
    have r : ∀ i, T.ev x (m.z i) = t * b * C.θ 3 (o.pr x) (ε i) := fun i => (congrArg (T.ev · _) q).trans (by
      rw [homogeneous_iff_eval_smul.1 (m.map_zeta_ratio_inv_action i), hb _ (projection_mem o x), pow_one, mul_assoc])
    rw [show integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials 1 (o.pr x) = o.pr x from (congrArg (Matrix.mulVec · _) L.trace_ratio_one).trans (Matrix.one_mulVec _)] at p
    rw [pow_succ, map_mul, map_pow, map_mul, map_prod, p (e.symm _), congrArg₂ (· ^ (a + 1) * ·) (r i) (p i)]
    simp only [r, Equiv.apply_symm_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    ring
  refine ⟨fun c h => ((v3 c).1 h).2.imp fun A h => ⟨h.1, fun l p => ?_⟩, fun A h i => ⟨.single (e.symm fun _ => i) (m.e - A.card) +
    ∑ l ∈ A, .single (e.symm fun _ => l) 1, (v3 _).2 ⟨by
      simp only [map_add, map_sum, Finsupp.degree_single, Finset.sum_const, smul_eq_mul, mul_one, Nat.sub_add_cancel (v2 A h)],
      A, h, fun l p => ⟨e.symm fun _ => l,
      Finsupp.mem_support_iff.2 (Nat.pos_iff_ne_zero.1 (Nat.add_pos_right _ ?_)), 0, by simp⟩⟩, Isr_100.witt_filtration_finset_prod fun k p => ?_⟩⟩
  · obtain ⟨i, q, j, rfl⟩ := h.2 l p
    exact ((relative_derivation_prod_factor (f := fun j => m.z (ε.symm (e i j))) (fun _ => finite_type_countable_fibre_relations _) (Finset.mem_univ j)).trans
      ⟨_, _, finite_type_countable_fibre_relations _, (rel i).trans (mul_comm _ _)⟩).trans (Isr_100.trans ⟨1, _, pow_mem (finite_type_countable_fibre_relations i) (c i - 1), by
        rw [pow_one, mul_pow_sub_one (Finsupp.mem_support_iff.1 q)]⟩ (relative_derivation_prod_factor (fun i => pow_mem (finite_type_countable_fibre_relations i) (c i)) q))
  · rw [Finsupp.finset_sum_apply]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨l, p, by simp⟩
  · obtain ⟨l, q, rfl⟩ : ∃ l ∈ insert i A, k = e.symm fun _ => l := by
      by_contra! z
      rw [Finset.forall_mem_insert] at z
      exact Finsupp.mem_support_iff.1 p (by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne z.1, Finsupp.finset_sum_apply,
          Finset.sum_eq_zero fun l q => Finsupp.single_eq_of_ne (z.2 l q), add_zero])
    exact Isr_100.trans ⟨_, 1, one_mem _, (mul_one _).symm⟩ (Isr_100.trans ⟨_, _, prod_mem fun _ _ => finite_type_countable_fibre_relations _,
      ε.apply_symm_apply l ▸ rel (ε.symm l)⟩ (relative_derivation_prod_factor (f := fun l => m.z (ε.symm l)) (fun _ => finite_type_countable_fibre_relations _) q))
theorem exists_integral_coeff_representation (ε : m.κ ≃ κ) (h : f ∈ adjoin Alg_100 (range m.z)) : ∃ Q : MvPolynomial κ Alg_100, aeval (m.z ∘ ε.symm) Q = f :=
  adjugate_entry_mem.1 (by rwa [ε.symm.surjective.range_comp])
theorem exists_homogeneous_integral_polynomial (ε : m.κ ≃ κ) {j e : ℕ} (a : T.ideal_tuple_condition j f) (b : T.ideal_tuple_condition e g) (p : g ∈ adjoin Alg_100 (range m.z)) (h : Isr_100 m f g) :
    ∃ (k d : ℕ) (Q : MvPolynomial κ Alg_100), Q.IsHomogeneous d ∧ f * aeval (m.z ∘ ε.symm) Q = g ^ (k + 1) := by
  obtain ⟨k, q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := h
  obtain ⟨Q, hQ⟩ := exists_integral_coeff_representation ε (mul_mem bracket_quadratic_form_le p)
  have r := fun i => CompatibleLevelOperators.weight_eq_monomial ((congrArg (T.ideal_tuple_condition i) (MvPolynomial.aeval_rename ε.symm m.z (MvPolynomial.homogeneousComponent i Q))).mp
    (homogeneous_aeval_mem_grade m (MvPolynomial.homogeneousComponent_isHomogeneous i Q).rename_isHomogeneous))
  have := CompatibleLevelOperators.weight_eq_monomial (CompatibleLevelOperators.total_degree_pow_le_of_mul_le b (k + 1))
  conv_lhs at this => rw [pow_succ, definable_formula_exists_arrays, mul_assoc, ← hQ, map_mul, CompatibleLevelOperators.weight_eq_monomial a, ← Q.sum_homogeneousComponent]
  replace this := congrArg (·.coeff (e * (k + 1))) this
  simp only [map_sum, r, ← Polynomial.C_mul_X_pow_eq_monomial (a := f), mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul', Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_true] at this
  split_ifs at this
  exacts [⟨k, _, _, MvPolynomial.homogeneousComponent_isHomogeneous _ Q, this⟩,
    ⟨k, 0, 0, MvPolynomial.isHomogeneous_zero _ _ _, by rwa [map_zero]⟩,
    ⟨k, 0, 0, MvPolynomial.isHomogeneous_zero _ _ _, by rwa [map_zero]⟩]
theorem relative_derivation_multiindex_bound (ε : m.κ ≃ κ) [Fintype ι] {u b : ι → T.R} (hu : ∀ j, u j ∈ adjoin Alg_100 (range m.z)) (hb : ∀ j, b j ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ) {k : ℕ}
    (e : f ^ k = ∑ j, b j * u j) (p : g ∈ adjoin Alg_100 (range m.z)) (h : Isr_100 m f g) (r : ι → ℕ) :
    ∃ (M : ℕ) (c : ι → MvPolynomial κ Alg_100), g ^ M = ∑ j, aeval (m.z ∘ ε.symm) (c j) * u j ^ r j := by
  obtain ⟨l, q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := h
  let I : Ideal (adjoin Alg_100 (range m.z)) := .span (range fun j => ⟨u j, hu j⟩ ^ r j)
  obtain ⟨M, hM⟩ := Ideal.mem_radical_of_pow_mem (I := I) (x := ⟨g, p⟩) (m := l * k) ((congrArg (· ∈ I.radical) (Subtype.ext (by
    simp [pow_mul, definable_formula_exists_arrays, mul_pow, e]))).mp (I.radical.mul_mem_right (⟨q, bracket_quadratic_form_le⟩ ^ k) (I.radical.sum_mem (t := .univ) fun j _ =>
      I.radical.mul_mem_left ⟨_, (m.full _).1 (hb j)⟩ (b := ⟨u j, hu j⟩) ⟨r j, Ideal.subset_span ⟨j, rfl⟩⟩)))
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hM
  choose Q hQ using fun j => exists_integral_coeff_representation ε (c j).2
  exact ⟨M, Q, by simpa [hQ] using congrArg Subtype.val hc.symm⟩

variable (a : ArithmeticConvexChart m n) {δ : T.R →ₐ[Alg_100] T.F} (h : evaluation_hom_condition (m.z (a.I 0)) δ)
theorem mem_adjoin_and_derivation : a.u ∈ Subring.closure (algebraMap Alg_100 T.R '' a.cs ∪ range m.z) ∧
    ∃ c ∈ m.χ, Isr_100 m (m.z (a.I 0)) a.u ∧ Isr_100 m (m.compare_compatible_matrix_images c) a.u ∧ (a.u ≠ 0 → m.z (a.I 0) ≠ 0) := by
  obtain ⟨c, p, u, e, s⟩ := a.hu.2
  have z := fun i => Subring.subset_closure (s := algebraMap Alg_100 T.R '' a.cs ∪ range m.z) (.inr ⟨i, rfl⟩)
  have l := (Subring.closure_le (t := (adjoin Alg_100 (range m.z)).toSubring) (s := algebraMap Alg_100 T.R '' a.cs ∪ range m.z)).2 (by
    rintro _ (⟨q, -, rfl⟩ | ⟨i, rfl⟩); exacts [Subalgebra.algebraMap_mem _ q, finite_type_countable_fibre_relations i])
  have k : m.compare_compatible_matrix_images c ∈ _ := prod_mem fun i _ => pow_mem (z i) _
  exact ⟨e ▸ mul_mem (mul_mem (mul_mem (z _) (s (.inr rfl))) k) (s (.inl rfl)), c, p,
    ⟨1, _, l (mul_mem (mul_mem (s (.inr rfl)) k) (s (.inl rfl))), by rw [e]; ring⟩,
    ⟨1, _, l (mul_mem (mul_mem (z (a.I 0)) (s (.inr rfl))) (s (.inl rfl))), by rw [e]; ring⟩, fun h z => h (by simp [e, z])⟩
include h
theorem mem_closure_of_inverse_and_coordinates : a.A = .closure (insert (δ a.u)⁻¹ (algebraMap Alg_100 T.F '' a.cs ∪ range fun i => δ (m.z i))) :=
  SetLike.coe_injective (image_injective.2 T.φ.injective (congrArg (fun S : Subring T.Ω => (S : Set T.Ω)) (a.hA.trans (Eq.trans (by
    simp only [image_insert_eq, image_union, image_image, ← range_comp', map_inv₀, h _ _ a.hu.1, inv_div, fun i => h _ _ (m.map_zeta_ratio_inv_action i),
      pow_one, show ∀ q, T.φ (algebraMap Alg_100 T.F q) = _ from map_algebraic_numbers]) (T.φ.map_closure _).symm))))
theorem generated_algebra_of_prime_scaling (u0 : a.u ≠ 0) (v : ∀ f ∈ a.A, ∃ z, Val ⊥ x f z) : T.ev x a.u ≠ 0 := by
  rw [mem_closure_of_inverse_and_coordinates a h] at v
  obtain ⟨c, p, q⟩ := ((m.homogeneous_system_of_integral_extension _).1 ⟨x, rfl⟩).1
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 fun z : c = 0 => m.common_positive_degree.1.ne' ((m.common_positive_degree.2 c p).symm.trans (by simp [z]))
  exact eval_denominator_ne_zero (v _ (Subring.subset_closure (.inl rfl))).choose_spec u0 (by rw [map_inv₀, h _ _ a.hu.1, inv_div, ← map_pow])
    ((map_pow _ _ _).trans_ne (pow_ne_zero _ (eval_denominator_ne_zero (v _ (Subring.subset_closure (.inr (.inr ⟨i, rfl⟩)))).choose_spec
      ((mem_adjoin_and_derivation a).2.choose_spec.2.2.2 u0) (by rw [h _ _ (m.map_zeta_ratio_inv_action i), pow_one]) (q i r))))
omit h in
def exists_simultaneous_valuation_decomposition (δ : T.R →ₐ[Alg_100] T.F) (γ : ι → Alg_100) : ι ⊕ Option m.κ → T.F :=
  Sum.elim (algebraMap Alg_100 T.F ∘ γ) fun o => o.elim (δ a.u)⁻¹ fun i => δ (m.z i)
theorem ring1 {O : Type} [CommRing O] (j : O →+* Alg_100) {γ : ι → O} (hγ : Submodule.span ℤ (range γ) = ⊤) {N : ℕ} (is_compatible_lie_extension : 0 < N)
    (cs : ∀ q ∈ a.cs, ∃ b, j b = N * q) {S : Subring T.F} (hS : S = Adj_101 (exists_simultaneous_valuation_decomposition a δ (j ∘ γ)) N) :
    (∀ b, algebraMap Alg_100 T.F (j b) ∈ S) ∧ a.A ≤ S ∧ (∀ B : Subring T.F, a.A ≤ B →
      (∀ q, algebraMap Alg_100 T.F q ∈ S → algebraMap Alg_100 T.F q ∈ B) → S ≤ B) ∧ (∀ i, ∀ f ∈ S, a.d i f ∈ S) ∧ ∀ k, a.u ≠ 0 →
        S = .closure (range ((algebraMap Alg_100 T.F).comp j) ∪ (range fun i => δ (m.z i)) ∪ {(N : T.F)⁻¹, (N * δ a.u ^ (k + 1))⁻¹}) := by
  have n0 : (N : T.F) ≠ 0 := Nat.cast_ne_zero.2 is_compatible_lie_extension.ne'
  have w := hS ▸ mem_adjoint_orbit_approximation (exists_simultaneous_valuation_decomposition a δ (j ∘ γ)) N
  have i := hS ▸ adjoint_orbit_inv (exists_simultaneous_valuation_decomposition a δ (j ∘ γ)) N
  have s1 : ∀ b, algebraMap Alg_100 T.F (j b) ∈ S := fun b => (Submodule.span_le
    (p := (S.comap ((algebraMap Alg_100 T.F).comp j)).toAddSubgroup.toIntSubmodule)).2 (range_subset_iff.2 fun l => w (.inl l)) (hγ.ge trivial)
  have c : ∀ B : Subring T.F, (N : T.F)⁻¹ ∈ B → (∀ b, algebraMap Alg_100 T.F (j b) ∈ B) → ∀ q ∈ a.cs, algebraMap Alg_100 T.F q ∈ B :=
    fun B p r q e => let ⟨b, t⟩ := cs q e
      (congrArg (· ∈ B) (by rw [t, map_mul, map_natCast, inv_mul_cancel_left₀ n0])).mp (mul_mem p (r b))
  have s2 : a.A ≤ S := (mem_closure_of_inverse_and_coordinates a h).trans_le (Subring.closure_le.2 (insert_subset (w (.inr none))
    (union_subset (image_subset_iff.2 (c S i s1)) (range_subset_iff.2 fun l => w (.inr (some l))))))
  have mul_vec_eq_zero_of_det_ne_zero : ∀ B : Subring T.F, a.A ≤ B → (∀ q, algebraMap Alg_100 T.F q ∈ S → algebraMap Alg_100 T.F q ∈ B) → S ≤ B := fun B p q =>
    have e : algebraMap Alg_100 T.F (N : Alg_100)⁻¹ = (N : T.F)⁻¹ := by rw [map_inv₀, map_natCast]
    have r := Subring.closure_le.1 ((mem_closure_of_inverse_and_coordinates a h).ge.trans p)
    hS.trans_le (Subring.closure_le.2 (insert_subset (e ▸ q _ (e.symm ▸ i)) (range_subset_iff.2 fun
      | .inl _ => q _ (s1 _)
      | .inr none => r (.inl rfl)
      | .inr (some l) => r (.inr (.inr ⟨l, rfl⟩)))))
  refine ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero, fun l f p => (mul_vec_eq_zero_of_det_ne_zero
    { carrier := {f | f ∈ S ∧ a.d l f ∈ S}
      mul_mem' := fun p q => ⟨mul_mem p.1 q.1, by rw [Derivation.leibniz]; exact add_mem (mul_mem p.1 q.2) (mul_mem q.1 p.2)⟩
      one_mem' := ⟨one_mem _, by simp⟩
      add_mem' := fun p q => ⟨add_mem p.1 q.1, by rw [map_add]; exact add_mem p.2 q.2⟩
      zero_mem' := ⟨zero_mem _, by simp⟩
      neg_mem' := fun p => ⟨neg_mem p.1, by rw [map_neg]; exact neg_mem p.2⟩ } (fun f p => ⟨s2 p, s2 (a.st l f p)⟩)
    (fun q p => ⟨p, by rw [derivation_algebraic_eq_zero]; exact zero_mem _⟩) p).2, fun k u0 => le_antisymm ?_ (Subring.closure_le.2 (union_subset
      (union_subset (range_subset_iff.2 s1) (range_subset_iff.2 fun l => w (.inr (some l)))) (insert_subset i (singleton_subset_iff.2
        (by rw [mul_inv, ← inv_pow]; exact mul_mem i (pow_mem (w (.inr none)) _))))))⟩
  have t := Subring.subset_closure (s := range ((algebraMap Alg_100 T.F).comp j) ∪ (range fun i => δ (m.z i)) ∪
    {(N : T.F)⁻¹, (N * δ a.u ^ (k + 1))⁻¹})
  generalize Subring.closure (R := T.F) _ = B at t
  have d0 : δ a.u ≠ 0 := (map_ne_zero T.φ).1 (h _ _ a.hu.1 ▸ div_ne_zero (inclusion_ne_zero u0)
    (pow_ne_zero _ (inclusion_ne_zero ((mem_adjoin_and_derivation a).2.choose_spec.2.2.2 u0))))
  have du : δ a.u ∈ B := (Subring.closure_le (t := B.comap δ.toRingHom)).2 (union_subset (image_subset_iff.2 fun q e =>
    (congrArg (· ∈ B) (δ.commutes q)).mpr (c B (t (.inr (.inl rfl))) (fun b => t (.inl (.inl ⟨b, rfl⟩))) q e))
      (range_subset_iff.2 fun l => t (.inl (.inr ⟨l, rfl⟩)))) (mem_adjoin_and_derivation a).1
  exact hS.trans_le (Subring.closure_le.2 (insert_subset (t (.inr (.inl rfl))) (range_subset_iff.2 fun
    | .inl _ => t (.inl (.inl ⟨_, rfl⟩))
    | .inr none => (congrArg (· ∈ B) (show _ = (δ a.u)⁻¹ by field_simp; ring)).mp
        (mul_mem (t (.inr (.inr rfl))) (mul_mem (natCast_mem B N) (pow_mem du k)))
    | .inr (some l) => t (.inl (.inr ⟨l, rfl⟩)))))

end finite_scale_index.valuation_matrix_subring.differential_independence_3
