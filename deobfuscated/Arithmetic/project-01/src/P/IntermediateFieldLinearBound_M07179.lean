import P.IntermediateFieldCondition_M27866
import P.ExistsLocalIntegralOfValuationMem_M95851
import P.ValuationLeOfDifferentialComparison_M05305
import P.BoundedDegreeEvaluationComparison_M69275
import P.ExistsNonzeroMinorAndLargerVanish_M48180
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArithmeticPolynomials_5.uniform_lie_comparison
theorem quadratic_le_tower {a x : ℕ} (k : ℕ) (hk : 2 ≤ k) (h : a ≤ 65536 * ((x + 65536) * (x + 65536))) : a ≤ Q.T k x :=
  h.trans (Q.flat_local_transfer_1 2 0 (Q.Le.mul .exists_exponential_counting_parameters ((Q.Le.measure_singleton_eq_zero (Q.term_le_fibre_bound 0 _)).mul (.measure_singleton_eq_zero (Q.term_le_fibre_bound 0 _)))))
end ArithmeticPolynomials_5.uniform_lie_comparison

namespace AlgebraicCoordinates_1.K.uniform_lie_comparison
open MvPolynomial Module
open E291425 (base_field)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing Over sup_coordinate_valuation)
noncomputable section

def number_field_degree_bound_19 (B : ℕ → ℕ) : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι base_field)), 2 ≤ T → PolynomialGrowthFiltration S T →
  ∃ Ps : Finset (Ideal (MvPolynomial ι base_field)), Ps.card ≤ T ^ c ∧
    (∀ (Ω : Type) [Field Ω] [Algebra base_field Ω] (z : ι → Ω), Top S z → eval_eq_zero_of_mapped_theta_vanishing base_field z ∈ Ps) ∧ ∀ a : ι → base_field, power_series_evaluation_condition S a →
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra base_field Ω) (_ : IsAlgClosed Ω) (z : ι → Ω), Top S z ∧ eval_eq_zero_of_mapped_theta_vanishing base_field z ≤ eval_eq_zero_of_mapped_theta_vanishing base_field a
def intermediate_field_degree_bound_3 (B : ℕ → ℕ) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι base_field)) (Ω : Type) [Field Ω]
  [Algebra base_field Ω] (z : ι → Ω) (q : κ → MvPolynomial ι base_field), 2 ≤ T → PolynomialGrowthFiltration S T → Top S z → (∀ i, (q i).totalDegree ≤ T) →
  ¬ compatible_level_coordinates (fun i => aeval z (q i)) → ∃ χ : MvPolynomial κ base_field, χ ≠ 0 ∧ χ.totalDegree ≤ T ^ c ∧ aeval (fun i => aeval z (q i)) χ = 0
def intermediate_field_bound_predicate (B : ℕ → ℕ) : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι base_field)) (Ω : Type) [Field Ω]
  [Algebra base_field Ω] (z : ι → Ω), 2 ≤ T → PolynomialGrowthFiltration S T → Top S z → ∃ r : MvPolynomial ι base_field, r.totalDegree ≤ T ^ c ∧ aeval z r ≠ 0 ∧
    ∀ a : ι → base_field, power_series_evaluation_condition S a → eval a r ≠ 0 → eval_eq_zero_of_mapped_theta_vanishing base_field z ≤ eval_eq_zero_of_mapped_theta_vanishing base_field a
def number_field_generator_bound_4 (B : ℕ → ℕ) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι base_field)) (Ω : Type) [Field Ω]
  [Algebra base_field Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι base_field), 2 ≤ T → PolynomialGrowthFiltration S T → Top S z →
  (∀ i, NaturalScalarFamilyCondition base_field (z ∘ e) (z i)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ r : MvPolynomial κ base_field, r.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) r ≠ 0 ∧ (∀ i, finite_place_sum base_field (z ∘ e) (T ^ c) (aeval (z ∘ e) r * z i)) ∧
      finite_place_sum base_field (z ∘ e) (T ^ c) (aeval (z ∘ e) r / aeval z q)
def relative_extension_bound (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (BinaryPolynomial_1 N)) (Ω : Type) [Field Ω] [Algebra base_field Ω] (ξ : Fin N → Ω), 2 ≤ T →
  PolynomialGrowthFiltration S T → compatible_level_coordinates ξ → {η | Top S (Sum.elim ξ η) ∧ ∀ l, NaturalScalarFamilyCondition base_field ξ (η l)}.encard ≤ (T ^ c : ℕ)
def subfield_complexity_bound (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (BinaryPolynomial_1 N)), 2 ≤ T → PolynomialGrowthFiltration S T → ∃ q q' : scaled_corrections_mem_valuation_subring N, q ≠ 0 ∧ q' ≠ 0 ∧
  q.totalDegree ≤ T ^ c ∧ q'.totalDegree ≤ T ^ c ∧ ∀ a b : Fin N → base_field, power_series_evaluation_condition S (Sum.elim a b) → eval a q ≠ 0 → eval b q' ≠ 0 →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra base_field Ω) (_ : IsAlgClosed Ω) (ξ η : Fin N → Ω), compatible_level_coordinates ξ ∧ compatible_level_coordinates η ∧
      power_series_evaluation_condition S (Sum.elim ξ η) ∧ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim ξ η) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim a b)
def field_tower_bound (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (BinaryPolynomial_1 N)) (Φ : E291425.DifferentialLieComparison base_field N) (Ω : Type) [Field Ω] [Algebra base_field Ω]
  [IsAlgClosed Ω] (ξ η : Fin N → Ω) (E : IntermediateField base_field Ω), 2 ≤ T → PolynomialGrowthFiltration S T → den Φ η ≠ 0 →
  Top S (Sum.elim ξ (arithmeticAction_1 Φ η)) → (∀ l, ξ l ∈ E) → (∀ x ∈ E, NaturalScalarFamilyCondition base_field ξ x) →
  (∀ l, η l ∈ E ⊔ IntermediateField.adjoin base_field (Set.range (arithmeticAction_1 Φ η))) → (∃ l, ¬ NaturalScalarFamilyCondition base_field ξ (arithmeticAction_1 Φ η l)) → Φ.d ≤ T ^ c
def arithmetic_extension_bound (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (BinaryPolynomial_1 N)) (Ω : Type) [Field Ω] [Algebra base_field Ω] (ξ η : Fin N → Ω), 2 ≤ T →
  PolynomialGrowthFiltration S T → Top S (Sum.elim ξ η) → compatible_level_coordinates ξ → (∀ l, NaturalScalarFamilyCondition base_field ξ (η l)) → ∃ a : ℕ, 0 < a ∧ a ≤ T ^ c ∧ ∀ p q,
    a * (p + N).choose N ≤ finrank base_field (PolarizedPeriodData base_field ξ η p a) ∧
      finrank base_field (PolarizedPeriodData base_field ξ η p q) ≤ a * (p + (q + 1) * T ^ c + N).choose N
def uniform_intermediate_field_bound_3 (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (K : Type) [Field K] [CharZero K] (s : ℕ) (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
  2 ≤ s → (∀ i, (F i).IsHomogeneous s) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) →
  ∀ (m : ℕ) (G : MvPolynomial (Fin (N + 1)) K), s ^ c ≤ m → G.IsHomogeneous (m + s) →
    ∃ A : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K, (∀ i, (A i).IsHomogeneous m) ∧ G = ∑ i, A i * F i

section
open MvPolynomial Module Set
open E291425 (base_field)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing Over sup_coordinate_valuation)
open IntermediateField (adjoin)
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']
variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}
theorem intermediate_field_linear_bound : intermediate_field_bound_predicate (fun x => 2 * x + 2 * x) := fun ι _ => ⟨2 * Fintype.card ι + 2 * Fintype.card ι, le_rfl, fun T S Ω _ _ z hT hS hz => by
  obtain ⟨s, r, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := exists_minimal_prime_separators (top_iff_mem_minimal_primes.1 hz) (fun r => r.totalDegree ≤ T ^ (2 * Fintype.card ι)) fun Q hQ hn => by
    obtain ⟨L, _, _, _, z', rfl⟩ := ValuedFieldExtensions_6.D.exi_109 hQ.1.1
    rw [← ValuedFieldExtensions_6.spanning_family_vanishing_criterion.quadratic_annihilator_comp_alg_hom (IsScalarTower.toAlgHom base_field Ω (AlgebraicClosure Ω)) z] at hn ⊢
    exact mat_100 hT hS (top_iff_mem_minimal_primes.2 hQ) hn
  refine ⟨_, (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ s2).trans ?_), mt mem_vanishing_ideal_iff_aeval_eq_zero.2 mul_vec_eq_zero_of_det_ne_zero,
    fun a ha h => determinant_product_equations_of_pos _ (RingHom.ker_isPrime _) (Ideal.span_le.2 ha) (mt mem_vanishing_ideal_iff_aeval_eq_zero.1 h)⟩
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (card_minimal_primes_le hT hS s s1)⟩
theorem polynomial_bound_doubling : intermediate_field_degree_bound_3 (fun x => 2 * x) := fun ι κ _ _ => ⟨2 * Fintype.card ι, le_rfl, fun T S Ω _ _ z q hT hS hz hq hn => by
  classical
  obtain ⟨J, -, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := exists_filtered_section_pair (k := base_field) (fun i => aeval z (q i)) (J := ∅) algebraicIndependent_empty_type
  obtain ⟨l, hl⟩ : ∃ l, l ∉ J := by
    by_contra! h
    exact hn (derivation_coordinate_eq_sum.comp (fun a => ⟨a, h a⟩) fun _ _ e => congrArg Subtype.val e)
  obtain ⟨I, i0, ist_101, ite_101⟩ := exists_filtered_section_pair (k := base_field) (fun a : J ⊕ ι => aeval z (Sum.elim (fun j : J => q j) X a))
    (J := Finset.univ.map .inl) (algebraic_independent_iff_eval_matrix.2 (le_trans (by rw [Fintype.card_coe, Finset.card_map, Finset.card_univ]) ((algebraic_independent_iff_eval_matrix.1 derivation_coordinate_eq_sum).trans (algebraic_of_affine_coordinates fun a => parametric_polynomial_coordinate
      (fun b : Finset.univ.map (Function.Embedding.inl : J ↪ J ⊕ ι) => aeval z (Sum.elim (fun j : J => q j) X b.1))
        ⟨.inl a, by simp⟩))))
  obtain ⟨R, r1, r2, add_le_mul_add_div⟩ := polynomial_growth_of_independent_eval (by omega) hS (fun o : Option I => o.elim (q l) fun b => Sum.elim (fun j : J => q j) X b.1)
    (by
      rintro (_ | ⟨b | b, _⟩)
      exacts [hq _, hq _, (totalDegree_X b).trans_le (by omega)]) hz ist_101 fun i => by simpa using ite_101 (.inr i)
  let f : Option J → Option I := Option.map fun j => ⟨.inl j, i0 (by simp)⟩
  have group_action_of_lie_data : Function.Injective f := Option.map_injective fun _ _ e => Sum.inl_injective (congrArg Subtype.val e)
  obtain ⟨P, p1, p0⟩ : ∃ P : MvPolynomial (Option J) base_field,
      aeval (fun o : Option J => o.elim (aeval z (q l)) fun j => aeval z (q j)) P = 0 ∧ P ≠ 0 := by
    by_contra! h
    exact (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 h)).2 (deriv_eq_sub_base_value l)
  obtain ⟨R', rfl⟩ := exists_rename_eq_of_vars_subset_range R f group_action_of_lie_data fun a ha => by_contra fun n =>
    mem_vars_iff_degreeOf_ne_zero.1 ha (Nat.le_zero.1 ((degree_of_le_of_dvd ((add_le_mul_add_div (rename f P)).1 (by
      rw [aeval_rename, ← p1]; congr 2; funext o; cases o <;> rfl)) (fun e => p0 (rename_injective _ group_action_of_lie_data
        (e.trans (map_zero _).symm))) a).trans_eq (degree_of_rename_outside_range _ _ fun b e => n ⟨b, e⟩)))
  refine ⟨rename (fun o : Option I => o.elim l fun b => Sum.elim (↑) (fun _ => l) b.1) (rename f R'), fun e => r1.ne_zero ?_,
    (totalDegree_rename_le _ _).trans (r2.trans (pow_le_span_bounded_monomials hT _)), ?_⟩
  · rw [rename_rename] at e
    rw [rename_injective _ ?_ (e.trans (map_zero _).symm), map_zero]
    rintro (_ | a) (_ | b) h
    exacts [rfl, (hl ((show l = b from h) ▸ b.2)).elim, (hl ((show a = l from h) ▸ a.2)).elim, congrArg some (Subtype.ext h)]
  · rw [← (add_le_mul_add_div _).2 dvd_rfl, aeval_rename, aeval_rename, aeval_rename]
    congr 2; funext o; cases o <;> rfl⟩
theorem double_polynomial_bound : number_field_degree_bound_19 (fun x => 2 * x) := fun ι _ => ⟨2 * Fintype.card ι, le_rfl, fun T S hT hS =>
  ⟨((Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _).toFinset, card_minimal_primes_le hT hS _ (by simp),
    fun Ω _ _ z hz => (Finite.mem_toFinset _).2 (top_iff_mem_minimal_primes.1 hz), fun a ha => by
      haveI : (eval_eq_zero_of_mapped_theta_vanishing base_field a).IsPrime := RingHom.ker_isPrime _
      obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := eval_eq_zero_of_mapped_theta_vanishing base_field a) (Ideal.span_le.2 ha)
      obtain ⟨L, _, _, _, z, rfl⟩ := ValuedFieldExtensions_6.D.exi_109 hQ.1.1
      exact ⟨L, _, _, ‹_›, z, top_iff_mem_minimal_primes.2 hQ, le⟩⟩⟩
theorem linear_polynomial_bound_1 : number_field_generator_bound_4 (fun x => 2 * (2 * (x + 1))) := fun ι κ _ _ => ⟨2 * (2 * (Fintype.card ι + 1)), le_rfl, fun T S Ω _ _ z e q hT hS hz ha hq _ => by
  classical
  choose r r1 r2 add_le_mul_add_div using fun o : Option ι => exists_local_integral_of_valuation_mem hT hS hz e ha (g := o.elim q X) (a := o.elim (aeval z q)⁻¹ z)
    (by cases o; exacts [hq, (totalDegree_X _).trans_le (by omega)]) (by cases o <;> simp)
  have d : ∀ s : Finset (Option ι), (∏ o ∈ s, r o).totalDegree + T ^ (2 * Fintype.card ι) ≤ T ^ (2 * (2 * (Fintype.card ι + 1))) :=
    fun s => (Nat.add_le_add_right ((totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun o _ => r1 o)) _).trans (by
      have := s.card_le_univ
      rw [Fintype.card_option] at this
      rw [smul_eq_mul, ← Nat.succ_mul]
      exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))).trans (pow_le_span_bounded_monomials hT _))
  have h : ∀ o : Option ι, finite_place_sum base_field (z ∘ e) _ (aeval (z ∘ e) (∏ o, r o) * o.elim (aeval z q)⁻¹ z) := fun o => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ o), map_mul, mul_assoc]
    exact ((finite_place_sum_aeval _ le_rfl).mul (add_le_mul_add_div o)).mono (d _)
  exact ⟨∏ o, r o, (Nat.le_add_right _ _).trans (d _), by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun o _ => r2 o,
    fun i => h (some i), by rw [div_eq_mul_inv]; exact h none⟩⟩
theorem double_algebra_bound : relative_extension_bound (fun N => N + N) := fun N => ⟨Fintype.card (Fin N ⊕ Fin N), (by simp), fun T S Ω _ _ ξ hT hS _ => by
  refine le_trans (encard_le_encard_of_injOn (f := Sum.elim ξ) (fun _ h => ?_) fun _ _ _ _ h => funext fun l => congrFun h (.inr l))
    (symplectic_similitude_product_transport (by omega) hS (fun a => X (.inl a)) (fun a => (totalDegree_X _).trans_le (by omega)) ξ)
  exact ⟨h.1, by simp only [aeval_X, Sum.elim_inl], Sum.forall.2 ⟨parametric_polynomial_coordinate ξ, h.2⟩⟩⟩
theorem eightfold_algebra_bound : subfield_complexity_bound (fun N => 4 * (N + N)) := fun N => by
  obtain ⟨c, hcb, hc⟩ := polynomial_bound_doubling (Fin N ⊕ Fin N) (Fin N)
  refine ⟨2 * Fintype.card (Fin N ⊕ Fin N) + c, (by simp only [Fintype.card_sum, Fintype.card_fin] at hcb ⊢; omega), fun T S hT hS => ?_⟩
  have key : ∀ e : Fin N → Fin N ⊕ Fin N, ∃ q : scaled_corrections_mem_valuation_subring N, q ≠ 0 ∧ q.totalDegree ≤ T ^ (2 * Fintype.card (Fin N ⊕ Fin N) + c) ∧
      ∀ Q ∈ (Ideal.span S).minimalPrimes, rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0 := fun e => by
    have : ∀ Q ∈ (Ideal.span S).minimalPrimes, ∃ q : scaled_corrections_mem_valuation_subring N, q ≠ 0 ∧ q.totalDegree ≤ T ^ c ∧
        (rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0) := fun Q hQ => by
      obtain ⟨L, _, _, _, z, rfl⟩ := ValuedFieldExtensions_6.D.exi_109 hQ.1.1
      simp only [mem_vanishing_ideal_iff_aeval_eq_zero, aeval_rename]
      by_cases i : compatible_level_coordinates (z ∘ e)
      · exact ⟨1, one_ne_zero, by simp, fun _ => algebraicIndependent_iff.1 i⟩
      · obtain ⟨q, a, b, d⟩ := hc T S L z (fun a => X (e a)) hT hS (top_iff_mem_minimal_primes.2 hQ)
          (fun a => (totalDegree_X _).trans_le (by omega)) (by simp only [aeval_X]; exact i)
        simp only [aeval_X] at d
        exact ⟨q, a, b, fun n => (n d).elim⟩
    choose! q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using this
    have f := (Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _
    refine ⟨∏ Q ∈ f.toFinset, q Q, Finset.prod_ne_zero_iff.2 fun Q hQ => bracket_quadratic_form_le Q (f.mem_toFinset.1 hQ), (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun Q hQ => definable_formula_exists_arrays Q (f.mem_toFinset.1 hQ)).trans ?_), fun Q hQ n => eva_104 Q hQ fun m => n ?_⟩
    · rw [pow_add]; exact Nat.mul_le_mul_right _ (card_minimal_primes_le hT hS _ (by simp))
    · rw [map_prod]; exact Ideal.prod_mem _ (f.mem_toFinset.2 hQ) m
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := key .inl
  obtain ⟨q', h_loc_6458, h_loc_8733, h_loc_21143⟩ := key .inr
  refine ⟨q, q', bracket_quadratic_form_le, h_loc_6458, definable_formula_exists_arrays, h_loc_8733, fun a b h ha hb => ?_⟩
  haveI : (eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim a b)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim a b)) (Ideal.span_le.2 h)
  obtain ⟨L, _, _, _, z, rfl⟩ := ValuedFieldExtensions_6.D.exi_109 hQ.1.1
  refine ⟨L, _, _, ‹_›, z ∘ .inl, z ∘ .inr, algebraicIndependent_iff.2 fun P hP => eva_104 _ hQ (fun m => ha ?_) P ?_,
    algebraicIndependent_iff.2 fun P hP => h_loc_21143 _ hQ (fun m => hb ?_) P ?_, ?_⟩
  · have := mem_vanishing_ideal_iff_aeval_eq_zero.1 (le m)
    rwa [aeval_rename] at this
  · rwa [mem_vanishing_ideal_iff_aeval_eq_zero, aeval_rename]
  · have := mem_vanishing_ideal_iff_aeval_eq_zero.1 (le m)
    rwa [aeval_rename] at this
  · rwa [mem_vanishing_ideal_iff_aeval_eq_zero, aeval_rename]
  · rw [Sum.elim_comp_inl_inr]; exact ⟨(top_iff_mem_minimal_primes.2 hQ).1, le⟩
end

section
open MvPolynomial Module
open E291425 (base_field)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing Over sup_coordinate_valuation)
open ValuedFieldExtensions_6.D ValuedFieldExtensions_6.spanning_family_vanishing_criterion Set
open IntermediateField (adjoin subset_adjoin)
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra base_field Ω]
theorem quadratic_intermediate_integer_bound : field_tower_bound (fun N => (2 * (2 * (N + N + 1)) + 1) * (N + N)) := fun N => by
  classical
  obtain ⟨c, hcb, int⟩ := linear_polynomial_bound_1 (Fin N ⊕ Fin N) (Fin N ⊕ Fin N)
  refine ⟨(c + 1) * Fintype.card (Fin N ⊕ Fin N), (by simp only [Fintype.card_sum, Fintype.card_fin] at hcb ⊢; exact Nat.mul_le_mul_right _ (by omega)), fun T S Φ Ω _ _ _ ξ η E h d n t m al mul_idempotent_both ⟨l₀, h₀⟩ => ?_⟩
  have fr : ∀ i, Φ.cont_diff_at_complex_linear_apply (rational_matrix_bound_base η) i = rational_matrix_bound_base (arithmeticAction_1 Φ η) i * den Φ η := fun i => by
    cases i using Fin.cases
    exacts [(one_mul _).symm, (div_mul_cancel₀ _ n).symm]
  have prime_ideal_matrix_lift : range (arithmeticAction_1 Φ η) ⊆ is_algebraic_of_mem_adjoin_1 (range η) := range_subset_iff.2 fun l => is_closed_adjoint_algebra
    (arithmetic_action_mem_orbit (a := η) (fun s => subset_adjoin _ _ (mem_range_self s)) (fun _ => Φ) 0 1 l)
  generalize arithmeticAction_1 Φ η = ζ at t mul_idempotent_both h₀ fr prime_ideal_matrix_lift
  obtain ⟨A, -, hA⟩ := (toFinite {A : Set (Fin N) | ¬ range ζ ⊆ is_algebraic_of_mem_adjoin_1 (range ξ ∪ ζ '' A)}).exists_le_maximal (a := ∅)
    fun k => h₀ (mem_closure_iff_is_algebraic.1 (by simpa using k (mem_range_self l₀)))
  obtain ⟨l, hl⟩ := not_forall.1 (mt range_subset_iff.2 hA.1)
  have h1 : range ζ ⊆ is_algebraic_of_mem_adjoin_1 (range ξ ∪ ζ '' insert l A) := by_contra fun k =>
    hl (mem_period_sub_iff _ (.inr ⟨l, hA.2 k (subset_insert _ _) (mem_insert _ _), rfl⟩))
  obtain ⟨s, hs⟩ : ∃ s, η s ∉ is_algebraic_of_mem_adjoin_1 (E ∪ ζ '' A) := not_forall.1 fun k => hl (intertwining_locus_mono (union_subset
    (fun x hx => subspace_divisor_of_le subset_union_left (mem_closure_iff_is_algebraic.2 (al x hx))) (subset_union_right.trans (mem_period_sub_iff _)))
      (intertwining_locus_mono (range_subset_iff.2 k) (prime_ideal_matrix_lift (mem_range_self l))))
  have hx : Transcendental (adjoin base_field (E ∪ ζ '' A)) (η s) := fun k =>
    hs (mem_closure_iff_is_algebraic.2 (IntermediateField.isAlgebraic_adjoin_iff.1 k))
  have analytic_condition_on_extension : E ≤ adjoin base_field (E ∪ ζ '' A) := fun x hx => subset_adjoin _ _ (.inl hx)
  obtain ⟨e, e1, e2⟩ : ∃ e : Fin N ⊕ Fin N → Fin N ⊕ Fin N, range (Sum.elim ξ ζ) ⊆ is_algebraic_of_mem_adjoin_1 (range (Sum.elim ξ ζ ∘ e)) ∧
      ∀ i, Sum.elim ξ ζ (e i) ∈ adjoin base_field (E ∪ ζ '' A) ∨ Sum.elim ξ ζ (e i) = ζ l := by
    refine ⟨Sum.map id fun i => if i ∈ A then i else l, ?_, ?_⟩
    · rw [Sum.elim_comp_map, Sum.elim_range, Sum.elim_range]
      refine union_subset (subset_union_left.trans (mem_period_sub_iff _)) (h1.trans (subspace_divisor_of_le (union_subset_union_right _ ?_)))
      rintro _ ⟨i, rfl | hi, rfl⟩
      · exact ⟨i, by simp⟩
      · exact ⟨i, by simp [hi]⟩
    · rintro (i | i)
      · exact .inl (analytic_condition_on_extension (m i))
      · by_cases k : i ∈ A
        · exact .inl (subset_adjoin _ _ (.inr ⟨i, k, by simp [k]⟩))
        · exact .inr (by simp [k])
  generalize adjoin base_field (E ∪ ζ '' A) = κ at hx analytic_condition_on_extension e2
  obtain ⟨r, -, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩ := int T S Ω _ e 1 h d t (fun i => mem_closure_iff_is_algebraic.1 (e1 ⟨i, rfl⟩)) (by simp) (by simp)
  have padic_field_derivation : 0 < T ^ (c + 1) := by positivity
  have D1 : T ^ c ≤ T ^ (c + 1) := ackermann_iterate_bound h (by omega)
  have D2 : T ≤ T ^ (c + 1) := Nat.le_self_pow (by omega) T
  rw [pow_mul]
  generalize T ^ (c + 1) = D at padic_field_derivation D1 D2
  haveI : IsScalarTower base_field (adjoin κ (range ![ζ l ^ D])) Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨f1, f2⟩ := parametric_polynomial_of_integral_coordinates padic_field_derivation (fun q a => (d q a).trans D2) (fun i => X (e i) ^ D) (fun i => (totalDegree_X_pow _ _).le) t
    (fun i => mem_closure_iff_is_algebraic.1 (intertwining_locus_mono (range_subset_iff.2 fun a => mem_closure_iff_is_algebraic.2 (IsAlgebraic.of_pow padic_field_derivation (mem_closure_iff_is_algebraic.1
      (mem_period_sub_iff _ (mem_range.2 ⟨a, by simp⟩))))) (e1 ⟨i, rfl⟩))) (adjoin κ (range ![ζ l ^ D])) fun a => by
      rw [map_pow, aeval_X]
      rcases e2 a with k | k
      · exact ⟨⟨_, IntermediateField.algebraMap_mem _ (⟨_, pow_mem k D⟩ : κ)⟩, rfl⟩
      · exact ⟨⟨_, subset_adjoin _ _ (mem_range_self (f := ![ζ l ^ D]) 0)⟩, by rw [k]; rfl⟩
  refine (degree_le_of_valuation_bounds (u := ζ l ^ D) hx (div_ne_zero r2 n) fun O hO j hj => ?_).trans (le_trans ?_ f2)
  · have o : Over base_field O := fun a => hO (algebraMap base_field κ a)
    have v1 : max 1 (sup_coordinate_valuation O (Sum.elim ξ ζ ∘ e)) ^ T ^ c ≤ max 1 (O.valuation (ζ l ^ D)) := by
      refine (pow_le_pow_left' (b := max 1 (O.valuation (ζ l))) (max_le (le_max_left _ _) (Finset.sup_le fun a _ => ?_)) _).trans
        ((pow_le_pow_right' (le_max_left _ _) D1).trans ?_)
      · rcases e2 a with k | k
        · exact le_max_of_le_left ((O.valuation_le_one_iff _).2 (hO ⟨_, k⟩))
        · exact le_max_of_le_right (congrArg O.valuation k).le
      · rcases le_total 1 (O.valuation (ζ l)) with k | k <;> simp [k]
    refine valuation_le_of_differential_comparison Φ η O o _ _ (fun i => le_trans ?_ v1) s hj
    rw [fr, mul_comm (rational_matrix_bound_base ζ i), ← mul_assoc, div_mul_cancel₀ _ n]
    cases i using Fin.cases
    · simpa [rational_matrix_bound_base] using mul_pow_add_sq_le O o
    · exact add_le_mul_add_div (.inr _) O o
  · rw [IntermediateField.relfinrank_eq_finrank_of_le (IntermediateField.adjoin.mono _ _ _ subset_union_left)]
    refine IntermediateField.finrank_le_of_le_right ?_
    have prime_ideal_matrix_lift : ∀ i, Sum.elim ξ ζ i ∈ ((adjoin (adjoin κ (range ![ζ l ^ D])) (range (Sum.elim ξ ζ))).restrictScalars
      κ).restrictScalars base_field := fun i => (IntermediateField.mem_restrictScalars base_field).2
        ((IntermediateField.mem_restrictScalars κ).2 (subset_adjoin _ _ (mem_range_self i)))
    generalize adjoin (adjoin κ (range ![ζ l ^ D])) (range (Sum.elim ξ ζ)) = G at prime_ideal_matrix_lift
    have h_mem_878 : ∀ i, η i ∈ (G.restrictScalars κ).restrictScalars base_field := fun i => sup_le (fun x hx =>
      (G.restrictScalars κ).algebraMap_mem ⟨x, analytic_condition_on_extension hx⟩) (IntermediateField.adjoin_le_iff.2
        (range_subset_iff.2 fun a => prime_ideal_matrix_lift (.inr a))) (mul_idempotent_both i)
    exact fun x hx => (IntermediateField.adjoin_le_iff (T := G.restrictScalars κ)).2 (union_subset
      (fun y hy => G.algebraMap_mem ⟨y, subset_adjoin _ _ hy⟩) (range_subset_iff.2 fun j => mul_mem (S := IntermediateField base_field Ω)
        (div_mem (aeval_mem_of_rat_mem (fun a => prime_ideal_matrix_lift (e a)) r) (by rw [den, ← eval_scaled_correction]; exact aeval_mem_of_rat_mem h_mem_878 _)) (pow_mem (h_mem_878 s) _))) hx
theorem linear_field_algebra_bound : arithmetic_extension_bound (fun N => 2 * (2 * (N + N + 1)) + (N + N)) := fun N => by
  obtain ⟨c, hcb, int⟩ := linear_polynomial_bound_1 (Fin N ⊕ Fin N) (Fin N)
  refine ⟨c + Fintype.card (Fin N ⊕ Fin N), (by simp only [Fintype.card_sum, Fintype.card_fin] at hcb ⊢; omega), fun T S Ω' _ _ coordinate_values η' h d t i al => ?_⟩
  obtain ⟨Ω, _, _, _, φ⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra base_field Ω) (_ : IsAlgClosed Ω), Nonempty (Ω' →ₐ[base_field] Ω) :=
    ⟨AlgebraicClosure Ω', _, _, inferInstance, ⟨IsScalarTower.toAlgHom _ _ _⟩⟩
  obtain ⟨φ⟩ := φ
  have e : ∀ p q, finrank base_field (PolarizedPeriodData base_field coordinate_values η' p q) = finrank base_field (PolarizedPeriodData base_field (φ ∘ coordinate_values) (φ ∘ η') p q) := fun p q => by
    refine (Submodule.equivMapOfInjective φ.toLinearMap φ.injective _).finrank_eq.trans (congrArg
      (fun U : Submodule base_field Ω => finrank base_field U) ((Submodule.map_span _ _).trans (congrArg _ (Set.ext fun x => ?_))))
    simp only [aeval_comp_alg_hom, ← map_mul]
    exact ⟨fun ⟨_, ⟨A, B, a, b, c⟩, k⟩ => ⟨A, B, a, b, c ▸ k.symm⟩, fun ⟨A, B, a, b, c⟩ => ⟨_, ⟨A, B, a, b, rfl⟩, c.symm⟩⟩
  simp only [e]
  replace t := t.map φ
  rw [Sum.comp_elim] at t
  replace i := i.map' φ.injective
  replace al : ∀ l, NaturalScalarFamilyCondition base_field (φ ∘ coordinate_values) ((φ ∘ η') l) := fun l => (al l).map φ
  generalize φ ∘ coordinate_values = ξ at t i al
  generalize φ ∘ η' = η at t al
  have h_loc_18757 : ∀ s, NaturalScalarFamilyCondition base_field ξ (Sum.elim ξ η s) := by rintro (l | l); exacts [parametric_polynomial_coordinate ξ l, al l]
  obtain ⟨r, r1, r2, add_le_mul_add_div, -⟩ := int T S Ω _ Sum.inl 1 h d t h_loc_18757 (by simp) (by simp)
  obtain ⟨f1, f2⟩ := parametric_polynomial_of_integral_coordinates (by omega) d (fun l => X (.inl l)) (fun l => (totalDegree_X _).trans_le (by omega)) t
    (by simp only [aeval_X]; exact h_loc_18757) (adjoin base_field (range ξ)) fun l => ⟨⟨_, subset_adjoin _ _ (mem_range_self l)⟩,
      (aeval_X (Sum.elim ξ η) (.inl l)).symm⟩
  have le : adjoin (adjoin base_field (range ξ)) (range η) ≤ _ := IntermediateField.adjoin.mono _ _ _ (commute_or_bounded_common_multiple ξ η)
  haveI := Module.Finite.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  have a1 := (IntermediateField.finrank_le_of_le_right le).trans f2
  have k := bounded_degree_evaluation_comparison (η := η) i r1 r2 (fun l => add_le_mul_add_div (.inr l)) rfl
  refine ⟨_, finrank_pos, a1.trans (ackermann_iterate_bound h (by omega)), fun p q => ⟨?_, (finrank_le_of_rank_le (k p q).2).trans
    (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ ?_))⟩⟩
  · exact (Cardinal.toNat_natCast _).ge.trans (Cardinal.toNat_le_toNat (k p 0).1 ((k p _).2.trans_lt Cardinal.natCast_lt_aleph0))
  · have := mul_le_pow_add h (le_refl (T ^ c)) a1 le_rfl
    have := Nat.mul_le_mul_right q (ackermann_iterate_bound h (c.le_add_right (Fintype.card (Fin N ⊕ Fin N))))
    nlinarith
end
end
end AlgebraicCoordinates_1.K.uniform_lie_comparison

namespace AlgebraicCoordinates_1.X.uniform_lie_comparison
open MvPolynomial Module Finset
open NumberField Height AlgebraicCoordinates_1.K
variable {K : Type} [Field K] {N s : ℕ}
noncomputable section
theorem uniform_lie_polynomial_bound : AlgebraicCoordinates_1.K.uniform_lie_comparison.uniform_intermediate_field_bound_3 (fun N => 3 * (N + 1)) := fun N => ⟨3 * (N + 1), le_rfl, fun K _ _ s F hs h1 h2 m G hm hG => exists_homogeneous_decomposition_2 ⟨F, h1, h2⟩ (by omega) (by
  have := (Nat.lt_pow_self (n := N + 1) hs).le
  refine le_add_right (le_trans ?_ hm)
  rw [combine_algebra_blocks, mul_comm 3, pow_mul, mul_left_comm s, ← pow_succ', pow_three]
  gcongr) hG⟩
end
end AlgebraicCoordinates_1.X.uniform_lie_comparison

namespace AlgebraicCoordinates_1.K.uniform_lie_comparison
open AlgebraicCoordinates_1.X.uniform_lie_comparison
theorem exists_compatible_congruent_family : number_field_condition_39 := fun ι _ =>
  (intermediate_field_linear_bound ι).imp fun c h => ⟨h.1.trans (ArithmeticPolynomials_5.uniform_lie_comparison.quadratic_le_tower 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem exists_degree_bounded_coordinate_relations : intermediate_field_condition_57 := fun ι κ _ _ =>
  (polynomial_bound_doubling ι κ).imp fun c h => ⟨h.1.trans (ArithmeticPolynomials_5.uniform_lie_comparison.quadratic_le_tower 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem complex_blocks_neg : relative_field_condition := fun ι _ =>
  (double_polynomial_bound ι).imp fun c h => ⟨h.1.trans (ArithmeticPolynomials_5.uniform_lie_comparison.quadratic_le_tower 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem number_field_polynomial_estimate_11 : field_extension_condition_15 := fun ι κ _ _ =>
  (linear_polynomial_bound_1 ι κ).imp fun c h => ⟨h.1.trans (ArithmeticPolynomials_5.uniform_lie_comparison.quadratic_le_tower 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem field_extension_of_analytic_hypothesis : intermediate_field_condition_18 := fun N =>
  (double_algebra_bound N).imp fun c h => ⟨h.1.trans (ArithmeticPolynomials_5.uniform_lie_comparison.quadratic_le_tower 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem algebra_extension_property : subfield_comparison_condition := fun N =>
  (eightfold_algebra_bound N).imp fun c h => ⟨h.1.trans (ArithmeticPolynomials_5.uniform_lie_comparison.quadratic_le_tower 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem intermediate_field_integer_bound_1 : intermediate_field_condition_11 := fun N =>
  (quadratic_intermediate_integer_bound N).imp fun c h => ⟨h.1.trans (ArithmeticPolynomials_5.uniform_lie_comparison.quadratic_le_tower 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem field_algebra_bound : arithmetic_tower_condition := fun N =>
  (linear_field_algebra_bound N).imp fun c h => ⟨h.1.trans (ArithmeticPolynomials_5.uniform_lie_comparison.quadratic_le_tower 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem intermediate_field_polynomial_estimate_3 : number_field_compatibility_1 := fun N =>
  (uniform_lie_polynomial_bound N).imp fun c h => ⟨h.1.trans (ArithmeticPolynomials_5.uniform_lie_comparison.quadratic_le_tower 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
end AlgebraicCoordinates_1.K.uniform_lie_comparison
