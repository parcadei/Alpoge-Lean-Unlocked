import P.ContDiffAtSmulFderivApply_M32037
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.K
open MvPolynomial Module
open E291425 (base_field)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing Over sup_coordinate_valuation)
open ValuedFieldExtensions_6.D ValuedFieldExtensions_6.spanning_family_vanishing_criterion Set
variable {N : ℕ} {ι κ Ω : Type} [Field Ω] [Algebra base_field Ω] {E : IntermediateField ℚ base_field}
def is_algebraic_of_mem_adjoin_1 (s : Set Ω) : Set Ω := (AlgebraicIndependent.matroid base_field Ω).closure s
theorem mem_closure_iff_is_algebraic {s : Set Ω} {a : Ω} : a ∈ is_algebraic_of_mem_adjoin_1 s ↔ IsAlgebraic (Algebra.adjoin base_field s) a := by
  rw [is_algebraic_of_mem_adjoin_1, AlgebraicIndependent.matroid_closure_eq]; rfl
theorem mem_period_sub_iff (s : Set Ω) : s ⊆ is_algebraic_of_mem_adjoin_1 s := Matroid.subset_closure _ _ (subset_univ _)
theorem intertwining_locus_mono {s t : Set Ω} (h : s ⊆ is_algebraic_of_mem_adjoin_1 t) : is_algebraic_of_mem_adjoin_1 s ⊆ is_algebraic_of_mem_adjoin_1 t := Matroid.closure_subset_closure_of_subset_closure h
theorem subspace_divisor_of_le {s t : Set Ω} (h : s ⊆ t) : is_algebraic_of_mem_adjoin_1 s ⊆ is_algebraic_of_mem_adjoin_1 t := intertwining_locus_mono (h.trans (mem_period_sub_iff t))
theorem is_closed_adjoint_algebra {s : Set Ω} {a : Ω} (h : a ∈ IntermediateField.adjoin base_field s) : a ∈ is_algebraic_of_mem_adjoin_1 s :=
  mem_closure_iff_is_algebraic.2 (IntermediateField.isAlgebraic_adjoin_iff.1
    (isAlgebraic_algebraMap (⟨a, h⟩ : IntermediateField.adjoin base_field s)))
theorem minor_rank_le_of_span {z : ι → Ω} {z' : κ → Ω} (h : range z ⊆ is_algebraic_of_mem_adjoin_1 (range z')) : exi_111 base_field z ≤ exi_111 base_field z' :=
  (Matroid.eRk_mono _ h).trans_eq (Matroid.eRk_closure_eq _ _)
theorem encode_bounded_list_le [Fintype ι] (z : ι → Ω) : (range z).encard ≤ Fintype.card ι := by
  rw [← image_univ]; exact (encard_image_le _ _).trans (by simp)
theorem complex_growth_of_finite_family [Fintype ι] (z : ι → Ω) : exi_111 base_field z ≤ Fintype.card ι := (Matroid.eRk_le_encard _ _).trans (encode_bounded_list_le z)
theorem compatible_coordinates_iff_minor_rank_ge {ξ : Fin N → Ω} : compatible_level_coordinates ξ ↔ (N : ℕ∞) ≤ exi_111 base_field ξ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [exi_111, (AlgebraicIndependent.matroid_indep_iff.2 h.to_subtype_range).eRk_eq_encard, ← image_univ,
      h.injective.encard_image]; simp
  · have a := encode_bounded_list_le ξ
    have b := Matroid.eRk_le_encard (AlgebraicIndependent.matroid base_field Ω) (range ξ)
    rw [Fintype.card_fin] at a
    refine .of_subtype_range (injOn_univ.1 (finite_univ.injOn_of_encard_image_eq ?_))
      (AlgebraicIndependent.matroid_indep_iff.1
        ((Matroid.indep_iff_eRk_eq_encard_of_finite (finite_range ξ)).2 (b.antisymm (a.trans h))))
    rw [image_univ, a.antisymm (h.trans b)]; simp
theorem range_subset_lift_of_vanishing {ξ : Fin N → Ω} (h : compatible_level_coordinates ξ) {z : ι → Ω} (k : range ξ ⊆ range z) (r : exi_111 base_field z ≤ N) :
    range z ⊆ is_algebraic_of_mem_adjoin_1 (range ξ) := fun a ha => by_contra fun n => by
  have := (Matroid.eRk_insert_eq_add_one (M := AlgebraicIndependent.matroid base_field Ω) ⟨trivial, n⟩).ge.trans
    ((Matroid.eRk_mono _ (insert_subset ha k)).trans r)
  have := (add_le_add (compatible_coordinates_iff_minor_rank_ge.1 h) le_rfl).trans this
  norm_cast at this; omega
theorem compatible_coordinates_of_reindex {Ω' : Type} [Field Ω'] [Algebra base_field Ω'] {z : ι → Ω} {z' : ι → Ω'} (h : eval_eq_zero_of_mapped_theta_vanishing base_field z' ≤ eval_eq_zero_of_mapped_theta_vanishing base_field z) (e : κ → ι)
    (k : compatible_level_coordinates (z ∘ e)) : compatible_level_coordinates (z' ∘ e) := algebraicIndependent_iff.2 fun p hp => algebraicIndependent_iff.1 k p
  ((aeval_rename e z p).symm.trans (h ((aeval_rename e z' p).trans hp)))
theorem aeval_mem_of_rat_mem {F : IntermediateField base_field Ω} {a : ι → Ω} (h : ∀ i, a i ∈ F) (p : MvPolynomial ι base_field) : aeval a p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (h i)
theorem arithmetic_action_mem_orbit {F : IntermediateField base_field Ω} {a : Fin N → Ω} (h : ∀ i, a i ∈ F) (f j n) : ∀ l, mem_of_iterate_smul_relation f j a n l ∈ F := by
  induction n with
  | zero => exact h
  | succ n ih => exact fun l => div_mem (by rw [← eval_scaled_correction]; exact aeval_mem_of_rat_mem ih _) (by rw [den, ← eval_scaled_correction]; exact aeval_mem_of_rat_mem ih _)
theorem aeval_ne_zero_of_eval_ne_zero {z : ι → Ω} {a : ι → base_field} (h : eval_eq_zero_of_mapped_theta_vanishing base_field z ≤ eval_eq_zero_of_mapped_theta_vanishing base_field a) {q : MvPolynomial ι base_field} (k : eval a q ≠ 0) :
    aeval z q ≠ 0 := fun e => k (h e)
theorem total_degree_prod_le_card_mul {J : Type} (s : Finset J) {q : J → MvPolynomial ι base_field} {d : ℕ} (h : ∀ j ∈ s, (q j).totalDegree ≤ d) :
    (∏ j ∈ s, q j).totalDegree ≤ s.card * d := (totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ h)

structure PadicComplexValuation (O : ValuationSubring Ω) (r : Ω → base_field) : Prop where
  exists_invariant_of_bounded_degree : Over base_field O
  red : IsValuationRingSpecialization base_field O r
theorem exists_valuation_ring_lifting_coordinates {z : ι → Ω} {a : ι → base_field} (h : eval_eq_zero_of_mapped_theta_vanishing base_field z ≤ eval_eq_zero_of_mapped_theta_vanishing base_field a) : ∃ O r, PadicComplexValuation O r ∧ (∀ i, z i ∈ O) ∧ r ∘ z = a := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial ι base_field →+* Ω, ∀ p, φ p = aeval z p :=
    ⟨(aeval z : MvPolynomial ι base_field →ₐ[base_field] Ω).toRingHom, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : φ.range →+* base_field, ∀ p, g (φ.rangeRestrict p) = eval a p :=
    ⟨φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨eval a, fun p hp =>
      h ((hφ p).symm.trans (congrArg Subtype.val hp))⟩, fun p => RingHom.liftOfRightInverse_comp_apply _ _ _ _ p⟩
  obtain ⟨O, hO, ρ, h1, h2⟩ := ValuedFieldExtensions_6.exists_residue_map φ.range g
  have k : ∀ p x, aeval z p = x → ∃ hx : x ∈ O, ρ ⟨x, hx⟩ = eval a p := fun p x e => by
    rw [← hφ] at e; subst e
    exact ⟨hO ⟨p, rfl⟩, (h1 (φ.rangeRestrict p)).trans (hg p)⟩
  choose exists_invariant_of_bounded_degree shifted_commutator_sandwich_eq_zero using fun c => k (C c) _ (aeval_C z c)
  choose m mul_106 using fun i => k (X i) _ (aeval_X z i)
  refine ⟨O, fun x => if hx : x ∈ O then ρ ⟨x, hx⟩ else 0, ⟨exists_invariant_of_bounded_degree, specialization_of_residue_map exists_invariant_of_bounded_degree ρ
    (fun c => (shifted_commutator_sandwich_eq_zero c).trans (eval_C c)) h2 fun _ hx => dif_pos hx⟩, m, funext fun i => ?_⟩
  rw [Function.comp_apply, dif_pos (m i), mul_106, eval_X]
namespace PadicComplexValuation
variable {O : ValuationSubring Ω} {r : Ω → base_field} (P : PadicComplexValuation O r) {z : ι → Ω}
include P
theorem ev (h : ∀ i, z i ∈ O) (q : MvPolynomial ι base_field) : eval (r ∘ z) q = r (aeval z q) := P.red.aeval P.exists_invariant_of_bounded_degree h q
theorem exists_bounded_local_ideal_expansion : r 0 = 0 := by simpa using P.red.const 0
theorem eval_eq_zero_of_mapped_theta_vanishing (h : ∀ i, z i ∈ O) : eval_eq_zero_of_mapped_theta_vanishing base_field z ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (r ∘ z) := fun q hq =>
  (P.ev h q).trans (by rw [show aeval z q = 0 from hq, P.exists_bounded_local_ideal_expansion])
theorem annihilator_le_of_composition {ξ η : Fin N → Ω} (h : ∀ i, ξ i ∈ O) (k : ∀ i, η i ∈ O) :
    ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim ξ η) ≤ ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim (r ∘ ξ) (r ∘ η)) :=
  Sum.comp_elim r ξ η ▸ P.eval_eq_zero_of_mapped_theta_vanishing (by rintro (i | i); exacts [h i, k i])
theorem power_series_lift_of_generators [Fintype ι] (h : ∀ i, z i ∈ O) {D : ℕ} {a : Ω} (k : finite_place_sum base_field z D a) : a ∈ O := by
  have := k O P.exists_invariant_of_bounded_degree
  rwa [max_eq_left (show sup_coordinate_valuation O z ≤ 1 from Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (h i)), one_pow,
    O.valuation_le_one_iff] at this
theorem exists_adjoin_coeffs_of_valuation_cover {a b : Ω} (h : a ∈ O) (k : r a ≠ 0) (m : a * b ∈ O) : b ∈ O := by
  rw [← O.valuation_le_one_iff] at m ⊢
  rwa [map_mul, ((O.valuation_le_one_iff a).2 h).antisymm (not_lt.1 (mt (P.red.zero a h).2 k)), one_mul] at m
end PadicComplexValuation
def valuation_field_condition_14 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι base_field)) (Ω : Type)
  [Field Ω] [Algebra base_field Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι base_field), 2 ≤ T → PolynomialGrowthFiltration S T → Top S z →
  range z ⊆ is_algebraic_of_mem_adjoin_1 (range (z ∘ e)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ ρ : MvPolynomial κ base_field, ρ.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) ρ ≠ 0 ∧ ∀ O r, PadicComplexValuation O r → (∀ i, z (e i) ∈ O) → eval (r ∘ z ∘ e) ρ ≠ 0 → (∀ i, z i ∈ O) ∧ eval (r ∘ z) q ≠ 0
theorem is_integral_of_jet_coordinates (h : intermediate_field_valuation_bound_6) : valuation_field_condition_14 := fun ι κ _ _ => (h ι κ).imp fun c h T S Ω _ _ z e q a b t al d n =>
  (h T S Ω z e q a b t (fun i => mem_closure_iff_is_algebraic.1 (al ⟨i, rfl⟩)) d n).imp fun ρ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun O r P m k => by
    rw [P.ev (z := z ∘ e) m] at k
    have map_zeta_ratio_inv_action := fun i => P.exists_adjoin_coeffs_of_valuation_cover (aeval_mem_of_integral_coeffs P.exists_invariant_of_bounded_degree (y := z ∘ e) m ρ) k (P.power_series_lift_of_generators (z := z ∘ e) m (h3 i))
    refine ⟨map_zeta_ratio_inv_action, fun q0 => k ?_⟩
    rw [← div_mul_cancel₀ (aeval (z ∘ e) ρ) n, P.red.mul _ (P.power_series_lift_of_generators (z := z ∘ e) m h4) _ (aeval_mem_of_integral_coeffs P.exists_invariant_of_bounded_degree map_zeta_ratio_inv_action q), ← P.ev map_zeta_ratio_inv_action, q0,
      mul_zero]⟩

abbrev CanonicalAnticommutationRelations (N : ℕ) := (Fin N → base_field) → (Fin N → base_field) → Prop
def padic_matrix_polynomial_condition (P : CanonicalAnticommutationRelations N) (k : ℕ) : Set (BinaryPolynomial_1 N) := {q | q.totalDegree ≤ k ∧ ∀ a b, P a b → eval (Sum.elim a b) q = 0}
variable {P P' : CanonicalAnticommutationRelations N} {k k' : ℕ} {ξ η : Fin N → Ω}
theorem power_series_evaluation_condition.exists_computable_phase_bound (h : power_series_evaluation_condition (padic_matrix_polynomial_condition P k) (Sum.elim ξ η)) (m : ∀ a b, P a b → P' a b) (l : k' ≤ k) : power_series_evaluation_condition (padic_matrix_polynomial_condition P' k') (Sum.elim ξ η) :=
  fun q hq => h q ⟨hq.1.trans l, fun a b p => hq.2 a b (m a b p)⟩
theorem coordinate_pair_predicate_condition.mono (h : coordinate_pair_predicate_condition ξ η k P) (m : ∀ a b, P a b → P' a b) (l : k' ≤ k) : coordinate_pair_predicate_condition ξ η k' P' := fun q d n =>
  let ⟨a, b, p, r⟩ := h q (d.trans l) n
  ⟨a, b, m a b p, r⟩
theorem coordinate_pair_predicate_condition.on (h : coordinate_pair_predicate_condition ξ η k P) : power_series_evaluation_condition (padic_matrix_polynomial_condition P k) (Sum.elim ξ η) := fun q hq => by_contra fun n =>
  let ⟨a, b, p, _, r⟩ := h q hq.1 n
  r (hq.2 a b p)
theorem coordinate_pair_predicate_condition.projective_chart_valuation_estimate {f f' : ℕ → E291425.DifferentialLieComparison base_field N} {j n : ℕ} (h : coordinate_pair_predicate_condition ξ η k P) (m : ∀ a b, P a b → AffineRelationSystem f j n a ∧ AffineRelationSystem f' j n b) :
    AffineRelationSystem f j n ξ ∧ AffineRelationSystem f' j n η := by
  obtain ⟨a, b, p, i, -⟩ := h 1 (by simp) (by simp)
  refine ⟨affine_relations_iff_aeval_ne_zero.2 ?_, affine_relations_iff_aeval_ne_zero.2 ?_⟩
  · simpa [aeval_rename] using aeval_ne_zero_of_eval_ne_zero i (q := rename Sum.inl (scaled_product_le f j n)) (by simpa [eval_rename] using affine_relations_iff_aeval_ne_zero.1 (m a b p).1)
  · simpa [aeval_rename] using aeval_ne_zero_of_eval_ne_zero i (q := rename Sum.inr (scaled_product_le f' j n)) (by simpa [eval_rename] using affine_relations_iff_aeval_ne_zero.1 (m a b p).2)
theorem coordinate_pair_predicate_condition.push {Φ Φ' : E291425.DifferentialLieComparison base_field N} (e : Φ'.d = Φ.d) (h : coordinate_pair_predicate_condition ξ η (k * (2 * Φ.d)) P) (x : den Φ ξ ≠ 0)
    (y : den Φ' η ≠ 0) (m : ∀ a b, P a b → den Φ a ≠ 0 ∧ den Φ' b ≠ 0 ∧ P' (arithmeticAction_1 Φ a) (arithmeticAction_1 Φ' b)) :
    coordinate_pair_predicate_condition (arithmeticAction_1 Φ ξ) (arithmeticAction_1 Φ' η) k P' := fun q d n => by
  choose p p1 p2 using differential_comparison_of_equal_degree e
  obtain ⟨a, b, h1, h2, h3⟩ := h (p q) ((p1 q).trans (Nat.mul_le_mul_right _ d)) (mt (p2 q Ω ξ η x y).1 n)
  obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := m a b h1
  exact ⟨_, _, ad_cube_apply_eq_ad_apply, fun Q hQ => (p2 Q _ a b m1 dot_product_singleton_words).1 (h2 ((p2 Q Ω ξ η x y).2 hQ)), mt (p2 q _ a b m1 dot_product_singleton_words).2 h3⟩
theorem power_series_evaluation_of_implication (g : extend_with_witnesses) (N : ℕ) : ∃ c : ℕ, ∀ (T k : ℕ) (P P' : CanonicalAnticommutationRelations N) (Ω : Type) [Field Ω] [Algebra base_field Ω] (ξ η : Fin N → Ω),
    2 ≤ T → Top (padic_matrix_polynomial_condition P' T) (Sum.elim ξ η) → (∀ a b, P a b → P' a b) → power_series_evaluation_condition (padic_matrix_polynomial_condition P (k + T ^ c)) (Sum.elim ξ η) →
      coordinate_pair_predicate_condition ξ η k P := (g (Fin N ⊕ Fin N)).imp fun c g T k P P' Ω _ _ ξ η h t m o q d n => by
  obtain ⟨r, r1, r2, add_le_mul_add_div⟩ := g T _ Ω _ h (fun _ h => h.1) t
  by_contra! H
  refine mul_ne_zero n r2 ((map_mul _ _ _).symm.trans (o (q * r) ⟨(totalDegree_mul _ _).trans (add_le_add d r1),
    fun a b p => ?_⟩))
  rw [map_mul, mul_eq_zero, or_iff_not_imp_right]
  exact fun h => H a b p (add_le_mul_add_div _ (fun q hq => hq.2 a b (m a b p)) h)
def invariant_form_coordinates (S : Set (BinaryPolynomial_1 N)) (m : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra base_field Ω] [IsAlgClosed Ω] (ξ η : Fin N → Ω), compatible_level_coordinates ξ →
  power_series_evaluation_condition S (Sum.elim ξ η) → exi_111 base_field (Sum.elim ξ η) ≤ m
theorem invariant_form_coordinates.top {S : Set (BinaryPolynomial_1 N)} {m : ℕ} (h : invariant_form_coordinates S m) (i : compatible_level_coordinates ξ) (o : power_series_evaluation_condition S (Sum.elim ξ η)) (r : m ≤ exi_111 base_field (Sum.elim ξ η)) :
    Top S (Sum.elim ξ η) := ⟨o, fun Ω' _ _ _ z' o' l => by
  have := h Ω' (z' ∘ Sum.inl) (z' ∘ Sum.inr) (compatible_coordinates_of_reindex l Sum.inl i)
  rw [Sum.elim_comp_inl_inr] at this
  exact (this o').trans r⟩
theorem exists_polynomial_controlling_local_statistics (h : irreducibility_number_field_prime_condition) (N : ℕ) : ∃ c : ℕ, ∀ E p₀ D θ (μ : PlaceAveragingData E p₀ D θ) [FiniteDimensional ℚ E] (Φ Φ' : E291425.DifferentialLieComparison base_field N)
    (Ω : Type) [Field Ω] [Algebra base_field Ω] (ξ η : Fin N → Ω) (R : ℕ) (H β₀ : ℝ) (J : Type) [Fintype J] (cc : J → μ.X → base_field)
    (ψ : J → _), 2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → finrank ℚ E ≤ R → 1 ≤ H → H ≤ θ * R → compatible_level_coordinates ξ →
    (∀ j, ∃ B, bounded_correction_condition E R (ψ j) B ∧ aeval η B ≠ 0) →
    coordinate_pair_predicate_condition ξ η (Φ.d ^ c) (fun a b => WeightedIrreducibilityBounds Φ H a ∧ WeightedIrreducibilityBounds Φ' H b ∧ ∀ j, μ.loc_100 (cc j) (ψ j) a b ≤ β₀) → ∃ q : BinaryPolynomial_1 N,
      q.totalDegree ≤ Fintype.card J * Φ.d ^ c ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b,
        eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim ξ η) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → WeightedIrreducibilityBounds Φ H a → WeightedIrreducibilityBounds Φ' H b →
          ∀ j, μ.loc_100 (cc j) (ψ j) a b ≤ β₀ + 1 / R := (h N).imp
  fun c h E p₀ D θ μ _ Φ Φ' Ω _ _ ξ η R H β₀ J _ cc ψ a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 t g => by
    choose B t1 t2 using t
    choose q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using fun j => h E p₀ D θ μ Φ Φ' Ω ξ η R H β₀ (cc j) (ψ j) (B j) a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 (t1 j) (t2 j)
      (g.mono (fun _ _ p => ⟨p.1, p.2.1, p.2.2 j⟩) le_rfl)
    refine ⟨∏ j, q j, total_degree_prod_le_card_mul _ fun j _ => bracket_quadratic_form_le j, ?_, fun a b i n s s' j => eva_104 j a b i ?_ s s'⟩
    · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => definable_formula_exists_arrays j
    · rw [map_prod] at n; exact Finset.prod_ne_zero_iff.1 n j (Finset.mem_univ j)
def CoordinateComplexityBounds {p₀ D : ℕ} {θ : ℝ} (μ : PlaceAveragingData E p₀ D θ) (P : ℕ) {I : Type} (c : I → μ.X → base_field) : Prop := ∀ (J : Type) (s : Finset J)
  (ψ : J → (Fin N → base_field) → base_field) (a b : Fin N → base_field) (y : J → Fin N → base_field), s.card ≤ P → (∀ x, μ.τ x ∘ a = b) →
  (∀ j ∈ s, ψ j b ∈ E ∧ ψ j b ≠ 0 ∧ ad_action_eq_commutator (ψ j b) ≤ θ * P ∧ ∀ i, μ.loc_100 (c i) (ψ j) a (y j) ≤ 1 / P ^ 7) →
    ∃ x, ∀ j ∈ s, μ.v x (ψ j (y j) - ψ j b) < μ.v x (ψ j b)
theorem exists_bounded_coefficient_family (h : exists_nonexceptional_coordinate_ratios) (d : absolute_value_height_condition_6) {p₀ D : ℕ} {θ : ℝ} (μ : PlaceAveragingData E p₀ D θ) [FiniteDimensional ℚ E] (hE : finrank ℚ E ^ 2 ≤ D)
    (N : ℕ) {P : ℕ} (hP : 4 ≤ P) (hθ : 1 ≤ θ * P) :
    ∃ c : Fin (2 * P ^ 4 + 1) → μ.X → base_field, (∀ i x, c i x ∈ E) ∧ CoordinateComplexityBounds (N := N) μ P c := by
  have p : (4 : ℝ) ≤ P := by exact_mod_cast hP
  have t : 0 < θ := pos_of_mul_pos_left (one_pos.trans_le hθ) (by linarith)
  obtain ⟨c, c1, c2⟩ := h E p₀ D θ μ (P ^ 4) t (Nat.one_le_pow _ _ (by omega)) ((Nat.le_self_pow two_ne_zero _).trans hE)
  obtain ⟨d1, d2, d3⟩ := d E p₀ D θ μ
  refine ⟨c, c1, fun J s ψ a b y k e m => c2 J s (fun j => ψ j b) (fun j => ψ j (y j)) (θ * P) (1 / P ^ 7) (fun j hj => ?_) ?_⟩
  · obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := m j hj
    refine ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, fun i => (d2 _ (fun x => (μ.τ x).symm (c i x * ψ j b)) _).trans ?_⟩
    have := number_field_polynomial_data_2 i
    simp only [PlaceAveragingData.loc_100, e] at this
    rwa [d1, d3 hE _ fun x => mul_mem (c1 i x) m1, zero_add]
  · have k' : (s.card : ℝ) ≤ P := by exact_mod_cast k
    have transpose_mul_form_eq_form_mul : (1 : ℝ) ≤ P ^ 4 := one_le_pow₀ (by linarith)
    push_cast
    calc _ ≤ P * (3 * (P : ℝ) ^ 4 * (1 / P ^ 7) + 6 * (θ * P) / (θ * P ^ 4)) := by gcongr <;> linarith
      _ = 9 / P ^ 2 := by field_simp; ring
      _ < 1 := (div_lt_one (by positivity)).2 (by nlinarith)

end AlgebraicCoordinates_1.K
