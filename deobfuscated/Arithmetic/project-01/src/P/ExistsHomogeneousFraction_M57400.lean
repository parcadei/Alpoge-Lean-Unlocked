import P.FieldRangeLeOfRatiosGenerate_M73263
import P.ExistsAlgEquivOfFixedValues_M76435
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace AlgebraicCoordinates_1.admissible_local_sections
open MvPolynomial hiding funext
open IntermediateField E291425
open ValuedFieldExtensions_6 (exists_intermediate_field_with_indep_generators trdeg_of_independent_coordinate_polynomials cardinal_le_trdeg_of_is_algebraic valuation_rank_le_cardinal)
open AlgebraicCoordinates_1.MarkedFrame (Lift TorusCoordinateRealization weighted_witt_matrix_condition opt vanishing_of_monomial_relations)
noncomputable section
variable {κ Ω τ : Type} [Field κ] [Field Ω] [Algebra κ Ω] {x : Fin 3 → Ω}

theorem exists_homogeneous_fraction_2 (hx : AlgebraicIndependent κ x) (a b : τ → GeneratedDegreeBound κ 2) (m : τ → ℕ)
    (h : ∀ i, (a i).IsHomogeneous (m i) ∧ (b i).IsHomogeneous (m i) ∧ b i ≠ 0) (P : MvPolynomial τ κ) :
    ∃ (N D : GeneratedDegreeBound κ 2) (n : ℕ), N.IsHomogeneous n ∧ D.IsHomogeneous n ∧ D ≠ 0 ∧
      aeval (fun i => aeval x (a i) / aeval x (b i)) P * aeval x D = aeval x N ∧
      ∀ y, eval y D ≠ 0 → eval (fun i => eval y (a i) / eval y (b i)) P * eval y D = eval y N := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 1, 0, isHomogeneous_C _ _, isHomogeneous_one _ _, one_ne_zero, by simp, by simp⟩
  | add P Q p q =>
    obtain ⟨N, D, n, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := p
    obtain ⟨N', D', n', evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ := q
    refine ⟨N * D' + D * N', D * D', n + n', (a1.mul blm_100).add (a2.mul evr_100), a2.mul blm_100, mul_ne_zero a3 def_100, ?_, fun y z => ?_⟩
    · simp only [map_add, map_mul, ← le_one_sub_inv_mul, ← par_102]; ring
    · rw [map_mul] at z
      simp only [map_add, map_mul, ← iterate_two_pow_le_ack y (left_ne_zero_of_mul z), ← auxiliary_height_bound y (right_ne_zero_of_mul z)]; ring
  | mul_X P i p =>
    obtain ⟨N, D, n, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := p
    refine ⟨N * a i, D * b i, n + m i, a1.mul (h i).1, a2.mul (h i).2.1, mul_ne_zero a3 (h i).2.2, ?_, fun y z => ?_⟩
    · rw [map_mul, map_mul, map_mul, aeval_X, mul_mul_mul_comm, le_one_sub_inv_mul, div_mul_cancel₀ _ ((map_ne_zero_iff _ hx).2 (h i).2.2)]
    · rw [map_mul] at z
      rw [map_mul, map_mul, map_mul, eval_X, mul_mul_mul_comm, iterate_two_pow_le_ack y (left_ne_zero_of_mul z),
        div_mul_cancel₀ _ (right_ne_zero_of_mul z)]
theorem multiplicative_independence_of_distinct_primes (hx : AlgebraicIndependent κ x) (a b E : Fin 3 → GeneratedDegreeBound κ 2) (h0 : ∀ i, a i ≠ 0 ∧ Prime (E i) ∧ E i ∣ a i)
    (h : ∀ i j, (E i ∣ a j → i = j) ∧ ¬ E i ∣ b j) (n : Fin 3 → ℤ) (c : κ)
    (e : ∏ i, (aeval x (a i) / aeval x (b i)) ^ n i = algebraMap κ Ω c) (i) : n i ≤ 0 := not_lt.1 fun p => by
  have a0 : ∀ i, aeval x (a i) ≠ 0 := fun i => (map_ne_zero_iff _ hx).2 (h0 i).1
  have exi_122 : ∀ i, aeval x (b i) ≠ 0 := fun i => (map_ne_zero_iff _ hx).2 fun z => (h i i).2 (z ▸ dvd_zero _)
  have c0 : c ≠ 0 := (map_ne_zero (algebraMap κ Ω)).1
    (e ▸ Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (div_ne_zero (a0 j) (exi_122 j)))
  have : ∏ j, a j ^ (n j).toNat * b j ^ (-n j).toNat = C c * ∏ j, a j ^ (-n j).toNat * b j ^ (n j).toNat := hx (by
    rw [map_mul, aeval_C, ← e, map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have := a0 j
    have := exi_122 j
    conv_rhs => rw [← Int.toNat_sub_toNat_neg (n j), zpow_sub₀ (div_ne_zero (a0 j) (exi_122 j)), Int.toNat_sub_toNat_neg]
    simp only [map_mul, map_pow, zpow_natCast, div_pow]
    field_simp)
  have d1 : E i ∣ ∏ j, a j ^ (n j).toNat * b j ^ (-n j).toNat :=
    ((dvd_pow (h0 i).2.2 (by omega : (n i).toNat ≠ 0)).mul_right _).trans
      (Finset.dvd_prod_of_mem (fun j => a j ^ (n j).toNat * b j ^ (-n j).toNat) (Finset.mem_univ i))
  rw [this] at d1
  obtain ⟨j, -, hj⟩ := ((h0 i).2.1.dvd_finsetProd_iff _).1 ((c0.isUnit.map C).dvd_mul_left.1 d1)
  have hj := ((h0 i).2.1.dvd_or_dvd hj).resolve_right fun z => (h i j).2 ((h0 i).2.1.dvd_of_dvd_pow z)
  obtain rfl := (h i j).1 ((h0 i).2.1.dvd_of_dvd_pow hj)
  rw [show (-n i).toNat = 0 by omega, pow_zero] at hj
  exact (h0 i).2.1.not_dvd_one hj
theorem exists_three_pairwise_nonassociate_primes {p : GeneratedDegreeBound κ 2 → Prop} (h : ∀ G, G ≠ 0 → ∃ E, Prime E ∧ p E ∧ ¬ E ∣ G) :
    ∃ E : ℕ → GeneratedDegreeBound κ 2, (∀ i, Prime (E i) ∧ p (E i)) ∧ ∀ i j, E i ∣ E j → i = j := by
  choose! mem_succ_of_bounded_iteration hn using h
  let G : ℕ → GeneratedDegreeBound κ 2 := fun n => (fun g => g * mem_succ_of_bounded_iteration g)^[n] 1
  have s : ∀ n, G (n + 1) = G n * mem_succ_of_bounded_iteration (G n) := fun n => Function.iterate_succ_apply' _ n _
  have symmetric_shear_conjugation : ∀ n, G n ≠ 0 := fun n => by
    induction n with
    | zero => exact one_ne_zero
    | succ n ih => rw [s]; exact mul_ne_zero ih (hn _ ih).1.ne_zero
  have d : ∀ i j, i < j → ¬ mem_succ_of_bounded_iteration (G j) ∣ mem_succ_of_bounded_iteration (G i) := fun i j weighted_polynomial_degree z => (hn _ (symmetric_shear_conjugation j)).2.2 (z.trans (by
    clear z
    induction j, weighted_polynomial_degree using Nat.le_induction with
    | base => rw [s]; exact dvd_mul_left _ _
    | succ j _ ih => rw [s]; exact ih.mul_right _))
  exact ⟨fun n => mem_succ_of_bounded_iteration (G n), fun i => ⟨(hn _ (symmetric_shear_conjugation i)).1, (hn _ (symmetric_shear_conjugation i)).2.1⟩, fun i j z => le_antisymm (not_lt.1 fun c => d _ _ c z)
    (not_lt.1 fun c => d _ _ c ((hn _ (symmetric_shear_conjugation i)).1.associated_of_dvd (hn _ (symmetric_shear_conjugation j)).1 z).symm.dvd)⟩
theorem exists_transcendence_basis (κ : Type) [Field κ] : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra κ Ω) (x : Fin 3 → Ω),
    AlgebraicIndependent κ x ∧ ∀ a : Ω, IsAlgebraic (adjoin κ (Set.range x)) a := by
  haveI : Algebra.IsAlgebraic (GeneratedDegreeBound κ 2) (DifferentialGeneratingSystem κ) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have := ((IsTranscendenceBasis.mvPolynomial (Fin 3) κ).algebraMap_comp (A := DifferentialGeneratingSystem κ)).algebraMap_comp
    (A := AlgebraicClosure (DifferentialGeneratingSystem κ))
  exact ⟨AlgebraicClosure (DifferentialGeneratingSystem κ), inferInstance, inferInstance, inferInstance, _, this.1, this.isAlgebraic_field.1⟩
theorem degree_bound_pullback [IsAlgClosed κ] (eventually_distance_bound_of_rationality : polynomial_field_relation_condition_1) {f : DifferentialLieComparison κ 2} {A : GeneratedDegreeBound κ 2} (p : respects_degree_bound f A) : respects_degree_bound f (f.pull A) :=
  ⟨(f.singular_etale_pull_degree p.1).1, fun E e1 e2 => by
    obtain ⟨E', c1, -, c2⟩ := (eventually_distance_bound_of_rationality.1 κ 2 f).1 E e1
    obtain ⟨q, m, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := p.2 E' c1 ((c2 A).1 e2)
    refine ⟨q, 0 + 1 + m, bracket_quadratic_form_le, ?_⟩
    rw [DifferentialLieComparison.iterate_add_1, DifferentialLieComparison.pull_comp, DifferentialLieComparison.pow_succ_composition, DifferentialLieComparison.pull_comp, DifferentialLieComparison.pow_zero_eq_valuation_unit, DifferentialLieComparison.pull_identity]
    exact (c2 _).2 definable_formula_exists_arrays⟩
theorem not_algebraically_independent_triple {T : Type} [Fintype T] (W : IntermediateField κ Ω) (h : Algebra.trdeg κ W ≤ 2) (y : T → Ω)
    (a : Fintype.card T = 3) (b : ∀ t, y t ∈ W) : ¬ AlgebraicIndependent κ y := fun z => by
  have := (cardinal_le_trdeg_of_is_algebraic W y z fun t => isAlgebraic_algebraMap (⟨_, b t⟩ : W)).trans h
  rw [Cardinal.mk_fintype, a] at this
  norm_cast at this
theorem homogeneous_quotient_mem_subfield (x0 : x 0 ≠ 0) : ∃ W : IntermediateField κ Ω, W ≤ adjoin κ (exists_intermediate_field_with_indep_generators x) ∧ Algebra.trdeg κ W ≤ 2 ∧
    ∀ (a b : GeneratedDegreeBound κ 2) n, a.IsHomogeneous n → b.IsHomogeneous n → aeval x a / aeval x b ∈ W := by
  obtain ⟨W, hW⟩ : ∃ W, W = adjoin κ (Set.range fun i : Fin 2 => x i.succ / x 0) := ⟨_, rfl⟩
  have tez_100 : ∀ i, ((x 0)⁻¹ • x) i ∈ W := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · show (x 0)⁻¹ * x 0 ∈ W
      rw [inv_mul_cancel₀ x0]
      exact W.one_mem
    · rw [hW]
      exact subset_adjoin _ _ ⟨i, div_eq_inv_mul _ _⟩
  have twm_100 : ∀ a : GeneratedDegreeBound κ 2, aeval ((x 0)⁻¹ • x) a ∈ W := fun a =>
    ValuedFieldExtensions_6.aeval_mem_subring_of_coeff_mem W.toSubfield.toSubring tez_100 fun _ => W.algebraMap_mem _
  refine ⟨W, ?_, ?_, fun a b n p q => ?_⟩
  · rw [hW]
    exact adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨_, _, rfl⟩)
  · rw [hW]
    exact (valuation_rank_le_cardinal _).trans (Cardinal.mk_range_le.trans_eq (by simp))
  · rw [← mul_div_mul_left _ _ (pow_ne_zero n (inv_ne_zero x0)), ← E291425.aeval_smul_of_homogeneous_3 p, ← E291425.aeval_smul_of_homogeneous_3 q]
    exact div_mem (twm_100 a) (twm_100 b)

end
end AlgebraicCoordinates_1.admissible_local_sections
