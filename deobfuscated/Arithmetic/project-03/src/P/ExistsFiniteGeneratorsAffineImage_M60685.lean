module
public import P.ValuationEqOneOfOffBoundary_M34135

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial

namespace ResidueFieldSpecialization

variable {k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type} [Field k] [Field L] [Algebra k L] [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility]
  {R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility}

variable {ι : Type} {x : L} {y : ι → L}

theorem residue_independent_pow_mul (hx : Transcendental analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯ fun j => R.exists_surjective_residue_map_1 (y j)) :
    R.ResidueIndependentFamily fun q : ℕ × ι => x ^ q.1 * y q.2 := by
  have hxo := residue_independent_powers (R := R) hx
  refine ⟨fun q => mul_mem (hxo.mem q.1) (hy q.2), ?_⟩
  have hg : LinearIndependent analytic_growth_bound_of_local_estimates fun i : ℕ => AdjoinSimple.gen analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x) ^ i := by
    refine LinearIndependent.of_comp (analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯.val.toLinearMap) ?_
    convert hxo.linearIndependent using 1
    ext i
    simp [residue_map_pow]
  convert linearIndependent_smul hg hli using 1
  ext q
  simp [reduction_mul_of_le_one (hxo.mem q.1) (hy q.2), residue_map_pow, Algebra.smul_def]

private theorem sum_aeval_mul_eq_sum_coeff (s : Finset ι) (c : ι → k[X]) {N : ℕ} (hN : ∀ j ∈ s, (c j).natDegree < N) :
    ∑ j ∈ s, aeval x (c j) * y j = ∑ q ∈ Finset.range N ×ˢ s, (c q.2).coeff q.1 • (x ^ q.1 * y q.2) := by
  rw [Finset.sum_product_right]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [aeval_eq_sum_range' (hN j hj), Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => smul_mul_assoc _ _ _

private theorem nat_degree_lt_sup_succ (s : Finset ι) (c : ι → k[X]) :
    ∀ j ∈ s, (c j).natDegree < s.sup (fun j => (c j).natDegree) + 1 :=
  fun _ hj => Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (c j).natDegree) hj)

private theorem induced_valuation_coeff_bound (hx : Transcendental analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯ fun j => R.exists_surjective_residue_map_1 (y j)) (s : Finset ι) (c : ι → k[X]) {j : ι}
    (hj : j ∈ s) (i : ℕ) :
    R.induced_real_valuation (algebraMap k L ((c j).coeff i)) ≤ R.induced_real_valuation (∑ j ∈ s, aeval x (c j) * y j) := by
  have hN := nat_degree_lt_sup_succ s c
  by_cases hi : i < s.sup (fun j => (c j).natDegree) + 1
  · rw [sum_aeval_mul_eq_sum_coeff s c hN]
    exact (residue_independent_pow_mul hx hy hli).coefficient_valuation_le_sum_valuation _ (fun q => (c q.2).coeff q.1) (i := (i, j))
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, hj⟩)
  · rw [coeff_eq_zero_of_natDegree_lt ((hN j hj).trans_le (not_lt.mp hi)), map_zero, map_zero]
    exact zero_le

private theorem exists_coefficient_valuation_bound (hx : Transcendental analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯ fun j => R.exists_surjective_residue_map_1 (y j)) {s : Finset ι} (hs : s.Nonempty)
    (c : ι → k[X]) :
    ∃ j ∈ s, ∃ i, R.induced_real_valuation (∑ j ∈ s, aeval x (c j) * y j) = R.induced_real_valuation (algebraMap k L ((c j).coeff i)) := by
  rw [sum_aeval_mul_eq_sum_coeff s c (nat_degree_lt_sup_succ s c)]
  obtain ⟨q, hq, e⟩ := (residue_independent_pow_mul hx hy hli).valuation_sum_eq_coefficient
    ((Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)).product hs) (fun q => (c q.2).coeff q.1)
  exact ⟨q.2, (Finset.mem_product.mp hq).2, q.1, e⟩

private theorem polynomial_relation_coefficient_condition (hx : Transcendental analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯ fun j => R.exists_surjective_residue_map_1 (y j)) {s : Finset ι} {c : ι → k[X]}
    (h : ∑ j ∈ s, aeval x (c j) * y j = 0) {j : ι} (hj : j ∈ s) : c j = 0 := by
  ext i
  have := induced_valuation_coeff_bound hx hy hli s c hj i
  rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
  rw [coeff_zero]
  exact FaithfulSMul.algebraMap_injective k L (by rw [this, map_zero])

private theorem exists_polynomial_quotient_of_mem_adjoin_1 {g : L} (hg : g ∈ k⟮x⟯) :
    ∃ r q : k[X], aeval x q ≠ 0 ∧ g * aeval x q = aeval x r := by
  obtain ⟨r, q, rfl⟩ := (mem_adjoin_simple_iff (F := k) g).mp hg
  by_cases hq : aeval x q = 0
  · exact ⟨0, 1, by simp, by simp [hq]⟩
  · exact ⟨r, q, hq, div_mul_cancel₀ _ hq⟩

theorem linear_independent_of_algebraic_independent (hx : Transcendental analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯ fun j => R.exists_surjective_residue_map_1 (y j)) : LinearIndependent k⟮x⟯ y := by
  classical
  refine linearIndependent_iff'.mpr fun s g hg j hj => ?_
  choose r q hq hrq using fun l => exists_polynomial_quotient_of_mem_adjoin_1 (x := x) (g l).2
  have hQ : ∏ l ∈ s, aeval x (q l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => hq l
  have key : ∀ l ∈ s, (g l : L) * ∏ m ∈ s, aeval x (q m) = aeval x (r l * ∏ m ∈ s.erase l, q m) := by
    intro l hl
    rw [← Finset.mul_prod_erase s _ hl, ← mul_assoc, hrq l, map_mul, map_prod]
  have hg' : ∑ l ∈ s, (g l : L) * y l = 0 := by simpa only [Algebra.smul_def, IntermediateField.algebraMap_apply] using hg
  have hsum : ∑ l ∈ s, aeval x (r l * ∏ m ∈ s.erase l, q m) * y l = 0 := by
    calc _ = ∑ l ∈ s, ((g l : L) * ∏ m ∈ s, aeval x (q m)) * y l :=
          Finset.sum_congr rfl fun l hl => by rw [← key l hl]
      _ = (∏ m ∈ s, aeval x (q m)) * ∑ l ∈ s, (g l : L) * y l := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = 0 := by rw [hg', mul_zero]
  have h0 : (g j : L) * ∏ m ∈ s, aeval x (q m) = 0 := by
    rw [key j hj, polynomial_relation_coefficient_condition hx hy hli hsum hj, map_zero]
  exact_mod_cast (mul_eq_zero.mp h0).resolve_right hQ

theorem finrank_specialization_le [Mie_100 k L] (hx : Transcendental analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x)) :
    finrank analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯ ArithmeticCompatibility ≤ finrank k⟮x⟯ L := by
  have := finite_dimensional_adjoin_transcendental (transcendental_of_growth (R := R) hx)
  let b := Basis.ofVectorSpace analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯ ArithmeticCompatibility
  choose y hy hyr using fun j => exists_residue_factorization_preimage (R := R) (b j)
  have hli : LinearIndependent analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯ fun j => R.exists_surjective_residue_map_1 (y j) := by
    simpa only [hyr] using b.linearIndependent
  have hind := linear_independent_of_algebraic_independent hx hy hli
  have := hind.finite
  cases nonempty_fintype (Basis.ofVectorSpaceIndex analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯ ArithmeticCompatibility)
  rw [finrank_eq_card_basis b]
  exact hind.fintype_card_le_finrank

theorem IntegralDifferentialBasis.residue_independent_pow_mul_basis (h : R.IntegralDifferentialBasis x y) : R.ResidueIndependentFamily fun q : ℕ × ι => x ^ q.1 * y q.2 :=
  residue_independent_pow_mul h.dedekind_data_2.transcendental h.mem h.linearIndependent

theorem IntegralDifferentialBasis.linear_independent_of_algebraic_independent (h : R.IntegralDifferentialBasis x y) : LinearIndependent k⟮x⟯ y :=
  ResidueFieldSpecialization.linear_independent_of_algebraic_independent h.dedekind_data_2.transcendental h.mem h.linearIndependent

theorem IntegralDifferentialBasis.exists_finite_generators_affine_image [Mie_100 k L] (h : R.IntegralDifferentialBasis x y) : Finite ι := by
  have := finite_dimensional_adjoin_transcendental (transcendental_of_growth (R := R) h.dedekind_data_2.transcendental)
  exact h.linear_independent_of_algebraic_independent.finite

theorem IntegralDifferentialBasis.card_coordinate_extension [Fintype ι] (h : R.IntegralDifferentialBasis x y) : Fintype.card ι = finrank k⟮x⟯ L := by
  rw [← h.dedekind_data_2.finrank_eq, finrank_eq_card_basis (Basis.mk h.linearIndependent h.span_eq_top.ge)]

theorem IntegralDifferentialBasis.span_lifted_field_basis [Mie_100 k L] (h : R.IntegralDifferentialBasis x y) :
    Submodule.span k⟮x⟯ (Set.range y) = ⊤ := by
  have := finite_dimensional_adjoin_transcendental (transcendental_of_growth (R := R) h.dedekind_data_2.transcendental)
  have := h.exists_finite_generators_affine_image
  cases nonempty_fintype ι
  exact h.linear_independent_of_algebraic_independent.span_eq_top_of_card_eq_finrank' h.card_coordinate_extension

theorem IntegralDifferentialBasis.coefficient_valuation_le_sum_valuation [Fintype ι] (h : R.IntegralDifferentialBasis x y) (c : ι → k[X]) (j : ι) (i : ℕ) :
    R.induced_real_valuation (algebraMap k L ((c j).coeff i)) ≤ R.induced_real_valuation (∑ j, aeval x (c j) * y j) :=
  induced_valuation_coeff_bound h.dedekind_data_2.transcendental h.mem h.linearIndependent Finset.univ c
    (Finset.mem_univ j) i

theorem IntegralDifferentialBasis.valuation_aeval_sum_eq [Fintype ι] [Nonempty ι] (h : R.IntegralDifferentialBasis x y) (c : ι → k[X]) :
    ∃ j i, R.induced_real_valuation (∑ j, aeval x (c j) * y j) = R.induced_real_valuation (algebraMap k L ((c j).coeff i)) := by
  obtain ⟨j, -, i, e⟩ := exists_coefficient_valuation_bound h.dedekind_data_2.transcendental h.mem h.linearIndependent
    Finset.univ_nonempty c
  exact ⟨j, i, e⟩

theorem exists_coeff_valuation_eq (hx : Transcendental analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x)) (p : k[X]) :
    (∀ i, R.induced_real_valuation (algebraMap k L (p.coeff i)) ≤ R.induced_real_valuation (aeval x p)) ∧
      ∃ i, R.induced_real_valuation (aeval x p) = R.induced_real_valuation (algebraMap k L (p.coeff i)) := by
  have hy : ∀ _ : Unit, (1 : L) ∈ R.W := fun _ => R.W.one_mem
  have hli : LinearIndependent analytic_growth_bound_of_local_estimates⟮R.exists_surjective_residue_map_1 x⟯ fun _ : Unit => R.exists_surjective_residue_map_1 (1 : L) := by
    simp only [prime_local_projector_one]
    exact (linearIndependent_subsingleton_index_iff _).mpr fun _ => one_ne_zero
  have e : aeval x p = ∑ j : Unit, aeval x ((fun _ => p) j) * (fun _ => (1 : L)) j := by simp
  refine ⟨fun i => ?_, ?_⟩
  · rw [e]
    exact induced_valuation_coeff_bound (y := fun _ => (1 : L)) hx hy hli Finset.univ (fun _ => p) (Finset.mem_univ ()) i
  · obtain ⟨_, _, i, h⟩ := exists_coefficient_valuation_bound (y := fun _ => (1 : L)) hx hy hli Finset.univ_nonempty
      (fun _ => p)
    exact ⟨i, by rw [e]; exact h⟩

end ResidueFieldSpecialization

end w_arith.scalar_extension_condition_1
