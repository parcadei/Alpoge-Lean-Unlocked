import P.DerivationEmbeddingInvariance_M29818
import P.MapPowAndAevalOfMapMulRight_M81997
import P.GenericPointDegreeComparison_M31236
import P.ArithmeticCompatibilityOfThreeComparis_M97993

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.PrimeIdealExtensions
open Set ValuedFieldExtensions_3.DifferentialGeneratingSystem.J IntermediateField Submodule Filter
open UniformBounds_1.ValuedPolynomialExtensions_1.IteratedIdealBounds

variable {F K κ : Type} [Field F] [Field K] [Algebra F K] {M n : ℕ} {x : Fin M → K}

theorem exists_aeval_compatible_specialization {s : Fin n → K} (s0 : s ≠ 0) (g : ideal_set_condition F (range s)) (x : Fin M → K) : ∃ θ ≠ (0 : K), ∃ c, 0 < c ∧ ∀ i, θ * x i ∈ map_aeval_eq_zero_of_ker_le F s ^ c := by
  obtain ⟨o, (h : s o ≠ 0)⟩ := Function.ne_iff.1 s0
  have sum_vanishes_iff_on_uniqueness_sets : adjoin F (range fun j => s j / s o) = ⊤ := top_le_iff.1 (g.ge.trans (adjoin_le_iff.2 (by
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    rw [← div_div_div_cancel_right₀ h]
    exact div_mem (subset_adjoin F (range fun j => s j / s o) ⟨i, rfl⟩) (subset_adjoin F (range fun j => s j / s o) ⟨j, rfl⟩))))
  obtain ⟨d, d0, e⟩ := DifferentialGenerators.den (Z := span F (range fun j => s j / s o)) (subset_span ⟨o, div_self h⟩) (fun i => subset_span ⟨i, rfl⟩) sum_vanishes_iff_on_uniqueness_sets x
  obtain ⟨c, p, c0⟩ := (e.and (eventually_gt_atTop 0)).exists
  have le : span F {s o} * span F (range fun j => s j / s o) ≤ map_aeval_eq_zero_of_ker_le F s := by
    rw [span_mul_span]
    refine span_mono ?_
    rintro _ ⟨_, rfl, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, (mul_div_cancel₀ _ h).symm⟩
  refine ⟨s o ^ c * d, mul_ne_zero (pow_ne_zero _ h) d0, c, c0, fun i => pow_le_pow_left' le c ?_⟩
  rw [mul_pow, mul_assoc]
  exact mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) c) (p i)

theorem valuation_specialization [Fintype κ] {l : ℕ} {X : K} {e : Fin l → K} {h : κ → K} (o : 1 ∈ range x) (top : adjoin F (range x) = ⊤) (first_variable_not_mem_ideal : X ≠ 0) (hX : X ∈ range x)
    (he : ∀ j, X * e j ∈ range x) (e0 : ∀ j, e j ≠ 0) (exi_136 : ∀ i, ∃ A : Fin l → ℤ, h i = ∏ j, e j ^ A j) (tb : IsTranscendenceBasis F h) (d : K) :
    ∃ (P : MvPolynomial κ F) (γ : κ →₀ ℕ) (A B : ℕ), γ ∈ P.support ∧
      X ^ A * (∏ j, e j) ^ B * (MvPolynomial.aeval h P / (d * ∏ a, h a ^ γ a)) ∈ map_aeval_eq_zero_of_ker_le F x ^ A := by
  have hX' : X ∈ map_aeval_eq_zero_of_ker_le F x := subset_span hX
  have lie_bracket_eq_zero_of_ne (j) : X * e j ∈ map_aeval_eq_zero_of_ker_le F x := subset_span (he j)
  choose A hA using exi_136
  obtain ⟨p, hp, q, hq, r⟩ := valuation_eval_degree_bound first_variable_not_mem_ideal o top (arithmetic_compatibility_of_three_comparisons hX' lie_bracket_eq_zero_of_ne) (fun i => ⟨1, 0, by
    simpa [first_variable_not_mem_ideal] using show x i ∈ map_aeval_eq_zero_of_ker_le F x from subset_span (mem_range_self i)⟩) d⁻¹
  obtain ⟨P, P0, w⟩ := definable_formula_comp_1 tb (arithmetic_compatibility_of_three_comparisons hX' lie_bracket_eq_zero_of_ne) (fun i => hA i ▸ residue_factors_through_zmod hX' lie_bracket_eq_zero_of_ne e0 _) hp hq
  obtain ⟨γ, m⟩ := MvPolynomial.support_nonempty.2 P0
  obtain ⟨a, ν, t⟩ := mul_mem w (prod_mem (t := Finset.univ) fun i _ => pow_mem (show (h i)⁻¹ ∈ arithmetic_compatibility_of_three_comparisons hX' lie_bracket_eq_zero_of_ne by
    rw [hA, ← Finset.prod_inv_distrib]
    simpa only [Pi.neg_apply, zpow_neg] using residue_factors_through_zmod hX' lie_bracket_eq_zero_of_ne e0 (-A i)) (γ i))
  refine ⟨P, γ, a + ∑ j, (∑ j, ν j - ν j), ∑ j, ν j, m, ?_⟩
  · rw [pow_add (map_aeval_eq_zero_of_ker_le F x)]
    convert Submodule.mul_mem_mul t (compare_compatible_matrix_images hX' lie_bracket_eq_zero_of_ne (fun j => ∑ j, ν j - ν j) le_rfl) using 1
    have : (∏ j, e j) ^ ∑ j, ν j = (∏ j, e j ^ ν j) * ∏ j, e j ^ (∑ j, ν j - ν j) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j _ => by
        rw [← pow_add, Nat.add_sub_cancel' (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))]
    simp only [inv_pow, Finset.prod_inv_distrib]
    rw [this, ← r, div_eq_mul_inv, mul_inv, pow_add]
    ring

theorem polynomial_bound_of_valuation_bound (ch : UniformBounds_1.local_monomial_factorization_condition) : UniformBounds_1.embedding_product_combination_bound := by
  intro F K _ _ _ _ fg κ _ _ y D exists_valuation_comparison_family m m0 n s s0 kl g
  obtain ⟨Z₀, int_109⟩ := id fg
  obtain ⟨h_loc_18639, (n0 : s h_loc_18639 ≠ 0)⟩ := Function.ne_iff.1 s0
  have : Nonempty (Fin n) := ⟨h_loc_18639⟩
  obtain ⟨M, x, b, X, u, h1, h2, h3⟩ := ValuationSubmoduleCriteria.valuation_cover_of_finite_family (F := F) (α := (l : ℕ) × (Fin l → K) × (κ → K) × Fin n)
    (fun O _ _ _ s => DifferentialGenerators.valuation_prod_le_filtered_prod O s) (fun u => s u.2.2.2 ≠ 0 ∧ (∀ i, ∃ A : Fin u.1 → ℤ, u.2.2.1 i = ∏ j, u.2.1 j ^ A j) ∧
      s u.2.2.2 = (∏ j, u.2.1 j) * (eval_complexity_bound D u.2.2.1 / ∏ c, u.2.2.1 c) ^ m)
    (fun u => range u.2.1 ∪ range fun j => s j / s u.2.2.2) (fun _ => (finite_range _).union (finite_range _)) (fun O exists_invariant_of_bounded_degree => by
      obtain ⟨o, homogeneous_relation_matrix⟩ := Finite.exists_max fun j => O.valuation (s j)
      have p := ((Valuation.pos_iff _).2 n0).trans_le (homogeneous_relation_matrix h_loc_18639)
      obtain ⟨l, e, h, eva_101, q⟩ := ch F K fg κ y D exists_valuation_comparison_family m m0 _ ((Valuation.pos_iff _).1 p) (kl o) O exists_invariant_of_bounded_degree
      exact ⟨⟨l, e, h, o⟩, ⟨(Valuation.pos_iff _).1 p, q⟩, union_subset (range_subset_iff.2 eva_101) (range_subset_iff.2 fun j =>
        (O.valuation_le_one_iff _).1 ((map_div₀ _ _ _).trans_le ((div_le_one₀ p).2 (homogeneous_relation_matrix j))))⟩)
    ((finite_range y).union Z₀.finite_toSet)
  obtain ⟨L, hL⟩ := Finite.exists_le fun i => (u i).1
  choose e e1 e2 spe_100 using fun i => ValuationSubmoduleCriteria.generic_point_degree_comparison (hL i) (u i).2.1
  obtain ⟨N, hN⟩ := h3 (L + 2)
  obtain ⟨θ, t0, c, c0, hc⟩ := exists_aeval_compatible_specialization s0 g x
  have top : adjoin F (range x) = ⊤ := top_le_iff.1 (int_109.ge.trans (adjoin.mono _ _ _ ((subset_union_right.trans (subset_insert _ _)).trans h1)))
  have a1 (i) : X i ∈ range x := mul_one (X i) ▸ (h2 i).2.2 1 (.inl rfl)
  have a2 (i j) : X i * e i j ∈ range x := (h2 i).2.2 _ (insert_subset_insert subset_union_left (e1 i j))
  refine ⟨M, b, L, N, c, x, X, e, fun i => (u i).2.2.1, θ, ⟨(insert_subset_insert subset_union_left).trans h1, fun i =>
    ⟨(h2 i).2.1, a1 i, a2 i, (u i).2.2.2, (h2 i).1.1, fun j => ?_, ?_⟩, hN⟩, top, t0, c0, hc, fun i d _ => ?_⟩
  · rw [mul_div_assoc]
    exact (h2 i).2.2 _ (.inr (.inr ⟨j, rfl⟩))
  · rw [e2]
    exact (h2 i).1.2.2
  · obtain ⟨⟨p, q, r⟩, x0, -⟩ := h2 i
    rw [r, ← e2, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at p
    exact valuation_specialization (h1 (.inl rfl)) top x0 (a1 i) (a2 i) (fun j => p.1 j (Finset.mem_univ j))
      (fun a => (q a).elim fun A hA => (spe_100 i A).imp fun _ z => hA.trans z)
      (transcendence_basis_of_jacobian_ne_zero exists_valuation_comparison_family.tb fun z => p.2 (by rw [z, zero_div, zero_pow m0.ne'])) d

end UniformBounds_1.PrimeIdealExtensions
