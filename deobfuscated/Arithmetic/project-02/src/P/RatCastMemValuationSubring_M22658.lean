module
public import P.Value_M26443
public import P.LocalFactorCongruence_M51870
public import P.FiniteSetWithZeroAndFinset_M97651
public import P.MatrixPolynomialMonic_M25115
public import P.CoeffLeDegreeOfNonneg_M60464
public import P.OuterCoeffMap_M88140
public import P.LocalFactorCongruence_M33268

@[expose] public section

noncomputable section

open NumberField Polynomial has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace compatible_sections_subring

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

theorem rat_cast_mem_valuation_subring (q : ℚ) : (fun o => (q : F o)) ∈ compatible_sections_subring F H := by
  have h1 := intCast_mem (compatible_sections_subring F H) q.num
  have h2 := inv_mem_of_residue_ne_zero (_root_.natCast_mem (compatible_sections_subring F H) q.den)
  convert (compatible_sections_subring F H).mul_mem h1 h2 using 1
  funext o
  simp [Rat.cast_def, div_eq_mul_inv]

theorem aeval_mem_valuation_ring_3 {ι : Type} (b : ι → ∀ o, F o) (hb : ∀ i, b i ∈ compatible_sections_subring F H) (p : MvPolynomial ι ℚ) :
    (fun o => MvPolynomial.aeval (fun i => b i o) p) ∈ compatible_sections_subring F H := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    convert rat_cast_mem_valuation_subring (F := F) (H := H) q using 1
    funext o
    simp
  | add p q hp hq =>
    convert (compatible_sections_subring F H).add_mem hp hq using 1
    funext o
    simp
  | mul_X p i hp =>
    convert (compatible_sections_subring F H).mul_mem hp (hb i) using 1
    funext o
    simp

theorem transform_coeff_mem (D : (compatible_sections_subring F H)[X]) (N i : ℕ) :
    (fun o => (indexed_polynomial_transform N (D.map (value_1 o))).coeff i) ∈ compatible_sections_subring F H := by
  refine mem_compatible_sections_of_piecewise (α := Fin (D.natDegree + 1) × Fin (D.natDegree + 1))
    (fun norm_bound_operator_action => ⟨fun o => (D.coeff norm_bound_operator_action.1).1 o * ((D.coeff norm_bound_operator_action.2).1 o)⁻¹,
      (compatible_sections_subring F H).mul_mem (D.coeff norm_bound_operator_action.1).2 (inv_mem_of_residue_ne_zero (D.coeff norm_bound_operator_action.2).2)⟩) fun o => ?_
  rw [indexed_polynomial_transform, coeff_X_pow_mul', coeff_mul_C]
  split_ifs with h
  · by_cases hk : i - (N - (D.map (value_1 o)).natDegree) ≤ D.natDegree
    · refine Or.inr ⟨(⟨_, Nat.lt_succ_of_le hk⟩,
        ⟨(D.map (value_1 o)).natDegree, Nat.lt_succ_of_le natDegree_map_le⟩), ?_⟩
      rw [leadingCoeff, coeff_map, coeff_map]
      rfl
    · refine Or.inl ?_
      rw [coeff_eq_zero_of_natDegree_lt (natDegree_map_le.trans_lt (not_le.1 hk)), zero_mul]
  · exact Or.inl rfl

theorem recursive_coeff_mem {r : ℕ} (B : ∀ o, (F o)[X]) (hB : ∀ o, (B o).Monic) (hr : ∀ o, (B o).natDegree = r)
    (hc : ∀ i, (fun o => (B o).coeff i) ∈ compatible_sections_subring F H) :
    (∀ j, (fun o => (recursive_polynomial_comp r (B o)).coeff j) ∈ compatible_sections_subring F H) ∧
      ∀ i, (fun o => recursive_matrix_polynomial_data r (B o) i) ∈ compatible_sections_subring F H := by
  obtain ⟨p, a, hpa⟩ := exists_universal_recursive_coeff r
  refine ⟨fun j => ?_, fun i => ?_⟩
  · convert aeval_mem_valuation_ring_3 (fun i : Fin r => fun o => (B o).coeff i) (fun i => hc i) (p j) using 1
    funext o
    exact (hpa (F o) (B o) (hB o) (hr o)).1 j
  · convert aeval_mem_valuation_ring_3 (fun i : Fin r => fun o => (B o).coeff i) (fun i => hc i) (a i) using 1
    funext o
    exact (hpa (F o) (B o) (hB o) (hr o)).2 i

end compatible_sections_subring

theorem exists_distinct_representatives {N : ℕ} (p : Fin N → Fin N → Prop) :
    ∃ (r : ℕ) (first : Fin r → Fin N), ∀ (K : Type) (v : Fin N → K), (∀ i j, p i j ↔ v i = v j) →
      Function.Injective (fun k => v (first k)) ∧ ∀ i, ∃ k, v (first k) = v i := by
  classical
  set T : Finset (Fin N) := Finset.univ.filter fun i => ∀ j, p j i → i ≤ j
  refine ⟨T.card, fun k => (T.equivFin.symm k).1, fun K v wed_100 => ⟨fun k k' h_le_515 => ?_, fun i => ?_⟩⟩
  · have h1 := (Finset.mem_filter.1 (T.equivFin.symm k).2).2
    have h2 := (Finset.mem_filter.1 (T.equivFin.symm k').2).2
    have hle := h2 _ ((wed_100 _ _).2 h_le_515)
    have has_independent_restrictions := h1 _ ((wed_100 _ _).2 h_le_515.symm)
    exact T.equivFin.symm.injective (Subtype.ext (le_antisymm has_independent_restrictions hle))
  · have eva_108 : (Finset.univ.filter fun j => p j i).Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, (wed_100 i i).2 rfl⟩⟩
    set j := (Finset.univ.filter fun j => p j i).min' eva_108
    have hj : p j i := (Finset.mem_filter.1 (Finset.min'_mem _ eva_108)).2
    have h_loc_10535 : j ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j' hj' => Finset.min'_le (Finset.univ.filter fun j => p j i) j'
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, (wed_100 _ _).2 (((wed_100 _ _).1 hj').trans ((wed_100 _ _).1 hj))⟩)⟩
    refine ⟨T.equivFin ⟨j, h_loc_10535⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact (wed_100 _ _).1 hj

namespace ApproximateRootTranslations

variable {g d c : ℕ} {X : ApproximateRootTranslations g d} {α : Type} [Fintype α] {e : α → X.K} {la : Fin 3 → α → Fin (c + 1)}
  {G : X.F[X][Y]}

theorem labelled_polynomial_condition.transformed_outer_coeff_nat_degree (hg : 2 ≤ g) (h : X.labelled_polynomial_condition e la G) :
    (indexed_polynomial_transform (2 * (8 * g - 8) ^ 2) (outer_coeff (8 * g - 8) G)).Monic ∧
      (indexed_polynomial_transform (2 * (8 * g - 8) ^ 2) (outer_coeff (8 * g - 8) G)).natDegree = 2 * (8 * g - 8) ^ 2 := by
  have hc : SmoothPlanePresentation _ _ _ := h
  obtain ⟨-, weight_le, h_le_2249, -⟩ := hc.energy_gap_le_perturbed_norm_sq.transform_of_bidegree_condition (h.nat_degree_eq hg) (h.of_forall_coeff_eval hg) rfl
  exact ⟨weight_le, h_le_2249⟩

theorem labelled_polynomial_condition.outer_coeff_degree_bound (hg : 2 ≤ g) (h : X.labelled_polynomial_condition e la G) {ι : Type} {a : ι → X.F}
    (ha : ∀ i, ∃ k, a k = recursive_matrix_polynomial_data (2 * (8 * g - 8) ^ 2)
      (indexed_polynomial_transform (2 * (8 * g - 8) ^ 2) (outer_coeff (8 * g - 8) G)) i) :
    coeff_eq_one_and_nat_degree_le (2 * (8 * g - 8) ^ 2).factorial
        (recursive_polynomial_comp (2 * (8 * g - 8) ^ 2) (indexed_polynomial_transform (2 * (8 * g - 8) ^ 2) (outer_coeff (8 * g - 8) G))) ∧
      ∀ t : X.L, t = algebraMap X.K X.L (aeval (triple_invariant (monomial_triple e la))
        (recursive_polynomial_comp (2 * (8 * g - 8) ^ 2) (indexed_polynomial_transform (2 * (8 * g - 8) ^ 2) (outer_coeff (8 * g - 8) G)))) →
      ∀ P : PadicComplexValuation X.exists_seq_lift_with_algebraic_extension X.L, P.1 (algebraMap X.K X.L (triple_invariant (monomial_triple e la))) ≤ 1 →
        (∀ i, P.ev t ≠ algebraMap X.F X.exists_seq_lift_with_algebraic_extension (a i)) → P.valuation_pow_degree_le_of_total_degree_le (t - algebraMap X.exists_seq_lift_with_algebraic_extension X.L (P.ev t)) = 1 := by
  have hc : SmoothPlanePresentation _ _ _ := h
  have hp := hc.energy_gap_le_perturbed_norm_sq
  rw [show triple_invariant (fun i => algebraMap X.K X.L (monomial_triple e la i)) = algebraMap X.K X.L (triple_invariant (monomial_triple e la))
      from (map_div₀ _ _ _).symm,
    show ternary_expression (fun i => algebraMap X.K X.L (monomial_triple e la i)) = algebraMap X.K X.L (ternary_expression (monomial_triple e la))
      from (map_div₀ _ _ _).symm] at hp
  obtain ⟨-, -, -, h_loc_542, h_loc_13041, hspec⟩ := hp.transform_of_bidegree_condition (h.nat_degree_eq hg) (h.of_forall_coeff_eval hg) rfl
  refine ⟨degree_condition_of_monic h_loc_542 h_loc_13041, fun t ht P hx ha' => ?_⟩
  have h_le_7775 : (G.map (mapRingHom (algebraMap X.F X.exists_seq_lift_with_algebraic_extension))).natDegree = 8 * g - 8 := by
    rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.exists_seq_lift_with_algebraic_extension).injective), h.nat_degree_eq hg]
  have hae : aeval (algebraMap X.K X.L (triple_invariant (monomial_triple e la)))
      ((recursive_polynomial_comp (2 * (8 * g - 8) ^ 2) (indexed_polynomial_transform (2 * (8 * g - 8) ^ 2) (outer_coeff (8 * g - 8) G))).map
        (algebraMap X.F X.exists_seq_lift_with_algebraic_extension)) = t := by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, ht]
  have key := hp.padic_eval_of_avoidance (a := fun i => algebraMap X.F X.exists_seq_lift_with_algebraic_extension
    (recursive_matrix_polynomial_data (2 * (8 * g - 8) ^ 2) (indexed_polynomial_transform (2 * (8 * g - 8) ^ 2) (outer_coeff (8 * g - 8) G)) i))
    (fun b hb => hspec b (by rwa [h_le_7775] at hb)) hx (fun i => by
      obtain ⟨k, hk⟩ := ha i
      rw [hae, ← hk]
      exact ha' k)
  rw [hae] at key
  exact key.2.2

end ApproximateRootTranslations

theorem ApproximateRootTranslations.compare_labelled_polynomials {s : WeightedBasisData} {d : ℕ} {X : ApproximateRootTranslations s.σ.g d}
    {e : Fin (dimension_degree_bound s.σ.g d) → X.K} (γ : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d) (h_loc_84 : ∀ c, ∃ G, X.labelled_polynomial_condition e (γ c) G)
    {G₀ G₁ : X.F[X][Y]} (h₀ : X.labelled_polynomial_condition e (γ s.σ.subfield_degree_condition_holds_1) G₀) (h₁ : X.labelled_polynomial_condition e (γ (s.σ.base 1)) G₁)
    (hcov : X.field_coordinate_relations e (γ (s.σ.base 0)) (γ (s.σ.base 1)) G₀ G₁)
    (h_loc_14836 : ∀ P : PadicComplexValuation X.exists_seq_lift_with_algebraic_extension X.L,
      P.valuation_pow_degree_le_of_total_degree_le (algebraMap X.K X.L (monomial_triple e (γ s.σ.subfield_degree_condition_holds_1) 0)) + X.polarization_single_add_sub P ≤ 1)
    (hd : s.β.d = (2 * (8 * s.σ.g - 8) ^ 2).factorial) (hr : 2 ≤ s.β.r) {a : Fin s.β.r → X.F}
    (ha : Function.Injective a)
    (com_102 : ∀ i, ∃ k, a k = recursive_matrix_polynomial_data (2 * (8 * s.σ.g - 8) ^ 2)
      (indexed_polynomial_transform (2 * (8 * s.σ.g - 8) ^ 2) (outer_coeff (8 * s.σ.g - 8) G₀)) i)
    (h_cont_47 : ∀ l (hl : l ∉ X.S), ∃ c c' : s.σ.Γ, X.finite_ball_tower_compatibility e (X.place l hl) (γ c) (γ c')) :
    ∃ C : LocalPolynomialData γ X e, C.π = recursive_polynomial_comp (2 * (8 * s.σ.g - 8) ^ 2)
      (indexed_polynomial_transform (2 * (8 * s.σ.g - 8) ^ 2) (outer_coeff (8 * s.σ.g - 8) G₀)) ∧ C.a = a := by
  classical
  choose G hG using h_loc_84
  have hG₀ : G (s.σ.base 0) = G₀ := (hG _).coordinate_data_of_field_condition.plane_interpolation_bound h₀.coordinate_data_of_field_condition
  have hG₁ : G (s.σ.base 1) = G₁ := (hG _).coordinate_data_of_field_condition.plane_interpolation_bound h₁.coordinate_data_of_field_condition
  obtain ⟨h_monic_17, h_loc_19016⟩ := h₀.outer_coeff_degree_bound s.σ.two_le com_102
  refine ⟨⟨G, recursive_polynomial_comp (2 * (8 * s.σ.g - 8) ^ 2)
      (indexed_polynomial_transform (2 * (8 * s.σ.g - 8) ^ 2) (outer_coeff (8 * s.σ.g - 8) G₀)), a,
    fun l => if hl : l ∈ X.S then (s.σ.subfield_degree_condition_holds_1, s.σ.subfield_degree_condition_holds_1) else
      ((h_cont_47 l hl).choose, (h_cont_47 l hl).choose_spec.choose), hG, ?_, h_loc_14836, ?_, hr, ha, h_loc_19016, fun l hl => ?_⟩,
    rfl, rfl⟩
  · rw [hG₀, hG₁]
    exact hcov
  · rw [hd]
    exact h_monic_17
  · simp only [hl, ↓reduceDIte]
    exact (h_cont_47 l hl).choose_spec.choose_spec

end w_arith.scalar_extension_condition_1
