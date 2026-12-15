module
public import P.ConfigurationMapNormalization_M96589
public import P.IndicatorOfGenerateFrom_M34917
public import P.FgAdjoinAndIsTranscendenceBasis_M25435

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open NumberField AbcStatement_1 Polynomial has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

section Triangle

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

def indexed_power_term (D n : ℕ) (u v : A) (t : Fin (D + 1) × Fin n) : A :=
  if (t.1 : ℕ) + t.2 ≤ D then u ^ (t.1 : ℕ) * v ^ (t.2 : ℕ) else 0

def coefficient_grid_polynomial (D n : ℕ) (c : Fin (D + 1) × Fin n → R) : R[X][Y] :=
  ∑ t, if (t.1 : ℕ) + t.2 ≤ D then C (C (c t) * X ^ (t.1 : ℕ)) * Y ^ (t.2 : ℕ) else 0

theorem aeval_aeval_eq_sum_smul (u v : A) (D n : ℕ) (c : Fin (D + 1) × Fin n → R) :
    aevalAeval u v (coefficient_grid_polynomial D n c) = ∑ t, c t • indexed_power_term D n u v t := by
  simp only [coefficient_grid_polynomial, indexed_power_term, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp [Algebra.smul_def, mul_assoc]

theorem degree_box_polynomial_lt (D n : ℕ) (c : Fin (D + 1) × Fin n → R) : (coefficient_grid_polynomial D n c).degree < n := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun t _ => ?_
  split_ifs
  · rw [mem_degreeLT]
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast t.2.2)
  · exact Submodule.zero_mem _

theorem box_polynomial_degree_condition (D n : ℕ) (c : Fin (D + 1) × Fin n → R) : bivariate_total_degree_le_1 D (coefficient_grid_polynomial D n c) := by
  refine bivariate_total_degree_le_1.pol_100 _ fun t _ => ?_
  split_ifs with ht
  · refine ((bivariate_degree_constant (natDegree_C_mul_X_pow_le _ _)).mul (bivariate_degree_y.pow _)).mono ?_
    omega
  · intro i j hij
    simp at hij

theorem eq_box_polynomial_of_degree_condition {D n : ℕ} {q : R[X][Y]} (hq : q.degree < n) (hD : bivariate_total_degree_le_1 D q) :
    q = coefficient_grid_polynomial D n fun t => (q.coeff t.2).coeff t.1 := by
  have hsum {T : Type} [CommRing T] {r : T[X]} {m : ℕ} (h : r.degree < m) :
      ∑ i : Fin m, C (r.coeff i) * X ^ (i : ℕ) = r :=
    (sum_fin (fun i a => C a * X ^ i) (fun _ => by simp) h).trans (sum_C_mul_X_pow_eq r)
  have hc (j : ℕ) : ((q.coeff j)).degree < (D + 1 : ℕ) :=
    degree_le_natDegree.trans_lt <| by
      have := hD.coeff_degree_le_of_order j
      exact_mod_cast (show (q.coeff j).natDegree < D + 1 by omega)
  conv_lhs => rw [← hsum hq]
  simp only [coefficient_grid_polynomial, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← hsum (hc j)]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · have : (q.coeff j).coeff i = 0 := by
      by_contra h0
      exact h (hD _ _ h0)
    simp [this]

end Triangle

theorem span_range_mul_right_eq_map {F K : Type} [Field F] [Field K] [Algebra F K] {ι : Type} (w : ι → K) (c : K) :
    Submodule.span F (Set.range fun a => w a * c) =
      (Submodule.span F (Set.range w)).map (LinearMap.mulRight F c) := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

namespace ApproximateRootTranslations

variable {g d : ℕ} {X : ApproximateRootTranslations g d} {c : ℕ} {α : Type} [Fintype α] {e : α → X.K}
  {la la' : Fin 3 → α → Fin (c + 1)} {G G' : X.F[X][Y]}

abbrev doubled_finite_grid (g k : ℕ) : Type :=
  (Fin (k * (8 * g - 8) ^ 2 + 1) × Fin (8 * g - 8)) ⊕ (Fin (k * (8 * g - 8) ^ 2 + 1) × Fin (8 * g - 8))

def indexed_polynomial_pair_value (e : α → X.K) (la la' : Fin 3 → α → Fin (c + 1)) (G G' : X.F[X][Y]) (k : ℕ) : doubled_finite_grid g k → X.K :=
  Sum.elim
    (fun t => indexed_power_term _ _ (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) t /
      aevalAeval (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) (derivative G) ^ (k * (8 * g - 8)))
    fun t => -(indexed_power_term _ _ (triple_invariant (monomial_triple e la')) (ternary_expression (monomial_triple e la')) t *
      (rat_func_derivation X.F X.x (triple_invariant (monomial_triple e la')) / rat_func_derivation X.F X.x (triple_invariant (monomial_triple e la))) ^ k /
      aevalAeval (triple_invariant (monomial_triple e la')) (ternary_expression (monomial_triple e la')) (derivative G') ^ (k * (8 * g - 8)))

theorem linear_relation_span_criterion (hg : 2 ≤ g) (h : X.labelled_polynomial_condition e la G) (h' : X.labelled_polynomial_condition e la' G')
    (hcov : X.field_coordinate_relations e la la' G G') {k : ℕ} (hk : 0 < k) {ι : Type}
    (z : ι → doubled_finite_grid g k → X.F)
    (hz : ∀ c, ∑ i, c i • indexed_polynomial_pair_value e la la' G G' k i = 0 ↔ c ∈ Submodule.span X.F (Set.range z)) :
    Submodule.span X.F (Set.range fun a => (∑ t, z a (Sum.inl t) • indexed_polynomial_pair_value e la la' G G' k (Sum.inl t)) *
      rat_func_derivation X.F X.x (triple_invariant (monomial_triple e la)) ^ k) = X.exists_etale_factorization_1 k := by
  obtain ⟨-, hY, hD⟩ := h.local_factor_congruence
  obtain ⟨-, hY', hD'⟩ := h'.local_factor_congruence
  let Φ : (doubled_finite_grid g k → X.F) →ₗ[X.F] X.K := ∑ t, (LinearMap.proj (R := X.F) (φ := fun _ => X.F)
    (Sum.inl t : doubled_finite_grid g k)).smulRight
    (indexed_polynomial_pair_value e la la' G G' k (Sum.inl t) * rat_func_derivation X.F X.x (triple_invariant (monomial_triple e la)) ^ k)
  have hΦ : ∀ c, Φ c = (∑ t, c (Sum.inl t) • indexed_polynomial_pair_value e la la' G G' k (Sum.inl t)) *
      rat_func_derivation X.F X.x (triple_invariant (monomial_triple e la)) ^ k := fun c => by
    simp [Φ, Finset.sum_mul]
  have hinr : ∀ c : doubled_finite_grid g k → X.F, ∑ t, c (Sum.inr t) • indexed_polynomial_pair_value e la la' G G' k (Sum.inr t) =
      -((∑ t, c (Sum.inr t) • indexed_power_term _ _ (triple_invariant (monomial_triple e la')) (ternary_expression (monomial_triple e la')) t) *
        (rat_func_derivation X.F X.x (triple_invariant (monomial_triple e la')) / rat_func_derivation X.F X.x (triple_invariant (monomial_triple e la))) ^ k /
        aevalAeval (triple_invariant (monomial_triple e la')) (ternary_expression (monomial_triple e la')) (derivative G') ^ (k * (8 * g - 8))) :=
    fun c => by
      simp only [indexed_polynomial_pair_value, Sum.elim_inr, smul_neg, Finset.sum_neg_distrib, Finset.sum_div, Finset.sum_mul,
        smul_div_assoc, smul_mul_assoc]
  have hrel : ∀ c : doubled_finite_grid g k → X.F, ∑ i, c i • indexed_polynomial_pair_value e la la' G G' k i = 0 ↔
      ∑ t, c (Sum.inl t) • indexed_polynomial_pair_value e la la' G G' k (Sum.inl t) =
      (∑ t, c (Sum.inr t) • indexed_power_term _ _ (triple_invariant (monomial_triple e la')) (ternary_expression (monomial_triple e la')) t) *
        (rat_func_derivation X.F X.x (triple_invariant (monomial_triple e la')) / rat_func_derivation X.F X.x (triple_invariant (monomial_triple e la))) ^ k /
        aevalAeval (triple_invariant (monomial_triple e la')) (ternary_expression (monomial_triple e la')) (derivative G') ^ (k * (8 * g - 8)) :=
    fun c => by rw [Fintype.sum_sum_type, hinr, ← sub_eq_add_neg, sub_eq_zero]
  have hinl : ∀ c : doubled_finite_grid g k → X.F, ∑ t, c (Sum.inl t) • indexed_polynomial_pair_value e la la' G G' k (Sum.inl t) =
      aevalAeval (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) (coefficient_grid_polynomial _ _ fun t => c (Sum.inl t)) /
        aevalAeval (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) (derivative G) ^ (k * (8 * g - 8)) :=
    fun c => by
      simp only [indexed_polynomial_pair_value, Sum.elim_inl, aeval_aeval_eq_sum_smul, Finset.sum_div, smul_div_assoc]
  have hA : ∀ c, X.ReducedPolynomialRepresentative (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) G k (Φ c)
      (coefficient_grid_polynomial _ _ fun t => c (Sum.inl t)) := fun c =>
    ⟨degree_box_polynomial_lt _ _ _, box_polynomial_degree_condition _ _ _, by rw [hΦ, hinl]; field_simp⟩
  have hB : ∀ c, ∑ i, c i • indexed_polynomial_pair_value e la la' G G' k i = 0 →
      X.ReducedPolynomialRepresentative (triple_invariant (monomial_triple e la')) (ternary_expression (monomial_triple e la')) G' k (Φ c)
        (coefficient_grid_polynomial _ _ fun t => c (Sum.inr t)) := fun c hc =>
    ⟨degree_box_polynomial_lt _ _ _, box_polynomial_degree_condition _ _ _, by
      rw [hΦ, (hrel c).1 hc, aeval_aeval_eq_sum_smul]
      simp only [div_pow]
      field_simp⟩
  have hlo_136 : Submodule.span X.F (Set.range fun a => (∑ t, z a (Sum.inl t) • indexed_polynomial_pair_value e la la' G G' k (Sum.inl t)) *
      rat_func_derivation X.F X.x (triple_invariant (monomial_triple e la)) ^ k) = (Submodule.span X.F (Set.range z)).map Φ := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 2
    funext a
    exact (hΦ (z a)).symm
  rw [hlo_136]
  refine le_antisymm ?_ fun s hs => ?_
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact reduced_representative_comparison h h' hcov (hA (z a)) (hB (z a) ((hz _).2 (Submodule.subset_span ⟨a, rfl⟩)))
  obtain ⟨N, hN⟩ := h.ternary_monomial_estimate hg hk hs
  obtain ⟨N', hN'⟩ := h'.ternary_monomial_estimate hg hk hs
  let c : doubled_finite_grid g k → X.F := Sum.elim (fun t => (N.coeff t.2).coeff t.1) fun t => (N'.coeff t.2).coeff t.1
  have e1 : aevalAeval (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) (coefficient_grid_polynomial _ _ fun t => c (Sum.inl t)) =
      aevalAeval (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) N := by
    rw [eq_box_polynomial_of_degree_condition (q := N) hN.degree_lt hN.of_forall_coeff_eval]
    rfl
  have e2 : ∑ t, c (Sum.inr t) • indexed_power_term _ _ (triple_invariant (monomial_triple e la')) (ternary_expression (monomial_triple e la')) t =
      aevalAeval (triple_invariant (monomial_triple e la')) (ternary_expression (monomial_triple e la')) N' := by
    rw [eq_box_polynomial_of_degree_condition (q := N') hN'.degree_lt hN'.of_forall_coeff_eval, aeval_aeval_eq_sum_smul]
    rfl
  have n1 := eq_div_of_mul_eq (pow_ne_zero _ hD) hN.eq
  have power_growth_estimate_of_le_pow := eq_div_of_mul_eq (pow_ne_zero _ hD') hN'.eq
  refine ⟨c, (hz c).1 ((hrel c).2 ?_), ?_⟩
  · rw [hinl, e1, e2, n1, power_growth_estimate_of_le_pow]
    simp only [div_pow]
    field_simp
  · rw [hΦ, hinl, e1, n1]
    field_simp

end ApproximateRootTranslations

namespace pair_generated_subring

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o}

theorem sum_smul_mem_pair_generated_subring {ι : Type} [Fintype ι] (c : ι → compatible_sections_subring F H) {w : ι → ∀ o, K o}
    (hw : ∀ i, w i ∈ pair_generated_subring F H x y) :
    (fun o => ∑ i, (c i).1 o • w i o) ∈ pair_generated_subring F H x y := by
  convert sum_mem fun i (_ : i ∈ Finset.univ) => smul_mem_of_projector_data (c i) (hw i) using 1
  funext o
  simp [Finset.sum_apply]

end pair_generated_subring

end w_arith.scalar_extension_condition_1
