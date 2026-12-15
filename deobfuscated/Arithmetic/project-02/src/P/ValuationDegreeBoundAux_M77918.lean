import P.EquivariantRadialContraction_M76444

noncomputable section

open Filter
open scoped Classical Pointwise

namespace w_arith.ValuedFieldExtensions_5.RingExpr.FiniteEnumeration_18

variable (hS : radial_contraction_valuation_extension_condition) {K : Type} [Field K] (A : Subfield K)
include hS

theorem directional_estimate_nonneg (τ : supported_on K) (S : Finset K) : 0 ≤ τ.ana_100 S := ((hS K S S).1 τ).1

theorem directional_estimate_union (τ : supported_on K) (S T : Finset K) : τ.ana_100 (S ∪ T) = max (τ.ana_100 S) (τ.ana_100 T) :=
  ((hS K S T).1 τ).2.1

theorem estimate_singleton (τ : supported_on K) (a : K) : τ.ana_100 {a} = τ.v (τ.φ a) :=
  ((hS K {a} {a}).1 τ).2.2.2.1 a

theorem eventually_estimate_mul (S T : Finset K) : ∀ᶠ τ in gen K, τ.ana_100 (S * T) = τ.ana_100 S * τ.ana_100 T :=
  (hS K S T).2.mono fun _ h => h.1

theorem eventually_positive_directional_estimate {T : Finset K} (hT : ∃ t ∈ T, t ≠ 0) : ∀ᶠ τ in gen K, 0 < τ.ana_100 T :=
  (hS K T T).2.mono fun _ h => h.2.2 hT

theorem eventually_zero_of_no_nonzero {T : Finset K} (hT : ¬∃ t ∈ T, t ≠ 0) : ∀ᶠ τ in gen K, τ.ana_100 T = 0 :=
  (hS K T T).2.mono fun τ h => le_antisymm (not_lt.1 fun h' => hT (h.2.1 h')) (directional_estimate_nonneg hS τ T)

omit hS in
theorem finset_mul_subset {S T : Finset K} (hS' : (S : Set K) ⊆ A) (hT : (T : Set K) ⊆ A) :
    ((S * T : Finset K) : Set K) ⊆ A := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 (Finset.mem_coe.1 hx)
  exact A.mul_mem (hS' ha) (hT hb)

omit hS in
theorem coe_union_subset {S T : Finset K} (hS' : (S : Set K) ⊆ A) (hT : (T : Set K) ⊆ A) :
    ((S ∪ T : Finset K) : Set K) ⊆ A := by
  rw [Finset.coe_union]
  exact Set.union_subset hS' hT

omit hS in
theorem exists_ne_zero_mem_finset_mul {T T' : Finset K} (hT : ∃ t ∈ T, t ≠ 0) (hT' : ∃ t ∈ T', t ≠ 0) :
    ∃ t ∈ T * T', t ≠ 0 := by
  obtain ⟨t, ht, h0⟩ := hT
  obtain ⟨t', ht', h_loc_23187⟩ := hT'
  exact ⟨t * t', Finset.mul_mem_mul ht ht', mul_ne_zero h0 h_loc_23187⟩

omit hS in
theorem rational_adjoint_span_congr {f g : supported_on K → ℝ} (hf : Mat_100 A f) (h : ∀ᶠ τ in gen K, f τ = g τ) : Mat_100 A g := by
  obtain ⟨S, T, hS', hT, ht, hf⟩ := hf
  exact ⟨S, T, hS', hT, ht, (hf.and h).mono fun τ h => h.2 ▸ h.1⟩

theorem eventually_nonneg_of_adjoint_span {f : supported_on K → ℝ} (hf : Mat_100 A f) : ∀ᶠ τ in gen K, 0 ≤ f τ := by
  obtain ⟨S, T, -, -, -, hf⟩ := hf
  exact hf.mono fun τ h => h ▸ div_nonneg (directional_estimate_nonneg hS τ S) (directional_estimate_nonneg hS τ T)

theorem valuation_degree_bound_aux : ∀ᶠ τ in gen K, τ.ana_100 {1} = 1 :=
  eventually_field_hom_supported.one.mono fun τ h => by rw [estimate_singleton hS, h, map_one]

theorem rational_span_of_parametric_polynomial (f : ∀ τ : supported_on K, τ.k) (hf : NaturalScalarFamilyCondition A f) : Mat_100 A fun τ => τ.v (f τ) := by
  obtain ⟨a, ha, hf⟩ := hf
  refine ⟨{a}, {1}, by simp [ha], by simp, ⟨1, Finset.mem_singleton_self _, one_ne_zero⟩, ?_⟩
  filter_upwards [hf, valuation_degree_bound_aux hS] with τ h1 h2
  rw [h2, div_one, estimate_singleton hS, h1]

theorem monomial_relation_eq_zero : Mat_100 A fun _ => (0 : ℝ) := by
  refine ⟨{0}, {1}, by simp, by simp,
    ⟨1, Finset.mem_singleton_self _, one_ne_zero⟩, ?_⟩
  filter_upwards [eventually_zero_of_no_nonzero hS (T := {0}) (by simp)] with τ h
  rw [h, zero_div]

theorem subspace_map_comparison : Mat_100 A fun _ => (1 : ℝ) := by
  refine ⟨{1}, {1}, by simp, by simp,
    ⟨1, Finset.mem_singleton_self _, one_ne_zero⟩, ?_⟩
  filter_upwards [valuation_degree_bound_aux hS] with τ h
  rw [h, div_one]

theorem rational_adjoint_span_mul {f g : supported_on K → ℝ} (hf : Mat_100 A f) (hg : Mat_100 A g) : Mat_100 A fun τ => f τ * g τ := by
  obtain ⟨S, T, hSA, h_mem_380, ht, hf⟩ := hf
  obtain ⟨S', T', h_mem_785, h_loc_16018, ht', hg⟩ := hg
  refine ⟨S * S', T * T', finset_mul_subset A hSA h_mem_785, finset_mul_subset A h_mem_380 h_loc_16018, exists_ne_zero_mem_finset_mul ht ht', ?_⟩
  filter_upwards [hf, hg, eventually_estimate_mul hS S S', eventually_estimate_mul hS T T'] with τ h1 h2 h3 h4
  rw [h1, h2, h3, h4, div_mul_div_comm]

theorem rational_adjoint_span_inv {f : supported_on K → ℝ} (hf : Mat_100 A f) : Mat_100 A fun τ => (f τ)⁻¹ := by
  obtain ⟨S, T, hSA, h_mem_380, ht, hf'⟩ := hf
  by_cases hs : ∃ s ∈ S, s ≠ 0
  · exact ⟨T, S, h_mem_380, hSA, hs, hf'.mono fun τ h => by show (f τ)⁻¹ = _; rw [h, inv_div]⟩
  · refine rational_adjoint_span_congr A (monomial_relation_eq_zero hS A) ?_
    filter_upwards [hf', eventually_zero_of_no_nonzero hS hs] with τ h1 h2
    rw [h1, h2, zero_div, inv_zero]

theorem rational_adjoint_span_max {f g : supported_on K → ℝ} (hf : Mat_100 A f) (hg : Mat_100 A g) :
    Mat_100 A fun τ => max (f τ) (g τ) := by
  obtain ⟨S, T, hSA, h_mem_380, ht, hf⟩ := hf
  obtain ⟨S', T', h_mem_785, h_loc_16018, ht', hg⟩ := hg
  refine ⟨S * T' ∪ S' * T, T * T', coe_union_subset A (finset_mul_subset A hSA h_loc_16018) (finset_mul_subset A h_mem_785 h_mem_380),
    finset_mul_subset A h_mem_380 h_loc_16018, exists_ne_zero_mem_finset_mul ht ht', ?_⟩
  filter_upwards [hf, hg, eventually_estimate_mul hS S T', eventually_estimate_mul hS S' T, eventually_estimate_mul hS T T',
    eventually_positive_directional_estimate hS ht, eventually_positive_directional_estimate hS ht'] with τ h1 h2 h3 h4 h5 hb hd
  rw [h1, h2, directional_estimate_union hS, h3, h4, h5, ← max_div_div_right (mul_pos hb hd).le,
    mul_div_mul_right _ _ hd.ne', mul_comm (τ.ana_100 T) (τ.ana_100 T'), mul_div_mul_right _ _ hb.ne']

omit hS in
theorem min_eq_inv_max_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : min a b = (max a⁻¹ b⁻¹)⁻¹ := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (inv_anti₀ ha h), inv_inv]
  · rw [min_eq_right h, max_eq_right (inv_anti₀ hb h), inv_inv]

theorem rational_adjoint_span_min {f g : supported_on K → ℝ} (hf : Mat_100 A f) (hg : Mat_100 A g) :
    Mat_100 A fun τ => min (f τ) (g τ) := by
  obtain ⟨S, T, hSA, h_mem_380, ht, hf'⟩ := id hf
  obtain ⟨S', T', h_mem_785, h_loc_16018, ht', hg'⟩ := id hg
  by_cases hs : ∃ s ∈ S, s ≠ 0
  · by_cases hs' : ∃ s ∈ S', s ≠ 0
    · refine rational_adjoint_span_congr A (rational_adjoint_span_inv hS A (rational_adjoint_span_max hS A (rational_adjoint_span_inv hS A hf) (rational_adjoint_span_inv hS A hg))) ?_
      filter_upwards [hf', hg', eventually_positive_directional_estimate hS hs, eventually_positive_directional_estimate hS hs', eventually_positive_directional_estimate hS ht,
        eventually_positive_directional_estimate hS ht'] with τ h1 h2 p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul
      rw [min_eq_inv_max_inv (h1 ▸ div_pos p1 projection_eq_of_bracket_eq_zero) (h2 ▸ div_pos p2 transpose_mul_form_eq_form_mul)]
    · refine rational_adjoint_span_congr A (monomial_relation_eq_zero hS A) ?_
      filter_upwards [hg', eventually_zero_of_no_nonzero hS hs', eventually_nonneg_of_adjoint_span hS A hf] with τ h1 h2 h3
      rw [h1, h2, zero_div, min_eq_right h3]
  · refine rational_adjoint_span_congr A (monomial_relation_eq_zero hS A) ?_
    filter_upwards [hf', eventually_zero_of_no_nonzero hS hs, eventually_nonneg_of_adjoint_span hS A hg] with τ h1 h2 h3
    rw [h1, h2, zero_div, min_eq_left h3]

theorem rational_span_pow {f : supported_on K → ℝ} (hf : Mat_100 A f) (n : ℕ) : Mat_100 A fun τ => f τ ^ n := by
  induction n with
  | zero => exact rational_adjoint_span_congr A (subspace_map_comparison hS A) (Eventually.of_forall fun τ => (pow_zero _).symm)
  | succ n ih => exact rational_adjoint_span_congr A (rational_adjoint_span_mul hS A ih hf) (Eventually.of_forall fun τ => (pow_succ _ _).symm)

theorem rational_adjoint_span_prod (ι : Type) (s : Finset ι) (f : ι → supported_on K → ℝ) (hf : ∀ i ∈ s, Mat_100 A (f i)) :
    Mat_100 A fun τ => ∏ i ∈ s, f i τ := by
  induction s using Finset.induction_on with
  | empty => exact rational_adjoint_span_congr A (subspace_map_comparison hS A) (Eventually.of_forall fun τ => Finset.prod_empty.symm)
  | insert a s ha ih =>
    refine rational_adjoint_span_congr A (rational_adjoint_span_mul hS A (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))) ?_
    exact Eventually.of_forall fun τ => by rw [Finset.prod_insert ha]

theorem rational_adjoint_span_isup (ι : Type) [Finite ι] (f : ι → supported_on K → ℝ) (hf : ∀ i, Mat_100 A (f i)) :
    Mat_100 A fun τ => ⨆ i, f i τ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact rational_adjoint_span_congr A (monomial_relation_eq_zero hS A) (Eventually.of_forall fun τ => (Real.iSup_of_isEmpty _).symm)
  · have : Fintype ι := Fintype.ofFinite ι
    have key : ∀ (s : Finset ι) (hs : s.Nonempty), Mat_100 A fun τ => s.sup' hs fun i => f i τ := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => exact rational_adjoint_span_congr A (hf a) (Eventually.of_forall fun τ => (Finset.sup'_singleton _).symm)
      | cons a s ha hs ih =>
        refine rational_adjoint_span_congr A (rational_adjoint_span_max hS A (hf a) ih) (Eventually.of_forall fun τ => ?_)
        rw [Finset.sup'_cons hs]
    exact rational_adjoint_span_congr A (key Finset.univ Finset.univ_nonempty)
      (Eventually.of_forall fun τ => Finset.sup'_univ_eq_ciSup _)

theorem rational_adjoint_span_iinf (ι : Type) [Finite ι] (f : ι → supported_on K → ℝ) (hf : ∀ i, Mat_100 A (f i)) :
    Mat_100 A fun τ => ⨅ i, f i τ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact rational_adjoint_span_congr A (monomial_relation_eq_zero hS A) (Eventually.of_forall fun τ => (Real.iInf_of_isEmpty _).symm)
  · have : Fintype ι := Fintype.ofFinite ι
    have key : ∀ (s : Finset ι) (hs : s.Nonempty), Mat_100 A fun τ => s.inf' hs fun i => f i τ := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => exact rational_adjoint_span_congr A (hf a) (Eventually.of_forall fun τ => (Finset.inf'_singleton _).symm)
      | cons a s ha hs ih =>
        refine rational_adjoint_span_congr A (rational_adjoint_span_min hS A (hf a) ih) (Eventually.of_forall fun τ => ?_)
        rw [Finset.inf'_cons hs]
    exact rational_adjoint_span_congr A (key Finset.univ Finset.univ_nonempty)
      (Eventually.of_forall fun τ => Finset.inf'_univ_eq_ciInf _)

end w_arith.ValuedFieldExtensions_5.RingExpr.FiniteEnumeration_18

namespace w_arith.ValuedFieldExtensions_5.RingExpr

open FiniteEnumeration_18 in
theorem absolute_value_finite_family : intermediate_abs_comparison := fun hS _ _ A =>
  { congr := fun _ _ hf h => rational_adjoint_span_congr A hf h
    atom := rational_span_of_parametric_polynomial hS A
    zero := monomial_relation_eq_zero hS A
    one := subspace_map_comparison hS A
    mul := fun _ _ => rational_adjoint_span_mul hS A
    inv := fun _ => rational_adjoint_span_inv hS A
    pow := fun _ n hf => rational_span_pow hS A hf n
    max := fun _ _ => rational_adjoint_span_max hS A
    min := fun _ _ => rational_adjoint_span_min hS A
    prod := rational_adjoint_span_prod hS A
    sup := rational_adjoint_span_isup hS A
    inf := rational_adjoint_span_iinf hS A }

end w_arith.ValuedFieldExtensions_5.RingExpr
