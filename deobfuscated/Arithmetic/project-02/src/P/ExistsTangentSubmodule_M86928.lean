import P.SlopeComparisonHypotheses_M58392

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace subfield_valuation_criterion_1
open w_arith.PolynomialLinearAlgebra_1.Field Module IntermediateField
open scoped LaurentSeries

theorem is_integral_adjoin_iff_mem_all_valuation_subrings {k K : Type} [Field k] [Field K] [Algebra k K] (φ f : K) :
    IsIntegral (Algebra.adjoin k {φ}) f ↔
      ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → φ ∈ P → f ∈ P := by
  have key : ∀ P : ValuationSubring K, (Algebra.adjoin k {φ} : Set K) ⊆ P.toSubring ↔
      (∀ a, algebraMap k K a ∈ P) ∧ φ ∈ P := fun P =>
    ⟨fun h => ⟨fun a => h (Subalgebra.algebraMap_mem _ a), h (Algebra.subset_adjoin rfl)⟩,
      fun h x hx => by
        induction hx using Algebra.adjoin_induction with
        | mem x hx => exact hx ▸ h.2
        | algebraMap a => exact h.1 a
        | add x y _ _ hx hy => exact P.add_mem _ _ hx hy
        | mul x y _ _ hx hy => exact P.mul_mem _ _ hx hy⟩
  have h := SetLike.ext_iff.1
    (iInf_valuationSubring_superset (s := (Algebra.adjoin k {φ} : Set K))) f
  have e : Subring.closure (Algebra.adjoin k {φ} : Set K) = (Algebra.adjoin k {φ}).toSubring :=
    Subring.closure_eq (Algebra.adjoin k {φ}).toSubring
  rw [e, Subring.mem_iInf] at h
  refine Iff.trans h.symm ⟨fun H P h1 h2 => H ⟨P, (key P).2 ⟨h1, h2⟩⟩, fun H P => ?_⟩
  exact H P.1 ((key _).1 P.2).1 ((key _).1 P.2).2

theorem order_algebra_map_eq_zero {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩)
    (a : k) : (j (algebraMap k K a)).order = 0 := by
  rw [j.commutes, PolynomialLinearAlgebra_1.Genus_1.algebra_map_eq_single_zero_3]
  exact HahnSeries.order_C

theorem laurent_order_map_mul {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) {f h : K}
    (hf : f ≠ 0) (hh : h ≠ 0) : (j (f * h)).order = (j f).order + (j h).order := by
  rw [map_mul, HahnSeries.order_mul ((map_ne_zero j).2 hf) ((map_ne_zero j).2 hh)]

theorem order_map_inv_1 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (f : K) :
    (j f⁻¹).order = -(j f).order := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  · have := laurent_order_map_mul j hf (inv_ne_zero hf)
    rw [mul_inv_cancel₀ hf, map_one, HahnSeries.order_one] at this
    omega

theorem laurent_order_div_pow {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) {f y : K}
    (hf : f ≠ 0) (hy : y ≠ 0) (m : ℕ) :
    (j (f / y ^ m)).order = (j f).order - m * (j y).order := by
  have := laurent_order_map_mul j (div_ne_zero hf (pow_ne_zero m hy)) (pow_ne_zero m hy)
  rw [div_mul_cancel₀ _ (pow_ne_zero m hy), map_pow, HahnSeries.order_pow, nsmul_eq_mul] at this
  linarith

theorem laurent_embedding_smul {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (a : k)
    (f : K) : j (a • f) = a • j f := by
  rw [Algebra.smul_def, map_mul, j.commutes, PolynomialLinearAlgebra_1.Genus_1.laurent_series_smul_eq_mul]

def exists_tangent_submodule {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (N : ℕ) :
    Submodule k K where
  carrier := {f | regular_at_laurent_place j f ∧ ∀ i < -(N : ℤ), (j f).coeff i = 0}
  add_mem' := fun ha hb => ⟨fun P hP hz => add_mem (ha.1 P hP hz) (hb.1 P hP hz), fun n hn => by
    rw [map_add, HahnSeries.coeff_add, ha.2 n hn, hb.2 n hn, add_zero]⟩
  zero_mem' := ⟨fun P _ _ => zero_mem P, fun n _ => by rw [map_zero, HahnSeries.coeff_zero]⟩
  smul_mem' := fun a f hf =>
    ⟨fun P hP hz => Algebra.smul_def a f ▸ mul_mem (hP a) (hf.1 P hP hz), fun n hn => by
      rw [laurent_embedding_smul, HahnSeries.coeff_smul, hf.2 n hn, smul_zero]⟩

theorem tangent_submodule_mono {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) {N N' : ℕ}
    (h : N ≤ N') : exists_tangent_submodule j N ≤ exists_tangent_submodule j N' :=
  fun _ hf => ⟨hf.1, fun i hi => hf.2 i (by omega)⟩

theorem differential_mem_closure_of_uniformizer {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩}
    {y : K} (hy : regular_at_laurent_place j y) (h : (j y).order < 0) (f : K) : f ∈ exists_seq_lift_with_algebraic_extension k y ↔ regular_at_laurent_place j f := by
  change IsIntegral (Algebra.adjoin k {y}) f ↔ _
  rw [is_integral_adjoin_iff_mem_all_valuation_subrings]
  exact ⟨fun hf P hP hz => hf P hP (hy P hP hz), fun hf P hP h_loc_22316 => hf P hP ⟨y, h_loc_22316, h⟩⟩

theorem valuation_subring_of_laurent_order {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩} {y : K}
    {n : ℕ} {P₀ : ValuationSubring K} (h₀ : ∀ f, 0 ≤ (j f).order ↔ f ∈ P₀)
    (hp : ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) →
      (∀ z ∈ P, 0 ≤ (j z).order) → ∀ z, 0 ≤ (j z).order → z ∈ P)
    (hy : regular_at_laurent_place j y) (hn : (j y).order = -(n : ℤ)) (h0 : 0 < n) (m : ℕ) :
    bounded_degree_values k y m = exists_tangent_submodule j (n * m) := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero, HahnSeries.order_zero] at hn
    omega
  have e : {f | IsIntegral (Algebra.adjoin k {y}) f ∧
      IsIntegral (Algebra.adjoin k {y⁻¹}) (f / y ^ m)} = (exists_tangent_submodule j (n * m) : Set K) := by
    ext f
    change _ ↔ regular_at_laurent_place j f ∧ ∀ i < -((n * m : ℕ) : ℤ), (j f).coeff i = 0
    simp only [Set.mem_ofPred_eq]
    rw [is_integral_adjoin_iff_mem_all_valuation_subrings, is_integral_adjoin_iff_mem_all_valuation_subrings]
    have hoff : (∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → y ∈ P → f ∈ P) ↔
        regular_at_laurent_place j f :=
      ⟨fun hf P hP hz => hf P hP (hy P hP hz), fun hf P hP h_loc_22316 => hf P hP ⟨y, h_loc_22316, by omega⟩⟩
    rw [hoff]
    refine and_congr_right fun hf => ?_
    rcases eq_or_ne f 0 with rfl | eq_zero_of_rat_mul_integral
    · simp
    have key : (∀ i < -((n * m : ℕ) : ℤ), (j f).coeff i = 0) ↔ 0 ≤ (j (f / y ^ m)).order := by
      rw [← HahnSeries.le_order_iff_forall ((map_ne_zero j).2 eq_zero_of_rat_mul_integral), laurent_order_div_pow j eq_zero_of_rat_mul_integral hy0, hn]
      push_cast
      constructor <;> intro H <;> linarith
    rw [key]
    constructor
    · intro H
      refine (h₀ _).2 (H P₀ (fun a => (h₀ _).1 (order_algebra_map_eq_zero j a).ge) ((h₀ _).1 ?_))
      rw [order_map_inv_1]
      omega
    · intro H P hP h_loc_22316
      by_cases hz : ∃ z ∈ P, (j z).order < 0
      · rw [div_eq_mul_inv, ← inv_pow]
        exact mul_mem (hf P hP hz) (pow_mem h_loc_22316 m)
      · exact hp P hP (fun z h_loc_3506 => not_lt.1 fun h => hz ⟨z, h_loc_3506, h⟩) _ H
  change Submodule.span k _ = _
  rw [e, Submodule.span_eq]

theorem pole_space_finrank_of_nonzero_coeff {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (N : ℕ)
    [FiniteDimensional k (exists_tangent_submodule j (N + 1))]
    (hex : ∃ f ∈ exists_tangent_submodule j (N + 1), (j f).coeff (-((N + 1 : ℕ) : ℤ)) ≠ 0) :
    finrank k (exists_tangent_submodule j (N + 1)) = finrank k (exists_tangent_submodule j N) + 1 := by
  let L : exists_tangent_submodule j (N + 1) →ₗ[k] k :=
    { toFun := fun f => (j f.1).coeff (-((N + 1 : ℕ) : ℤ))
      map_add' := fun f g => by
        simp only [Submodule.coe_add, map_add, HahnSeries.coeff_add]
      map_smul' := fun a f => by
        simp only [Submodule.coe_smul, laurent_embedding_smul, HahnSeries.coeff_smul, smul_eq_mul,
          RingHom.id_apply] }
  have hL : Function.Surjective L := by
    obtain ⟨f, hf, h⟩ := hex
    intro c
    refine ⟨(c / (j f).coeff (-((N + 1 : ℕ) : ℤ))) • ⟨f, hf⟩, ?_⟩
    change (j ((c / (j f).coeff (-((N + 1 : ℕ) : ℤ))) • f)).coeff _ = c
    rw [laurent_embedding_smul, HahnSeries.coeff_smul, smul_eq_mul, div_mul_cancel₀ _ h]
  have exists_det_difference_representation : LinearMap.ker L = (exists_tangent_submodule j N).comap (exists_tangent_submodule j (N + 1)).subtype := by
    ext ⟨f, hf⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · intro h0
      refine ⟨hf.1, fun i hi => ?_⟩
      rcases lt_or_eq_of_le (show i ≤ -((N + 1 : ℕ) : ℤ) by omega) with h' | h'
      · exact hf.2 i h'
      · subst h'
        exact h0
    · intro h
      exact h.2 _ (by omega)
  have := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.2 hL, finrank_top, finrank_self, exists_det_difference_representation,
    (Submodule.comapSubtypeEquivOfLe (tangent_submodule_mono j (Nat.le_succ N))).finrank_eq] at this
  omega

end subfield_valuation_criterion_1

theorem subfield_valuation_criterion_1 : field_extension_condition_4 := by
  intro b k K _ _ _ _ g j hg ⟨t, ht⟩ y n hy hn h0
  have hl := b.absolute_value_extension_laws k K g j hg ⟨t, ht⟩
  have weight_difference_bound := (b.card_mul_error_le k K g j hg ⟨t, ht⟩).1
  have hneg : (j y).order < 0 := by omega
  obtain ⟨trace_bound_of_entry_bounds, hfd, exi_115⟩ :=
    hg.2 y fun ⟨a, e⟩ => hneg.ne (e ▸ subfield_valuation_criterion_1.order_algebra_map_eq_zero j a)
  obtain ⟨P₀, -, h₀⟩ := (b.valuation_condition_6 k K).2 j
  refine ⟨trace_bound_of_entry_bounds, ?_, fun f => subfield_valuation_criterion_1.differential_mem_closure_of_uniformizer hy hneg f⟩
  have h_loc_23654 := subfield_valuation_criterion_1.valuation_subring_of_laurent_order h₀ hl.2 hy hn h0
  have hfin : ∀ N, FiniteDimensional k (subfield_valuation_criterion_1.exists_tangent_submodule j N) := by
    intro N
    have := (b.dedekind_condition_11 k K ⟨y, trace_bound_of_entry_bounds, hfd⟩ y N trace_bound_of_entry_bounds).1
    rw [h_loc_23654] at this
    exact Submodule.finiteDimensional_of_le
      (subfield_valuation_criterion_1.tangent_submodule_mono j (Nat.le_mul_of_pos_left N h0))
  obtain ⟨B, hB⟩ := (Set.finite_of_encard_eq_coe weight_difference_bound.2).bddAbove
  have exists_square_parameter_configuration : ∀ N, B ≤ N → Module.finrank k (subfield_valuation_criterion_1.exists_tangent_submodule j (N + 1)) =
      Module.finrank k (subfield_valuation_criterion_1.exists_tangent_submodule j N) + 1 := by
    intro N hN
    have := hfin (N + 1)
    apply subfield_valuation_criterion_1.pole_space_finrank_of_nonzero_coeff
    have hnot : N + 1 ∉ {i : ℕ | ∀ f ∈ regular_away_from_pole_algebra j, f.order ≠ -(i : ℤ)} := fun h => by
      have := hB h
      omega
    simp only [Set.mem_ofPred_eq, not_forall, not_not] at hnot
    obtain ⟨F, hF, h_mem_1570⟩ := hnot
    obtain ⟨f, hf, rfl⟩ := (hl.1 F).1 hF
    have hF0 : j f ≠ 0 := fun h => by
      rw [h, HahnSeries.order_zero] at h_mem_1570
      omega
    refine ⟨f, ⟨hf, fun i hi => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩, ?_⟩
    exact h_mem_1570 ▸ mt HahnSeries.coeff_order_eq_zero.1 hF0
  have log_height_add_le_of_finrank_le : ∀ N a, B ≤ N → Module.finrank k (subfield_valuation_criterion_1.exists_tangent_submodule j (N + a)) =
      Module.finrank k (subfield_valuation_criterion_1.exists_tangent_submodule j N) + a := by
    intro N a hN
    induction a with
    | zero => rfl
    | succ a ih => rw [← add_assoc, exists_square_parameter_configuration _ (by omega), ih, add_assoc]
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 exi_115
  have h1 := hM (M + B + 1) (by omega)
  have h2 := hM (M + B + 1 + 1) (by omega)
  rw [h_loc_23654] at h1 h2
  have h3 := log_height_add_le_of_finrank_le (n * (M + B + 1)) n (le_trans (by omega) (Nat.le_mul_of_pos_left _ h0))
  rw [show n * (M + B + 1 + 1) = n * (M + B + 1) + n by ring, h3, add_mul, one_mul] at h2
  omega

end w_arith.SmoothCurve_1
