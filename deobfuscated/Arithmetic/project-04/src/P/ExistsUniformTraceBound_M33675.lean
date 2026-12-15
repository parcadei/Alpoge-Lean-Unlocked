import P.ModelLiftingPrinciples_M96061
import P.FormallySmoothOfCharZero_M36615
import P.ExistsUpperTriangularFactor_M48237
import P.DerivationGeneratorEqOne_M33829

open KaehlerDifferential
open scoped TensorProduct

namespace w_arith.dyadic_derivation_condition.FieldGenerators_1

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem derivation_mul_div_mul {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : derivation_eval_quotient k (x * y) = derivation_eval_quotient k x + derivation_eval_quotient k y := by
  simp only [derivation_eval_quotient, Derivation.leibniz, smul_add, smul_smul, mul_inv]
  have h1 : x⁻¹ * y⁻¹ * x = y⁻¹ := by field_simp
  have h2 : x⁻¹ * y⁻¹ * y = x⁻¹ := by field_simp
  rw [h1, h2, add_comm]

variable (k) in
noncomputable def exi_114 (l : L → ℚ) (y : L) : Ω[L⁄k] × L := (derivation_eval_quotient k y, (l y : L))

variable {O : ValuationSubring L} {l : L → ℚ}

theorem trace_bound_mul_left [CharZero L] (hl : valuation_subring_functional_condition O l) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    exi_114 k l (x * y) = exi_114 k l x + exi_114 k l y := by
  ext
  · simp [exi_114, derivation_mul_div_mul hx hy]
  · simp [exi_114, hl.1 x y hx hy]

theorem log_deriv_one_eq_zero (hl : valuation_subring_functional_condition O l) : exi_114 k l (1 : L) = 0 := by
  ext
  · simp [exi_114, derivation_eval_quotient]
  · simp [exi_114, hl.2 1 (by simp)]

theorem log_deriv_div_3 [CharZero L] (hl : valuation_subring_functional_condition O l) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    exi_114 k l (x / y) = exi_114 k l x - exi_114 k l y := by
  have h := trace_bound_mul_left (k := k) hl (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h
  rw [h, add_sub_cancel_right]

theorem log_deriv_list_prod [CharZero L] (hl : valuation_subring_functional_condition O l) (s : Multiset L) (hs : ∀ x ∈ s, x ≠ 0) :
    exi_114 k l s.prod = (s.map (exi_114 k l)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [log_deriv_one_eq_zero hl]
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, x ≠ 0 := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have hp : s.prod ≠ 0 := Multiset.prod_ne_zero fun h => hs' 0 h rfl
    rw [Multiset.prod_cons, trace_bound_mul_left hl ha hp, ih hs', Multiset.map_cons, Multiset.sum_cons]

theorem trace_pair_decomposition {u s b : L} (hu : u ≠ 0) (hs : s ≠ 0) (hb : b ≠ 0) (h : u = s + b) :
    exi_114 k l u = (s / u) • exi_114 k l s + (b / u) • exi_114 k l b +
      (0, (l u : L) - s / u * l s - b / u * l b) := by
  ext
  · simp only [exi_114, derivation_eval_quotient, Prod.fst_add, Prod.smul_fst, smul_smul, add_zero]
    rw [h, Derivation.map_add, smul_add, ← h]
    congr 2 <;> field_simp
  · simp only [exi_114, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring

theorem rat_cast_mem_valuation_subring [CharZero k] (hk : ∀ a : k, algebraMap k L a ∈ O) (q : ℚ) : (q : L) ∈ O := by
  rw [← map_ratCast (algebraMap k L)]
  exact hk _

theorem valuation_scaled_difference_lt_one [CharZero k] (hk : ∀ a : k, algebraMap k L a ∈ O) (hl : valuation_subring_functional_condition O l) {x u : L}
    (hx : x ≠ 0) (hu : u ≠ 0) (hxu : O.valuation x ≤ O.valuation u) :
    O.valuation (x / u * ((l u : L) - l x)) < 1 := by
  rcases lt_or_eq_of_le hxu with hlt | heq
  · have hq : O.valuation ((l u : L) - l x) ≤ 1 := by
      rw [ValuationSubring.valuation_le_one_iff]
      exact O.sub_mem (rat_cast_mem_valuation_subring hk _) (rat_cast_mem_valuation_subring hk _)
    have hd : O.valuation (x / u) < 1 := by
      rw [map_div₀]
      exact (div_lt_one₀ ((Valuation.pos_iff _).2 hu)).2 hlt
    rw [map_mul]
    exact mul_lt_of_lt_of_le_one hd hq
  · have h1 : O.valuation (u / x) = 1 := by
      rw [map_div₀, heq, div_self]
      simpa using hu
    have h2 : l u = l x := by
      have := hl.1 x (u / x) hx (div_ne_zero hu hx)
      rw [mul_div_cancel₀ u hx, hl.2 _ h1, add_zero] at this
      exact this
    simp [h2]

theorem valuation_derivation_remainder_le [CharZero k] (hk : ∀ a : k, algebraMap k L a ∈ O) (hl : valuation_subring_functional_condition O l) {u s b : L}
    (hu : u ≠ 0) (hs : s ≠ 0) (hb : b ≠ 0) (h : u = s + b) (finite_family_of_valuation_bound : O.valuation s ≤ O.valuation u) :
    O.valuation ((l u : L) - s / u * l s - b / u * l b) < 1 := by
  have hbu : O.valuation b ≤ O.valuation u := by
    have : b = u - s := by rw [h]; ring
    rw [this]
    exact (Valuation.map_sub _ _ _).trans (max_le le_rfl finite_family_of_valuation_bound)
  have h1 : s / u + b / u = 1 := by rw [← add_div, ← h, div_self hu]
  have h2 : (l u : L) - s / u * l s - b / u * l b =
      s / u * ((l u : L) - l s) + b / u * ((l u : L) - l b) := by
    linear_combination (-(l u : L)) * h1
  rw [h2]
  exact Valuation.map_add_lt _ (valuation_scaled_difference_lt_one hk hl hs hu finite_family_of_valuation_bound) (valuation_scaled_difference_lt_one hk hl hb hu hbu)

theorem differential_weight_eq_map_domain [CharZero k] (E : IntermediateField k L) (t : L) (ht : Transcendental E t) :
    ∃ π : Ω[L⁄k] →ₗ[L] L, (∀ y ∈ E, π (D k L y) = 0) ∧ π (D k L t) = 1 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  set F := IntermediateField.adjoin E {t}
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
  set t' : F := ⟨t, IntermediateField.mem_adjoin_simple_self E t⟩
  have hD : D E F t' ≠ 0 := differential_transcendental_generator_ne_zero E L t ht
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual F Ω[F⁄E], φ (D E F t') ≠ 0 := by
    by_contra! h
    exact hD ((Module.forall_dual_apply_eq_zero_iff F _).1 h)
  set h_loc_3617 : Module.Dual F Ω[F⁄E] := (φ (D E F t'))⁻¹ • φ
  have hφ1 : h_loc_3617 (D E F t') = 1 := by simp [h_loc_3617, hφ]
  set g : L ⊗[F] Ω[F⁄E] →ₗ[L] L := h_loc_3617.baseChange L
  have hg : g (1 ⊗ₜ D E F t') = 1 := by simp [g, hφ1]
  set f := KaehlerDifferential.mapBaseChange E F L
  obtain ⟨f', hf'⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (injective_differential_base_change E F L))
  refine ⟨(g ∘ₗ f') ∘ₗ KaehlerDifferential.map k E L L, fun y hy => ?_, ?_⟩
  · have : D E L y = 0 := by
      rw [show y = algebraMap E L ⟨y, hy⟩ from rfl]
      exact (D E L).map_algebraMap _
    simp [KaehlerDifferential.map_D, this]
  · have hft : f (1 ⊗ₜ D E F t') = D E L t := by
      simp [f, KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D, t']
    have : f' (D E L t) = 1 ⊗ₜ D E F t' := by
      rw [← hft, ← LinearMap.comp_apply, hf', LinearMap.id_apply]
    simp [KaehlerDifferential.map_D, this, hg]

variable (k) in
noncomputable def exists_uniform_growth_exponent (l : L → ℚ) (π : Ω[L⁄k] →ₗ[L] L) (s : L) :
    (Ω[L⁄k] × L) →ₗ[L] Ω[L⁄k] × L :=
  LinearMap.id - LinearMap.smulRight (s • (π ∘ₗ LinearMap.fst L _ L)) (exi_114 k l s)

theorem growth_coefficient_eq_sum (π : Ω[L⁄k] →ₗ[L] L) (s : L) (x : Ω[L⁄k] × L) :
    exists_uniform_growth_exponent k l π s x = x - (s * π x.1) • exi_114 k l s := by
  simp [exists_uniform_growth_exponent]

theorem trace_mem_differential_span (E : IntermediateField k L) {y : L} (hy : y ∈ E) (hy0 : y ≠ 0) :
    exi_114 k l y ∈ differential_pair_span k O l E :=
  Submodule.subset_span (Or.inl ⟨y, ⟨hy, hy0⟩, rfl⟩)

theorem zero_pair_mem_differential_span_1 {c : L} (E : Set L) (hc : O.valuation c < 1) :
    ((0 : Ω[L⁄k]), c) ∈ differential_pair_span k O l E :=
  Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)

end w_arith.dyadic_derivation_condition.FieldGenerators_1

namespace w_arith.dyadic_derivation_condition

open FieldGenerators_1

theorem valuation_interfield_property_1 : exists_weighted_operator_degree_bound := by
  intro k L _ _ _ _ O l E _ t T hk hl ht hT
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨π, h_mem_914, h_ne_zero_799⟩ := differential_weight_eq_map_domain E t ht
  have hf : ∀ z : L, ∃ (c : E) (P Q : Multiset E), z ∈ T → z ≠ 0 → c ≠ 0 ∧
      z = algebraMap E L c * (P.map fun a => t - algebraMap E L a).prod /
        (Q.map fun a => t - algebraMap E L a).prod := by
    intro z
    by_cases h : z ∈ T ∧ z ≠ 0
    · obtain ⟨c, P, Q, hc, hz⟩ := exists_upper_triangular_factor E L t z (hT z h.1) h.2
      exact ⟨c, P, Q, fun _ _ => ⟨hc, hz⟩⟩
    · exact ⟨1, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose c P Q h_arg_3248 using hf
  set A : Multiset E := ∑ z ∈ T, (P z + Q z)
  obtain ⟨a0, ha0⟩ : ∃ a0 : E, ∀ a ∈ A,
      O.valuation (t - algebraMap E L a0) ≤ O.valuation (t - algebraMap E L a) := by
    by_cases eva_108 : A.toFinset.Nonempty
    · obtain ⟨a0, -, h⟩ := A.toFinset.exists_min_image
        (fun a : E => O.valuation (t - algebraMap E L a)) eva_108
      exact ⟨a0, fun a ha => h a (Multiset.mem_toFinset.2 ha)⟩
    · exact ⟨0, fun a ha => absurd ⟨a, Multiset.mem_toFinset.2 ha⟩ eva_108⟩
  have eva_108 : ∀ a : E, t - algebraMap E L a ≠ 0 := fun a h =>
    ht (by rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap a)
  set s : L := t - algebraMap E L a0 with hs
  have hs0 : s ≠ 0 := eva_108 a0
  have h_mem_1559 : ∀ y ∈ E, π (derivation_eval_quotient k y) = 0 := fun y hy => by simp [derivation_eval_quotient, h_mem_914 y hy]
  have h_surj_33 : π (derivation_eval_quotient k s) = s⁻¹ := by
    simp [derivation_eval_quotient, hs, h_ne_zero_799, h_mem_914 _ a0.2]
  have hfix : ∀ y ∈ E, exists_uniform_growth_exponent k l π s (exi_114 k l y) = exi_114 k l y := fun y hy => by
    simp [growth_coefficient_eq_sum, exi_114, h_mem_1559 y hy]
  have h_loc_20958 : ∀ μ : L, exists_uniform_growth_exponent k l π s ((0 : Ω[L⁄k]), μ) = (0, μ) := fun μ => by
    simp [growth_coefficient_eq_sum]
  have h_loc_5765 : exists_uniform_growth_exponent k l π s (exi_114 k l s) = 0 := by
    simp [growth_coefficient_eq_sum, exi_114, h_surj_33, hs0]
  have hfac : ∀ a ∈ A, exists_uniform_growth_exponent k l π s (exi_114 k l (t - algebraMap E L a)) ∈ differential_pair_span k O l E := by
    intro a ha
    by_cases idempotent_1 : a = a0
    · rw [idempotent_1, ← hs, h_loc_5765]
      exact zero_mem _
    set u := t - algebraMap E L a
    set b : L := algebraMap E L a0 - algebraMap E L a
    have h_loc_16184 : b ∈ E := E.sub_mem a0.2 a.2
    have analytic_polynomial_condition_of_special_linear : b ≠ 0 := fun h => idempotent_1 (by
      have := sub_eq_zero.1 h
      exact ((algebraMap E L).injective this).symm)
    have hu : u = s + b := by simp only [u, s, b]; ring
    rw [trace_pair_decomposition (eva_108 a) hs0 analytic_polynomial_condition_of_special_linear hu, map_add, map_add, map_smul, map_smul, h_loc_5765, smul_zero,
      zero_add, hfix b h_loc_16184, h_loc_20958]
    have finite_family_of_valuation_bound := ha0 a ha
    have hbu : O.valuation (b / u) ≤ 1 := by
      have : b = u - s := by rw [hu]; ring
      rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 (eva_108 a)), this]
      exact (Valuation.map_sub _ _ _).trans (max_le le_rfl finite_family_of_valuation_bound)
    refine add_mem ?_ (zero_pair_mem_differential_span_1 _ (valuation_derivation_remainder_le hk hl (eva_108 a) hs0 analytic_polynomial_condition_of_special_linear hu finite_family_of_valuation_bound))
    exact Submodule.smul_mem _ (⟨b / u, (O.valuation_le_one_iff _).1 hbu⟩ : O)
      (trace_mem_differential_span E h_loc_16184 analytic_polynomial_condition_of_special_linear)
  refine ⟨exists_uniform_growth_exponent k l π s, fun y hy c => ?_, fun z h_loc_16434 h_loc_8439 => ?_⟩
  · simp [growth_coefficient_eq_sum, h_mem_914 y hy]
  · obtain ⟨hc, hz⟩ := h_arg_3248 z h_loc_16434 h_loc_8439
    show exists_uniform_growth_exponent k l π s (exi_114 k l z) ∈ _
    have hmem : ∀ R : Multiset E, R ≤ A →
        exists_uniform_growth_exponent k l π s (exi_114 k l (R.map fun a => t - algebraMap E L a).prod) ∈
          differential_pair_span k O l E := by
      intro R hR
      have hlo_118 : ∀ x ∈ R.map fun a => t - algebraMap E L a, x ≠ 0 := by
        intro x hx
        obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hx
        exact eva_108 a
      rw [log_deriv_list_prod hl _ hlo_118, map_multiset_sum, Multiset.map_map, Multiset.map_map]
      exact multiset_sum_mem _ fun x hx => by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
        exact hfac a (Multiset.mem_of_le hR ha)
    have h_analytic_18 : P z + Q z ≤ A :=
      Finset.single_le_sum (f := fun z => P z + Q z) (fun _ _ => by simp) h_loc_16434
    have h_loc_6093 : P z ≤ A := (Multiset.le_add_right _ _).trans h_analytic_18
    have h_le_4957 : Q z ≤ A := (Multiset.le_add_left _ _).trans h_analytic_18
    have hc0 : algebraMap E L (c z) ≠ 0 := (map_ne_zero _).2 hc
    have hn : ∀ R : Multiset E, (R.map fun a => t - algebraMap E L a).prod ≠ 0 := fun R =>
      Multiset.prod_ne_zero fun h => by
        obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 h
        exact eva_108 a ha
    rw [hz, log_deriv_div_3 hl (mul_ne_zero hc0 (hn _)) (hn _), trace_bound_mul_left hl hc0 (hn _), map_sub, map_add,
      hfix (algebraMap E L (c z)) (c z).2]
    exact sub_mem (add_mem (trace_mem_differential_span E (c z).2 hc0) (hmem _ h_loc_6093)) (hmem _ h_le_4957)

end w_arith.dyadic_derivation_condition
