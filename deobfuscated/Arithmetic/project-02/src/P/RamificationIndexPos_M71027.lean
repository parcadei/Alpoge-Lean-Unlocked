module
public import P.ExistsRescaledParameterBounds_M09545

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace has_bounded_polynomial_representation.V

variable {k F k' E k'' G : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F] [Field k']
  [IsAlgClosed k'] [Field E] [Algebra k' E] [Mie_100 k' E] [Field k''] [IsAlgClosed k''] [Field G]
  [Algebra k'' G] [Mie_100 k'' G]

omit [Mie_100 k F] [Mie_100 k' E] in
theorem map_transcendental (m : DifferentialLieComparison k F k' E) {t : F} (h : Transcendental k t) : Transcendental k' (m.φ t) :=
  transcendental_iff_not_mem_range.2 fun ⟨a, ha⟩ => transcendental_iff_not_mem_range.1 h ⟨m.σ.symm a, m.φ.injective (by rw [m.comm, m.σ.apply_symm_apply, ha])⟩

omit [IsAlgClosed k] [Mie_100 k F] in
theorem transcendental_ne_zero_2 {t : F} (h : Transcendental k t) : t ≠ 0 := fun z => h (z ▸ isAlgebraic_zero)

omit [IsAlgClosed k] [Mie_100 k F] [IsAlgClosed k'] [Mie_100 k' E] in
theorem adjoin_simple_map_subfield (m : DifferentialLieComparison k F k' E) (t : F) : k'⟮m.φ t⟯.toSubfield = k⟮t⟯.toSubfield.map m.φ := by
  rw [adjoin_toSubfield, adjoin_toSubfield, RingHom.map_field_closure, Set.image_union,
    Set.image_singleton, ← Set.range_comp, show m.φ ∘ algebraMap k F = algebraMap k' E ∘ m.σ from
      funext m.comm, m.σ.surjective.range_comp]

omit [IsAlgClosed k] [Mie_100 k F] [IsAlgClosed k'] [Mie_100 k' E] in
theorem finrank_map_eq_mul (m : DifferentialLieComparison k F k' E) (A : Subfield F) : finrank (A.map m.φ) E = finrank A F * m.finrank_adjoin_le_card_of_galois_labels := by
  rw [DifferentialLieComparison.finrank_adjoin_le_card_of_galois_labels, m.φ.fieldRange_eq_map, ← Subfield.relfinrank_mul_finrank_top ((Subfield.gc_map_comap m.φ).monotone_l le_top),
    Subfield.relfinrank_map_map, Subfield.relfinrank_top_right]

theorem over_residue_specialization (m : DifferentialLieComparison k F k' E) (Q : PadicComplexValuation k' E) : m.Over Q (m.exists_residue_specialization Q) := by
  obtain ⟨t, ht, -⟩ := Mie_100.ex (k := k) (F := F)
  obtain ⟨P, hP⟩ := exists_coefficient_list (k := k) (Q.1.valuationSubring.comap m.φ) (fun z => by
    have w : ∀ f, Q.1 (m.φ f) ≤ 1 := fun f => z.ge (ValuationSubring.mem_top f)
    have a := Q.from_spec_eval_of_is_affine_open (w t)
    have b := w (t - algebraMap k F (m.σ.symm (Q.ev (m.φ t))))⁻¹
    rw [map_inv₀, map_sub, m.comm, m.σ.apply_symm_apply, map_inv₀, inv_le_one₀ (Q.1.pos_iff.2
      fun e => transcendental_iff_not_mem_range.1 (map_transcendental m ht) ⟨_, (sub_eq_zero.1 e).symm⟩)] at b
    exact a.not_ge b) fun a => (Q.valuation_exponent_nonneg _).1 (by rw [m.comm, Q.order_constant_eq_zero])
  exact Classical.epsilon_spec (p := m.Over Q) ⟨P, hP⟩

theorem exists_transcendental_single_zero (P : PadicComplexValuation k F) : ∃ t : F, Transcendental k t ∧ ∀ R : PadicComplexValuation k F, 0 < R.valuation_pow_degree_le_of_total_degree_le t ↔ R = P := by
  obtain ⟨t, ht, -⟩ := Mie_100.ex (k := k) (F := F)
  obtain ⟨n, a, b, ha, hb, -, rfl⟩ := compatible_family_eq_expansion P t
  obtain ⟨s, s1, s2⟩ : ∃ s ∈ galois_double_theta_translate (n • field_range_le_of_ratios_generate P), Transcendental k s := by
    by_contra! c
    exact ht ((div_eq_mul_inv a b).symm ▸ (not_not.1 (c a ha)).mul (not_not.1 (c b hb)).inv)
  have i : Transcendental k s⁻¹ := fun h => s2 (IsAlgebraic.inv_iff.1 h)
  have k : ∀ R : PadicComplexValuation k F, 0 < R.valuation_pow_degree_le_of_total_degree_le s⁻¹ → R = P := fun R h => by
    by_contra c
    have := (mem_divisor_space_iff_2 (transcendental_ne_zero_2 s2)).1 s1 R
    rw [← zpow_neg_one, R.valuation_exponent_zpow_1] at h
    simp [Ne.symm c] at this
    omega
  refine ⟨_, i, fun R => ⟨k R, fun e => ?_⟩⟩
  obtain ⟨R', h⟩ := specialization_comparison i 0
  rw [map_zero, sub_zero, ← R'.valuation_factor_pos_of_finite (transcendental_ne_zero_2 i)] at h
  rwa [e, ← k R' h]

theorem DifferentialLieComparison.exists_finite_generators_affine_image (m : DifferentialLieComparison k F k' E) : FiniteDimensional m.φ.fieldRange E := by
  obtain ⟨t, ht, -⟩ := Mie_100.ex (k := k) (F := F)
  have := finite_dimensional_adjoin_transcendental (map_transcendental m ht)
  have h : k'⟮m.φ t⟯.toSubfield ≤ m.φ.fieldRange := by
    rw [adjoin_simple_map_subfield, m.φ.fieldRange_eq_map]
    exact (Subfield.gc_map_comap m.φ).monotone_l le_top
  let _ : Algebra k'⟮m.φ t⟯ m.φ.fieldRange := (Subfield.inclusion h).toAlgebra
  have : IsScalarTower k'⟮m.φ t⟯ m.φ.fieldRange E := .of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite k'⟮m.φ t⟯ _ _

theorem DifferentialLieComparison.flag_rank_pos (m : DifferentialLieComparison k F k' E) : 0 < m.finrank_adjoin_le_card_of_galois_labels := have := m.exists_finite_generators_affine_image; finrank_pos

theorem DifferentialLieComparison.polynomial_growth_filtration_mul (n : DifferentialLieComparison k' E k'' G) (m : DifferentialLieComparison k F k' E) :
    (n.comp m).finrank_adjoin_le_card_of_galois_labels = n.finrank_adjoin_le_card_of_galois_labels * m.finrank_adjoin_le_card_of_galois_labels := by
  rw [mul_comm, DifferentialLieComparison.finrank_adjoin_le_card_of_galois_labels, ← show _ = (n.comp m).φ.fieldRange from RingHom.map_fieldRange n.φ m.φ]
  exact finrank_map_eq_mul n _

theorem DifferentialLieComparison.degree_eq_one_iff_surjective (m : DifferentialLieComparison k F k' E) : m.finrank_adjoin_le_card_of_galois_labels = 1 ↔ Function.Surjective m.φ := by
  rw [DifferentialLieComparison.finrank_adjoin_le_card_of_galois_labels, ← Subfield.relfinrank_top_right, Subfield.relfinrank_eq_one_iff, top_le_iff,
    RingHom.fieldRange_eq_top_iff]

theorem DifferentialLieComparison.spec_stalk_over_iff (m : DifferentialLieComparison k F k' E) (Q : PadicComplexValuation k' E) (P : PadicComplexValuation k F) :
    m.Over Q P ↔ m.exists_residue_specialization Q = P := ⟨fun h => PadicComplexValuation.eq_of_valuation_ring_subset fun f hf => (h f).1 ((over_residue_specialization m Q f).2 hf), fun h => h ▸ over_residue_specialization m Q⟩

theorem DifferentialLieComparison.frame_reciprocal_identity (m : DifferentialLieComparison k F k' E) {Q : PadicComplexValuation k' E} {P : PadicComplexValuation k F}
    (h : ∀ f, P.1 f ≤ 1 → Q.1 (m.φ f) ≤ 1) : m.exists_residue_specialization Q = P := (PadicComplexValuation.eq_of_valuation_ring_subset fun f hf => (over_residue_specialization m Q f).1 (h f hf)).symm

theorem DifferentialLieComparison.ramification_index_pos (m : DifferentialLieComparison k F k' E) (Q : PadicComplexValuation k' E) : 0 < m.e Q := by
  have h := (m.exists_residue_specialization Q).uniformizer_spec
  by_contra! c
  have := (PadicComplexValuation.valuation_exponent_nonneg _ _).2 ((over_residue_specialization m Q ((m.exists_residue_specialization Q).u ^ (-1 : ℤ))).1 ((Q.valuation_exponent_nonneg _).1 (by
    rw [map_zpow₀, Q.valuation_exponent_zpow_1]; exact (neg_one_mul (m.e Q)).symm ▸ neg_nonneg.2 c)))
  rw [PadicComplexValuation.valuation_exponent_zpow_1, h.2.1] at this
  omega

theorem DifferentialLieComparison.subgroup_invariant_map_injective (m : DifferentialLieComparison k F k' E) (Q : PadicComplexValuation k' E) (f : F) :
    Q.valuation_pow_degree_le_of_total_degree_le (m.φ f) = m.e Q * (m.exists_residue_specialization Q).valuation_pow_degree_le_of_total_degree_le f := by
  rcases eq_or_ne f 0 with rfl | pair_eq_code_of_equality
  · simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]
  obtain ⟨-, u1, u0⟩ := (m.exists_residue_specialization Q).uniformizer_spec
  have z := zpow_ne_zero (-(m.exists_residue_specialization Q).valuation_pow_degree_le_of_total_degree_le f) u0
  have k : ∀ n : ℤ, 0 ≤ Q.valuation_pow_degree_le_of_total_degree_le (m.φ ((f * (m.exists_residue_specialization Q).u ^ (-(m.exists_residue_specialization Q).valuation_pow_degree_le_of_total_degree_le f)) ^ n)) := fun n =>
    (Q.valuation_exponent_nonneg _).2 ((over_residue_specialization m Q _).2 ((PadicComplexValuation.valuation_exponent_nonneg _ _).1 (by
      rw [PadicComplexValuation.valuation_exponent_zpow_1, PadicComplexValuation.valuation_exponent_mul _ pair_eq_code_of_equality z, PadicComplexValuation.valuation_exponent_zpow_1, u1]; simp)))
  have a := k 1
  have b := k (-1)
  rw [map_zpow₀, Q.valuation_exponent_zpow_1, map_mul, Q.valuation_exponent_mul ((map_ne_zero _).2 pair_eq_code_of_equality) ((map_ne_zero _).2 z),
    map_zpow₀, Q.valuation_exponent_zpow_1] at a b
  rw [DifferentialLieComparison.e]
  linarith

theorem valuation_map_lt_one_iff (m : DifferentialLieComparison k F k' E) (Q : PadicComplexValuation k' E) (f : F) : Q.1 (m.φ f) < 1 ↔ (m.exists_residue_specialization Q).1 f < 1 := by
  rcases eq_or_ne f 0 with rfl | pair_eq_code_of_equality
  · simp
  rw [← Q.valuation_factor_pos_of_finite ((map_ne_zero _).2 pair_eq_code_of_equality), ← PadicComplexValuation.valuation_factor_pos_of_finite _ pair_eq_code_of_equality, m.subgroup_invariant_map_injective, mul_pos_iff_of_pos_left (m.ramification_index_pos Q)]

theorem DifferentialLieComparison.eval_frobenius_scaling (m : DifferentialLieComparison k F k' E) (Q : PadicComplexValuation k' E) (f : F) :
    Q.ev (m.φ f) = m.σ ((m.exists_residue_specialization Q).ev f) := by
  rcases le_or_gt ((m.exists_residue_specialization Q).1 f) 1 with h | h
  · refine Q.eval_eq_quadratic_remainder ?_
    rw [← m.comm, ← map_sub, valuation_map_lt_one_iff]
    exact PadicComplexValuation.from_spec_eval_of_is_affine_open _ h
  · rw [PadicComplexValuation.eval_eq_zero_of_one_lt _ h, map_zero, Q.eval_eq_zero_of_one_lt (not_le.1 fun c => h.not_ge ((over_residue_specialization m Q f).1 c))]

theorem DifferentialLieComparison.ramification_index_comp (n : DifferentialLieComparison k' E k'' G) (m : DifferentialLieComparison k F k' E) (Q : PadicComplexValuation k'' G) :
    (n.comp m).exists_residue_specialization Q = m.exists_residue_specialization (n.exists_residue_specialization Q) ∧ (n.comp m).e Q = n.e Q * m.e (n.exists_residue_specialization Q) := by
  have h : (n.comp m).exists_residue_specialization Q = m.exists_residue_specialization (n.exists_residue_specialization Q) :=
    ((n.comp m).spec_stalk_over_iff _ _).1 fun f => (over_residue_specialization n Q _).trans (over_residue_specialization m _ f)
  exact ⟨h, by rw [DifferentialLieComparison.e, h]; exact n.subgroup_invariant_map_injective Q _⟩

theorem DifferentialLieComparison.specialization_eq_one_iff (P : PadicComplexValuation k F) : (1 : DifferentialLieComparison k F k F).exists_residue_specialization P = P := DifferentialLieComparison.frame_reciprocal_identity _ fun _ h => h

theorem DifferentialLieComparison.residue_specialization_surjective (m : DifferentialLieComparison k F k' E) : Function.Surjective m.exists_residue_specialization := fun P => by
  obtain ⟨t, ht, h⟩ := exists_transcendental_single_zero P
  obtain ⟨Q, hQ⟩ := specialization_comparison (map_transcendental m ht) 0
  rw [map_zero, sub_zero, valuation_map_lt_one_iff] at hQ
  exact ⟨Q, (h _).1 ((PadicComplexValuation.valuation_factor_pos_of_finite _ (transcendental_ne_zero_2 ht)).2 hQ)⟩

theorem DifferentialLieComparison.exists_finite_field_parameters (m : DifferentialLieComparison k F k' E) (P : PadicComplexValuation k F) : {Q | m.exists_residue_specialization Q = P}.Finite := by
  obtain ⟨t, ht, h⟩ := exists_transcendental_single_zero P
  exact (finite_valuation_ne_one (transcendental_ne_zero_2 (map_transcendental m ht))).subset fun Q hQ =>
    ((valuation_map_lt_one_iff m Q t).2 ((PadicComplexValuation.valuation_factor_pos_of_finite _ (transcendental_ne_zero_2 ht)).1 ((h _).2 hQ))).ne

theorem finsum_fiber_eq_sum {A : Type} [AddCommMonoid A] (m : DifferentialLieComparison k F k' E) (P : PadicComplexValuation k F) (f : PadicComplexValuation k' E → A) :
    ∑ᶠ (Q) (_ : m.exists_residue_specialization Q = P), f Q = ∑ Q ∈ (m.exists_finite_field_parameters P).toFinset, f Q :=
  finsum_mem_eq_finite_toFinset_sum f (m.exists_finite_field_parameters P)

theorem pullback_place_eq_sum (m : DifferentialLieComparison k F k' E) (P : PadicComplexValuation k F) :
    m.pull (field_range_le_of_ratios_generate P) = ∑ Q ∈ (m.exists_finite_field_parameters P).toFinset, m.e Q • field_range_le_of_ratios_generate Q := by
  rw [DifferentialLieComparison.pull, Finsupp.linearCombination_single, one_smul, finsum_fiber_eq_sum]

open Classical in
theorem pullback_point_coefficient (m : DifferentialLieComparison k F k' E) (P : PadicComplexValuation k F) (Q : PadicComplexValuation k' E) :
    m.pull (field_range_le_of_ratios_generate P) Q = if m.exists_residue_specialization Q = P then m.e Q else 0 := by
  simp [pullback_place_eq_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem DifferentialLieComparison.ramification_sum_eq_degree (m : DifferentialLieComparison k F k' E) (P : PadicComplexValuation k F) :
    ∑ᶠ (Q) (_ : m.exists_residue_specialization Q = P), m.e Q = m.finrank_adjoin_le_card_of_galois_labels := by
  classical
  obtain ⟨t, ht, h⟩ := exists_transcendental_single_zero P
  have p := (h P).2 rfl
  have a : (exists_monic_division_degree_bound k t)⁺ = P.valuation_pow_degree_le_of_total_degree_le t • field_range_le_of_ratios_generate P := Finsupp.ext fun R => by
    change (exists_monic_division_degree_bound k t R)⁺ = _
    rw [local_order_eq_valuation_exponent, Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs with c
    · simp [← c, p.le]
    · simpa using not_lt.1 fun d => c ((h R).1 d).symm
  have b : (exists_monic_division_degree_bound k' (m.φ t))⁺ = P.valuation_pow_degree_le_of_total_degree_le t • m.pull (field_range_le_of_ratios_generate P) := Finsupp.ext fun Q => by
    change (exists_monic_division_degree_bound k' (m.φ t) Q)⁺ = _
    rw [local_order_eq_valuation_exponent, m.subgroup_invariant_map_injective, Finsupp.smul_apply, pullback_point_coefficient]
    have := m.ramification_index_pos Q
    split_ifs with c
    · rw [c, posPart_eq_self.2 (by positivity), smul_eq_mul, mul_comm]
    · rw [smul_zero, posPart_eq_zero]
      exact mul_nonpos_of_nonneg_of_nonpos this.le (not_lt.1 fun d => c ((h _).1 d))
  have c := positive_divisor_degree_eq_finrank ht
  have d := positive_divisor_degree_eq_finrank (map_transcendental m ht)
  rw [a] at c
  rw [b, show finrank k'⟮m.φ t⟯ E = finrank k'⟮m.φ t⟯.toSubfield E from rfl, adjoin_simple_map_subfield, finrank_map_eq_mul,
    Nat.cast_mul, show finrank k⟮t⟯.toSubfield F = finrank k⟮t⟯ F from rfl, ← c, pullback_place_eq_sum] at d
  rw [finsum_fiber_eq_sum]
  refine mul_left_cancel₀ p.ne' ?_
  simpa using d

theorem DifferentialLieComparison.IsIntegralPlanePresentation.card {m : DifferentialLieComparison k F k' E} (h : m.IsIntegralPlanePresentation) (P : PadicComplexValuation k F) :
    {Q | m.exists_residue_specialization Q = P}.ncard = m.finrank_adjoin_le_card_of_galois_labels := by
  have := m.ramification_sum_eq_degree P
  rw [finsum_fiber_eq_sum, Finset.sum_congr rfl fun Q _ => h Q] at this
  rw [Set.ncard_eq_toFinset_card _ (m.exists_finite_field_parameters P)]
  simpa using this

theorem DifferentialLieComparison.pull_character_apply (m : DifferentialLieComparison k F k' E) (D : Isr_100 k F) (Q : PadicComplexValuation k' E) :
    m.pull D Q = m.e Q * D (m.exists_residue_specialization Q) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp [h, h', mul_add]
  | single P n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply, pullback_point_coefficient]
    simp [Finsupp.single_apply, eq_comm, mul_comm]

theorem DifferentialLieComparison.map_mem_pullback_sections_iff (m : DifferentialLieComparison k F k' E) (D : Isr_100 k F) (f : F) :
    m.φ f ∈ galois_double_theta_translate (m.pull D) ↔ f ∈ galois_double_theta_translate D := by
  rcases eq_or_ne f 0 with rfl | pair_eq_code_of_equality
  · simp
  simp only [mem_divisor_space_iff_2 pair_eq_code_of_equality, mem_divisor_space_iff_2 ((map_ne_zero m.φ).2 pair_eq_code_of_equality), m.pull_character_apply, m.subgroup_invariant_map_injective, ← mul_neg,
    mul_le_mul_iff_right₀ (m.ramification_index_pos _)]
  exact ⟨fun h => m.residue_specialization_surjective.forall.2 h, fun h Q => h _⟩

theorem DifferentialLieComparison.push_pull_derivation (m : DifferentialLieComparison k F k' E) (D : Isr_100 k F) : m.push (m.pull D) = m.finrank_adjoin_le_card_of_galois_labels • D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp [h, h']
  | single P n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, smul_comm, pullback_place_eq_sum,
      map_sum, ← natCast_zsmul, ← m.ramification_sum_eq_degree P, finsum_fiber_eq_sum, Finset.sum_smul]
    refine congrArg _ (Finset.sum_congr rfl fun Q hQ => ?_)
    rw [map_smul, ← (Set.Finite.mem_toFinset _).1 hQ]
    simp [DifferentialLieComparison.push]

theorem DifferentialLieComparison.push_degree (m : DifferentialLieComparison k F k' E) (D : Isr_100 k' E) : (m.push D).degree = D.degree := by
  induction D using Finsupp.induction_linear <;> simp_all [DifferentialLieComparison.push, Finsupp.mapDomain_add]

theorem DifferentialLieComparison.pull_rank_eq_mul (m : DifferentialLieComparison k F k' E) (D : Isr_100 k F) :
    (m.pull D).degree = m.finrank_adjoin_le_card_of_galois_labels * D.degree := by
  rw [← m.push_degree, m.push_pull_derivation, map_nsmul, nsmul_eq_mul]

end has_bounded_polynomial_representation.V

end
