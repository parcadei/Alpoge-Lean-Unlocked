import P.Bounded_M98742
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

namespace PoleBoundData

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem coordinate_pow_mem_of_homogeneous_system (k : NormalLevelSubgroup) (hb : TrivialPolynomialReduction L t) (N : IterateUpperBound L t) (b₀ : AbsoluteValueExtensionPoint L t) (s : ℝ≥0) : ∃ c : Ω, c ≠ 0 ∧
    ∀ b, (AbsoluteValueExtensionPoint.SamePowerClasses N b b₀ → s ≤ b.1 c) ∧ (¬AbsoluteValueExtensionPoint.SamePowerClasses N b b₀ → b.1 c ≤ 1) := by
  obtain ⟨hc, π, -, h1, h2, -⟩ := (k.valuation_matrix_of_block_normal_form hb).exists_finsupp_finite_place_exponents N
  obtain ⟨Q, hQ⟩ := @exists_ne _ (@Infinite.instNontrivial _ (k.has_100.algebraic_field_condition_1 L N.1)) (π b₀)
  obtain ⟨f, f1, f2⟩ := k.has_100.finite_field_condition_14 L N.1 {Q} (π b₀) (fun _ => Q.exists_bounded_homogeneous_reduction) (fun _ => 2) (by simpa using hQ.symm)
  have bracket_quadratic_form_le := Q.rec_101 k.has_100.algebraic_extension_condition_3
  have jet_eval : Q.valuation_pow_degree_le_of_total_degree_le f = 1 := by
    rcases f1 Q (by simp) with h | h
    · rw [sub_eq_zero.1 h, bracket_quadratic_form_le]
    · rw [← add_sub_cancel Q.exists_bounded_homogeneous_reduction f, Q.order_add_of_order_lt_1 k.has_100 (Q.homogeneous_reduction_ne_zero k.has_100.algebraic_extension_condition_3) (by omega), bracket_quadratic_form_le]
  have pair_eq_code_of_equality : f ≠ 0 := fun h => by simp [h, Place_1.valuation_eq_exp_neg_order] at jet_eval
  have reg : ∀ P, P ≠ π b₀ → P.finrank_le_sum_local_contributions 0 f := fun P hP => by
    by_cases h : P = Q
    · exact .inr (by rw [h, jet_eval]; norm_num)
    · exact f2 P (by simpa using h) hP
  have neg : (π b₀).valuation_pow_degree_le_of_total_degree_le f < 0 := not_le.1 fun h => by
    obtain ⟨c, rfl⟩ := k.has_100.field_algebra_condition_20 L N.1 f fun P => (em (P = π b₀)).elim (fun e => .inr (e ▸ h)) (reg P)
    rw [k.has_100.field_algebra_condition L N.1 Q c (by simpa using pair_eq_code_of_equality)] at jet_eval
    omega
  have v0 : ∀ b : AbsoluteValueExtensionPoint L t, b.1 (f : Ω) ≠ 0 := fun b => by simpa using pair_eq_code_of_equality
  have exi_138 : 1 < b₀.1 (f : Ω) := not_le.1 fun h => by
    have := (multiplier_le_iff one_ne_zero (v0 b₀)).2 h
    rw [multiplier_one, h2] at this
    exact absurd (mul_neg_of_neg_of_pos (by exact_mod_cast neg) ((k.valuation_matrix_of_block_normal_form hb).eventually_norm_sub_fderiv_le_second_variable N b₀).1) this.not_gt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt s exi_138
  refine ⟨(f : Ω) ^ m, pow_ne_zero _ (by simpa using pair_eq_code_of_equality), fun b => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [map_pow, h _ f.2]
    exact hm.le
  · rw [map_pow]
    refine pow_le_one₀ zero_le ((multiplier_le_iff one_ne_zero (v0 b)).1 ?_)
    rw [multiplier_one, h2]
    exact mul_nonneg (by exact_mod_cast ((π b).filtration_iff_le_valuation pair_eq_code_of_equality).1 (reg _ (mt (h1 b b₀).1 h))) ((k.valuation_matrix_of_block_normal_form hb).eventually_norm_sub_fderiv_le_second_variable N b).1.le

end PoleBoundData

theorem number_field_polynomial_condition_holds : pole_bound_data_of_witt_specialization := by
  intro k L Ω _ _ _ t hb I N cont_diff_at_smul_fderiv_apply mv p dom hc hm hex hg hmono hs noe_100
  have exi_136 := k.valuation_matrix_of_block_normal_form hb
  choose D hD using hex
  choose lv hlv using hc
  obtain ⟨b₀⟩ := k.exists_weighted_extension hb
  obtain ⟨a, a0, ha⟩ := hg b₀ _ (hD b₀)
  obtain ⟨s, hs₁⟩ := exi_136.finite N (fun b => b.1 a = 1) ⟨a, a0, fun _ h => h⟩
  obtain ⟨N₁, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := exists_projective_data_at_blowup_stage exi_136 (s.biUnion D) lv N {a}
  have step : ∀ b : AbsoluteValueExtensionPoint L t, ∃ d, (b.1 a = 1 → d = D b₀) ∧ ∀ b', AbsoluteValueExtensionPoint.SamePowerClasses N₁ b' b → p b' d := fun b => by
    by_cases h : b.1 a = 1
    · exact ⟨_, fun _ => rfl, fun b' e => ha b' ((e a (polynomial_bound_by_sixth_power a (by simp))).trans h)⟩
    obtain ⟨b₁, hb₁, e⟩ := (hs₁ b).resolve_left h
    obtain ⟨γ, hγ⟩ := exi_136.conj N b b₁ e
    refine ⟨(D b₁).image (mv γ), fun h' => (h h').elim, fun b' e' => ?_⟩
    obtain ⟨δ, hδ⟩ := exi_136.conj N₁ b' b e'
    have := hm (γ.trans (eventually_plane_integral_estimate n1 δ)) b' b₁ _ (fun c => by rw [hγ c, hδ]; rfl) (hD b₁)
    rwa [Finset.image_congr (g := mv γ) fun i hi => hlv i _ _ fun c hc => ?_] at this
    have hc' : c ∈ N₁.1 := power_growth_estimate_of_le_pow i (Finset.mem_biUnion.2 ⟨b₁, hb₁, hi⟩) hc
    have e2 := ((γ.restrictScalars L⟮t⟯).restrictNormal_commutes N₁.1 ⟨c, hc'⟩).symm
    have : γ c ∈ N₁.1 := by
      rw [show γ c = _ from e2]
      exact SetLike.coe_mem _
    exact δ.commutes ⟨γ c, this⟩
  choose D' hD1 analytic_norm_bound_eq using step
  obtain ⟨s₁, hs₂⟩ := exi_136.finite N₁ (fun b => b.1 a = 1) ⟨a, a0, fun _ h => h⟩
  set T : Finset (Finset I) := insert (D b₀) (s₁.image D') with hT
  have h_mem_894 : ∀ d ∈ T, ∃ b, p b d := fun d hd => by
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact ⟨_, hD b₀⟩
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hd
      exact ⟨b, analytic_norm_bound_eq b b fun _ _ => rfl⟩
  have hA : ∀ d d' : T, ∃ A : Finset Ω, ∀ b c c', c ≠ 0 → b.1 c' ≤ b.1 c → (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) →
      ∀ i ∈ d'.1, dom b (d.1.image (cont_diff_at_smul_fderiv_apply c)) (cont_diff_at_smul_fderiv_apply c' i) := fun d d' =>
    let ⟨b, h⟩ := h_mem_894 d.1 d.2
    let ⟨b', h'⟩ := h_mem_894 d'.1 d'.2
    noe_100 b b' _ _ h h'
  choose A hA using hA
  set A₀ : Finset Ω := insert 1 (Finset.univ.biUnion fun q : T × T => A q.1 q.2) with hA₀
  obtain ⟨N₂, m1, dot_product_singleton_words, -⟩ := exi_136.level N₁ A₀
  obtain ⟨hc₂, π, hπ, hπ', -⟩ := exi_136.exists_finsupp_finite_place_exponents N₂
  obtain ⟨s₂, hs₃⟩ := exi_136.finite N₂ _ (exi_136.both _ _ ⟨a, a0, fun _ h => h⟩ (integral_family_bound exi_136 A₀))
  choose rep hrep using hπ
  have pick : ∀ b : AbsoluteValueExtensionPoint L t, ∃ d : T, ∀ b', AbsoluteValueExtensionPoint.SamePowerClasses N₂ b' b → p b' d.1 := fun b => by
    rcases hs₂ b with h | ⟨b₁, hb₁, e⟩
    · exact ⟨⟨_, Finset.mem_insert_self _ _⟩, fun b' e => ha b' ((e a (m1 (polynomial_bound_by_sixth_power a (by simp)))).trans h)⟩
    · exact ⟨⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem D' hb₁)⟩,
        fun b' e' => analytic_norm_bound_eq b₁ b' fun c hc => (e' c (m1 hc)).trans (e c hc)⟩
  choose U hU using pick
  choose c c0 hc using fun b : AbsoluteValueExtensionPoint L t => PoleBoundData.coordinate_pow_mem_of_homogeneous_system k hb N₂ b (A₀.sup b.1)
  have one : (1 : Ω) ∈ A₀ := Finset.mem_insert_self _ _
  have sub : ∀ d d', ∀ a ∈ A d d', a ∈ A₀ := fun d d' a ha =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨(d, d'), Finset.mem_univ _, ha⟩)
  have key : ∀ (b : AbsoluteValueExtensionPoint L t) (d d' : T) e e', e ≠ 0 → (∀ a ∈ A₀, b.1 a ≤ b.1 e) → b.1 e' ≤ 1 →
      ∀ i ∈ d'.1.image (cont_diff_at_smul_fderiv_apply e'), dom b (d.1.image (cont_diff_at_smul_fderiv_apply e)) i := fun b d d' e e' e0 h1 h2 i hi => by
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.1 hi
    refine hA d d' b e e' e0 (h2.trans (by simpa using h1 1 one)) (fun a ha => ?_) i hi'
    rw [map_mul]
    exact (mul_le_of_le_one_left' h2).trans (h1 a (sub d d' a ha))
  refine ⟨(D b₀).image (cont_diff_at_smul_fderiv_apply 1) ∪ (s₂.image π).biUnion fun P => (U (rep P)).1.image (cont_diff_at_smul_fderiv_apply (c (rep P))), fun b => ?_⟩
  have nonproportional_of_distinct_unit_residues : ∀ P, P ≠ π b → b.1 (c (rep P)) ≤ 1 := fun P hP =>
    (hc _ b).2 fun e => hP ((hrep P).symm.trans ((hπ' _ _).2 e).symm)
  by_cases h : π b ∈ s₂.image π
  · have e : AbsoluteValueExtensionPoint.SamePowerClasses N₂ b (rep (π b)) := (hπ' _ _).1 (hrep _).symm
    have exi_138 : ∀ a ∈ A₀, b.1 a ≤ b.1 (c (rep (π b))) := fun a ha =>
      ((e a (dot_product_singleton_words a ha)).le.trans (Finset.le_sup (f := (rep (π b)).1) ha)).trans ((hc _ b).1 e)
    refine hmono b _ _ (hs b _ _ (c0 (rep (π b))) (hU _ b e))
      (fun i hi => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, h, hi⟩)) fun i hi => ?_
    rcases Finset.mem_union.1 hi with hi | hi
    · exact .inr (key b _ ⟨_, Finset.mem_insert_self _ _⟩ _ 1 (c0 _) exi_138 (by simp) i hi)
    obtain ⟨P, -, hi⟩ := Finset.mem_biUnion.1 hi
    by_cases hP : P = π b
    · exact .inl (hP ▸ hi)
    · exact .inr (key b _ _ _ _ (c0 _) exi_138 (nonproportional_of_distinct_unit_residues P hP) i hi)
  · obtain ⟨g1, g2⟩ := (hs₃ b).resolve_right fun ⟨b', hb', e⟩ => h (Finset.mem_image.2 ⟨b', hb', ((hπ' _ _).2 e).symm⟩)
    refine hmono b _ _ (hs b _ 1 one_ne_zero (ha b g1)) Finset.subset_union_left fun i hi => ?_
    refine (Finset.mem_union.1 hi).imp id fun hi => ?_
    obtain ⟨P, hP, hi⟩ := Finset.mem_biUnion.1 hi
    exact key b ⟨_, Finset.mem_insert_self _ _⟩ _ 1 _ one_ne_zero (fun a ha => by simpa using (g2 a ha).1)
      (nonproportional_of_distinct_unit_residues P fun e => h (e ▸ hP)) i hi

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
