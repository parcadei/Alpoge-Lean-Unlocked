import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem exists_local_divisor_approximation (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (E : CartierDivisor k F)
    (α : Place_1 k F → F) : α ∈ divisor_section_space E ↔ ∀ P : Place_1 k F, P.finrank_le_sum_local_contributions (-(E P)) (α P) := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact fun P => P.local_contribution_bound_zero _
  | add x y _ _ hx hy => exact fun P => hA k F P _ _ _ (hx P) (hy P)
  | smul c x _ hx =>
    intro P
    have h := P.place_bound_const_mul hM (P.constant_regular_at_place hC c) (hx P)
    rw [zero_add] at h
    simpa [Algebra.smul_def] using h

private theorem divisor_section_space_mono {E E' : CartierDivisor k F} (h : E ≤ E') : divisor_section_space E ≤ divisor_section_space E' :=
  Submodule.span_mono fun _ hα P => P.place_order_antitone (by have := h P; omega) (hα P)

omit [IsCurveFunctionField k F] in
private theorem degree_nonneg_of_effective {D : CartierDivisor k F} (h : 0 ≤ D) : 0 ≤ D.finrank_adjoin_le_card_of_galois_labels := by
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels Finsupp.sum
  exact Finset.sum_nonneg fun P _ => by simpa using h P

omit [IsCurveFunctionField k F] in
private theorem weight_single_1 (P : Place_1 k F) : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.single P 1 : CartierDivisor k F) = 1 := by
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
  exact Finsupp.sum_single_index rfl

private theorem section_space_add_point_le (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (hV : intermediate_polynomial_condition_4)
    (hP : polynomial_extension_condition_13) (E : CartierDivisor k F) (P : Place_1 k F) :
    ∃ e : Place_1 k F → F,
      divisor_section_space (E + Finsupp.single P 1) ≤ divisor_section_space E ⊔ Submodule.span k {e} := by
  have hz : P.valuation_pow_degree_le_of_total_degree_le P.exists_bounded_homogeneous_reduction = 1 := P.rec_101 hP
  have h_loc_8439 : P.exists_bounded_homogeneous_reduction ≠ 0 := P.homogeneous_reduction_ne_zero hP
  set e : Place_1 k F → F := Pi.single P (P.exists_bounded_homogeneous_reduction ^ (-(E P + 1))) with he
  refine ⟨e, ?_⟩
  rw [divisor_section_space, Submodule.span_le]
  intro α hα
  have h_loc_17418 : P.finrank_le_sum_local_contributions (-(E P + 1)) (α P) := by simpa using hα P
  have h_le_1494 : P.finrank_le_sum_local_contributions (E P + 1) (P.exists_bounded_homogeneous_reduction ^ (E P + 1)) :=
    Or.inr (by rw [P.valuation_exponent_zpow_1 hM h_loc_8439, hz, mul_one])
  have hme_111 : P.finrank_le_sum_local_contributions (-(E P + 1)) (P.exists_bounded_homogeneous_reduction ^ (-(E P + 1))) :=
    Or.inr (by rw [P.valuation_exponent_zpow_1 hM h_loc_8439, hz, mul_one])
  have h0 : P.finrank_le_sum_local_contributions 0 (α P * P.exists_bounded_homogeneous_reduction ^ (E P + 1)) := by simpa using P.place_bound_const_mul hM h_loc_17418 h_le_1494
  have h1 := P.sub_residue_mem_next hV h0
  set c := P.val (α P * P.exists_bounded_homogeneous_reduction ^ (E P + 1))
  have hmem : α - c • e ∈ divisor_section_space E := by
    rw [exists_local_divisor_approximation hM hA hC]
    intro Q
    by_cases hQ : Q = P
    · rw [hQ]
      have heq : (α - c • e) P =
          (α P * P.exists_bounded_homogeneous_reduction ^ (E P + 1) - algebraMap k F c) * P.exists_bounded_homogeneous_reduction ^ (-(E P + 1)) := by
        rw [Pi.sub_apply, Pi.smul_apply, he, Pi.single_eq_same, Algebra.smul_def, sub_mul, mul_assoc,
          ← zpow_add₀ h_loc_8439, add_neg_cancel, zpow_zero, mul_one]
      rw [heq]
      have h2 := P.place_bound_const_mul hM h1 hme_111
      rwa [show (1 : ℤ) + -(E P + 1) = -(E P) by ring] at h2
    · have h_loc_10687 : Q.finrank_le_sum_local_contributions (-((E + Finsupp.single P 1 : CartierDivisor k F) Q)) (α Q) := hα Q
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hQ, add_zero] at h_loc_10687
      simpa [he, Pi.single_eq_of_ne hQ] using h_loc_10687
  have hsplit : α = (α - c • e) +
      c • e := by abel
  rw [hsplit]
  exact Submodule.add_mem_sup hmem
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

private theorem divisor_section_space_comparison (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (hV : intermediate_polynomial_condition_4)
    (hP : polynomial_extension_condition_13) (n : ℕ) : ∀ E B : CartierDivisor k F, E ≤ B → (B - E).finrank_adjoin_le_card_of_galois_labels = n →
      ∃ s : Finset (Place_1 k F → F), (s.card : ℤ) ≤ (B - E).finrank_adjoin_le_card_of_galois_labels ∧
        divisor_section_space B ≤ divisor_section_space E ⊔ Submodule.span k (s : Set (Place_1 k F → F)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E B h_loc_9518 exists_weighted_homogeneous_monic_relation
  by_cases h_loc_14001 : B = E
  · subst h_loc_14001
    exact ⟨∅, by simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels], le_sup_left⟩
  obtain ⟨P, hP'⟩ : ∃ P, E P < B P := by
    by_contra hno
    push Not at hno
    exact h_loc_14001 (Finsupp.ext fun Q => le_antisymm (hno Q) (h_loc_9518 Q))
  have h_le_4128 : E + Finsupp.single P 1 ≤ B := by
    intro Q
    rw [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · simpa using h_loc_9518 Q
  have h_le_2070 : (B - (E + Finsupp.single P 1)).finrank_adjoin_le_card_of_galois_labels = (B - E).finrank_adjoin_le_card_of_galois_labels - 1 := by
    rw [CartierDivisor.total_degree_aeval_le_of_affine_1, CartierDivisor.support_partial_degree_add, weight_single_1, CartierDivisor.total_degree_aeval_le_of_affine_1]; ring
  have hnn := degree_nonneg_of_effective (sub_nonneg.mpr h_le_4128)
  obtain ⟨s, hs, hle⟩ := ih (B - (E + Finsupp.single P 1)).finrank_adjoin_le_card_of_galois_labels.toNat (by omega) _ B h_le_4128
    (by omega)
  obtain ⟨e, he⟩ := section_space_add_point_le hM hA hC hV hP E P
  refine ⟨insert e s, ?_, ?_⟩
  · have := Finset.card_insert_le e s
    have : ((insert e s).card : ℤ) ≤ s.card + 1 := by exact_mod_cast this
    omega
  · calc divisor_section_space B ≤ divisor_section_space (E + Finsupp.single P 1) ⊔ Submodule.span k (s : Set _) := hle
      _ ≤ (divisor_section_space E ⊔ Submodule.span k {e}) ⊔ Submodule.span k (s : Set _) := sup_le_sup_right he _
      _ = divisor_section_space E ⊔ Submodule.span k ((insert e s : Finset _) : Set (Place_1 k F → F)) := by
        rw [Finset.coe_insert, Submodule.span_insert, sup_assoc]

private theorem exists_larger_divisor_with_section (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    {α : Place_1 k F → F} (hα : α ∈ place_function_submodule k F) (B : CartierDivisor k F) :
    ∃ B₁ : CartierDivisor k F, B ≤ B₁ ∧ α ∈ divisor_section_space B₁ := by
  induction hα using Submodule.span_induction with
  | mem x hx =>
    have hfin : (Function.support fun P : Place_1 k F => max 0 (-(P.valuation_pow_degree_le_of_total_degree_le (x P)))).Finite := by
      refine Set.Finite.subset hx fun P hP => ?_
      simp only [Function.mem_support] at hP
      show ¬ P.finrank_le_sum_local_contributions 0 (x P)
      rintro (h | h)
      · rw [h, P.valuation_eq_exp_neg_order] at hP
        simp at hP
      · exact hP (max_eq_left (by omega))
    refine ⟨B ⊔ CartierDivisor.witt_vector_of_family fun P : Place_1 k F => max 0 (-(P.valuation_pow_degree_le_of_total_degree_le (x P))), le_sup_left, ?_⟩
    rw [exists_local_divisor_approximation hM hA hC]
    intro P
    have hB : max 0 (-(P.valuation_pow_degree_le_of_total_degree_le (x P))) ≤ (B ⊔ CartierDivisor.witt_vector_of_family fun P : Place_1 k F =>
        max 0 (-(P.valuation_pow_degree_le_of_total_degree_le (x P)))) P := by
      rw [Finsupp.sup_apply, CartierDivisor.divisor_of_function_apply _ hfin]
      exact le_sup_right
    have := le_max_right 0 (-(P.valuation_pow_degree_le_of_total_degree_le (x P)))
    exact Or.inr (by omega)
  | zero => exact ⟨B, le_rfl, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨B₁, h₁, hx⟩ := hx
    obtain ⟨B₂, -, hy⟩ := hy
    exact ⟨B₁ ⊔ B₂, le_sup_of_le_left h₁,
      Submodule.add_mem _ (divisor_section_space_mono le_sup_left hx) (divisor_section_space_mono le_sup_right hy)⟩
  | smul c x _ hx =>
    obtain ⟨B₁, h₁, hx⟩ := hx
    exact ⟨B₁, h₁, Submodule.smul_mem _ c hx⟩

private theorem finite_quotient_of_le_sup {V : Type} [AddCommGroup V] [Module k V]
    {M N W : Submodule k V} [FiniteDimensional k W] (h : M ≤ N ⊔ W) :
    FiniteDimensional k (M ⧸ Submodule.comap M.subtype N) := by
  let f : M →ₗ[k] V ⧸ N := N.mkQ ∘ₗ M.subtype
  have exists_det_difference_representation : LinearMap.ker f = Submodule.comap M.subtype N := by
    ext x
    simp [f, Submodule.Quotient.mk_eq_zero]
  have hr : LinearMap.range f ≤ W.map N.mkQ := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h x.2)
    refine ⟨b, hb, ?_⟩
    have ha0 : N.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ha
    simp only [f, LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply, ← hab,
      map_add, ha0, zero_add]
  have : FiniteDimensional k (LinearMap.range f) := Submodule.finiteDimensional_of_le hr
  exact LinearEquiv.finiteDimensional
    ((Submodule.quotEquivOfEq _ _ exists_det_difference_representation.symm).trans f.quotKerEquivRange).symm

private theorem divisor_degree_le_dimension_difference (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (hV : intermediate_polynomial_condition_4)
    (hP : polynomial_extension_condition_13) (hI : intermediate_field_polynomial_property) (hL : polynomial_extension_condition_10) {B B₁ : CartierDivisor k F} (h_loc_20404 : B ≤ B₁)
    (exists_weighted_homogeneous_monic_relation : (B₁ - B).finrank_adjoin_le_card_of_galois_labels ≤ (Module.finrank k (galois_double_theta_translate k B₁) : ℤ) - Module.finrank k (galois_double_theta_translate k B))
    {α : Place_1 k F → F} (hα : α ∈ divisor_section_space B₁) : α ∈ divisor_section_space B ⊔ exists_rational_shift_diagonal k F := by
  obtain ⟨s, hs, hle⟩ := divisor_section_space_comparison hM hA hC hV hP _ B B₁ h_loc_20404
    (Int.toNat_of_nonneg (degree_nonneg_of_effective (sub_nonneg.mpr h_loc_20404))).symm
  let c : F →ₗ[k] (Place_1 k F → F) := LinearMap.pi fun _ => LinearMap.id
  let T := (Submodule.span k (s : Set (Place_1 k F → F))).map (divisor_section_space B).mkQ
  have hT : ∀ x ∈ divisor_section_space B₁, (divisor_section_space B).mkQ x ∈ T := by
    intro x hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hle hx)
    refine ⟨b, hb, ?_⟩
    have ha0 : (divisor_section_space B).mkQ a = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ha
    rw [← hab, map_add, ha0, zero_add]
  have h_loc_13642 : ∀ (D : CartierDivisor k F) (f : F), c f ∈ divisor_section_space D ↔ f ∈ galois_double_theta_translate k D := by
    intro D f
    rw [exists_local_divisor_approximation hM hA hC, hI k F]
    rfl
  let ψ : galois_double_theta_translate k B₁ →ₗ[k] (Place_1 k F → F) ⧸ divisor_section_space B := (divisor_section_space B).mkQ ∘ₗ c ∘ₗ (galois_double_theta_translate k B₁).subtype
  have hrange : LinearMap.range ψ ≤ T := by
    rintro _ ⟨f, rfl⟩
    exact hT _ ((h_loc_13642 B₁ f).mpr f.2)
  have := hL k F B₁
  have := hL k F B
  have exists_det_difference_representation : (LinearMap.ker ψ).map (galois_double_theta_translate k B₁).subtype ≤ galois_double_theta_translate k B := by
    rintro _ ⟨f, hf, rfl⟩
    have hf' : (divisor_section_space B).mkQ (c f) = 0 := hf
    exact (h_loc_13642 B f).mp ((Submodule.Quotient.mk_eq_zero _).mp hf')
  have h_le_3328 := Submodule.finrank_mono exists_det_difference_representation
  rw [Submodule.finrank_map_subtype_eq] at h_le_3328
  have hrk := LinearMap.finrank_range_add_finrank_ker ψ
  have h_le_3913 : Module.finrank k T ≤ s.card :=
    (Submodule.finrank_map_le _ _).trans (finrank_span_finset_le_card s)
  have heq : LinearMap.range ψ = T := Submodule.eq_of_le_of_finrank_le hrange (by omega)
  obtain ⟨f, hf⟩ : (divisor_section_space B).mkQ α ∈ LinearMap.range ψ := heq ▸ hT α hα
  have hdiff : α - c f ∈ divisor_section_space B := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    have : (divisor_section_space B).mkQ (c f) = (divisor_section_space B).mkQ α := hf
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply] at this
    rw [this, sub_self]
  have hsplit : α = (α - c f) + c f := by abel
  rw [hsplit]
  exact Submodule.add_mem_sup hdiff (LinearMap.mem_range_self c f)

theorem divisor_valuation_bound : valuation_dimension_hypothesis := by
  intro hAI h_loc_22470 hL h_loc_22189 _ hI _ hM hA hC _ hV hP k F _ _ _ _
  obtain ⟨γ, hγ⟩ := h_loc_22470 k F
  obtain ⟨g, ⟨B₀, hB₀⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ E : CartierDivisor k F, z = E.finrank_adjoin_le_card_of_galois_labels + 1 - Module.finrank k (galois_double_theta_translate k E))
    ⟨γ, by rintro _ ⟨E, rfl⟩; have := hγ E; omega⟩ ⟨_, 0, rfl⟩
  have h_exists_82 : ∀ B, B₀ ≤ B → (Module.finrank k (galois_double_theta_translate k B) : ℤ) = B.finrank_adjoin_le_card_of_galois_labels + 1 - g := by
    intro B hB
    have h1 := h_loc_22189 k F B₀ B hB
    have h2 := hmax _ ⟨B, rfl⟩
    rw [CartierDivisor.total_degree_aeval_le_of_affine_1] at h1
    omega
  have h_mem_816 : ∀ B, B₀ ≤ B → place_function_submodule k F ≤ divisor_section_space B ⊔ exists_rational_shift_diagonal k F := by
    intro B hB α hα
    obtain ⟨B₁, h_arg_8585, hα₁⟩ := exists_larger_divisor_with_section hM hA hC hα B
    refine divisor_degree_le_dimension_difference hM hA hC hV hP hI hL h_arg_8585 ?_ hα₁
    have := h_exists_82 B hB
    have := h_exists_82 B₁ (hB.trans h_arg_8585)
    rw [CartierDivisor.total_degree_aeval_le_of_affine_1]
    omega
  refine ⟨g, fun E => ?_⟩
  obtain ⟨s, -, hle⟩ := divisor_section_space_comparison hM hA hC hV hP _ E (E ⊔ B₀) le_sup_left
    (Int.toNat_of_nonneg (degree_nonneg_of_effective (sub_nonneg.mpr le_sup_left))).symm
  have hfd : FiniteDimensional k (divisor_section_space_1 k E) := by
    have h : place_function_submodule k F ≤ (divisor_section_space E ⊔ exists_rational_shift_diagonal k F) ⊔ Submodule.span k (s : Set (Place_1 k F → F)) :=
      (h_mem_816 _ le_sup_right).trans (sup_le (hle.trans (sup_le_sup_right le_sup_left _))
        (le_sup_right.trans le_sup_left))
    exact finite_quotient_of_le_sup h
  refine ⟨hfd, ?_⟩
  obtain ⟨-, hidx⟩ := hAI k F E (E ⊔ B₀) le_sup_left hfd
  have house_zero_2 : divisor_degree k (E ⊔ B₀) = 0 := by
    unfold divisor_degree
    have htop := Submodule.comap_subtype_eq_top.mpr (h_mem_816 (E ⊔ B₀) le_sup_right)
    have : Subsingleton (divisor_section_space_1 k (E ⊔ B₀)) := ⟨fun a b => by
      induction a using Submodule.Quotient.induction_on with | _ a =>
      induction b using Submodule.Quotient.induction_on with | _ b =>
      rw [Submodule.Quotient.eq, htop]
      exact Submodule.mem_top⟩
    exact Module.finrank_zero_of_subsingleton
  have := h_exists_82 (E ⊔ B₀) le_sup_right
  rw [CartierDivisor.total_degree_aeval_le_of_affine_1, house_zero_2] at hidx
  push_cast at hidx
  omega

end w_arith.IntermediateFieldIndependence_2
