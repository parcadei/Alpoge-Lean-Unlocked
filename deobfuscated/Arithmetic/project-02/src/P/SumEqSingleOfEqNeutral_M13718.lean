import P.IsSubadditiveDegree_M76460
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

namespace ramification_index_bound_1

open Module IntermediateFieldIndependence_2
open scoped NNReal Classical

variable {Ω F : Type} {ρ : ℕ}

def indexed_valued_vectors (d : Finset (ValuedLinearData Ω F ρ)) : Fin (eval_sum_smul_basis d).card → Fin ρ → Ω := fun j => ((eval_sum_smul_basis d).equivFin.symm j : Fin ρ → Ω)

theorem enumerated_vector_mem_basis_sums (d : Finset (ValuedLinearData Ω F ρ)) (j : Fin (eval_sum_smul_basis d).card) : indexed_valued_vectors d j ∈ (eval_sum_smul_basis d : Set (Fin ρ → Ω)) :=
  ((eval_sum_smul_basis d).equivFin.symm j).2

theorem range_eq_basis_sums (d : Finset (ValuedLinearData Ω F ρ)) : Set.range (indexed_valued_vectors d) = (eval_sum_smul_basis d : Set (Fin ρ → Ω)) := by
  ext v
  constructor
  · rintro ⟨j, rfl⟩
    exact enumerated_vector_mem_basis_sums d j
  · intro wed_100
    exact ⟨(eval_sum_smul_basis d).equivFin ⟨v, wed_100⟩, by simp [indexed_valued_vectors]⟩

variable {L : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {n : ℕ}

def valued_linear_size (d : Finset (ValuedLinearData Ω F ρ)) (b : Valuation Ω ℝ≥0) (a : Fin n → Ω) : ℝ≥0 :=
  (d.sup fun i => b i.c) * Finset.univ.sup fun j => b (a j)

theorem sum_eq_single_of_eq_neutral (a : Fin n → Ω) : ∑ j, a j • (Pi.single j 1 : Fin n → Ω) = a := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem sum_smul_single_eq_mul (c : Ω) (a : Fin n → Ω) :
    ∑ j, a j • (c • Pi.single j 1 : Fin n → Ω) = fun k => a k * c := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem exists_nonzero_sup_valuation (b : Valuation Ω ℝ≥0) {d : Finset (ValuedLinearData Ω F ρ)} (hc : ∃ i ∈ d, i.c ≠ 0) :
    ∃ i ∈ d, (d.sup fun i => b i.c) = b i.c ∧ i.c ≠ 0 := by
  obtain ⟨i₁, hi₁, hc₁⟩ := hc
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup d ⟨i₁, hi₁⟩ fun i => b i.c
  refine ⟨i, hi, he, fun h0 => ?_⟩
  have h1 : b i₁.c ≤ d.sup fun i => b i.c := Finset.le_sup (f := fun i => b i.c) hi₁
  rw [he, h0, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at h1
  exact hc₁ h1

theorem period_correspondence_of_nonzero_coeff (b : Valuation Ω ℝ≥0) {d : Finset (ValuedLinearData Ω F ρ)} (hc : ∃ i ∈ d, i.c ≠ 0) :
    PeriodPairCorrespondence b (valued_linear_size (n := n) d b) ⊤ := by
  obtain ⟨i, -, he, hi⟩ := exists_nonzero_sup_valuation b hc
  refine ⟨n, fun j => i.c⁻¹ • Pi.single j 1, ?_, ?_⟩
  · refine Submodule.eq_top_iff'.2 fun a => (Submodule.mem_span_range_iff_exists_fun Ω).2
      ⟨fun j => a j * i.c, ?_⟩
    rw [sum_smul_single_eq_mul]
    funext k
    simp [mul_assoc, mul_inv_cancel₀ hi]
  · intro a
    rw [sum_smul_single_eq_mul, valued_linear_size, he, NNReal.mul_finset_sup]
    refine Finset.sup_congr rfl fun j _ => ?_
    rw [map_mul, map_inv₀, mul_left_comm, mul_inv_cancel₀ ((Valuation.ne_zero_iff b).2 hi), mul_one]

theorem bounded_subspace_linear_size (exi_136 : ValuationActionHypotheses L t) {d : Finset (ValuedLinearData Ω F ρ)} (hc : ∃ i ∈ d, i.c ≠ 0) :
    is_bounded_subspace (fun b : AbsoluteValueExtensionPoint L t => valued_linear_size (n := n) d b.1) ⊤ := by
  refine ⟨fun b => period_correspondence_of_nonzero_coeff b.1 hc, ?_⟩
  obtain ⟨N, -, hN, -⟩ := exi_136.level IterateUpperBound.box_parametrization_bot (d.image ValuedLinearData.c)
  refine ⟨N, n, fun j => Pi.single j 1, ?_, ?_, ?_⟩
  · exact Submodule.eq_top_iff'.2 fun a => (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨a, sum_eq_single_of_eq_neutral a⟩
  · intro γ b b' hm a
    simp only [sum_eq_single_of_eq_neutral, valued_linear_size]
    congr 1
    · refine Finset.sup_congr rfl fun i hi => ?_
      rw [show b'.1 i.c = b.1 (γ i.c) from hm i.c,
        show γ i.c = i.c from γ.commutes ⟨i.c, hN _ (Finset.mem_image_of_mem _ hi)⟩]
    · exact Finset.sup_congr rfl fun j _ => hm (a j)
  · refine uniform_extension_mono (integral_family_bound exi_136 (d.image ValuedLinearData.c)) fun b hb a => ?_
    obtain ⟨i, hi, -, mul_vec_mem_kernel⟩ := exists_nonzero_sup_valuation b.1 hc
    have h2 : b.1 i.c = 1 := (hb _ (Finset.mem_image_of_mem _ hi)).2 mul_vec_mem_kernel
    have h1 : (d.sup fun i => b.1 i.c) = 1 := le_antisymm
      (Finset.sup_le fun i' hi' => (hb _ (Finset.mem_image_of_mem _ hi')).1)
      (h2.symm.le.trans (Finset.le_sup (f := fun i => b.1 i.c) hi))
    simp only [sum_eq_single_of_eq_neutral, valued_linear_size, h1, one_mul]

theorem derivation_valuation_div_le {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] (ν : V → ℝ≥0)
    (f : V →ₗ[Ω] V') (a : V) : exists_factor_cyclic_quotient ν f ⊤ (f a) ≤ ν a :=
  csInf_le (OrderBot.bddBelow _) ⟨a, Submodule.mem_top, rfl, rfl⟩

end ramification_index_bound_1

open IntermediateFieldIndependence_2 ramification_index_bound_1 in
theorem valuation_submodule_property_1 : valuation_extension_condition_199 := by
  intro k
  unfold ramification_index_bound_1 discriminant_error_bound.field_extension_element_predicate_principle
  intro L Ω _ _ _ t hb F ρ d hc hs
  have exi_136 := k.valuation_matrix_of_block_normal_form hb
  set f := Fintype.linearCombination Ω (indexed_valued_vectors d) with hf
  have hr : (⊤ : Submodule Ω (Fin (eval_sum_smul_basis d).card → Ω)).map f = ⊤ := by
    rw [Submodule.map_top, hf, Fintype.range_linearCombination, range_eq_basis_sums, hs]
  have hμ : is_bounded_subspace (fun b : AbsoluteValueExtensionPoint L t => valued_linear_size (n := (eval_sum_smul_basis d).card) d b.1) ⊤ := bounded_subspace_linear_size exi_136 hc
  have hq := ((k.valuation_group_data.degree L Ω t hb (Fin (eval_sum_smul_basis d).card → Ω) (Fin ρ → Ω) (Fin ρ → Ω)).derivation_ratio_eq_shift _ f ⊤ hμ).1
  rw [hr] at hq
  refine ⟨fun b => exists_factor_cyclic_quotient (valued_linear_size d b.1) f ⊤, hq, fun b v => ?_⟩
  constructor
  · intro (h : exists_factor_cyclic_quotient (valued_linear_size d b.1) f ⊤ v ≤ 1) i hi
    obtain ⟨a, -, ha, he⟩ := ((k.valuation_group_data.norm Ω _ (Fin ρ → Ω) b.1).period_pair_map (valued_linear_size d b.1) f ⊤
      (hμ.1 b)).2 v (hr ▸ Submodule.mem_top)
    have hle : ∀ j, b.1 (i.c * a j) ≤ 1 := fun j => by
      refine le_trans ?_ (he ▸ h)
      rw [map_mul, valued_linear_size]
      exact mul_le_mul' (Finset.le_sup (f := fun i => b.1 i.c) hi)
        (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ j))
    have wed_100 : i.c • v = ∑ j, (⟨i.c * a j, hle j⟩ : b.1.integer) • indexed_valued_vectors d j := by
      rw [← ha, hf, Fintype.linearCombination_apply, Finset.smul_sum]
      simp [Subring.smul_def, smul_smul]
    rw [wed_100]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (enumerated_vector_mem_basis_sums d j))
  · intro h
    obtain ⟨i, hi, he, mul_vec_mem_kernel⟩ := exists_nonzero_sup_valuation b.1 hc
    have hm := h i hi
    rw [← range_eq_basis_sums, Submodule.mem_span_range_iff_exists_fun] at hm
    obtain ⟨o, ho⟩ := hm
    simp only [Subring.smul_def] at ho
    have period_pairing_add_left_1 : f (fun j => i.c⁻¹ * o j) = v := by
      rw [hf, Fintype.linearCombination_apply]
      simp_rw [← smul_smul]
      rw [← Finset.smul_sum, ho, smul_smul, inv_mul_cancel₀ mul_vec_mem_kernel, one_smul]
    have hC : b.1 i.c ≠ 0 := (Valuation.ne_zero_iff _).2 mul_vec_mem_kernel
    rw [← period_pairing_add_left_1]
    refine (derivation_valuation_div_le _ f _).trans ?_
    rw [valued_linear_size, he]
    calc b.1 i.c * Finset.univ.sup (fun j => b.1 (i.c⁻¹ * o j)) ≤ b.1 i.c * (b.1 i.c)⁻¹ := by
          refine mul_le_mul' le_rfl (Finset.sup_le fun j _ => ?_)
          rw [map_mul, map_inv₀]
          exact mul_le_of_le_one_right' ((Valuation.mem_integer_iff _ _).1 (o j).2)
      _ = 1 := mul_inv_cancel₀ hC

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
