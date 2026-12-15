import P.EtaleSolutionProductRatio_M16477

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

open IntermediateField Module
open scoped NNReal

theorem ratio_multiplier_zero : eta_100 0 = 0 := by simp [eta_100]

theorem multiplier_one : eta_100 1 = 0 := by simp [eta_100]

theorem val_131 {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) : eta_100 (x * y) = eta_100 x + eta_100 y := by
  simp only [eta_100, NNReal.coe_mul]
  rw [Real.log_mul (by exact_mod_cast hx) (by exact_mod_cast hy)]
  ring

theorem val_102 (x : ℝ≥0) : eta_100 x⁻¹ = -eta_100 x := by
  simp [eta_100, Real.log_inv]

theorem fin_104 {x y : ℝ≥0} (hx : 0 < x) (h : x ≤ y) : eta_100 y ≤ eta_100 x := by
  simp only [eta_100, neg_le_neg_iff]
  exact Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h)

theorem log_prod_1 {ι : Type} (s : Finset ι) (f : ι → ℝ≥0) (h : ∀ i ∈ s, f i ≠ 0) :
    eta_100 (∏ i ∈ s, f i) = ∑ i ∈ s, eta_100 (f i) := by
  simp only [eta_100, NNReal.coe_prod]
  rw [Real.log_prod (fun i hi => by exact_mod_cast h i hi), Finset.sum_neg_distrib]

theorem matrix_bounds_of_pow (x : ℝ≥0) (n : ℕ) : eta_100 (x ^ n) = n * eta_100 x := by
  simp [eta_100, Real.log_pow]

section Local

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
  {r : ℕ} {e : Fin r → V}

theorem valued_family_condition.map_zero_1 (h : valued_family_condition b ν e) : ν 0 = 0 := by
  have h0 := h 0
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, Valuation.map_zero] at h0
  rw [h0]
  exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) (by positivity)

theorem valued_family_condition.apply (h : valued_family_condition b ν e) (i : Fin r) : ν (e i) = 1 := by
  have h1 := h (Pi.single i 1)
  have hs : ∑ j, (Pi.single i (1 : Ω) : Fin r → Ω) j • e j = e i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hs] at h1
  rw [h1]
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  · have := Finset.le_sup (f := fun j => b ((Pi.single i (1 : Ω) : Fin r → Ω) j)) (Finset.mem_univ i)
    simpa using this

theorem valued_family_condition.integral_extension_map (h : valued_family_condition b ν e) : LinearIndependent Ω e := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 := h g
  rw [hg, h.map_zero_1] at h1
  have hle : b (g i) ≤ Finset.univ.sup fun j => b (g j) :=
    Finset.le_sup (f := fun j => b (g j)) (Finset.mem_univ i)
  rw [← h1] at hle
  exact (Valuation.zero_iff b).mp (le_antisymm hle (by positivity))

theorem valued_family_condition.mem_span_of_valuation_tests (v : V) (wed_100 : v ∈ Submodule.span Ω (Set.range e)) :
    ∃ a : Fin r → Ω, v = ∑ i, a i • e i := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp wed_100
  exact ⟨a, ha.symm⟩

theorem valued_family_condition.smul (h : valued_family_condition b ν e) (c : Ω) {v : V} (wed_100 : v ∈ Submodule.span Ω (Set.range e)) :
    ν (c • v) = b c * ν v := by
  obtain ⟨a, rfl⟩ := valued_family_condition.mem_span_of_valuation_tests v wed_100
  have hc : c • ∑ i, a i • e i = ∑ i, (c * a i) • e i := by
    rw [Finset.smul_sum]; simp [mul_smul]
  rw [hc, h, h]
  simp only [map_mul]
  rw [NNReal.mul_finset_sup]

theorem valued_family_condition.lev_100 (h : valued_family_condition b ν e) {v w : V} (wed_100 : v ∈ Submodule.span Ω (Set.range e))
    (hw : w ∈ Submodule.span Ω (Set.range e)) : ν (v + w) ≤ max (ν v) (ν w) := by
  obtain ⟨a, rfl⟩ := valued_family_condition.mem_span_of_valuation_tests v wed_100
  obtain ⟨a', rfl⟩ := valued_family_condition.mem_span_of_valuation_tests w hw
  have hs : ∑ i, a i • e i + ∑ i, a' i • e i = ∑ i, (a i + a' i) • e i := by
    rw [← Finset.sum_add_distrib]; simp [add_smul]
  rw [hs, h, h, h]
  apply Finset.sup_le
  intro i _
  refine (Valuation.map_add b _ _).trans (max_le_max ?_ ?_)
  · exact Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ i)
  · exact Finset.le_sup (f := fun j => b (a' j)) (Finset.mem_univ i)

theorem PeriodPairCorrespondence.finite_dimensional_of_algebraic_subextension {W : Submodule Ω V} (h : PeriodPairCorrespondence b ν W) : FiniteDimensional Ω W := by
  obtain ⟨r, e, hs, -⟩ := h
  subst hs
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem PeriodPairCorrespondence.linear_independent_smul_generator {W : Submodule Ω V} (h : valued_family_condition b ν e) (hs : Submodule.span Ω (Set.range e) = W) :
    finrank Ω W = r := by
  subst hs
  rw [finrank_span_eq_card h.integral_extension_map, Fintype.card_fin]

theorem adapted_coordinate_mem (W : Submodule Ω V) (i : Fin (finrank Ω W)) : exists_valuation_adapted_coordinates W i ∈ W := by
  unfold exists_valuation_adapted_coordinates
  split_ifs
  · exact (finBasis Ω W i).2
  · exact W.zero_mem

theorem adapted_coordinates_span (W : Submodule Ω V) [FiniteDimensional Ω W] :
    LinearIndependent Ω (exists_valuation_adapted_coordinates W) ∧ Submodule.span Ω (Set.range (exists_valuation_adapted_coordinates W)) = W := by
  have hb : exists_valuation_adapted_coordinates W = W.subtype ∘ finBasis Ω W := by
    have hf : Module.Finite Ω W := inferInstance
    unfold exists_valuation_adapted_coordinates
    rw [dif_pos hf]
    rfl
  rw [hb]
  refine ⟨(finBasis Ω W).linearIndependent.map' W.subtype (Submodule.ker_subtype W), ?_⟩
  rw [Set.range_comp, Submodule.span_image, (finBasis Ω W).span_eq, Submodule.map_top,
    Submodule.range_subtype]

theorem valued_family_condition.congr {ν' : V → ℝ≥0} (h : valued_family_condition b ν e)
    (hν : ∀ v ∈ Submodule.span Ω (Set.range e), ν v = ν' v) : valued_family_condition b ν' e := by
  intro a
  rw [← hν _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)), h]

theorem PeriodPairCorrespondence.congr {ν' : V → ℝ≥0} {W : Submodule Ω V} (h : PeriodPairCorrespondence b ν W) (hν : ∀ v ∈ W, ν v = ν' v) :
    PeriodPairCorrespondence b ν' W := by
  obtain ⟨r, e, hs, he⟩ := h
  exact ⟨r, e, hs, he.congr fun v wed_100 => hν v (hs ▸ wed_100)⟩

theorem matrix_relation_of_equal_tests {ν' : V → ℝ≥0} {W : Submodule Ω V} (hν : ∀ v ∈ W, ν v = ν' v) (he : ∀ i, e i ∈ W) :
    compact_chart_density_gluing Ω ν e = compact_chart_density_gluing Ω ν' e := by
  unfold compact_chart_density_gluing
  congr 1
  funext g
  refine Finset.prod_congr rfl fun i _ => hν _ ?_
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (he j)

theorem drop_congr {ν₁ ν₂ h_arg_6841 h_arg_4693 : V → ℝ≥0} {W : Submodule Ω V} (h₁ : ∀ v ∈ W, ν₁ v = h_arg_6841 v)
    (h₂ : ∀ v ∈ W, ν₂ v = h_arg_4693 v) : drop ν₁ ν₂ W = drop h_arg_6841 h_arg_4693 W := by
  unfold drop
  rw [matrix_relation_of_equal_tests h₁ (adapted_coordinate_mem W), matrix_relation_of_equal_tests h₂ (adapted_coordinate_mem W)]

end Local

section absolute_value_sum_dedekind_condition

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω}

theorem weighted_subspace_height_congr {ν ν' : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {W : Submodule Ω V} (hν : ∀ b, ∀ v ∈ W, ν b v = ν' b v) :
    weighted_subspace_height ν W = weighted_subspace_height ν' W := by
  unfold weighted_subspace_height
  congr 1
  funext b
  rw [matrix_relation_of_equal_tests (hν b) (adapted_coordinate_mem W)]

theorem is_bounded_subspace.congr {ν ν' : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {W : Submodule Ω V} (h : is_bounded_subspace ν W)
    (hν : ∀ b, ∀ v ∈ W, ν b v = ν' b v) : is_bounded_subspace ν' W := by
  obtain ⟨hl, N, r, e, hs, hr, ha⟩ := h
  have hm : ∀ a : Fin r → Ω, ∑ i, a i • e i ∈ W := fun a =>
    hs ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨fun b => (hl b).congr (hν b), N, r, e, hs, ?_, ?_⟩
  · intro γ b b' h_cont_63 a
    rw [← hν b' _ (hm a), ← hν b _ (hm _), hr γ b b' h_cont_63 a]
  · obtain ⟨c, hc, hp⟩ := ha
    exact ⟨c, hc, fun b hb => (hp b hb).congr fun v wed_100 => hν b v (hs ▸ wed_100)⟩

def IterateUpperBound.box_parametrization_bot : IterateUpperBound L t := ⟨⊥, inferInstance⟩

theorem nonsingular_zero_1 : Isn_100 (0 : AbsoluteValueExtensionPoint L t → ℝ) :=
  ⟨⟨IterateUpperBound.box_parametrization_bot, fun _ _ _ => rfl⟩, ⟨1, one_ne_zero, fun _ _ => rfl⟩⟩

theorem Isn_100.map₂ (hA : ∀ p q : AbsoluteValueExtensionPoint L t → Prop, uniform_extension_property p → uniform_extension_property q → uniform_extension_property fun b => p b ∧ q b)
    (f : ℝ → ℝ → ℝ) (hf : f 0 0 = 0) {φ ψ : AbsoluteValueExtensionPoint L t → ℝ} (hφ : Isn_100 φ) (hψ : Isn_100 ψ) :
    Isn_100 fun b => f (φ b) (ψ b) := by
  obtain ⟨⟨N₁, h₁⟩, a₁⟩ := hφ
  obtain ⟨⟨N₂, h₂⟩, a₂⟩ := hψ
  have := N₁.2
  have := N₂.2
  refine ⟨⟨⟨N₁.1 ⊔ N₂.1, inferInstance⟩, fun b b' hs => ?_⟩, ?_⟩
  · show f (φ b) (ψ b) = f (φ b') (ψ b')
    rw [h₁ b b' fun a ha => hs a ((le_sup_left : N₁.1 ≤ N₁.1 ⊔ N₂.1) ha),
      h₂ b b' fun a ha => hs a ((le_sup_right : N₂.1 ≤ N₁.1 ⊔ N₂.1) ha)]
  · obtain ⟨a, ha, hp⟩ := hA _ _ a₁ a₂
    exact ⟨a, ha, fun b hb => by obtain ⟨h1, h2⟩ := hp b hb; simp [h1, h2, hf]⟩

variable {I : (AbsoluteValueExtensionPoint L t → ℝ) → ℝ}

theorem PositivePlaceFunctional.exists_bounded_local_ideal_expansion (hI : PositivePlaceFunctional I) : I 0 = 0 := by
  have h := hI.smul 0 0 nonsingular_zero_1
  simpa using h

theorem PositivePlaceFunctional.fg_adjoin_and_is_transcendence_basis (hI : PositivePlaceFunctional I) (hA : ∀ p q : AbsoluteValueExtensionPoint L t → Prop, uniform_extension_property p → uniform_extension_property q → uniform_extension_property fun b => p b ∧ q b)
    {φ ψ : AbsoluteValueExtensionPoint L t → ℝ} (hφ : Isn_100 φ) (hψ : Isn_100 ψ) : I (φ - ψ) = I φ - I ψ := by
  have hs : Isn_100 (φ - ψ) := Isn_100.map₂ hA (fun x y => x - y) (by simp) hφ hψ
  have h := hI.add ψ (φ - ψ) hψ hs
  rw [add_sub_cancel] at h
  linarith

theorem PositivePlaceFunctional.mono (hI : PositivePlaceFunctional I) (hA : ∀ p q : AbsoluteValueExtensionPoint L t → Prop, uniform_extension_property p → uniform_extension_property q → uniform_extension_property fun b => p b ∧ q b)
    {φ ψ : AbsoluteValueExtensionPoint L t → ℝ} (hφ : Isn_100 φ) (hψ : Isn_100 ψ) (h : φ ≤ ψ) : I φ ≤ I ψ := by
  have hs : Isn_100 (ψ - φ) := Isn_100.map₂ hA (fun x y => x - y) (by simp) hψ hφ
  have h0 := hI.nonneg (ψ - φ) hs fun b => sub_nonneg.mpr (h b)
  rw [hI.fg_adjoin_and_is_transcendence_basis hA hψ hφ] at h0
  linarith

theorem PositivePlaceFunctional.pol_100 (hI : PositivePlaceFunctional I) (hA : ∀ p q : AbsoluteValueExtensionPoint L t → Prop, uniform_extension_property p → uniform_extension_property q → uniform_extension_property fun b => p b ∧ q b)
    {ι : Type} (s : Finset ι) (φ : ι → AbsoluteValueExtensionPoint L t → ℝ) (h : ∀ i ∈ s, Isn_100 (φ i)) :
    Isn_100 (∑ i ∈ s, φ i) ∧ I (∑ i ∈ s, φ i) = ∑ i ∈ s, I (φ i) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) fun a s ha ih h => ?_
  · simp only [Finset.sum_empty]
    exact ⟨nonsingular_zero_1, hI.exists_bounded_local_ideal_expansion⟩
  · have h' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ha' := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨Isn_100.map₂ hA (fun x y => x + y) (by simp) ha' h'.1, by rw [hI.add _ _ ha' h'.1, h'.2]⟩

end absolute_value_sum_dedekind_condition

end w_arith.IntermediateFieldIndependence_2
