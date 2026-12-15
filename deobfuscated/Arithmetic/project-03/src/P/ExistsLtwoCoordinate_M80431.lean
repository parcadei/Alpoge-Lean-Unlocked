module
public import P.InfinitePlaceApplyNatCast_M20018
public import P.Value_M26443

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open NumberField AbcStatement_1 MvPolynomial

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]

private theorem sum_over_determinant_fiber {α : Type} {m : ℕ} (μ : α →₀ ℕ) (hμ : Finsupp.weight 1 μ = m) :
    ∃ τ : Fin m → α, ∀ (L : Type) [CommMonoid L] (f : α → L), ∏ i, f (τ i) = μ.prod fun a n => f a ^ n := by
  classical
  obtain ⟨l, h_arg_1600⟩ : ∃ l, l = μ.toMultiset.toList := ⟨_, rfl⟩
  have hl : l.length = m := by
    rw [h_arg_1600, Multiset.length_toList, Finsupp.card_toMultiset, ← hμ, Finsupp.weight_apply]
    exact Finsupp.sum_congr fun _ _ => by simp
  subst hl
  refine ⟨fun i => l[i.1], fun L _ f => ?_⟩
  rw [Fin.prod_univ_fun_getElem, h_arg_1600, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
    Finset.prod_multiset_map_count, Finsupp.toFinset_toMultiset]
  simp [Finsupp.prod, Finsupp.count_toMultiset]

private theorem matrix_smul_sum_comp {F V : Type} [Field F] [AddCommGroup V] [Module F V] {m r : Type} [Fintype m]
    [Fintype r] (A : Matrix m r F) (g : r → F) (b : m → V) :
    ∑ l, g l • ∑ j, A j l • b j = ∑ j, (A.mulVec g) j • b j := by
  simp only [Matrix.mulVec, dotProduct, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]

private theorem coeff_eq_of_sum_smul_eq {F V : Type} [Field F] [AddCommGroup V] [Module F V] {m : Type} [Fintype m]
    {b : m → V} (hb : LinearIndependent F b) {u v : m → F} (h : ∑ j, u j • b j = ∑ j, v j • b j) : u = v := by
  have := Fintype.linearIndependent_iff.mp hb (u - v) (by simp [sub_smul, Finset.sum_sub_distrib, h])
  exact funext fun j => sub_eq_zero.mp (this j)

private theorem exists_ltwo_coordinate {α : Type} [Finite α] {m : ℕ} (e : ∀ o, α → K o) (M : Ω → ℕ)
    (b : ∀ o, Fin (M o) → K o) (T : ∀ o, (Fin m → α) → Fin (M o) → F o) (hT : ∀ o τ j, ht (T o τ j) ≤ H o)
    (h_loc_17865 : ∀ o τ, ∏ i, e o (τ i) = ∑ j, T o τ j • b o j) (P : MvPolynomial α (compatible_sections_subring F H))
    (hP : P.IsHomogeneous m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ o, ∃ y : Fin (M o) → F o, (∀ j, ht (y j) ≤ C * max 1 (H o)) ∧
      aeval (e o) (P.map (compatible_sections_subring.value_1 o)) = ∑ j, y j • b o j := by
  classical
  obtain ⟨C, analytic_geometry, hC⟩ := compatible_sections_subring.uniform_height_map_coeff_le P
  choose τ hτ using fun μ : P.support => sum_over_determinant_fiber μ.1 (hP (mem_support_iff.mp μ.2))
  set S := P.support.attach
  refine ⟨Real.log S.card + S.card * (C + 1), by positivity, fun o =>
    ⟨fun j => ∑ μ ∈ S, (P.coeff μ.1).1 o * T o (τ μ) j, fun j => ?_, ?_⟩⟩
  · have hX : 1 ≤ max 1 (H o) := le_max_left _ _
    refine (hei_108 _ _).trans ?_
    have hs : ∑ μ ∈ S, ht ((P.coeff μ.1).1 o * T o (τ μ) j) ≤ ∑ μ ∈ S, (C + 1) * max 1 (H o) :=
      Finset.sum_le_sum fun μ _ => (height_mul_le_2 _ _).trans <| by
        have h1 : ht ((P.coeff μ.1).1 o) ≤ C * max 1 (H o) := by simpa [MvPolynomial.coeff_map] using hC μ.1 o
        linarith [hT o (τ μ) j, le_max_right 1 (H o)]
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    have hl := Real.log_natCast_nonneg S.card
    nlinarith
  · conv_lhs => rw [P.as_sum, ← Finset.sum_attach]
    simp only [map_sum, MvPolynomial.map_monomial, MvPolynomial.aeval_monomial, compatible_sections_subring.point_value_eq_map_aeval,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← hτ μ, h_loc_17865, ← Algebra.smul_def, Finset.smul_sum]
    simp only [smul_smul]

theorem compatible_sections_subring.homogeneous_substitution_degree_2 {α ι : Type} [Finite α] [Fintype ι] {m : ℕ} (e : ∀ o, α → K o)
    (he : ∀ o, integral_structure_matrices (F o) m (e o) (H o)) (Φ : ι → MvPolynomial α (compatible_sections_subring F H))
    (Ψ : MvPolynomial α (compatible_sections_subring F H)) (hΦ : ∀ i, (Φ i).IsHomogeneous m) (hΨ : Ψ.IsHomogeneous m)
    (h : ∀ o, aeval (e o) (Ψ.map (compatible_sections_subring.value_1 o)) ∈
      Submodule.span (F o) (Set.range fun i => aeval (e o) ((Φ i).map (compatible_sections_subring.value_1 o)))) :
    ∃ c : ι → compatible_sections_subring F H, ∀ o, aeval (e o) (Ψ.map (compatible_sections_subring.value_1 o)) =
      ∑ i, (c i).1 o • aeval (e o) ((Φ i).map (compatible_sections_subring.value_1 o)) := by
  classical
  have lie_bracket_eq_zero_of_ne : ∀ o, ∃ (M : ℕ) (b : Fin M → K o), LinearIndependent (F o) b ∧ ∀ τ : Fin m → α,
      ∃ T : Fin M → F o, (∀ j, ht (T j) ≤ H o) ∧ ∏ i, e o (τ i) = ∑ j, T j • b j := he
  choose M b hb hT using lie_bracket_eq_zero_of_ne
  choose T h_le_3913 h_loc_24518 using hT
  obtain ⟨h_arg_4839, h_arg_13575, hψ⟩ := exists_ltwo_coordinate e M b T h_le_3913 h_loc_24518 Ψ hΨ
  choose h_arg_7500 h_loc_25110 h_loc_8435 using hψ
  choose h_arg_9192 h_arg_8551 h_cont_19 using fun i => exists_ltwo_coordinate e M b T h_le_3913 h_loc_24518 (Φ i) (hΦ i)
  choose h_arg_12853 hyΦ h_loc_1929 using h_cont_19
  choose ValuationPullbackBounds h_le_7629 h_loc_1261 using fun k : ℕ => exists_linear_solution_height_bound (Fin k)
  set D := ∑ k ∈ Finset.range (Fintype.card ι + 1), ValuationPullbackBounds k
  set Int_101 := h_arg_4839 + ∑ i, h_arg_9192 i
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun k _ => h_le_7629 k
  have h_le_7215 : 0 ≤ Int_101 := add_nonneg h_arg_13575 (Finset.sum_nonneg fun i _ => h_arg_8551 i)
  have hme_100 : ∀ o, ∃ c : ι → F o, (∀ i, ht (c i) ≤ D * (Int_101 * max 1 (H o) + 1)) ∧
      aeval (e o) (Ψ.map (compatible_sections_subring.value_1 o)) =
        ∑ i, c i • aeval (e o) ((Φ i).map (compatible_sections_subring.value_1 o)) := by
    intro o
    set φ : ι → K o := fun i => aeval (e o) ((Φ i).map (compatible_sections_subring.value_1 o))
    obtain ⟨κ, a, ha, hlo_136, hli⟩ : ∃ (κ : Type) (a : κ → ι), Function.Injective a ∧
        Submodule.span (F o) (Set.range (φ ∘ a)) = Submodule.span (F o) (Set.range φ) ∧
        LinearIndependent (F o) (φ ∘ a) := exists_linearIndependent' (F o) φ
    have : Finite κ := Finite.of_injective a ha
    set k := Nat.card κ
    set h_loc_24655 := Finite.equivFin κ
    set a' : Fin k → ι := a ∘ h_loc_24655.symm
    have ha' : Function.Injective a' := ha.comp h_loc_24655.symm.injective
    have h_linIndep_29 : LinearIndependent (F o) (φ ∘ a') := hli.comp _ h_loc_24655.symm.injective
    have h_loc_12334 : Submodule.span (F o) (Set.range (φ ∘ a')) = Submodule.span (F o) (Set.range φ) := by
      rw [← hlo_136]
      exact congrArg _ (h_loc_24655.symm.surjective.range_comp (φ ∘ a))
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun (F o)).mp (by rw [h_loc_12334]; exact h o)
    set A : Matrix (Fin (M o)) (Fin k) (F o) := Matrix.of fun j l => h_arg_12853 (a' l) o j
    have hφA : ∀ l, φ (a' l) = ∑ j, A j l • b o j := fun l => h_loc_1929 (a' l) o
    have hA : LinearIndependent (F o) A.col := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h_loc_20630 : A.mulVec g = 0 := by
        funext j
        have := congrFun hg j
        simpa [Matrix.mulVec, dotProduct, Matrix.col, Finset.sum_apply, mul_comm] using this
      refine Fintype.linearIndependent_iff.mp h_linIndep_29 g ?_
      simp only [Function.comp_apply, hφA]
      rw [matrix_smul_sum_comp A g (b o), h_loc_20630]
      simp
    have valuation_test_element : A.mulVec d = h_arg_7500 o := coeff_eq_of_sum_smul_eq (hb o) (by
      rw [← matrix_smul_sum_comp, ← h_loc_8435 o, ← hd]
      simp only [Function.comp_apply, hφA])
    have hX : 1 ≤ max 1 (H o) := le_max_left _ _
    have hB0 : 0 ≤ Int_101 * max 1 (H o) := mul_nonneg h_le_7215 (by linarith)
    have h_loc_241 : ∀ j l, ht (A j l) ≤ Int_101 * max 1 (H o) := fun j l => (hyΦ (a' l) o j).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le h_arg_13575
        (Finset.single_le_sum (fun i _ => h_arg_8551 i) (Finset.mem_univ _))) (by linarith))
    have h_loc_15048 : ∀ j, ht (h_arg_7500 o j) ≤ Int_101 * max 1 (H o) := fun j => (h_loc_25110 o j).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => h_arg_8551 i)) (by linarith))
    have h_le_4336 := h_loc_1261 k (F o) (Fin (M o)) A (h_arg_7500 o) d _ hB0 hA h_loc_241 h_loc_15048 valuation_test_element
    have hk : k ≤ Fintype.card ι := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective a ha
    have h_ne_93 : ValuationPullbackBounds k ≤ D :=
      Finset.single_le_sum (fun k _ => h_le_7629 k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    refine ⟨Function.extend a' d 0, fun i => ?_, ?_⟩
    · by_cases hi : ∃ l, a' l = i
      · obtain ⟨l, rfl⟩ := hi
        rw [ha'.extend_apply]
        exact (h_le_4336 l).trans (mul_le_mul_of_nonneg_right h_ne_93 (by linarith))
      · rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, height_zero]
        exact mul_nonneg hD0 (by linarith)
    · rw [← hd]
      refine Fintype.sum_of_injective a' ha' _ _ (fun i hi => ?_) fun l => ?_
      · rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, zero_smul]
      · rw [ha'.extend_apply]
        rfl
  choose c hc h_loc_5494 using hme_100
  refine ⟨fun i => ⟨fun o => c o i, compatible_sections_subring.valuation_base_change_of_order_one.mpr ⟨D * (Int_101 + 1), fun o => (hc o i).trans ?_⟩⟩, h_loc_5494⟩
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left 1 (H o)) hD0, mul_nonneg hD0 h_le_7215]

end w_arith.scalar_extension_condition_1
