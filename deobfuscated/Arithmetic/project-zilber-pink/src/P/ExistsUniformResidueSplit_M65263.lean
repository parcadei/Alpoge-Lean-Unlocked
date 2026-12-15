module
public import P.FlatUltrafilterModel_M04735
public import P.ModularTransformOfLt_M91621

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels com_125.ResidueMeasures_2

theorem exists_uniform_residue_split {q b k q₀ q' : ℕ} [NeZero q] [NeZero q₀] [NeZero q'] (hb : 2 ≤ b) (hbq : b ^ 4 ≤ q)
    (hq₀ : q₀ = Nat.sqrt q * b) (hq' : q' = q / Nat.sqrt q) {L : characteristic_locus → ZMod q} (hL : siegel_uniformization_1 L) :
    ∃ (X : characteristic_locus → ZMod q₀) (Y : characteristic_locus → ZMod q'), siegel_uniformization_1 (exi_114 X Y) ∧
      ∀ (m : ℕ) [NeZero m], m ≤ b → ∃ E E₀ : characteristic_locus → ZMod m,
        siegel_uniformization_1 (exi_114 E E₀) ∧ Indep E₀ (exi_114 (exists_uniform_adjoint_residual_bound L) E) ∧
        thi_100 (fun ω => E ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound L) ω) ≤ (m : ℝ) / q ∧
        thi_100 (fun ω => E₀ ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound Y) ω) ≤ 3 * (m : ℝ) / b ∧
        ∀ v : ℕ, v ≤ k → thi_100 (fun ω => E ω - ((Nat.sqrt q + v : ℕ) : ZMod m) * E₀ ω ≠
          derivation_residue_set m (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω' => -(v : ℤ) * exists_uniform_adjoint_residual_bound Y ω')) ω) ≤ (6 * (m : ℝ) + 2 * k) / b := by
  classical
  set Q := Nat.sqrt q with h_loc_22225
  have h_loc_15306 : b ^ 2 * b ^ 2 ≤ q := by
    calc b ^ 2 * b ^ 2 = b ^ 4 := by ring
      _ ≤ q := hbq
  have h_le_7176 : b ^ 2 ≤ Q := Nat.le_sqrt.2 h_loc_15306
  have h_ne_zero_1195 : b ≤ b ^ 2 := by nlinarith
  have h_loc_24222 : b ≤ Q := le_trans h_ne_zero_1195 h_le_7176
  have h_loc_969 : Q * Q ≤ q := Nat.sqrt_le q
  have h_le_8379 : 4 ≤ Q := by nlinarith
  have h_loc_20828 : Q ≤ q' := by rw [hq']; exact (Nat.le_div_iff_mul_le (by omega)).2 h_loc_969
  have h_loc_17548 : Q * q' ≤ q := by rw [hq']; exact Nat.mul_div_le q Q
  have h_le_2801 : q' ≤ 2 * Q := by
    rw [hq']
    apply Nat.div_le_of_le_mul
    have := Nat.lt_succ_sqrt q
    rw [← h_loc_22225, Nat.succ_eq_add_one] at this
    nlinarith
  haveI : NeZero b := ⟨by omega⟩
  haveI : NeZero Q := ⟨by omega⟩
  obtain ⟨I, hI⟩ := hL.1
  obtain ⟨C, weight_valuation_condition_2, h_loc_9808, h_loc_20016, h_arg_10417⟩ := finsupp_dual_coordinate_relation (ZMod b) I
  have h_loc_18780 := depends_on_of_finite_support h_arg_10417
  obtain ⟨constraint_indicator_product, complex_sequence_estimate, exists_normalized_moment_derivative, h_arg_11044, h_arg_13671⟩ := finsupp_dual_coordinate_relation (ZMod Q × ZMod q') (I ∪ weight_valuation_condition_2)
  have h_loc_4561 := depends_on_of_finite_support h_arg_13671
  have h_loc_21462 := Finset.disjoint_union_left.1 exists_normalized_moment_derivative
  let h_loc_18306 : ℕ → ZMod Q × ZMod q' := fun v => (((v % Q : ℕ) : ZMod Q), ((v / Q : ℕ) : ZMod q'))
  have h_exists_88 : ∀ c, ∃ v, v < Q * q' ∧ h_loc_18306 v = c ∧ ∀ v', v' < Q * q' → h_loc_18306 v' = c → v' = v := by
    rintro ⟨a, map_polynomial_family_comp⟩
    have ha := ZMod.val_lt a
    have hbb' := ZMod.val_lt map_polynomial_family_comp
    refine ⟨a.val + Q * map_polynomial_family_comp.val, by nlinarith [Nat.mul_le_mul_left Q hbb'], ?_, ?_⟩
    · simp only [h_loc_18306, Prod.mk.injEq]
      constructor
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, ZMod.natCast_zmod_val]
      · rw [Nat.add_mul_div_left _ _ (by omega : 0 < Q), Nat.div_eq_of_lt ha, zero_add, ZMod.natCast_zmod_val]
    · intro v' hv' e
      simp only [h_loc_18306, Prod.mk.injEq] at e
      have e1 : v' % Q = a.val := by rw [← e.1, ZMod.val_cast_of_lt (Nat.mod_lt _ (by omega))]
      have e2 : v' / Q = map_polynomial_family_comp.val := by rw [← e.2, ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul hv')]
      rw [← e1, ← e2, Nat.mod_add_div]
  let AB := modular_coordinate_transform_1 (Q * q') 1 h_loc_18306 L constraint_indicator_product
  have h_loc_21760 : siegel_uniformization_1 AB := modular_transform_fiber (u := 1) (by simp [ZMod.card]) (by simpa using h_loc_17548) h_exists_88 hL h_arg_11044
    (indep_of_disjoint_supports hI h_loc_4561 h_loc_21462.1)
  have h_le_5704 : DependsOn AB ((I ∪ complex_sequence_estimate : Finset prime_measure_index) : Set prime_measure_index) := depends_on_transform_union _ _ _ hI h_loc_4561
  let A : characteristic_locus → ZMod Q := fun ω => (AB ω).1
  let B : characteristic_locus → ZMod q' := fun ω => (AB ω).2
  have h_lt_1306 : ∀ ω, (L ω).val < Q * q' → (L ω).val = (A ω).val + Q * (B ω).val := by
    intro ω h
    have h' : (L ω).val < Q * q' * 1 := by simpa using h
    simp only [A, B, AB, modular_transform_of_lt h', Nat.mod_eq_of_lt h, h_loc_18306]
    rw [ZMod.val_cast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul h)]
    exact (Nat.mod_add_div _ _).symm
  let X : characteristic_locus → ZMod q₀ := fun ω => (((A ω).val + Q * (C ω).val : ℕ) : ZMod q₀)
  let Y : characteristic_locus → ZMod q' := fun ω => B ω - (((C ω).val : ℕ) : ZMod q')
  have h_loc_11960 : siegel_uniformization_1 (exi_114 AB C) := uniform_pair_iff.2 ⟨h_loc_21760, h_loc_20016, indep_of_disjoint_supports h_le_5704 h_loc_18780 (by
    rw [Finset.disjoint_union_left]; exact ⟨h_loc_9808, h_loc_21462.2.symm⟩)⟩
  have hlt : ∀ (a : ZMod Q) (c : ZMod b), a.val + Q * c.val < q₀ := by
    intro a c
    rw [hq₀]
    have h1 := ZMod.val_lt a
    have h2 := ZMod.val_lt c
    nlinarith [Nat.mul_le_mul_left Q h2]
  let G : (ZMod Q × ZMod q') × ZMod b → ZMod q₀ × ZMod q' := fun x =>
    (((x.1.1.val + Q * x.2.val : ℕ) : ZMod q₀), x.1.2 - ((x.2.val : ℕ) : ZMod q'))
  have hG : Function.Injective G := by
    rintro ⟨⟨a, map_polynomial_family_comp⟩, c⟩ ⟨⟨a', mixed_anticommutator⟩, c'⟩ h
    simp only [G, Prod.mk.injEq] at h
    have e := congrArg ZMod.val h.1
    rw [ZMod.val_cast_of_lt (hlt a c), ZMod.val_cast_of_lt (hlt a' c')] at e
    have h_ne_zero_368 : 0 < Q := by omega
    have complex_linear_part_basis : a.val = a'.val := by
      have := congrArg (· % Q) e
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt a),
        Nat.mod_eq_of_lt (ZMod.val_lt a')] using this
    have aeval_tower_eq_eval_map : c.val = c'.val := by
      have := congrArg (· / Q) e
      simpa [Nat.add_mul_div_left _ _ h_ne_zero_368, Nat.div_eq_of_lt (ZMod.val_lt a),
        Nat.div_eq_of_lt (ZMod.val_lt a')] using this
    have ha : a = a' := ZMod.val_injective _ complex_linear_part_basis
    have hc : c = c' := ZMod.val_injective _ aeval_tower_eq_eval_map
    subst ha hc
    have hb' : map_polynomial_family_comp = mixed_anticommutator := by simpa using h.2
    rw [hb']
  have hcard : Fintype.card ((ZMod Q × ZMod q') × ZMod b) = Fintype.card (ZMod q₀ × ZMod q') := by
    simp only [Fintype.card_prod, ZMod.card, hq₀]
    ring
  let h_loc_16674 := Equiv.ofBijective G ((Fintype.bijective_iff_injective_and_card G).2 ⟨hG, hcard⟩)
  refine ⟨X, Y, siegel_uniformization_comp_equiv h_loc_11960 h_loc_16674, ?_⟩
  intro m _ hmb
  have hm0 : 0 < m := NeZero.pos m
  obtain ⟨MatrixExpression, h_loc_12287, h_loc_4519, h_loc_2137, h_arg_170⟩ := finsupp_dual_coordinate_relation (ZMod m) (I ∪ weight_valuation_condition_2 ∪ complex_sequence_estimate)
  have h_loc_20780 := depends_on_of_finite_support h_arg_170
  obtain ⟨FC, JD, h_loc_20489, h_arg_5151, h_arg_11674⟩ := finsupp_dual_coordinate_relation (ZMod m) (I ∪ weight_valuation_condition_2 ∪ complex_sequence_estimate ∪ h_loc_12287)
  have h_loc_3632 := depends_on_of_finite_support h_arg_11674
  let h_loc_4708 : ℕ → ZMod m := fun v => (v : ZMod m)
  have h_measurable_40 : ∀ c : ZMod m, ∃ v, v < m ∧ h_loc_4708 v = c ∧ ∀ v', v' < m → h_loc_4708 v' = c → v' = v := by
    intro c
    refine ⟨c.val, ZMod.val_lt c, ZMod.natCast_zmod_val c, fun v' hv' e => ?_⟩
    have h := ZMod.val_cast_of_lt hv'
    rw [← e]
    exact h.symm
  let E := modular_coordinate_transform_1 m (q / m) h_loc_4708 L MatrixExpression
  let ScaledLaurentMonomialData := modular_coordinate_transform_1 m (b / m) h_loc_4708 C FC
  let E₀ : characteristic_locus → ZMod m := fun ω => (((B ω).val : ℕ) : ZMod m) - ScaledLaurentMonomialData ω
  have hIE : Disjoint I h_loc_12287 := Finset.disjoint_of_subset_left (by intro x hx; simp [hx]) h_loc_4519
  have hCD : Disjoint weight_valuation_condition_2 JD := Finset.disjoint_of_subset_left (by intro x hx; simp [hx]) h_loc_20489
  have h_loc_22855 : siegel_uniformization_1 E := modular_transform_fiber (ZMod.card m) (Nat.mul_div_le q m) h_measurable_40 hL h_loc_2137
    (indep_of_disjoint_supports hI h_loc_20780 hIE)
  have h_loc_10761 : siegel_uniformization_1 ScaledLaurentMonomialData := modular_transform_fiber (ZMod.card m) (Nat.mul_div_le b m) h_measurable_40 h_loc_20016 h_arg_5151
    (indep_of_disjoint_supports h_loc_18780 h_loc_3632 hCD)
  have h_le_3797 : DependsOn E ((I ∪ h_loc_12287 : Finset prime_measure_index) : Set prime_measure_index) := depends_on_transform_union _ _ _ hI h_loc_20780
  have h_loc_4544 : DependsOn ScaledLaurentMonomialData ((weight_valuation_condition_2 ∪ JD : Finset prime_measure_index) : Set prime_measure_index) := depends_on_transform_union _ _ _ h_loc_18780 h_loc_3632
  let Z : characteristic_locus → (ℤ × ZMod m) × ZMod q' := fun ω => ((exists_uniform_adjoint_residual_bound L ω, E ω), B ω)
  have h_diff_52 : DependsOn Z ((I ∪ h_loc_12287 ∪ complex_sequence_estimate : Finset prime_measure_index) : Set prime_measure_index) := by
    intro x y h
    have h1 : L x = L y := hI fun i hi => h i (by
      simp only [Finset.coe_union, Set.mem_union] at hi ⊢; tauto)
    have h2 : E x = E y := h_le_3797 fun i hi => h i (by
      simp only [Finset.coe_union, Set.mem_union] at hi ⊢; tauto)
    have h3 : AB x = AB y := h_le_5704 fun i hi => h i (by
      simp only [Finset.coe_union, Set.mem_union] at hi ⊢; tauto)
    simp only [Z, exists_uniform_adjoint_residual_bound, B, h1, h2, h3]
  have h_loc_13288 : Disjoint (I ∪ h_loc_12287 ∪ complex_sequence_estimate) (weight_valuation_condition_2 ∪ JD) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_union] at h1 h2
    rcases h1 with (h1 | h1) | h1 <;> rcases h2 with h2 | h2
    · exact Finset.disjoint_left.1 h_loc_9808 h1 h2
    · exact Finset.disjoint_left.1 h_loc_20489 (by simp [h1]) h2
    · exact Finset.disjoint_left.1 h_loc_4519 (by simp [h2]) h1
    · exact Finset.disjoint_left.1 h_loc_20489 (by simp [h1]) h2
    · exact Finset.disjoint_left.1 exists_normalized_moment_derivative (by simp [h2]) h1
    · exact Finset.disjoint_left.1 h_loc_20489 (by simp [h1]) h2
  have h_loc_6694 : Indep ScaledLaurentMonomialData Z := indep_of_disjoint_supports h_loc_4544 h_diff_52 h_loc_13288.symm
  have h_loc_20222 := Indep.finite_polynomial_system_estimate h_loc_10761 h_loc_6694 fun z => Equiv.subLeft ((((z.2).val : ℕ) : ZMod m))
  have h_loc_2542 : siegel_uniformization_1 E₀ := h_loc_20222.1
  have h_loc_12773 : Indep E₀ Z := h_loc_20222.2
  have h_loc_21931 : Indep E₀ (exi_114 (exists_uniform_adjoint_residual_bound L) E) :=
    Indep.mono h_loc_12773 (random_variable_relation_refl E₀) fun ω ω' h => congrArg Prod.fst h
  have h_loc_24703 : Indep E E₀ :=
    (Indep.mono h_loc_12773 (random_variable_relation_refl E₀) fun ω ω' h => congrArg (fun z => z.1.2) h).symm
  refine ⟨E, E₀, uniform_pair_iff.2 ⟨h_loc_22855, h_loc_2542, h_loc_24703⟩, h_loc_21931, ?_⟩
  have hLE : ∀ ω, (L ω).val < m * (q / m) → E ω = ((L ω).val : ZMod m) := by
    intro ω h
    simp only [E, modular_transform_of_lt h, h_loc_4708, ZMod.natCast_mod]
  have h_lt_1266 : ∀ ω, (C ω).val < m * (b / m) → ScaledLaurentMonomialData ω = ((C ω).val : ZMod m) := by
    intro ω h
    simp only [ScaledLaurentMonomialData, modular_transform_of_lt h, h_loc_4708, ZMod.natCast_mod]
  have hY : ∀ ω, (C ω).val ≤ (B ω).val → exists_uniform_adjoint_residual_bound Y ω = (((B ω).val - (C ω).val : ℕ) : ℤ) := by
    intro ω h
    have e : Y ω = (((B ω).val - (C ω).val : ℕ) : ZMod q') := by
      simp only [Y]
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
    simp only [exists_uniform_adjoint_residual_bound]
    rw [e, ZMod.val_cast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _))]
  have h_ne_zero_1238 : siegel_uniformization_1 B := uniformization_right (E := A) (E' := B) h_loc_21760
  have h_mem_1226 : 0 < q := NeZero.pos q
  have h_lt_1018 : 0 < b := by omega
  have h_loc_12463 : 0 < q' := by omega
  have h_loc_15889 : thi_100 (fun ω => Q * q' ≤ (L ω).val) ≤ (m : ℝ) / b := by
    rw [uniform_tail_probability hL h_loc_17548]
    apply cast_div_le_of_mul_le h_mem_1226 h_lt_1018
    have h1 : q - Q * q' < Q := by
      rw [hq', ← Nat.mod_eq_sub_mul_div]
      exact Nat.mod_lt _ (by omega)
    calc (q - Q * q') * b ≤ Q * b := Nat.mul_le_mul_right _ h1.le
      _ ≤ Q * Q := Nat.mul_le_mul_left _ h_loc_24222
      _ ≤ q := h_loc_969
      _ ≤ m * q := Nat.le_mul_of_pos_left q hm0
  have orbit_height : ∀ n, n - m * (n / m) ≤ m := fun n => by
    rw [← Nat.mod_eq_sub_mul_div]
    exact (Nat.mod_lt _ hm0).le
  have h_loc_15657 : thi_100 (fun ω => m * (q / m) ≤ (L ω).val) ≤ (m : ℝ) / q := by
    rw [uniform_tail_probability hL (Nat.mul_div_le q m)]
    exact cast_div_le_of_mul_le h_mem_1226 h_mem_1226 (Nat.mul_le_mul_right _ (orbit_height q))
  have h_le_34 : b ≤ q := by nlinarith
  have h_loc_7351 : (m : ℝ) / q ≤ (m : ℝ) / b :=
    cast_div_le_of_mul_le h_mem_1226 h_lt_1018 (Nat.mul_le_mul_left _ h_le_34)
  have h_loc_8518 : thi_100 (fun ω => m * (b / m) ≤ (C ω).val) ≤ (m : ℝ) / b := by
    rw [uniform_tail_probability h_loc_20016 (Nat.mul_div_le b m)]
    exact cast_div_le_of_mul_le h_lt_1018 h_lt_1018 (Nat.mul_le_mul_right _ (orbit_height b))
  have h_loc_6937 : thi_100 (fun ω => (B ω).val < (C ω).val) ≤ (m : ℝ) / b := by
    refine (event_measure_mono_of_imp fun ω h => lt_trans h (ZMod.val_lt (C ω))).trans ?_
    rw [uniform_val_lt_measure h_ne_zero_1238 (le_trans h_loc_24222 h_loc_20828)]
    apply cast_div_le_of_mul_le h_loc_12463 h_lt_1018
    calc b * b = b ^ 2 := by ring
      _ ≤ q' := le_trans h_le_7176 h_loc_20828
      _ ≤ m * q' := Nat.le_mul_of_pos_left q' hm0
  have h_loc_16629 : thi_100 (fun ω => (C ω).val < 2 * k) ≤ 2 * (k : ℝ) / b := by
    by_cases h : 2 * k ≤ b
    · rw [uniform_val_lt_measure h_loc_20016 h]
      push_cast
      rfl
    · refine (event_weight_le_one _).trans ?_
      rw [le_div_iff₀ (by exact_mod_cast h_lt_1018)]
      have : (b : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : b ≤ 2 * k)
      linarith
  have h_loc_3895 : 0 ≤ (m : ℝ) / b := by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine (event_measure_mono_of_imp fun ω h => ?_).trans h_loc_15657
    by_contra hc
    push_neg at hc
    exact h (by rw [hLE ω hc]; simp [derivation_residue_set, exists_uniform_adjoint_residual_bound])
  · have h_le_2885 : ∀ ω, (C ω).val ≤ (B ω).val → (C ω).val < m * (b / m) → E₀ ω = derivation_residue_set m (exists_uniform_adjoint_residual_bound Y) ω := by
      intro ω h1 h2
      show (((B ω).val : ℕ) : ZMod m) - ScaledLaurentMonomialData ω = ((exists_uniform_adjoint_residual_bound Y ω : ℤ) : ZMod m)
      rw [h_lt_1266 ω h2, hY ω h1, Int.cast_natCast, Nat.cast_sub h1]
    refine (event_measure_mono_of_imp (B := fun ω => (B ω).val < (C ω).val ∨ m * (b / m) ≤ (C ω).val)
      fun ω h => ?_).trans ?_
    · by_contra hc
      push_neg at hc
      exact h (h_le_2885 ω hc.1 hc.2)
    · have h := measure_or_le_add (fun ω => (B ω).val < (C ω).val) (fun ω => m * (b / m) ≤ (C ω).val)
      have e : 3 * (m : ℝ) / b = 3 * ((m : ℝ) / b) := by ring
      rw [e]
      linarith
  · intro v wed_100
    have h_lt_1028 : ∀ ω, (L ω).val < Q * q' → (L ω).val < m * (q / m) → (C ω).val < m * (b / m) →
        (C ω).val ≤ (B ω).val → 2 * k ≤ (C ω).val →
        E ω - ((Q + v : ℕ) : ZMod m) * E₀ ω = derivation_residue_set m (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω' => -(v : ℤ) * exists_uniform_adjoint_residual_bound Y ω')) ω := by
      intro ω h1 h2 h3 h4 h5
      have hl := h_lt_1306 ω h1
      have h_lt_539 : (B ω).val < q' := ZMod.val_lt _
      have h_loc_1740 : v * ((B ω).val - (C ω).val) ≤ (A ω).val + Q * (C ω).val := by
        have hs : (B ω).val - (C ω).val ≤ q' := by omega
        have ist_101 : v * ((B ω).val - (C ω).val) ≤ k * q' := Nat.mul_le_mul wed_100 hs
        have ite_101 : k * q' ≤ k * (2 * Q) := Nat.mul_le_mul_left k h_le_2801
        have ite_102 : k * (2 * Q) ≤ Q * (C ω).val := by nlinarith
        omega
      have hN : (A ω).val + Q * (C ω).val - v * ((B ω).val - (C ω).val) < q₀ :=
        lt_of_le_of_lt (Nat.sub_le _ _) (hlt (A ω) (C ω))
      have h_loc_20222 : valuation_of_directional_difference X (fun ω' => -(v : ℤ) * exists_uniform_adjoint_residual_bound Y ω') ω =
          (((A ω).val + Q * (C ω).val - v * ((B ω).val - (C ω).val) : ℕ) : ZMod q₀) := by
        show X ω + ((-(v : ℤ) * exists_uniform_adjoint_residual_bound Y ω : ℤ) : ZMod q₀) = _
        rw [hY ω h4, Nat.cast_sub h_loc_1740]
        simp only [X]
        push_cast
        ring
      have hR : derivation_residue_set m (exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X fun ω' => -(v : ℤ) * exists_uniform_adjoint_residual_bound Y ω')) ω =
          (((A ω).val + Q * (C ω).val - v * ((B ω).val - (C ω).val) : ℕ) : ZMod m) := by
        show ((((valuation_of_directional_difference X (fun ω' => -(v : ℤ) * exists_uniform_adjoint_residual_bound Y ω') ω).val : ℕ) : ℤ) : ZMod m) = _
        rw [h_loc_20222, ZMod.val_cast_of_lt hN, Int.cast_natCast]
      rw [hR, hLE ω h2]
      show ((L ω).val : ZMod m) - ((Q + v : ℕ) : ZMod m) * ((((B ω).val : ℕ) : ZMod m) - ScaledLaurentMonomialData ω) = _
      rw [h_lt_1266 ω h3, hl, Nat.cast_sub h_loc_1740, Nat.cast_mul, Nat.cast_sub h4]
      push_cast
      ring
    refine (event_measure_mono_of_imp (B := fun ω => (((Q * q' ≤ (L ω).val ∨ m * (q / m) ≤ (L ω).val) ∨
        m * (b / m) ≤ (C ω).val) ∨ (B ω).val < (C ω).val) ∨ (C ω).val < 2 * k) fun ω h => ?_).trans ?_
    · by_contra hc
      push_neg at hc
      exact h (h_lt_1028 ω hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2 hc.1.2 hc.2)
    · have h1 := measure_or_le_add (fun ω => ((Q * q' ≤ (L ω).val ∨ m * (q / m) ≤ (L ω).val) ∨
        m * (b / m) ≤ (C ω).val) ∨ (B ω).val < (C ω).val) (fun ω => (C ω).val < 2 * k)
      have h2 := measure_or_le_add (fun ω => (Q * q' ≤ (L ω).val ∨ m * (q / m) ≤ (L ω).val) ∨
        m * (b / m) ≤ (C ω).val) (fun ω => (B ω).val < (C ω).val)
      have h3 := measure_or_le_add (fun ω => Q * q' ≤ (L ω).val ∨ m * (q / m) ≤ (L ω).val)
        (fun ω => m * (b / m) ≤ (C ω).val)
      have h4 := measure_or_le_add (fun ω => Q * q' ≤ (L ω).val) (fun ω => m * (q / m) ≤ (L ω).val)
      beta_reduce at h1 h2 h3 h4
      have e : (6 * (m : ℝ) + 2 * k) / b = 6 * ((m : ℝ) / b) + 2 * (k : ℝ) / b := by ring
      rw [e]
      linarith


end com_125
