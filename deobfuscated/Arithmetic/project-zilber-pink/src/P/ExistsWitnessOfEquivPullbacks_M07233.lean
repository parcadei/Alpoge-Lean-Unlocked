import Mathlib
import P.ExistsFixedTripotentOfIdempotent_M34023
import P.FiniteFieldExtensionBound_M68264
import P.DifferentialMemClosureOfUniformizer_M04783
import P.ExistsBoundedStabilizerLift_M83854
import P.DetDenNeZero_M11879
import P.AdjoinRangeComparison_M27335
import P.AdjugateEntryMem_M67513
import P.IsAlgebraicOfSubalgebraInclusion_M10378
import P.NormKroneckerEqMul_M97476

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_2.C

open EllipticFunctionArithmetic AnalyticFieldExtensions_1 ContinuousDifferentiability_1 MvPolynomial
open differentiable_map_condition_3 (total_degree_aeval_le_sq)

noncomputable section

def intermediate_field_dependence_condition : Prop :=
  ∀ (K : IntermediateField ℚ ℂ), Countable K → ∀ (ι : Type) (δ : ℕ) (ξ : ι → ℂ), 1 ≤ δ →
    (∀ S : Finset ι, AlgebraicIndependent K (fun i : S => ξ i) ∨ CanonicalAnticommutationRelations K δ ξ S) → ∀ i a : ι,
      Transcendental K (ξ i) → ∀ N : ℕ, complex_polynomial_relation N (ξ i) (ξ a) → N ≤ δ

def intermediate_field_polynomial_condition : Prop :=
  ∀ (n δ : ℕ) (K k : IntermediateField ℚ ℂ) (x : Fin n → ℂ)
    (J T1 I : Finset (Fin n)), K ≤ k → AlgebraicCoordinateData k x J T1 I → 2 ≤ δ →
    ∃ (h_le_8259 : ℕ) (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin n → ℂ)
      (w : Option (Fin n) → ℂ) (a : Fin n → Option (Fin n)) (ξ : Fin n → ℂ),
      h_le_8259 ≤ δ ^ ex n ∧ (∀ z, z ∈ C ↔ D z = 0) ∧ IsAlgClosed C ∧ (∀ c : K, (c : ℂ) ∈ C) ∧
      coordinate_specialization_condition_3 K h_le_8259 δ ξ x ∧ ξ = coordinate_combination Q R ∧ (∀ i, i ∉ J → D (t i) ≠ 0) ∧ (∀ i, Q i ^ 3 ≠ R i ^ 2) ∧
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) ∧
      (∀ i, i ∈ J → ξ i ∈ C) ∧
      ∀ i, i ∉ J → (∀ b, a i = some b → b ∈ T1 \ I) ∧ t i ∈ IntermediateField.adjoin C {w (a i)}

theorem exists_witness_of_equiv_pullbacks (rat : theta_valuation_condition) (log : polynomial_relation_condition_18) (phi : even_theta_relations_compatibility) : intermediate_field_dependence_condition :=
  fun K hK _ _ _ h1 c i a tr N h => @AnalyticFieldExtensions_2.R.coordinate_relation_of_dependence rat log phi K hK _ _ _ h1 c i a tr N h

theorem polynomial_degree_condition_mono {K : IntermediateField ℚ ℂ} {n : ℕ} {d d' e : ℕ} {ξ x : Fin n → ℂ} (h : coordinate_specialization_condition_3 K d e ξ x)
    (hd : d ≤ d') : coordinate_specialization_condition_3 K d' e ξ x := by
  refine ⟨h.1, h.2.1, fun S => (h.2.2 S).imp id fun ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2.trans hd, h3, h4⟩⟩

theorem transcendental_of_non_algebraic_coordinate {n : ℕ} {K k : IntermediateField ℚ ℂ} (h_le_2489 : K ≤ k) {x ξ : Fin n → ℂ} {d e : ℕ}
    (h : coordinate_specialization_condition_3 K d e ξ x) {i : Fin n} (hi : ¬ IsAlgebraic k (x i)) : Transcendental K (ξ i) := by
  rintro ⟨p, hp0, hp⟩
  apply hi
  have h1 : aeval ξ (Polynomial.aeval (X i : MvPolynomial (Fin n) K) p) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, aeval_X]
    exact hp
  have h2 := h.1 _ h1
  rw [← Polynomial.aeval_algHom_apply, aeval_X] at h2
  let φ : K →+* k := IntermediateField.inclusion h_le_2489
  exact is_algebraic_of_subalgebra_inclusion φ (fun _ => rfl) ⟨p, hp0, h2⟩

theorem exists_bivariate_relation_of_rank_le_one {C : IntermediateField ℚ ℂ} {u v : ℂ} (h : exi_111 C {u, v} ≤ 1) :
    ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ aeval ![u, v] H = 0 := by
  by_cases huv : u = v
  · refine ⟨X 0 - X 1, ?_, by simp [huv]⟩
    intro h0
    have h2 := congrArg (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then (1 : C) else 0)) h0
    simp at h2
  · by_contra hno
    push Not at hno
    have hind : AlgebraicIndependent C ![u, v] := by
      rw [algebraicIndependent_iff]
      intro H hH
      by_contra h0
      exact hno H h0 hH
    have h1 : (AlgebraicIndependent.matroid C ℂ).Indep {u, v} := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      have := hind.to_subtype_range
      have e : Set.range ![u, v] = {u, v} := by
        ext z
        simp [Matrix.range_cons, Set.mem_insert_iff, eq_comm]
        exact or_comm
      rw [e] at this
      exact this
    have h2 := h1.eRk_eq_encard
    rw [Set.encard_pair huv] at h2
    have h3 : exi_111 C {u, v} = 2 := h2
    rw [h3] at h
    exact absurd h (by decide)

theorem minor_rank_antitone {L1 L2 : Type} [Field L1] [Field L2] [Algebra L1 ℂ] [Algebra L2 ℂ] (φ : L1 →+* L2)
    (hφ : ∀ c, algebraMap L2 ℂ (φ c) = algebraMap L1 ℂ c) (A : Set ℂ) : exi_111 L2 A ≤ exi_111 L1 A := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid L2 ℂ).exists_isBasis' A
  show (AlgebraicIndependent.matroid L2 ℂ).eRk A ≤ (AlgebraicIndependent.matroid L1 ℂ).eRk A
  rw [← hB.encard_eq_eRk]
  have h1 := hB.indep
  rw [AlgebraicIndependent.matroid_indep_iff] at h1
  have hind : (AlgebraicIndependent.matroid L1 ℂ).Indep B := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    unfold AlgebraicIndepOn at h1 ⊢
    rw [algebraicIndependent_iff] at h1 ⊢
    intro p hp
    have e : (algebraMap L2 ℂ).comp φ = algebraMap L1 ℂ := RingHom.ext hφ
    have h2 := h1 (MvPolynomial.map φ p) (by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, e, ← MvPolynomial.aeval_def]
      exact hp)
    exact MvPolynomial.map_injective φ φ.injective (by rw [h2, map_zero])
  exact hind.encard_le_eRk_of_subset hB.subset

theorem disjoint_coordinate_field_criterion {n : ℕ} {K C : IntermediateField ℚ ℂ} (hKC : ∀ c : K, (c : ℂ) ∈ C) {J T1 I S : Finset (Fin n)}
    (h_le_1328 : I ⊆ T1) (h_loc_4021 : Disjoint S J) {t ξ : Fin n → ℂ} {w : Option (Fin n) → ℂ} {a : Fin n → Option (Fin n)}
    (hJC : ∀ i, i ∈ J → ξ i ∈ C)
    (global_bound_of_local_estimates : ∀ i, i ∉ J → (∀ b, a i = some b → b ∈ T1 \ I) ∧ t i ∈ IntermediateField.adjoin C {w (a i)})
    (h : (S.card : ℕ∞) + 1 ≤ exi_111 C (Set.range fun i : S => t i) + exi_111 C (Set.range fun i : S => ξ i)) :
    S.card + total_degree_aeval_le_sq K (fun i : J => ξ i) + I.card ≤ T1.card + total_degree_aeval_le_sq K ξ := by
  classical
  let CompatibleLieCongruences : Finset (Option (Fin n)) := insert none ((T1 \ I).image some)
  have mem_base_of_mem_dvr_localizations : exi_111 C (Set.range fun i : S => t i) ≤ (((T1 \ I).card + 1 : ℕ) : ℕ∞) := by
    have hsub : ∀ z ∈ Set.range (fun i : S => t i),
        IsAlgebraic (IntermediateField.adjoin C (w '' (CompatibleLieCongruences : Set (Option (Fin n))))) z := by
      rintro _ ⟨i, rfl⟩
      have hi : (i : Fin n) ∉ J := fun h => Finset.disjoint_left.mp h_loc_4021 i.2 h
      obtain ⟨ha, hti⟩ := global_bound_of_local_estimates i hi
      have hw : w (a i) ∈ w '' (CompatibleLieCongruences : Set (Option (Fin n))) := by
        refine ⟨a i, ?_, rfl⟩
        cases hai : a i with
        | none => simp [CompatibleLieCongruences]
        | some b => simpa [CompatibleLieCongruences] using ha b hai
      have hmem : t i ∈ IntermediateField.adjoin C (w '' (CompatibleLieCongruences : Set (Option (Fin n)))) :=
        IntermediateField.adjoin.mono C _ _ (Set.singleton_subset_iff.mpr hw) hti
      exact isAlgebraic_algebraMap (R := IntermediateField.adjoin C (w '' (CompatibleLieCongruences : Set (Option (Fin n)))))
        (A := ℂ) ⟨t i, hmem⟩
    have h1 := AnalyticFieldExtensions_1.S.IntermediateFieldPolynomial.intermediate_field_integer_property_2 C ℂ _ _ hsub
    calc exi_111 C (Set.range fun i : S => t i)
        ≤ exi_111 C ((Set.range fun i : S => t i) ∪ w '' (CompatibleLieCongruences : Set (Option (Fin n)))) :=
          (AlgebraicIndependent.matroid C ℂ).eRk_mono Set.subset_union_left
      _ = exi_111 C (w '' (CompatibleLieCongruences : Set (Option (Fin n)))) := h1
      _ ≤ (w '' (CompatibleLieCongruences : Set (Option (Fin n)))).encard := (AlgebraicIndependent.matroid C ℂ).eRk_le_encard _
      _ ≤ (CompatibleLieCongruences : Set (Option (Fin n))).encard := Set.encard_image_le _ _
      _ = (CompatibleLieCongruences.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ (((T1 \ I).card + 1 : ℕ) : ℕ∞) := by
        have h2 : CompatibleLieCongruences.card ≤ (T1 \ I).card + 1 := by
          refine (Finset.card_insert_le _ _).trans ?_
          rw [Finset.card_image_of_injective _ (Option.some_injective _)]
        exact_mod_cast h2
  set A : Set ℂ := Set.range ξ with h_arg_14139
  set B : Set ℂ := Set.range fun i : J => ξ i with h_arg_4920
  have hBA : A ∪ B = A := Set.union_eq_left.mpr (by rintro _ ⟨j, rfl⟩; exact ⟨j, rfl⟩)
  have hc := AnalyticFieldExtensions_1.S.IntermediateFieldPolynomial.intermediate_field_bound_holds_1 K ℂ A B
  rw [hBA] at hc
  have hsub : ∀ z ∈ IntermediateField.adjoin K B, z ∈ C := by
    intro z hz
    have h1 : (IntermediateField.adjoin K B).toSubfield ≤ C.toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      apply Subfield.closure_le.mpr
      rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩)
      · exact hKC c
      · exact hJC j j.2
    exact h1 hz
  let φ : IntermediateField.adjoin K B →+* C :=
    { toFun := fun c => ⟨c, hsub c c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h2 : exi_111 C A ≤ exi_111 (IntermediateField.adjoin K B) A := minor_rank_antitone φ (fun _ => rfl) A
  have h3 : exi_111 C (Set.range fun i : S => ξ i) ≤ exi_111 C A :=
    (AlgebraicIndependent.matroid C ℂ).eRk_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩)
  have hξ : ((total_degree_aeval_le_sq K ξ : ℕ) : ℕ∞) = exi_111 K A := differentiable_map_condition_3.finite_place_chordal_distance_properties.adjoin_range_comparison ξ
  have h_loc_18796 : ((total_degree_aeval_le_sq K (fun i : J => ξ i) : ℕ) : ℕ∞) = exi_111 K B := differentiable_map_condition_3.finite_place_chordal_distance_properties.adjoin_range_comparison _
  have key : ((S.card + 1 + total_degree_aeval_le_sq K (fun i : J => ξ i) : ℕ) : ℕ∞) ≤
      (((T1 \ I).card + 1 + total_degree_aeval_le_sq K ξ : ℕ) : ℕ∞) := by
    have e1 : ((S.card + 1 + total_degree_aeval_le_sq K (fun i : J => ξ i) : ℕ) : ℕ∞) = (S.card : ℕ∞) + 1 + exi_111 K B := by
      push_cast
      rw [h_loc_18796]
    have e2 : (((T1 \ I).card + 1 + total_degree_aeval_le_sq K ξ : ℕ) : ℕ∞) = (((T1 \ I).card + 1 : ℕ) : ℕ∞) + exi_111 K A := by
      push_cast
      rw [hξ]
    rw [e1, e2]
    calc (S.card : ℕ∞) + 1 + exi_111 K B
        ≤ exi_111 C (Set.range fun i : S => t i) + exi_111 C (Set.range fun i : S => ξ i) + exi_111 K B := add_le_add h le_rfl
      _ ≤ (((T1 \ I).card + 1 : ℕ) : ℕ∞) + exi_111 (IntermediateField.adjoin K B) A + exi_111 K B :=
          add_le_add (add_le_add mem_base_of_mem_dvr_localizations (h3.trans h2)) le_rfl
      _ = (((T1 \ I).card + 1 : ℕ) : ℕ∞) + exi_111 K A := by
          rw [hc]
          ring
  have commutator_of_weight_vector : S.card + 1 + total_degree_aeval_le_sq K (fun i : J => ξ i) ≤ (T1 \ I).card + 1 + total_degree_aeval_le_sq K ξ := by exact_mod_cast key
  have module_condition_of_valuation_and_aut : (T1 \ I).card = T1.card - I.card := Finset.card_sdiff_of_subset h_le_1328
  have hle : I.card ≤ T1.card := Finset.card_le_card h_le_1328
  omega

theorem analytic_subfield_of_theta_valuation (hL : intermediate_field_dependence_condition) (hW : intermediate_field_polynomial_condition) (log_height_rat_cast_le_1 : theta_valuation_condition) : tripotent_analytic_subfield_condition := by
  intro n δ K k x J T1 I h_le_2489 pos hδ
  classical
  have hKc : Countable K := by
    have := pos.lie_102
    exact Function.Injective.countable (f := fun c : K => (⟨c, h_le_2489 c.2⟩ : k))
      (fun a b h => Subtype.ext (congrArg (fun z : k => (z : ℂ)) h))
  obtain ⟨h_le_8259, C, D, t, P, Q, R, w, a, ξ, h_arg_7766, hCD, h_arg_10547, hKC, h_arg_6881, hξ, h_loc_9617, hQR, h_arg_9639, hJC, global_bound_of_local_estimates⟩ :=
    hW n δ K k x J T1 I h_le_2489 pos hδ
  have h_loc_23320 : coordinate_specialization_condition_3 K (δ ^ ex n) δ ξ x := polynomial_degree_condition_mono h_arg_6881 h_arg_7766
  refine ⟨ξ, h_loc_23320, ?_, ?_⟩
  · intro i a' N hi h
    have hi' : ¬ IsAlgebraic k (x i) := fun h' => hi ((pos.mem i).mpr h')
    exact hL K hKc (Fin n) (δ ^ ex n) ξ (Nat.one_le_pow _ _ (by omega)) h_loc_23320.2.2 i a'
      (transcendental_of_non_algebraic_coordinate h_le_2489 h_loc_23320 hi') N h
  · intro S h_loc_4021 h_loc_23147
    by_cases hS : S = ∅
    · subst hS
      have h1 : total_degree_aeval_le_sq K (fun i : J => ξ i) ≤ total_degree_aeval_le_sq K ξ :=
        analytic_valuation_criterion.FieldPolynomialRelations.degree_le_of_adjoin _ _ fun j => isAlgebraic_algebraMap (R := IntermediateField.adjoin K (Set.range ξ))
          (A := ℂ) ⟨ξ j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
      have h2 : I.card ≤ T1.card := Finset.card_le_card pos.sub
      simp only [Finset.card_empty]
      omega
    · have eva_108 : Nonempty S := by
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        exact ⟨⟨i, hi⟩⟩
      have h_mem_733 : ∀ i ∈ S, i ∉ J := fun i hi h_loc_702 => Finset.disjoint_left.mp h_loc_4021 hi h_loc_702
      have hconst : ∀ f : ℂ, D f = 0 → ∃ c : C, algebraMap C ℂ c = f := fun f hf =>
        ⟨⟨f, (hCD f).mpr hf⟩, rfl⟩
      have hA := AnalyticFieldExtensions_1.local_derivation_condition.finite_field_extension_bound C ℂ D hconst S (fun i : S => t i) (fun i => P i) (fun i => Q i) (fun i => R i)
        (fun i => h_loc_9617 i (h_mem_733 i i.2)) (fun i => hQR i) (fun i => h_arg_9639 i)
      rcases hA with hrk | ⟨i, k', hik, height_pair_one, hx2⟩
      · apply disjoint_coordinate_field_criterion hKC pos.sub h_loc_4021 hJC global_bound_of_local_estimates
        have e : (coordinate_combination (fun i : S => Q i) (fun i : S => R i)) = fun i : S => ξ i := by
          funext i
          rw [hξ]
          rfl
        rw [e] at hrk
        simpa using hrk
      · exfalso
        obtain ⟨H, h_ne_zero_173, hH⟩ := exists_bivariate_relation_of_rank_le_one height_pair_one
        obtain ⟨G, hne_106, hG⟩ := exists_bivariate_relation_of_rank_le_one hx2
        have hR := log_height_rat_cast_le_1 C D ![t i, t k'] ![P i, P k'] ![Q i, Q k'] ![R i, R k'] H G
          (fun j => by
            fin_cases j
            · exact ⟨h_loc_9617 i (h_mem_733 i i.2), hQR i, (h_arg_9639 i).1, (h_arg_9639 i).2.1, (h_arg_9639 i).2.2⟩
            · exact ⟨h_loc_9617 k' (h_mem_733 k' k'.2), hQR k', (h_arg_9639 k').1, (h_arg_9639 k').2.1, (h_arg_9639 k').2.2⟩)
          h_ne_zero_173 hne_106 (by simpa using hH) (by
            have e : coordinate_combination ![Q i, Q k'] ![R i, R k'] = ![coordinate_combination Q R i, coordinate_combination Q R k'] := by
              funext j
              fin_cases j <;> rfl
            rw [e]
            exact hG)
        obtain ⟨N, -, hN⟩ := hR
        have e0 : coordinate_combination ![Q i, Q k'] ![R i, R k'] 0 = ξ i := by rw [hξ]; rfl
        have e1 : coordinate_combination ![Q i, Q k'] ![R i, R k'] 1 = ξ k' := by rw [hξ]; rfl
        rw [e0, e1] at hN
        exact h_loc_23147 i i.2 k' k'.2 (fun h => hik (Subtype.ext h)) N hN

theorem analytic_subfield_of_even_theta (hW : bounded_derivation_specialization → polynomial_relation_condition_18 → intermediate_field_polynomial_condition) : bounded_derivation_specialization → theta_valuation_condition → polynomial_relation_condition_18 → even_theta_relations_compatibility → tripotent_analytic_subfield_condition :=
  fun d r l p => analytic_subfield_of_theta_valuation (exists_witness_of_equiv_pullbacks r l p) (hW d l) r

end

end AnalyticFieldExtensions_2.C
