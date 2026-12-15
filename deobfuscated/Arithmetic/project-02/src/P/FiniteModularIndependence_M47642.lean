import P.AdmissibleSubobjectAction_M14858
import P.LieWordBoundOfInjectiveSumElim_M54676

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

theorem finite_modular_independence : modular_linear_map_condition := by
  intro hS hA hB hK hP hC h_loc_24376 L _ S G e ζ lam D β hβ h1 h2
  obtain ⟨-, hcu, -, h_le_8549, h_arg_5286, -, -⟩ := hS L S
  obtain ⟨-, -, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, -⟩ := hK L S G e ζ lam D
  obtain ⟨-, p2, -, transpose_mul_form_eq_form_mul⟩ := hP L S G e ζ lam D
  have hf : ∀ β ∈ S.level_seven_fiber_relations, S.nonproportional_of_distinct_unit_residues (S.nonproportional_of_distinct_unit_residues β) = β ∧ S.nonproportional_of_distinct_unit_residues β ∈ S.level_seven_fiber_relations ∧ S.nonproportional_of_distinct_unit_residues β ≠ β := fun β hβ =>
    have hn := (mem_filter.1 hβ).1
    have h := (h_arg_5286 D.submodule_valuation_law β hn).2 hβ
    ⟨(h_le_8549 β hn h.1).2.2.1, h.2, (h_le_8549 β hn h.1).2.1⟩
  have hπ := (h_loc_24376 L S G e ζ lam D β hβ).2.1 h2
  obtain ⟨i, P⟩ := β
  obtain ⟨hn, hd⟩ := mem_filter.1 hβ
  obtain ⟨φ, hφ⟩ := scaled_product_le_scaled_sq 1 i (by rw [← (shifted_commutator_sandwich_eq_zero 1 ⟨i, P⟩).1, pow_one, hπ])
  have hact : ∀ Q, G.π ⟨i, Q⟩ = ⟨i, arithmeticAction_1 φ Q⟩ := hφ.2.2
  have inj : ∀ {A B : Place_1 L (S.K i)}, (⟨i, A⟩ : S.monodromy_comparison_condition) = ⟨i, B⟩ → A = B := fun h => by simpa using h
  have hr := (hC L S G e ζ lam D _ hβ).1 1 φ 1 hπ hφ h2
  rw [((hA L _ (S.X _)).1 _).2, mul_one, one_mul] at hr
  have hp := (connected_invariant_open_comparison 1 i φ hφ).2.2 hd
  have ha := p2 i φ hφ hd
  have product_index_transfer : ∀ Q, S.component_divisor i Q = 1 → (⟨i, Q⟩ : S.monodromy_comparison_condition) ∈ S.level_seven_fiber_relations := fun Q h =>
    mem_filter.2 ⟨by_contra fun h' => by simp [hcu, h'] at h, hd⟩
  have hmf : ∀ γ ∈ G.exists_full_root_presentation, S.nonproportional_of_distinct_unit_residues γ ∈ G.exists_full_root_presentation := fun γ h => by
    obtain ⟨a, b, c⟩ := mem_filter.1 h
    refine mem_filter.2 ⟨(hf γ a).2.1, fun h => b ?_, fun h => c ?_⟩ <;>
      rw [← (hf _ ((mul_106 γ).2.2 a)).1, ad_mul_vec_eq_inclusion_mul_ad_mul_projection γ a, h, (hf γ a).1]
  have homogeneous_span_bound_of_nullstellensatz : ∀ s ⊆ G.exists_full_root_presentation, (∀ γ ∈ s, S.nonproportional_of_distinct_unit_residues γ ∉ s) → (s.card : ℝ) ≤ 4 * G.A e ζ := fun s hs h => by
    have h3 : (s.image S.nonproportional_of_distinct_unit_residues).card = s.card := card_image_of_injOn fun x hx y hy hxy => by
      rw [← (hf x (mem_filter.1 (hs hx)).1).1, hxy, (hf y (mem_filter.1 (hs hy)).1).1]
    have h4 : Disjoint s (s.image S.nonproportional_of_distinct_unit_residues) := disjoint_right.2 fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      exact h y hy
    have h5 := card_le_card (union_subset hs (image_subset_iff.2 fun x hx => hmf x (hs hx)))
    rw [card_union_of_disjoint h4, h3] at h5
    have abv_100 : (s.card : ℝ) + s.card ≤ G.exists_full_root_presentation.card := by exact_mod_cast h5
    linarith
  have bracket_ne_zero : ∀ Q, eve_101 φ Q ≠ 1 → G.π ⟨i, Q⟩ ≠ ⟨i, Q⟩ := fun Q h h' =>
    h (Function.minimalPeriod_eq_one_iff_isFixedPt.2 (inj ((hact Q).symm.trans h')))
  rcases hB L _ _ _ φ e ζ _ _ hp (fun h => h1 (by rwa [h] at hφ)) P _ (by rw [hcu, if_pos hn])
    (inj ((hact P).symm.trans hπ)) hr with h | ⟨g1, d1, h⟩ | ⟨h, Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ | ⟨h, hsq, Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩
  · exact .inl (by unfold exists_monic_annihilator_of_commute; linarith)
  · exact .inr (.inl ⟨g1, by change S.d i = 1; omega, by unfold exists_monic_annihilator_of_commute; linarith⟩)
  · have three : ∀ γ ∈ S.level_seven_fiber_relations, G.π (G.π (G.π γ)) = γ → G.π γ ≠ γ →
        γ ∈ G.exists_full_root_presentation ∧ S.nonproportional_of_distinct_unit_residues γ ≠ γ ∧ S.nonproportional_of_distinct_unit_residues γ ≠ G.π γ ∧ S.nonproportional_of_distinct_unit_residues γ ≠ G.π (G.π γ) := fun γ a b c => by
      have h3 : ∀ γ ∈ S.level_seven_fiber_relations, G.π (G.π (G.π γ)) = γ → G.π γ ≠ γ → G.π γ ≠ S.nonproportional_of_distinct_unit_residues γ := fun γ a b c h => by
        have : G.π (G.π γ) = γ := by rw [h, ← ad_mul_vec_eq_inclusion_mul_ad_mul_projection γ a, h, (hf γ a).1]
        exact c (by rwa [this] at b)
      refine ⟨mem_filter.2 ⟨a, c, h3 γ a b c⟩, (hf γ a).2.2, (h3 γ a b c).symm, fun h => ?_⟩
      refine h3 _ ((mul_106 _).2.2 ((mul_106 γ).2.2 a)) (by rw [b]) (fun h' => c (G.π.injective (G.π.injective h'))) ?_
      rw [b, ← h, (hf γ a).1]
    have a := product_index_transfer Q bracket_quadratic_form_le
    have c := bracket_ne_zero Q (by omega)
    have b : G.π (G.π (G.π ⟨i, Q⟩)) = ⟨i, Q⟩ := by
      have := Function.isPeriodicPt_minimalPeriod (arithmeticAction_1 φ) Q
      rw [show Function.minimalPeriod (arithmeticAction_1 φ) Q = 3 from definable_formula_exists_arrays] at this
      rw [hact, hact, hact]
      exact congrArg _ this
    generalize (⟨i, Q⟩ : S.monodromy_comparison_condition) = γ at a b c
    have a1 := (mul_106 γ).2.2 a
    have c1 : G.π (G.π γ) ≠ G.π γ := fun h => c (G.π.injective h)
    have c2 : G.π (G.π (G.π γ)) ≠ G.π (G.π γ) := fun h => c1 (G.π.injective h)
    obtain ⟨m0, t0⟩ := three γ a b c
    obtain ⟨m1, t1⟩ := three _ a1 (by rw [b]) c1
    obtain ⟨dot_product_singleton_words, t2⟩ := three _ ((mul_106 _).2.2 a1) (by rw [b]) c2
    rw [b] at t1 t2 c2
    have := homogeneous_span_bound_of_nullstellensatz {γ, G.π γ, G.π (G.π γ)} (by simp [insert_subset_iff, m0, m1, dot_product_singleton_words]) (by simp [t0, t1, t2])
    rw [card_eq_three.2 ⟨_, _, _, c.symm, c2, c1.symm, rfl⟩] at this
    exact .inl (by unfold exists_monic_annihilator_of_commute; push_cast at this h ⊢; linarith)
  · have a := product_index_transfer Q bracket_quadratic_form_le
    have c := bracket_ne_zero Q (by omega)
    have hat := (connected_invariant_open_comparison 1 i φ hφ).2.1 2
    rw [hsq] at hat
    by_cases hfl : G.π ⟨i, Q⟩ = S.nonproportional_of_distinct_unit_residues ⟨i, Q⟩
    · refine .inr (.inr ⟨h, ⟨i, Q⟩, a, rfl, by rw [← hfl, hact], ?_⟩)
      have := (hC L S G e ζ lam D _ a).2 1 hfl hat
      rw [((hA L _ (S.X _)).1 _).2] at this
      rw [exists_monic_annihilator_of_commute, one_le_div (by exact_mod_cast D.pos)]
      exact_mod_cast Nat.le_of_dvd (Nat.add_pos_left (D.len _ (mem_filter.1 a).1).1 _)
        (D.prim.dvd_of_pow_eq_one _ this.symm)
    · have b : G.π (G.π ⟨i, Q⟩) = ⟨i, Q⟩ := by
        have := hat.2.2 Q
        rwa [((hA L _ (S.X _)).1 _).1] at this
      generalize (⟨i, Q⟩ : S.monodromy_comparison_condition) = γ at a b c hfl
      have a1 := (mul_106 γ).2.2 a
      have t : S.nonproportional_of_distinct_unit_residues (G.π γ) ≠ γ := fun h => hfl (by rw [← (hf _ a1).1, h])
      have m0 : γ ∈ G.exists_full_root_presentation := mem_filter.2 ⟨a, c, hfl⟩
      have m1 : G.π γ ∈ G.exists_full_root_presentation := mem_filter.2 ⟨a1, by rw [b]; exact c.symm, by rw [b]; exact t.symm⟩
      have := homogeneous_span_bound_of_nullstellensatz {γ, G.π γ} (by simp [insert_subset_iff, m0, m1])
        (by simp [t, (hf γ a).2.2, (hf _ a1).2.2, Ne.symm hfl])
      rw [card_pair c.symm] at this
      exact .inl (by unfold exists_monic_annihilator_of_commute; push_cast at this h ⊢; linarith)

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
