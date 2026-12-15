module
public import P.BinaryMapMatrixReduction_M87487

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

variable {F : Type} [Field F]

private theorem projective_eq_of_det_eq_zero {x y : Fin 2 → F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : derivation_expansion_comparison x y = 0) : Projectivization.mk F x hx = Projectivization.mk F y hy := by
  unfold derivation_expansion_comparison at h
  rw [Projectivization.mk_eq_mk_iff']
  by_cases h0 : y 0 = 0
  · have h1 : y 1 ≠ 0 := fun h1 => hy (funext fun i => by fin_cases i <;> simp [h0, h1])
    refine ⟨x 1 / y 1, funext fun i => ?_⟩
    fin_cases i
    · have : x 0 = 0 := by
        rw [h0, mul_zero, sub_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_right h1
      simp [h0, this]
    · simp [h1]
  · refine ⟨x 0 / y 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h0]
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
      field_simp
      linear_combination h

private theorem rep_det_ne_zero_of_ne {P Q : Projectivization F (Fin 2 → F)} (hPQ : P ≠ Q) :
    derivation_expansion_comparison P.rep Q.rep ≠ 0 := fun h => hPQ <| by
  rw [← Projectivization.mk_rep P, ← Projectivization.mk_rep Q]
  exact projective_eq_of_det_eq_zero _ _ h

theorem dedekind_coordinate_condition_3 : dedekind_height_condition_31 := by
  intro h_le_4076 h_arg_9890 h_loc_5323 F _ _ δ f hf
  have hlt : (2 : ℕ∞) < {P : Projectivization F (Fin 2 → F) | f.projective_iterates_proportional P.rep}.encard :=
    lt_of_not_ge hf
  obtain ⟨t, polynomial_criterion_of_level_bounds, ht⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  obtain ⟨P, Q, R, hPQ, hPR, hQR, rfl⟩ := Set.encard_eq_three.mp ht
  have hP : f.projective_iterates_proportional P.rep := polynomial_criterion_of_level_bounds (by simp)
  have hQ : f.projective_iterates_proportional Q.rep := polynomial_criterion_of_level_bounds (by simp)
  have hR : f.projective_iterates_proportional R.rep := polynomial_criterion_of_level_bounds (by simp)
  obtain ⟨g₀, M₀, hg₀, h_arg_14475⟩ := h_arg_9890 F δ f P.rep Q.rep R.rep hP hQ hR
    (rep_det_ne_zero_of_ne hPQ) (rep_det_ne_zero_of_ne hPR) (rep_det_ne_zero_of_ne hQR)
  set V : Set ℝ := {s | s ≤ g₀.size ∧ ∃ (g : HomogeneousBinaryMap F δ) (M : GL (Fin 2) F), f.FilteredMatrixExpansion g M ∧ g.MatrixNormConvexity ∧ g.size = s}
  have hV : V.Finite := (h_le_4076 F δ g₀.size).subset fun s ⟨hs, g, _, _, _, hgs⟩ => ⟨hs, g, hgs⟩
  have eva_108 : V.Nonempty := ⟨g₀.size, le_rfl, g₀, M₀, hg₀, h_arg_14475, rfl⟩
  obtain ⟨s, ⟨hs, g, M, hg, hgf, rfl⟩, stable_subspace_of_commuting_span⟩ := Set.exists_min_image V id hV eva_108
  refine ⟨g, M, hg, hgf, fun g' N hN h_arg_6659 => ?_⟩
  by_cases hle : g'.size ≤ g₀.size
  · exact stable_subspace_of_commuting_span _ ⟨hle, g', N * M, h_loc_5323 F δ f g g' M N hg hN, h_arg_6659, rfl⟩
  · exact hs.trans (le_of_not_ge hle)

end w_arith.uniform_boundedness_of_preperiodic_points
