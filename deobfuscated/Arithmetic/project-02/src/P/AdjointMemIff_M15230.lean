import P.FieldPointFunctor_M11548
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

namespace frame_at_infinity_condition

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

omit [Algebra L Ω] in
theorem atlas_invariant_under_adjoint {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) (β : S.monodromy_comparison_condition) : M.Pol_101 (S.adj_100 β) = M.Pol_101 β := by
  ext a
  simp only [AnalyticLocalSection.Pol_101, AnalyticLocalSection.Over, S.pointwise_refl_eq_1]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem mem_moved_set_iff_1 {S : FiniteFieldFamily L} (β : S.monodromy_comparison_condition) : β ∈ S.filtration_data_of_injective_cast ↔ S.adj_100 β ≠ β := by
  simp [FiniteFieldFamily.filtration_data_of_injective_cast]

theorem adjoint_mem_iff {S : FiniteFieldFamily L} {β : S.monodromy_comparison_condition} (h : β ∈ S.filtration_data_of_injective_cast) : S.adj_100 β ∈ S.filtration_data_of_injective_cast := by
  rw [mem_moved_set_iff_1] at h ⊢
  intro e
  rw [S.pointwise_refl_eq_1] at e
  exact h e.symm

omit [Algebra L Ω] in
theorem parameter_adjoint_relation [IsCurveFunctionField Ω F] (hC : Bou_101) {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} {β : S.monodromy_comparison_condition} {c : Ω}
    {q : F} (hp : M.par β ∈ M.Pol_101 β) (hp' : M.par (S.adj_100 β) ∈ M.Pol_101 β)
    (hc : M.par β * M.par (S.adj_100 β) = algebraMap Ω F c) (hc0 : c ≠ 0) (wed_100 : M.v β.1 (M.par β) = 1)
    (hv' : M.v (S.adj_100 β).1 (M.par (S.adj_100 β)) = 1) (h1 : q * M.par β ∈ M.Pol_101 β)
    (h2 : q * M.par (S.adj_100 β) ∈ M.Pol_101 β) : q ∈ M.Pol_101 β := by
  have hpq : M.par β * M.par (S.adj_100 β) ≠ 0 := by
    rw [hc]
    exact (map_ne_zero _).2 hc0
  have hpne : M.par β ≠ 0 := left_ne_zero_of_mul hpq
  have h_ne_zero_935 : M.par (S.adj_100 β) ≠ 0 := right_ne_zero_of_mul hpq
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · by_cases hq : q = 0
    · exact Or.inl hq
    have e := hC.intermediate_field_polynomial_condition_holds_6 Ω F x _ _ hpne h_ne_zero_935
    rw [hc, hC.field_algebra_condition Ω F x c hc0] at e
    have a1 := (hp.1 x hx).resolve_left hpne
    have a2 := (hp'.1 x hx).resolve_left h_ne_zero_935
    have e2 := hC.intermediate_field_polynomial_condition_holds_6 Ω F x q (M.par β) hq hpne
    have a3 := (h1.1 x hx).resolve_left (mul_ne_zero hq hpne)
    exact Or.inr (by omega)
  · have h := h1.2.1
    rwa [map_mul, wed_100, mul_one] at h
  · have h := h2.2.2
    rwa [map_mul, hv', mul_one] at h

theorem scaled_linear_combination_identity {K : Type} [Field K] {G G' A A' B B' p p' g l σ : K} (hG : G ≠ 0) (hp : p ≠ 0)
    (hp' : p' ≠ 0) (hg : g ≠ 0) (h1 : σ = G * (A * (p / g) + A' * (p' / -g)))
    (h2 : σ = G' * (B * (p' / -g) + B' * (p / g))) :
    (G' * (B * (p' / -g) * (l + g / (p * p')) + B' * (p / g) * l) -
        G * (A * (p / g) * l + A' * (p' / -g) * (l + g / (p * p')))) / G = (A' - G' / G * B) / p ∧
      (A' - G' / G * B) / p * p = A' - G' / G * B ∧ (A' - G' / G * B) / p * p' = A - G' / G * B' := by
  have e : G * (A * p - A' * p') = G' * (B' * p - B * p') := by
    have h := h1.symm.trans h2
    field_simp at h
    linear_combination h
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination (-(l * p)) * e
  · field_simp
  · field_simp
    linear_combination (-1 : K) * e

def monodromy_comparison_coefficient {ρ : ℕ} {S : FiniteFieldFamily L} (X : Frame Ω F) (M : AnalyticLocalSection Ω F S) (P : Finset S.monodromy_comparison_condition)
    (lam : S.monodromy_comparison_condition → Fin ρ → F) (G a a' : S.monodromy_comparison_condition → F) (j : Fin ρ) (β : S.monodromy_comparison_condition) : F :=
  G β * (a β * (indexed_univariate_polynomial M P β / M.gen X β) * lam β j +
    a' β * (indexed_univariate_polynomial M P (S.adj_100 β) / M.gen X (S.adj_100 β)) * lam (S.adj_100 β) j)

omit [Algebra L Ω] in
theorem valuation_le_coordinate_weight {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} {G : S.monodromy_comparison_condition → F} (hG : CompatibleLocalFactors M G) (β : S.monodromy_comparison_condition) :
    M.v β.1 (G β) ≤ coordinate_value_sup M G β.1 :=
  le_ciSup (f := fun P => M.v β.1 (G ⟨β.1, P⟩))
    ⟨M.v β.1 (G β), by rintro _ ⟨P', rfl⟩; exact (hG.size β.1 P' β.2).le⟩ β.2

end frame_at_infinity_condition

open frame_at_infinity_condition in
theorem intermediate_valuation_finiteness_holds : intermediate_valuation_finiteness := by
  intro k transcendence_basis_specialization_step L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w₀ io hP hA f lam hF n G hG σ a a' hσ
  have hpre := hP.model.pre
  have hC := k.has_100
  have h_loc_21030 := k.loc.coord L Ω F t hB E.X b S M hpre
  have h_loc_18737 := k.loc.finite_valuation_condition_8 L Ω F t hB E.X b S M hpre
  have h_le_3485 := k.loc.exists_finite_bihomogeneous_relations L Ω F t hB E.X b S M hpre
  have hSp := k.loc.split L Ω F t hB E.X b S M hpre
  have hgen : ∀ β, M.gen E.X β ≠ 0 := fun β h0 => by
    have h := (h_le_3485 β).2.1
    simp [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, h0] at h
  have h_loc_693 : CountingScaleBounds M G ∅ :=
    ⟨fun β _ h => by simp at h, fun i hi => by simp at hi, fun i _ => by have := hG.deg i; omega⟩
  have hxx : ∀ β, M.v β.1 (indexed_univariate_polynomial M P β) ≤ 1 := fun β => by
    unfold indexed_univariate_polynomial
    split_ifs
    · exact (hpre.par β).1.2.1
    · simp
  have hxo : ∀ β, M.v β.1 (indexed_univariate_polynomial M P (S.adj_100 β)) ≤ 1 := fun β => by
    unfold indexed_univariate_polynomial
    split_ifs
    · have h := (hpre.par (S.adj_100 β)).1.2.2
      rwa [S.pointwise_refl_eq_1] at h
    · simp
  have key : ∀ j, ∃ φ : F, ∀ β, (φ - monodromy_comparison_coefficient E.X M P lam G a a' j β) / G β ∈ M.Pol_101 β := by
    intro j
    refine transcendence_basis_specialization_step.monodromy_comparison_of_scale_bounds L Ω F t hB E.X b S M hpre G ∅ hG.exists_finite_bihomogeneous_relations h_loc_693 (monodromy_comparison_coefficient E.X M P lam G a a' j) ?_ ?_ ?_
    ·
      intro β
      obtain ⟨h_loc_15456, h_arg_2842, h_loc_8049⟩ := hσ β
      obtain ⟨h_loc_490, h_arg_7774, h_loc_3320⟩ := hσ (S.adj_100 β)
      rw [S.pointwise_refl_eq_1] at h_loc_3320
      rw [atlas_invariant_under_adjoint] at h_loc_490 h_arg_7774
      obtain ⟨R, hR⟩ := (hSp β).1
      have field_algebra_condition_4 : ∀ z, z ∈ M.Pol_101 β ↔ z ∈ R := fun z => by rw [← hR]; rfl
      have h_loc_18270 := hF.jump_1 β j
      unfold monodromy_comparison_coefficient
      rw [S.pointwise_refl_eq_1]
      by_cases hc : (β ∈ P ∨ S.adj_100 β ∈ P) ∧ j = io β
      · rw [ite_eq_left hc] at h_loc_18270
        have hn : β ∈ S.filtration_data_of_injective_cast := hc.1.elim (fun h => hP.sub h) fun h => by
          have h' := adjoint_mem_iff (hP.sub h)
          rwa [S.pointwise_refl_eq_1] at h'
        have hx : indexed_univariate_polynomial M P β = M.par β := ite_eq_left hc.1
        have hy : indexed_univariate_polynomial M P (S.adj_100 β) = M.par (S.adj_100 β) := ite_eq_left (by rw [S.pointwise_refl_eq_1]; exact hc.1.symm)
        obtain ⟨c, hc0, -, hpp⟩ := (hpre.par β).2.2 hn
        have hpq : M.par β * M.par (S.adj_100 β) ≠ 0 := by rw [hpp]; exact (map_ne_zero _).2 hc0
        rw [hx, hy, (h_loc_18737 β hn).1] at h_loc_8049 h_loc_3320
        obtain ⟨e1, e2, spe_100⟩ := scaled_linear_combination_identity (l := lam β j) (hG.exists_finite_bihomogeneous_relations.ne β) (left_ne_zero_of_mul hpq)
          (right_ne_zero_of_mul hpq) (hgen β) h_loc_8049 h_loc_3320
        rw [h_loc_18270, hx, hy, (h_loc_18737 β hn).1, e1]
        have hu : G (S.adj_100 β) / G β ∈ R := (field_algebra_condition_4 _).1 (hG.exists_finite_bihomogeneous_relations.adj_100 β)
        refine parameter_adjoint_relation hC (hpre.par β).1 (by rw [← atlas_invariant_under_adjoint]; exact (hpre.par (S.adj_100 β)).1) hpp hc0
          (h_loc_21030 β).2.2.1 (h_loc_21030 (S.adj_100 β)).2.2.1 ?_ ?_
        · rw [e2, field_algebra_condition_4]
          exact R.sub_mem ((field_algebra_condition_4 _).1 h_arg_2842) (R.mul_mem hu ((field_algebra_condition_4 _).1 h_loc_490))
        · rw [spe_100, field_algebra_condition_4]
          exact R.sub_mem ((field_algebra_condition_4 _).1 h_loc_15456) (R.mul_mem hu ((field_algebra_condition_4 _).1 h_arg_7774))
      · rw [ite_eq_right hc, add_zero] at h_loc_18270
        rw [h_loc_18270]
        have e : G (S.adj_100 β) * (a (S.adj_100 β) * (indexed_univariate_polynomial M P (S.adj_100 β) / M.gen E.X (S.adj_100 β)) * lam β j +
            a' (S.adj_100 β) * (indexed_univariate_polynomial M P β / M.gen E.X β) * lam β j) -
            G β * (a β * (indexed_univariate_polynomial M P β / M.gen E.X β) * lam β j +
              a' β * (indexed_univariate_polynomial M P (S.adj_100 β) / M.gen E.X (S.adj_100 β)) * lam β j) = 0 := by
          linear_combination lam β j * h_loc_8049 - lam β j * h_loc_3320
        rw [e, zero_div, field_algebra_condition_4]
        exact R.zero_mem
    ·
      have second : ∀ β, M.v β.1 (indexed_univariate_polynomial M P (S.adj_100 β) * ((lam (S.adj_100 β) j - f j) / M.gen E.X (S.adj_100 β))) ≤ 1 := by
        intro β
        by_cases hn : β ∈ S.filtration_data_of_injective_cast
        · have h_loc_18270 := hF.jump_1 β j
          rw [(h_loc_18737 β hn).1]
          by_cases hc : (β ∈ P ∨ S.adj_100 β ∈ P) ∧ j = io β
          · rw [ite_eq_left hc] at h_loc_18270
            have hy : indexed_univariate_polynomial M P (S.adj_100 β) = M.par (S.adj_100 β) := ite_eq_left (by rw [S.pointwise_refl_eq_1]; exact hc.1.symm)
            obtain ⟨c, hc0, -, hpp⟩ := (hpre.par β).2.2 hn
            have hpq : M.par β * M.par (S.adj_100 β) ≠ 0 := by rw [hpp]; exact (map_ne_zero _).2 hc0
            have hp := left_ne_zero_of_mul hpq
            have hp' := right_ne_zero_of_mul hpq
            have hg := hgen β
            have e : indexed_univariate_polynomial M P (S.adj_100 β) * ((lam (S.adj_100 β) j - f j) / -M.gen E.X β) =
                -(indexed_univariate_polynomial M P (S.adj_100 β) * ((lam β j - f j) / M.gen E.X β)) - (M.par β)⁻¹ := by
              rw [h_loc_18270, hy]
              field_simp
              ring
            rw [e]
            refine ((M.v _).map_sub _ _).trans (max_le ?_ ?_)
            · rw [Valuation.map_neg, map_mul]
              exact mul_le_one' (hxo β) (hF.mab_100 β j)
            · rw [map_inv₀, (h_loc_21030 β).2.2.1, inv_one]
          · rw [ite_eq_right hc, add_zero] at h_loc_18270
            rw [h_loc_18270, div_neg, mul_neg, Valuation.map_neg, map_mul]
            exact mul_le_one' (hxo β) (hF.mab_100 β j)
        · have ho : S.adj_100 β = β := by
            by_contra h
            exact hn ((mem_moved_set_iff_1 β).2 h)
          have h := hxo β
          rw [ho] at h ⊢
          rw [map_mul]
          exact mul_le_one' h (hF.mab_100 β j)
      have hb : ∀ β, M.v β.1 (monodromy_comparison_coefficient E.X M P lam G a a' j β - σ * f j) ≤ coordinate_value_sup M G β.1 := by
        intro β
        obtain ⟨h_loc_15456, h_arg_2842, h_loc_8049⟩ := hσ β
        have e : monodromy_comparison_coefficient E.X M P lam G a a' j β - σ * f j = G β * (a β * indexed_univariate_polynomial M P β *
            ((lam β j - f j) / M.gen E.X β) + a' β * (indexed_univariate_polynomial M P (S.adj_100 β) *
              ((lam (S.adj_100 β) j - f j) / M.gen E.X (S.adj_100 β)))) := by
          rw [h_loc_8049]
          unfold monodromy_comparison_coefficient
          ring
        rw [e, map_mul]
        refine mul_le_of_le_of_le_one (valuation_le_coordinate_weight hG.exists_finite_bihomogeneous_relations β) (((M.v _).map_add _ _).trans (max_le ?_ ?_))
        · rw [map_mul, map_mul]
          exact mul_le_one' (mul_le_one' h_loc_15456.2.1 (hxx β)) (hF.mab_100 β j)
        · rw [map_mul]
          exact mul_le_one' h_arg_2842.2.1 (second β)
      intro i P₁ P₂
      have e : monodromy_comparison_coefficient E.X M P lam G a a' j ⟨i, P₁⟩ - monodromy_comparison_coefficient E.X M P lam G a a' j ⟨i, P₂⟩ =
          (monodromy_comparison_coefficient E.X M P lam G a a' j ⟨i, P₁⟩ - σ * f j) -
            (monodromy_comparison_coefficient E.X M P lam G a a' j ⟨i, P₂⟩ - σ * f j) := by ring
      rw [e]
      exact ((M.v i).map_sub _ _).trans (max_le (hb ⟨i, P₁⟩) (hb ⟨i, P₂⟩))
    ·
      have hfin : ({x : Place_1 Ω F | x.valuation_pow_degree_le_of_total_degree_le (G (M.sp x)) ≠ 0} ∪
          ({x | E.X.K x ≠ 0} ∪ {x | ¬x.finrank_le_sum_local_contributions 0 (E.h j)})).Finite := by
        refine hG.exists_finite_bihomogeneous_relations.fin.union (E.X.K.hasFiniteSupport.union ?_)
        by_cases h0 : E.h j = 0
        · exact Set.finite_empty.subset fun x hx => hx (Or.inl h0)
        · exact (hC.algebraic_relation Ω F _ h0).subset fun x hx hx0 => hx (Or.inr (by omega))
      refine hfin.subset fun x hx => ?_
      by_contra h_loc_9509
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h_loc_9509
      obtain ⟨hne_106, hK0, log_height_linear_family⟩ := h_loc_9509
      apply hx
      have h_loc_8341 : M.Over x (M.sp x) := Or.inl rfl
      have h_loc_20065 : M.Over x (S.adj_100 (M.sp x)) := Or.inr (S.pointwise_refl_eq_1 _).symm
      have toR : ∀ {z : F} {β'}, z ∈ M.Pol_101 β' → M.Over x β' → z ∈ x.R :=
        fun hz h => (hC.field_algebra_condition_4 Ω F x _).2 (hz.1 x h)
      have h_loc_22500 : ∀ {z : F}, x.valuation_pow_degree_le_of_total_degree_le z = 0 → z⁻¹ ∈ x.R := fun {z} hz => by
        by_cases h0 : z = 0
        · rw [h0, inv_zero]
          exact x.R.zero_mem
        · refine (hC.field_algebra_condition_4 Ω F x _).2 (Or.inr ?_)
          rw [x.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 h0, hz]
          rfl
      have h_loc_24413 : G (M.sp x) ∈ x.R := (hC.field_algebra_condition_4 Ω F x _).2 (Or.inr hne_106.ge)
      have h_loc_4606 : E.transfer_derivation_bounds x.R j ∈ x.R := by
        unfold Ext.transfer_derivation_bounds
        split_ifs
        · exact x.R.zero_mem
        · exact (hC.field_algebra_condition_4 Ω F x _).2 log_height_linear_family
      have h_mem_21 : ∀ β', M.Over x β' → indexed_univariate_polynomial M P β' ∈ x.R := fun β' h => by
        unfold indexed_univariate_polynomial
        split_ifs
        · exact toR (hpre.par β').1 h
        · exact x.R.one_mem
      have h_loc_22361 : ∀ β', M.Over x β' → lam β' j / M.gen E.X β' ∈ x.R := fun β' h => by
        have e : lam β' j / M.gen E.X β' = E.transfer_derivation_bounds x.R j * (M.gen E.X β')⁻¹ -
            (E.transfer_derivation_bounds x.R j - lam β' j) / M.gen E.X β' := by ring
        rw [e]
        exact sub_mem (mul_mem h_loc_4606 (h_loc_22500 (by rw [(h_le_3485 β').1 x h]; exact hK0)))
          ((hC.field_algebra_condition_4 Ω F x _).2 (hF.reg β' x h j))
      have e : monodromy_comparison_coefficient E.X M P lam G a a' j (M.sp x) = G (M.sp x) * (a (M.sp x) * indexed_univariate_polynomial M P (M.sp x) *
          (lam (M.sp x) j / M.gen E.X (M.sp x)) + a' (M.sp x) * indexed_univariate_polynomial M P (S.adj_100 (M.sp x)) *
            (lam (S.adj_100 (M.sp x)) j / M.gen E.X (S.adj_100 (M.sp x)))) := by
        unfold monodromy_comparison_coefficient
        ring
      rw [e]
      exact (hC.field_algebra_condition_4 Ω F x _).1 (mul_mem h_loc_24413 (add_mem
        (mul_mem (mul_mem (toR (hσ _).1 h_loc_8341) (h_mem_21 _ h_loc_8341)) (h_loc_22361 _ h_loc_8341))
        (mul_mem (mul_mem (toR (hσ _).2.1 h_loc_8341) (h_mem_21 _ h_loc_20065)) (h_loc_22361 _ h_loc_20065))))
  choose φ hφ using key
  refine ⟨φ, fun β => ⟨fun j => (φ j - monodromy_comparison_coefficient E.X M P lam G a a' j β) / G β, fun j => hφ j β, ?_⟩⟩
  have h_mem_949 := hG.exists_finite_bihomogeneous_relations.ne β
  refine Prod.ext (funext fun j => ?_) ?_
  · simp only [exists_uniform_exponent_for_matrix_coefficients, monodromy_comparison_coefficient, Prod.smul_mk, Prod.fst_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Prod.smul_fst]
    field_simp
    ring
  · simp only [exists_uniform_exponent_for_matrix_coefficients, Prod.smul_mk, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [(hσ β).2.2]
    ring

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
