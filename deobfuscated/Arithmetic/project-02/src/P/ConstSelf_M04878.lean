module
public import P.RationalEvalOfProjectiveValuation_M45519
public import P.AlgebraicIndependentIffRat_M57073
import P.OneMatrixAction_M60378

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.nonarchimedean_valuation_condition
open MvPolynomial w_arith.V.EffectiveForm_1

variable (S : SmoothHomogeneousPresentation)

private theorem const_self_1 (c : S.G.FieldValuedPoint S.E) : S.const S.E c = c :=
  (S.G.base_change_compatibility_map S.homogeneous _ (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep c)).ext
    (by simpa using HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep c)

private def translated_coordinate_polynomial_1 (j : Fin S.G.n) (c : Fin (S.r + 1) → S.E) (l : Fin (S.r + 1)) :
    MvPolynomial (Fin (S.r + 1)) S.E :=
  aeval (Sum.elim X fun i => C (c i)) (S.G.law j l)

private theorem aeval_specialized_coordinate {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L]
    (j : Fin S.G.n) (c : Fin (S.r + 1) → S.E) (l : Fin (S.r + 1)) (v : Fin (S.r + 1) → L) :
    aeval v (translated_coordinate_polynomial_1 S j c l) = aeval (Sum.elim v fun i => algebraMap S.E L (c i)) (S.G.law j l) := by
  change ((aeval v).restrictScalars S.k) (translated_coordinate_polynomial_1 S j c l) = _
  rw [translated_coordinate_polynomial_1, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext s
  cases s <;> simp

theorem homogeneous_valuation_growth_bound {G : ℕ → ℕ} (hG : Num_100 G) (hT : GrowthDualityHypotheses G) (h_ne_zero_522 : is_finite_valuation G)
    {g m : ℕ} {θ : S.k} (hS : S.homogeneous_chart_data g θ) (hgm : g ≤ m) {Ω : Type} [Field Ω] [CharZero Ω]
        [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)} {ξ : Fin
        (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.field_point_coordinate_condition_1 g P o ξ T) {x : S.G.FieldValuedPoint S.E} {w : Fin
        (S.r + 1) → S.E}
    (hx : x.BaseChangeCompatibility w) (hgen : projective_valuation_matrix_condition (G^[6] m) ξ T w) {u : S.G.FieldValuedPoint S.E} {c : Fin (S.r + 1) → S.E}
        (hu : u.BaseChangeCompatibility c)
    (hc : ∀ l, Exceptional_1 m fun _ : Unit => c l)
        (hxu : x + u ∈ S.binary_witt_polynomials P) : u ∈ S.point_subgroup P := by
  classical
  have hR : Pol_100.is_adapted_family G := hT.1.2.1
  have hr : S.r + 1 ≤ g := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1
  have hyT : AlgebraicIndependent ℚ fun t : T => ξ t :=
    (S.algebraic_independent_iff_rat _).1 hP.2.2.1
  set c' := (-u).1.rep
  have h_loc_16120 : (-u).BaseChangeCompatibility c' := HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep _
  obtain ⟨j, l₀, hj⟩ := S.G.complete S.E x (-u) w c' hx h_loc_16120
  have hj' : aeval w (translated_coordinate_polynomial_1 S j c' l₀) ≠ 0 := by
    rw [aeval_specialized_coordinate]
    simpa using hj
  have h_loc_9196 : (x + u).BaseChangeCompatibility fun l => aeval w (translated_coordinate_polynomial_1 S j c' l) := by
    have h : (x - -u).BaseChangeCompatibility fun l => aeval (Sum.elim w c') (S.G.law j l) :=
      S.G.sound S.E x (-u) w c' hx h_loc_16120 j l₀ hj
    rw [sub_neg_eq_add] at h
    convert h using 2 with l
    rw [aeval_specialized_coordinate]
    simp
  have h_ne_zero_43 : aeval ξ (translated_coordinate_polynomial_1 S j c' l₀) ≠ 0 := fun h0 => hj' (hgen.1 _ h0)
  have h_mem_2330 : (S.const Ω (-u)).BaseChangeCompatibility fun l => algebraMap S.E Ω (c' l) :=
    S.G.base_change_compatibility_map S.homogeneous _ h_loc_16120
  have hη : (P + S.const Ω u).BaseChangeCompatibility fun l => aeval ξ (translated_coordinate_polynomial_1 S j c' l) := by
    have eva_108 : aeval (Sum.elim ξ fun l => algebraMap S.E Ω (c' l)) (S.G.law j l₀) ≠ 0 := by
      rwa [← aeval_specialized_coordinate]
    have h : (P - S.const Ω (-u)).BaseChangeCompatibility fun l =>
        aeval (Sum.elim ξ fun l => algebraMap S.E Ω (c' l)) (S.G.law j l) :=
      S.G.sound Ω P _ ξ _ hP.2.1 h_mem_2330 j l₀ eva_108
    rw [map_neg, sub_neg_eq_add] at h
    convert h using 2 with l
    exact aeval_specialized_coordinate S j c' l ξ
  have hcs : ∀ l, Alg_102 m (fun t : T => ξ t) (algebraMap S.E Ω (c l)) := by
    intro l
    obtain ⟨H, hH, hb, hz⟩ := hc l
    refine ⟨rename (fun _ : Unit => (none : Option T)) H, fun h => hH ?_, hb.rename _, ?_⟩
    · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h, map_zero])
    · rw [aeval_rename]
      have : ((fun o : Option T => o.elim (algebraMap S.E Ω (c l)) fun t : T => ξ t) ∘
          fun _ : Unit => (none : Option T)) = algebraMap S.E Ω ∘ fun _ => c l := rfl
      rw [this, aeval_algebraMap_apply, hz, map_zero]
  have h_loc_7130 : (S.const Ω u).BaseChangeCompatibility fun l => algebraMap S.E Ω (c l) := S.G.base_change_compatibility_map S.homogeneous _ hu
  obtain ⟨-, b, -, hb, hbs⟩ := SmoothHomogeneousPresentation.homogeneous_chart_point_comparison S hR hG (hS.mono hgm) hyT hP.2.1 h_loc_7130
    (fun l => (hP.2.2.2 l).mono hgm) hcs
  have hr' : S.r + 1 ≤ G^[3] m := hr.trans (hgm.trans (hG.le_iterate_of_growth 3 m))
  have hle : G (G^[3] m) ≤ G^[6] m := by
    rw [← Function.iterate_succ_apply' G 3 m]
    exact hG.iterate_le_size_add_mul (by norm_num) le_rfl
  have h_loc_13900 : P.Specialises_1 S.E (P + S.const Ω u) :=
    h_ne_zero_522 S (G^[3] m) Ω Ω P o ξ T hr' (hP.mono (hgm.trans (hG.le_iterate_of_growth 3 m))) (Fin (S.r + 1)) ξ T w
      (by simpa using hr') hP.2.2.1 (hgen.mono hle) (P + S.const Ω u) (x + u)
      (fun l => translated_coordinate_polynomial_1 S j c' l) b hη h_loc_9196 hb hbs hxu
  rw [S.mem_point_subgroup_iff]
  intro p hp
  have h := SmoothHomogeneousPresentation.IntermediateNumberFields.specialises_add_const S hp u
  rw [const_self_1] at h
  exact HomogeneousCoefficientSystem.FieldValuedPoint.Specialises_1.trans h_loc_13900 h

end Corollaries_1.LogCotangent_1.nonarchimedean_valuation_condition
