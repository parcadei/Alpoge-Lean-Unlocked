module
public import P.ExistsUniformChartPolynomial_M69356

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial

namespace polynomial_identity_condition_6
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : PolynomialGroupFunctor ρ)

def weighted_generator_transform (ρ : ι → MvPolynomial (Fin (r + 1)) k) (b b' : Fin (r + 1)) :
    Ideal (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :=
  Ideal.span ({X (Sum.inl b) - 1, X (Sum.inr b') - 1} ∪ Set.range (fun i => rename Sum.inl (ρ i)) ∪
    Set.range (fun i => rename Sum.inr (ρ i)))

theorem aeval_quotient_variables (I : Ideal (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)) (q) :
    aeval (fun v => Ideal.Quotient.mk I (X v)) q = Ideal.Quotient.mk I q :=
  (DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ k I)) q).symm

theorem etale_solution_left {b b' : Fin (r + 1)} (hb : T.AnalyticGroupCoordinatesAtOne b) :
    ∃ P : T.WittCoordinateLift (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k ⧸ weighted_generator_transform ρ b b'),
      T.EtaleSolution P b fun l => Ideal.Quotient.mk _ (X (Sum.inl l)) := by
  refine T.exists_etale_solution hb ?_ fun i => ?_
  · rw [← map_one (Ideal.Quotient.mk (weighted_generator_transform ρ b b')), Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inl (Or.inl (Or.inl rfl)))
  · rw [show (fun l => Ideal.Quotient.mk (weighted_generator_transform ρ b b') (X (Sum.inl l))) =
      (fun v => Ideal.Quotient.mk (weighted_generator_transform ρ b b') (X v)) ∘ Sum.inl from rfl, ← aeval_rename, aeval_quotient_variables,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))

theorem etale_solution_right {b b' : Fin (r + 1)} (hb' : T.AnalyticGroupCoordinatesAtOne b') :
    ∃ Q : T.WittCoordinateLift (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k ⧸ weighted_generator_transform ρ b b'),
      T.EtaleSolution Q b' fun l => Ideal.Quotient.mk _ (X (Sum.inr l)) := by
  refine T.exists_etale_solution hb' ?_ fun i => ?_
  · rw [← map_one (Ideal.Quotient.mk (weighted_generator_transform ρ b b')), Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inl (Or.inl (Or.inr rfl)))
  · rw [show (fun l => Ideal.Quotient.mk (weighted_generator_transform ρ b b') (X (Sum.inr l))) =
      (fun v => Ideal.Quotient.mk (weighted_generator_transform ρ b b') (X v)) ∘ Sum.inr from rfl, ← aeval_rename, aeval_quotient_variables,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)

def chart_pair_evaluation (b b' : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x y : Fin (r + 1) → L) (hx : x b = 1)
    (hy : y b' = 1) (h_loc_25062 : ∀ i, aeval x (ρ i) = 0) (h_mem_134 : ∀ i, aeval y (ρ i) = 0) :
    (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k ⧸ weighted_generator_transform ρ b b') →ₐ[k] L :=
  Ideal.Quotient.liftₐ _ (aeval (Sum.elim x y)) fun a ha => by
    have hle : weighted_generator_transform ρ b b' ≤ RingHom.ker (aeval (Sum.elim x y) : _ →ₐ[k] L) := by
      refine Ideal.span_le.mpr ?_
      rintro t (((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · simp [hx]
      · simp [hy]
      · simp [aeval_rename, h_loc_25062]
      · simp [aeval_rename, h_mem_134]
    exact hle ha

theorem normalized_point_etale_solution {L : Type} [Field L] [Algebra k L] {P : T.WittCoordinateLift L} {x : Fin (r + 1) → L} (h : T.BaseChangeCompatibility P x)
    {b : Fin (r + 1)} (hb : T.AnalyticGroupCoordinatesAtOne b) (hxb : x b ≠ 0) : T.EtaleSolution P b ((x b)⁻¹ • x) := by
  obtain ⟨j, hj, hP⟩ := h
  have h' := T.smul (u := x j / x b) hb hP (by rw [Pi.smul_apply, smul_eq_mul]; field_simp)
  convert h' using 1
  ext l
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

theorem base_change_of_smul_etale_solution {L : Type} [Field L] [Algebra k L] {P : T.WittCoordinateLift L} {j : Fin (r + 1)} {v : Fin (r + 1) → L}
    (h : T.EtaleSolution P j v) {u : L} (hu : u ≠ 0) : T.BaseChangeCompatibility P (u • v) := by
  have wed_100 : v j = 1 := (T.etale_solution_reindex_iff h).1
  refine ⟨j, by simp [wed_100, hu], ?_⟩
  convert h using 1
  ext l
  simp [wed_100, hu]

end polynomial_identity_condition_6
end Corollaries_1.LogCotangent_1
