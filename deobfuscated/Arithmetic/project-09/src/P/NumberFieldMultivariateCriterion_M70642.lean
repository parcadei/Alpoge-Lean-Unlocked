import P.ExistsUniversalChartOverlap_M42243

noncomputable section
namespace w_arith.witt_homogeneous_certificate.polynomial_relation_condition_1
open NumberField Height NumberFieldPolynomials_2

theorem number_field_multivariate_criterion : number_field_form_condition_3 := by
  intro hB κ τ F _ _ _ _ _ _ c z D q e
  obtain ⟨hc, hz, -⟩ := hB κ τ F c z ∅
  classical
  have hsum : ∑ s : {s // s ∉ D}, fib_104 Sum.isLeft (Sum.elim c z) (Sum.isLeft s.1) =
      ∑ s, if s ∉ D then fib_104 Sum.isLeft (Sum.elim c z) (Sum.isLeft s) else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun s => s ∉ D) (fun _ => by simp)
      fun s => fib_104 Sum.isLeft (Sum.elim c z) (Sum.isLeft s)).symm
  rw [hsum, Fintype.sum_sum_type]
  simp only [Sum.isLeft_inl, Sum.isLeft_inr, hc, hz]
  gcongr
  · calc ∑ k : κ, (if Sum.inl k ∉ D then logHeight c else 0) ≤ ∑ _k : κ, logHeight c :=
          Finset.sum_le_sum fun k _ => by split_ifs <;> simp [logHeight_nonneg]
      _ = Fintype.card κ * logHeight c := by simp
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, ← Fintype.card_congr e,
      Fintype.card_fin]
    push_cast
    rfl

end w_arith.witt_homogeneous_certificate.polynomial_relation_condition_1
