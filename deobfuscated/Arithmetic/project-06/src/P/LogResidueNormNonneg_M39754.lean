import P.WeightedResidueSubobject_M74154

namespace w_arith.AllDegreesForm_1
open NumberField

theorem log_residue_norm_nonneg {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ log_residue_norm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

theorem admissible_labels_satisfy_rules {F : Type} [Field F] [NumberField F] {T : FiniteVariableData} {Q : ℕ} {J : ℝ}
    {q : ℕ} {M : 𝓞 F} {y : T.V → T.ι → 𝓞 F} {e : T.V → T.ι → ℕ} (hτ : ∀ l, T.τ l ≤ 1)
    (blo_104 : 0 < J) (hV : AdmissibleVertexLabels T Q J q M y e) :
    ∀ r ∈ T.rules, ∀ f ∈ r.pl, log_residue_norm (y r.z f.ϖ) / J ∈ Set.Icc 0 1 := by
  intro r hr f hf
  have h_loc_7461 := (hV.height_data_reindex r hr f hf).2
  have h_loc_12027 : (T.τ f.ϖ : ℝ) ≤ 1 := by exact_mod_cast hτ f.ϖ
  have hk : (0 : ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have hle : ((T.τ f.ϖ : ℝ) - 1 / (T.k : ℝ)) * J ≤ J :=
    mul_le_of_le_one_left blo_104.le (by linarith)
  have h0 := log_residue_norm_nonneg (y r.z f.ϖ)
  exact ⟨div_nonneg h0 blo_104.le, (div_le_one blo_104).2 (by linarith)⟩

end w_arith.AllDegreesForm_1
