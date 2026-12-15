module
public import P.TangentMinorCrossIdentity_M76276

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open MvPolynomial

variable {ι T F : Type} [Field F] {x : ι → F} {w : ι → MvPowerSeries T F}

theorem formal_relation_constant (c : F) :
    formal_series_relation x w (algebraMap F (MvPowerSeries T F) c) :=
  ⟨C c, 1, by simp, by simp⟩

theorem formal_series_relation_apply (i : ι) : formal_series_relation x w (w i) :=
  ⟨X i, 1, by simp, by simp⟩

theorem formal_series_relation.add {f f' : MvPowerSeries T F} (hf : formal_series_relation x w f)
    (hf' : formal_series_relation x w f') : formal_series_relation x w (f + f') := by
  obtain ⟨G, H, hH, h⟩ := hf
  obtain ⟨G', H', h_le_7456, h'⟩ := hf'
  refine ⟨G * H' + G' * H, H * H', by simp [hH, h_le_7456], ?_⟩
  simp only [map_add, map_mul, ← h, ← h']
  ring

theorem formal_series_relation.mul {f f' : MvPowerSeries T F} (hf : formal_series_relation x w f)
    (hf' : formal_series_relation x w f') : formal_series_relation x w (f * f') := by
  obtain ⟨G, H, hH, h⟩ := hf
  obtain ⟨G', H', h_le_7456, h'⟩ := hf'
  refine ⟨G * G', H * H', by simp [hH, h_le_7456], ?_⟩
  simp only [map_mul, ← h, ← h']
  ring

theorem formal_series_relation.exi_106 {f : MvPowerSeries T F} (hf : formal_series_relation x w f) :
    formal_series_relation x w (-f) := by
  obtain ⟨G, H, hH, h⟩ := hf
  exact ⟨-G, H, hH, by rw [map_neg, ← h, neg_mul]⟩

private theorem constant_coeff_aeval_rat_mv_polynomial (hw : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (P : MvPolynomial ι F) : MvPowerSeries.constantCoeff (aeval w P) = eval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hw]

theorem constant_coeff_mul_eval (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    {f : MvPowerSeries T F} {G H : MvPolynomial ι F} (h : f * aeval w H = aeval w G) :
    MvPowerSeries.constantCoeff f * eval x H = eval x G := by
  have := congrArg MvPowerSeries.constantCoeff h
  rwa [map_mul, constant_coeff_aeval_rat_mv_polynomial hw0, constant_coeff_aeval_rat_mv_polynomial hw0] at this

theorem formal_series_relation.exi_104 (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    {f : MvPowerSeries T F} (hf : formal_series_relation x w f) (h : MvPowerSeries.constantCoeff f ≠ 0) :
    formal_series_relation x w f⁻¹ := by
  obtain ⟨G, H, hH, hGH⟩ := hf
  refine ⟨H, G, ?_, ?_⟩
  · rw [← constant_coeff_mul_eval hw0 hGH]
    exact mul_ne_zero h hH
  · rw [← hGH, ← mul_assoc, MvPowerSeries.inv_mul_cancel f h, one_mul]

variable (x w) in
def series_subalgebra : Subalgebra F (MvPowerSeries T F) where
  carrier := {f | formal_series_relation x w f}
  mul_mem' := fun hf hf' => formal_series_relation.mul hf hf'
  add_mem' := fun hf hf' => formal_series_relation.add hf hf'
  algebraMap_mem' := formal_relation_constant

theorem mem_series_subalgebra_iff {f : MvPowerSeries T F} :
    f ∈ series_subalgebra x w ↔ formal_series_relation x w f :=
  Iff.rfl

end Corollaries_1.GeneratedCotangent_1
