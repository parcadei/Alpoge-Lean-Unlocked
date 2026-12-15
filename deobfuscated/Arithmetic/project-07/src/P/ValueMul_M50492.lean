module
public import P.DedekindIntegralityCondition_M09629
public import P.ExistsHomogeneousSubstitution_M95344

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
namespace NumberFieldTower_6
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1

section pointed_polynomial_specialization_condition
variable {L F : Type} [Field L] [Field F] (z : FieldValuedPoint L F)

lemma val_eq_hom_of_mem_1 {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [FieldValuedPoint.val, h]

lemma val_mul_of_mem_1 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_hom_of_mem_1 z (mul_mem ha hb), val_eq_hom_of_mem_1 z ha, val_eq_hom_of_mem_1 z hb, ← map_mul]
  rfl

lemma point_val_add {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [val_eq_hom_of_mem_1 z (add_mem ha hb), val_eq_hom_of_mem_1 z ha, val_eq_hom_of_mem_1 z hb, ← map_add]
  rfl

lemma point_val_sub {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  rw [val_eq_hom_of_mem_1 z (sub_mem ha hb), val_eq_hom_of_mem_1 z ha, val_eq_hom_of_mem_1 z hb, ← map_sub]
  rfl

lemma specialization_zero : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem_1 z (zero_mem z.A)]
  exact map_zero z.φ

lemma specialization_one : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem_1 z (one_mem z.A)]
  exact map_one z.φ

lemma specialization_sum_2 {ι : Type} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, f i ∈ z.A) :
    (∑ i ∈ s, f i) ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [specialization_zero, (zero_mem z.A)]
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, point_val_add z h1 h2, h3]
    exact ⟨add_mem h1 h2, rfl⟩

lemma ne_zero_of_value_ne_zero {a : L} (h : z.val a ≠ 0) : a ≠ 0 :=
  fun h0 => h (by rw [h0, specialization_zero])

lemma value_inv_1 {a : L} (ha : a ∈ z.A) (hi : a⁻¹ ∈ z.A) (h0 : z.val a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  have h1 : z.val a * z.val a⁻¹ = 1 := by
    rw [← val_mul_of_mem_1 z ha hi, mul_inv_cancel₀ (ne_zero_of_value_ne_zero z h0), specialization_one]
  exact eq_inv_of_mul_eq_one_right h1
lemma point_val_pow {a : L} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  induction n with
  | zero => simp [specialization_one]
  | succ n ih => rw [pow_succ, val_mul_of_mem_1 z (pow_mem ha n) ha, ih, pow_succ]
end pointed_polynomial_specialization_condition

section curve_value_count_off_sections
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : poi_100 F K}
  {φ : O.1 →+* F} (hφ : ∀ f : O.1, φ f = value_1 O f)
include hφ

lemma value_mul {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1) :
    value_1 O (a * b) = value_1 O a * value_1 O b := by
  rw [← hφ ⟨a * b, mul_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_mul]
  rfl

lemma value_add_2 {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1) :
    value_1 O (a + b) = value_1 O a + value_1 O b := by
  rw [← hφ ⟨a + b, add_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_add]
  rfl

lemma value_sub_3 {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1) :
    value_1 O (a - b) = value_1 O a - value_1 O b := by
  rw [← hφ ⟨a - b, sub_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_sub]
  rfl

lemma point_value_zero : value_1 O 0 = 0 := by
  rw [← hφ ⟨0, (zero_mem O.1)⟩]
  exact map_zero φ

lemma value_one : value_1 O 1 = 1 := by
  rw [← hφ ⟨1, (one_mem O.1)⟩]
  exact map_one φ

lemma sum_mem_and_value_sum {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ value_1 O (∑ i ∈ s, f i) = ∑ i ∈ s, value_1 O (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [point_value_zero hφ, (zero_mem O.1)]
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, value_add_2 hφ h1 h2, h3]
    exact ⟨add_mem h1 h2, rfl⟩

lemma ne_zero_of_value_ne_zero_1 {a : K} (h : value_1 O a ≠ 0) : a ≠ 0 :=
  fun h0 => h (by rw [h0, point_value_zero hφ])

lemma value_inv_of_mem {a : K} (ha : a ∈ O.1) (hi : a⁻¹ ∈ O.1) (h0 : value_1 O a ≠ 0) :
    value_1 O a⁻¹ = (value_1 O a)⁻¹ := by
  have h1 : value_1 O a * value_1 O a⁻¹ = 1 := by
    rw [← value_mul hφ ha hi, mul_inv_cancel₀ (ne_zero_of_value_ne_zero_1 hφ h0), value_one hφ]
  exact eq_inv_of_mul_eq_one_right h1

lemma eval_eval_value_eq_zero (hc : ∀ c : F, value_1 O (algebraMap F K c) = c) (G : F[X][X]) {a b : K}
    (ha : a ∈ O.1) (hb : b ∈ O.1) (h : G.eval₂ (aeval a : F[X] →ₐ[F] K).toRingHom b = 0) :
    G.evalEval (value_1 O a) (value_1 O b) = 0 := by
  let ι : F →+* O.1 :=
    { toFun := fun c => ⟨algebraMap F K c, O.2.1 c⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun c d => Subtype.ext (map_mul _ c d)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun c d => Subtype.ext (map_add _ c d) }
  let h₁ : F[X] →+* O.1 := eval₂RingHom ι ⟨a, ha⟩
  have hK : O.1.subtype.comp h₁ = (aeval a : F[X] →ₐ[F] K).toRingHom := by
    refine ringHom_ext (fun c => ?_) ?_
    · simp [h₁, ι]
    · simp [h₁]
  have hF : φ.comp h₁ = (aeval (value_1 O a) : F[X] →ₐ[F] F).toRingHom := by
    refine ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, h₁, coe_eval₂RingHom, eval₂_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      rw [hφ]
      exact hc c
    · simp only [RingHom.comp_apply, h₁, coe_eval₂RingHom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_X]
      exact hφ _
  have h0 : G.eval₂ h₁ ⟨b, hb⟩ = 0 := by
    apply Subtype.ext
    have := hom_eval₂ G h₁ O.1.subtype ⟨b, hb⟩
    rw [hK] at this
    simpa using this.trans h
  have := hom_eval₂ G h₁ φ ⟨b, hb⟩
  rw [h0, map_zero, hF, hφ] at this
  rw [IntermediateAdjoin.eval_eval_eq_map_eval_1]
  exact this.symm
lemma value_pow_1 {a : K} (ha : a ∈ O.1) (n : ℕ) : value_1 O (a ^ n) = value_1 O a ^ n := by
  induction n with
  | zero => simp [value_one hφ]
  | succ n ih => rw [pow_succ, value_mul hφ (pow_mem ha n) ha, ih, pow_succ]
end curve_value_count_off_sections

end NumberFieldTower_6
end Corollaries_1.Curves_1
