module
public import P.IsScalarMatrix_M39924

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open Corollaries_1 AbcStatement_1 NumberField Module Matrix
open scoped MatrixGroups Classical

private def special_linear_generator (p : ℕ) : SL(2, ZMod p) :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

private lemma unipotent_pow_apply (p n : ℕ) :
    ((special_linear_generator p ^ n : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      !![1, (n : ZMod p); 0, 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [special_linear_generator, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma prime_dvd_card_sl (p : ℕ) [Fact p.Prime] :
    p ∣ Nat.card SL(2, ZMod p) := by
  have h1 : special_linear_generator p ^ p = 1 := by
    ext i j
    rw [unipotent_pow_apply]
    fin_cases i <;> fin_cases j <;> simp
  have h2 : special_linear_generator p ≠ 1 := by
    intro h
    have hei_103 := congrArg (fun g : SL(2, ZMod p) => (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1) h
    simp [special_linear_generator] at hei_103
  have hdvd := orderOf_dvd_natCard (special_linear_generator p)
  rwa [orderOf_eq_prime h1 h2] at hdvd

private lemma polynomial_matrix_kernel_criterion {p : ℕ} [Fact p.Prime] (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    ∃ g : SL(2, ZMod p), (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ ![1, 0] = u := by
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := fun h1 => hu (by ext i; fin_cases i <;> simp [h0, h1])
    refine ⟨⟨!![0, -(u 1)⁻¹; u 1, 0], by simp [Matrix.det_fin_two, h1]⟩, ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]
  · refine ⟨⟨!![u 0, 0; u 1, (u 0)⁻¹], by simp [Matrix.det_fin_two, h0]⟩, ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma sl_transitive_nonzero {p : ℕ} [Fact p.Prime] {v w : Fin 2 → ZMod p}
    (wed_100 : v ≠ 0) (hw : w ≠ 0) :
    ∃ g : SL(2, ZMod p), (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = w := by
  obtain ⟨a, ha⟩ := polynomial_matrix_kernel_criterion v wed_100
  obtain ⟨b, hb⟩ := polynomial_matrix_kernel_criterion w hw
  refine ⟨b * a⁻¹, ?_⟩
  rw [← ha, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_right b a, hb]

private lemma sq_eq_one_of_preserves_lines {p : ℕ} [Fact p.Prime] (x : SL(2, ZMod p))
    (hx : ∀ w : Fin 2 → ZMod p, w ≠ 0 →
      ∃ c : ZMod p, (x : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ w = c • w) :
    x * x = 1 := by
  obtain ⟨c₁, h₁⟩ := hx ![1, 0] (fun h => by simpa using congrFun h 0)
  obtain ⟨c₂, h₂⟩ := hx ![0, 1] (fun h => by simpa using congrFun h 1)
  obtain ⟨c₃, h₃⟩ := hx ![1, 1] (fun h => by simpa using congrFun h 0)
  have frame_sub_ne_zero : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h₁ 1
  have h_loc_17818 : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h₂ 0
  have a₀ := congrFun h₃ 0
  have a₁ := congrFun h₃ 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, frame_sub_ne_zero, h_loc_17818] at a₀ a₁
  have hd : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 := by
    rw [a₀, a₁]
  have dif_105 := x.det_coe
  rw [Matrix.det_fin_two, h_loc_17818, frame_sub_ne_zero] at dif_105
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h_loc_17818, frame_sub_ne_zero]
    linear_combination dif_105 + (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 * hd
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h_loc_17818]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, frame_sub_ne_zero]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h_loc_17818, frame_sub_ne_zero]
    linear_combination dif_105 - (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 * hd

theorem special_linear_mem_of_index_lt_prime (hT : serre_uniformity_question_2) {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (H : Subgroup (GL (Fin 2) (ZMod p)))
    (h : H.relIndex (Matrix.SpecialLinearGroup.toGL : SL(2, ZMod p) →* GL (Fin 2) (ZMod p)).range < p) :
    ∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ H := by
  have hpp : p.Prime := Fact.out
  set K : Subgroup SL(2, ZMod p) := H.comap Matrix.SpecialLinearGroup.toGL with hK
  have h_loc_7226 : K.index < p := by rw [hK, Subgroup.index_comap]; exact h
  have h_loc_4293 : K.normalCore.index ∣ Nat.factorial K.index := by
    rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card, ← Nat.card_perm]
    exact Subgroup.card_subgroup_dvd_card _
  have h_loc_6042 : p ∣ Nat.card K.normalCore := by
    have h_loc_3522 := prime_dvd_card_sl p
    rw [← K.normalCore.card_mul_index] at h_loc_3522
    rcases (Nat.Prime.dvd_mul hpp).1 h_loc_3522 with h1 | h1
    · exact h1
    · exact absurd ((Nat.Prime.dvd_factorial hpp).1 (h1.trans h_loc_4293)) (not_le.2 h_loc_7226)
  have h_loc_3522 : p ∣ Nat.card (K.normalCore.map Matrix.SpecialLinearGroup.toGL) := by
    rwa [Subgroup.card_map_of_injective Matrix.SpecialLinearGroup.toGL_injective]
  rcases hT p _ h_loc_3522 with ⟨v, wed_100, hfix⟩ | szp_100
  · exfalso
    have hsq : ∀ x ∈ K.normalCore, x * x = 1 := by
      intro x hx
      refine sq_eq_one_of_preserves_lines x fun w hw => ?_
      obtain ⟨g, hg⟩ := sl_transitive_nonzero wed_100 hw
      have hy : g⁻¹ * x * g ∈ K.normalCore := by
        simpa using K.normalCore_normal.conj_mem x hx g⁻¹
      obtain ⟨c, hc⟩ := hfix _ (Subgroup.mem_map_of_mem _ hy)
      refine ⟨c, ?_⟩
      have hc' := congrArg (fun u => (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ u) hc
      simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.mulVec_mulVec,
        Matrix.mulVec_smul, ← Matrix.SpecialLinearGroup.coe_mul] at hc'
      rw [show g * (g⁻¹ * x * g) = x * g by group, Matrix.SpecialLinearGroup.coe_mul,
        ← Matrix.mulVec_mulVec, hg] at hc'
      exact hc'
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p h_loc_6042
    have h2 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one (Subtype.ext (by
      rw [pow_two]
      exact hsq x x.2))
    rw [hx] at h2
    have := Nat.le_of_dvd two_pos h2
    omega
  · intro g
    obtain ⟨y, hy, hyg⟩ := Subgroup.mem_map.1 (szp_100 g)
    rw [← Matrix.SpecialLinearGroup.toGL_injective hyg]
    exact K.normalCore_le hy

end Corollaries_1.SubspaceDegree
