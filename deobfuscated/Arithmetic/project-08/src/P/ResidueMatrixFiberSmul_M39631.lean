module
public import P.RelativeDegreeBound_M24373

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.ArchimedeanEmbeddings

open AbcStatement_1 Matrix

namespace bounded_representative_same_line_stabilizer

theorem residue_matrix_fiber_smul {p : ℕ} [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0) (w : Fin 2 → ZMod p) :
    residue_matrix_fiber (c • w) = residue_matrix_fiber w := by
  ext a
  simp only [residue_matrix_fiber, Set.mem_ofPred_eq, Matrix.smul_vecMul]
  refine exists_congr fun t => ?_
  rw [smul_comm t c w, smul_right_inj hc]

end bounded_representative_same_line_stabilizer

open bounded_representative_same_line_stabilizer in
theorem field_extension_property : bounded_representative_same_line_stabilizer := by
  intro p _ ν hν
  set g : ℕ := Int.gcd (ν 0) (ν 1) with hg
  have h_loc_924 : (g : ℤ) ∣ ν 0 := Int.gcd_dvd_left ..
  have h_loc_5841 : (g : ℤ) ∣ ν 1 := Int.gcd_dvd_right ..
  obtain ⟨a, ha⟩ := h_loc_924
  obtain ⟨b, hb⟩ := h_loc_5841
  have hg0 : g ≠ 0 := by
    intro h0
    apply hν
    funext i
    fin_cases i <;> simp [ha, hb, h0]
  have h_loc_9115 : (g : ℤ) = ν 0 * Int.gcdA (ν 0) (ν 1) + ν 1 * Int.gcdB (ν 0) (ν 1) :=
    Int.gcd_eq_gcd_ab _ _
  have bounded_field_representation_one : a * Int.gcdA (ν 0) (ν 1) + b * Int.gcdB (ν 0) (ν 1) = 1 := by
    have h_ne_zero_105 : (g : ℤ) ≠ 0 := by exact_mod_cast hg0
    apply mul_left_cancel₀ h_ne_zero_105
    generalize Int.gcdA (ν 0) (ν 1) = A at h_loc_9115 ⊢
    generalize Int.gcdB (ν 0) (ν 1) = B at h_loc_9115 ⊢
    rw [ha, hb] at h_loc_9115
    linear_combination -h_loc_9115
  have weierstrass_root_parameters : (fun i => (ν i : ZMod p)) = (g : ZMod p) • ![(a : ZMod p), b] := by
    funext i
    fin_cases i <;> simp [ha, hb]
  have hgp : (g : ZMod p) ≠ 0 := by
    intro h0
    apply hν
    rw [weierstrass_root_parameters, h0, zero_smul]
  refine ⟨a, b, -Int.gcdB (ν 0) (ν 1), Int.gcdA (ν 0) (ν 1), by linarith, ?_, ?_, ?_⟩
  · have h0 : a.natAbs ≤ (ν 0).natAbs := by
      rw [ha, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hg0)
    have h1 : b.natAbs ≤ (ν 1).natAbs := by
      rw [hb, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hg0)
    omega
  · intro h0
    apply hν
    rw [weierstrass_root_parameters, h0, smul_zero]
  · rw [weierstrass_root_parameters, residue_matrix_fiber_smul _ hgp]

end Corollaries_1.zilber_pink_conjecture_1.ArchimedeanEmbeddings
