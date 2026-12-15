module
public import P.HomogeneousVanishingPoint_M60411

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

variable {R K C : Type} [CommRing R] [CommRing K] [Algebra R K]

private theorem ratio_mem_coordinate_subalgebra (x : C → Kˣ) (a c : C) :
    ((x a * (x c)⁻¹ : Kˣ) : K) ∈ coordinate_subalgebra R x c :=
  Algebra.subset_adjoin ⟨a, rfl⟩

private theorem coordinate_ratio_mul_1 (x : C → Kˣ) (a c c' : C) :
    ((x c * (x c')⁻¹ : Kˣ) : K) * ((x a * (x c)⁻¹ : Kˣ) : K) = ((x a * (x c')⁻¹ : Kˣ) : K) := by
  rw [← Units.val_mul, mul_comm (x c * _), mul_assoc, inv_mul_cancel_left]

private theorem exists_coordinate_denominator (x : C → Kˣ) (o : C) (ho : x o = 1)
    (htop : Algebra.adjoin R (Set.range (fun a => (x a : K)) ∪
      Set.range fun a => (((x a)⁻¹ : Kˣ) : K)) = ⊤) (c : C) (v : K) :
    ∃ τ ∈ coordinate_subalgebra R x c, IsUnit τ ∧ τ * v ∈ coordinate_subalgebra R x c := by
  have wed_100 : v ∈ Algebra.adjoin R (Set.range (fun a => (x a : K)) ∪
      Set.range fun a => (((x a)⁻¹ : Kˣ) : K)) := htop ▸ Algebra.mem_top
  induction wed_100 using Algebra.adjoin_induction with
  | mem v wed_100 =>
    rcases wed_100 with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨_, ratio_mem_coordinate_subalgebra x o c, Units.isUnit _, ?_⟩
      rw [ho, one_mul, ← Units.val_mul, mul_comm]
      exact ratio_mem_coordinate_subalgebra x a c
    · refine ⟨_, ratio_mem_coordinate_subalgebra x a c, Units.isUnit _, ?_⟩
      rw [← Units.val_mul, mul_right_comm, mul_inv_cancel, one_mul, ← one_mul (x c)⁻¹, ← ho]
      exact ratio_mem_coordinate_subalgebra x o c
  | algebraMap r =>
    exact ⟨1, one_mem _, isUnit_one, by simp⟩
  | add v w _ _ wed_100 hw =>
    obtain ⟨τ, hτ, h_loc_5363, h_loc_12933⟩ := wed_100
    obtain ⟨σ, hσ, h_loc_20974, h_loc_17423⟩ := hw
    refine ⟨τ * σ, mul_mem hτ hσ, h_loc_5363.mul h_loc_20974, ?_⟩
    convert add_mem (mul_mem hσ h_loc_12933) (mul_mem hτ h_loc_17423) using 1
    ring
  | mul v w _ _ wed_100 hw =>
    obtain ⟨τ, hτ, h_loc_5363, h_loc_12933⟩ := wed_100
    obtain ⟨σ, hσ, h_loc_20974, h_loc_17423⟩ := hw
    refine ⟨τ * σ, mul_mem hτ hσ, h_loc_5363.mul h_loc_20974, ?_⟩
    convert mul_mem h_loc_12933 h_loc_17423 using 1
    ring

private theorem ideal_membership_of_rename_span (x : C → Kˣ) (c c' : C) (v : K)
    (wed_100 : v ∈ coordinate_subalgebra R x c) :
    ∃ N : ℕ, ((x c * (x c')⁻¹ : Kˣ) : K) ^ N * v ∈ coordinate_subalgebra R x c' := by
  have hr := ratio_mem_coordinate_subalgebra (R := R) x c c'
  unfold coordinate_subalgebra at wed_100
  induction wed_100 using Algebra.adjoin_induction with
  | mem v wed_100 =>
    obtain ⟨a, rfl⟩ := wed_100
    exact ⟨1, by rw [pow_one, coordinate_ratio_mul_1]; exact ratio_mem_coordinate_subalgebra x a c'⟩
  | algebraMap r => exact ⟨0, by simp⟩
  | add v w _ _ wed_100 hw =>
    obtain ⟨M, hM⟩ := wed_100
    obtain ⟨N, hN⟩ := hw
    refine ⟨M + N, ?_⟩
    convert add_mem (mul_mem (pow_mem hr N) hM) (mul_mem (pow_mem hr M) hN) using 1
    ring
  | mul v w _ _ wed_100 hw =>
    obtain ⟨M, hM⟩ := wed_100
    obtain ⟨N, hN⟩ := hw
    refine ⟨M + N, ?_⟩
    convert mul_mem hM hN using 1
    ring

theorem ring_algebra_criterion_3 : coordinate_subalgebra_denominator_clearing :=
  fun _ _ _ _ _ _ x o ho =>
    ⟨fun htop c v => exists_coordinate_denominator x o ho htop c v,
      fun c c' v wed_100 => ideal_membership_of_rename_span x c c' v wed_100⟩

end w_arith.AbelianHeights_1.valuation_level_condition
