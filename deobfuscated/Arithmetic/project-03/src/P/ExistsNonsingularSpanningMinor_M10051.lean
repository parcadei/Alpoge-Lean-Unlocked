module
public import P.NumberFieldCoordinateCondition_M82179
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1

open Matrix

private theorem abs_det_le_entry_bound {ρ L H : ℕ} (hρ : ρ ≤ L) (N : Matrix (Fin ρ) (Fin ρ) ℤ)
    (hN : ∀ i j, |N i j| ≤ (H + 1 : ℤ)) : |N.det| ≤ (matrix_entry_bound_2 L H : ℤ) := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) hN
  simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at h
  refine h.trans ?_
  unfold matrix_entry_bound_2
  have h1 : ρ.factorial ≤ L.factorial := Nat.factorial_le hρ
  have h2 : (H + 1) ^ ρ ≤ (H + 1) ^ L := Nat.pow_le_pow_right (Nat.succ_pos H) hρ
  exact_mod_cast Nat.mul_le_mul h1 h2

private theorem exists_nonsingular_spanning_minor {L D : ℕ} (A : Matrix (Fin L) (Fin D) ℚ) :
    ∃ (ρ : ℕ) (R : Fin ρ → Fin L) (S : Fin ρ → Fin D), Function.Injective R ∧
      Function.Injective S ∧ (A.submatrix R S).det ≠ 0 ∧
      ∀ d, A.col d ∈ Submodule.span ℚ (Set.range fun i => A.col (S i)) := by
  have h0 : ∃ (κ : Type) (a : κ → Fin D), Function.Injective a ∧
      Submodule.span ℚ (Set.range (A.col ∘ a)) = Submodule.span ℚ (Set.range A.col) ∧
      LinearIndependent ℚ (A.col ∘ a) := exists_linearIndependent' ℚ A.col
  obtain ⟨κ, a, ha, commuting_matrix_polynomial_relation, hli⟩ := h0
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let S : Fin (Fintype.card κ) → Fin D := a ∘ e
  have h_inj_104 : Function.Injective S := ha.comp e.injective
  have h_linIndep_28 : LinearIndependent ℚ (A.col ∘ S) := hli.comp e e.injective
  have hrange : Set.range (fun i => A.col (S i)) = Set.range (A.col ∘ a) :=
    e.surjective.range_comp (A.col ∘ a)
  let B : Matrix (Fin L) (Fin (Fintype.card κ)) ℚ := A.submatrix id S
  have h_loc_5248 : B.col = A.col ∘ S := by ext j i; simp [B]
  have hrank : B.rank = Fintype.card κ := by
    rw [Matrix.rank_eq_finrank_span_cols, h_loc_5248, finrank_span_eq_card h_linIndep_28, Fintype.card_fin]
  have htop : Submodule.span ℚ (Set.range B.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, hrank, Module.finrank_fin_fun]
  have h1 : ∃ (μ : Type) (b : μ → Fin L), Function.Injective b ∧
      Submodule.span ℚ (Set.range (B.row ∘ b)) = Submodule.span ℚ (Set.range B.row) ∧
      LinearIndependent ℚ (B.row ∘ b) := exists_linearIndependent' ℚ B.row
  obtain ⟨μ, b, hb, h_arg_12749, h_loc_3763⟩ := h1
  have : Finite μ := Finite.of_injective b hb
  let _ : Fintype μ := Fintype.ofFinite μ
  let bas := Module.Basis.mk h_loc_3763 (h_arg_12749.trans htop).ge
  have hcard : Fintype.card (Fin (Fintype.card κ)) = Fintype.card μ := by
    rw [← Module.finrank_eq_card_basis bas, Module.finrank_fin_fun, Fintype.card_fin]
  let e2 : Fin (Fintype.card κ) ≃ μ := Fintype.equivOfCardEq hcard
  refine ⟨Fintype.card κ, b ∘ e2, S, hb.comp e2.injective, h_inj_104, ?_, ?_⟩
  · have height_bihomogeneous_le : (A.submatrix (b ∘ e2) S).row = (B.row ∘ b) ∘ e2 := by ext i j; simp [B]
    have h_linIndep_78 : LinearIndependent ℚ (A.submatrix (b ∘ e2) S).row := by
      rw [height_bihomogeneous_le]; exact h_loc_3763.comp e2 e2.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp h_linIndep_78)).ne_zero
  · intro d
    rw [hrange, commuting_matrix_polynomial_relation]
    exact Submodule.subset_span ⟨d, rfl⟩

theorem finite_rank_bound : number_field_mv_polynomial_degree_condition := by
  intro L D H C' hC
  let A : Matrix (Fin L) (Fin D) ℚ := fun r d => (C' r d : ℚ)
  obtain ⟨ρ, R, S, hR, hS, dif_105, hlo_136⟩ := exists_nonsingular_spanning_minor A
  have hρ : ρ ≤ L := by simpa using Fintype.card_le_of_injective R hR
  let N : Matrix (Fin ρ) (Fin ρ) ℤ := fun i j => C' (R i) (S j)
  let h_loc_24430 : Matrix (Fin ρ) (Fin ρ) ℚ := A.submatrix R S
  have h_loc_6018 : (Int.castRingHom ℚ).mapMatrix N = h_loc_24430 := by ext i j; rfl
  have h_le_2509 : ∀ i j, |N i j| ≤ (H + 1 : ℤ) := fun i j => (hC _ _).trans (by linarith)
  have h_loc_618 : ((N.det : ℤ) : ℚ) = h_loc_24430.det := by
    rw [← h_loc_6018]; exact (Int.castRingHom ℚ).map_det N
  have hadj : ∀ i j, ((N.adjugate i j : ℤ) : ℚ) = h_loc_24430.adjugate i j := by
    intro i j
    rw [← h_loc_6018, ← RingHom.map_adjugate]
    simp
  have h_le_759 : ∀ i j, |N.adjugate i j| ≤ (matrix_entry_bound_2 L H : ℤ) := by
    intro i j
    rw [adjugate_apply]
    apply abs_det_le_entry_bound hρ
    intro k l
    rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · simp
      · simp; positivity
    · exact h_le_2509 k l
  refine ⟨N.det, fun h => dif_105 (by rw [← h_loc_618, h, Int.cast_zero]),
    abs_det_le_entry_bound hρ N h_le_2509, ?_⟩
  rintro v V wed_100 ⟨t, ht⟩
  have h_mem_960 : (fun r => (v r : ℚ)) ∈ Submodule.span ℚ (Set.range fun i => A.col (S i)) := by
    have : (fun r => (v r : ℚ)) = ∑ d, t d • A.col d := by
      ext r; simp [ht r, Finset.sum_apply, A, mul_comm]; rfl
    rw [this]
    exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (hlo_136 d)
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp h_mem_960
  have hvu : ∀ r, (v r : ℚ) = ∑ i, A r (S i) * u i := by
    intro r
    have := congrFun hu r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  let w : Fin ρ → ℤ := fun i => ∑ j, N.adjugate i j * v (R j)
  have h_mem_2323 : (fun j => (v (R j) : ℚ)) = h_loc_24430 *ᵥ u := by
    ext j; simp [mulVec, dotProduct, hvu, h_loc_24430]
  have hw : ∀ i, (w i : ℚ) = h_loc_24430.det * u i := by
    intro i
    have key : h_loc_24430.adjugate *ᵥ (fun j => (v (R j) : ℚ)) = h_loc_24430.det • u := by
      rw [h_mem_2323, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    have := congrFun key i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    simp [w, hadj]
  have hwb : ∀ i, |w i| ≤ (L : ℤ) * matrix_entry_bound_2 L H * V := by
    intro i
    calc |w i| ≤ ∑ j, |N.adjugate i j * v (R j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin ρ, (matrix_entry_bound_2 L H : ℤ) * V :=
          Finset.sum_le_sum fun j _ => by
            rw [abs_mul]
            exact mul_le_mul (h_le_759 i j) (wed_100 _) (abs_nonneg _) (by positivity)
      _ = (ρ : ℤ) * matrix_entry_bound_2 L H * V := by simp [Finset.sum_const]; ring
      _ ≤ (L : ℤ) * matrix_entry_bound_2 L H * V := by gcongr
  let y : Fin D → ℤ := fun d => ∑ i, if S i = d then w i else 0
  refine ⟨y, fun r => ?_, fun d => ?_⟩
  · have h1 : ∑ d, C' r d * y d = ∑ i, C' r (S i) * w i := by
      simp only [y, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      simp
    rw [h1]
    have h2 : ((∑ i, C' r (S i) * w i : ℤ) : ℚ) = ((N.det * v r : ℤ) : ℚ) := by
      rw [Int.cast_sum, Int.cast_mul, h_loc_618, hvu r, Finset.mul_sum]
      simp_rw [Int.cast_mul, hw]
      exact Finset.sum_congr rfl fun i _ => by rw [show A r (S i) = (C' r (S i) : ℚ) from rfl]; ring
    exact_mod_cast h2
  · by_cases h : ∃ i, S i = d
    · obtain ⟨i, rfl⟩ := h
      have : y (S i) = w i := by simp [y, hS.eq_iff]
      rw [this]
      exact_mod_cast hwb i
    · push Not at h
      have : y d = 0 := by simp [y, h]
      rw [this, abs_zero]
      positivity

end w_arith.Roth_1.Subspace_1
