import P.LogGrowthCondition_M55739

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition.CharZeroCoordinateData
open AbcStatement_1 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

variable {d : ℕ} (X : CharZeroCoordinateData d)

theorem parameter_ne_zero_2 (i : Fin X.n) : X.T i ≠ 0 := fun h => X.basis.1.ne_zero i (by simp [h, X.zero])

theorem succ_coordinate_ne_zero (b : Fin (d + 1)) : X.y b.succ ≠ 0 := fun h => Fin.succ_ne_zero b (X.injective (h.trans X.zero.symm))

abbrev unit_torsion_decomposition {g : MvPolynomial (Fin (d + 1)) ℤ} {e : ℕ} (hg : g.IsHomogeneous e)
    (h₀ : aeval (X.y ∘ Fin.succ) g ≠ 0) : Pair where
  K := X.K
  M := d
  x := X.y ∘ Fin.succ
  x_zero := X.one
  x_ne := X.succ_coordinate_ne_zero
  integral_comparison_eq := by
    refine top_unique (X.top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))
    rintro _ ⟨a, rfl⟩
    refine Fin.cases ?_ (fun b => IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩) a
    rw [X.zero]
    exact zero_mem _
  n := X.n
  aev_100 := X.D
  r := 1
  g _ := g
  deg _ := e
  homogeneous _ := hg
  proper := ⟨0, h₀⟩

def index (i : Fin X.n) : Fin (d + 1) := (X.T i).pred (X.parameter_ne_zero_2 i)

theorem comp_succ_index {F : Type} (y : Fin (d + 2) → F) : (y ∘ Fin.succ) ∘ X.index = y ∘ X.T := by
  ext i
  simp [index]

variable {g : MvPolynomial (Fin (d + 1)) ℤ} {e : ℕ} (hg : g.IsHomogeneous e) (h₀ : aeval (X.y ∘ Fin.succ) g ≠ 0)

theorem height_index_of_bounded {s : ℕ} (h : X.Inv_100 s X.y) (hs : Bounded_1 s g) : height_index_condition s (X.unit_torsion_decomposition hg h₀) X.index := by
  refine ⟨(Nat.le_succ _).trans h.1, ?_, fun b => ?_, fun _ => hs⟩ <;> simp only [X.comp_succ_index]
  exacts [X.basis.1, h.2 _]

theorem admissible_height_index_of_adapted_basis : GeometricAuxiliaryHypotheses.admissible_multi_index (X.unit_torsion_decomposition hg h₀) X.index := fun i j => by
  simpa [index, @eq_comm _ i j] using X.dual j i

theorem jacobian_eq_log_deriv_first (u : Fin X.n → X.K) : (X.unit_torsion_decomposition hg h₀).der_117 u = derivation_height X.D u :=
  (Matrix.det_transpose _).symm

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition.CharZeroCoordinateData
