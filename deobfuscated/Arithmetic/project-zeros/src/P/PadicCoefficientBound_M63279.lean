module

public import P.SiegelUniformizationResidueBox_M78387
public import P.UniformResidueTransform_M43915
public import P.SquareCornerBounds_M08298

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.field_extension_and_tuple_algebraicity

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

def sum_index_finset (σ₁ σ₀ : Type) [Fintype σ₁] [Fintype σ₀] : Finset (σ₁ ⊕ σ₀) :=
  Finset.univ.filter fun α => α.isRight

def update_right_exponents (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) : σ₁ ⊕ σ₀ → ℕ := Sum.elim (fun i => q (Sum.inl i)) q'

instance sum_modulus_ne_zero {q : σ₁ ⊕ σ₀ → ℕ} {q' : σ₀ → ℕ} [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]
    (α : σ₁ ⊕ σ₀) : NeZero (update_right_exponents q q' α) := by
  cases α <;> simp only [update_right_exponents, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

variable (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ)

def sum_index_residue_coordinates (p : (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1))) :
    ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (complex_region N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') k)
  | (Sum.inl i, l) => ((p.1 (i, l)).val : ZMod _)
  | (Sum.inr i, l) => ((p.2 (i, l)).val : ZMod _)

variable [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]

private theorem val_cast_of_eq {m n : ℕ} [NeZero m] (h : m = n) (x : ZMod m) :
    (((x.val : ZMod n)).val : ZMod m) = x := by
  subst h
  simp

omit [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)] in
private theorem update_right_exponents_inl (i : σ₁) (l : Fin N) :
    complex_region N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') (Sum.inl i, l) = q (Sum.inl i) := by
  simp [complex_region, sum_index_finset]

omit [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)] in
private theorem updated_exponent_inr (i : σ₀) (l : Fin N) :
    complex_region N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') (Sum.inr i, l) = q' i := by
  simp [complex_region, sum_index_finset, update_right_exponents]

private def split_residue_coordinates_2 (b : ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (complex_region N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') k)) :
    (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1)) :=
  (fun k => ((b (Sum.inl k.1, k.2)).val : ZMod _), fun k => ((b (Sum.inr k.1, k.2)).val : ZMod _))

private def residue_product_equiv :
    ((∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1))) ≃
      ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (complex_region N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') k) where
  toFun := sum_index_residue_coordinates N q q'
  invFun := split_residue_coordinates_2 N q q'
  left_inv p := Prod.ext (funext fun k => val_cast_of_eq (update_right_exponents_inl N q q' k.1 k.2).symm (p.1 k))
    (funext fun k => val_cast_of_eq (updated_exponent_inr N q q' k.1 k.2).symm (p.2 k))
  right_inv b := by
    funext k
    rcases k with ⟨i | i, l⟩
    · exact val_cast_of_eq (update_right_exponents_inl N q q' i l) (b (Sum.inl i, l))
    · exact val_cast_of_eq (updated_exponent_inr N q q' i l) (b (Sum.inr i, l))

theorem padic_coefficient_bound : padic_coefficient_condition (sum_index_residue_coordinates N q q') :=
  Ari_102.PrimeLocalAnalysis.uniform_fibers_of_equiv (residue_product_equiv N q q')

def reindexed_siegel_family {w : FlatUltrafilterModel} (bounded_range_condition : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (bounded_range_condition α)]
    (y : Inv_100 w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    Inv_100 w (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) :=
  push (exi_108 (sum_index_residue_coordinates N q q') (padic_coefficient_bound N q q')
    (lift_residue_family N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') bounded_range_condition y ρ))

variable {N}

def shadow_coordinates {Δ : Type} (t : Δ → σ₁ × Fin N → ℤ) : Δ → (σ₁ ⊕ σ₀) × Fin N → ℤ
  | d, (Sum.inl i, l) => t d (i, l)
  | _, (Sum.inr _, _) => 0

def combine_residue_blocks {Q : σ₁ × Fin N → ℕ} {P : (σ₁ ⊕ σ₀) × Fin N → ℕ} (B : ∀ k, ZMod (Q k)) (X : ∀ k, ZMod (P k)) :
    ∀ k, ZMod (Q k) :=
  fun k => B k + ((X (Sum.inl k.1, k.2)).val : ZMod (Q k))

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.field_extension_and_tuple_algebraicity
