module
public import P.MatrixSpanCondition_M73715

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.evaluation_condition_of_lift

open Matrix

namespace is_matrix_stable

variable {F τ : Type} [Field F] [Fintype τ] [DecidableEq τ]

theorem exi_129 {W : Set (τ → F)} (hW : Submodule.span F W = ⊤) (t₀ : τ) {u : τ → F}
    (hu : u ≠ 0) : ∃ c : τ → τ → F, c t₀ = u ∧ (∀ t, t ≠ t₀ → c t ∈ W) ∧
      (Matrix.of fun s t => c t s).det ≠ 0 := by
  classical
  obtain ⟨b, hbt, valuation_polynomial_data, denominator_mul_height_le_prod, hli⟩ := exists_linearIndepOn_id_extension (K := F)
    (s := {u}) (t := insert u W) ((linearIndepOn_singleton_iff F (v := (id : (τ → F) → τ → F))).2 hu) (by simp)
  have h_linIndep_29 : LinearIndependent F ((↑) : b → τ → F) := hli
  have commuting_matrix_polynomial_relation : ⊤ ≤ Submodule.span F (Set.range ((↑) : b → τ → F)) := by
    rw [Subtype.range_coe, ← hW]
    exact Submodule.span_le.2 fun w hw => denominator_mul_height_le_prod (Set.mem_insert_of_mem _ hw)
  let e := (Pi.basisFun F τ).indexEquiv (Module.Basis.mk h_linIndep_29 commuting_matrix_polynomial_relation)
  let ub : b := ⟨u, valuation_polynomial_data (Set.mem_singleton u)⟩
  let e' := e.trans (Equiv.swap (e t₀) ub)
  have lie_bracket_eq_zero_of_ne : e' t₀ = ub := by simp [e']
  refine ⟨fun t => (e' t : τ → F), by simp [lie_bracket_eq_zero_of_ne, ub], fun t ht => ?_, ?_⟩
  · have eva_108 : e' t ≠ ub := fun h => ht (e'.injective (h.trans lie_bracket_eq_zero_of_ne.symm))
    rcases hbt (e' t).2 with h | h
    · exact absurd (Subtype.ext h) eva_108
    · exact h
  · have hc : (Matrix.of fun s t => (e' t : τ → F) s).col = fun t => (e' t : τ → F) := by
      ext t s; rfl
    have hunit : IsUnit (Matrix.of fun s t => (e' t : τ → F) s) :=
      Matrix.linearIndependent_cols_iff_isUnit.1 (by rw [hc]; exact h_linIndep_29.comp e' e'.injective)
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero

theorem det_update_col_eq_cramer_sum (A : Matrix τ τ F) (t₀ : τ) (v : τ → F) :
    (A.updateCol t₀ v).det = ∑ s, v s * cramer A (fun j => if s = j then 1 else 0) t₀ := by
  rw [← cramer_apply, LinearMap.pi_apply_eq_sum_univ (cramer A) v, Finset.sum_apply]
  simp [smul_eq_mul]

theorem span_cramer_rows {P : Type} [Nonempty P] (w : P → τ → F)
    (hw : Submodule.span F (Set.range w) = ⊤) (t₀ : τ) :
    Submodule.span F (Set.range fun X : τ → P => fun s =>
      cramer (Matrix.of fun s t => w (X t) s) (fun j => if s = j then 1 else 0) t₀) = ⊤ := by
  by_contra eva_108
  obtain ⟨f, eq_zero_of_rat_mul_integral, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 eva_108)
  let u : τ → F := fun s => f (fun j => if s = j then 1 else 0)
  have hu : u ≠ 0 := by
    intro hu0
    apply eq_zero_of_rat_mul_integral
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ f x, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [show f (fun j => if s = j then 1 else 0) = u s from rfl, hu0, Pi.zero_apply, smul_zero]
  obtain ⟨c, hc₀, h_loc_17032, dif_105⟩ := exi_129 hw t₀ hu
  have h_exists_157 : ∀ t, t ≠ t₀ → ∃ y, w y = c t := h_loc_17032
  choose! X hX using h_exists_157
  have hA : (Matrix.of fun s t => w (X t) s).updateCol t₀ u = Matrix.of fun s t => c t s := by
    ext s t
    by_cases ht : t = t₀
    · rw [ht]; simp [updateCol_apply, hc₀]
    · simp [updateCol_apply, ht, hX t ht]
  have house_zero_2 := hle (Submodule.subset_span ⟨X, rfl⟩)
  rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ f] at house_zero_2
  apply dif_105
  rw [← hA, det_update_col_eq_cramer_sum]
  refine (Finset.sum_congr rfl fun s _ => ?_).trans house_zero_2
  rw [smul_eq_mul]
  exact mul_comm _ _

end is_matrix_stable

open is_matrix_stable in
public theorem matrix_stability : is_matrix_stable := by
  intro F τ _ _ _ g k B h t₀ hlo_136 t
  let A : (τ → (Fin g → F) × (Fin g → F)) → Matrix τ τ F :=
    fun X => Matrix.of fun s t => (X t).1 ⬝ᵥ B s *ᵥ (X t).2
  let ℓ : (τ → (Fin g → F) × (Fin g → F)) → τ → F :=
    fun X s => cramer (A X) (fun j => if s = j then 1 else 0) t₀
  let G : τ → Matrix (Fin k) (Fin k) F := fun s => Matrix.of fun i i' => h i ⬝ᵥ B s *ᵥ h i'
  let Φ : (τ → F) →ₗ[F] Matrix (Fin k) (Fin k) F := Fintype.linearCombination F G
  have key : ∀ X : τ → (Fin g → F) × (Fin g → F), (Matrix.of fun i i' =>
      (Matrix.of fun s t => if t = t₀ then h i ⬝ᵥ B s *ᵥ h i' else (X t).1 ⬝ᵥ B s *ᵥ (X t).2).det) =
        Φ (ℓ X) := by
    intro X
    ext i i'
    have hu : (Matrix.of fun s t => if t = t₀ then h i ⬝ᵥ B s *ᵥ h i' else (X t).1 ⬝ᵥ B s *ᵥ (X t).2) =
        (A X).updateCol t₀ (fun s => h i ⬝ᵥ B s *ᵥ h i') := by
      ext s t'; simp [A, updateCol_apply]
    rw [Matrix.of_apply, hu, det_update_col_eq_cramer_sum]
    simp [Φ, Fintype.linearCombination_apply, Matrix.sum_apply, G, ℓ, mul_comm]
  have hG : G t = Φ (fun j => if t = j then 1 else 0) := by
    change G t = ∑ x, (if t = x then (1 : F) else 0) • G x
    rw [Finset.sum_eq_single t (fun b _ hb => by rw [if_neg (Ne.symm hb), zero_smul])
      (fun h => absurd (Finset.mem_univ t) h), if_pos rfl, one_smul]
  have hℓ : Submodule.span F (Set.range ℓ) = ⊤ :=
    span_cramer_rows (fun p : (Fin g → F) × (Fin g → F) => fun s => p.1 ⬝ᵥ B s *ᵥ p.2) hlo_136 t₀
  simp_rw [key]
  rw [show Set.range (fun X => Φ (ℓ X)) = Φ '' Set.range ℓ from Set.range_comp Φ ℓ,
    ← Submodule.map_span, hℓ]
  rw [show (Matrix.of fun i i' => h i ⬝ᵥ B t *ᵥ h i') = G t from rfl, hG]
  exact Submodule.mem_map_of_mem Submodule.mem_top

end w_arith.AbelianHeights_1.GradedOperatorExpansion.evaluation_condition_of_lift
