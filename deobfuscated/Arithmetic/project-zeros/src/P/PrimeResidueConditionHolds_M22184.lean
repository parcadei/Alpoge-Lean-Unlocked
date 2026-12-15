module

public import P.SubmodulePreorder_M44948
public import P.ExistsRootReflectionMatrix_M22305

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3
namespace prime_residue_condition_4

open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

variable {p : ℕ} [Fact p.Prime]

theorem exists_independent_constant_coeffs {A σ : Type} [Fintype A] (w : Matrix σ A (witt_vector_ring p)) (hw : IntegralDifferentialBasis w) :
    ∃ (i : σ ↪ A) (v : A → A → padic_matrix_set_transform p), LinearIndependent (padic_matrix_set_transform p) v ∧ ∀ α l, v (i α) l = (w α l).coeff 0 := by
  let r : σ → A → padic_matrix_set_transform p := fun α l => (w α l).coeff 0
  have hr : LinearIndependent (padic_matrix_set_transform p) r := hw
  have hs : LinearIndepOn (padic_matrix_set_transform p) id (Set.range r) := (linearIndepOn_id_range_iff hr.injective).mpr hr
  let B := Module.Basis.extend hs
  let e := B.indexEquiv (Pi.basisFun (padic_matrix_set_transform p) A)
  let j : σ ↪ hs.extend (Set.subset_univ _) :=
    ⟨fun α => ⟨r α, hs.subset_extend _ (Set.mem_range_self α)⟩, fun a b h => hr.injective (congrArg Subtype.val h)⟩
  refine ⟨j.trans e.toEmbedding, fun a => (e.symm a : A → padic_matrix_set_transform p), ?_, fun α l => ?_⟩
  · have hB := B.linearIndependent.comp e.symm e.symm.injective
    rwa [Module.Basis.coe_extend] at hB
  · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    rfl

theorem is_unit_det_of_independent_coeffs {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (witt_vector_ring p)) (v : A → A → padic_matrix_set_transform p)
    (wed_100 : LinearIndependent (padic_matrix_set_transform p) v) (hh : ∀ a l, (h a l).coeff 0 = v a l) : IsUnit h.det := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have is_unit_of_matrix_base_change : (WittVector.constantCoeff : witt_vector_ring p →+* padic_matrix_set_transform p).mapMatrix h = Matrix.of v := by
    ext a l
    simp [WittVector.constantCoeff_apply, hh]
  have dif_105 : h.det.coeff 0 = (Matrix.of v).det := by
    rw [← is_unit_of_matrix_base_change, ← RingHom.map_det, WittVector.constantCoeff_apply]
  rw [dif_105]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp wed_100)).ne_zero

theorem option_block_inverse {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (witt_vector_ring p)) (hu : IsUnit h.det) :
    Matrix.det (fun x y : Option A => Option.elim x (Option.elim y (↑hu.unit⁻¹ : witt_vector_ring p) fun _ => 0)
      fun a => Option.elim y 0 (h a)) = 1 := by
  set g : Matrix (Option A) (Option A) (witt_vector_ring p) := fun x y =>
    Option.elim x (Option.elim y (↑hu.unit⁻¹ : witt_vector_ring p) fun _ => 0) fun a => Option.elim y 0 (h a)
  let e := Equiv.optionEquivSumPUnit.{0} A
  have hb : Matrix.reindex e e g = Matrix.fromBlocks h 0 0 (Matrix.of fun _ _ => (↑hu.unit⁻¹ : witt_vector_ring p)) := by
    refine Matrix.ext fun x y => ?_
    rcases x with a | _ <;> rcases y with l | _ <;> rfl
  rw [← Matrix.det_reindex_self e, hb, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique (Matrix.of fun _ _ => (↑hu.unit⁻¹ : witt_vector_ring p))]
  exact hu.mul_val_inv

end prime_residue_condition_4

open prime_residue_condition_4 in
theorem prime_residue_condition_holds_11 : prime_residue_condition_4 := by
  intro p _ A σ _ _ _ w hw
  classical
  obtain ⟨i, v, wed_100, hvw⟩ := exists_independent_constant_coeffs w hw
  let h : Matrix A A (witt_vector_ring p) := fun a l =>
    if hx : ∃ α, i α = a then w hx.choose l else WittVector.teichmuller p (v a l)
  have height_bihomogeneous_le : ∀ α l, h (i α) l = w α l := by
    intro α l
    simp only [h]
    split_ifs with hx
    · rw [i.injective hx.choose_spec]
    · exact absurd ⟨α, rfl⟩ hx
  have hres : ∀ a l, (h a l).coeff 0 = v a l := by
    intro a l
    by_cases hx : ∃ α, i α = a
    · obtain ⟨α, rfl⟩ := hx
      rw [height_bihomogeneous_le, hvw]
    · simp [h, hx]
  have hu := is_unit_det_of_independent_coeffs h v wed_100 hres
  exact ⟨i, _, option_block_inverse h hu, fun α => ⟨rfl, fun l => height_bihomogeneous_le α l⟩⟩

end ExtendedRiemannHypothesis_1.PrimeReduction_3
