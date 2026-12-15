module

public import P.ExistsAnnihilatorModPrincipal_M91504

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem residue_specialization_apply_1 (E : BlowupSequenceOpenCover L) (r : ℕ) {q : ℕ} (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (o : characteristic_locus) (j : E.w.D) :
    E.exists_residue_specialization r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  show ((((E.w.is_transcendence_basis_sum_elim 1).repr (com_125.Field.exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (X o)) j : ℤ)) : ZMod (E.P ^ r)) = _
  have h : com_125.Field.exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (X o) = (E.w.is_transcendence_basis_sum_elim 1).equivFun.symm (fun c => ((X o c).val : ℤ)) := by
    simp [com_125.Field.exists_uniform_adjoint_residual_bound, Module.Basis.equivFun_symm_apply]
  rw [h, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply, Int.cast_natCast]

private theorem le_ceil_fifth_pow_of_le_cube (E : BlowupSequenceOpenCover L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have int_109 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h : (r : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) :=
    hr.trans ((pow_le_pow_right₀ int_109 (by norm_num)).trans (Nat.le_ceil _))
  exact_mod_cast h

private theorem pow_mul_slice_count (E : BlowupSequenceOpenCover L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) :
    E.P ^ r * E.slice_count r = E.top := by
  unfold BlowupSequenceOpenCover.slice_count BlowupSequenceOpenCover.top
  rw [← pow_add, Nat.add_sub_cancel' (le_ceil_fifth_pow_of_le_cube E hr)]

private def filtered_sign_index (m n N : ℕ) (x : ZMod m × ZMod n) : ZMod N := ((x.1.val + m * x.2.val : ℕ) : ZMod N)

private theorem bijective_filtered_sign_index {m n N : ℕ} [NeZero m] [NeZero n] [NeZero N] (h : m * n = N) :
    Function.Bijective (filtered_sign_index m n N) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun z => ?_, ?_⟩
  · refine ⟨(((z.val : ℕ) : ZMod m), ((z.val / m : ℕ) : ZMod n)), ?_⟩
    have hz : z.val < N := ZMod.val_lt z
    have hq : z.val / m < n := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne m))]
      rw [mul_comm] at h
      omega
    simp only [filtered_sign_index, ZMod.val_natCast, Nat.mod_eq_of_lt hq, Nat.mod_add_div, ZMod.natCast_zmod_val]
  · simp [ZMod.card, h]

private def zmod_product_equiv {m n N : ℕ} [NeZero m] [NeZero n] [NeZero N] (h : m * n = N) :
    ZMod m × ZMod n ≃ ZMod N :=
  Equiv.ofBijective _ (bijective_filtered_sign_index h)

private def coordinate_product_equiv (D : Type) {m n N : ℕ} [NeZero m] [NeZero n] [NeZero N] (h : m * n = N) :
    mem_of_coordinate_extension D m × mem_of_coordinate_extension D n ≃ mem_of_coordinate_extension D N where
  toFun x := fun j => zmod_product_equiv h (x.1 j, x.2 j)
  invFun z := (fun j => ((zmod_product_equiv h).symm (z j)).1, fun j => ((zmod_product_equiv h).symm (z j)).2)
  left_inv x := by
    ext j <;> simp
  right_inv z := by
    funext j
    simp

private theorem residue_specialization_eq_self (E : BlowupSequenceOpenCover L) (r : ℕ) [NeZero (E.P ^ r)] (Ê : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r)) :
    E.exists_residue_specialization r Ê = Ê := by
  funext o j
  rw [residue_specialization_apply_1, ZMod.natCast_zmod_val]

private theorem coordinate_families_top_eq (E : BlowupSequenceOpenCover L) (r : ℕ) [NeZero (E.P ^ r)] (Ê : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r))
    (H : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)) (h : E.P ^ r * E.slice_count r = E.top) :
    E.combine_residues_mod_target r Ê H E.top = fun ω => coordinate_product_equiv E.w.D h (Ê ω, H ω) := by
  funext ω j
  show (((E.exists_residue_specialization r Ê ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod E.top) = _
  rw [residue_specialization_eq_self]
  rfl

theorem combine_coordinates_comm : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (r : ℕ) (Ê : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r)) (H₁ H₂ : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)), (r : ℝ) ≤ E.Z ^ 3 →
      E.exists_uniform_affine_relation_bound_1 r (E.combine_residues_mod_target r Ê H₁ E.top) H₂ = E.combine_residues_mod_target r Ê H₂ E.top := by
  refine ⟨0, fun E _ r Ê H₁ H₂ hr => ?_⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ (le_ceil_fifth_pow_of_le_cube E hr)
  have key : ∀ o j, E.exists_residue_specialization r (E.combine_residues_mod_target r Ê H₁ E.top) o j = Ê o j := by
    intro o j
    rw [residue_specialization_apply_1]
    show ((((((E.exists_residue_specialization r Ê o j).val + E.P ^ r * (H₁ o j).val : ℕ) : ZMod E.top)).val : ℕ) : ZMod (E.P ^ r)) = _
    rw [ZMod.val_natCast, (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod_of_dvd _ hdvd),
      Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val, residue_specialization_eq_self]
  funext o j
  show (((E.exists_residue_specialization r (E.combine_residues_mod_target r Ê H₁ E.top) o j).val + E.P ^ r * (H₂ o j).val : ℕ) : ZMod E.top) =
    (((E.exists_residue_specialization r Ê o j).val + E.P ^ r * (H₂ o j).val : ℕ) : ZMod E.top)
  rw [key, residue_specialization_eq_self]

theorem uniform_combine_coordinates : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (r : ℕ) (Ê : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r)) (H₁ H₂ : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)), (r : ℝ) ≤ E.Z ^ 3 →
      siegel_uniformization_1 (fun ω => (Ê ω, H₁ ω, H₂ ω)) → siegel_uniformization_1 (fun ω => (E.combine_residues_mod_target r Ê H₁ E.top ω, H₂ ω)) := by
  refine ⟨0, fun E _ r Ê H₁ H₂ hr hU => ?_⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h := pow_mul_slice_count E hr
  rw [coordinate_families_top_eq E r Ê H₁ h]
  let e : mem_of_coordinate_extension E.w.D (E.P ^ r) × mem_of_coordinate_extension E.w.D (E.slice_count r) × mem_of_coordinate_extension E.w.D (E.slice_count r) ≃
      mem_of_coordinate_extension E.w.D E.top × mem_of_coordinate_extension E.w.D (E.slice_count r) :=
    { toFun := fun x => (coordinate_product_equiv E.w.D h (x.1, x.2.1), x.2.2)
      invFun := fun y => (((coordinate_product_equiv E.w.D h).symm y.1).1, ((coordinate_product_equiv E.w.D h).symm y.1).2, y.2)
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv hU e

theorem uniform_slice_pair : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (r : ℕ) (Ê : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r)) (H : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)), (r : ℝ) ≤ E.Z ^ 3 →
      siegel_uniformization_1 (fun ω => (Ê ω, H ω)) → siegel_uniformization_1 (E.combine_residues_mod_target r Ê H E.top) := by
  refine ⟨0, fun E _ r Ê H hr hU => ?_⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h := pow_mul_slice_count E hr
  rw [coordinate_families_top_eq E r Ê H h]
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv hU (coordinate_product_equiv E.w.D h)

theorem uniform_box_image {α β δ : Type} [Fintype α] [Fintype β] [Fintype δ] {A : characteristic_locus → α} {B C : characteristic_locus → β}
    {D : characteristic_locus → δ} (h : siegel_uniformization_1 (fun ω => (A ω, B ω, C ω, D ω))) :
    siegel_uniformization_1 (fun ω => ((A ω, B ω, C ω), D ω)) ∧ siegel_uniformization_1 (fun ω => (A ω, B ω, C ω)) ∧
      siegel_uniformization_1 (fun ω => (A ω, B ω)) ∧ siegel_uniformization_1 (fun ω => (A ω, C ω)) ∧ siegel_uniformization_1 D := by
  let e₁ : α × β × β × δ ≃ (α × β × β) × δ :=
    ⟨fun x => ((x.1, x.2.1, x.2.2.1), x.2.2.2), fun y => (y.1.1, y.1.2.1, y.1.2.2, y.2),
      fun _ => rfl, fun _ => rfl⟩
  let e₂ : α × β × β × δ ≃ (α × β) × (β × δ) :=
    ⟨fun x => ((x.1, x.2.1), (x.2.2.1, x.2.2.2)), fun y => (y.1.1, y.1.2, y.2.1, y.2.2),
      fun _ => rfl, fun _ => rfl⟩
  let e₃ : α × β × β × δ ≃ (α × β) × (β × δ) :=
    ⟨fun x => ((x.1, x.2.2.1), (x.2.1, x.2.2.2)), fun y => (y.1.1, y.2.1, y.1.2, y.2.2),
      fun _ => rfl, fun _ => rfl⟩
  have h₁ : siegel_uniformization_1 (fun ω => ((A ω, B ω, C ω), D ω)) := FiniteMeasureModels.siegel_uniformization_comp_equiv h e₁
  have h₂ : siegel_uniformization_1 (fun ω => ((A ω, B ω), (C ω, D ω))) := FiniteMeasureModels.siegel_uniformization_comp_equiv h e₂
  have h₃ : siegel_uniformization_1 (fun ω => ((A ω, C ω), (B ω, D ω))) := FiniteMeasureModels.siegel_uniformization_comp_equiv h e₃
  exact ⟨h₁, FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := D) h₁, FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := fun ω => (C ω, D ω)) h₂,
    FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := fun ω => (B ω, D ω)) h₃,
    FiniteMeasureModels.uniformization_right (E := fun ω => (A ω, B ω, C ω)) h₁⟩

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_1

end
