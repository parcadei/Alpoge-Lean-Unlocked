module
public import P.FiniteTypeOfOpenFiberPoint_M62123
public import P.FrameReciprocalIdentity_M84813
public import P.ExistsUniformAffineRelationBound_M42479

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticMeasure_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field
open Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem coordinate_extension_measure_estimate (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] {q₀ q₁ : ℕ} [NeZero q₀]
    [NeZero q₁] {q : ι → ℕ} [∀ z, NeZero (q z)] (X₀ : characteristic_locus → mem_of_coordinate_extension E.w.D q₀) (X₁ : characteristic_locus → mem_of_coordinate_extension E.w.D q₁)
    (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z)) (h : siegel_uniformization_1 (fun o => (X₀ o, X₁ o, fun z => X z o))) :
    E.coordinate_extension_condition (prepend_coordinate_pair X₀ X₁ X) := by
  let e : (∀ i, mem_of_coordinate_extension E.w.D (finite_type_of_open_fiber_point q₀ q₁ q i)) ≃ mem_of_coordinate_extension E.w.D q₀ × mem_of_coordinate_extension E.w.D q₁ × (∀ z, mem_of_coordinate_extension E.w.D (q z)) :=
    Equiv.piOptionEquivProd.trans (Equiv.prodCongr (Equiv.refl _) Equiv.piOptionEquivProd)
  have hu := siegel_uniformization_comp_equiv h e.symm
  unfold BlowupSequenceOpenCover.coordinate_extension_condition
  convert hu using 2 with o
  funext i
  rcases i with _ | _ | z <;> rfl

theorem lifted_coordinate_bound (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e N : ℕ} [NeZero N] (twisted_real_part_cosine_bound : r ≤ e)
    (A : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r)) (H' : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (V : characteristic_locus → mem_of_coordinate_extension E.w.D N)
    (T : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e)) (h : siegel_uniformization_1 (fun o => ((A o, H' o), (V o, fun z => T z o)))) :
    siegel_uniformization_1 (fun o => (V o, (fun j => (((A o j).val + E.P ^ r * (H' o j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))),
      fun z => T z o)) := by
  obtain ⟨h_le_1613, h_mem_1980, hI⟩ := uniform_pair_iff.1 h
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) = N' →
      siegel_uniformization_1 (fun o (j : E.w.D) => (((A o j).val + E.P ^ r * (H' o j).val : ℕ) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (EquivariantArithmeticFamily.exists_uniform_affine_relation_bound_1 A H' h_le_1613).1
  have hW := key (E.P ^ e * E.Υ ^ 4) (by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' twisted_real_part_cosine_bound])
  have h_loc_24996 : observable_relation (fun o (j : E.w.D) => (((A o j).val + E.P ^ r * (H' o j).val : ℕ) :
      ZMod (E.P ^ e * E.Υ ^ 4))) (exi_114 A H') := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    simp only [h1, h2]
  have h_le_4102 := hI.mono h_loc_24996 (random_variable_relation_refl _)
  have hp := uniform_pair_iff.2 ⟨hW, h_mem_1980, h_le_4102⟩
  let e' : mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 4) × (mem_of_coordinate_extension E.w.D N × (ι → mem_of_coordinate_extension E.w.D (E.P ^ e))) ≃
      mem_of_coordinate_extension E.w.D N × mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 4) × (ι → mem_of_coordinate_extension E.w.D (E.P ^ e)) :=
    { toFun := fun x => (x.2.1, x.1, x.2.2), invFun := fun x => (x.2.1, x.1, x.2.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact siegel_uniformization_comp_equiv hp e'

theorem residue_specialization_neg (E : BlowupSequenceOpenCover L) {r q : ℕ} [NeZero q] (hd : E.P ^ r ∣ q) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (o : characteristic_locus)
    (j : E.w.D) : E.exists_residue_specialization r (fun ω j => -X ω j) o j = -ZMod.castHom hd (ZMod (E.P ^ r)) (X o j) := by
  rw [PlaceDistributions.residue_specialization_apply_1, cast_val_eq_cast_hom hd, map_neg]

theorem prime_power_coordinate_comparison (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e : ℕ} (twisted_real_part_cosine_bound : r ≤ e)
    (X : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e))
    (H H' : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e))
    (hU : siegel_uniformization_1 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    E.coordinate_extension_condition (prepend_coordinate_pair (q := fun _ => E.P ^ e) (E.add_residue_representatives X Y)
        (E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T) := by
  have has_deriv_at_linear_mul_difference : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ twisted_real_part_cosine_bound) _
  have has_matrix_derivative_at_ratio : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ twisted_real_part_cosine_bound
  let lift : mem_of_coordinate_extension E.w.D (E.P ^ e) → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) := fun y j => (((y j).val : ℕ) : ZMod _)
  let FiniteSystemHypotheses : characteristic_locus → (mem_of_coordinate_extension E.w.D (E.P ^ e) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4) × (ι → mem_of_coordinate_extension E.w.D (E.P ^ e))) ×
      mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4) := fun ω => ((Y ω, H ω, fun z => T z ω), H' ω)
  have h0 : siegel_uniformization_1 (exi_114 X FiniteSystemHypotheses) := siegel_uniformization_comp_equiv hU (Equiv.prodAssoc _ _ _)
  obtain ⟨hX, hR, hI⟩ := uniform_pair_iff.1 h0
  obtain ⟨hU', hI'⟩ := hI.finite_polynomial_system_estimate hX (fun x => Equiv.addRight (lift x.1.1))
  have h1 := uniform_pair_iff.2 ⟨hU', hR, hI'⟩
  let c2 : mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) →+ mem_of_coordinate_extension E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom has_deriv_at_linear_mul_difference (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  let c0 : mem_of_coordinate_extension E.w.D (E.P ^ e) →+ mem_of_coordinate_extension E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom has_matrix_derivative_at_ratio (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  let f : mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × ((mem_of_coordinate_extension E.w.D (E.P ^ e) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → mem_of_coordinate_extension E.w.D (E.P ^ e))) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      (mem_of_coordinate_extension E.w.D (E.P ^ r) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      (mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → mem_of_coordinate_extension E.w.D (E.P ^ e))) :=
    AddMonoidHom.mk' (fun x => ((-c2 x.1 + c0 x.2.1.1, x.2.2), (x.1, x.2.1.2.2))) (fun a b => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, neg_add, Prod.mk_add_mk, Prod.mk.injEq, and_true]
      abel)
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨a, h'⟩, u, t⟩
    have hs : ∀ j, ∃ y, ZMod.castHom has_matrix_derivative_at_ratio (ZMod (E.P ^ r)) y = a j + c2 u j := fun j =>
      ZMod.ringHom_surjective _ _
    choose y hy using hs
    refine ⟨(u, ((y, 0, t), h')), ?_⟩
    have hc : c0 y = a + c2 u := funext hy
    show ((-c2 u + c0 y, h'), (u, t)) = ((a, h'), (u, t))
    rw [hc]
    congr 2
    abel
  have h2 := siegel_uniformization_1.comp h1 (prime_condition_of_surjective f hsurj)
  have h3 : siegel_uniformization_1 (fun o => ((E.exists_residue_specialization r (fun ω j => -X ω j) o, H' o), (E.add_residue_representatives X Y o, fun z => T z o))) := by
    convert h2 using 2 with o
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl rfl)
    funext j
    show E.exists_residue_specialization r (fun ω j => -X ω j) o j =
      -ZMod.castHom has_deriv_at_linear_mul_difference (ZMod (E.P ^ r)) (X o j + (((Y o j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))) +
      ZMod.castHom has_matrix_derivative_at_ratio (ZMod (E.P ^ r)) (Y o j)
    rw [residue_specialization_neg E has_deriv_at_linear_mul_difference, map_add, map_natCast, cast_val_eq_cast_hom has_matrix_derivative_at_ratio]
    ring
  exact coordinate_extension_measure_estimate E _ _ T (lifted_coordinate_bound E twisted_real_part_cosine_bound _ H' _ T h3)

theorem residue_lift_comparison (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e : ℕ} (twisted_real_part_cosine_bound : r ≤ e)
    (X : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e))
    (H H' : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e))
    (hU : siegel_uniformization_1 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    E.coordinate_extension_condition (prepend_coordinate_pair (q := fun _ => E.P ^ e) (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X)
        (E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T) := by
  have has_deriv_at_linear_mul_difference : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ twisted_real_part_cosine_bound) _
  have has_matrix_derivative_at_ratio : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ twisted_real_part_cosine_bound
  let lift : mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 4) :=
    fun x j => (((x j).val : ℕ) : ZMod _)
  let FiniteSystemHypotheses : characteristic_locus → (mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → mem_of_coordinate_extension E.w.D (E.P ^ e))) ×
      mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4) := fun ω => ((X ω, fun z => T z ω), H' ω)
  let e₁ : ((mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × mem_of_coordinate_extension E.w.D (E.P ^ e) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → mem_of_coordinate_extension E.w.D (E.P ^ e))) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ≃
      (mem_of_coordinate_extension E.w.D (E.P ^ e) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      ((mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → mem_of_coordinate_extension E.w.D (E.P ^ e))) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) :=
    { toFun := fun x => ((x.1.2.1, x.1.2.2.1), ((x.1.1, x.1.2.2.2), x.2)),
      invFun := fun x => ((x.2.1.1, x.1.1, x.1.2, x.2.1.2), x.2.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h0 : siegel_uniformization_1 (exi_114 (exi_114 Y H) FiniteSystemHypotheses) := siegel_uniformization_comp_equiv hU e₁
  obtain ⟨h_loc_20723, hR, hI⟩ := uniform_pair_iff.1 h0
  have hres := ArithmeticVolume_5.residue_specialization_uniformization E r has_matrix_derivative_at_ratio Y H h_loc_20723
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) = N' →
      siegel_uniformization_1 (fun o (j : E.w.D) => (((E.exists_residue_specialization r Y o j).val + E.P ^ r * (H o j).val : ℕ) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (EquivariantArithmeticFamily.exists_uniform_affine_relation_bound_1 (E.exists_residue_specialization r Y) H hres).1
  have h_le_5311 : siegel_uniformization_1 (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) :=
    key (E.P ^ e * E.Υ ^ 4) (by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' twisted_real_part_cosine_bound])
  have h_loc_24996 : observable_relation (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) (exi_114 Y H) := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    have h3 : E.exists_residue_specialization r Y ω = E.exists_residue_specialization r Y ω' := by
      funext j
      rw [PlaceDistributions.residue_specialization_apply_1, PlaceDistributions.residue_specialization_apply_1, h1]
    funext j
    show (((E.exists_residue_specialization r Y ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) =
      (((E.exists_residue_specialization r Y ω' j).val + E.P ^ r * (H ω' j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
    rw [h3, h2]
  have hI2 := hI.mono h_loc_24996 (random_variable_relation_refl _)
  obtain ⟨hV, imaginary_unit_cube⟩ := hI2.finite_polynomial_system_estimate h_le_5311 (fun x => Equiv.addRight (lift x.1.1))
  have h1 := uniform_pair_iff.2 ⟨hV, hR, imaginary_unit_cube⟩
  let c2 : mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) →+ mem_of_coordinate_extension E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom has_deriv_at_linear_mul_difference (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  let f : mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 4) × ((mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → mem_of_coordinate_extension E.w.D (E.P ^ e))) ×
      mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      (mem_of_coordinate_extension E.w.D (E.P ^ r) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      (mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 4) × (ι → mem_of_coordinate_extension E.w.D (E.P ^ e))) :=
    AddMonoidHom.mk' (fun x => ((-c2 x.2.1.1, x.2.2), (x.1, x.2.1.2))) (fun a b => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, neg_add, Prod.mk_add_mk])
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨a, h'⟩, v, t⟩
    have hs : ∀ j, ∃ x, ZMod.castHom has_deriv_at_linear_mul_difference (ZMod (E.P ^ r)) x = -a j := fun j => ZMod.ringHom_surjective _ _
    choose x hx using hs
    refine ⟨(v, ((x, t), h')), ?_⟩
    have hc : c2 x = -a := funext hx
    show ((-c2 x, h'), (v, t)) = ((a, h'), (v, t))
    rw [hc, neg_neg]
  have h2 := siegel_uniformization_1.comp h1 (prime_condition_of_surjective f hsurj)
  have h3 : siegel_uniformization_1 (fun o => ((E.exists_residue_specialization r (fun ω j => -X ω j) o, H' o),
      (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X o, fun z => T z o))) := by
    convert h2 using 2 with o
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl rfl)
    funext j
    show E.exists_residue_specialization r (fun ω j => -X ω j) o j = -ZMod.castHom has_deriv_at_linear_mul_difference (ZMod (E.P ^ r)) (X o j)
    exact residue_specialization_neg E has_deriv_at_linear_mul_difference X o j
  exact coordinate_extension_measure_estimate E _ _ T (lifted_coordinate_bound E twisted_real_part_cosine_bound _ H' _ T h3)

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticMeasure_1

end
