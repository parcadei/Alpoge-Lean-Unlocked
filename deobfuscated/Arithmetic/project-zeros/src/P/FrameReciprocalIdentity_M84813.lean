module

public import P.ExistsResidueSpecialization_M80458
public import P.PresentationSupportRestriction_M68555
public import P.ExistsUniformAffineRelationBound_M42479
public import P.ObservableRelationPrimePowerZeroOne_M72875
public import P.PrimePowerLiftConditionReindex_M74183
public import P.DifferentialCoverTransform_M59972

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticVolume_5
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem frame_reciprocal_identity (E : BlowupSequenceOpenCover L) (r : ℕ) {q : ℕ} (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (o : characteristic_locus) (j : E.w.D) :
    E.exists_residue_specialization r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [BlowupSequenceOpenCover.exists_residue_specialization, basis_coordinates_mod, Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, repr_lift_apply]

theorem conjugate_integer_family_congr (E : BlowupSequenceOpenCover L) {q q' : ℕ} (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (X' : characteristic_locus → mem_of_coordinate_extension E.w.D q') (o : characteristic_locus)
    (h : ∀ j, (X o j).val = (X' o j).val) : E.w.conjugate_integer_family 1 X o = E.w.conjugate_integer_family 1 X' o := by
  simp only [Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, com_125.Field.exists_uniform_adjoint_residual_bound, h]

theorem residue_specialization_congr (E : BlowupSequenceOpenCover L) (r : ℕ) {q q' : ℕ} (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (X' : characteristic_locus → mem_of_coordinate_extension E.w.D q')
    (o : characteristic_locus) (h : ∀ j, (X o j).val = (X' o j).val) : E.exists_residue_specialization r X o = E.exists_residue_specialization r X' o := by
  funext j
  rw [frame_reciprocal_identity, frame_reciprocal_identity, h]

theorem residue_specialization_uniformization (E : BlowupSequenceOpenCover L) (r : ℕ) [NeZero (E.P ^ r)] {N K : ℕ} [NeZero N] [NeZero K]
    (hdvd : E.P ^ r ∣ N) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D N) (H : characteristic_locus → mem_of_coordinate_extension E.w.D K) (h : siegel_uniformization_1 (exi_114 Y H)) :
    siegel_uniformization_1 (exi_114 (E.exists_residue_specialization r Y) H) := by
  let g : ZMod N →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let fueter_polya_count : mem_of_coordinate_extension E.w.D N →+ mem_of_coordinate_extension E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have h_mem_12 : Function.Surjective fueter_polya_count := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : mem_of_coordinate_extension E.w.D N × mem_of_coordinate_extension E.w.D K →+ mem_of_coordinate_extension E.w.D (E.P ^ r) × mem_of_coordinate_extension E.w.D K :=
    fueter_polya_count.prodMap (AddMonoidHom.id _)
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨x, hx⟩ := h_mem_12 y
    exact ⟨(x, v), by simp [f, hx]⟩
  have hu := siegel_uniformization_1.comp h (prime_condition_of_surjective f hf)
  convert hu using 1
  funext o
  refine Prod.ext ?_ rfl
  funext j
  show E.exists_residue_specialization r Y o j = ZMod.cast (Y o j)
  rw [frame_reciprocal_identity, ZMod.cast_eq_val, Int.cast_natCast]

theorem prime_pow_mul_slice_count (E : BlowupSequenceOpenCover L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) : E.P ^ r * E.slice_count r = E.top := by
  simp only [BlowupSequenceOpenCover.slice_count, BlowupSequenceOpenCover.top]
  rw [← pow_add, Nat.add_sub_cancel' hr]

theorem uniform_slice_pair (E : BlowupSequenceOpenCover L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊) {N : ℕ} [NeZero N]
    (hdvd : E.P ^ r ∣ N) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D N) (H : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)) (h : siegel_uniformization_1 (exi_114 Y H)) :
    siegel_uniformization_1 (E.combine_residues_mod_target r Y H E.top) := by
  have hp := residue_specialization_uniformization E r hdvd Y H h
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * E.slice_count r = N' →
      siegel_uniformization_1 (fun o (j : E.w.D) => ((((E.exists_residue_specialization r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (EquivariantArithmeticFamily.exists_uniform_affine_relation_bound_1 (E.exists_residue_specialization r Y) H hp).1
  exact key E.top (prime_pow_mul_slice_count E hr)

theorem specialize_combine (E : BlowupSequenceOpenCover L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊) {N : ℕ}
    (Y : characteristic_locus → mem_of_coordinate_extension E.w.D N) (H : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)) (o : characteristic_locus) :
    E.exists_residue_specialization r (E.combine_residues_mod_target r Y H E.top) o = E.exists_residue_specialization r Y o := by
  funext j
  have htop := prime_pow_mul_slice_count E hr
  have hlt : (E.exists_residue_specialization r Y o j).val + E.P ^ r * (H o j).val < E.top := by
    have h1 := ZMod.val_lt (E.exists_residue_specialization r Y o j)
    have h2 := ZMod.val_lt (H o j)
    rw [← htop]
    calc (E.exists_residue_specialization r Y o j).val + E.P ^ r * (H o j).val < E.P ^ r + E.P ^ r * (H o j).val := by omega
      _ = E.P ^ r * ((H o j).val + 1) := by ring
      _ ≤ E.P ^ r * E.slice_count r := Nat.mul_le_mul_left _ h2
  rw [frame_reciprocal_identity]
  simp only [BlowupSequenceOpenCover.combine_residues_mod_target]
  rw [ZMod.val_cast_of_lt hlt, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
    add_zero, ZMod.natCast_zmod_val]

def polynomial_matrix_induction_step (Ω M : ℕ) (x : ZMod Ω × ZMod M) : ZMod (Ω * M) := ((x.1.val + Ω * x.2.val : ℕ) : ZMod (Ω * M))

theorem val_combine_digits {Ω M : ℕ} [NeZero Ω] [NeZero M] (x : ZMod Ω × ZMod M) : (polynomial_matrix_induction_step Ω M x).val = x.1.val + Ω * x.2.val := by
  apply ZMod.val_cast_of_lt
  have h1 := ZMod.val_lt x.1
  have h2 := ZMod.val_lt x.2
  calc x.1.val + Ω * x.2.val < Ω + Ω * x.2.val := by omega
    _ = Ω * (x.2.val + 1) := by ring
    _ ≤ Ω * M := Nat.mul_le_mul_left _ h2

theorem injective_matrix_induction_step {Ω M : ℕ} [NeZero Ω] [NeZero M] : Function.Injective (polynomial_matrix_induction_step Ω M) := by
  intro x y h
  have wed_100 := congrArg ZMod.val h
  rw [val_combine_digits, val_combine_digits] at wed_100
  have h1 := ZMod.val_lt x.1
  have h2 := ZMod.val_lt y.1
  have e1 : x.1.val = y.1.val := by
    have := congrArg (· % Ω) wed_100
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
    exact this
  have e2 : x.2.val = y.2.val := by
    have h_mem_2487 : 0 < Ω := Nat.pos_of_ne_zero (NeZero.ne Ω)
    rw [e1] at wed_100
    exact Nat.eq_of_mul_eq_mul_left h_mem_2487 (Nat.add_left_cancel wed_100)
  exact Prod.ext (ZMod.val_injective _ e1) (ZMod.val_injective _ e2)

def coordinate_digit_equiv (D : Type) [Fintype D] [DecidableEq D] (Ω M : ℕ) [NeZero Ω] [NeZero M] :
    mem_of_coordinate_extension D Ω × mem_of_coordinate_extension D M ≃ mem_of_coordinate_extension D (Ω * M) :=
  Equiv.ofBijective (fun x j => polynomial_matrix_induction_step Ω M (x.1 j, x.2 j)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y h => ?_, ?_⟩
    · have h' : ∀ j, (x.1 j, x.2 j) = (y.1 j, y.2 j) := fun j => injective_matrix_induction_step (congrFun h j)
      exact Prod.ext (funext fun j => (Prod.mk.inj (h' j)).1) (funext fun j => (Prod.mk.inj (h' j)).2)
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow])

theorem specialize_lift (E : BlowupSequenceOpenCover L) (r : ℕ) {Ω M : ℕ} [NeZero Ω] [NeZero M] (hdvd : E.P ^ r ∣ Ω)
    (X : characteristic_locus → mem_of_coordinate_extension E.w.D Ω) (V : characteristic_locus → mem_of_coordinate_extension E.w.D M) (o : characteristic_locus) :
    E.exists_residue_specialization r (ModularMeasure_2.lift X V) o = E.exists_residue_specialization r X o := by
  funext j
  have wed_100 : (ModularMeasure_2.lift X V o j).val = (X o j).val + Ω * (V o j).val := val_combine_digits (X o j, V o j)
  have h0 : ((Ω : ℕ) : ZMod (E.P ^ r)) = 0 := by
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [frame_reciprocal_identity, frame_reciprocal_identity, wed_100, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, h0, zero_mul, add_zero]

theorem small_range_of_scale_bounds (E : BlowupSequenceOpenCover L) (hE : E.AffineRelationSystem 7) {m N : ℕ} (lie_103 : 0 < N) (hN : N ≤ E.top)
    (hY : E.sc.Y ^ m * E.sc.lo ≤ N) : SmallRangeSequence E.w E.sc m N := by
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  refine ⟨hY, ?_⟩
  have h_loc_13041 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have hP0 : (0 : ℝ) < E.P := by exact_mod_cast (lt_of_lt_of_le (by norm_num) E.five_le_of_matrix_bound : 0 < E.P)
  have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h_loc_13041
  have h_loc_24871 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
    rw [BlowupSequenceOpenCover.top, Nat.cast_pow, Real.log_pow]
  have h_le_5243 : Real.log (N : ℝ) ≤ Real.log (E.top : ℝ) :=
    Real.log_le_log (by exact_mod_cast lie_103) (by exact_mod_cast hN)
  have a2 : 2 * E.Z ^ 6 ≤ E.Z ^ 7 := by
    rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 6, E.number_field_measure_eq]
  have a1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ map_zeta_ratio (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * Real.log (N : ℝ)
      ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left h_le_5243 (by positivity)
    _ = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hceil (hd.trans h_loc_24871) (by positivity) (by positivity)
    _ = E.Z ^ 6 + E.Z := by ring
    _ ≤ E.Z ^ 7 := by linarith
    _ ≤ E.sc.T := hE.2.1

theorem error_mul_scale_sq_le_inv_pow (E : BlowupSequenceOpenCover L) {j : ℕ} (hj : j + 2 ≤ E.nat_matrix_to_real) (hZT : E.Z ≤ E.sc.T) :
    E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ j)⁻¹ := by
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have he1 : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
  have h_loc_18580 : 0 < E.sc.T := by linarith
  calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
    _ ≤ (E.sc.T ^ (j + 2))⁻¹ * E.sc.T ^ 2 :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 hj)) (by positivity)
    _ = (E.sc.T ^ j)⁻¹ := by
        rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    _ ≤ (E.Z ^ j)⁻¹ := inv_anti₀ (pow_pos (by linarith) j) (pow_le_pow_left₀ (by linarith) hZT j)

theorem three_mul_inv_pow_succ_le {Z : ℝ} (int_109 : 3 ≤ Z) (j : ℕ) : 3 * (Z ^ (j + 1))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have h_diff : 0 < Z := by linarith
  have h0 : 0 < (Z ^ j)⁻¹ := by positivity
  have h3 : 3 * Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h_diff]; exact int_109
  rw [pow_succ, mul_inv]
  calc 3 * ((Z ^ j)⁻¹ * Z⁻¹) = (Z ^ j)⁻¹ * (3 * Z⁻¹) := by ring
    _ ≤ (Z ^ j)⁻¹ * 1 := mul_le_mul_of_nonneg_left h3 h0.le
    _ = (Z ^ j)⁻¹ := mul_one _

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticVolume_5

end
