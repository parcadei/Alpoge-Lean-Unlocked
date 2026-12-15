module
public import P.MeasureOrLe_M28963
public import P.FinsetSumCharacterCongr_M90102
public import P.CharacteristicFamilyPostcomp_M47067

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticMeasure_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def finite_type_of_open_fiber_point {ι : Type} (q₀ q₁ : ℕ) (q : ι → ℕ) : Option (Option ι) → ℕ
  | none => q₀
  | some none => q₁
  | some (some z) => q z

instance nested_option_modulus_ne_zero {ι : Type} (q₀ q₁ : ℕ) (q : ι → ℕ) [NeZero q₀] [NeZero q₁] [∀ z, NeZero (q z)]
    (i : Option (Option ι)) : NeZero (finite_type_of_open_fiber_point q₀ q₁ q i) := by
  rcases i with _ | _ | z <;> simp only [finite_type_of_open_fiber_point] <;> infer_instance

def prepend_two_weights {ι : Type} (a₀ a₁ : galois_weight_type L) (a : ι → galois_weight_type L) : Option (Option ι) → galois_weight_type L
  | none => a₀
  | some none => a₁
  | some (some z) => a z

def prepend_coordinate_pair {D ι : Type} {q₀ q₁ : ℕ} {q : ι → ℕ} (X₀ : characteristic_locus → mem_of_coordinate_extension D q₀) (X₁ : characteristic_locus → mem_of_coordinate_extension D q₁)
    (X : ∀ z, characteristic_locus → mem_of_coordinate_extension D (q z)) : ∀ i, characteristic_locus → mem_of_coordinate_extension D (finite_type_of_open_fiber_point q₀ q₁ q i)
  | none => X₀
  | some none => X₁
  | some (some z) => X z

theorem uniformization_of_encoding_bounds (E : BlowupSequenceOpenCover L) {m q : ℕ} {a : galois_weight_type L} (h : E.EncodingSizeBounds m a q) :
    SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a :=
  ⟨h.1, h.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h.2.2.2.1⟩

theorem extension_coordinate_pair_relation (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a₀ a₁ : galois_weight_type L)
    (a : ι → galois_weight_type L) (q₀ q₁ : ℕ) [NeZero q₀] [NeZero q₁] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X₀ : characteristic_locus → mem_of_coordinate_extension E.w.D q₀) (X₁ : characteristic_locus → mem_of_coordinate_extension E.w.D q₁) (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z))
    (hF : ∀ i, E.EncodingSizeBounds m (prepend_two_weights a₀ a₁ a i) (finite_type_of_open_fiber_point q₀ q₁ q i)) (hU : E.coordinate_extension_condition (prepend_coordinate_pair X₀ X₁ X)) :
    E.ℛ.pow_100 a₀ q₀ X₀ ⊞₂ E.ℛ.pow_100 a₁ q₁ X₁ ⊞₂ E.residue_family_element a q X =
      E.residue_family_element (prepend_two_weights a₀ a₁ a) (finite_type_of_open_fiber_point q₀ q₁ q) (prepend_coordinate_pair X₀ X₁ X) := by
  classical
  have := E.w.is_dense_of_hypotheses
  set u : Option (Option ι) → E.w.W.M.F :=
    fun i => E.ℛ.pow_100 (prepend_two_weights a₀ a₁ a i) (finite_type_of_open_fiber_point q₀ q₁ q i) (prepend_coordinate_pair X₀ X₁ X i) with hu
  obtain ⟨h_loc_24473, h_loc_10636⟩ := (joint_iff_marginals_and_independence (E := fun i => prepend_coordinate_pair X₀ X₁ X i)).1 hU
  have hN : ∀ i, mem_polar_cone_1 (u i) ∧ bou_100 (prepend_coordinate_pair X₀ X₁ X i) (u i) := fun i =>
    ⟨E.ℛ.preserved_under_nonneg_shift _ (uniformization_of_encoding_bounds E (hF i)) (hF i).2.2.2.2 (h_loc_24473 i),
      E.ℛ.fix _ (uniformization_of_encoding_bounds E (hF i)) (hF i).2.2.2.2 (h_loc_24473 i)⟩
  let Z : Option (Option ι) → characteristic_locus → (Σ i, mem_of_coordinate_extension E.w.D (finite_type_of_open_fiber_point q₀ q₁ q i)) := fun i ω => ⟨i, prepend_coordinate_pair X₀ X₁ X i ω⟩
  have hfix : ∀ i, bou_100 (Z i) (u i) := by
    intro i g hg
    apply (hN i).2 g
    funext ω
    have h1 := congrFun hg ω
    exact eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  have h_loc_13232 : joint_observable_condition fun i : (Finset.univ : Finset (Option (Option ι))) => prepend_coordinate_pair X₀ X₁ X i.1 := by
    refine ⟨fun i => h_loc_10636.1 i.1, fun cc => ?_⟩
    have h1 := h_loc_10636.2 (fun i => cc ⟨i, Finset.mem_univ i⟩)
    have e1 : (fun ω => ∀ α : (Finset.univ : Finset (Option (Option ι))), prepend_coordinate_pair X₀ X₁ X α.1 ω = cc α) =
        fun ω => ∀ i, prepend_coordinate_pair X₀ X₁ X i ω = cc ⟨i, Finset.mem_univ i⟩ := by
      funext ω
      exact propext ⟨fun h i => h ⟨i, Finset.mem_univ i⟩, fun h α => h α.1⟩
    rw [e1, h1]
    exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun i => Finset.mem_univ i))
      (fun α => thi_100 fun ω => prepend_coordinate_pair X₀ X₁ X α.1 ω = cc α) _ (fun α => rfl)).symm
  have int_109 : joint_observable_condition fun i : (Finset.univ : Finset (Option (Option ι))) => Z i :=
    com_125.characteristic_family_postcomp h_loc_13232 (fun α x => (⟨α.1, x⟩ : Σ i, mem_of_coordinate_extension E.w.D (finite_type_of_open_fiber_point q₀ q₁ q i)))
  have exists_chain_preimage : PrimeMeasureTheory_1.finite_family_measure_condition Finset.univ u :=
    PrimeMeasureTheory_1.polar_family_of_bounded_parameters int_109 (fun i _ => ⟨(hN i).1, hfix i⟩)
  have h_loc_4613 : (Finset.univ.erase none).erase (some none) =
      (Finset.univ : Finset ι).map ⟨fun z => some (some z), fun x y h => by simpa using h⟩ := by
    ext i
    rcases i with _ | _ | z
    · simp
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and, ne_eq, not_true_eq_false,
        false_and, false_iff, not_exists]
      exact fun x h => Option.some_ne_none x (Option.some.inj h)
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and, ne_eq]
      exact ⟨fun _ => ⟨z, rfl⟩, fun _ => ⟨by simp, by simp⟩⟩
  unfold BlowupSequenceOpenCover.residue_family_element
  change _ = prime_power_fiber_scaling_finset_sum Finset.univ u
  rw [exists_chain_preimage.sum_character_erase_pair (Finset.mem_univ none) (Finset.mem_univ (some none)) (by simp), h_loc_4613,
    (exists_chain_preimage.mono (Finset.subset_univ _)).map]
  rfl

theorem elliptic_relation_descent (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] {κ : ℕ} (h : (Fintype.card ι : ℝ) ≤ E.Z ^ κ) :
    (Fintype.card (Option (Option ι)) : ℝ) ≤ E.Z ^ (κ + 1) := by
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  simp only [Fintype.card_option]
  push_cast
  rw [pow_succ]
  nlinarith

theorem relative_point_data_reduce_power (E : BlowupSequenceOpenCover L) {m r e : ℕ} (h : E.RelativeDifferentialPointData m r (E.P ^ e)) (h' : E.RelativeDifferentialPointData m r (E.P ^ e * E.Υ ^ 4)) :
    E.RelativeDifferentialPointData m r (E.P ^ e * E.Υ ^ 2) := by
  have h_le_468 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have h2 : E.P ^ e ≤ E.P ^ e * E.Υ ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have h3 : E.P ^ e * E.Υ ^ 2 * E.Υ ≤ E.P ^ e * E.Υ ^ 4 := by
    rw [mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_le_468 (by norm_num))
  have h4 : E.P ^ e * E.Υ ^ 4 ≤ E.P ^ e * E.Υ ^ 4 * E.Υ := Nat.le_mul_of_pos_right _ h_le_468
  refine ⟨le_trans h.1 (by exact_mod_cast h2), le_trans h.2.1 h2, Or.inl ?_⟩
  rcases h'.2.2 with h5 | h5
  · exact le_trans h3 (le_trans h4 h5)
  · exact h5 ▸ h3

theorem cast_val_eq_cast_hom {N r P : ℕ} [NeZero N] (h : P ^ r ∣ N) (x : ZMod N) :
    ((x.val : ℕ) : ZMod (P ^ r)) = ZMod.castHom h (ZMod (P ^ r)) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem coordinate_extension_family_bound (E : BlowupSequenceOpenCover L) {ι : Type} {r e : ℕ} (twisted_real_part_cosine_bound : r ≤ e)
    (X : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e))
    (H H' : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e))
    (i : Option (Option ι)) (o : characteristic_locus) :
    E.exists_residue_specialization r (prepend_coordinate_pair (q := fun _ => E.P ^ e) (E.add_residue_representatives X Y)
        (E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o =
      E.exists_residue_specialization r (prepend_coordinate_pair (q := fun _ => E.P ^ e) (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X)
        (E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o := by
  rcases i with _ | _ | z
  · have exists_normalized_moment_derivative : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ twisted_real_part_cosine_bound) _
    have has_deriv_at_linear_mul_difference : E.P ^ r ∣ E.P ^ e * E.Υ ^ 4 := Dvd.dvd.mul_right (pow_dvd_pow _ twisted_real_part_cosine_bound) _
    funext j
    change E.exists_residue_specialization (q := E.P ^ e * E.Υ ^ 2) r (E.add_residue_representatives X Y) o j =
      E.exists_residue_specialization (q := E.P ^ e * E.Υ ^ 4) r (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X) o j
    rw [PlaceDistributions.residue_specialization_apply_1, PlaceDistributions.residue_specialization_apply_1]
    simp only [BlowupSequenceOpenCover.add_residue_representatives, BlowupSequenceOpenCover.combine_residues_mod_target]
    rw [cast_val_eq_cast_hom exists_normalized_moment_derivative, cast_val_eq_cast_hom has_deriv_at_linear_mul_difference, map_add, map_add, map_natCast, map_natCast, PlaceDistributions.residue_specialization_apply_1,
      ← cast_val_eq_cast_hom exists_normalized_moment_derivative]
    push_cast
    rw [map_natCast, ZMod.natCast_zmod_val, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero, add_comm]
  · rfl
  · rfl

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticMeasure_1

end
