import Mathlib

noncomputable section
namespace w_arith.AbelianHeights_1.bombieri_lang_height_hypothesis
open WeierstrassCurve WeierstrassCurve.Projective

variable {R F k : Type} [CommRing R] [Field F] [Field k] {a : R} {φ : R →+* F} {ρ : R →+* k}
def commuting_span_involution_bound (a : R) : Projective R := ⟨a, 0, 1, 0, 0⟩
abbrev WittCoordinateLift (a : R) (φ : R →+* F) : Type := ((commuting_span_involution_bound a).map φ).Point
def HomogeneousEliminationData (y z : Fin 3 → R) : Prop := ∀ i j, y i * z j = y j * z i
variable {P Q : WittCoordinateLift a φ} {P' Q' : WittCoordinateLift a ρ} {r : Ideal R} {y z : Fin 3 → R}

theorem theta_elimination_iff {u v : Fin 3 → F} (hu : u ≠ 0) (wed_100 : v ≠ 0) : (⟦u⟧ : PointClass F) = ⟦v⟧ ↔ HomogeneousEliminationData u v := by
  refine ⟨fun h i j => ?_, fun h => ?_⟩
  · obtain ⟨c, rfl⟩ := Quotient.exact h
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    ring
  obtain ⟨j, e⟩ := Function.ne_iff.1 wed_100
  have : u = (u j / v j) • v := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← h, mul_div_cancel_right₀ _ e]
  rw [this]
  exact smul_eq v (Ne.isUnit (left_ne_zero_of_smul (this ▸ hu)))
theorem fraction_map_ne_zero {u : Fin 3 → F} (h : P.point = ⟦u⟧) : u ≠ 0 ∧ ((commuting_span_involution_bound a).map φ).Equation u := by
  have := (nonsingularLift_iff u).1 (h ▸ P.nonsingular)
  exact ⟨by rintro rfl; simp [nonsingular_iff] at this, this.1⟩
theorem projective_sequence_ultrafilter_bound (hΔ : IsUnit (commuting_span_involution_bound a).Δ) (e : (commuting_span_involution_bound a).Equation z) (ne : ρ ∘ z ≠ 0) : ∃ P : WittCoordinateLift a ρ, P.point
    = ⟦ρ ∘ z⟧ := by
  refine ⟨⟨(nonsingularLift_iff _).2 ?_⟩, rfl⟩
  have e := e.map ρ
  generalize ρ ∘ z = u at e ne
  by_cases h : u 2 = 0
  · have x := X_eq_zero_of_Z_eq_zero e h
    refine (nonsingular_of_Z_eq_zero h).2 ⟨e, .inr fun q => ne (funext fun i => ?_)⟩
    fin_cases i
    exacts [x, by simpa [x] using q, h]
  · exact (nonsingular_of_Z_ne_zero h).2 ((Affine.equation_iff_nonsingular_of_Δ_ne_zero
      (((commuting_span_involution_bound a).map_Δ ρ).trans_ne (hΔ.map ρ).ne_zero)).1 ((equation_of_Z_ne_zero h).1 e))

def frobenius_constant_coeff_compatibility (a : R) (φ : R →+* F) : WittCoordinateLift a φ :=
  ⟨(nonsingularLift_iff (φ ∘ ![0, 0, 1])).2 (by simp [nonsingular_iff, equation_iff, commuting_span_involution_bound])⟩
theorem frobenius_constant_coeff_ne_zero : frobenius_constant_coeff_compatibility a φ ≠ 0 := fun h => by
  obtain ⟨u, hu⟩ := Quotient.exact (congrArg Point.point h)
  simpa using congrFun hu 2
theorem frobenius_coeff_add_self : frobenius_constant_coeff_compatibility a φ + frobenius_constant_coeff_compatibility a φ = -frobenius_constant_coeff_compatibility a φ := Point.ext (by
  change (⟦((commuting_span_involution_bound a).map φ).add _ _⟧ : PointClass F) = ⟦((commuting_span_involution_bound a).map φ).neg _⟧
  rw [add_self]
  congr 1
  simp [dblXYZ, dblX, dblY, dblZ, negDblY, negY, Projective.neg, commuting_span_involution_bound])

def CompatibleValuationFamily (P : WittCoordinateLift a φ) (P' : WittCoordinateLift a ρ) : Prop := ∃ z : Fin 3 → R, P.point = ⟦φ ∘ z⟧ ∧ P'.point = ⟦ρ ∘ z⟧
theorem CompatibleValuationFamily.exi_106 : CompatibleValuationFamily P P' → CompatibleValuationFamily (-P) (-P') := fun ⟨z, h, h'⟩ => ⟨(commuting_span_involution_bound a).neg z, by
  rw [Point.neg_point, Point.neg_point, h, h', negMap_eq, negMap_eq, Projective.map_neg, Projective.map_neg]
  exact ⟨rfl, rfl⟩⟩
variable (hφ : Function.Injective φ)
include hφ
theorem homogeneous_elimination_of_weighted_matrix (h : P.point = ⟦φ ∘ y⟧) (h' : P.point = ⟦φ ∘ z⟧) : HomogeneousEliminationData y z := fun i j => hφ (by
  simpa only [map_mul, Function.comp] using (theta_elimination_iff (fraction_map_ne_zero h).1 (fraction_map_ne_zero h').1).1 (h.symm.trans h') i j)
theorem CompatibleValuationFamily.x_coordinate_add_sub_identity : CompatibleValuationFamily P P' → CompatibleValuationFamily Q Q' → P' ≠ Q' → CompatibleValuationFamily (P + Q) (P' + Q') := by
  rintro ⟨y, h, h'⟩ ⟨z, e, e'⟩ ne
  refine ⟨(commuting_span_involution_bound a).addXYZ y z, ?_⟩
  rw [Point.add_point, Point.add_point, h, h', e, e', addMap_eq, addMap_eq, add_of_not_equiv,
      add_of_not_equiv, map_addXYZ,
    map_addXYZ]
  · exact ⟨rfl, rfl⟩
  · exact fun q => ne (Point.ext (h'.trans ((Quotient.sound q).trans e'.symm)))
  · exact fun q => ne (Point.ext (h'.trans (((theta_elimination_iff (fraction_map_ne_zero h').1 (fraction_map_ne_zero e').1).2 fun i j => by
      simpa only [map_mul, Function.comp] using congrArg ρ (homogeneous_elimination_of_weighted_matrix hφ h (h.trans (Quotient.sound q)) i
          j)).trans e'.symm)))
theorem CompatibleValuationFamily.shift (h : CompatibleValuationFamily P P') : CompatibleValuationFamily (P + frobenius_constant_coeff_compatibility a φ) (P' + frobenius_constant_coeff_compatibility a ρ) := by
  have o : CompatibleValuationFamily (frobenius_constant_coeff_compatibility a φ) (frobenius_constant_coeff_compatibility a ρ) := ⟨_, rfl, rfl⟩
  rcases ne_or_eq P' (frobenius_constant_coeff_compatibility a ρ) with e | rfl
  · exact h.x_coordinate_add_sub_identity hφ o e
  have := (h.x_coordinate_add_sub_identity hφ o.exi_106 fun q => frobenius_constant_coeff_ne_zero (add_eq_left.1 (frobenius_coeff_add_self.trans q.symm))).x_coordinate_add_sub_identity hφ o.exi_106 (by
      simpa using frobenius_constant_coeff_ne_zero)
  rwa [add_assoc, add_assoc, ← neg_add, ← neg_add, frobenius_coeff_add_self, frobenius_coeff_add_self, neg_neg, neg_neg] at this
theorem CompatibleValuationFamily.add (h : CompatibleValuationFamily P P') (h' : CompatibleValuationFamily Q Q') : CompatibleValuationFamily (P + Q) (P' + Q') := by
  rcases ne_or_eq P' Q' with e | rfl
  · exact h.x_coordinate_add_sub_identity hφ h' e
  have := ((h.x_coordinate_add_sub_identity hφ (h'.shift hφ) (by simpa using frobenius_constant_coeff_ne_zero)).shift hφ).shift hφ
  simpa only [add_assoc, frobenius_coeff_add_self, neg_add_cancel, add_zero] using this

def EtaleSolution (r : Ideal R) (P : WittCoordinateLift a φ) : Prop := ∃ z : Fin 3 → R, P.point = ⟦φ ∘ z⟧ ∧ ∃ i, z i ∉ r
variable (hΔ : IsUnit (commuting_span_involution_bound a).Δ) [r.IsPrime]
include hΔ
theorem dist_le_of_rare_residue_error (h : P.point = ⟦φ ∘ z⟧) {i} (m : z i ∉ r) :
    ∃ P' : WittCoordinateLift a (algebraMap R r.ResidueField), P'.point = ⟦algebraMap R _ ∘ z⟧ :=
  projective_sequence_ultrafilter_bound hΔ ((map_equation _ hφ z).1 (fraction_map_ne_zero h).2) fun q => m (Ideal.algebraMap_residueField_eq_zero.1 (congrFun q i))
theorem EtaleSolution.fg_adjoin_and_is_transcendence_basis : EtaleSolution r P → EtaleSolution r Q → EtaleSolution r (P - Q) := by
  rintro ⟨y, h, _, m⟩ ⟨z, e, _, n⟩
  obtain ⟨_, h'⟩ := dist_le_of_rare_residue_error hφ hΔ h m
  obtain ⟨_, e'⟩ := dist_le_of_rare_residue_error hφ hΔ e n
  obtain ⟨v, p, q⟩ := CompatibleValuationFamily.add hφ ⟨y, h, h'⟩ (CompatibleValuationFamily.exi_106 ⟨z, e, e'⟩)
  exact ⟨v, (sub_eq_add_neg P Q).symm ▸ p, (Function.ne_iff.1 (fraction_map_ne_zero q).1).imp fun i =>
    mt Ideal.algebraMap_residueField_eq_zero.2⟩
theorem mab_100 (h : P.point = ⟦φ ∘ y⟧) (e : Q.point = ⟦φ ∘ z⟧) (c : ∀ i, y i - z i ∈ r) {i} (m : y i ∉ r) :
    ∃ v : Fin 3 → R, (P - Q).point = ⟦φ ∘ v⟧ ∧ v 1 ∉ r := by
  obtain ⟨P', h'⟩ := dist_le_of_rare_residue_error hφ hΔ h m
  obtain ⟨v, p, q⟩ := CompatibleValuationFamily.add hφ ⟨y, h, h'⟩ (CompatibleValuationFamily.exi_106 ⟨z, e, h'.trans (congrArg _ (funext fun i => sub_eq_zero.1
    ((map_sub _ _ _).symm.trans (Ideal.algebraMap_residueField_eq_zero.2 (c i)))))⟩)
  rw [add_neg_cancel] at q
  obtain ⟨u, hu⟩ := Quotient.exact q
  exact ⟨v, (sub_eq_add_neg P Q).symm ▸ p, fun s => by
    simpa [Ideal.algebraMap_residueField_eq_zero.2 s] using congrFun hu 1⟩

end w_arith.AbelianHeights_1.bombieri_lang_height_hypothesis
